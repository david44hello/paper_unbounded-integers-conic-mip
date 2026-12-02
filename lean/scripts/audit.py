#!/usr/bin/env python3
"""ConicMIP claim audit: kernel axioms and explicit hypothesis inspection.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Asks Lake (--no-build) to confirm the built ConicMIP library is fresh before inspecting
#print axioms and elaborated signatures of every declaration in ConicMIP.Paper.Statements.
Writes AUDIT.md and CLAIMS.json only when their contents change.
--test runs parser and classification unit tests without invoking Lean.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

PROJECT = Path(__file__).resolve().parent.parent
LIB = "ConicMIP"
NAMESPACE = LIB + ".Paper"
CITED = LIB + ".Cited."
CHECKS = LIB + ".ComputerChecked."
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
STATEMENTS = PROJECT / LIB / "Paper/Statements.lean"


def fail(message):
    raise SystemExit("AUDIT FAILED: " + message)


def mask_comments(text):
    """Preserve offsets/newlines while removing nested Lean comments and strings."""
    chars = list(text)
    i, depth, string = 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                chars[i:i+2] = "  "; depth += 1; i += 2
            elif text.startswith("-/", i):
                chars[i:i+2] = "  "; depth -= 1; i += 2
            else:
                if text[i] != "\n":
                    chars[i] = " "
                i += 1
        elif string:
            if text[i] == "\\":
                chars[i:i+2] = "  "; i += 2
            else:
                if text[i] != "\n":
                    chars[i] = " "
                if text[i] == '"':
                    string = False
                i += 1
        elif text.startswith("/-", i):
            chars[i:i+2] = "  "; depth = 1; i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            chars[i:end] = " " * (end - i); i = end
        elif text[i] == '"':
            chars[i] = " "; string = True; i += 1
        else:
            i += 1
    if depth or string:
        fail("unterminated comment/string")
    return "".join(chars)


def doc_before(text, offset):
    match = re.search(r"/--((?:(?!-/).)*)-/\s*\Z", text[:offset], re.S)
    return " ".join(match.group(1).split()) if match else ""


def parse_statements(text):
    """Plain, line-start theorem declarations, as required by the Statements contract."""
    clean = mask_comments(text)
    heads = list(re.finditer(r"^theorem\s+([A-Za-z_][\w']*)(?=\s)", clean, re.M))
    if len(heads) != len(re.findall(r"\btheorem\b", clean)):
        fail("unsupported theorem syntax; use plain line-start theorem declarations")
    if re.search(r"^\s*(?:lemma|example|axiom|opaque|def|abbrev|constant)\s", clean, re.M):
        fail("Statements may contain only theorem rows, imports, namespaces and registry comments")
    items = []
    for i, head in enumerate(heads):
        stop = heads[i+1].start() if i + 1 < len(heads) else len(clean)
        block = clean[head.end():stop]
        assignment = re.search(r":=", block)
        if not assignment:
            fail("missing := for " + head.group(1))
        body = block[assignment.end():]
        body = re.split(r"^end\b|^#", body, maxsplit=1, flags=re.M)[0].strip()
        direct = re.fullmatch(r"(?:by\s+exact\s+)?((?:ConicMIP\.)?Cited\.[\w.']+)(?:\s+[\w']+)*", body)
        cited = direct.group(1) if direct else None
        if cited and cited.startswith("Cited."):
            cited = LIB + "." + cited
        items.append({
            "name": head.group(1),
            "doc": doc_before(text, head.start()),
            "line": text[:head.start()].count("\n") + 1,
            "direct_cited_input": cited,
        })
    names = [item["name"] for item in items]
    if not names or len(names) != len(set(names)):
        fail("empty or duplicate theorem inventory")
    return items


def parse_checks(text):
    clean = mask_comments(text)
    items = []
    for match in re.finditer(r"^(?:noncomputable\s+)?def\s+([A-Za-z_][\w']*)(.*?):=", clean, re.S | re.M):
        name, signature = match.group(1), match.group(2)
        doc = doc_before(text, match.start())
        if name.startswith("Check") or "COMPUTER-CHECKED" in doc:
            if not name.startswith("Check") or not re.fullmatch(r"\s*:\s*Prop\s*", signature):
                fail("computer check must be def Check... : Prop (no parameters): " + name)
            if "COMPUTER-CHECKED" not in doc or "NOT proved in Lean" not in doc:
                fail("computer check lacks COMPUTER-CHECKED / NOT proved in Lean docstring: " + name)
            items.append({"name": CHECKS + name, "doc": doc})
    if len(items) != len(set(item["name"] for item in items)):
        fail("duplicate computer check definition")
    return items


def parse_not_stated(text):
    blocks = re.findall(r"/-!\s*## NOT stated[^\n]*\n(.*?)-/", text, re.S)
    if not blocks:
        return []
    if len(blocks) > 1:
        fail("at most one /-! ## NOT stated registry is allowed")
    body = blocks[0]
    items = [
        {"name": m.group(1), "kind": m.group(2), "reason": " ".join(m.group(3).split()),
         "status": "NOT-FORMALIZED"}
        for m in re.finditer(r"^\((N\w+)\)\s*\[([^\]]+)\]\s*(.*?)(?=^\(N\w+\)|\Z)", body, re.S | re.M)
    ]
    if len(items) != len(re.findall(r"^\(N\w+\)", body, re.M)):
        fail("NOT stated registry entry lacks [kind]")
    if len(items) != len(set(item["name"] for item in items)) or any(not item["reason"] for item in items):
        fail("empty reason or duplicate NOT stated label")
    return items


def parse_axioms(output, names):
    result = {}
    for match in re.finditer(r"'([\w.']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", output, re.S):
        if not match.group(1).startswith(NAMESPACE + "."):
            continue
        name = match.group(1).removeprefix(NAMESPACE + ".")
        if name in result:
            fail("duplicate axiom output for " + name)
        result[name] = {a.strip() for a in (match.group(2) or "").split(",") if a.strip()}
    if set(names) != set(result):
        fail("missing/unexpected axiom rows: " + str(set(names) ^ set(result)))
    return result


def parse_dependencies(output, names, checks):
    result = {}
    for match in re.finditer(r"CONICMIPCHECK\|([\w']+)\|([^|\n]*)\|([^|\n]*)\|END", output):
        name = match.group(1)
        all_checks = set(filter(None, match.group(2).split(",")))
        hypotheses = set(filter(None, match.group(3).split(",")))
        if name in result:
            fail("duplicate type inspection for " + name)
        if (all_checks | hypotheses) - checks:
            fail("unregistered computer check in " + name)
        result[name] = (all_checks, hypotheses)
    if set(result) != set(names):
        fail("missing/unexpected type inspections: " + str(set(names) ^ set(result)))
    return result


def parse_direct_inputs(output, names):
    result = {}
    for match in re.finditer(r"CONICMIPDIRECT\|([\w']+)\|([^|\n]*)\|END", output):
        name, cited = match.groups()
        if name in result or (cited and not cited.startswith(CITED)):
            fail("invalid direct-input inspection for " + name)
        result[name] = cited or None
    if set(result) != set(names):
        fail("missing/unexpected direct-input inspections")
    return result


def classify(axioms, reviewed, direct_input=None, dependencies=(frozenset(), frozenset())):
    extra = axioms - STANDARD
    if extra - reviewed - {"sorryAx"}:
        return "VIOLATION"
    if "sorryAx" in axioms:
        return "OPEN"
    all_checks, hypotheses = dependencies
    if all_checks - hypotheses:
        return "VIOLATION"
    if hypotheses:
        return "PROVED-GIVEN " + ", ".join(sorted(hypotheses))
    if direct_input:
        return "CITED" if extra == {direct_input} and direct_input in reviewed else "VIOLATION"
    return "PROVED-FROM-CITED" if extra else "PROVED"


def load_reviewed(path):
    data = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or not isinstance(data.get("inputs"), list):
        fail("bad cited_inputs.json schema")
    names = []
    for item in data["inputs"]:
        if (not isinstance(item, dict)
                or not item.get("name", "").startswith(CITED)
                or not item.get("source")
                or not item.get("evidence")
                or item.get("status") not in {"refereed", "UNREFEREED"}):
            fail("each citation needs exact name, source, evidence and refereed/UNREFEREED status")
        if item["name"].startswith(CITED + "Temp."):
            fail("temporary own-paper assumptions are forbidden")
        names.append(item["name"])
    if len(names) != len(set(names)):
        fail("duplicate cited input")
    return set(names)


def audit_lean(names, checks):
    helper = (PROJECT / "scripts/audit_checks.lean.inc").read_text(encoding="utf-8")
    lines = [
        "-- Generated by scripts/audit.py; do not edit.",
        "module",
        f"public import {NAMESPACE}.Statements",
        "meta import Lean",
        "meta section",
        helper,
        "end",
    ]
    lines += [f"#check ({name} : Prop)" for name in sorted(checks)]
    for name in names:
        lines += [
            f"#print axioms {NAMESPACE}.{name}",
            f'run_cmd ConicMIPAudit.inspect ``{NAMESPACE}.{name} "{name}"',
        ]
    return "\n".join(lines) + "\n"


def cell(value):
    return str(value).replace("|", "\\|").replace("\n", " ")


def render(rows, checks, omitted):
    counts = {}
    for row in rows + omitted:
        counts[row["status"]] = counts.get(row["status"], 0) + 1
    table = ["| # | Lean name | Paper claim | Status | Cited axioms used |", "|---|---|---|---|---|"]
    for i, row in enumerate(rows, 1):
        cited = ", ".join(a for a in row["axioms"] if a.startswith(CITED)) or "—"
        table.append(f'| {i} | `{row["name"]}` | {cell(row["doc"])} | {cell(row["status"])} | {cell(cited)} |')
    if checks:
        table += [
            "", "## Computer-check propositions", "",
            "These are ordinary propositions, never project axioms.", "",
            "| Lean Prop | Description |", "|---|---|",
        ]
        table += [f'| `{row["name"]}` | {cell(row["doc"])} |' for row in checks]
    if omitted:
        table += [
            "", "## NOT-FORMALIZED registry", "",
            "| # | Kind | Reason and paper location | Status |", "|---|---|---|---|",
        ]
        table += [f'| {row["name"]} | {cell(row["kind"])} | {cell(row["reason"])} | NOT-FORMALIZED |' for row in omitted]
    text = (
        "# ConicMIP claim audit\nGenerated from Lean output.\n\n"
        + ", ".join(f"{k}: {v}" for k, v in sorted(counts.items()))
        + ".\n\n"
        + "Every declaration in `ConicMIP.Paper.Statements` is audited via Lean's `#print axioms` "
        + "and elaborated-signature inspection after Lake (`--no-build`) confirms that all "
        + "compiled artifacts of `ConicMIP` are up to date. `PROVED` means the declaration depends "
        + "strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) "
        + "with zero custom axioms and zero open proof holes. `OPEN` and `VIOLATION` fail the check.\n\n"
        + "\n".join(table)
        + "\n\nCopyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.\n"
    )
    return text, counts


def write_if_changed(path, content):
    if not path.exists() or path.read_text(encoding="utf-8") != content:
        path.write_text(content, encoding="utf-8")


def check_lake_fresh(env):
    proc = subprocess.run(
        ["nice", "-n", "19", "lake", "--no-build", "build", LIB],
        cwd=PROJECT,
        env=env,
        capture_output=True,
        text=True,
    )
    if proc.returncode:
        fail(
            "Lake reports compiled artifacts for "
            + LIB
            + " are missing or stale (run `lake build` first):\n"
            + proc.stdout
            + proc.stderr
        )


def main_audit():
    text = STATEMENTS.read_text(encoding="utf-8")
    items = parse_statements(text)
    omitted = parse_not_stated(text)
    check_file = PROJECT / LIB / "ComputerChecked.lean"
    checks = parse_checks(check_file.read_text(encoding="utf-8")) if check_file.exists() else []
    names = [item["name"] for item in items]
    check_names = {item["name"] for item in checks}
    reviewed = load_reviewed(PROJECT / "scripts/cited_inputs.json")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    check_lake_fresh(env)
    content = audit_lean(names, check_names)
    with tempfile.TemporaryDirectory(prefix="conicmip-audit-") as scratch:
        probe = Path(scratch) / "AuditProbe.lean"
        probe.write_text(content, encoding="utf-8")
        proc = subprocess.run(
            ["nice", "-n", "19", "lake", "env", "lean", "-j1", str(probe)],
            cwd=PROJECT,
            env=env,
            capture_output=True,
            text=True,
        )
    output = proc.stdout + proc.stderr
    if proc.returncode:
        fail("Lean audit probe failed:\n" + output)
    axioms = parse_axioms(output, names)
    dependencies = parse_dependencies(output, names, check_names)
    direct = parse_direct_inputs(output, names)
    for item in items:
        item["direct_cited_input"] = direct[item["name"]]
    rows = [
        dict(
            item,
            qualified_name=NAMESPACE + "." + item["name"],
            file=str(STATEMENTS.relative_to(PROJECT)),
            axioms=sorted(axioms[item["name"]]),
            checks=sorted(dependencies[item["name"]][1]),
            status=classify(
                axioms[item["name"]],
                reviewed,
                item["direct_cited_input"],
                dependencies[item["name"]],
            ),
        )
        for item in items
    ]
    report, counts = render(rows, checks, omitted)
    claims_json = json.dumps(
        {
            "library": LIB,
            "namespace": NAMESPACE,
            "counts": counts,
            "claims": rows,
            "computer_checks": checks,
            "not_formalized": omitted,
        },
        indent=2,
        ensure_ascii=False,
    ) + "\n"
    write_if_changed(PROJECT / "AUDIT.md", report)
    write_if_changed(PROJECT / "CLAIMS.json", claims_json)
    print("AUDIT: " + json.dumps(counts, sort_keys=True))
    if counts.get("VIOLATION"):
        fail("VIOLATION rows present")


def main_test():
    sample = (
        "/-- Formula | bound. -/\n"
        "theorem foo' : True := by trivial\n"
        "/-- external. -/\n"
        "theorem quote : True := Cited.input\n"
        "/-! ## NOT stated\n"
        "(N1) [library] scope note.\n"
        "-/\n"
        "end ConicMIP.Paper\n"
    )
    rows = parse_statements(sample)
    assert [r["name"] for r in rows] == ["foo'", "quote"]
    assert rows[1]["direct_cited_input"] == CITED + "input"
    assert parse_not_stated(sample)[0]["status"] == "NOT-FORMALIZED"
    assert parse_not_stated("theorem foo : True := by trivial\n") == []
    cc = "/-- COMPUTER-CHECKED: script. NOT proved in Lean. -/\ndef CheckA : Prop := True\n"
    assert parse_checks(cc)[0]["name"] == CHECKS + "CheckA"
    names = ["foo'", "quote"]
    out = (
        "'ConicMIP.Paper.foo'' depends on axioms: [propext,\n Classical.choice]\n"
        "'ConicMIP.Paper.quote' depends on axioms: [ConicMIP.Cited.input]"
    )
    got = parse_axioms(out, names)
    allow = {CITED + "input"}
    assert classify(got["foo'"], allow) == "PROVED"
    assert classify(got["quote"], allow, CITED + "input") == "CITED"
    assert classify(got["quote"], allow) == "PROVED-FROM-CITED"
    check = CHECKS + "CheckA"
    assert classify({"propext"}, allow, dependencies=({check}, {check})) == "PROVED-GIVEN " + check
    assert classify({CITED + "input"}, allow, dependencies=({check}, {check})).startswith("PROVED-GIVEN ")
    assert classify(set(), allow, dependencies=({check}, set())) == "VIOLATION"
    for bad in ({"evil"}, {"evil", "sorryAx"}, {CITED + "not_reviewed"}, {CITED + "Temp.x"}):
        assert classify(bad, allow) == "VIOLATION"
    assert classify({"sorryAx"}, allow) == "OPEN"
    parsed = parse_dependencies("CONICMIPCHECK|foo'|||END\nCONICMIPCHECK|quote|" + check + "|" + check + "|END", names, {check})
    assert parsed["quote"] == ({check}, {check})
    assert "theorem" not in mask_comments('/- outer /- theorem -/ more -/ "theorem"')
    try:
        parse_not_stated("/-! ## NOT stated\n(N1) missing kind\n-/")
    except SystemExit:
        pass
    else:
        raise AssertionError("bad registry accepted")
    for bad in [
        "theorem foo : True := by trivial\n theorem hidden : True := by trivial",
        "lemma hidden : True := by trivial",
    ]:
        try:
            parse_statements(bad)
        except SystemExit:
            pass
        else:
            raise AssertionError("unsupported declaration accepted")
    for row in rows:
        row.update(status="PROVED", axioms=[])
    report, counts = render(rows, [], parse_not_stated(sample))
    assert "Formula \\| bound." in report and counts["NOT-FORMALIZED"] == 1
    with tempfile.TemporaryDirectory(prefix="conicmip-audit-test-") as td:
        target = Path(td) / "OUT.md"
        write_if_changed(target, "abc\n")
        mtime1 = target.stat().st_mtime_ns
        write_if_changed(target, "abc\n")
        assert target.stat().st_mtime_ns == mtime1
        write_if_changed(target, "def\n")
        assert target.read_text(encoding="utf-8") == "def\n"
    print("PASS: audit parser, statuses, check metadata, citation rejection, registry, write-if-changed, and Markdown cells")


if __name__ == "__main__":
    if sys.argv[1:] == ["--test"]:
        main_test()
    elif not sys.argv[1:]:
        main_audit()
    else:
        fail("usage: scripts/audit.py [--test]")
