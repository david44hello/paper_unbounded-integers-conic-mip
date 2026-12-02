# Comparing the Lean statements

The challenge in `ConicMIP/Paper/Challenge.lean` states all 35 formalized declarations of `ConicMIP.Paper` (Section 2 continuous and MIP hierarchy inclusions, Theorem 3.1(a)–(b) with their formalized supporting steps and tightness rate, the exact-sphere corollary, Lemma 4.1, Theorem 4.2(a)–(c) with its regular `N`-gon and asymptotic `ℓ_p` corollaries and supporting steps, and the Section 5 finite-hull facet remark; the printed polytope-boundary tightness sketch is noted in `lean/AUDIT_NOTES.md` as an alternative route not formalized). Each challenge theorem has an open proof (`sorry`), and the challenge module imports strictly `ConicMIP.Defs.*` and Mathlib (zero proof modules). The solution in `lean/` supplies complete proofs depending strictly on Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

To run the comparison on Linux with Git, elan, and bubblewrap, start at the root of the checked-out repository:

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp comparator/ConicMIP/Paper/Challenge.lean "$comparison_dir/ConicMIP/Paper/Challenge.lean"
cp comparator/comparator.json "$comparison_dir/comparator.json"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json --paranoid
```

Lake compares all 35 declarations and checks the solution across all bundled kernels. A successful run ends with `Your solution is okay!`.

To verify with an external `nanoda 0.4.32` binary instead of the bundled `nanoda`, keep `enable_nanoda` omitted (or set `"enable_nanoda": false`) in a copy of `comparator.json`, add the `external_kernels` entry:

```json
"external_kernels": {
  "nanoda": ["<path-to-nanoda-0.4.32-binary>"]
}
```

and run `lake --no-cache comparator --config=<that-config.json>` inside `$comparison_dir`; a successful run likewise ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
