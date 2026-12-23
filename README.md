# Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Paper (v4)

- **PDF (v4, 10 pages):** [paper/Goel_Unbounded_Integers_Conic_MIP_v4.pdf](paper/Goel_Unbounded_Integers_Conic_MIP_v4.pdf)
- **LaTeX source (v4):** [tex/Goel_Unbounded_Integers_Conic_MIP_v4.tex](tex/Goel_Unbounded_Integers_Conic_MIP_v4.tex)
- **Permanent record:** https://mathpreprints.org/EBXRO.AGOYO
- **Hexagon:** https://hexagonmath.org/2612.00099
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24716510
- **Zenodo (v4):** https://doi.org/10.5281/zenodo.25551808
- **Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/main/timestamps)
## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-03-000061` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000061&version=1 registers 11 selected statements, covering Theorems 3.1 and 4.2, the sphere non-representability corollary, Lemma 4.1, and the outer-convex-hull remark of Section 5, on tag https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/v2.02/lean ). All 35 checked statements (Theorems 3.1 and 4.2, the sphere non-representability corollary, Lemma 4.1, the outer-convex-hull remark of Section 5, and selected supporting statements from Sections 3–5) are proved unconditionally using only Lean's three standard axioms.

## What is in this repository

- `paper/` — frozen PDF of the paper (`Goel_Unbounded_Integers_Conic_MIP_v4.pdf`, v4, 10 pages).
- `tex/` — public LaTeX source (`Goel_Unbounded_Integers_Conic_MIP_v4.tex` and `figures/`, v4).
- [lean/](lean/) — the Lean 4 formalization of *Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds* (pinned at tag [`v2.00`](https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/v2.00/lean)). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.
- `SHA256SUMS` — SHA-256 checksums for the tracked repository files.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026–present. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (39 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 17:40:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980959** (`2026-12-20 17:44:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:35:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981278** (`2026-12-23 05:17:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
