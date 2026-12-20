# Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds

Author: Dave Goel (ORCID: https://orcid.org/0009-0008-7568-1943)

## Paper (v3, December 20, 2026)

- **PDF (v3, 10 pages):** [paper/Goel_Unbounded_Integers_Conic_MIP_v3.pdf](paper/Goel_Unbounded_Integers_Conic_MIP_v3.pdf)
- **LaTeX source (v3):** [tex/Goel_Unbounded_Integers_Conic_MIP_v3.tex](tex/Goel_Unbounded_Integers_Conic_MIP_v3.tex)
- **Hexagon:** https://hexagonmath.org/2612.00099
- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24716510
- **Zenodo (v3):** https://doi.org/10.5281/zenodo.25457732
- **Cryptographic timestamp proofs:** [timestamps](https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/main/timestamps)
- **Palomar Registry (`PALOMAR-2026-12-03-000061`):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000061&version=1 (registered from tag [`v2.02`](https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/v2.02/lean), covering 11 selected targets of Theorems 3.1 and 4.2 and Lemma 4.1)

Version v3 standardizes the front-page Lean verification wording and public chronology; the mathematics and Lean 4 formalization are unchanged. All 35 compared declarations are preserved at immutable tag [`v2.00`](https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/v2.00/lean), and the 11-target Palomar registration is anchored at immutable tag [`v2.02`](https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/v2.02/lean).

## What is in this repository

- `paper/` — frozen PDF of the paper (`Goel_Unbounded_Integers_Conic_MIP_v3.pdf`, v3, 10 pages).
- `tex/` — public LaTeX source (`Goel_Unbounded_Integers_Conic_MIP_v3.tex` and `figures/`, v3).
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
