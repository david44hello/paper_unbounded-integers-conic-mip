# Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds

Author: Dave Goel

## Paper (v2.00)

- Hexagon: https://hexagonmath.org/2612.00099
- Zenodo (all versions): https://doi.org/10.5281/zenodo.24716510
- Zenodo (version 2.00): https://doi.org/10.5281/zenodo.24736170

## What is in this repository

- `paper/` — frozen PDF of the paper (`unbounded_integers_conic_mip_v2.00.pdf`, v2.00).
- `tex/` — public LaTeX source (`main_focused.tex` and `figures/`, v2.00).
- [lean/](lean/) — the Lean 4 formalization of *Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds* (pinned at tag [`v2.00`](https://github.com/david44hello/paper_unbounded-integers-conic-mip/tree/v2.00/lean)). Its README says what is proved and how to verify it.
- [comparator/](comparator/) — the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.

## Licensing

- `paper/` and `tex/`: Copyright (C) Dave Goel 2026--now. All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
