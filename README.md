# Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.02`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDF and LaTeX source lives on `main` and at the Zenodo/Hexagon links below).

## Paper (v2.00)

- Hexagon: https://hexagonmath.org/2612.00099
- Zenodo (all versions): https://doi.org/10.5281/zenodo.24716510
- Zenodo (version 2.00): https://doi.org/10.5281/zenodo.24736170

## Contents

- [lean/](lean/) — the Lean 4 formalization of *Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds*, plus the Palomar Registry metadata (`formalization.yaml`), challenge (`RegistryChallenge.lean`), solution (`RegistrySolution.lean`), and comparator config (`comparator.json`). Start with [lean/README.md](lean/README.md).
- [comparator/](comparator/) — the Lean statements with their proofs left out, and the setup that checks that the proof in `lean/` proves exactly these statements. Its README gives the one command.

## License

Copyright (C) Dave Goel 2026--now. All files in this snapshot are licensed under the Apache License, Version 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
