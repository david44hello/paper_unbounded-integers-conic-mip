# Reading Guide

This guide maps the 35 formalized declarations of *Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds* in [Statements.lean](ConicMIP/Paper/Statements.lean) to their proof modules under `ConicMIP/Proofs/`. All 35 declarations are proved from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms, zero external hypotheses, and zero computer-checked gaps.

## Main results and supporting declarations

| Paper claim | Declaration in `ConicMIP.Paper` | Proof file | Assumptions |
|---|---|---|---|
| Section 2: continuous auxiliary projection stability | `proj_convex_preserves_convex` | [HierarchyBasics.lean](ConicMIP/Proofs/HierarchyBasics.lean) | Standard axioms alone. |
| Section 2: continuous (`k = 0`) hierarchy inclusions | `cont_hierarchy_inclusions` | [HierarchyBasics.lean](ConicMIP/Proofs/HierarchyBasics.lean) | Standard axioms alone. |
| Theorem 3.1(a): `MIP` conic hierarchy inclusions | `mip_hierarchy_inclusions` | [HierarchyBasics.lean](ConicMIP/Proofs/HierarchyBasics.lean) | Standard axioms alone. |
| Theorem 3.1(a): `D₂` membership, extreme-point finiteness, and `D₂ ∉ MIP-LP` | `witness_disk_in_socp_and_compact_convex`, `step_polyhedron_extreme_points_finite`, `witness_disk_not_in_mip_lp` | [HierarchyBasics.lean](ConicMIP/Proofs/HierarchyBasics.lean) | Standard axioms alone. |
| Theorem 3.1(a): `S₃` membership (matrix and `ℝ⁵` forms) | `witness_S3_in_psd_and_compact_convex` | [HierarchyBasics.lean](ConicMIP/Proofs/HierarchyBasics.lean) | Standard axioms alone. |
| Theorem 3.1(a): Lorentz tower reduction, moment-curve scaling, compact-slice `L₃^m` nonnegative affine representation, moment-curve SOC-rank bound (Fawzi 2019 Thm 3 consequence), and `S₃ ∉ MIP-SOCP` | `step_lorentz_tower_reduction`, `step_moment_curve_scaling`, `step_soc_facial_duality`, `step_fawzi_soc_rank_unbounded`, `witness_S3_not_in_mip_socp` | [FawziSOC.lean](ConicMIP/Proofs/FawziSOC.lean) | Standard axioms alone. |
| Theorem 3.1(a): `K_exp` membership | `witness_Kexp_in_convex_and_compact_convex` | [HierarchyBasics.lean](ConicMIP/Proofs/HierarchyBasics.lean) | Standard axioms alone. |
| Theorem 3.1(a): Tarski–Seidenberg one-variable real coordinate-projection closure | `step_tarski_seidenberg_proj` | [TarskiQE.lean](ConicMIP/Proofs/TarskiQE.lean) | Standard axioms alone. |
| Theorem 3.1(a): PSD charpoly semialgebraicity, boundary polynomial annihilation, `e^x` transcendence, and `K_exp ∉ MIP-PSD` | `step_psd_charpoly_semialgebraic`, `step_closed_semialgebraic_boundary_poly`, `step_exp_transcendental_on_interval`, `witness_Kexp_not_in_mip_psd` | [KExpSeparation.lean](ConicMIP/Proofs/KExpSeparation.lean) | Standard axioms alone. |
| Theorem 3.1(a): full bundled four-way separation | `thm_four_way_mip_a` | [Statements.lean](ConicMIP/Paper/Statements.lean) | Standard axioms alone. |
| Theorem 3.1(b): approximate parity-midpoint lemma, binary Gilbert–Varshamov, annular volume packing, combined lower bound, uniform tightness rate, and exact sphere corollary (`n ≥ 2`) | `lem_approx_parity_midpoint`, `step_binary_gilbert_varshamov`, `step_annular_volume_packing`, `thm_four_way_mip_b`, `thm_four_way_mip_b_tightness`, `cor_sphere_not_mip_convex` | [ParityMidpoint.lean](ConicMIP/Proofs/ParityMidpoint.lean) | Standard axioms alone. |
| Lemma 4.1: extreme-ray support Sperner antichain and fixed normal set for all fibers (`|N|` bound independent of `s_cont`) | `step_extreme_ray_support_antichain`, `lem_sperner_fibers` | [SpernerFibers.lean](ConicMIP/Proofs/SpernerFibers.lean) | Standard axioms alone. |
| Theorem 4.2(a): direct `MIP-LP` collapse to polytope with `≤ binom(f, ⌊f/2⌋)` facets and regular `N`-gon bound | `thm_miplp_collapse_a`, `thm_miplp_collapse_a_ngon` | [MipLPCollapse.lean](ConicMIP/Proofs/MipLPCollapse.lean) | Standard axioms alone. |
| Theorem 4.2(b)–(c): spherical-cap integral bound, `B₂^n` lower bound, finite real coordinate `ℓ_r` Clarkson inequality, `B_p^n` lower bound, and asymptotic `Ω_p(n log(1/ε))` corollary | `step_spherical_cap_integral_bound`, `thm_miplp_collapse_b`, `step_clarkson_inequality`, `thm_miplp_collapse_c`, `cor_miplp_collapse_c_asymptotic` | [BallBarriers.lean](ConicMIP/Proofs/BallBarriers.lean) | Standard axioms alone. |
| Section 5: finite-set outer fiber convex hulls as compact convex polytopes with `≥ M + 1` distinct facets for some fixed `f ≥ 1` (witnessed internally with `f = 8`) | `rem_conv_miplp_unbounded_facets` | [ConvexHullFacets.lean](ConicMIP/Proofs/ConvexHullFacets.lean) | Standard axioms alone. |

## Proof-method differences from the printed proofs

Detailed proof-method and scope notes are recorded in [AUDIT_NOTES.md](AUDIT_NOTES.md). Summary:

- **Theorem 4.2(a):** Proved in [MipLPCollapse.lean](ConicMIP/Proofs/MipLPCollapse.lean) via Baire category, minimal active face sets, and supporting hyperplanes on `∂K`, rather than `(n-1)`-dimensional Hausdorff measure bi-Lipschitz elimination.
- **Lemma 4.1:** Proved in [SpernerFibers.lean](ConicMIP/Proofs/SpernerFibers.lean) via inclusion-minimal support induction + Sperner's theorem and Fourier–Motzkin induction on `s_cont`, without external Minkowski–Weyl dependencies.
- **Theorem 4.2(b):** Proved in [BallBarriers.lean](ConicMIP/Proofs/BallBarriers.lean) via solid spherical cone sector Lebesgue volume, Householder reflection, Fubini's theorem, and an FTC slice identity linking to the exact printed sine-power integral inequality (`step_spherical_cap_integral_bound`).
- **Theorem 3.1(b) tightness rate:** Proved in [ParityMidpoint.lean](ConicMIP/Proofs/ParityMidpoint.lean) via binary-indexed convex tangent disks over a maximal `√(2δ)`-separated net on `S^{n-1}`, yielding explicit uniform constant `c = 5`; the printed polytope-boundary sketch is an alternative route outside this proof.
- **Fawzi moment-curve SOC rank & `L₃^m` compact-slice representation:** Proved from scratch in [FawziSOC.lean](ConicMIP/Proofs/FawziSOC.lean) in the exact forms used for Theorem 3.1(a).
- **Tarski–Seidenberg real coordinate-projection closure:** Proved from scratch via the Cohen–Hörmander sign-table algorithm in [TarskiQE.lean](ConicMIP/Proofs/TarskiQE.lean) and iterated in [KExpSeparation.lean](ConicMIP/Proofs/KExpSeparation.lean).
- **Finite real coordinate `ℓ_r` Clarkson inequality (`r ≥ 2`):** Proved from scratch in [BallBarriers.lean](ConicMIP/Proofs/BallBarriers.lean).
- **Outer convex-hull polytopes with arbitrarily many facets:** Proves existence of a fixed `f ≥ 1` (instantiated internally at `f = 8` via finite Fibonacci Cassini lattice sets in [ConvexHullFacets.lean](ConicMIP/Proofs/ConvexHullFacets.lean)), exposing `R.set.Finite` and `M + 1` distinct unit-normal exposed-face facets.

## Checking the proof library

The [verification command](README.md#how-to-verify) builds the library, runs the conservative source-policy scan, confirms olean freshness via `lake --no-build`, and regenerates [AUDIT.md](AUDIT.md) and [CLAIMS.json](CLAIMS.json) directly from Lean's `#print axioms` and elaborated-signature inspection.

The [comparator](../comparator/README.md) compares all 35 declarations of `ConicMIP.Paper` against the independent minimal-mode open-proof challenge in `comparator/ConicMIP/Paper/Challenge.lean` (importing strictly `ConicMIP.Defs.*` and Mathlib), permitting only Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

On this release tree (Lean `v4.35.0`, peak single-module build RSS `3.55 GiB` on `FawziSOC.lean`), all release checks completed cleanly with zero errors and only the three standard axioms (`propext`, `Quot.sound`, `Classical.choice`):

- **`./scripts/check.sh` from a clean build:** `PASS` (`35/35` `PROVED`, `0` `OPEN`, `0` `CITED`, `0` `VIOLATION`; clean working tree afterwards).
- **`./scripts/kernel_replay.sh`:** `PASS` across all 15 library modules (`leanchecker` olean replay) and all 6 independent export checkers (`leanchecker --from-export`, `leanchecker-paranoid --from-export`, `lean4lean --import`, `nanoda`, `con-leche --verified`, `con-ron --verified`) on the 51,473-record transitive declaration export (SHA-256 `85cfdf983c9c1fee2239384ccc827a60e13a67b66cb243bb2c9447c861b39066`).
- **`lake comparator` (all 35 declarations):** `Your solution is okay!` in standard mode (Lean default kernel), `--paranoid` mode (Lean paranoid kernel, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and Lean default kernel), and with external `nanoda 0.4.32` (configured via `external_kernels` as documented in [comparator/README.md](../comparator/README.md)).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
