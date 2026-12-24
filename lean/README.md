<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-03-000061](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000061&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 3, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_unbounded-integers-conic-mip/
<!-- LIVE-LINKS-END -->

# Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds: formalization in Lean 4

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_unbounded-integers-conic-mip).

All 35 formalized declarations in `ConicMIP.Paper` are proved unconditionally in Lean 4 from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom axioms and zero external hypotheses:

- **Theorem 3.1(a) (`thm_four_way_mip_a`, `mip_hierarchy_inclusions`, `witness_disk_not_in_mip_lp`, `witness_S3_not_in_mip_socp`, `witness_Kexp_not_in_mip_psd`):** strict four-way separation `MIP-LP_{B=∞} ⊂neq MIP-SOCP_{B=∞} ⊂neq MIP-PSD_{B=∞} ⊂neq MIP-CONVEX_{B=∞}` witnessed by the unit disk `D₂`, the `3 × 3` density-matrix spectrahedron `S₃` (in both `3 × 3` matrix space and `ℝ⁵`), and the truncated exponential epigraph `K_exp`, including self-contained Lean proofs of the moment-curve SOC-rank consequence of Fawzi (2019, Theorem 3) (`step_fawzi_soc_rank_unbounded`), compact-slice nonnegative affine representation on `L₃^m` (`step_soc_facial_duality`), and Tarski–Seidenberg real coordinate-projection closure (`step_tarski_seidenberg_proj`).
- **Theorem 3.1(b) (`thm_four_way_mip_b`, `thm_four_way_mip_b_tightness`, `cor_sphere_not_mip_convex`):** quantitative `MIP-CONVEX_{B=∞}` integer-variable lower bound `k ≥ max((1 - H₂(4δ)) n, ((n - 1)/2) log₂(1/δ) - (3n - 2))` for `δ`-Hausdorff approximation of `S^{n-1}` (`n ≥ 2`, `δ ∈ (0, 1/16)`), matching upper-bound tightness rate `k ≤ ((n - 1)/2) log₂(1/δ) + c n` (`δ ∈ (0, 1/4]`, proved via binary-indexed convex tangent disks), and exact non-representability `S^{n-1} ∉ MIP-CONVEX_{B=∞}` for `n ≥ 2`.
- **Lemma 4.1 (`lem_sperner_fibers`, `step_extreme_ray_support_antichain`):** projection-cone extreme-ray supports form a Sperner antichain of size at most `binom(f, ⌊f/2⌋) < 2^f`, yielding for fixed `(A, E)` a finite unit normal set `N` (independent of `k, C, b, y`) covering every nonempty fiber `Q_y` whose cardinality bound `|N| ≤ binom(f, ⌊f/2⌋) < 2^f` is independent of `s_cont` as well.
- **Theorem 4.2(a)–(c) (`thm_miplp_collapse_a`, `thm_miplp_collapse_a_ngon`, `thm_miplp_collapse_b`, `thm_miplp_collapse_c`, `cor_miplp_collapse_c_asymptotic`):** every compact convex body `K ⊂ ℝ^n` (`n ≥ 2`) directly represented by an `f`-inequality unbounded-integer `MIP-LP` is a polytope with at most `binom(f, ⌊f/2⌋)` facets, forcing `f > log₂ N` for the regular `N`-gon, `f > ((n - 1)/2) log₂((1 + ε)²/(2ε + ε²)) + 1 ≥ ((n - 1)/2) log₂(1/(2ε)) + 1` for `B₂^n`, and `f > ((n - 1)/r) log₂(2(1 + ε)/(rε)) - (2n - 1)` (hence `f = Ω_p(n log(1/ε))`) for all `B_p^n` (`1 < p < ∞`), including self-contained proofs of the spherical-cap sine-power integral bound and the finite real coordinate `ℓ_r` Clarkson inequality for `r ≥ 2`.
- **Section 2 and Section 5 claims (`proj_convex_preserves_convex`, `cont_hierarchy_inclusions`, `rem_conv_miplp_unbounded_facets`):** projection stability of `MIP-CONVEX_{B=∞}`, continuous hierarchy inclusions, and an explicit fixed-inequality-count (`f = 8`) family whose finite-set outer fiber convex hulls are compact convex polytopes with at least `M + 1` distinct facets for arbitrary `M`.

The [reading guide](WHAT_TO_READ.md) lists each declaration, its proof file, any proof-method differences, and how the library was checked.

## How to verify

Install Git, Python 3, ripgrep (`rg`), and [elan](https://github.com/leanprover/elan). From the `lean/` directory, fetch prebuilt Mathlib artifacts once with `lake exe cache get` (if not already present) and run:

```sh
./scripts/check.sh
```

The command builds the project, runs the source-policy scan, and regenerates the axiom audit directly from Lean. Its last line is:

```text
PASS: project builds; source policy passes; all declarations proved from standard axioms alone.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
