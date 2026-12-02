-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Hull
public import ConicMIP.Defs.Cones
public import ConicMIP.Defs.Geometry
public import ConicMIP.Defs.DirectMipLP
public import ConicMIP.Defs.SOCRank
public import ConicMIP.Defs.Semialgebraic
public import ConicMIP.Proofs.HierarchyBasics
public import ConicMIP.Proofs.FawziSOC
public import ConicMIP.Proofs.TarskiQE
public import ConicMIP.Proofs.KExpSeparation
public import ConicMIP.Proofs.ParityMidpoint
public import ConicMIP.Proofs.SpernerFibers
public import ConicMIP.Proofs.MipLPCollapse
public import ConicMIP.Proofs.BallBarriers
public import ConicMIP.Proofs.ConvexHullFacets

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Formal Statements of Paper Claims

Formal statements of the numbered results, supporting steps, corollaries, and remarks
formalized for *Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds*.
-/

noncomputable section

namespace ConicMIP.Paper

open ConicMIP
open scoped Pointwise

/-! ## Section 2: Model and Preliminaries -/

/-- Section 2: Projecting out continuous auxiliary variables preserves convexity,
so adding continuous auxiliaries `z ∈ ℝ^{s_cont}` does not enlarge `MIP-CONVEX_{B=∞}`. -/
theorem proj_convex_preserves_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k s_cont : ℕ) (S : Set E)
    (h : ∃ Q : Set (E × (Fin k → ℝ) × (Fin s_cont → ℝ)), Convex ℝ Q ∧
      S = { x : E | ∃ (y : Fin k → ℤ) (z : Fin s_cont → ℝ), (x, intToReal y, z) ∈ Q }) :
    InMipConvexWith k S := by
  exact ConicMIP.Proofs.proj_convex_preserves_convex_proved k s_cont S h

/-- Section 2: The continuous (`k = 0`) hierarchy satisfies
`LP ⊆ SOCP ⊆ PSD ⊆ CONVEX`, and each continuous class embeds into its `MIP` class at `k = 0`. -/
theorem cont_hierarchy_inclusions {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    (InContLP S → InContSOCP S) ∧
    (InContSOCP S → InContPSD S) ∧
    (InContPSD S → InContConvex S) ∧
    (InContLP S → InMipLP S) ∧
    (InContSOCP S → InMipSOCP S) ∧
    (InContPSD S → InMipPSD S) ∧
    (InContConvex S → InMipConvex S) := by
  exact ConicMIP.Proofs.cont_hierarchy_inclusions_proved S

/-! ## Section 3: Theorem 3.1(a) — Four-Way Conic Hierarchy Separation -/

/-- Theorem 3.1(a) (inclusions): `MIP-LP_{B=∞} ⊆ MIP-SOCP_{B=∞} ⊆ MIP-PSD_{B=∞} ⊆ MIP-CONVEX_{B=∞}`
via `ℝ₊ = L₁` and the arrow-matrix embedding `L_d ↪ 𝕊₊^d`. -/
theorem mip_hierarchy_inclusions {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    (InMipLP S → InMipSOCP S) ∧
    (InMipSOCP S → InMipPSD S) ∧
    (InMipPSD S → InMipConvex S) := by
  exact ConicMIP.Proofs.mip_hierarchy_inclusions_proved S

/-- Theorem 3.1(a), witness 1 (membership): the unit disk `D₂` is a compact convex body in `SOCP`
(and hence in `MIP-SOCP_{B=∞}`). -/
theorem witness_disk_in_socp_and_compact_convex :
    CompactConvexBody UnitDisk ∧ InContSOCP UnitDisk ∧ InMipSOCP UnitDisk := by
  exact ConicMIP.Proofs.witness_disk_in_socp_and_compact_convex_proved

/-- Theorem 3.1(a), proof step (elementary polyhedron extreme points):
every polyhedron `P ⊂ ℝ^n` has finitely many extreme points, and for any `S ⊆ D₂`
every boundary point `u ∈ S ∩ S¹` is an extreme point of `S`. -/
theorem step_polyhedron_extreme_points_finite :
    (∀ {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))),
      IsPolyhedron P → (P.extremePoints ℝ).Finite) ∧
    (∀ S : Set (EuclideanSpace ℝ (Fin 2)), S ⊆ UnitDisk →
      S ∩ UnitSphere 2 ⊆ S.extremePoints ℝ) := by
  exact ConicMIP.Proofs.step_polyhedron_extreme_points_finite_proved

/-- Theorem 3.1(a), witness 1 (separation): `D₂ ∉ MIP-LP_{B=∞}`. -/
theorem witness_disk_not_in_mip_lp : ¬ InMipLP UnitDisk := by
  exact ConicMIP.Proofs.witness_disk_not_in_mip_lp_proved

/-- Theorem 3.1(a), witness 2 (membership): the `3 × 3` density-matrix spectrahedron `S₃`
is compact and convex (and a compact convex body in `ℝ⁵`) and lies in `PSD` (hence `MIP-PSD_{B=∞}`). -/
theorem witness_S3_in_psd_and_compact_convex :
    (IsCompact DensityMatrixS3 ∧ Convex ℝ DensityMatrixS3 ∧
      InContPSD DensityMatrixS3 ∧ InMipPSD DensityMatrixS3) ∧
    (CompactConvexBody DensityMatrixS3_R5 ∧
      InContPSD DensityMatrixS3_R5 ∧ InMipPSD DensityMatrixS3_R5) := by
  exact ConicMIP.Proofs.witness_S3_in_psd_and_compact_convex_proved

/-- Theorem 3.1(a), proof step (tower-of-variables reduction):
every Lorentz cone `L_{m+1}` lifts into `L₃^s` for a finite `s ≤ m + 1` with intermediate
variables bounded in absolute value by the apex coordinate `p.1`. -/
theorem step_lorentz_tower_reduction (m : ℕ) :
    ∃ (s : ℕ), s ≤ m + 1 ∧
      ∃ (L : AffineMap ℝ ((ℝ × (Fin m → ℝ)) × (Fin s → ℝ)) (Fin s → ℝ × (Fin 2 → ℝ))),
        ∀ p : ℝ × (Fin m → ℝ),
          p ∈ LorentzCone m ↔
            ∃ w : Fin s → ℝ, (∀ j, |w j| ≤ p.1) ∧ ∀ j, L (p, w) j ∈ LorentzCone 2 := by
  exact ConicMIP.Proofs.step_lorentz_tower_reduction_proved m

/-- Theorem 3.1(a), proof step (moment-curve scaling):
for `h > 0`, `T(a, h)` is invertible, satisfies `T(a, h) v(s) = v(a + s h)`,
and pulls back any dual PSD matrix `W` on `v(i) v(i)ᵀ` to `X₀(a + i h)` up to `1 + t_i² + t_i⁴`. -/
theorem step_moment_curve_scaling (a h : ℝ) (hh : 0 < h) (s : ℝ)
    (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : W.PosSemidef) :
    IsUnit (momentScaleMatrix a h).det ∧
    (momentScaleMatrix a h).mulVec (momentVec s) = momentVec (a + s * h) ∧
    let Tinv := (momentScaleMatrix a h)⁻¹
    let Wtilde := Tinv.transpose * W * Tinv
    Wtilde.PosSemidef ∧
    frobInner Wtilde (momentCurvePoint (a + s * h)) =
      frobInner W (momentMat s) / (1 + (a + s * h) ^ 2 + (a + s * h) ^ 4) := by
  exact ConicMIP.Proofs.step_moment_curve_scaling_proved a h hh s W hW

/-- Theorem 3.1(a), proof step (compact-slice nonnegative affine representation on `L₃^m`):
for any nonempty compact affine slice `C = L ∩ L₃^m` and affine functional `g ≥ 0` on `C`,
there exist `c ≥ 0` and `w ∈ L₃^m` such that `g(u) = ∑_j ⟨u_j, w_j⟩ + c` for all `u ∈ C`. -/
theorem step_soc_facial_duality (m : ℕ)
    (L : AffineSubspace ℝ (Fin m → ℝ × (Fin 2 → ℝ)))
    (g : AffineMap ℝ (Fin m → ℝ × (Fin 2 → ℝ)) ℝ)
    (C : Set (Fin m → ℝ × (Fin 2 → ℝ)))
    (hC_eq : C = (L : Set _) ∩ { u | ∀ j, u j ∈ LorentzCone 2 })
    (hC_ne : C.Nonempty) (hC_compact : IsCompact C)
    (hg_nonneg : ∀ u ∈ C, 0 ≤ g u) :
    ∃ (c : ℝ) (w : Fin m → ℝ × (Fin 2 → ℝ)),
      0 ≤ c ∧ (∀ j, w j ∈ LorentzCone 2) ∧
      ∀ u ∈ C, g u = (∑ j : Fin m, lorentzInner (u j) (w j)) + c := by
  exact ConicMIP.Proofs.step_soc_facial_duality_proved m L g C hC_eq hC_ne hC_compact hg_nonneg

/-- Theorem 3.1(a), proof step (moment-curve SOC-rank lower bound, Fawzi 2019 Theorem 3 consequence):
for every `m : ℕ`, there exists `N ≥ 1` such that for all `n ≥ N`, the moment-curve slack matrix
`A_n` (transposed with positive pair normalization) admits no exact `L₃^m` factorization. -/
theorem step_fawzi_soc_rank_unbounded (m : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ¬ HasL3Factorization (fawziSlackMatrix n) m := by
  exact ConicMIP.Proofs.step_fawzi_soc_rank_unbounded_proved m

/-- Theorem 3.1(a), witness 2 (separation): `S₃ ∉ MIP-SOCP_{B=∞}`
(both in `Matrix (Fin 3) (Fin 3) ℝ` and in its `ℝ⁵` trace-1 coordinates). -/
theorem witness_S3_not_in_mip_socp :
    ¬ InMipSOCP DensityMatrixS3 ∧ ¬ InMipSOCP DensityMatrixS3_R5 := by
  exact ConicMIP.Proofs.witness_S3_not_in_mip_socp_proved

/-- Theorem 3.1(a), witness 3 (membership): the truncated exponential epigraph `K_exp`
is a compact convex body in `CONVEX` (and hence in `MIP-CONVEX_{B=∞}`). -/
theorem witness_Kexp_in_convex_and_compact_convex :
    CompactConvexBody TruncatedExpEpigraph ∧
    InContConvex TruncatedExpEpigraph ∧
    InMipConvex TruncatedExpEpigraph := by
  exact ConicMIP.Proofs.witness_Kexp_in_convex_and_compact_convex_proved

/-- Theorem 3.1(a), proof step (PSD cone semialgebraicity):
a real symmetric `s × s` matrix `M` is positive semidefinite iff all coefficients
of `charpoly (-M)` are nonnegative; in particular `𝕊₊^s` is defined by finitely many
polynomial inequalities in the entries of `M`. -/
theorem step_psd_charpoly_semialgebraic (s : ℕ) (M : Matrix (Fin s) (Fin s) ℝ)
    (hSym : M.IsHermitian) :
    M.PosSemidef ↔ ∀ k : ℕ, 0 ≤ (Matrix.charpoly (-M)).coeff k := by
  exact ConicMIP.Proofs.step_psd_charpoly_semialgebraic s M hSym

/-- Theorem 3.1(a), proof step (Tarski–Seidenberg real coordinate-projection closure):
the one-coordinate projection of any semialgebraic set in `ℝ^{n+1}` to `ℝ^n` is semialgebraic. -/
theorem step_tarski_seidenberg_proj (n : ℕ) (S : Set (Fin (n + 1) → ℝ))
    (hS : IsSemialgebraic S) :
    IsSemialgebraic { x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S } := by
  exact ConicMIP.Proofs.step_tarski_seidenberg_proj_proved n S hS

/-- Theorem 3.1(a), proof step (boundary algebraic annihilation):
every nonempty semialgebraic subset of `ℝ²` with empty interior is contained in the
zero locus of some nonzero bivariate real polynomial `P ∈ ℝ[X₀, X₁] \ {0}`. -/
theorem step_closed_semialgebraic_boundary_poly (S : Set (Fin 2 → ℝ))
    (hS : IsSemialgebraic S) (hInt : interior S = ∅) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.eval x P = 0 := by
  exact ConicMIP.Proofs.step_closed_semialgebraic_boundary_poly S hS hInt

/-- Theorem 3.1(a), proof step (transcendence of `e^x` over `ℝ[x]` on an open interval):
no nonzero bivariate polynomial `P ∈ ℝ[X₀, X₁]` satisfies `P(x, e^x) = 0` for all `x ∈ (a, b)`. -/
theorem step_exp_transcendental_on_interval (a b : ℝ) (hab : a < b)
    (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    ∃ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, Real.exp x] P ≠ 0 := by
  exact ConicMIP.Proofs.step_exp_transcendental_on_interval a b hab P hP

/-- Theorem 3.1(a), witness 3 (separation): `K_exp ∉ MIP-PSD_{B=∞}`. -/
theorem witness_Kexp_not_in_mip_psd : ¬ InMipPSD TruncatedExpEpigraph := by
  exact ConicMIP.Proofs.witness_Kexp_not_in_mip_psd_of_ts ConicMIP.Proofs.step_tarski_seidenberg_proj_proved

/-- Theorem 3.1(a) (full statement): four-way strict separation
`MIP-LP_{B=∞} ⊂neq MIP-SOCP_{B=∞} ⊂neq MIP-PSD_{B=∞} ⊂neq MIP-CONVEX_{B=∞}`
witnessed by the explicit compact convex sets `D₂`, `S₃`, and `K_exp`. -/
theorem thm_four_way_mip_a :
    (∀ {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))),
      (InMipLP S → InMipSOCP S) ∧
      (InMipSOCP S → InMipPSD S) ∧
      (InMipPSD S → InMipConvex S)) ∧
    (CompactConvexBody UnitDisk ∧ InContSOCP UnitDisk ∧ ¬ InMipLP UnitDisk) ∧
    (CompactConvexBody DensityMatrixS3_R5 ∧ InContPSD DensityMatrixS3_R5 ∧
      ¬ InMipSOCP DensityMatrixS3_R5) ∧
    (IsCompact DensityMatrixS3 ∧ Convex ℝ DensityMatrixS3 ∧
      InContPSD DensityMatrixS3 ∧ ¬ InMipSOCP DensityMatrixS3) ∧
    (CompactConvexBody TruncatedExpEpigraph ∧ InContConvex TruncatedExpEpigraph ∧
      ¬ InMipPSD TruncatedExpEpigraph) := by
  refine ⟨fun S => mip_hierarchy_inclusions S,
      ⟨witness_disk_in_socp_and_compact_convex.1, witness_disk_in_socp_and_compact_convex.2.1,
        witness_disk_not_in_mip_lp⟩,
      ⟨witness_S3_in_psd_and_compact_convex.2.1, witness_S3_in_psd_and_compact_convex.2.2.1,
        witness_S3_not_in_mip_socp.2⟩,
      ⟨witness_S3_in_psd_and_compact_convex.1.1, witness_S3_in_psd_and_compact_convex.1.2.1,
        witness_S3_in_psd_and_compact_convex.1.2.2.1, witness_S3_not_in_mip_socp.1⟩,
      ⟨witness_Kexp_in_convex_and_compact_convex.1, witness_Kexp_in_convex_and_compact_convex.2.1,
        witness_Kexp_not_in_mip_psd⟩⟩

/-! ## Section 3: Theorem 3.1(b) — Approximate `MIP-CONVEX` Barrier on `S^{n-1}` -/

/-- Theorem 3.1(b), named proof step (Approximate parity-midpoint lemma):
if `X ⊆ ℝ^n` contains `M ≥ 2` points `x₁, ..., x_M` whose pairwise midpoints lie at
distance strictly greater than `2 δ` from `X`, then any `S ∈ MIP-CONVEX_{B=∞}` with `k`
integer variables satisfying `d_H(S, X) ≤ δ` obeys `M ≤ 2^k` (equivalently `k ≥ ⌈log₂ M⌉`). -/
theorem lem_approx_parity_midpoint {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ)
    (X S : Set (EuclideanSpace ℝ (Fin n))) (k M : ℕ) (hM : 2 ≤ M)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, x i ∈ X)
    (hmid : ∀ i j : Fin M, i < j →
      ENNReal.ofReal (2 * δ) < Metric.infEDist ((1 / 2 : ℝ) • (x i + x j)) X)
    (hS : InMipConvexWith k S) (hH : HausdorffLe S X δ) :
    M ≤ 2 ^ k ∧ Real.logb 2 (M : ℝ) ≤ (k : ℝ) := by
  exact ConicMIP.Proofs.lem_approx_parity_midpoint δ hδ X S k M hM x hx hmid hS hH

/-- Theorem 3.1(b), named proof step (Binary Gilbert–Varshamov lower bound):
for `n ≥ 2` and `δ ∈ (0, 1/16)`, `d_H(S, S^{n-1}) ≤ δ` forces `k ≥ (1 - H₂(4δ)) n`. -/
theorem step_binary_gilbert_varshamov (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : InMipConvexWith k S) (hH : HausdorffLe S (UnitSphere n) δ) :
    (1 - binaryEntropy (4 * δ)) * (n : ℝ) ≤ (k : ℝ) := by
  exact ConicMIP.Proofs.step_binary_gilbert_varshamov n hn δ hδ0 hδ1 k S hS hH

/-- Theorem 3.1(b), named proof step (Annular volume packing lower bound):
for `n ≥ 2` and `δ ∈ (0, 1/16)`, `d_H(S, S^{n-1}) ≤ δ` forces
`k ≥ ((n - 1) / 2) log₂(1 / δ) - (3 n - 2)`. -/
theorem step_annular_volume_packing (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : InMipConvexWith k S) (hH : HausdorffLe S (UnitSphere n) δ) :
    ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2) ≤ (k : ℝ) := by
  exact ConicMIP.Proofs.step_annular_volume_packing n hn δ hδ0 hδ1 k S hS hH

/-- Theorem 3.1(b) (full statement): quantitative approximate `MIP-CONVEX_{B=∞}` barrier
on `S^{n-1}` for all `n ≥ 2` and `δ ∈ (0, 1/16)`. -/
theorem thm_four_way_mip_b (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : InMipConvexWith k S) (hH : HausdorffLe S (UnitSphere n) δ) :
    max ((1 - binaryEntropy (4 * δ)) * (n : ℝ))
        (((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2)) ≤ (k : ℝ) := by
  exact ConicMIP.Proofs.thm_four_way_mip_b n hn δ hδ0 hδ1 k S hS hH

/-- Theorem 3.1(b), tightness rate:
there exists a universal constant `c > 0` such that for every `n ≥ 2` and every `δ ∈ (0, 1/4]`,
there exists a set `S ∈ MIP-CONVEX_{B=∞}` using `k ≤ ((n - 1) / 2) log₂(1 / δ) + c n`
integer variables with `d_H(S, S^{n-1}) ≤ δ` (proved via binary-indexed convex tangent disks). -/
theorem thm_four_way_mip_b_tightness :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∃ (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))),
        InMipConvexWith k S ∧
        HausdorffLe S (UnitSphere n) δ ∧
        (k : ℝ) ≤ ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) + c * (n : ℝ) := by
  exact ConicMIP.Proofs.thm_four_way_mip_b_tightness

/-- Figure 1(a) background remark: the exact sphere `S^{n-1} ∉ MIP-CONVEX_{B=∞}` for `n ≥ 2`. -/
theorem cor_sphere_not_mip_convex (n : ℕ) (hn : 2 ≤ n) :
    ¬ InMipConvex (UnitSphere n) := by
  exact ConicMIP.Proofs.cor_sphere_not_mip_convex n hn

/-! ## Section 4: Lemma 4.1 and Theorem 4.2 — Sperner Antichains and Direct `MIP-LP` Collapse -/

/-- Lemma 4.1, proof step (Sperner antichain of extreme-ray supports):
distinct extreme rays of `P_E` have incomparable supports in `Finset (Fin f)`,
so there is a finite set of at most `binom(f, ⌊f/2⌋) < 2^f` extreme-ray generators
whose nonnegative combinations span all of `P_E`. -/
theorem step_extreme_ray_support_antichain (f s_cont : ℕ) (hf : 1 ≤ f)
    (E : Matrix (Fin f) (Fin s_cont) ℝ) :
    ∃ G : Finset (Fin f → ℝ),
      G.card ≤ Nat.choose f (f / 2) ∧
      G.card < 2 ^ f ∧
      (∀ g ∈ G, IsExtremeRayVec E g) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ¬ (posSupport g₁ ⊆ posSupport g₂)) ∧
      ∀ lam ∈ ProjectionCone E,
        ∃ coeff : (Fin f → ℝ) → ℝ, (∀ g ∈ G, 0 ≤ coeff g) ∧
          ∀ i : Fin f, lam i = ∑ g ∈ G, coeff g * g i := by
  exact ConicMIP.Proofs.step_extreme_ray_support_antichain f s_cont hf E

/-- Lemma 4.1 (Projection-cone Sperner antichain bound on all fibers):
for every `f ≥ 1` and fixed matrices `A, E`, there is a fixed finite set of unit normals
`N ⊂ S^{n-1}` (independent of `k, C, b, y`) of size `|N| ≤ binom(f, ⌊f/2⌋) < 2^f`
(independent also of `s_cont`) such that every nonempty fiber `Q_y` is a finite
intersection of halfspaces `{x : ⟪ν, x⟫ ≤ β_{ν, y}}` with `ν ∈ N`. -/
theorem lem_sperner_fibers (n f s_cont : ℕ) (hf : 1 ≤ f)
    (A : Matrix (Fin f) (Fin n) ℝ) (E : Matrix (Fin f) (Fin s_cont) ℝ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ ν ∈ N, ‖ν‖ = 1) ∧
      N.card ≤ Nat.choose f (f / 2) ∧
      N.card < 2 ^ f ∧
      ∀ (k : ℕ) (C : Matrix (Fin f) (Fin k) ℝ) (b : Fin f → ℝ) (y : Fin k → ℤ),
        (DirectMipLPRepr.mk A C E b).fiber y |>.Nonempty →
        ∃ β : EuclideanSpace ℝ (Fin n) → ℝ,
          (DirectMipLPRepr.mk A C E b).fiber y =
            ⋂ ν ∈ N, { x | inner ℝ ν x ≤ β ν } := by
  exact ConicMIP.Proofs.lem_sperner_fibers n f s_cont hf A E

/-- Theorem 4.2(a) (Collapse to a polytope):
every compact convex body `K ⊂ ℝ^n` (`n ≥ 2`) directly represented by an `f`-inequality
unbounded-integer `MIP-LP` (`f ≥ 1`, arbitrary `k, s_cont`) is a convex polytope with
at most `binom(f, ⌊f/2⌋)` facets. -/
theorem thm_miplp_collapse_a (n : ℕ) (hn : 2 ≤ n) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : CompactConvexBody K) (hR : HasDirectMipLPRepr f k s_cont K) :
    IsPolytopeWithAtMostFacets K (Nat.choose f (f / 2)) := by
  exact ConicMIP.Proofs.thm_miplp_collapse_a n hn f k s_cont hf K hK hR

/-- Theorem 4.2(a), corollary (Regular `N`-gon):
directly representing the regular `N`-gon `P_N ⊂ ℝ²` (`N ≥ 3`) requires `f > log₂ N`. -/
theorem thm_miplp_collapse_a_ngon (N : ℕ) (hN : 3 ≤ N) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (hR : HasDirectMipLPRepr f k s_cont (RegularNGon N)) :
    Real.logb 2 (N : ℝ) < (f : ℝ) := by
  exact ConicMIP.Proofs.thm_miplp_collapse_a_ngon N hN f k s_cont hf hR

/-- Theorem 4.2(b), proof step (Spherical-cap sine-power integral bound):
for `n ≥ 2` and `α ∈ [0, π/2]`,
`(∫_0^α sin^{n-2} θ dθ) / (2 ∫_0^{π/2} sin^{n-2} θ dθ) ≤ (1/2) (sin α)^{n-1}`. -/
theorem step_spherical_cap_integral_bound (n : ℕ) (hn : 2 ≤ n) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) :
    (∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ (n - 2)) /
      (2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (n - 2)) ≤
    (1 / 2 : ℝ) * (Real.sin α) ^ (n - 1) := by
  exact ConicMIP.Proofs.step_spherical_cap_integral_bound n hn α hα0 hα1

/-- Theorem 4.2(b) (Euclidean ball `B₂^n` lower bound):
for `n ≥ 2`, `ε ∈ (0, 1)`, and any compact convex body `K` directly represented by an
`f`-inequality unbounded-integer `MIP-LP` with `B₂^n ⊆ K ⊆ (1 + ε) B₂^n`,
`f > ((n - 1) / 2) log₂((1 + ε)² / (2ε + ε²)) + 1 ≥ ((n - 1) / 2) log₂(1 / (2ε)) + 1`. -/
theorem thm_miplp_collapse_b (n : ℕ) (hn : 2 ≤ n) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : CompactConvexBody K) (hR : HasDirectMipLPRepr f k s_cont K)
    (hInner : UnitL2Ball n ⊆ K)
    (hOuter : K ⊆ (1 + ε) • UnitL2Ball n) :
    ((n : ℝ) - 1) / 2 * Real.logb 2 ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) + 1 < (f : ℝ) ∧
    ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / (2 * ε)) + 1 ≤
      ((n : ℝ) - 1) / 2 * Real.logb 2 ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) + 1 := by
  exact ConicMIP.Proofs.thm_miplp_collapse_b n hn f k s_cont hf ε hε0 hε1 K hK hR hInner hOuter

/-- Theorem 4.2(c), proof step (finite real coordinate `ℓ_r` Clarkson inequality for `r ≥ 2`):
`‖(u + v)/2‖_r^r + ‖(u - v)/2‖_r^r ≤ (‖u‖_r^r + ‖v‖_r^r) / 2`. -/
theorem step_clarkson_inequality {n : ℕ} (r : ℝ) (hr : 2 ≤ r)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (lpNorm r ((1 / 2 : ℝ) • (u + v))) ^ r + (lpNorm r ((1 / 2 : ℝ) • (u - v))) ^ r ≤
      ((lpNorm r u) ^ r + (lpNorm r v) ^ r) / 2 := by
  exact ConicMIP.Proofs.step_clarkson_inequality r hr u v

/-- Theorem 4.2(c) (All `ℓ_p`-balls `B_p^n`, `1 < p < ∞`):
with `q = p / (p - 1)`, `r = max(p, q)`, and `ε ∈ (0, 2 / (r * 4^r)]`,
any direct `f`-inequality `MIP-LP` body `K` with `B_p^n ⊆ K ⊆ (1 + ε) B_p^n` obeys
`f > ((n - 1) / r) log₂(2(1 + ε) / (r ε)) - (2n - 1)`. -/
theorem thm_miplp_collapse_c (n : ℕ) (hn : 2 ≤ n) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (p : ℝ) (hp : 1 < p)
    (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 2 / (max p (p / (p - 1)) * (4 : ℝ) ^ (max p (p / (p - 1)))))
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : CompactConvexBody K) (hR : HasDirectMipLPRepr f k s_cont K)
    (hInner : UnitLpBall n p ⊆ K)
    (hOuter : K ⊆ (1 + ε) • UnitLpBall n p) :
    let r := max p (p / (p - 1))
    ((n : ℝ) - 1) / r * Real.logb 2 (2 * (1 + ε) / (r * ε)) - (2 * (n : ℝ) - 1) < (f : ℝ) := by
  exact ConicMIP.Proofs.thm_miplp_collapse_c n hn f k s_cont hf p hp ε hε0 hε1 K hK hR hInner hOuter

/-- Abstract / Table 1 / Figure 1(b) asymptotic corollary of Theorem 4.2(c):
for every `1 < p < ∞`, there exist `c_p > 0` and `ε_p > 0` such that for all `n ≥ 2` and
`ε ∈ (0, ε_p]`, every direct `f`-inequality `MIP-LP` body `K` with
`B_p^n ⊆ K ⊆ (1 + ε) B_p^n` satisfies `f ≥ c_p * n * log₂(1 / ε)`. -/
theorem cor_miplp_collapse_c_asymptotic (p : ℝ) (hp : 1 < p) :
    ∃ (c_p ε_p : ℝ), 0 < c_p ∧ 0 < ε_p ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (f k s_cont : ℕ), 1 ≤ f →
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_p →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        CompactConvexBody K → HasDirectMipLPRepr f k s_cont K →
        UnitLpBall n p ⊆ K → K ⊆ (1 + ε) • UnitLpBall n p →
        c_p * (n : ℝ) * Real.logb 2 (1 / ε) ≤ (f : ℝ) := by
  exact ConicMIP.Proofs.cor_miplp_collapse_c_asymptotic p hp

/-! ## Section 5: Discussion Remark on Outer Convex Hulls -/

/-- Section 5 (Discussion): Unlike direct representations (Theorem 4.2), discrete fiber
convex hulls `conv(⋃_y Q_y)` of finite lattice sets can be compact convex polytopes with
at least `M + 1` distinct unit-normal exposed-face facets even for fixed inequality count `f`. -/
theorem rem_conv_miplp_unbounded_facets :
    ∃ f : ℕ, 1 ≤ f ∧ ∀ M : ℕ,
      ∃ (k s_cont : ℕ) (R : DirectMipLPRepr 2 f k s_cont),
        R.set.Finite ∧
        CompactConvexBody (convexHull ℝ R.set) ∧
        (∃ ν : Fin (M + 1) → EuclideanSpace ℝ (Fin 2),
          Function.Injective ν ∧ (∀ j, ‖ν j‖ = 1) ∧
          ∀ j, IsFacet (convexHull ℝ R.set) (exposedFace (convexHull ℝ R.set) (ν j))) ∧
        ¬ IsPolytopeWithAtMostFacets (convexHull ℝ R.set) M := by
  exact ConicMIP.Proofs.rem_conv_miplp_unbounded_facets_proved

end ConicMIP.Paper
