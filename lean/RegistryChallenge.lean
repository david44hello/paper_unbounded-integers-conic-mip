/-
Unbounded Integers Preserve Conic Hierarchies and Direct Polyhedral Bounds
Self-contained Palomar registry Challenge (Mathlib-only imports; Theorem 3.1(a)-(b),
tightness rate, sphere remark, Lemma 4.1, Theorem 4.2(a)-(c), N-gon & asymptotic corollaries,
and Section 5 outer-convex-hull remark).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option backward.proofsInPublic true
@[expose] public section

noncomputable section

/-! ## Definitions (verbatim from `ConicMIP.Defs.{Cones,DirectMipLP,Geometry}`) -/

namespace ConicMIP

/-- Embed an integer vector `y : Fin k → ℤ` into `Fin k → ℝ`. -/
def intToReal {k : ℕ} (y : Fin k → ℤ) : Fin k → ℝ :=
  fun i => (y i : ℝ)

/-- The nonnegative orthant `ℝ₊^m`. -/
def NonnegOrthant (m : ℕ) : Set (Fin m → ℝ) :=
  { v | ∀ i, 0 ≤ v i }

/-- The `(m + 1)`-dimensional Lorentz (second-order) cone
`L_{m+1} = {(t, u) ∈ ℝ × ℝ^m : t ≥ ‖u‖₂}`.
For `m = 0` this is `L₁ ≅ ℝ₊`; for `m = 2` this is `L₃ ⊂ ℝ × ℝ²`. -/
def LorentzCone (m : ℕ) : Set (ℝ × (Fin m → ℝ)) :=
  { p | Real.sqrt (∑ i : Fin m, (p.2 i) ^ 2) ≤ p.1 }

/-- A finite Cartesian product of Lorentz cones `∏_{r=1}^R L_{m_r + 1}`. -/
def LorentzConeProd {R : ℕ} (m : Fin R → ℕ) :
    Set (∀ r : Fin R, ℝ × (Fin (m r) → ℝ)) :=
  { x | ∀ r, x r ∈ LorentzCone (m r) }

/-- The cone `𝕊₊^s` of `s × s` real symmetric positive semidefinite matrices. -/
def PSDCone (s : ℕ) : Set (Matrix (Fin s) (Fin s) ℝ) :=
  { M | M.PosSemidef }

/-- Membership of `S ⊆ E` in the continuous (`k = 0`) conic lift class for cone `K ⊆ V`. -/
def InContCone {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] (K : Set V) (S : Set E) : Prop :=
  ∃ (s_cont : ℕ) (A : AffineMap ℝ (E × (Fin s_cont → ℝ)) V),
    S = { x : E | ∃ z : Fin s_cont → ℝ, A (x, z) ∈ K }

/-- Membership of `S ⊆ E` in the unbounded-integer (`B = ∞`) mixed-integer conic class
for cone `K ⊆ V` with arbitrary real affine data. -/
def InMipCone {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] (K : Set V) (S : Set E) : Prop :=
  ∃ (k s_cont : ℕ) (A : AffineMap ℝ (E × (Fin k → ℝ) × (Fin s_cont → ℝ)) V),
    S = { x : E | ∃ (y : Fin k → ℤ) (z : Fin s_cont → ℝ), A (x, intToReal y, z) ∈ K }

/-- Continuous (`k = 0`) LP-representable sets. -/
def InContLP {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ m : ℕ, InContCone (NonnegOrthant m) S

/-- Continuous (`k = 0`) SOCP-representable sets. -/
def InContSOCP {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ (R : ℕ) (m : Fin R → ℕ), InContCone (LorentzConeProd m) S

/-- Continuous (`k = 0`) PSD-representable (spectrahedral shadow) sets. -/
def InContPSD {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ s : ℕ, InContCone (PSDCone s) S

/-- Continuous (`k = 0`) general convex sets. -/
def InContConvex {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  Convex ℝ S

/-- Unbounded-integer (`B = ∞`, real data) `MIP-LP` class. -/
def InMipLP {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ m : ℕ, InMipCone (NonnegOrthant m) S

/-- Unbounded-integer (`B = ∞`, real data) `MIP-SOCP` class. -/
def InMipSOCP {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ (R : ℕ) (m : Fin R → ℕ), InMipCone (LorentzConeProd m) S

/-- Unbounded-integer (`B = ∞`, real data) `MIP-PSD` class. -/
def InMipPSD {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ s : ℕ, InMipCone (PSDCone s) S

/-- Unbounded-integer `MIP-CONVEX` with `k` integer variables:
`S = π_x(Q ∩ (E × ℤ^k))` for an arbitrary (not necessarily closed) convex set `Q ⊆ E × ℝ^k`. -/
def InMipConvexWith {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (S : Set E) : Prop :=
  ∃ Q : Set (E × (Fin k → ℝ)), Convex ℝ Q ∧
    S = { x : E | ∃ y : Fin k → ℤ, (x, intToReal y) ∈ Q }

/-- Unbounded-integer (`B = ∞`) `MIP-CONVEX` class (for some finite `k ≥ 0`). -/
def InMipConvex {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) : Prop :=
  ∃ k : ℕ, InMipConvexWith k S

/-- A direct unbounded-integer `MIP-LP` representation with `f` linear inequalities,
`k` unbounded integer variables `y ∈ ℤ^k`, and `s_cont` continuous auxiliary variables
`z ∈ ℝ^{s_cont}`:
`K = π_x {(x, y, z) ∈ ℝ^n × ℤ^k × ℝ^{s_cont} : A x + C y + E z ≤ b} = ⋃_y Q_y`. -/
structure DirectMipLPRepr (n f k s_cont : ℕ) where
  A : Matrix (Fin f) (Fin n) ℝ
  C : Matrix (Fin f) (Fin k) ℝ
  E : Matrix (Fin f) (Fin s_cont) ℝ
  b : Fin f → ℝ

/-- The projected `y`-fiber polyhedron
`Q_y = π_x {(x, z) : A x + E z ≤ b - C y}` of a `DirectMipLPRepr`. -/
def DirectMipLPRepr.fiber {n f k s_cont : ℕ} (R : DirectMipLPRepr n f k s_cont)
    (y : Fin k → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x | ∃ z : Fin s_cont → ℝ, ∀ i : Fin f,
      (∑ j : Fin n, R.A i j * x j) + (∑ l : Fin k, R.C i l * (y l : ℝ)) +
      (∑ m : Fin s_cont, R.E i m * z m) ≤ R.b i }

/-- The direct union `⋃_{y ∈ ℤ^k} Q_y` (without taking an outer convex hull). -/
def DirectMipLPRepr.set {n f k s_cont : ℕ} (R : DirectMipLPRepr n f k s_cont) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ y : Fin k → ℤ, R.fiber y

/-- Predicate: `K ⊂ ℝ^n` is directly represented by an `f`-inequality unbounded-integer
`MIP-LP` with `k` integer variables and `s_cont` continuous auxiliary variables. -/
def HasDirectMipLPRepr {n : ℕ} (f k s_cont : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ R : DirectMipLPRepr n f k s_cont, K = R.set

/-- A compact convex body in `ℝ^n`: compact, convex, with nonempty interior. -/
def CompactConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

/-- The unit disk `D₂ = {(x, y) ∈ ℝ² : x² + y² ≤ 1}`. -/
def UnitDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | (p 0) ^ 2 + (p 1) ^ 2 ≤ 1 }

/-- The `3 × 3` density-matrix spectrahedron `S₃ = {X ∈ 𝕊₊³ : Tr(X) = 1}`. -/
def DensityMatrixS3 : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  { X | X.PosSemidef ∧ Matrix.trace X = 1 }

/-- Explicit linear part of the identification of `ℝ⁵` with `{X ∈ 𝕊³ : Tr(X) = 1}`. -/
def sym3Trace1Linear : EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun x :=
    Matrix.of ![![x 0, x 2, x 3], ![x 2, x 1, x 4], ![x 3, x 4, -(x 0) - (x 1)]]
  map_add' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
    ring
  map_smul' c x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
    ring

/-- Affine map from `ℝ⁵` onto the trace-`1` symmetric `3 × 3` matrices:
`(x₀, x₁, x₂, x₃, x₄) ↦ [[x₀, x₂, x₃], [x₂, x₁, x₄], [x₃, x₄, 1 - x₀ - x₁]]`. -/
def sym3Trace1Map : AffineMap ℝ (EuclideanSpace ℝ (Fin 5)) (Matrix (Fin 3) (Fin 3) ℝ) where
  toFun x := sym3Trace1Linear x + Matrix.of ![![0, 0, 0], ![0, 0, 0], ![0, 0, 1]]
  linear := sym3Trace1Linear
  map_vadd' p v := by
    simp only [vadd_eq_add, map_add]
    abel

/-- The `ℝ⁵` coordinate realization of `S₃ = {X ∈ 𝕊₊³ : Tr(X) = 1}`. -/
def DensityMatrixS3_R5 : Set (EuclideanSpace ℝ (Fin 5)) :=
  { x | (sym3Trace1Map x).PosSemidef }

/-- The truncated exponential epigraph `K_exp = {(x, y) ∈ [0, 1] × [0, e] : y ≥ e^x}`. -/
def TruncatedExpEpigraph : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ Real.exp 1 ∧ Real.exp (p 0) ≤ p 1 }

/-- The Euclidean unit ball `B₂^n = {x ∈ ℝ^n : ‖x‖₂ ≤ 1}`. -/
def UnitL2Ball (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 1

/-- The Euclidean unit sphere `S^{n-1} = {x ∈ ℝ^n : ‖x‖₂ = 1}`. -/
def UnitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1

/-- The `ℓ_p` norm on `ℝ^n` for `1 < p < ∞`: `‖x‖_p = (∑_i |x_i|^p)^{1/p}`. -/
def lpNorm {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, |x i| ^ p) ^ (1 / p)

/-- The unit `ℓ_p`-ball `B_p^n = {x ∈ ℝ^n : ‖x‖_p ≤ 1}`. -/
def UnitLpBall (n : ℕ) (p : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x | lpNorm p x ≤ 1 }

/-- Binary entropy `H₂(τ) = -τ log₂ τ - (1 - τ) log₂(1 - τ)`. -/
def binaryEntropy (τ : ℝ) : ℝ :=
  -τ * Real.logb 2 τ - (1 - τ) * Real.logb 2 (1 - τ)

/-- Extended Euclidean Hausdorff distance bound `d_H(S, X) ≤ δ`. -/
def HausdorffLe {n : ℕ} (S X : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) : Prop :=
  Metric.hausdorffEDist S X ≤ ENNReal.ofReal δ

/-- Support function `h_K(ν) = sup_{x ∈ K} ⟪ν, x⟫`. -/
def supportFun {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun x => inner ℝ ν x) '' K)

/-- Exposed face of `K` in direction `ν`: `F_ν(K) = {x ∈ K | ⟪ν, x⟫ = h_K(ν)}`. -/
def exposedFace {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  { x ∈ K | inner ℝ ν x = supportFun K ν }

/-- A facet of a compact convex body `K ⊂ ℝ^n`: an exposed face `F_ν(K)` (`‖ν‖ = 1`)
containing a nonempty open `(n - 1)`-ball in its supporting hyperplane `{x | ⟪ν, x⟫ = h_K(ν)}`. -/
def IsFacet {n : ℕ} (K F : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ F = exposedFace K ν ∧
    ∃ x₀ ∈ F, ∃ r > 0, ∀ d : EuclideanSpace ℝ (Fin n),
      inner ℝ ν d = 0 → ‖d‖ < r → x₀ + d ∈ F

/-- `K ⊂ ℝ^n` is a convex polytope with at most `M` facets. -/
def IsPolytopeWithAtMostFacets {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (M : ℕ) : Prop :=
  IsCompact K ∧
  ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
    N.card ≤ M ∧
    (∀ ν ∈ N, ‖ν‖ = 1) ∧
    K = ⋂ ν ∈ N, { x | inner ℝ ν x ≤ supportFun K ν } ∧
    ∀ F, IsFacet K F → ∃ ν ∈ N, F = exposedFace K ν

/-- Outer unit normal `j` of the regular `N`-gon in `ℝ²`. -/
def regularNGonNormal (N : ℕ) (j : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (j : ℝ) / N), Real.sin (2 * Real.pi * (j : ℝ) / N)]

/-- The regular `N`-gon `P_N = {x ∈ ℝ² : ∀ j ∈ Fin N, ⟪ν_j, x⟫ ≤ 1}` (inscribed unit circle). -/
def RegularNGon (N : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { x | ∀ j : Fin N, inner ℝ (regularNGonNormal N j) x ≤ 1 }

end ConicMIP

/-! ## Headline Theorem Statements (verbatim from `ConicMIP.Paper.Statements`) -/

namespace ConicMIP.Paper

open ConicMIP
open scoped Pointwise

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
  sorry

theorem thm_four_way_mip_b (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : InMipConvexWith k S) (hH : HausdorffLe S (UnitSphere n) δ) :
    max ((1 - binaryEntropy (4 * δ)) * (n : ℝ))
        (((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2)) ≤ (k : ℝ) := by
  sorry

theorem thm_four_way_mip_b_tightness :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∃ (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))),
        InMipConvexWith k S ∧
        HausdorffLe S (UnitSphere n) δ ∧
        (k : ℝ) ≤ ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) + c * (n : ℝ) := by
  sorry

theorem cor_sphere_not_mip_convex (n : ℕ) (hn : 2 ≤ n) :
    ¬ InMipConvex (UnitSphere n) := by
  sorry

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
  sorry

theorem thm_miplp_collapse_a (n : ℕ) (hn : 2 ≤ n) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : CompactConvexBody K) (hR : HasDirectMipLPRepr f k s_cont K) :
    IsPolytopeWithAtMostFacets K (Nat.choose f (f / 2)) := by
  sorry

theorem thm_miplp_collapse_a_ngon (N : ℕ) (hN : 3 ≤ N) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (hR : HasDirectMipLPRepr f k s_cont (RegularNGon N)) :
    Real.logb 2 (N : ℝ) < (f : ℝ) := by
  sorry

theorem thm_miplp_collapse_b (n : ℕ) (hn : 2 ≤ n) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : CompactConvexBody K) (hR : HasDirectMipLPRepr f k s_cont K)
    (hInner : UnitL2Ball n ⊆ K)
    (hOuter : K ⊆ (1 + ε) • UnitL2Ball n) :
    ((n : ℝ) - 1) / 2 * Real.logb 2 ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) + 1 < (f : ℝ) ∧
    ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / (2 * ε)) + 1 ≤
      ((n : ℝ) - 1) / 2 * Real.logb 2 ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) + 1 := by
  sorry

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
  sorry

theorem cor_miplp_collapse_c_asymptotic (p : ℝ) (hp : 1 < p) :
    ∃ (c_p ε_p : ℝ), 0 < c_p ∧ 0 < ε_p ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (f k s_cont : ℕ), 1 ≤ f →
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_p →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        CompactConvexBody K → HasDirectMipLPRepr f k s_cont K →
        UnitLpBall n p ⊆ K → K ⊆ (1 + ε) • UnitLpBall n p →
        c_p * (n : ℝ) * Real.logb 2 (1 / ε) ≤ (f : ℝ) := by
  sorry

theorem rem_conv_miplp_unbounded_facets :
    ∃ f : ℕ, 1 ≤ f ∧ ∀ M : ℕ,
      ∃ (k s_cont : ℕ) (R : DirectMipLPRepr 2 f k s_cont),
        R.set.Finite ∧
        CompactConvexBody (convexHull ℝ R.set) ∧
        (∃ ν : Fin (M + 1) → EuclideanSpace ℝ (Fin 2),
          Function.Injective ν ∧ (∀ j, ‖ν j‖ = 1) ∧
          ∀ j, IsFacet (convexHull ℝ R.set) (exposedFace (convexHull ℝ R.set) (ν j))) ∧
        ¬ IsPolytopeWithAtMostFacets (convexHull ℝ R.set) M := by
  sorry

end ConicMIP.Paper
