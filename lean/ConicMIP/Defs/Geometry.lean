-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Convex.Extreme
public import ConicMIP.Defs.Cones

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Geometric Objects, Approximation Metrics, and Polytopes

Definitions of compact convex bodies, the three explicit separating witnesses
(`UnitDisk`, `DensityMatrixS3`, `TruncatedExpEpigraph`), norm balls `B_p^n`,
spheres `S^{n-1}`, binary entropy `H₂`, extended Hausdorff distance bound
`HausdorffLe`, exposed faces, facets, polytopes, and regular `N`-gons.
-/

noncomputable section

namespace ConicMIP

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

/-- Extended Euclidean Hausdorff distance bound `d_H(S, X) ≤ δ`.
Using `Metric.hausdorffEDist` faithfully encodes `d_H(∅, X) = ∞` and
`d_H(unbounded, bounded) = ∞`, avoiding Mathlib's `⊤.toReal = 0` pitfall. -/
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

/-- `K ⊂ ℝ^n` is a convex polytope with at most `M` facets: `K` is compact and equals
the intersection of at most `M` closed halfspaces `{x | ⟪ν, x⟫ ≤ h_K(ν)}` (`ν ∈ N`, `‖ν‖ = 1`),
and every facet of `K` is one of the exposed faces `F_ν(K)` (`ν ∈ N`). -/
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
