-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Direct Unbounded-Integer MIP-LP Representations and Projection Cones

Definitions matching Section 2 (direct `MIP-LP` representation) and Section 4
(projection cone `P_E` and extreme rays).
-/

noncomputable section

namespace ConicMIP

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

/-- The pointed polyhedral projection cone `P_E = {λ ∈ ℝ_{≥ 0}^f : Eᵀ λ = 0}`. -/
def ProjectionCone {f s_cont : ℕ} (E : Matrix (Fin f) (Fin s_cont) ℝ) : Set (Fin f → ℝ) :=
  { lam | (∀ i, 0 ≤ lam i) ∧ ∀ m : Fin s_cont, ∑ i : Fin f, E i m * lam i = 0 }

/-- Support `I(λ) = {j ∈ Fin f : λ_j > 0}` of a nonnegative vector `λ`. -/
def posSupport {f : ℕ} (lam : Fin f → ℝ) : Finset (Fin f) :=
  Finset.univ.filter (fun j => 0 < lam j)

/-- A nonzero vector `λ ∈ P_E` generates an extreme ray of `P_E`:
whenever `λ = u + v` with `u, v ∈ P_E`, both `u` and `v` are nonnegative scalar multiples of `λ`. -/
def IsExtremeRayVec {f s_cont : ℕ} (E : Matrix (Fin f) (Fin s_cont) ℝ) (lam : Fin f → ℝ) : Prop :=
  lam ∈ ProjectionCone E ∧ lam ≠ 0 ∧
  ∀ u v : Fin f → ℝ, u ∈ ProjectionCone E → v ∈ ProjectionCone E →
    (∀ i, u i + v i = lam i) →
    (∃ α : ℝ, 0 ≤ α ∧ u = α • lam) ∧ (∃ β : ℝ, 0 ≤ β ∧ v = β • lam)

/-- A finite halfspace intersection (H-polyhedron) in `ℝ^n`. -/
def IsPolyhedron {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (m : ℕ) (a : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ),
    P = { x | ∀ i : Fin m, inner ℝ (a i) x ≤ c i }

end ConicMIP
