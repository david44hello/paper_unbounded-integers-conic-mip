-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Basic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Conic MIP Classes (Unbounded Integers, Real Data)

Definitions of the three closed-cone families (LP, SOCP, PSD) and the four
unbounded-integer mixed-integer conic classes (`MIP-LP`, `MIP-SOCP`, `MIP-PSD`,
`MIP-CONVEX`) together with their continuous (`k = 0`) counterparts, following
Section 2 ("Model and Preliminaries").
-/

noncomputable section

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

end ConicMIP
