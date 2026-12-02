-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ConicMIP.Defs.Cones

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Moment-Curve Slack Matrices and Second-Order Cone Factorizations

Definitions supporting the `S₃ ∉ MIP-SOCP_{B=∞}` separation in Theorem 3.1(a),
including the rank-1 moment curve `X₀(t)`, Fawzi's dual PSD witnesses `W_{a,b}`,
and `L₃^m` factorizations (`rank_SOC`).
-/

noncomputable section

namespace ConicMIP

/-- Moment vector `v(t) = (1, t, t²)ᵀ ∈ ℝ³`. -/
def momentVec (t : ℝ) : Fin 3 → ℝ :=
  ![1, t, t ^ 2]

/-- Rank-1 moment matrix `v(t) v(t)ᵀ ∈ 𝕊₊³`. -/
def momentMat (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => momentVec t i * momentVec t j

/-- Trace-1 rank-1 moment-curve point `X₀(t) = v(t) v(t)ᵀ / (1 + t² + t⁴) ∈ ∂S₃`. -/
def momentCurvePoint (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (1 + t ^ 2 + t ^ 4)) • momentMat t

/-- Scaling matrix `T(a, h) ∈ GL(3, ℝ)` satisfying `T(a, h) v(s) = v(a + s h)`. -/
def momentScaleMatrix (a h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![a, h, 0], ![a ^ 2, 2 * a * h, h ^ 2]]

/-- Dual witness vector `w_{a,b} = (a b, -(a + b), 1)ᵀ` whose inner product with `v(t)`
is `(t - a)(t - b)`. -/
def fawziWitnessVec (a b : ℝ) : Fin 3 → ℝ :=
  ![a * b, -(a + b), 1]

/-- Rank-1 PSD witness matrix `W_{a,b} = w_{a,b} w_{a,b}ᵀ ∈ 𝕊₊³`. -/
def fawziWitnessMat (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => fawziWitnessVec a b i * fawziWitnessVec a b j

/-- Frobenius inner product `⟨A, B⟩ = ∑_{i,j} A_{i,j} B_{i,j}` on `3 × 3` real matrices. -/
def frobInner (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

/-- Fawzi's moment-curve slack matrix `A_n` indexed by `i ∈ Fin n` and pairs `(a, b)`
with `a < b`: `A_n(i, (a, b)) = ⟨W_{a,b}, v(i) v(i)ᵀ⟩ = ((i - a)(i - b))²`. -/
def fawziSlackMatrix (n : ℕ) (i : Fin n) (e : { p : Fin n × Fin n // p.1 < p.2 }) : ℝ :=
  frobInner (fawziWitnessMat (e.1.1 : ℝ) (e.1.2 : ℝ)) (momentMat (i : ℝ))

/-- Euclidean inner product on `ℝ × ℝ^d` (for self-dual Lorentz cones `L_{d+1}`). -/
def lorentzInner {d : ℕ} (a b : ℝ × (Fin d → ℝ)) : ℝ :=
  a.1 * b.1 + ∑ i : Fin d, a.2 i * b.2 i

/-- A matrix `M : ι → κ → ℝ` admits an `L₃^m` factorization (`rank_SOC(M) ≤ m`)
if `M i j = ∑_{l : Fin m} ⟨p i l, q j l⟩` for vectors `p i l, q j l ∈ L₃`. -/
def HasL3Factorization {ι κ : Type*} (M : ι → κ → ℝ) (m : ℕ) : Prop :=
  ∃ (p : ι → Fin m → ℝ × (Fin 2 → ℝ)) (q : κ → Fin m → ℝ × (Fin 2 → ℝ)),
    (∀ i l, p i l ∈ LorentzCone 2) ∧
    (∀ j l, q j l ∈ LorentzCone 2) ∧
    ∀ i j, M i j = ∑ l : Fin m, lorentzInner (p i l) (q j l)

end ConicMIP
