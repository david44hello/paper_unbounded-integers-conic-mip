-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Semialgebraic Sets in `ℝ^n`

Standard definitions of basic semialgebraic sets and semialgebraic sets in `ℝ^n`,
used for the Tarski–Seidenberg quantifier-elimination step in Theorem 3.1(a)
(`K_exp ∉ MIP-PSD_{B=∞}`).
-/

noncomputable section

namespace ConicMIP

/-- A basic semialgebraic set in `ℝ^n`: a finite intersection of polynomial zero sets
`{x | p(x) = 0}` and strict positivity sets `{x | q(x) > 0}`. -/
def IsBasicSemialgebraic {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (eqs pos : Finset (MvPolynomial (Fin n) ℝ)),
    S = { x | (∀ p ∈ eqs, MvPolynomial.eval x p = 0) ∧
              (∀ q ∈ pos, 0 < MvPolynomial.eval x q) }

/-- A semialgebraic set in `ℝ^n`: a finite union of basic semialgebraic sets. -/
def IsSemialgebraic {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (k : ℕ) (B : Fin k → Set (Fin n → ℝ)),
    (∀ i, IsBasicSemialgebraic (B i)) ∧ S = ⋃ i, B i

end ConicMIP
