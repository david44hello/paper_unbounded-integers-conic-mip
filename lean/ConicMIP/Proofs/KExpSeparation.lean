-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import ConicMIP.Defs.Cones
public import ConicMIP.Defs.Geometry
public import ConicMIP.Defs.Semialgebraic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 3(a): Truncated Exponential Epigraph Separation (`K_exp ∉ MIP-PSD_{B=∞}`)

Self-contained proofs from Lean's three standard axioms alone for:
- `step_psd_charpoly_semialgebraic` (`M.PosSemidef ↔ ∀ k, 0 ≤ (charpoly (-M)).coeff k`)
- `step_closed_semialgebraic_boundary_poly` (empty-interior semialgebraic set in `ℝ²`
  is annihilated by a nonzero bivariate polynomial)
- `step_exp_transcendental_on_interval` (transcendence of `e^x` over `ℝ[x]` on `(a, b)`)
- `witness_Kexp_not_in_mip_psd_of_ts` (`K_exp ∉ MIP-PSD_{B=∞}` given Tarski–Seidenberg projection)
-/

noncomputable section

namespace ConicMIP.Proofs

open ConicMIP
open scoped BigOperators

/-! ### Part 1: PSD Cone Semialgebraicity via `charpoly (-M)` -/

private lemma prod_X_add_C_nonneg_coeff {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∀ k : ℕ, 0 ≤ (∏ i ∈ s, (Polynomial.X + Polynomial.C (c i))).coeff k := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | @insert a t ha ih =>
    intro k
    rw [Finset.prod_insert ha]
    have ha_nn : 0 ≤ c a := hc a (Finset.mem_insert_self a t)
    have ht_nn : ∀ i ∈ t, 0 ≤ c i := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    have hprev := ih ht_nn
    cases k with
    | zero =>
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add, Polynomial.coeff_C_mul]
      exact mul_nonneg ha_nn (hprev 0)
    | succ k' =>
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      exact add_nonneg (hprev k') (mul_nonneg ha_nn (hprev (k' + 1)))

/-- Theorem 3.1(a), proof step: `M.PosSemidef ↔ ∀ k, 0 ≤ (charpoly (-M)).coeff k`. -/
theorem step_psd_charpoly_semialgebraic (s : ℕ) (M : Matrix (Fin s) (Fin s) ℝ)
    (hSym : M.IsHermitian) :
    M.PosSemidef ↔ ∀ k : ℕ, 0 ≤ (Matrix.charpoly (-M)).coeff k := by
  -- Express charpoly (-M) as ∏ i : Fin s, (X + C (hSym.eigenvalues i)).
  have hchar : Matrix.charpoly (-M) =
      ∏ i : Fin s, (Polynomial.X + Polynomial.C (hSym.eigenvalues i)) := by
    let U : Matrix.unitaryGroup (Fin s) ℝ := hSym.eigenvectorUnitary
    have hdiag : M = (U : Matrix (Fin s) (Fin s) ℝ) *
        Matrix.diagonal (RCLike.ofReal ∘ hSym.eigenvalues) *
        star (U : Matrix (Fin s) (Fin s) ℝ) := hSym.spectral_theorem
    have hneg : -M = (U : Matrix (Fin s) (Fin s) ℝ) *
        Matrix.diagonal (fun i => -(hSym.eigenvalues i)) *
        star (U : Matrix (Fin s) (Fin s) ℝ) := by
      have h1 : Matrix.diagonal (fun i => -(hSym.eigenvalues i)) =
          -Matrix.diagonal (RCLike.ofReal ∘ hSym.eigenvalues) := by
        ext i j
        by_cases h : i = j <;> simp [h]
      rw [h1, Matrix.mul_neg, Matrix.neg_mul, ← hdiag]
    have hU_inv : star (U : Matrix (Fin s) (Fin s) ℝ) * (U : Matrix (Fin s) (Fin s) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hneg, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_inv, one_mul, Matrix.charpoly_diagonal]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [sub_neg_eq_add]
  rw [hSym.posSemidef_iff_eigenvalues_nonneg]
  constructor
  · intro heig k
    rw [hchar]
    exact prod_X_add_C_nonneg_coeff Finset.univ hSym.eigenvalues (fun i _ => heig i) k
  · intro hcoeff i
    by_contra hlt
    push Not at hlt
    simp only [Pi.zero_apply] at hlt
    let t : ℝ := -(hSym.eigenvalues i)
    have ht_pos : 0 < t := by dsimp [t]; linarith
    -- Evaluate charpoly (-M) at t > 0: equals 0 from factor i, yet > 0 from monic + nonneg coeffs.
    have heval0 : Polynomial.eval t (Matrix.charpoly (-M)) = 0 := by
      rw [hchar, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [t])
    have heval_pos : 0 < Polynomial.eval t (Matrix.charpoly (-M)) := by
      rw [Polynomial.eval_eq_sum_range]
      have hdeg : (Matrix.charpoly (-M)).natDegree = s := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have hlead : (Matrix.charpoly (-M)).coeff s = 1 := by
        have hmon := Matrix.charpoly_monic (-M)
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at hmon
        exact hmon
      have hmem : s ∈ Finset.range ((Matrix.charpoly (-M)).natDegree + 1) := by
        rw [hdeg]; exact Finset.mem_range.mpr (Nat.lt_succ_self s)
      have hterm : (Matrix.charpoly (-M)).coeff s * t ^ s ≤
          ∑ k ∈ Finset.range ((Matrix.charpoly (-M)).natDegree + 1),
            (Matrix.charpoly (-M)).coeff k * t ^ k :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hcoeff k) (pow_nonneg (le_of_lt ht_pos) k)) hmem
      rw [hlead, one_mul] at hterm
      exact lt_of_lt_of_le (pow_pos ht_pos s) hterm
    linarith

/-! ### Part 2: Empty-Interior Semialgebraic Boundary Annihilation -/

private lemma continuous_mvPoly_eval {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    Continuous (fun x : Fin m → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa using (continuous_const : Continuous (fun _ : Fin m → ℝ => c))
  | add f g hf hg =>
    have hrew : (fun x : Fin m → ℝ => MvPolynomial.eval x (f + g)) =
        fun x => MvPolynomial.eval x f + MvPolynomial.eval x g := by
      ext x; exact map_add _ _ _
    rw [hrew]
    exact hf.add hg
  | mul_X f i hf =>
    have hrew : (fun x : Fin m → ℝ => MvPolynomial.eval x (f * MvPolynomial.X i)) =
        fun x => MvPolynomial.eval x f * x i := by
      ext x; rw [map_mul, MvPolynomial.eval_X]
    rw [hrew]
    exact hf.mul (continuous_apply i)

/-- Theorem 3.1(a), proof step: every semialgebraic set in `ℝ²` with empty interior
is annihilated by a nonzero bivariate polynomial `P ∈ ℝ[X₀, X₁] \ {0}`. -/
theorem step_closed_semialgebraic_boundary_poly (S : Set (Fin 2 → ℝ))
    (hS : IsSemialgebraic S) (hInt : interior S = ∅) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ x ∈ S, MvPolynomial.eval x P = 0 := by
  classical
  rcases hS with ⟨k, B, hB_basic, rfl⟩
  choose eqs pos hB_eq using hB_basic
  let Ine : Finset (Fin k) := Finset.univ.filter (fun i => (B i).Nonempty)
  -- For every nonempty basic cell B i, eqs i must contain a nonzero polynomial.
  have hex_nz : ∀ i ∈ Ine, ∃ p ∈ eqs i, p ≠ 0 := by
    intro i hi
    have hne : (B i).Nonempty := (Finset.mem_filter.mp hi).2
    by_contra hno
    push Not at hno
    -- If every p ∈ eqs i is 0, then B i is a finite intersection of open sets {q > 0}, hence open!
    have hBi_eq : B i = ⋂ q ∈ pos i, { x : Fin 2 → ℝ | 0 < MvPolynomial.eval x q } := by
      rw [hB_eq i]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h q hq; exact h.2 q hq
      · intro h
        refine ⟨fun p hp => by rw [hno p hp, map_zero], h⟩
    have hBi_open : IsOpen (B i) := by
      rw [hBi_eq]
      exact isOpen_biInter_finset fun q _ =>
        isOpen_lt continuous_const (continuous_mvPoly_eval q)
    have hBi_sub_int : B i ⊆ interior (⋃ j : Fin k, B j) :=
      interior_maximal (Set.subset_iUnion B i) hBi_open
    rw [hInt] at hBi_sub_int
    rcases hne with ⟨x, hx⟩
    exact hBi_sub_int hx
  choose g hg_mem hg_ne using hex_nz
  let P : MvPolynomial (Fin 2) ℝ := ∏ i ∈ Ine.attach, g i.1 i.2
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hg_ne i.1 i.2
  refine ⟨P, hP_ne, ?_⟩
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  have hi_ne : i ∈ Ine := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxi⟩⟩
  dsimp [P]
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_attach Ine ⟨i, hi_ne⟩) ?_
  have hx' := hB_eq i ▸ hxi
  exact hx'.1 (g i hi_ne) (hg_mem i hi_ne)

/-! ### Part 3: Transcendence of `e^x` over `ℝ[x]` on an Open Interval -/

private def shiftDeriv (c : ℝ) (q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.derivative q + Polynomial.C c * q

private lemma hasDerivAt_poly_eval (q : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t => q.eval t) ((Polynomial.derivative q).eval x) x := by
  induction q using Polynomial.induction_on with
  | C c =>
    simpa using hasDerivAt_const x c
  | add f g hf hg =>
    have hrew : (fun t => (f + g).eval t) = fun t => f.eval t + g.eval t := by
      ext t; exact Polynomial.eval_add
    rw [hrew, map_add, Polynomial.eval_add]
    exact hf.add hg
  | monomial n c =>
    have hrew : (fun t => (Polynomial.C c * Polynomial.X ^ (n + 1)).eval t) =
        fun t => c * t ^ (n + 1) := by
      ext t; simp
    rw [hrew, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simpa [mul_assoc] using ((hasDerivAt_id x).pow (n + 1)).const_mul c

private lemma hasDerivAt_poly_mul_exp (c : ℝ) (q : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (fun t => q.eval t * Real.exp (c * t))
      ((shiftDeriv c q).eval x * Real.exp (c * x)) x := by
  have hd1 : HasDerivAt (fun t => q.eval t) ((Polynomial.derivative q).eval x) x :=
    hasDerivAt_poly_eval q x
  have hd2 : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * x) * c) x := by
    have h : HasDerivAt (fun t => c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    exact (Real.hasDerivAt_exp (c * x)).comp x h
  refine (hd1.mul hd2).congr_deriv ?_
  simp only [shiftDeriv, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  ring

private lemma shiftDeriv_zero_iterate_eq_zero (q : Polynomial ℝ) :
    (shiftDeriv 0)^[q.natDegree + 1] q = 0 := by
  have hrew : shiftDeriv 0 = Polynomial.derivative := by
    ext p; simp [shiftDeriv]
  rw [hrew]
  exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)

private lemma shiftDeriv_ne_zero_of_ne_zero {c : ℝ} (hc : c ≠ 0) {q : Polynomial ℝ} (hq : q ≠ 0) :
    shiftDeriv c q ≠ 0 := by
  intro h0
  -- Compare coefficients at d = q.natDegree: derivative has coeff 0, while C c * q has coeff c * leadingCoeff ≠ 0.
  let d := q.natDegree
  have hcoeff := congr_arg (fun p : Polynomial ℝ => p.coeff d) h0
  simp only [shiftDeriv, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hcoeff
  have hderiv_0 : (Polynomial.derivative q).coeff d = 0 := by
    by_cases hd0 : d = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C, Polynomial.coeff_zero]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact lt_of_le_of_lt (Polynomial.natDegree_derivative_le q)
        (Nat.sub_lt (Nat.pos_of_ne_zero hd0) (by norm_num))
  rw [hderiv_0, zero_add] at hcoeff
  have hlead_ne : q.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  exact absurd (mul_eq_zero.mp hcoeff) (not_or.mpr ⟨hc, hlead_ne⟩)

private lemma shiftDeriv_iterate_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ∀ (m : ℕ) {q : Polynomial ℝ}, q ≠ 0 → (shiftDeriv c)^[m] q ≠ 0 := by
  intro m
  induction m with
  | zero => intro q hq; exact hq
  | succ m ih =>
    intro q hq
    rw [Function.iterate_succ_apply']
    exact shiftDeriv_ne_zero_of_ne_zero hc (ih hq)

private lemma poly_exists_eval_ne_zero_Ioo {a b : ℝ} (hab : a < b)
    {q : Polynomial ℝ} (hq : q ≠ 0) :
    ∃ x ∈ Set.Ioo a b, q.eval x ≠ 0 := by
  by_contra hno
  push Not at hno
  have hsub : Set.Ioo a b ⊆ (q.roots.toFinset : Set ℝ) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
    exact hno x hx
  exact (Set.Ioo_infinite hab) ((q.roots.toFinset.finite_toSet).subset hsub)

private lemma exp_poly_relation_ne_zero (a b : ℝ) (hab : a < b) :
    ∀ (d : ℕ) (p : Fin (d + 1) → Polynomial ℝ),
      (∃ j, p j ≠ 0) →
      ∃ x ∈ Set.Ioo a b, ∑ j : Fin (d + 1), (p j).eval x * Real.exp ((j : ℝ) * x) ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro p ⟨j, hj⟩
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    rcases poly_exists_eval_ne_zero_Ioo hab hj with ⟨x, hx, hne⟩
    refine ⟨x, hx, ?_⟩
    simpa using hne
  | succ d ih =>
    intro p ⟨j₀, hj₀⟩
    by_contra hzero
    push Not at hzero
    -- If all tail polynomials p j.succ are 0, then p 0 ≠ 0 vanishes on (a, b), contradiction.
    by_cases htail : ∃ j : Fin (d + 1), p j.succ ≠ 0
    · -- Iteratively differentiate the vanishing identity m = (p 0).natDegree + 1 times on (a, b).
      have hiter : ∀ m : ℕ, ∀ x ∈ Set.Ioo a b,
          ∑ j : Fin (d + 2), ((shiftDeriv (j : ℝ))^[m] (p j)).eval x * Real.exp ((j : ℝ) * x) = 0 := by
        intro m
        induction m with
        | zero => exact hzero
        | succ m ihm =>
          intro x hx
          have hderiv : HasDerivAt
              (fun t => ∑ j : Fin (d + 2), ((shiftDeriv (j : ℝ))^[m] (p j)).eval t * Real.exp ((j : ℝ) * t))
              (∑ j : Fin (d + 2), ((shiftDeriv (j : ℝ))^[m + 1] (p j)).eval x * Real.exp ((j : ℝ) * x)) x := by
            have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (d + 2)))) fun j _ =>
              hasDerivAt_poly_mul_exp (j : ℝ) ((shiftDeriv (j : ℝ))^[m] (p j)) x
            simpa only [Function.iterate_succ_apply'] using h1
          have hloc : (fun t => ∑ j : Fin (d + 2),
              ((shiftDeriv (j : ℝ))^[m] (p j)).eval t * Real.exp ((j : ℝ) * t)) =ᶠ[nhds x] fun _ => 0 := by
            filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
            exact ihm t ht
          have hderiv0 : HasDerivAt
              (fun t => ∑ j : Fin (d + 2), ((shiftDeriv (j : ℝ))^[m] (p j)).eval t * Real.exp ((j : ℝ) * t)) 0 x :=
            (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hloc
          exact hderiv.unique hderiv0
      let m : ℕ := (p 0).natDegree + 1
      let p' : Fin (d + 1) → Polynomial ℝ := fun j => (shiftDeriv ((j.succ : ℕ) : ℝ))^[m] (p j.succ)
      have hp'_ne : ∃ j : Fin (d + 1), p' j ≠ 0 := by
        rcases htail with ⟨j, hj⟩
        refine ⟨j, shiftDeriv_iterate_ne_zero ?_ m hj⟩
        exact Nat.cast_ne_zero.mpr (Fin.succ_ne_zero j |> fun h => by
          intro h0; exact h (Fin.ext h0))
      rcases ih p' hp'_ne with ⟨x, hx, hne⟩
      have h0 := hiter m x hx
      rw [Fin.sum_univ_succ] at h0
      have h0_zero : ((shiftDeriv (0 : ℝ))^[m] (p 0)).eval x * Real.exp ((0 : ℝ) * x) = 0 := by
        have hsd : (shiftDeriv (0 : ℝ))^[m] (p 0) = 0 := shiftDeriv_zero_iterate_eq_zero (p 0)
        rw [hsd, Polynomial.eval_zero, zero_mul]
      simp only [Fin.val_zero, Nat.cast_zero] at h0
      rw [h0_zero, zero_add] at h0
      have hfactor : ∑ j : Fin (d + 1), (p' j).eval x * Real.exp (((j.succ : ℕ) : ℝ) * x) =
          (∑ j : Fin (d + 1), (p' j).eval x * Real.exp ((j : ℝ) * x)) * Real.exp x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        push_cast [Fin.val_succ]
        ring
      have h0' : (∑ j : Fin (d + 1), (p' j).eval x * Real.exp ((j : ℝ) * x)) * Real.exp x = 0 := by
        rw [← hfactor]
        exact h0
      exact hne ((mul_eq_zero.mp h0').resolve_right (ne_of_gt (Real.exp_pos x)))
    · push Not at htail
      have hp0_ne : p 0 ≠ 0 := by
        cases j₀ using Fin.cases with
        | zero => exact hj₀
        | succ j => exact False.elim (hj₀ (htail j))
      rcases poly_exists_eval_ne_zero_Ioo hab hp0_ne with ⟨x, hx, hne⟩
      have h0 := hzero x hx
      rw [Fin.sum_univ_succ] at h0
      have htail0 : ∑ j : Fin (d + 1), (p j.succ).eval x * Real.exp (((j.succ : ℕ) : ℝ) * x) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [htail j, Polynomial.eval_zero, zero_mul]
      rw [htail0, add_zero] at h0
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at h0
      exact hne h0

/-- Theorem 3.1(a), proof step: transcendence of `e^x` over `ℝ[x]` on `(a, b)`. -/
theorem step_exp_transcendental_on_interval (a b : ℝ) (hab : a < b)
    (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    ∃ x ∈ Set.Ioo a b, MvPolynomial.eval ![x, Real.exp x] P ≠ 0 := by
  -- Map P ∈ ℝ[X₀, X₁] to Q ∈ (ℝ[X])[Y] via finSuccEquiv (swapping or indexing X₁ as outer variable).
  let swapEquiv : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)
  let e1 : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (MvPolynomial (Fin 1) ℝ) :=
    MvPolynomial.finSuccEquiv ℝ 1
  let e0 : MvPolynomial (Fin 1) ℝ ≃ₐ[ℝ] Polynomial ℝ :=
    (MvPolynomial.finSuccEquiv ℝ 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)))
  let Q : Polynomial (Polynomial ℝ) := (e1 (swapEquiv P)).map e0.toRingHom
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hP
    have h1 : e1 (swapEquiv P) = 0 := by
      have hinj : Function.Injective (Polynomial.map e0.toRingHom) :=
        Polynomial.map_injective _ e0.injective
      exact hinj (by simpa [Q] using h0)
    have h2 : swapEquiv P = 0 := e1.injective (by simpa using h1)
    exact swapEquiv.injective (by simpa using h2)
  let d : ℕ := Q.natDegree
  let p : Fin (d + 1) → Polynomial ℝ := fun j => Q.coeff j.1
  have hp_ne : ∃ j : Fin (d + 1), p j ≠ 0 :=
    ⟨⟨d, Nat.lt_succ_self d⟩, Polynomial.leadingCoeff_ne_zero.mpr hQ_ne⟩
  rcases exp_poly_relation_ne_zero a b hab d p hp_ne with ⟨x, hx, hne⟩
  refine ⟨x, hx, ?_⟩
  -- Show MvPolynomial.eval ![x, Real.exp x] P = ∑ j, (p j).eval x * Real.exp (j * x).
  have heval_eq : MvPolynomial.eval ![x, Real.exp x] P =
      ∑ j : Fin (d + 1), (p j).eval x * Real.exp ((j : ℝ) * x) := by
    -- Express RHS as eval₂ (eval x) (exp x) Q.
    have hRHS : ∑ j : Fin (d + 1), (p j).eval x * Real.exp ((j : ℝ) * x) =
        Polynomial.eval₂ (Polynomial.evalRingHom x) (Real.exp x) Q := by
      rw [Polynomial.eval₂_eq_sum_range, Fin.sum_univ_eq_sum_range
        (fun j => (Q.coeff j).eval x * Real.exp ((j : ℝ) * x)) (d + 1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.coe_evalRingHom, ← Real.exp_nat_mul]
    rw [hRHS]
    -- Show eval₂ (evalRingHom x) (exp x) Q = MvPolynomial.eval ![x, exp x] P by MvPolynomial.induction_on.
    have hhom : ∀ R : MvPolynomial (Fin 2) ℝ,
        Polynomial.eval₂ (Polynomial.evalRingHom x) (Real.exp x) ((e1 (swapEquiv R)).map e0.toRingHom) =
        MvPolynomial.eval ![x, Real.exp x] R := by
      intro R
      induction R using MvPolynomial.induction_on with
      | C c =>
        have h1 : swapEquiv (MvPolynomial.C c) = MvPolynomial.C c := by
          simp [swapEquiv]
        have h2 : e1 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
          rw [← MvPolynomial.algebraMap_eq, e1.commutes, Polynomial.algebraMap_apply,
            MvPolynomial.algebraMap_eq]
        have h3 : e0.toRingHom (MvPolynomial.C c) = Polynomial.C c := by
          change e0 (MvPolynomial.C c) = Polynomial.C c
          rw [← MvPolynomial.algebraMap_eq, e0.commutes, Polynomial.algebraMap_eq]
        rw [h1, h2, Polynomial.map_C, h3,
          Polynomial.eval₂_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, MvPolynomial.eval_C]
      | add f g hf hg =>
        simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hf, hg]
      | mul_X f i hf =>
        simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hf]
        congr 1
        fin_cases i
        · -- i = 0: swap sends 0 ↦ 1, e1 sends X 1 ↦ C (X 0), e0 sends X 0 ↦ Polynomial.X
          change Polynomial.eval₂ (Polynomial.evalRingHom x) (Real.exp x)
              ((e1 (swapEquiv (MvPolynomial.X 0))).map e0.toRingHom) =
            MvPolynomial.eval ![x, Real.exp x] (MvPolynomial.X 0)
          have h1 : swapEquiv (MvPolynomial.X 0) = MvPolynomial.X 1 := by
            simp [swapEquiv]
          have h2 : e1 (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) := by
            simpa using MvPolynomial.finSuccEquiv_X_succ (R := ℝ) (n := 1) (j := (0 : Fin 1))
          have h3 : e0.toRingHom (MvPolynomial.X 0) = Polynomial.X := by
            change e0 (MvPolynomial.X 0) = Polynomial.X
            simp [e0, MvPolynomial.finSuccEquiv_X_zero]
          rw [h1, h2, Polynomial.map_C, h3,
            Polynomial.eval₂_C, Polynomial.coe_evalRingHom, Polynomial.eval_X]
          simp
        · -- i = 1: swap sends 1 ↦ 0, e1 sends X 0 ↦ Polynomial.X
          change Polynomial.eval₂ (Polynomial.evalRingHom x) (Real.exp x)
              ((e1 (swapEquiv (MvPolynomial.X 1))).map e0.toRingHom) =
            MvPolynomial.eval ![x, Real.exp x] (MvPolynomial.X 1)
          have h1 : swapEquiv (MvPolynomial.X 1) = MvPolynomial.X 0 := by
            simp [swapEquiv]
          have h2 : e1 (MvPolynomial.X 0) = Polynomial.X := by
            simp [e1, MvPolynomial.finSuccEquiv_X_zero]
          rw [h1, h2, Polynomial.map_X, Polynomial.eval₂_X]
          simp
    exact (hhom P).symm
  rwa [heval_eq]

/-! ### Part 4: Boolean & Topological Closure of Semialgebraic Sets + `K_exp ∉ MIP-PSD_{B=∞}` -/

private lemma isSemialgebraic_empty (n : ℕ) : IsSemialgebraic (∅ : Set (Fin n → ℝ)) := by
  refine ⟨0, Fin.elim0, fun i => Fin.elim0 i, ?_⟩
  simp

private lemma isSemialgebraic_univ (n : ℕ) : IsSemialgebraic (Set.univ : Set (Fin n → ℝ)) := by
  refine ⟨1, fun _ => Set.univ, fun _ => ⟨∅, ∅, by simp⟩, ?_⟩
  ext x; simp

private lemma isSemialgebraic_union {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    IsSemialgebraic (S ∪ T) := by
  rcases hS with ⟨k₁, B₁, hB₁, rfl⟩
  rcases hT with ⟨k₂, B₂, hB₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append B₁ B₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simpa [Fin.append_left] using hB₁ a
    · simpa [Fin.append_right] using hB₂ b
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨Fin.castAdd k₂ a, by simpa [Fin.append_left] using ha⟩
      · exact ⟨Fin.natAdd k₁ b, by simpa [Fin.append_right] using hb⟩
    · rintro ⟨i, hi⟩
      refine Fin.addCases (fun a ha => Or.inl ⟨a, by simpa [Fin.append_left] using ha⟩)
        (fun b hb => Or.inr ⟨b, by simpa [Fin.append_right] using hb⟩) i hi

private lemma isSemialgebraic_inter {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) (hT : IsSemialgebraic T) :
    IsSemialgebraic (S ∩ T) := by
  classical
  rcases hS with ⟨k₁, B₁, hB₁, rfl⟩
  rcases hT with ⟨k₂, B₂, hB₂, rfl⟩
  choose e₁ p₁ h₁ using hB₁
  choose e₂ p₂ h₂ using hB₂
  let equiv := (Fintype.equivFin (Fin k₁ × Fin k₂)).symm
  refine ⟨Fintype.card (Fin k₁ × Fin k₂), fun idx => B₁ (equiv idx).1 ∩ B₂ (equiv idx).2, ?_, ?_⟩
  · intro idx
    let i := (equiv idx).1
    let j := (equiv idx).2
    refine ⟨e₁ i ∪ e₂ j, p₁ i ∪ p₂ j, ?_⟩
    dsimp only
    rw [h₁ i, h₂ j]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    constructor
    · rintro ⟨⟨he1, hp1⟩, ⟨he2, hp2⟩⟩
      exact ⟨fun p hp => hp.elim (he1 p) (he2 p), fun q hq => hq.elim (hp1 q) (hp2 q)⟩
    · rintro ⟨he, hp⟩
      exact ⟨⟨fun p h => he p (Or.inl h), fun q h => hp q (Or.inl h)⟩,
        ⟨fun p h => he p (Or.inr h), fun q h => hp q (Or.inr h)⟩⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      refine ⟨equiv.symm (i, j), ?_⟩
      simpa using ⟨hi, hj⟩
    · rintro ⟨idx, h1, h2⟩
      exact ⟨⟨(equiv idx).1, h1⟩, ⟨(equiv idx).2, h2⟩⟩

private lemma isSemialgebraic_biInter_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin n → ℝ)) (hF : ∀ i ∈ s, IsSemialgebraic (F i)) :
    IsSemialgebraic (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSemialgebraic_univ n
  | @insert a t ha ih =>
    rw [Finset.set_biInter_insert]
    exact isSemialgebraic_inter (hF a (Finset.mem_insert_self a t))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma isSemialgebraic_biUnion_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin n → ℝ)) (hF : ∀ i ∈ s, IsSemialgebraic (F i)) :
    IsSemialgebraic (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isSemialgebraic_empty n
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isSemialgebraic_union (hF a (Finset.mem_insert_self a t))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma isSemialgebraic_eq_zero {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | MvPolynomial.eval x p = 0 } :=
  ⟨1, fun _ => { x | MvPolynomial.eval x p = 0 },
    fun _ => ⟨{p}, ∅, by ext x; simp⟩, by ext x; simp⟩

private lemma isSemialgebraic_pos {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | 0 < MvPolynomial.eval x p } :=
  ⟨1, fun _ => { x | 0 < MvPolynomial.eval x p },
    fun _ => ⟨∅, {p}, by ext x; simp⟩, by ext x; simp⟩

private lemma isSemialgebraic_nonneg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSemialgebraic { x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x p } := by
  have hrew : { x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x p } =
      { x | MvPolynomial.eval x p = 0 } ∪ { x | 0 < MvPolynomial.eval x p } := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, le_iff_eq_or_lt, eq_comm]
  rw [hrew]
  exact isSemialgebraic_union (isSemialgebraic_eq_zero p) (isSemialgebraic_pos p)

private lemma isSemialgebraic_compl {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsSemialgebraic S) : IsSemialgebraic Sᶜ := by
  rcases hS with ⟨k, B, hB, rfl⟩
  rw [Set.compl_iUnion]
  have hrew : ⋂ i : Fin k, (B i)ᶜ = ⋂ i ∈ (Finset.univ : Finset (Fin k)), (B i)ᶜ := by simp
  rw [hrew]
  apply isSemialgebraic_biInter_finset
  intro i _
  rcases hB i with ⟨eqs, pos, hBi⟩
  rw [hBi]
  have hcompl_eq :
      { x : Fin n → ℝ | (∀ p ∈ eqs, MvPolynomial.eval x p = 0) ∧
          (∀ q ∈ pos, 0 < MvPolynomial.eval x q) }ᶜ =
      (⋃ p ∈ eqs, ({ x | 0 < MvPolynomial.eval x p } ∪ { x | 0 < MvPolynomial.eval x (-p) })) ∪
      (⋃ q ∈ pos, ({ x | MvPolynomial.eval x q = 0 } ∪ { x | 0 < MvPolynomial.eval x (-q) })) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      map_neg, neg_pos]
    constructor
    · intro h
      rw [not_and_or] at h
      rcases h with he | hp
      · push Not at he
        rcases he with ⟨p, hp_in, hp_ne⟩
        left; exact ⟨p, hp_in, lt_or_gt_of_ne hp_ne |>.symm⟩
      · push Not at hp
        rcases hp with ⟨q, hq_in, hq_le⟩
        right; exact ⟨q, hq_in, eq_or_lt_of_le hq_le⟩
    · rintro (⟨p, hp_in, hp_gt | hp_lt⟩ | ⟨q, hq_in, hq0 | hq_lt⟩) ⟨he, hp⟩
      · linarith [he p hp_in]
      · linarith [he p hp_in]
      · linarith [hp q hq_in]
      · linarith [hp q hq_in]
  rw [hcompl_eq]
  refine isSemialgebraic_union ?_ ?_
  · exact isSemialgebraic_biUnion_finset eqs _ fun p _ =>
      isSemialgebraic_union (isSemialgebraic_pos p) (isSemialgebraic_pos (-p))
  · exact isSemialgebraic_biUnion_finset pos _ fun q _ =>
      isSemialgebraic_union (isSemialgebraic_eq_zero q) (isSemialgebraic_pos (-q))

/-- Lifting a semialgebraic set in `ℝ^n` to `ℝ^{n + m}` via an `MvPolynomial` coordinate pullback. -/
private lemma isSemialgebraic_preimage_rename {n m : ℕ} (f : Fin n → Fin m)
    {S : Set (Fin n → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic { y : Fin m → ℝ | (fun i => y (f i)) ∈ S } := by
  rcases hS with ⟨k, B, hB, rfl⟩
  choose eqs pos hBeq using hB
  refine ⟨k, fun i => { y | (fun j => y (f j)) ∈ B i }, ?_, ?_⟩
  · intro i
    classical
    refine ⟨eqs i |>.image (MvPolynomial.rename f), pos i |>.image (MvPolynomial.rename f), ?_⟩
    dsimp only
    rw [hBeq i]
    ext y
    simp only [Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, MvPolynomial.eval_rename]
    rfl
  · ext y; simp

private lemma fin_append_castAdd {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) (i : Fin n) :
    Fin.append x z ⟨i.1, by omega⟩ = x i := by
  have heq : (⟨i.1, by omega⟩ : Fin (n + m)) = Fin.castAdd m i := rfl
  rw [heq, Fin.append_left]

private lemma fin_append_natAdd {n m : ℕ} (x : Fin n → ℝ) (z : Fin m → ℝ) (j : Fin m) :
    Fin.append x z ⟨n + j.1, by omega⟩ = z j := by
  have heq : (⟨n + j.1, by omega⟩ : Fin (n + m)) = Fin.natAdd n j := rfl
  rw [heq, Fin.append_right]

/-- Projecting out `m` trailing coordinates preserves semialgebraicity, given 1-step `hTS`. -/
private lemma isSemialgebraic_proj_many
    (hTS : ∀ n (S : Set (Fin (n + 1) → ℝ)), IsSemialgebraic S →
      IsSemialgebraic { x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S })
    (n : ℕ) :
    ∀ (m : ℕ) (S : Set (Fin (n + m) → ℝ)), IsSemialgebraic S →
      IsSemialgebraic { x : Fin n → ℝ |
        ∃ z : Fin m → ℝ, Fin.append x z ∈ S } := by
  intro m
  induction m with
  | zero =>
    intro S hS
    have heq : { x : Fin n → ℝ | ∃ z : Fin 0 → ℝ, Fin.append x z ∈ S } = S := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hz⟩
        have h1 : Fin.append x z = x := by
          ext i; exact fin_append_castAdd x z i
        rwa [h1] at hz
      · intro hx
        refine ⟨Fin.elim0, ?_⟩
        have h1 : Fin.append x (Fin.elim0 : Fin 0 → ℝ) = x := by
          ext i; exact fin_append_castAdd x Fin.elim0 i
        rwa [h1]
    rwa [heq]
  | succ m ih =>
    intro S hS
    let S' : Set (Fin (n + m) → ℝ) := { u | ∃ t : ℝ, Fin.snoc u t ∈ S }
    have hS' : IsSemialgebraic S' := hTS (n + m) S hS
    have heq : { x : Fin n → ℝ | ∃ z : Fin (m + 1) → ℝ, Fin.append x z ∈ S } =
        { x : Fin n → ℝ | ∃ z' : Fin m → ℝ, Fin.append x z' ∈ S' } := by
      ext x
      simp only [Set.mem_ofPred_eq, S']
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨Fin.init z, z (Fin.last m), ?_⟩
        have h1 : Fin.snoc (Fin.append x (Fin.init z)) (z (Fin.last m)) = Fin.append x z := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last]
            exact (fin_append_natAdd x z (Fin.last m)).symm
          · intro j
            rw [Fin.snoc_castSucc]
            refine Fin.addCases (fun a => ?_) (fun b => ?_) j
            · rw [Fin.append_left]
              exact (fin_append_castAdd x z a).symm
            · rw [Fin.append_right]
              exact (fin_append_natAdd x z b.castSucc).symm
        rwa [h1]
      · rintro ⟨z', t, ht⟩
        refine ⟨Fin.snoc z' t, ?_⟩
        have h1 : Fin.append x (Fin.snoc z' t) = Fin.snoc (Fin.append x z') t := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last]
            change Fin.append x (Fin.snoc z' t) ⟨n + m, by omega⟩ = t
            have h := fin_append_natAdd x (Fin.snoc z' t) (Fin.last m)
            simpa [Fin.snoc_last] using h
          · intro j
            rw [Fin.snoc_castSucc]
            refine Fin.addCases (fun a => ?_) (fun b => ?_) j
            · rw [Fin.append_left]
              exact fin_append_castAdd x (Fin.snoc z' t) a
            · rw [Fin.append_right]
              have h := fin_append_natAdd x (Fin.snoc z' t) b.castSucc
              rw [Fin.snoc_castSucc] at h
              exact h
        rwa [h1]
    rw [heq]
    exact ih S' hS'

/-- Interior of a semialgebraic set in `ℝ²` is semialgebraic, given `hTS`. -/
private lemma isSemialgebraic_interior_R2
    (hTS : ∀ n (S : Set (Fin (n + 1) → ℝ)), IsSemialgebraic S →
      IsSemialgebraic { x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S })
    (S : Set (Fin 2 → ℝ)) (hS : IsSemialgebraic S) :
    IsSemialgebraic (interior S) := by
  -- x ∈ interior S ↔ ∃ r > 0, ¬ ∃ u₀ u₁, (u₀ - x₀)² + (u₁ - x₁)² < r² ∧ u ∉ S.
  let bad5 : Set (Fin 5 → ℝ) :=
    { v | 0 < (v 2) ^ 2 - ((v 3 - v 0) ^ 2 + (v 4 - v 1) ^ 2) ∧ (fun i : Fin 2 => v ⟨3 + i.1, by omega⟩) ∈ Sᶜ }
  have hbad5 : IsSemialgebraic bad5 := by
    let p_ball : MvPolynomial (Fin 5) ℝ :=
      (MvPolynomial.X 2) ^ 2 - ((MvPolynomial.X 3 - MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 4 - MvPolynomial.X 1) ^ 2)
    have h1 : IsSemialgebraic { v : Fin 5 → ℝ | 0 < MvPolynomial.eval v p_ball } :=
      isSemialgebraic_pos p_ball
    have h2 : IsSemialgebraic { v : Fin 5 → ℝ | (fun i : Fin 2 => v ⟨3 + i.1, by omega⟩) ∈ Sᶜ } :=
      isSemialgebraic_preimage_rename (fun i : Fin 2 => ⟨3 + i.1, by omega⟩) (isSemialgebraic_compl hS)
    have hrew : bad5 = { v : Fin 5 → ℝ | 0 < MvPolynomial.eval v p_ball } ∩
        { v : Fin 5 → ℝ | (fun i : Fin 2 => v ⟨3 + i.1, by omega⟩) ∈ Sᶜ } := by
      ext v; simp [bad5, p_ball]
    rw [hrew]
    exact isSemialgebraic_inter h1 h2
  -- Project out the last 2 coordinates (u₀, u₁) from Fin (3 + 2) → ℝ to Fin 3 → ℝ.
  let bad3 : Set (Fin 3 → ℝ) := { w | ∃ u : Fin 2 → ℝ, Fin.append w u ∈ bad5 }
  have hbad3 : IsSemialgebraic bad3 := isSemialgebraic_proj_many hTS 3 2 bad5 hbad5
  let good3 : Set (Fin 3 → ℝ) := { w | 0 < w 2 } ∩ bad3ᶜ
  have hgood3 : IsSemialgebraic good3 :=
    isSemialgebraic_inter (by simpa using isSemialgebraic_pos (MvPolynomial.X (2 : Fin 3)))
      (isSemialgebraic_compl hbad3)
  let intSet : Set (Fin 2 → ℝ) := { x | ∃ r : ℝ, Fin.snoc x r ∈ good3 }
  have hint_sa : IsSemialgebraic intSet := hTS 2 good3 hgood3
  have hint_eq : interior S = intSet := by
    ext x
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    simp only [intSet, good3, bad3, bad5, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_compl_iff, not_exists]
    constructor
    · rintro ⟨r, hr_pos, hball⟩
      refine ⟨r, by simpa [Fin.snoc] using hr_pos, ?_⟩
      intro u hu
      have hcoord0 : Fin.append (Fin.snoc x r) u 0 = x 0 := rfl
      have hcoord1 : Fin.append (Fin.snoc x r) u 1 = x 1 := rfl
      have hcoord2 : Fin.append (Fin.snoc x r) u 2 = r := rfl
      have hcoord3 : Fin.append (Fin.snoc x r) u 3 = u 0 := rfl
      have hcoord4 : Fin.append (Fin.snoc x r) u 4 = u 1 := rfl
      have hdist : dist u x < r := by
        rw [dist_pi_lt_iff hr_pos]
        intro i
        have hsq : (u 0 - x 0) ^ 2 + (u 1 - x 1) ^ 2 < r ^ 2 := by
          have h1 := hu.1
          rw [hcoord0, hcoord1, hcoord2, hcoord3, hcoord4] at h1
          linarith
        fin_cases i
        · change dist (u 0) (x 0) < r
          have h0sq : (u 0 - x 0) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (u 1 - x 1)]
          rw [Real.dist_eq, abs_lt]
          constructor <;> nlinarith [hr_pos]
        · change dist (u 1) (x 1) < r
          have h1sq : (u 1 - x 1) ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (u 0 - x 0)]
          rw [Real.dist_eq, abs_lt]
          constructor <;> nlinarith [hr_pos]
      have huS : u ∈ S := hball hdist
      have hu_not : u ∉ S := by
        have h2 := hu.2
        have heq_u : (fun i : Fin 2 => Fin.append (Fin.snoc x r) u ⟨3 + i.1, by omega⟩) = u := by
          ext i; fin_cases i <;> rfl
        rwa [heq_u] at h2
      exact hu_not huS
    · rintro ⟨r, hr_pos, hgood⟩
      have hr_pos' : 0 < r := by simpa [Fin.snoc] using hr_pos
      refine ⟨r / 2, by linarith, fun u hu => ?_⟩
      by_contra hu_not
      apply hgood u
      have hpi := (dist_pi_lt_iff (by linarith : 0 < r / 2)).mp hu
      have h0 : |u 0 - x 0| < r / 2 := by simpa [Real.dist_eq] using hpi 0
      have h1 : |u 1 - x 1| < r / 2 := by simpa [Real.dist_eq] using hpi 1
      have hsq0 : (u 0 - x 0) ^ 2 < (r / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (u 0 - x 0)]
      have hsq1 : (u 1 - x 1) ^ 2 < (r / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (u 1 - x 1)]
      have hcoord0 : Fin.append (Fin.snoc x r) u 0 = x 0 := rfl
      have hcoord1 : Fin.append (Fin.snoc x r) u 1 = x 1 := rfl
      have hcoord2 : Fin.append (Fin.snoc x r) u 2 = r := rfl
      have hcoord3 : Fin.append (Fin.snoc x r) u 3 = u 0 := rfl
      have hcoord4 : Fin.append (Fin.snoc x r) u 4 = u 1 := rfl
      refine ⟨?_, ?_⟩
      · rw [hcoord0, hcoord1, hcoord2, hcoord3, hcoord4]
        nlinarith
      · have heq_u : (fun i : Fin 2 => Fin.append (Fin.snoc x r) u ⟨3 + i.1, by omega⟩) = u := by
          ext i; fin_cases i <;> rfl
        rw [heq_u]
        exact hu_not
  rwa [hint_eq]

/-- Expressing an affine map `(Fin m → ℝ) → ℝ` as an `MvPolynomial (Fin m) ℝ`. -/
private lemma affine_fun_is_mvPoly {m : ℕ} (f : AffineMap ℝ (Fin m → ℝ) ℝ) :
    ∃ p : MvPolynomial (Fin m) ℝ, ∀ v : Fin m → ℝ, MvPolynomial.eval v p = f v := by
  let p : MvPolynomial (Fin m) ℝ :=
    MvPolynomial.C (f 0) + ∑ i : Fin m, MvPolynomial.C (f.linear (Pi.single i 1)) * MvPolynomial.X i
  refine ⟨p, fun v => ?_⟩
  dsimp [p]
  rw [map_add, MvPolynomial.eval_C, map_sum]
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hfv : f v = f 0 + f.linear v := by
    have := f.map_vadd 0 v
    simpa [vadd_eq_add, add_comm] using this
  rw [hfv]
  congr 1
  conv_rhs => rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul, smul_eq_mul, mul_comm]

/-- Theorem 3.1(a), witness 3 (separation): `K_exp ∉ MIP-PSD_{B=∞}`, given Tarski–Seidenberg projection. -/
theorem witness_Kexp_not_in_mip_psd_of_ts
    (hTS : ∀ n (S : Set (Fin (n + 1) → ℝ)), IsSemialgebraic S →
      IsSemialgebraic { x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S }) :
    ¬ InMipPSD TruncatedExpEpigraph := by
  rintro ⟨s, k, s_cont, A, hK_eq⟩
  -- For each y : Fin k → ℤ and M : ℕ, build the lifted truncated fiber in Fin (2 + s_cont) → ℝ.
  let embedXZ : (Fin (2 + s_cont) → ℝ) → EuclideanSpace ℝ (Fin 2) × (Fin s_cont → ℝ) :=
    fun v => (WithLp.toLp 2 (fun i : Fin 2 => v ⟨i.1, by omega⟩),
              fun j : Fin s_cont => v ⟨2 + j.1, by omega⟩)
  let L : (Fin k → ℤ) → ℕ → Set (Fin (2 + s_cont) → ℝ) := fun y M =>
    { v | (∀ i : Fin (2 + s_cont), -(M : ℝ) ≤ v i ∧ v i ≤ (M : ℝ)) ∧
          (A ((embedXZ v).1, intToReal y, (embedXZ v).2)).PosSemidef }
  let S : (Fin k → ℤ) → ℕ → Set (Fin 2 → ℝ) := fun y M =>
    { x | ∃ z : Fin s_cont → ℝ, Fin.append x z ∈ L y M }
  -- Step 1: Every L y M is semialgebraic AND closed (finite intersection of polynomial =0 / ≥0 sets).
  have hL_sa_and_closed : ∀ y M, IsSemialgebraic (L y M) ∧ IsClosed (L y M) := by
    intro y M
    -- Build affine map F : (Fin (2 + s_cont) → ℝ) →ᵃ[ℝ] Matrix (Fin s) (Fin s) ℝ.
    let embLin : (Fin (2 + s_cont) → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) × (Fin k → ℝ) × (Fin s_cont → ℝ)) :=
      { toFun := fun v => ((embedXZ v).1, 0, (embedXZ v).2)
        map_add' := fun u w => by
          ext i
          · rfl
          · simp
          · rfl
        map_smul' := fun c u => by
          ext i
          · rfl
          · simp
          · rfl }
    let embAff : AffineMap ℝ (Fin (2 + s_cont) → ℝ)
        (EuclideanSpace ℝ (Fin 2) × (Fin k → ℝ) × (Fin s_cont → ℝ)) :=
      { toFun := fun v => ((embedXZ v).1, intToReal y, (embedXZ v).2)
        linear := embLin
        map_vadd' := fun p v => by
          ext i
          · simp [embedXZ, embLin, vadd_eq_add, add_comm]
          · simp [embLin, vadd_eq_add]
          · simp [embedXZ, embLin, vadd_eq_add, add_comm] }
    let F : AffineMap ℝ (Fin (2 + s_cont) → ℝ) (Matrix (Fin s) (Fin s) ℝ) := A.comp embAff
    -- Each matrix entry (i, j) is an MvPolynomial in Fin (2 + s_cont).
    have hentry_poly : ∀ (i j : Fin s), ∃ p : MvPolynomial (Fin (2 + s_cont)) ℝ,
        ∀ v, MvPolynomial.eval v p = F v i j := by
      intro i j
      let coordLin : Matrix (Fin s) (Fin s) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact affine_fun_is_mvPoly (coordLin.toAffineMap.comp F)
    choose entryPoly hentry_eval using hentry_poly
    -- Assemble matrix Mpoly over MvPolynomial (Fin (2 + s_cont)) ℝ so Mpoly.map (eval v) = F v!
    let Mpoly : Matrix (Fin s) (Fin s) (MvPolynomial (Fin (2 + s_cont)) ℝ) :=
      Matrix.of fun i j => entryPoly i j
    have hMpoly_eval : ∀ v, Mpoly.map (MvPolynomial.eval v) = F v := by
      intro v; ext i j; exact hentry_eval i j v
    -- Symmetry equations: ∀ i j, entryPoly i j - entryPoly j i = 0.
    let symSet : Set (Fin (2 + s_cont) → ℝ) :=
      ⋂ p ∈ (Finset.univ : Finset (Fin s × Fin s)),
        { v | MvPolynomial.eval v (entryPoly p.1 p.2 - entryPoly p.2 p.1) = 0 }
    have hsym_sa : IsSemialgebraic symSet :=
      isSemialgebraic_biInter_finset Finset.univ _ fun p _ => isSemialgebraic_eq_zero _
    have hsym_cl : IsClosed symSet :=
      isClosed_biInter fun p _ => isClosed_eq (continuous_mvPoly_eval _) continuous_const
    -- Characteristic polynomial coefficients of (-Mpoly): ∀ d ≤ s, coeff d ≥ 0.
    let charPolyMat : Polynomial (MvPolynomial (Fin (2 + s_cont)) ℝ) := Matrix.charpoly (-Mpoly)
    have hchar_eval : ∀ v (d : ℕ),
        MvPolynomial.eval v (charPolyMat.coeff d) = (Matrix.charpoly (-(F v))).coeff d := by
      intro v d
      have hneg : (-Mpoly).map (MvPolynomial.eval v) = -(F v) := by
        rw [← hMpoly_eval v]
        ext i j; simp
      have hmap : charPolyMat.map (MvPolynomial.eval v) = Matrix.charpoly (-(F v)) := by
        dsimp [charPolyMat]
        rw [← hneg, Matrix.charpoly_map]
      rw [← hmap, Polynomial.coeff_map]
    let charSet : Set (Fin (2 + s_cont) → ℝ) :=
      ⋂ d ∈ Finset.range (s + 1), { v | 0 ≤ MvPolynomial.eval v (charPolyMat.coeff d) }
    have hchar_sa : IsSemialgebraic charSet :=
      isSemialgebraic_biInter_finset (Finset.range (s + 1)) _ fun d _ => isSemialgebraic_nonneg _
    have hchar_cl : IsClosed charSet :=
      isClosed_biInter fun d _ => isClosed_le continuous_const (continuous_mvPoly_eval _)
    -- Box constraints: ∀ i, v i + M ≥ 0 ∧ M - v i ≥ 0.
    let boxSet : Set (Fin (2 + s_cont) → ℝ) :=
      ⋂ i ∈ (Finset.univ : Finset (Fin (2 + s_cont))),
        ({ v | 0 ≤ MvPolynomial.eval v (MvPolynomial.X i + MvPolynomial.C (M : ℝ)) } ∩
         { v | 0 ≤ MvPolynomial.eval v (MvPolynomial.C (M : ℝ) - MvPolynomial.X i) })
    have hbox_sa : IsSemialgebraic boxSet :=
      isSemialgebraic_biInter_finset Finset.univ _ fun i _ =>
        isSemialgebraic_inter (isSemialgebraic_nonneg _) (isSemialgebraic_nonneg _)
    have hbox_cl : IsClosed boxSet :=
      isClosed_biInter fun i _ =>
        (isClosed_le continuous_const (continuous_mvPoly_eval _)).inter
          (isClosed_le continuous_const (continuous_mvPoly_eval _))
    have hL_eq : L y M = boxSet ∩ (symSet ∩ charSet) := by
      ext v
      simp only [L, boxSet, symSet, charSet, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_univ, forall_const, Finset.mem_range,
        map_add, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      have hF_eq : F v = A ((embedXZ v).1, intToReal y, (embedXZ v).2) := rfl
      rw [← hF_eq]
      constructor
      · rintro ⟨hbox, hpsd⟩
        refine ⟨fun i => ⟨by linarith [(hbox i).1], by linarith [(hbox i).2]⟩, ?_, ?_⟩
        · intro p
          rw [hentry_eval, hentry_eval]
          have hsym := hpsd.isHermitian
          have hij : (F v) p.2 p.1 = (F v) p.1 p.2 := by
            have := congr_fun (congr_fun hsym p.1) p.2
            simpa [Matrix.conjTranspose_apply] using this
          linarith
        · intro d _
          rw [hchar_eval]
          exact (step_psd_charpoly_semialgebraic s (F v) hpsd.isHermitian).mp hpsd d
      · rintro ⟨hbox, hsym, hch⟩
        have hHerm : (F v).IsHermitian := by
          ext i j
          have h1 := hsym (j, i)
          rw [hentry_eval, hentry_eval] at h1
          simp only [Matrix.conjTranspose_apply, star_trivial]
          linarith
        refine ⟨fun i => ⟨by linarith [(hbox i).1], by linarith [(hbox i).2]⟩, ?_⟩
        rw [step_psd_charpoly_semialgebraic s (F v) hHerm]
        intro d
        by_cases hd : d < s + 1
        · have := hch d hd; rwa [hchar_eval] at this
        · push Not at hd
          have hdeg : (Matrix.charpoly (-(F v))).natDegree = s := by
            rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [hL_eq]
    exact ⟨isSemialgebraic_inter hbox_sa (isSemialgebraic_inter hsym_sa hchar_sa),
      hbox_cl.inter (hsym_cl.inter hchar_cl)⟩
  -- Step 2: Every S y M is semialgebraic (via isSemialgebraic_proj_many) and compact (hence closed).
  have hS_sa : ∀ y M, IsSemialgebraic (S y M) := fun y M =>
    isSemialgebraic_proj_many hTS 2 s_cont (L y M) (hL_sa_and_closed y M).1
  have hS_closed : ∀ y M, IsClosed (S y M) := by
    intro y M
    have hL_comp : IsCompact (L y M) := by
      refine (isCompact_univ_pi fun (_ : Fin (2 + s_cont)) => isCompact_Icc (a := -(M : ℝ)) (b := (M : ℝ))).of_isClosed_subset
        (hL_sa_and_closed y M).2 ?_
      intro v hv i _
      exact hv.1 i
    -- S y M is the continuous image of L y M under projection to the first 2 coordinates.
    let proj2 : (Fin (2 + s_cont) → ℝ) → (Fin 2 → ℝ) := fun v i => v ⟨i.1, by omega⟩
    have hS_img : S y M = proj2 '' L y M := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨Fin.append x z, hz, ?_⟩
        ext i; exact fin_append_castAdd x z i
      · rintro ⟨v, hv, rfl⟩
        refine ⟨fun j => v ⟨2 + j.1, by omega⟩, ?_⟩
        have h1 : Fin.append (proj2 v) (fun j => v ⟨2 + j.1, by omega⟩) = v := by
          ext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · rw [Fin.append_left]; rfl
          · rw [Fin.append_right]; rfl
        rwa [h1]
    rw [hS_img]
    exact (hL_comp.image (continuous_pi fun i => continuous_apply _)).isClosed
  -- Step 3: Baire Category on [0, 1] produces (y*, M*) and an open interval (a, b) ⊆ [0, 1]
  -- such that ∀ t ∈ (a, b), ![t, exp t] ∈ S y* M*.
  let I01 := { t : ℝ // t ∈ Set.Icc (0 : ℝ) 1 }
  have : CompleteSpace I01 := isClosed_Icc.completeSpace_coe
  let F : ((Fin k → ℤ) × ℕ) → Set I01 := fun p => { t | ![t.1, Real.exp t.1] ∈ S p.1 p.2 }
  have hF_closed : ∀ p, IsClosed (F p) := by
    intro p
    have hcont : Continuous (fun t : I01 => (![t.1, Real.exp t.1] : Fin 2 → ℝ)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_subtype_val
      · exact Real.continuous_exp.comp continuous_subtype_val
    exact (hS_closed p.1 p.2).preimage hcont
  have hF_cov : ⋃ p : (Fin k → ℤ) × ℕ, F p = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, Set.mem_ofPred_eq]
    have hpt_K : WithLp.toLp 2 ![t.1, Real.exp t.1] ∈ TruncatedExpEpigraph := by
      have ht0 : 0 ≤ t.1 := t.2.1
      have ht1 : t.1 ≤ 1 := t.2.2
      exact ⟨ht0, ht1, le_of_lt (Real.exp_pos _), Real.exp_le_exp.mpr ht1, le_refl _⟩
    rw [hK_eq] at hpt_K
    rcases hpt_K with ⟨y, z, hAz⟩
    let v : Fin (2 + s_cont) → ℝ := Fin.append ![t.1, Real.exp t.1] z
    let vals : Finset ℝ := Finset.univ.image (fun i => |v i|)
    let M : ℕ := Nat.ceil (vals.max' (Finset.univ_nonempty.image _))
    refine ⟨(y, M), z, ?_, ?_⟩
    · intro i
      have hle : |v i| ≤ (M : ℝ) :=
        le_trans (Finset.le_max' vals |v i| (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
          (Nat.le_ceil _)
      exact abs_le.mp hle
    · have hemb1 : (embedXZ v).1 = WithLp.toLp 2 ![t.1, Real.exp t.1] := by
        ext i; exact fin_append_castAdd ![t.1, Real.exp t.1] z i
      have hemb2 : (embedXZ v).2 = z := by
        ext j; exact fin_append_natAdd ![t.1, Real.exp t.1] z j
      rw [hemb1, hemb2]
      exact hAz
  have hex_int : ∃ p : (Fin k → ℤ) × ℕ, (interior (F p)).Nonempty := by
    by_contra hno
    push Not at hno
    have hopen : ∀ p, IsOpen (F p)ᶜ := fun p => (hF_closed p).isOpen_compl
    have hdense : ∀ p, Dense (F p)ᶜ := by
      intro p
      rw [dense_iff_closure_eq, closure_compl, Set.compl_univ_iff]
      exact hno p
    have hall := dense_iInter_of_isOpen hopen hdense
    have hemp : (⋂ p, (F p)ᶜ) = ∅ := by
      rw [← Set.compl_iUnion, hF_cov, Set.compl_univ]
    rw [hemp] at hall
    have h0 : (⟨0, by norm_num, by norm_num⟩ : I01) ∈ closure (∅ : Set I01) := hall _
    simp at h0
  rcases hex_int with ⟨⟨ystar, Mstar⟩, ⟨t₀, ht₀_int⟩⟩
  rcases Metric.isOpen_iff.mp isOpen_interior t₀ ht₀_int with ⟨δ, hδ_pos, hball⟩
  let a : ℝ := max 0 (t₀.1 - δ / 2)
  let b : ℝ := min 1 (t₀.1 + δ / 2)
  have hab : a < b := by
    dsimp [a, b]
    have ht0 : 0 ≤ t₀.1 := t₀.2.1
    have ht1 : t₀.1 ≤ 1 := t₀.2.2
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let Sstar : Set (Fin 2 → ℝ) := S ystar Mstar
  have harc_in_Sstar : ∀ x ∈ Set.Ioo a b, ![x, Real.exp x] ∈ Sstar := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (le_max_left _ _) (le_of_lt hx.1), le_trans (le_of_lt hx.2) (min_le_left _ _)⟩
    have hx_ball : (⟨x, hx01⟩ : I01) ∈ Metric.ball t₀ δ := by
      rw [Metric.mem_ball]
      change |x - t₀.1| < δ
      have h1 : t₀.1 - δ / 2 < x := lt_of_le_of_lt (le_max_right _ _) hx.1
      have h2 : x < t₀.1 + δ / 2 := lt_of_lt_of_le hx.2 (min_le_right _ _)
      rw [abs_lt]; constructor <;> linarith
    exact (interior_subset (hball hx_ball) : (⟨x, hx01⟩ : I01) ∈ F (ystar, Mstar))
  -- Step 4: Every ![x, exp x] (x ∈ (a, b)) lies in frontier Sstar = Sstar \ interior Sstar.
  have hSstar_sub_K : ∀ u ∈ Sstar, WithLp.toLp 2 u ∈ TruncatedExpEpigraph := by
    intro u ⟨z, _, hAz⟩
    rw [hK_eq]
    refine ⟨ystar, z, ?_⟩
    have h1 : (embedXZ (Fin.append u z)).1 = WithLp.toLp 2 u := by
      ext i; exact fin_append_castAdd u z i
    have h2 : (embedXZ (Fin.append u z)).2 = z := by
      ext j; exact fin_append_natAdd u z j
    rwa [h1, h2] at hAz
  have harc_in_front : ∀ x ∈ Set.Ioo a b, ![x, Real.exp x] ∈ frontier Sstar := by
    intro x hx
    rw [frontier, (hS_closed ystar Mstar).closure_eq]
    refine ⟨harc_in_Sstar x hx, ?_⟩
    intro hint
    rcases Metric.isOpen_iff.mp isOpen_interior ![x, Real.exp x] hint with ⟨ε, hε, hball_S⟩
    let u : Fin 2 → ℝ := ![x, Real.exp x - ε / 2]
    have hu_ball : u ∈ Metric.ball (![x, Real.exp x] : Fin 2 → ℝ) ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simpa [u, Real.dist_eq] using hε
      · change dist (Real.exp x - ε / 2) (Real.exp x) < ε
        rw [Real.dist_eq, show Real.exp x - ε / 2 - Real.exp x = -(ε / 2) by ring,
          abs_neg, abs_of_pos (by linarith : 0 < ε / 2)]
        linarith
    have hu_K := hSstar_sub_K u (interior_subset (hball_S hu_ball))
    have hle : Real.exp x ≤ Real.exp x - ε / 2 := by simpa [TruncatedExpEpigraph, u] using hu_K.2.2.2.2
    linarith
  -- Step 5: frontier Sstar is semialgebraic with empty interior ⇒ annihilated by nonzero P ⇒ contradicts transcendence!
  have hfront_sa : IsSemialgebraic (frontier Sstar) := by
    rw [frontier, (hS_closed ystar Mstar).closure_eq]
    exact isSemialgebraic_inter (hS_sa ystar Mstar)
      (isSemialgebraic_compl (isSemialgebraic_interior_R2 hTS Sstar (hS_sa ystar Mstar)))
  have hfront_int_empty : interior (frontier Sstar) = ∅ := by
    rw [frontier, (hS_closed ystar Mstar).closure_eq]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (interior_subset hx).2 (interior_mono Set.sdiff_subset hx)
  rcases step_closed_semialgebraic_boundary_poly (frontier Sstar) hfront_sa hfront_int_empty with
    ⟨P, hP_ne, hP_zero⟩
  rcases step_exp_transcendental_on_interval a b hab P hP_ne with ⟨x, hx, hne⟩
  exact hne (hP_zero _ (harc_in_front x hx))

end ConicMIP.Proofs
