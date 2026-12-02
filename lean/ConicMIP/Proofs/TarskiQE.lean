-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Pairwise
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import ConicMIP.Defs.Semialgebraic

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Tarski–Seidenberg Quantifier Elimination over `ℝ` (Cohen–Hörmander Proof)

Self-contained proof of `step_tarski_seidenberg_proj` (projection of any semialgebraic
subset of `ℝ^{n+1}` to `ℝ^n` is semialgebraic) from Lean's three standard axioms alone.
-/

noncomputable section

namespace ConicMIP.Proofs

open ConicMIP

/-! ## 1. Three-Valued Signs and Boolean Algebra of Semialgebraic Sets -/

inductive Sign3 where
  | neg : Sign3
  | zero : Sign3
  | pos : Sign3
  deriving DecidableEq

instance : Fintype Sign3 where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

def negSign : Sign3 → Sign3
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

lemma negSign_negSign (s : Sign3) : negSign (negSign s) = s := by
  cases s <;> rfl

lemma negSign_inj {s₁ s₂ : Sign3} (h : negSign s₁ = negSign s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> simp_all [negSign]

def signOf (r : ℝ) : Sign3 :=
  if r < 0 then .neg else if r = 0 then .zero else .pos

lemma signOf_eq_neg {r : ℝ} : signOf r = .neg ↔ r < 0 := by
  unfold signOf; split_ifs with h1 h2 <;> simp_all

lemma signOf_eq_zero {r : ℝ} : signOf r = .zero ↔ r = 0 := by
  unfold signOf; split_ifs with h1 h2 <;> simp_all
  exact ne_of_lt h1

lemma signOf_eq_pos {r : ℝ} : signOf r = .pos ↔ 0 < r := by
  unfold signOf; split_ifs with h1 h2 <;> simp_all
  · exact le_of_lt h1
  · exact lt_of_le_of_ne h1 (Ne.symm h2)

lemma signOf_neg (r : ℝ) : signOf (-r) = negSign (signOf r) := by
  unfold signOf negSign
  by_cases hr : r < 0
  · have hpos : 0 < -r := by linarith
    simp [hr, not_lt_of_ge (le_of_lt hpos), ne_of_gt hpos]
  · by_cases hr0 : r = 0
    · simp [hr0]
    · have hpos : 0 < r := lt_of_le_of_ne (le_of_not_gt hr) (Ne.symm hr0)
      have hneg : -r < 0 := by linarith
      simp [not_lt_of_ge (le_of_lt hpos), ne_of_gt hpos, hneg]

lemma signOf_mul_pos {c r : ℝ} (hc : 0 < c) : signOf (c * r) = signOf r := by
  unfold signOf
  by_cases hr : r < 0
  · have h1 : c * r < 0 := mul_neg_of_pos_of_neg hc hr
    simp [hr, h1]
  · by_cases hr0 : r = 0
    · simp [hr0]
    · have hpos : 0 < r := lt_of_le_of_ne (le_of_not_gt hr) (Ne.symm hr0)
      have h1 : 0 < c * r := mul_pos hc hpos
      simp [not_lt_of_ge (le_of_lt hpos), not_lt_of_ge (le_of_lt h1), ne_of_gt hpos, ne_of_gt h1]

lemma signOf_mul_neg {c r : ℝ} (hc : c < 0) : signOf (c * r) = negSign (signOf r) := by
  have h : c * r = -((-c) * r) := by ring
  rw [h, signOf_neg, signOf_mul_pos (by linarith)]

lemma isSemialgebraic_of_basic {n : ℕ} {S : Set (Fin n → ℝ)} (h : IsBasicSemialgebraic S) :
    IsSemialgebraic S := by
  refine ⟨1, fun _ => S, fun _ => h, ?_⟩
  ext x; simp

lemma isSemialgebraic_empty (n : ℕ) : IsSemialgebraic (∅ : Set (Fin n → ℝ)) := by
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  ext x; simp

lemma isSemialgebraic_univ (n : ℕ) : IsSemialgebraic (Set.univ : Set (Fin n → ℝ)) :=
  isSemialgebraic_of_basic ⟨∅, ∅, by ext x; simp⟩

lemma isBasicSemialgebraic_inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsBasicSemialgebraic S₁) (h₂ : IsBasicSemialgebraic S₂) :
    IsBasicSemialgebraic (S₁ ∩ S₂) := by
  rcases h₁ with ⟨e₁, p₁, rfl⟩
  rcases h₂ with ⟨e₂, p₂, rfl⟩
  refine ⟨e₁ ∪ e₂, p₁ ∪ p₂, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨fun p hp => hp.elim (h1 p) (h3 p), fun q hq => hq.elim (h2 q) (h4 q)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun p hp => h1 p (Or.inl hp), fun q hq => h2 q (Or.inl hq)⟩,
           ⟨fun p hp => h1 p (Or.inr hp), fun q hq => h2 q (Or.inr hq)⟩⟩

lemma isSemialgebraic_union {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsSemialgebraic S₁) (h₂ : IsSemialgebraic S₂) :
    IsSemialgebraic (S₁ ∪ S₂) := by
  rcases h₁ with ⟨k₁, B₁, hB₁, rfl⟩
  rcases h₂ with ⟨k₂, B₂, hB₂, rfl⟩
  let e := (finSumFinEquiv (m := k₁) (n := k₂)).symm
  refine ⟨k₁ + k₂, fun i => Sum.elim B₁ B₂ (e i), fun i => ?_, ?_⟩
  · dsimp only
    cases h : e i with
    | inl a => exact hB₁ a
    | inr b => exact hB₂ b
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨a, ha⟩ | ⟨b, hb⟩)
      · exact ⟨finSumFinEquiv (Sum.inl a), by simpa [e] using ha⟩
      · exact ⟨finSumFinEquiv (Sum.inr b), by simpa [e] using hb⟩
    · rintro ⟨i, hi⟩
      cases h : e i with
      | inl a => left; rw [h] at hi; exact ⟨a, hi⟩
      | inr b => right; rw [h] at hi; exact ⟨b, hi⟩

lemma isSemialgebraic_inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsSemialgebraic S₁) (h₂ : IsSemialgebraic S₂) :
    IsSemialgebraic (S₁ ∩ S₂) := by
  rcases h₁ with ⟨k₁, B₁, hB₁, rfl⟩
  rcases h₂ with ⟨k₂, B₂, hB₂, rfl⟩
  let e := (finProdFinEquiv (m := k₁) (n := k₂)).symm
  refine ⟨k₁ * k₂, fun i => B₁ (e i).1 ∩ B₂ (e i).2,
    fun i => isBasicSemialgebraic_inter (hB₁ _) (hB₂ _), ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨finProdFinEquiv (a, b), by simpa [e] using And.intro ha hb⟩
  · rintro ⟨i, hi₁, hi₂⟩
    exact ⟨⟨(e i).1, hi₁⟩, ⟨(e i).2, hi₂⟩⟩

lemma isSemialgebraic_biUnion {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin n → ℝ)) (hF : ∀ i ∈ s, IsSemialgebraic (F i)) :
    IsSemialgebraic (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemialgebraic_empty n
  | insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by ext x; simp
    rw [heq]
    exact isSemialgebraic_union (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma isSemialgebraic_biInter {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin n → ℝ)) (hF : ∀ i ∈ s, IsSemialgebraic (F i)) :
    IsSemialgebraic (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSemialgebraic_univ n
  | insert a s ha ih =>
    have heq : (⋂ i ∈ insert a s, F i) = F a ∩ ⋂ i ∈ s, F i := by ext x; simp
    rw [heq]
    exact isSemialgebraic_inter (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma isSemialgebraic_signAtom {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (s : Sign3) :
    IsSemialgebraic { x : Fin n → ℝ | signOf (MvPolynomial.eval x p) = s } := by
  cases s with
  | neg =>
    refine isSemialgebraic_of_basic ⟨∅, {-p}, ?_⟩
    ext x; simp [signOf_eq_neg]
  | zero =>
    refine isSemialgebraic_of_basic ⟨{p}, ∅, ?_⟩
    ext x; simp [signOf_eq_zero]
  | pos =>
    refine isSemialgebraic_of_basic ⟨∅, {p}, ?_⟩
    ext x; simp [signOf_eq_pos]

/-! ## 2. Separating the Last Variable and Even-Power Pseudo-Remainders -/

/-- Ring homomorphism viewing `MvPolynomial (Fin (n + 1)) ℝ` as a univariate polynomial in the
last variable `Fin.last n` over `MvPolynomial (Fin n) ℝ`. -/
def mvToPolyLast (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℝ →+* Polynomial (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.snoc (fun i : Fin n => Polynomial.C (MvPolynomial.X i)) Polynomial.X)

lemma eval_mvToPolyLast {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    ((mvToPolyLast n P).map (MvPolynomial.eval x)).eval t = MvPolynomial.eval (Fin.snoc x t) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [mvToPolyLast, Polynomial.map_C]
  | add p q hp hq =>
    simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, hp]
    congr 1
    simp only [mvToPolyLast, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last, Polynomial.map_X, Polynomial.eval_X]
    · intro j; simp [Fin.snoc_castSucc, Polynomial.map_C, Polynomial.eval_C]

/-- Truncate a polynomial to degree `≤ d`. -/
def truncPoly {R : Type*} [CommRing R] (d : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (q.coeff i)

lemma coeff_truncPoly {R : Type*} [CommRing R] (d : ℕ) (q : Polynomial R) (i : ℕ) :
    (truncPoly d q).coeff i = if i ≤ d then q.coeff i else 0 := by
  simp only [truncPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hi : i ≤ d
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hni; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hni
  · rw [ite_eq_right hi, Finset.sum_eq_zero]
    intro j hj
    have hjlt : j < d + 1 := Finset.mem_range.mp hj
    have hne : j ≠ i := by omega
    simp [hne]

lemma natDegree_truncPoly_le {R : Type*} [CommRing R] (d : ℕ) (q : Polynomial R) :
    (truncPoly d q).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_truncPoly, ite_eq_right (by omega)]

lemma map_truncPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (q : Polynomial R) :
    (truncPoly d q).map f = truncPoly d (q.map f) := by
  ext i
  rw [Polynomial.coeff_map, coeff_truncPoly, coeff_truncPoly]
  split_ifs
  · rw [Polynomial.coeff_map]
  · simp

lemma truncPoly_eq_of_natDegree_le {R : Type*} [CommRing R] {d : ℕ} {q : Polynomial R}
    (hq : q.natDegree ≤ d) : truncPoly d q = q := by
  ext i
  rw [coeff_truncPoly]
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- One even-power pseudo-division step reducing a polynomial of degree `≤ k` modulo `truncPoly d q`. -/
def evenPremAux {R : Type*} [CommRing R] (d : ℕ) (q : Polynomial R) :
    ℕ → Polynomial R → Polynomial R
  | 0, p => p
  | k + 1, p =>
    if _hk : k + 1 < d then p
    else
      let c := q.coeff d
      let qd := truncPoly d q
      let p' := Polynomial.C (c ^ 2) * p -
        Polynomial.C (p.coeff (k + 1) * c) * Polynomial.X ^ (k + 1 - d) * qd
      evenPremAux d q k p'

/-- Even-power pseudo-remainder of `p` modulo `truncPoly d q` (for `d ≥ 1`), returning a
polynomial of `natDegree ≤ d - 1` that agrees in sign with `p` at every real root of `q`
whenever `q` has exact degree `d`. -/
def evenPremD {R : Type*} [CommRing R] (d : ℕ) (p q : Polynomial R) : Polynomial R :=
  evenPremAux d q p.natDegree p

lemma natDegree_evenPremAux_le {R : Type*} [CommRing R] (d : ℕ) (hd : 1 ≤ d)
    (q : Polynomial R) :
    ∀ k p, p.natDegree ≤ k → (evenPremAux d q k p).natDegree ≤ d - 1 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    simp only [evenPremAux]
    omega
  | succ k ih =>
    intro p hp
    simp only [evenPremAux]
    split_ifs with hk
    · omega
    · refine ih _ ?_
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rw [mul_assoc, Polynomial.coeff_C_mul]
      have hmul : (Polynomial.X ^ (k + 1 - d) * truncPoly d q).coeff j =
          if k + 1 - d ≤ j then (truncPoly d q).coeff (j - (k + 1 - d)) else 0 := by
        rw [Polynomial.coeff_X_pow_mul']
      rw [hmul]
      by_cases hjeq : j = k + 1
      · subst hjeq
        have hle : k + 1 - d ≤ k + 1 := Nat.sub_le _ _
        rw [ite_eq_left hle, show k + 1 - (k + 1 - d) = d by omega, coeff_truncPoly, ite_eq_left le_rfl]
        ring
      · have hjgt : k + 1 < j := by omega
        have hpj : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hpj, mul_zero]
        split_ifs with hle
        · rw [coeff_truncPoly, ite_eq_right (by omega), mul_zero, sub_self]
        · simp

lemma natDegree_evenPremD_le {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (p q : Polynomial R) :
    (evenPremD d p q).natDegree ≤ d - 1 :=
  natDegree_evenPremAux_le d hd q p.natDegree p le_rfl

lemma eval_evenPremAux {n : ℕ} (d : ℕ) (q : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (t : ℝ)
    (hq_deg : (q.map (MvPolynomial.eval x)).natDegree ≤ d)
    (hq_root : (q.map (MvPolynomial.eval x)).eval t = 0) :
    ∀ k p, ∃ s : ℕ,
      (((MvPolynomial.eval x (q.coeff d)) ^ 2) ^ s) * ((p.map (MvPolynomial.eval x)).eval t) =
        ((evenPremAux d q k p).map (MvPolynomial.eval x)).eval t := by
  intro k
  induction k with
  | zero => intro p; exact ⟨0, by simp [evenPremAux]⟩
  | succ k ih =>
    intro p
    simp only [evenPremAux]
    split_ifs with hk
    · exact ⟨0, by simp⟩
    · let c := q.coeff d
      let qd := truncPoly d q
      let p' := Polynomial.C (c ^ 2) * p -
        Polynomial.C (p.coeff (k + 1) * c) * Polynomial.X ^ (k + 1 - d) * qd
      rcases ih p' with ⟨s, hs⟩
      refine ⟨s + 1, ?_⟩
      have hqd_root : (qd.map (MvPolynomial.eval x)).eval t = 0 := by
        rw [map_truncPoly, truncPoly_eq_of_natDegree_le hq_deg]; exact hq_root
      have hp'_eval : (p'.map (MvPolynomial.eval x)).eval t =
          (MvPolynomial.eval x c) ^ 2 * (p.map (MvPolynomial.eval x)).eval t := by
        simp only [p', Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, map_pow, hqd_root, mul_zero, sub_zero]
      rw [← hs, hp'_eval, pow_succ]
      ring

lemma sign_eval_evenPremD {n : ℕ} {d : ℕ} (p q : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (t : ℝ)
    (hq_deg : (q.map (MvPolynomial.eval x)).natDegree ≤ d)
    (hq_lead : MvPolynomial.eval x (q.coeff d) ≠ 0)
    (hq_root : (q.map (MvPolynomial.eval x)).eval t = 0) :
    signOf ((p.map (MvPolynomial.eval x)).eval t) =
      signOf (((evenPremD d p q).map (MvPolynomial.eval x)).eval t) := by
  rcases eval_evenPremAux d q x t hq_deg hq_root p.natDegree p with ⟨s, hs⟩
  dsimp only [evenPremD]
  rw [← hs]
  have hpos : 0 < ((MvPolynomial.eval x (q.coeff d)) ^ 2) ^ s :=
    pow_pos (sq_pos_of_ne_zero hq_lead) s
  exact (signOf_mul_pos hpos).symm

/-! ## 3. Sample Points, Sign Tables, and Cell-Refinement Collapse -/

/-- Strictly sorted list of sample points interleaving open intervals and points of `L`. -/
def sampleMid (a : ℝ) : List ℝ → List ℝ
  | [] => [a + 1]
  | b :: rest => (a + b) / 2 :: b :: sampleMid b rest

def samplePoints : List ℝ → List ℝ
  | [] => [0]
  | r :: rest => (r - 1) :: r :: sampleMid r rest

lemma sampleMid_length (a : ℝ) (L : List ℝ) :
    (sampleMid a L).length = 2 * L.length + 1 := by
  induction L generalizing a with
  | nil => simp [sampleMid]
  | cons b rest ih => simp [sampleMid, ih]; omega

lemma samplePoints_length (L : List ℝ) :
    (samplePoints L).length = 2 * L.length + 1 := by
  cases L with
  | nil => simp [samplePoints]
  | cons r rest => simp [samplePoints, sampleMid_length]; omega

lemma sampleMid_getElem_odd (a : ℝ) (L : List ℝ) :
    ∀ (j : ℕ) (hj : j < L.length),
      (sampleMid a L)[2 * j + 1]'(by rw [sampleMid_length]; omega) = L[j] := by
  induction L generalizing a with
  | nil => intro j hj; simp at hj
  | cons b rest ih =>
    intro j hj
    cases j with
    | zero => simp [sampleMid]
    | succ j' =>
      simp only [List.length_cons] at hj
      have heq : 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 := by omega
      simp only [heq, sampleMid, List.getElem_cons_succ]
      exact ih b j' (by omega)

lemma samplePoints_getElem_odd (L : List ℝ) (j : ℕ) (hj : j < L.length) :
    (samplePoints L)[2 * j + 1]'(by rw [samplePoints_length]; omega) = L[j] := by
  cases L with
  | nil => simp at hj
  | cons r rest =>
    cases j with
    | zero => simp [samplePoints]
    | succ j' =>
      simp only [List.length_cons] at hj
      have heq : 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 := by omega
      simp only [heq, samplePoints, List.getElem_cons_succ]
      exact sampleMid_getElem_odd r rest j' (by omega)

lemma sampleMid_getElem_even (a : ℝ) (L : List ℝ) (hL : (a :: L).Pairwise (· < ·)) :
    ∀ (j : ℕ) (hj : j ≤ L.length),
      (if h0 : j = 0 then a else L[j - 1]'(by omega)) <
        (sampleMid a L)[2 * j]'(by rw [sampleMid_length]; omega) ∧
      (∀ (hl : j < L.length),
        (sampleMid a L)[2 * j]'(by rw [sampleMid_length]; omega) < L[j]) := by
  induction L generalizing a with
  | nil =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    refine ⟨?_, fun hl => by simp at hl⟩
    simp [sampleMid]
  | cons b rest ih =>
    have hab : a < b := (List.pairwise_cons.mp hL).1 b List.mem_cons_self
    have hrest : (b :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp hL).2
    intro j hj
    cases j with
    | zero =>
      simp only [sampleMid, ↓reduceDIte, Nat.mul_zero, List.getElem_cons_zero]
      constructor
      · linarith
      · intro _; linarith
    | succ j' =>
      have hj' : j' ≤ rest.length := by simpa using hj
      have hrec := ih b hrest j' hj'
      have hidx : (sampleMid a (b :: rest))[2 * (j' + 1)]'(by rw [sampleMid_length]; simp; omega) =
          (sampleMid b rest)[2 * j']'(by rw [sampleMid_length]; omega) := by
        have heq : 2 * (j' + 1) = (2 * j') + 2 := by omega
        simp only [heq, sampleMid, List.getElem_cons_succ]
      constructor
      · rw [hidx]
        cases j' with
        | zero => simpa using hrec.1
        | succ j'' => simpa using hrec.1
      · intro hl
        rw [hidx]
        have hl' : j' < rest.length := by simpa using hl
        simpa using hrec.2 hl'

lemma samplePoints_getElem_even (L : List ℝ) (hL : L.Pairwise (· < ·))
    (j : ℕ) (hj : j ≤ L.length) :
    (∀ (h0 : 0 < j), L[j - 1]'(by omega) <
        (samplePoints L)[2 * j]'(by rw [samplePoints_length]; omega)) ∧
    (∀ (hl : j < L.length),
        (samplePoints L)[2 * j]'(by rw [samplePoints_length]; omega) < L[j]) := by
  cases L with
  | nil =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact ⟨fun h0 => by omega, fun hl => by simp at hl⟩
  | cons r rest =>
    cases j with
    | zero =>
      refine ⟨fun h0 => by omega, fun _ => ?_⟩
      simp [samplePoints]
    | succ j' =>
      have hj' : j' ≤ rest.length := by simpa using hj
      have hrec := sampleMid_getElem_even r rest hL j' hj'
      have hidx : (samplePoints (r :: rest))[2 * (j' + 1)]'(by rw [samplePoints_length]; simp; omega) =
          (sampleMid r rest)[2 * j']'(by rw [sampleMid_length]; omega) := by
        have heq : 2 * (j' + 1) = (2 * j') + 2 := by omega
        simp only [heq, samplePoints, List.getElem_cons_succ]
      constructor
      · intro _
        rw [hidx]
        cases j' with
        | zero => simpa using hrec.1
        | succ j'' => simpa using hrec.1
      · intro hl
        rw [hidx]
        have hl' : j' < rest.length := by simpa using hl
        simpa using hrec.2 hl'

lemma samplePoints_pairwise_lt (L : List ℝ) (hL : L.Pairwise (· < ·)) :
    (samplePoints L).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hlt_adj : ∀ k (hk : k + 1 < (samplePoints L).length),
      (samplePoints L)[k]'(by omega) < (samplePoints L)[k + 1]'hk := by
    intro k hk
    rw [samplePoints_length] at hk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hm : m < L.length := by omega
      have hev := (samplePoints_getElem_even L hL m (le_of_lt hm)).2 hm
      have hodd := samplePoints_getElem_odd L m hm
      have h2m : m + m = 2 * m := by omega
      simp only [h2m, hodd]
      exact hev
    · have hm : m + 1 ≤ L.length := by omega
      have hodd := samplePoints_getElem_odd L m (by omega)
      have hev := (samplePoints_getElem_even L hL (m + 1) hm).1 (by omega)
      have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      simp only [h1, hodd]
      exact hev
  have hchain : ∀ d, ∀ i (hi : i + d < (samplePoints L).length), 0 < d →
      (samplePoints L)[i]'(by omega) < (samplePoints L)[i + d]'hi := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d ih =>
      intro i hi _
      cases d with
      | zero => exact hlt_adj i hi
      | succ d' =>
        exact lt_trans (ih i (by omega) (by omega))
          (hlt_adj (i + (d' + 1)) (by simpa [Nat.add_assoc] using hi))
  have hd : j = i + (j - i) := by omega
  simpa [← hd] using hchain (j - i) i (by omega) (by omega)

lemma mem_samplePoints_of_mem {L : List ℝ} {r : ℝ} (hr : r ∈ L) : r ∈ samplePoints L := by
  rcases List.mem_iff_getElem.mp hr with ⟨j, hj, rfl⟩
  rw [← samplePoints_getElem_odd L j hj]
  exact List.getElem_mem _

/-- Two strictly increasing lists with the same elements are equal. -/
lemma list_eq_of_pairwise_lt_of_mem_iff {L₁ L₂ : List ℝ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (List.mem_cons_self)) (by simp)
  | cons a as ih =>
    cases L₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self)) (by simp)
    | cons b bs =>
      have ha_le : a ≤ b := by
        have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self)
        rcases List.mem_cons.mp hb_in with rfl | hb'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp h₁).1 b hb')
      have hb_le : b ≤ a := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self)
        rcases List.mem_cons.mp ha_in with rfl | ha'
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp h₂).1 a ha')
      have hab : a = b := le_antisymm ha_le hb_le
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun x => ?_
      constructor
      · intro hx
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h₁).1 x hx)
        have hx' : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem _ hx)
        exact (List.mem_cons.mp hx').resolve_left hne
      · intro hx
        have hne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h₂).1 x hx)
        have hx' : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem _ hx)
        exact (List.mem_cons.mp hx').resolve_left hne

lemma list_split_at_mem {S : List ℝ} (hS : S.Pairwise (· < ·)) {r : ℝ} (hr : r ∈ S) :
    S = S.filter (fun x => decide (x < r)) ++ r :: S.filter (fun x => decide (r < x)) := by
  have h1 : (S.filter (fun x => decide (x < r))).Pairwise (· < ·) := hS.filter _
  have h2 : (S.filter (fun x => decide (r < x))).Pairwise (· < ·) := hS.filter _
  have hr2 : (r :: S.filter (fun x => decide (r < x))).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2, h2⟩
  have happ : (S.filter (fun x => decide (x < r)) ++ r :: S.filter (fun x => decide (r < x))).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨h1, hr2, fun a ha b hb => ?_⟩
    have har : a < r := of_decide_eq_true (List.mem_filter.mp ha).2
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact har
    · exact lt_trans har (of_decide_eq_true (List.mem_filter.mp hb').2)
  refine list_eq_of_pairwise_lt_of_mem_iff hS happ fun x => ?_
  simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hx
    rcases lt_trichotomy x r with hlt | rfl | hgt
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hx, hgt⟩)
  · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
    · exact hx
    · exact hr
    · exact hx

lemma finset_sort_pairwise_lt (s : Finset ℝ) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := s.pairwise_sort (· ≤ ·)
  have hnd := s.sort_nodup (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (s.sort (· ≤ ·))[i] ≠ (s.sort (· ≤ ·))[j] := by
    intro heq
    have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    simp at this
    omega
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

/-- Collapse adjacent equal entries in a list. -/
def collapseDup {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then collapseDup (b :: rest) else a :: collapseDup (b :: rest)

lemma collapseDup_replicate_append {α : Type*} [DecidableEq α] (a : α) :
    ∀ (m : ℕ) (L : List α),
      (∀ b, L.head? = some b → a ≠ b) →
      collapseDup (List.replicate (m + 1) a ++ L) = a :: collapseDup L := by
  intro m
  induction m with
  | zero =>
    intro L hL
    cases L with
    | nil => simp [collapseDup]
    | cons b rest =>
      have hne : a ≠ b := hL b rfl
      simp [collapseDup, hne]
  | succ m ih =>
    intro L hL
    change collapseDup (a :: a :: (List.replicate m a ++ L)) = a :: collapseDup L
    simp only [collapseDup, ↓reduceIte]
    exact ih L hL

lemma map_eq_replicate_of_const {α β : Type*} (f : α → β) (c : β) (L : List α)
    (h : ∀ x ∈ L, f x = c) : L.map f = List.replicate L.length c := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ,
      h a (List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- Sign vector of a family of univariate real polynomials at `t : ℝ`. -/
def signVec {k : ℕ} (P : Fin k → Polynomial ℝ) (t : ℝ) : Fin k → Sign3 :=
  fun i => signOf ((P i).eval t)

/-- Finite set of all real roots of all nonzero polynomials in `P`. -/
def rootFinset {k : ℕ} (P : Fin k → Polynomial ℝ) : Finset ℝ :=
  Finset.univ.biUnion fun i => (P i).roots.toFinset

lemma mem_rootFinset {k : ℕ} (P : Fin k → Polynomial ℝ) (r : ℝ) :
    r ∈ rootFinset P ↔ ∃ i : Fin k, P i ≠ 0 ∧ (P i).eval r = 0 := by
  simp only [rootFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def]

lemma card_rootFinset_le {k : ℕ} (P : Fin k → Polynomial ℝ) :
    (rootFinset P).card ≤ ∑ i : Fin k, (P i).natDegree := by
  calc (rootFinset P).card
      ≤ ∑ i : Fin k, ((P i).roots.toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ i : Fin k, (P i).natDegree :=
        Finset.sum_le_sum fun i _ =>
          le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' (P i))

/-- Sorted list of all real roots of all nonzero polynomials in `P`. -/
def rootsList {k : ℕ} (P : Fin k → Polynomial ℝ) : List ℝ :=
  (rootFinset P).sort (· ≤ ·)

lemma rootsList_pairwise_lt {k : ℕ} (P : Fin k → Polynomial ℝ) :
    (rootsList P).Pairwise (· < ·) :=
  finset_sort_pairwise_lt _

lemma mem_rootsList {k : ℕ} (P : Fin k → Polynomial ℝ) (r : ℝ) :
    r ∈ rootsList P ↔ ∃ i : Fin k, P i ≠ 0 ∧ (P i).eval r = 0 := by
  rw [rootsList, Finset.mem_sort, mem_rootFinset]

lemma rootsList_length_le {k : ℕ} (P : Fin k → Polynomial ℝ) :
    (rootsList P).length ≤ ∑ i : Fin k, (P i).natDegree := by
  rw [rootsList, Finset.length_sort]
  exact card_rootFinset_le P

/-- The real sign table of a family `P : Fin k → Polynomial ℝ`. -/
def signTable {k : ℕ} (P : Fin k → Polynomial ℝ) : List (Fin k → Sign3) :=
  (samplePoints (rootsList P)).map (signVec P)

lemma signTable_length {k : ℕ} (P : Fin k → Polynomial ℝ) :
    (signTable P).length = 2 * (rootsList P).length + 1 := by
  rw [signTable, List.length_map, samplePoints_length]

lemma signTable_length_le {k D : ℕ} (P : Fin k → Polynomial ℝ)
    (hD : ∀ i, (P i).natDegree ≤ D) :
    (signTable P).length ≤ 2 * (k * D) + 1 := by
  rw [signTable_length]
  have h1 := rootsList_length_le P
  have h2 : ∑ i : Fin k, (P i).natDegree ≤ k * D := by
    calc ∑ i : Fin k, (P i).natDegree
        ≤ ∑ _i : Fin k, D := Finset.sum_le_sum fun i _ => hD i
      _ = k * D := by simp
  omega

/-- IVT constant-sign lemma: if a polynomial has no roots between `a` and `b`,
its sign at `a` equals its sign at `b`. -/
lemma signOf_eval_eq_of_no_roots_between (p : Polynomial ℝ) {a b : ℝ} (hab : a ≤ b)
    (hno : ∀ t, a ≤ t → t ≤ b → p.eval t ≠ 0) :
    signOf (p.eval a) = signOf (p.eval b) := by
  have ha0 : p.eval a ≠ 0 := hno a le_rfl hab
  have hb0 : p.eval b ≠ 0 := hno b hab le_rfl
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · rcases lt_or_gt_of_ne hb0 with hb | hb
    · rw [signOf_eq_neg.mpr ha, signOf_eq_neg.mpr hb]
    · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval a) (p.eval b) := ⟨le_of_lt ha, le_of_lt hb⟩
      rcases intermediate_value_Icc hab p.continuous.continuousOn h0 with ⟨r, ⟨hr1, hr2⟩, hr0⟩
      exact absurd hr0 (hno r hr1 hr2)
  · rcases lt_or_gt_of_ne hb0 with hb | hb
    · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval b) (p.eval a) := ⟨le_of_lt hb, le_of_lt ha⟩
      rcases intermediate_value_Icc' hab p.continuous.continuousOn h0 with ⟨r, ⟨hr1, hr2⟩, hr0⟩
      exact absurd hr0 (hno r hr1 hr2)
    · rw [signOf_eq_pos.mpr ha, signOf_eq_pos.mpr hb]

/-- If `P` has no root of any nonzero `P i` in `[min a b, max a b]`, `signVec P a = signVec P b`. -/
lemma signVec_eq_of_no_roots {k : ℕ} (P : Fin k → Polynomial ℝ) {a b : ℝ}
    (hno : ∀ r ∈ rootsList P, ¬ (min a b ≤ r ∧ r ≤ max a b)) :
    signVec P a = signVec P b := by
  ext i
  by_cases hp : P i = 0
  · simp [signVec, hp]
  · have hno_i : ∀ t, min a b ≤ t → t ≤ max a b → (P i).eval t ≠ 0 := by
      intro t ht1 ht2 ht0
      exact hno t ((mem_rootsList P t).mpr ⟨i, hp, ht0⟩) ⟨ht1, ht2⟩
    rcases le_total a b with hab | hba
    · exact signOf_eval_eq_of_no_roots_between (P i) hab
        (by simpa [min_eq_left hab, max_eq_right hab] using hno_i)
    · exact (signOf_eval_eq_of_no_roots_between (P i) hba
        (by simpa [min_eq_right hba, max_eq_left hba] using hno_i)).symm

lemma exists_gap_of_not_mem {R : List ℝ} (hR : R.Pairwise (· < ·)) {t : ℝ} (ht : t ∉ R) :
    ∃ j : ℕ, ∃ (_hj : j ≤ R.length),
      (∀ (h0 : 0 < j), R[j - 1]'(by omega) < t) ∧
      (∀ (hl : j < R.length), t < R[j]) := by
  induction R with
  | nil => exact ⟨0, le_rfl, fun h0 => by omega, fun hl => by simp at hl⟩
  | cons r rest ih =>
    have htr_ne : t ≠ r := fun h => ht (by simp [h])
    have ht_rest : t ∉ rest := fun h => ht (List.mem_cons_of_mem _ h)
    by_cases htr : t < r
    · exact ⟨0, Nat.zero_le _, fun h0 => by omega, fun _ => by simpa using htr⟩
    · have hrt : r < t := lt_of_le_of_ne (le_of_not_gt htr) (Ne.symm htr_ne)
      rcases ih (List.pairwise_cons.mp hR).2 ht_rest with ⟨j, hj, h1, h2⟩
      refine ⟨j + 1, by simpa using Nat.succ_le_succ hj, fun _ => ?_, fun hl => ?_⟩
      · cases j with
        | zero => simpa using hrt
        | succ j' => simpa using h1 (by omega)
      · simpa using h2 (by simpa using hl)

/-- Every real sign vector realized by `P` appears in `signTable P`. -/
lemma mem_signTable_iff {k : ℕ} (P : Fin k → Polynomial ℝ) (σ : Fin k → Sign3) :
    σ ∈ signTable P ↔ ∃ t : ℝ, signVec P t = σ := by
  constructor
  · intro h
    rw [signTable, List.mem_map] at h
    rcases h with ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    set R := rootsList P
    have hR : R.Pairwise (· < ·) := rootsList_pairwise_lt P
    by_cases htR : t ∈ R
    · rcases List.mem_iff_getElem.mp htR with ⟨j, hj, rfl⟩
      rw [signTable, List.mem_map]
      refine ⟨(samplePoints R)[2 * j + 1]'(by rw [samplePoints_length]; omega),
        List.getElem_mem _, ?_⟩
      rw [samplePoints_getElem_odd R j hj]
    · rcases exists_gap_of_not_mem hR htR with ⟨j, hj, hlo, hhi⟩
      set s := (samplePoints R)[2 * j]'(by rw [samplePoints_length]; omega)
      have hs := samplePoints_getElem_even R hR j hj
      rw [signTable, List.mem_map]
      refine ⟨s, List.getElem_mem _, ?_⟩
      refine signVec_eq_of_no_roots P fun r hr ⟨hmin, hmax⟩ => ?_
      rcases List.mem_iff_getElem.mp hr with ⟨m, hm, rfl⟩
      rcases lt_or_ge m j with hmj | hjm
      · have hle : R[m] ≤ R[j - 1]'(by omega) := by
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hmj) with heq | hlt
          · simp [heq]
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hR) m (j - 1) hm (by omega) hlt)
        have h1 : R[m] < s := lt_of_le_of_lt hle (hs.1 (by omega))
        have h2 : R[m] < t := lt_of_le_of_lt hle (hlo (by omega))
        have : R[m] < min s t := lt_min h1 h2
        linarith
      · have hj_lt : j < R.length := lt_of_le_of_lt hjm hm
        have hle : R[j]'hj_lt ≤ R[m] := by
          rcases eq_or_lt_of_le hjm with rfl | hlt
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hR) j m hj_lt hm hlt)
        have h1 : s < R[m] := lt_of_lt_of_le (hs.2 hj_lt) hle
        have h2 : t < R[m] := lt_of_lt_of_le (hhi hj_lt) hle
        have : max s t < R[m] := max_lt h1 h2
        linarith

/-- Helper: collapsing a refined sample list after a root pivot `a`. -/
lemma collapseDup_sampleMid_aux {k : ℕ} (P : Fin k → Polynomial ℝ) :
    ∀ (R : List ℝ) (a : ℝ) (S : List ℝ),
      (a :: R).Pairwise (· < ·) →
      S.Pairwise (· < ·) →
      (∀ s ∈ S, a < s) →
      (∀ r ∈ R, r ∈ S) →
      (∀ r ∈ R, r ∈ rootsList P) →
      (∀ z ∈ rootsList P, a < z → z ∈ R) →
      (∃ s₀ ∈ S, ∀ r ∈ R, s₀ < r) →
      (∀ r ∈ R, ∃ s ∈ S, r < s ∧ ∀ r' ∈ R, r < r' → s < r') →
      collapseDup (S.map (signVec P)) = (sampleMid a R).map (signVec P) := by
  have hne_root : ∀ u v, u ∉ rootsList P → v ∈ rootsList P → signVec P u ≠ signVec P v := by
    intro u v hu hv heq
    rcases (mem_rootsList P v).mp hv with ⟨i, hi, hvi⟩
    have hsi : signVec P v i = .zero := signOf_eq_zero.mpr hvi
    have hui : signVec P u i = .zero := by rw [heq, hsi]
    exact hu ((mem_rootsList P u).mpr ⟨i, hi, signOf_eq_zero.mp hui⟩)
  intro R
  induction R with
  | nil =>
    intro a S _ _ hS_gt _ _ hroot_gt hs0 _
    rcases hs0 with ⟨s₀, hs₀_mem, _⟩
    have hne : S ≠ [] := List.ne_nil_of_mem hs₀_mem
    have hconst : ∀ s ∈ S, signVec P s = signVec P (a + 1) := by
      intro s hs
      refine signVec_eq_of_no_roots P fun z hz ⟨hmin, _⟩ => ?_
      have hmin_gt : a < min s (a + 1) := lt_min (hS_gt s hs) (by linarith)
      have hz_in : z ∈ ([] : List ℝ) := hroot_gt z hz (lt_of_lt_of_le hmin_gt hmin)
      simp at hz_in
    rw [map_eq_replicate_of_const (signVec P) (signVec P (a + 1)) S hconst]
    obtain ⟨m, hm⟩ : ∃ m, S.length = m + 1 := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne).ne'
    rw [hm]
    have hrep := collapseDup_replicate_append (signVec P (a + 1)) m [] (by simp)
    simpa [sampleMid, collapseDup] using hrep
  | cons r rest ih =>
    intro a S haR hS hS_gt hRS hR_root hroot_gt hs0 hgap
    have har : a < r := (List.pairwise_cons.mp haR).1 r (List.mem_cons_self)
    have hr_rest : (r :: rest).Pairwise (· < ·) := (List.pairwise_cons.mp haR).2
    have hrS : r ∈ S := hRS r (List.mem_cons_self)
    set S_lt := S.filter (fun x => decide (x < r))
    set S_gt := S.filter (fun x => decide (r < x))
    have hsplit : S = S_lt ++ r :: S_gt := list_split_at_mem hS hrS
    rcases hs0 with ⟨s₀, hs₀_mem, hs₀_lt⟩
    have hs₀_in : s₀ ∈ S_lt := List.mem_filter.mpr ⟨hs₀_mem, decide_eq_true (hs₀_lt r (List.mem_cons_self))⟩
    have hSlt_ne : S_lt ≠ [] := List.ne_nil_of_mem hs₀_in
    obtain ⟨m, hm⟩ : ∃ m, S_lt.length = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hSlt_ne).ne'
    have hconst_lt : ∀ s ∈ S_lt, signVec P s = signVec P ((a + r) / 2) := by
      intro s hs
      have hsS : s ∈ S := (List.mem_filter.mp hs).1
      have hsr : s < r := of_decide_eq_true (List.mem_filter.mp hs).2
      refine signVec_eq_of_no_roots P fun z hz ⟨hmin, hmax⟩ => ?_
      have hza : a < z := lt_of_lt_of_le (lt_min (hS_gt s hsS) (by linarith)) hmin
      have hzr : z < r := lt_of_le_of_lt hmax (max_lt hsr (by linarith))
      have hz_in : z ∈ r :: rest := hroot_gt z hz hza
      rcases List.mem_cons.mp hz_in with rfl | hz_rest
      · linarith
      · have := (List.pairwise_cons.mp hr_rest).1 z hz_rest
        linarith
    have hmid_not_root : (a + r) / 2 ∉ rootsList P := by
      intro hmem
      have hz_in := hroot_gt ((a + r) / 2) hmem (by linarith)
      rcases List.mem_cons.mp hz_in with heq | hz_rest
      · linarith
      · have := (List.pairwise_cons.mp hr_rest).1 ((a + r) / 2) hz_rest
        linarith
    have hr_root : r ∈ rootsList P := hR_root r (List.mem_cons_self)
    have hmid_ne_r : signVec P ((a + r) / 2) ≠ signVec P r := hne_root _ _ hmid_not_root hr_root
    -- Analyze `S_gt` for `rest`.
    rcases hgap r (List.mem_cons_self) with ⟨s₁, hs₁_mem, hrs₁, hs₁_lt⟩
    have hs₁_in : s₁ ∈ S_gt := List.mem_filter.mpr ⟨hs₁_mem, decide_eq_true hrs₁⟩
    have hSgt_ne : S_gt ≠ [] := List.ne_nil_of_mem hs₁_in
    have hIH : collapseDup (S_gt.map (signVec P)) = (sampleMid r rest).map (signVec P) := by
      refine ih r S_gt hr_rest (hS.filter _)
        (fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2)
        (fun r' hr' => List.mem_filter.mpr ⟨hRS r' (List.mem_cons_of_mem _ hr'),
          decide_eq_true ((List.pairwise_cons.mp hr_rest).1 r' hr')⟩)
        (fun r' hr' => hR_root r' (List.mem_cons_of_mem _ hr'))
        (fun z hz hzr => ?_)
        ⟨s₁, hs₁_in, fun r' hr' => hs₁_lt r' (List.mem_cons_of_mem _ hr')
          ((List.pairwise_cons.mp hr_rest).1 r' hr')⟩
        (fun r' hr' => ?_)
      · have hz_in := hroot_gt z hz (lt_trans har hzr)
        exact (List.mem_cons.mp hz_in).resolve_left (ne_of_gt hzr)
      · rcases hgap r' (List.mem_cons_of_mem _ hr') with ⟨s, hsS, hr's, hs_lt⟩
        have hrs : r < s := lt_trans ((List.pairwise_cons.mp hr_rest).1 r' hr') hr's
        exact ⟨s, List.mem_filter.mpr ⟨hsS, decide_eq_true hrs⟩, hr's,
          fun r'' hr'' hr'r'' => hs_lt r'' (List.mem_cons_of_mem _ hr'') hr'r''⟩
    -- Show `signVec P r ≠ head(S_gt.map (signVec P))`.
    cases hSgt : S_gt with
    | nil => exact absurd hSgt hSgt_ne
    | cons h tail =>
      have hh_mem : h ∈ S_gt := by rw [hSgt]; exact List.mem_cons_self
      have hh_not_root : h ∉ rootsList P := by
        intro hh_root
        have hrh : r < h := of_decide_eq_true (List.mem_filter.mp hh_mem).2
        have hh_in := hroot_gt h hh_root (lt_trans har hrh)
        have hh_rest : h ∈ rest := (List.mem_cons.mp hh_in).resolve_left (ne_of_gt hrh)
        have hs₁_lt_h : s₁ < h := hs₁_lt h (List.mem_cons_of_mem _ hh_rest) hrh
        have hSgt_pw : (h :: tail).Pairwise (· < ·) := by rw [← hSgt]; exact hS.filter _
        have hs₁_in' : s₁ ∈ h :: tail := by rw [← hSgt]; exact hs₁_in
        rcases List.mem_cons.mp hs₁_in' with rfl | hs₁_tail
        · linarith
        · have := (List.pairwise_cons.mp hSgt_pw).1 s₁ hs₁_tail
          linarith
      have hr_ne_h : signVec P r ≠ signVec P h :=
        Ne.symm (hne_root h r hh_not_root hr_root)
      rw [hsplit, List.map_append, List.map_cons,
        map_eq_replicate_of_const (signVec P) (signVec P ((a + r) / 2)) S_lt hconst_lt,
        hm, collapseDup_replicate_append (signVec P ((a + r) / 2)) m
          (signVec P r :: S_gt.map (signVec P)) (by simp [hmid_ne_r])]
      rw [hSgt] at hIH ⊢
      simp only [sampleMid, List.map_cons, collapseDup, hr_ne_h, ↓reduceIte]
      simp only [List.map_cons] at hIH
      rw [hIH]

/-- Refinement-projection lemma: if `U` is a strictly sorted superset of `rootsList P`,
collapsing adjacent duplicates in `(samplePoints U).map (signVec P)` recovers `signTable P`. -/
lemma collapseDup_map_samplePoints_eq_signTable {k : ℕ} (P : Fin k → Polynomial ℝ)
    (U : List ℝ) (hU : U.Pairwise (· < ·)) (hsub : ∀ r ∈ rootsList P, r ∈ U) :
    collapseDup ((samplePoints U).map (signVec P)) = signTable P := by
  set S := samplePoints U
  have hS : S.Pairwise (· < ·) := samplePoints_pairwise_lt U hU
  have hne_root : ∀ u v, u ∉ rootsList P → v ∈ rootsList P → signVec P u ≠ signVec P v := by
    intro u v hu hv heq
    rcases (mem_rootsList P v).mp hv with ⟨i, hi, hvi⟩
    have hsi : signVec P v i = .zero := signOf_eq_zero.mpr hvi
    have hui : signVec P u i = .zero := by rw [heq, hsi]
    exact hu ((mem_rootsList P u).mpr ⟨i, hi, signOf_eq_zero.mp hui⟩)
  -- Every element of `U` has a sample point strictly before it and strictly after it (and before any larger element of `U`).
  have hS_first : ∃ s₀ ∈ S, ∀ u ∈ U, s₀ < u := by
    refine ⟨S[0]'(by simp [S, samplePoints_length]), List.getElem_mem _, fun u hu => ?_⟩
    rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    have h0lt : S[0]'(by simp [S, samplePoints_length]) < S[2 * j + 1]'(by simp [S, samplePoints_length]; omega) :=
      (List.pairwise_iff_getElem.mp hS) 0 (2 * j + 1) _ _ (by omega)
    simpa [S, samplePoints_getElem_odd U j hj] using h0lt
  have hS_gap : ∀ u ∈ U, ∃ s ∈ S, u < s ∧ ∀ u' ∈ U, u < u' → s < u' := by
    intro u hu
    rcases List.mem_iff_getElem.mp hu with ⟨j, hj, rfl⟩
    refine ⟨S[2 * (j + 1)]'(by simp [S, samplePoints_length]; omega), List.getElem_mem _, ?_, ?_⟩
    · have hlt := (samplePoints_getElem_even U hU (j + 1) (by omega)).1 (by omega)
      simpa [S] using hlt
    · intro u' hu' huu'
      rcases List.mem_iff_getElem.mp hu' with ⟨j', hj', rfl⟩
      have hjj' : j < j' := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith
        · have := (List.pairwise_iff_getElem.mp hU) j' j hj' hj hlt
          linarith
      have hlt := (samplePoints_getElem_even U hU (j + 1) (by omega)).2 (by omega)
      have hle' : U[j + 1]'(by omega) ≤ U[j']'hj' := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjj') with heq | hlt'
        · subst heq; exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hU) (j + 1) j' (by omega) hj' hlt')
      exact lt_of_lt_of_le hlt hle'
  rw [signTable]
  generalize hR_eq : rootsList P = R
  have hR_pw : R.Pairwise (· < ·) := hR_eq ▸ rootsList_pairwise_lt P
  cases R with
  | nil =>
    have hconst : ∀ s ∈ S, signVec P s = signVec P 0 := by
      intro s _
      refine signVec_eq_of_no_roots P fun z hz _ => ?_
      rw [hR_eq] at hz; simp at hz
    rw [map_eq_replicate_of_const (signVec P) (signVec P 0) S hconst]
    have hlen : S.length = (2 * U.length) + 1 := samplePoints_length U
    rw [hlen]
    have hrep := collapseDup_replicate_append (signVec P 0) (2 * U.length) [] (by simp)
    simpa [samplePoints, collapseDup] using hrep
  | cons r rest =>
    have hr_in_R : r ∈ rootsList P := by rw [hR_eq]; exact List.mem_cons_self
    have hrU : r ∈ U := hsub r hr_in_R
    have hrS : r ∈ S := mem_samplePoints_of_mem hrU
    set S_lt := S.filter (fun x => decide (x < r))
    set S_gt := S.filter (fun x => decide (r < x))
    have hsplit : S = S_lt ++ r :: S_gt := list_split_at_mem hS hrS
    rcases hS_first with ⟨s₀, hs₀_mem, hs₀_lt⟩
    have hs₀_in : s₀ ∈ S_lt := List.mem_filter.mpr ⟨hs₀_mem, decide_eq_true (hs₀_lt r hrU)⟩
    have hSlt_ne : S_lt ≠ [] := List.ne_nil_of_mem hs₀_in
    obtain ⟨m, hm⟩ : ∃ m, S_lt.length = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hSlt_ne).ne'
    have hconst_lt : ∀ s ∈ S_lt, signVec P s = signVec P (r - 1) := by
      intro s hs
      have hsr : s < r := of_decide_eq_true (List.mem_filter.mp hs).2
      refine signVec_eq_of_no_roots P fun z hz ⟨_, hmax⟩ => ?_
      have hzr : z < r := lt_of_le_of_lt hmax (max_lt hsr (by linarith))
      rw [hR_eq] at hz
      rcases List.mem_cons.mp hz with rfl | hz_rest
      · linarith
      · have := (List.pairwise_cons.mp hR_pw).1 z hz_rest
        linarith
    have hr1_not_root : r - 1 ∉ rootsList P := by
      intro hmem
      rw [hR_eq] at hmem
      rcases List.mem_cons.mp hmem with heq | hz_rest
      · linarith
      · have := (List.pairwise_cons.mp hR_pw).1 (r - 1) hz_rest
        linarith
    have hr1_ne_r : signVec P (r - 1) ≠ signVec P r := hne_root _ _ hr1_not_root hr_in_R
    rcases hS_gap r hrU with ⟨s₁, hs₁_mem, hrs₁, hs₁_lt⟩
    have hs₁_in : s₁ ∈ S_gt := List.mem_filter.mpr ⟨hs₁_mem, decide_eq_true hrs₁⟩
    have hSgt_ne : S_gt ≠ [] := List.ne_nil_of_mem hs₁_in
    have hMid : collapseDup (S_gt.map (signVec P)) = (sampleMid r rest).map (signVec P) := by
      refine collapseDup_sampleMid_aux P rest r S_gt hR_pw (hS.filter _)
        (fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2)
        (fun r' hr' => List.mem_filter.mpr ⟨mem_samplePoints_of_mem (hsub r' (by rw [hR_eq]; exact List.mem_cons_of_mem _ hr')),
          decide_eq_true ((List.pairwise_cons.mp hR_pw).1 r' hr')⟩)
        (fun r' hr' => by rw [hR_eq]; exact List.mem_cons_of_mem _ hr')
        (fun z hz hzr => by
          rw [hR_eq] at hz
          exact (List.mem_cons.mp hz).resolve_left (ne_of_gt hzr))
        ⟨s₁, hs₁_in, fun r' hr' => hs₁_lt r' (hsub r' (by rw [hR_eq]; exact List.mem_cons_of_mem _ hr'))
          ((List.pairwise_cons.mp hR_pw).1 r' hr')⟩
        (fun r' hr' => ?_)
      rcases hS_gap r' (hsub r' (by rw [hR_eq]; exact List.mem_cons_of_mem _ hr')) with ⟨s, hsS, hr's, hs_lt⟩
      have hrs : r < s := lt_trans ((List.pairwise_cons.mp hR_pw).1 r' hr') hr's
      exact ⟨s, List.mem_filter.mpr ⟨hsS, decide_eq_true hrs⟩, hr's,
        fun r'' hr'' hr'r'' => hs_lt r'' (hsub r'' (by rw [hR_eq]; exact List.mem_cons_of_mem _ hr'')) hr'r''⟩
    cases hSgt : S_gt with
    | nil => exact absurd hSgt hSgt_ne
    | cons h tail =>
      have hh_mem : h ∈ S_gt := by rw [hSgt]; exact List.mem_cons_self
      have hh_not_root : h ∉ rootsList P := by
        intro hh_root
        have hrh : r < h := of_decide_eq_true (List.mem_filter.mp hh_mem).2
        have hh_rest : h ∈ rest := by
          rw [hR_eq] at hh_root
          exact (List.mem_cons.mp hh_root).resolve_left (ne_of_gt hrh)
        have hs₁_lt_h : s₁ < h := hs₁_lt h (hsub h (by rw [hR_eq]; exact List.mem_cons_of_mem _ hh_rest)) hrh
        have hSgt_pw : (h :: tail).Pairwise (· < ·) := by rw [← hSgt]; exact hS.filter _
        have hs₁_in' : s₁ ∈ h :: tail := by rw [← hSgt]; exact hs₁_in
        rcases List.mem_cons.mp hs₁_in' with rfl | hs₁_tail
        · linarith
        · have := (List.pairwise_cons.mp hSgt_pw).1 s₁ hs₁_tail
          linarith
      have hr_ne_h : signVec P r ≠ signVec P h :=
        Ne.symm (hne_root h r hh_not_root hr_in_R)
      rw [hsplit, List.map_append, List.map_cons,
        map_eq_replicate_of_const (signVec P) (signVec P (r - 1)) S_lt hconst_lt,
        hm, collapseDup_replicate_append (signVec P (r - 1)) m
          (signVec P r :: S_gt.map (signVec P)) (by simp [hr1_ne_r])]
      rw [hSgt] at hMid ⊢
      simp only [samplePoints, List.map_cons, collapseDup, hr_ne_h, ↓reduceIte]
      simp only [List.map_cons] at hMid
      rw [hMid]

/-- Comparing `(samplePoints U₁).map f₁` and `(samplePoints U₂).map f₂` point-by-point and gap-by-gap. -/
lemma map_samplePoints_eq_of_length_eq {α : Type*}
    {U₁ U₂ : List ℝ} (hU₁ : U₁.Pairwise (· < ·)) (hU₂ : U₂.Pairwise (· < ·))
    (hlen : U₁.length = U₂.length)
    (f₁ f₂ : ℝ → α)
    (hpt : ∀ (j : ℕ) (hj : j < U₁.length),
      f₁ (U₁[j]) = f₂ (U₂[j]'(by omega)))
    (hopen : ∀ (j : ℕ) (hj : j ≤ U₁.length) (t₁ t₂ : ℝ),
      (∀ (h0 : 0 < j), U₁[j - 1]'(by omega) < t₁) →
      (∀ (hl : j < U₁.length), t₁ < U₁[j]) →
      (∀ (h0 : 0 < j), U₂[j - 1]'(by omega) < t₂) →
      (∀ (hl : j < U₂.length), t₂ < U₂[j]'(by omega)) →
      f₁ t₁ = f₂ t₂) :
    (samplePoints U₁).map f₁ = (samplePoints U₂).map f₂ := by
  refine List.ext_getElem (by simp [samplePoints_length, hlen]) fun i hi₁ hi₂ => ?_
  simp only [List.getElem_map]
  rw [List.length_map, samplePoints_length] at hi₁
  rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj : j ≤ U₁.length := by omega
    have h1 := samplePoints_getElem_even U₁ hU₁ j hj
    have h2 := samplePoints_getElem_even U₂ hU₂ j (by omega)
    have heq : j + j = 2 * j := by omega
    simp only [heq]
    exact hopen j hj _ _ h1.1 h1.2 h2.1 h2.2
  · have hj : j < U₁.length := by omega
    rw [samplePoints_getElem_odd U₁ j hj, samplePoints_getElem_odd U₂ j (by omega)]
    exact hpt j hj

/-! ## 4. Univariate Monotonicity, Boundary Signs, and Root Isolation on Open Intervals -/

def openI (lo hi : Option ℝ) : Set ℝ :=
  { t : ℝ | (∀ a, lo = some a → a < t) ∧ (∀ b, hi = some b → t < b) }

def closedI (lo hi : Option ℝ) : Set ℝ :=
  { t : ℝ | (∀ a, lo = some a → a ≤ t) ∧ (∀ b, hi = some b → t ≤ b) }

def validBounds (lo hi : Option ℝ) : Prop :=
  ∀ a b, lo = some a → hi = some b → a < b

lemma openI_subset_closedI (lo hi : Option ℝ) : openI lo hi ⊆ closedI lo hi :=
  fun _ ⟨h1, h2⟩ => ⟨fun a ha => le_of_lt (h1 a ha), fun b hb => le_of_lt (h2 b hb)⟩

lemma convex_closedI (lo hi : Option ℝ) : Convex ℝ (closedI lo hi) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun u hu => ?_, fun v hv => ?_⟩
  · have hx' := hx.1 u hu
    have hy' := hy.1 u hu
    simp only [smul_eq_mul]
    have h1 : a * u ≤ a * x := mul_le_mul_of_nonneg_left hx' ha
    have h2 : b * u ≤ b * y := mul_le_mul_of_nonneg_left hy' hb
    have h3 : a * u + b * u = u := by rw [← add_mul, hab, one_mul]
    linarith
  · have hx' := hx.2 v hv
    have hy' := hy.2 v hv
    simp only [smul_eq_mul]
    have h1 : a * x ≤ a * v := mul_le_mul_of_nonneg_left hx' ha
    have h2 : b * y ≤ b * v := mul_le_mul_of_nonneg_left hy' hb
    have h3 : a * v + b * v = v := by rw [← add_mul, hab, one_mul]
    linarith

lemma interior_closedI_subset_openI (lo hi : Option ℝ) :
    interior (closedI lo hi) ⊆ openI lo hi := by
  intro t ht
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ht
  rcases ht with ⟨ε, hε, hball⟩
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hmem : t - ε / 2 ∈ closedI lo hi := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |t - ε / 2 - t| = ε / 2 := by rw [show t - ε / 2 - t = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    have := hmem.1 a ha
    linarith
  · have hmem : t + ε / 2 ∈ closedI lo hi := hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have : |t + ε / 2 - t| = ε / 2 := by rw [show t + ε / 2 - t = ε / 2 by ring, abs_of_pos (by linarith)]
      linarith)
    have := hmem.2 b hb
    linarith

lemma strictMonoOn_poly_of_deriv_pos (p : Polynomial ℝ) (lo hi : Option ℝ)
    (hderiv : ∀ t ∈ openI lo hi, 0 < p.derivative.eval t) :
    StrictMonoOn (fun t => p.eval t) (closedI lo hi) := by
  refine strictMonoOn_of_deriv_pos (convex_closedI lo hi) p.continuous.continuousOn fun t ht => ?_
  rw [(p.hasDerivAt t).deriv]
  exact hderiv t (interior_closedI_subset_openI lo hi ht)

lemma strictAntiOn_poly_of_deriv_neg (p : Polynomial ℝ) (lo hi : Option ℝ)
    (hderiv : ∀ t ∈ openI lo hi, p.derivative.eval t < 0) :
    StrictAntiOn (fun t => p.eval t) (closedI lo hi) := by
  refine strictAntiOn_of_deriv_neg (convex_closedI lo hi) p.continuous.continuousOn fun t ht => ?_
  rw [(p.hasDerivAt t).deriv]
  exact hderiv t (interior_closedI_subset_openI lo hi ht)

lemma signOf_eq_of_abs_sub_lt {y z : ℝ} (h : |y - z| < |z|) : signOf y = signOf z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [abs_of_neg hz, abs_lt] at h
    rw [signOf_eq_neg.mpr (by linarith), signOf_eq_neg.mpr hz]
  · simp at h; linarith [abs_nonneg y]
  · rw [abs_of_pos hz, abs_lt] at h
    rw [signOf_eq_pos.mpr (by linarith), signOf_eq_pos.mpr hz]

/-- Leading-term sign dominance for sufficiently large `|t|`. -/
lemma eval_sign_large (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t : ℝ, R ≤ |t| →
      signOf (p.eval t) = signOf (p.leadingCoeff * t ^ p.natDegree) := by
  set a := p.leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have ha_pos : 0 < |a| := abs_pos.mpr ha0
  cases hd : p.natDegree with
  | zero =>
    refine ⟨1, le_rfl, fun t _ => ?_⟩
    have hpeq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have ha_eq : a = p.coeff 0 := by simp [a, Polynomial.leadingCoeff, hd]
    conv_lhs => rw [hpeq]
    simp [ha_eq]
  | succ d' =>
    set M := ∑ i ∈ Finset.range (d' + 1), |p.coeff i|
    refine ⟨max 1 (M / |a| + 1), le_max_left _ _, fun t ht => ?_⟩
    have ht1 : 1 ≤ |t| := le_trans (le_max_left _ _) ht
    have htM : M / |a| + 1 ≤ |t| := le_trans (le_max_right _ _) ht
    have hMa : M < |a| * |t| := by
      have h1 : M / |a| < |t| := by linarith
      exact (div_lt_iff₀ ha_pos).mp h1 |> fun h => by linarith
    have heval : p.eval t = (∑ i ∈ Finset.range (d' + 1), p.coeff i * t ^ i) + a * t ^ (d' + 1) := by
      rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ]
      simp [a, Polynomial.leadingCoeff, hd]
    have hdiff : |p.eval t - a * t ^ (d' + 1)| < |a * t ^ (d' + 1)| := by
      rw [heval, add_sub_cancel_right]
      have h1 : |∑ i ∈ Finset.range (d' + 1), p.coeff i * t ^ i| ≤
          ∑ i ∈ Finset.range (d' + 1), |p.coeff i| * |t| ^ d' := by
        calc |∑ i ∈ Finset.range (d' + 1), p.coeff i * t ^ i|
            ≤ ∑ i ∈ Finset.range (d' + 1), |p.coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ Finset.range (d' + 1), |p.coeff i| * |t| ^ i := by
              congr 1; ext i; rw [abs_mul, abs_pow]
          _ ≤ ∑ i ∈ Finset.range (d' + 1), |p.coeff i| * |t| ^ d' := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hi_le) (abs_nonneg _)
      rw [← Finset.sum_mul] at h1
      have h2 : M * |t| ^ d' < (|a| * |t|) * |t| ^ d' :=
        mul_lt_mul_of_pos_right hMa (pow_pos (by linarith) d')
      have h3 : (|a| * |t|) * |t| ^ d' = |a * t ^ (d' + 1)| := by
        rw [abs_mul, abs_pow, pow_succ]; ring
      linarith
    exact signOf_eq_of_abs_sub_lt hdiff

def leftBoundarySign (lo : Option ℝ) (p : Polynomial ℝ) : Sign3 :=
  match lo with
  | some a => signOf (p.eval a)
  | none => if Even p.natDegree then signOf p.leadingCoeff else negSign (signOf p.leadingCoeff)

def rightBoundarySign (hi : Option ℝ) (p : Polynomial ℝ) : Sign3 :=
  match hi with
  | some b => signOf (p.eval b)
  | none => signOf p.leadingCoeff

lemma leftBoundarySign_neg (lo : Option ℝ) (p : Polynomial ℝ) :
    leftBoundarySign lo (-p) = negSign (leftBoundarySign lo p) := by
  cases lo with
  | some a => simp [leftBoundarySign, signOf_neg]
  | none =>
    simp only [leftBoundarySign, Polynomial.natDegree_neg, Polynomial.leadingCoeff_neg, signOf_neg]
    split_ifs <;> rfl

lemma rightBoundarySign_neg (hi : Option ℝ) (p : Polynomial ℝ) :
    rightBoundarySign hi (-p) = negSign (rightBoundarySign hi p) := by
  cases hi with
  | some b => simp [rightBoundarySign, signOf_neg]
  | none => simp [rightBoundarySign, signOf_neg]

lemma exists_near_left_of_neg (p : Polynomial ℝ) (hp : p ≠ 0) (lo hi : Option ℝ)
    (hv : validBounds lo hi) (hleft : leftBoundarySign lo p = .neg) :
    ∃ t ∈ openI lo hi, p.eval t < 0 := by
  cases lo with
  | some a =>
    have ha : p.eval a < 0 := signOf_eq_neg.mp hleft
    have hcont : ContinuousAt (fun t => p.eval t) a := p.continuous.continuousAt
    have hnhds : {t : ℝ | p.eval t < 0} ∈ nhds a := hcont.eventually (Iio_mem_nhds ha)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    cases hi with
    | none =>
      refine ⟨a + ε / 2, ⟨fun a' ha' => by injection ha' with rfl; linarith, fun _ h => by cases h⟩, ?_⟩
      exact hball (by rw [Metric.mem_ball, Real.dist_eq, show a + ε / 2 - a = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
    | some b =>
      have hab : a < b := hv a b rfl rfl
      set δ := min (ε / 2) ((b - a) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨a + δ, ⟨fun a' ha' => by injection ha' with rfl; linarith,
        fun b' hb' => by injection hb' with rfl; have : δ ≤ (b - a) / 2 := min_le_right _ _; linarith⟩, ?_⟩
      exact hball (by
        rw [Metric.mem_ball, Real.dist_eq, show a + δ - a = δ by ring, abs_of_pos hδ]
        have : δ ≤ ε / 2 := min_le_left _ _
        linarith)
  | none =>
    rcases eval_sign_large p hp with ⟨R, hR1, hlarge⟩
    set T := match hi with | none => -R | some b => min (-R) (b - 1)
    have hT_neg : T < 0 := by
      cases hi with
      | none => simp [T]; linarith
      | some b => exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hT_abs : R ≤ |T| := by
      rw [abs_of_neg hT_neg]
      cases hi with
      | none => simp [T]
      | some b => have : T ≤ -R := min_le_left _ _; linarith
    have hT_mem : T ∈ openI none hi := by
      refine ⟨(fun _ h => by cases h), fun b hb => ?_⟩
      subst hb
      have : T ≤ b - 1 := min_le_right _ _
      linarith
    refine ⟨T, hT_mem, signOf_eq_neg.mp ?_⟩
    rw [hlarge T hT_abs]
    have hpow : signOf (p.leadingCoeff * T ^ p.natDegree) = leftBoundarySign none p := by
      simp only [leftBoundarySign]
      split_ifs with hev
      · have hpos : 0 < T ^ p.natDegree := hev.pow_pos (ne_of_lt hT_neg)
        rw [mul_comm, signOf_mul_pos hpos]
      · have hodd : Odd p.natDegree := Nat.not_even_iff_odd.mp hev
        have hneg : T ^ p.natDegree < 0 := hodd.pow_neg hT_neg
        rw [mul_comm, signOf_mul_neg hneg]
    rw [hpow, hleft]

lemma exists_near_right_of_pos (p : Polynomial ℝ) (hp : p ≠ 0) (lo hi : Option ℝ)
    (hv : validBounds lo hi) (hright : rightBoundarySign hi p = .pos) :
    ∃ t ∈ openI lo hi, 0 < p.eval t := by
  cases hi with
  | some b =>
    have hb : 0 < p.eval b := signOf_eq_pos.mp hright
    have hcont : ContinuousAt (fun t => p.eval t) b := p.continuous.continuousAt
    have hnhds : {t : ℝ | 0 < p.eval t} ∈ nhds b := hcont.eventually (Ioi_mem_nhds hb)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    cases lo with
    | none =>
      refine ⟨b - ε / 2, ⟨(fun _ h => by cases h), fun b' hb' => by injection hb' with hb''; subst hb''; linarith⟩, ?_⟩
      exact hball (by rw [Metric.mem_ball, Real.dist_eq, show b - ε / 2 - b = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    | some a =>
      have hab : a < b := hv a b rfl rfl
      set δ := min (ε / 2) ((b - a) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      refine ⟨b - δ, ⟨fun a' ha' => by injection ha' with rfl; have : δ ≤ (b - a) / 2 := min_le_right _ _; linarith,
        fun b' hb' => by injection hb' with rfl; linarith⟩, ?_⟩
      exact hball (by
        rw [Metric.mem_ball, Real.dist_eq, show b - δ - b = -δ by ring, abs_neg, abs_of_pos hδ]
        have : δ ≤ ε / 2 := min_le_left _ _
        linarith)
  | none =>
    rcases eval_sign_large p hp with ⟨R, hR1, hlarge⟩
    set T := match lo with | none => R | some a => max R (a + 1)
    have hT_pos : 0 < T := by
      cases lo with
      | none => simp [T]; linarith
      | some a => exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hT_abs : R ≤ |T| := by
      rw [abs_of_pos hT_pos]
      cases lo with
      | none => simp [T]
      | some a => exact le_max_left _ _
    have hT_mem : T ∈ openI lo none := by
      refine ⟨fun a ha => ?_, (fun _ h => by cases h)⟩
      subst ha
      have : a + 1 ≤ T := le_max_right _ _
      linarith
    refine ⟨T, hT_mem, signOf_eq_pos.mp ?_⟩
    rw [hlarge T hT_abs]
    have hpow : 0 < T ^ p.natDegree := pow_pos hT_pos _
    rw [mul_comm, signOf_mul_pos hpow]
    exact hright

lemma pos_on_openI_of_strictMono_left_ne_neg (p : Polynomial ℝ) (hp : p ≠ 0) (lo hi : Option ℝ)
    (hmono : StrictMonoOn (fun t => p.eval t) (closedI lo hi))
    (hleft : leftBoundarySign lo p ≠ .neg) :
    ∀ t ∈ openI lo hi, 0 < p.eval t := by
  intro t ht
  cases lo with
  | some a =>
    have ha_ge : 0 ≤ p.eval a := by
      by_contra hlt; push Not at hlt
      exact hleft (signOf_eq_neg.mpr hlt)
    have ha_mem : a ∈ closedI (some a) hi :=
      ⟨fun a' ha' => by injection ha' with h; subst h; exact le_rfl, fun b hb => le_of_lt (lt_trans (ht.1 a rfl) (ht.2 b hb))⟩
    have hlt : p.eval a < p.eval t :=
      hmono ha_mem (openI_subset_closedI _ _ ht) (ht.1 a rfl)
    linarith
  | none =>
    have hleft_pos : leftBoundarySign none p = .pos := by
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hne0 : leftBoundarySign none p ≠ .zero := by
        simp only [leftBoundarySign]
        split_ifs
        · exact fun h => hlc (signOf_eq_zero.mp h)
        · intro h
          have : signOf p.leadingCoeff = .zero := by
            cases hs : signOf p.leadingCoeff <;> simp_all [negSign]
          exact hlc (signOf_eq_zero.mp this)
      cases hl : leftBoundarySign none p <;> simp_all
    rcases eval_sign_large p hp with ⟨R, hR1, hlarge⟩
    set s := min (-R) (t - 1)
    have hs_lt_t : s < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hs_neg : s < 0 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hs_abs : R ≤ |s| := by
      rw [abs_of_neg hs_neg]
      have : s ≤ -R := min_le_left _ _
      linarith
    have hs_mem : s ∈ closedI none hi :=
      ⟨(fun _ h => by cases h), fun b hb => le_of_lt (lt_trans hs_lt_t (ht.2 b hb))⟩
    have hs_pos : 0 < p.eval s := by
      refine signOf_eq_pos.mp ?_
      rw [hlarge s hs_abs]
      have hpow : signOf (p.leadingCoeff * s ^ p.natDegree) = leftBoundarySign none p := by
        simp only [leftBoundarySign]
        split_ifs with hev
        · rw [mul_comm, signOf_mul_pos (hev.pow_pos (ne_of_lt hs_neg))]
        · rw [mul_comm, signOf_mul_neg ((Nat.not_even_iff_odd.mp hev).pow_neg hs_neg)]
      rw [hpow, hleft_pos]
    exact lt_trans hs_pos (hmono hs_mem (openI_subset_closedI _ _ ht) hs_lt_t)

lemma neg_on_openI_of_strictMono_right_ne_pos (p : Polynomial ℝ) (hp : p ≠ 0) (lo hi : Option ℝ)
    (hmono : StrictMonoOn (fun t => p.eval t) (closedI lo hi))
    (hright : rightBoundarySign hi p ≠ .pos) :
    ∀ t ∈ openI lo hi, p.eval t < 0 := by
  intro t ht
  cases hi with
  | some b =>
    have hb_le : p.eval b ≤ 0 := by
      by_contra hgt; push Not at hgt
      exact hright (signOf_eq_pos.mpr hgt)
    have hb_mem : b ∈ closedI lo (some b) :=
      ⟨fun a ha => le_of_lt (lt_trans (ht.1 a ha) (ht.2 b rfl)), fun b' hb' => by injection hb' with h; subst h; exact le_rfl⟩
    have hlt : p.eval t < p.eval b :=
      hmono (openI_subset_closedI _ _ ht) hb_mem (ht.2 b rfl)
    linarith
  | none =>
    have hright_neg : rightBoundarySign none p = .neg := by
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
      have hne0 : signOf p.leadingCoeff ≠ .zero := fun h => hlc (signOf_eq_zero.mp h)
      cases hr : rightBoundarySign none p <;> simp_all [rightBoundarySign]
    rcases eval_sign_large p hp with ⟨R, hR1, hlarge⟩
    set s := max R (t + 1)
    have ht_lt_s : t < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs_abs : R ≤ |s| := by rw [abs_of_pos hs_pos]; exact le_max_left _ _
    have hs_mem : s ∈ closedI lo none :=
      ⟨fun a ha => le_of_lt (lt_trans (ht.1 a ha) ht_lt_s), fun _ h => by cases h⟩
    have hs_neg : p.eval s < 0 := by
      refine signOf_eq_neg.mp ?_
      rw [hlarge s hs_abs, mul_comm, signOf_mul_pos (pow_pos hs_pos _)]
      exact hright_neg
    exact lt_trans (hmono (openI_subset_closedI _ _ ht) hs_mem ht_lt_s) hs_neg

/-- Exact root-existence criterion on `openI lo hi` when `p' > 0` on `openI lo hi`. -/
lemma exists_root_openI_iff_of_deriv_pos (p : Polynomial ℝ) (hp : p ≠ 0) (lo hi : Option ℝ)
    (hv : validBounds lo hi) (hderiv : ∀ t ∈ openI lo hi, 0 < p.derivative.eval t) :
    (∃ r ∈ openI lo hi, p.eval r = 0) ↔
      (leftBoundarySign lo p = .neg ∧ rightBoundarySign hi p = .pos) := by
  have hmono := strictMonoOn_poly_of_deriv_pos p lo hi hderiv
  constructor
  · rintro ⟨r, hr, hr0⟩
    constructor
    · by_contra hne
      have := pos_on_openI_of_strictMono_left_ne_neg p hp lo hi hmono hne r hr
      linarith
    · by_contra hne
      have := neg_on_openI_of_strictMono_right_ne_pos p hp lo hi hmono hne r hr
      linarith
  · rintro ⟨hleft, hright⟩
    rcases exists_near_left_of_neg p hp lo hi hv hleft with ⟨t₁, ht₁, hpt₁⟩
    rcases exists_near_right_of_pos p hp lo hi hv hright with ⟨t₂, ht₂, hpt₂⟩
    have ht12 : t₁ < t₂ := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · have := hmono (openI_subset_closedI _ _ ht₂) (openI_subset_closedI _ _ ht₁) hlt
        linarith
    have h0 : (0 : ℝ) ∈ Set.Icc (p.eval t₁) (p.eval t₂) := ⟨le_of_lt hpt₁, le_of_lt hpt₂⟩
    rcases intermediate_value_Icc (le_of_lt ht12) p.continuous.continuousOn h0 with ⟨r, ⟨hr1, hr2⟩, hr0⟩
    refine ⟨r, ⟨fun a ha => lt_of_lt_of_le (ht₁.1 a ha) hr1,
      fun b hb => lt_of_le_of_lt hr2 (ht₂.2 b hb)⟩, hr0⟩

/-- Exact root-existence criterion on `openI lo hi` when `p' < 0` on `openI lo hi`. -/
lemma exists_root_openI_iff_of_deriv_neg (p : Polynomial ℝ) (hp : p ≠ 0) (lo hi : Option ℝ)
    (hv : validBounds lo hi) (hderiv : ∀ t ∈ openI lo hi, p.derivative.eval t < 0) :
    (∃ r ∈ openI lo hi, p.eval r = 0) ↔
      (leftBoundarySign lo p = .pos ∧ rightBoundarySign hi p = .neg) := by
  have hneg : ∀ t ∈ openI lo hi, 0 < (-p).derivative.eval t := fun t ht => by
    simp only [Polynomial.derivative_neg, Polynomial.eval_neg]
    linarith [hderiv t ht]
  have hiff := exists_root_openI_iff_of_deriv_pos (-p) (neg_ne_zero.mpr hp) lo hi hv hneg
  simp only [Polynomial.eval_neg, neg_eq_zero, leftBoundarySign_neg, rightBoundarySign_neg] at hiff
  rw [hiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨negSign_inj (by simpa [negSign] using h1), negSign_inj (by simpa [negSign] using h2)⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2, negSign]

/-- Constant sign on `openI lo hi` when `p` has constant-sign derivative and no root in `openI lo hi`. -/
lemma sign_on_openI_of_no_root (p : Polynomial ℝ) (hp : p ≠ 0) (lo hi : Option ℝ)
    (hv : validBounds lo hi)
    (s' : Sign3) (hs'_ne : s' ≠ .zero)
    (hderiv : ∀ t ∈ openI lo hi, signOf (p.derivative.eval t) = s')
    (hno : ¬ ∃ r ∈ openI lo hi, p.eval r = 0) :
    ∀ t ∈ openI lo hi, signOf (p.eval t) =
      if s' = .pos then (if leftBoundarySign lo p = .neg then .neg else .pos)
      else (if leftBoundarySign lo p = .pos then .pos else .neg) := by
  cases s' with
  | zero => exact absurd rfl hs'_ne
  | pos =>
    have hd : ∀ t ∈ openI lo hi, 0 < p.derivative.eval t := fun t ht => signOf_eq_pos.mp (hderiv t ht)
    have hmono := strictMonoOn_poly_of_deriv_pos p lo hi hd
    have hiff := exists_root_openI_iff_of_deriv_pos p hp lo hi hv hd
    intro t ht
    simp only [↓reduceIte]
    split_ifs with hl
    · have hr : rightBoundarySign hi p ≠ .pos := fun h => hno (hiff.mpr ⟨hl, h⟩)
      exact signOf_eq_neg.mpr (neg_on_openI_of_strictMono_right_ne_pos p hp lo hi hmono hr t ht)
    · exact signOf_eq_pos.mpr (pos_on_openI_of_strictMono_left_ne_neg p hp lo hi hmono hl t ht)
  | neg =>
    have hd : ∀ t ∈ openI lo hi, p.derivative.eval t < 0 := fun t ht => signOf_eq_neg.mp (hderiv t ht)
    have hd_neg : ∀ t ∈ openI lo hi, 0 < (-p).derivative.eval t := fun t ht => by
      simp only [Polynomial.derivative_neg, Polynomial.eval_neg]; linarith [hd t ht]
    have hmono := strictMonoOn_poly_of_deriv_pos (-p) lo hi hd_neg
    have hiff := exists_root_openI_iff_of_deriv_neg p hp lo hi hv hd
    intro t ht
    simp only [reduceCtorEq, ↓reduceIte]
    split_ifs with hl
    · have hr : rightBoundarySign hi (-p) ≠ .pos := by
        rw [rightBoundarySign_neg]
        intro h
        have hr' : rightBoundarySign hi p = .neg := negSign_inj (by simpa [negSign] using h)
        exact hno (hiff.mpr ⟨hl, hr'⟩)
      have hneg_lt := neg_on_openI_of_strictMono_right_ne_pos (-p) (neg_ne_zero.mpr hp) lo hi hmono hr t ht
      simp only [Polynomial.eval_neg] at hneg_lt
      exact signOf_eq_pos.mpr (by linarith)
    · have hl_neg : leftBoundarySign lo (-p) ≠ .neg := by
        rw [leftBoundarySign_neg]
        intro h
        exact hl (negSign_inj (by simpa [negSign] using h))
      have hpos_gt := pos_on_openI_of_strictMono_left_ne_neg (-p) (neg_ne_zero.mpr hp) lo hi hmono hl_neg t ht
      simp only [Polynomial.eval_neg] at hpos_gt
      exact signOf_eq_neg.mpr (by linarith)

/-! ## 5. Cohen–Hörmander Degree-Reduction Determinism -/

/-- The intermediate degree-`≤ D` family `Q₁` for a family `P` of degree `≤ D + 1`. -/
abbrev Q1Idx (k : ℕ) := Fin k ⊕ Fin k ⊕ (Fin k × Fin k)

def buildQ1 {n D k : ℕ} (P : Fin k → Polynomial (MvPolynomial (Fin n) ℝ)) :
    Q1Idx k → Polynomial (MvPolynomial (Fin n) ℝ)
  | Sum.inl i => truncPoly D (P i)
  | Sum.inr (Sum.inl i) => (P i).derivative
  | Sum.inr (Sum.inr (i, j)) => evenPremD (D + 1) (P j) (P i)

lemma natDegree_buildQ1_le {n D k : ℕ} (P : Fin k → Polynomial (MvPolynomial (Fin n) ℝ))
    (hD : ∀ i, (P i).natDegree ≤ D + 1) (a : Q1Idx k) :
    (buildQ1 (D := D) P a).natDegree ≤ D := by
  rcases a with i | i | ⟨i, j⟩
  · exact natDegree_truncPoly_le D (P i)
  · exact le_trans (Polynomial.natDegree_derivative_le (P i)) (Nat.sub_le_of_le_add (hD i))
  · exact natDegree_evenPremD_le (Nat.succ_pos D) (P j) (P i)

/-- The full degree-`≤ D` family `Q₂` extending `Q₁` with coefficient constants and
even-power pseudo-remainders of `P i` modulo `Q₁ a` for all degrees `1 ≤ d ≤ D`. -/
abbrev Q2Idx (D k : ℕ) :=
  Q1Idx k ⊕ (Q1Idx k × Fin (D + 1)) ⊕ (Fin k × Fin (D + 2)) ⊕ (Fin k × Q1Idx k × Fin D)

def buildQ2 {n D k : ℕ} (P : Fin k → Polynomial (MvPolynomial (Fin n) ℝ)) :
    Q2Idx D k → Polynomial (MvPolynomial (Fin n) ℝ)
  | Sum.inl a => buildQ1 (D := D) P a
  | Sum.inr (Sum.inl (a, m)) => Polynomial.C ((buildQ1 (D := D) P a).coeff m.val)
  | Sum.inr (Sum.inr (Sum.inl (i, m))) => Polynomial.C ((P i).coeff m.val)
  | Sum.inr (Sum.inr (Sum.inr (i, a, d))) => evenPremD (d.val + 1) (P i) (buildQ1 (D := D) P a)

lemma natDegree_buildQ2_le {n D k : ℕ} (P : Fin k → Polynomial (MvPolynomial (Fin n) ℝ))
    (hD : ∀ i, (P i).natDegree ≤ D + 1) (b : Q2Idx D k) :
    (buildQ2 (D := D) P b).natDegree ≤ D := by
  rcases b with a | ⟨a, m⟩ | ⟨i, m⟩ | ⟨i, a, d⟩
  · exact natDegree_buildQ1_le P hD a
  · simp [buildQ2]
  · simp [buildQ2]
  · have := natDegree_evenPremD_le (show 1 ≤ d.val + 1 by omega) (P i) (buildQ1 (D := D) P a)
    have hd := d.isLt
    dsimp [buildQ2]
    omega

/-- Helper: if all coefficients up to `B` of two polynomials of degree `≤ B` have equal signs,
then they have identical zero-ness, `natDegree`, and `leadingCoeff` sign. -/
lemma poly_deg_eq_of_coeff_signs {B : ℕ} {p₁ p₂ : Polynomial ℝ}
    (h1 : p₁.natDegree ≤ B) (h2 : p₂.natDegree ≤ B)
    (hcoeff : ∀ m : Fin (B + 1), signOf (p₁.coeff m.val) = signOf (p₂.coeff m.val)) :
    (p₁ = 0 ↔ p₂ = 0) ∧ p₁.natDegree = p₂.natDegree ∧
      signOf p₁.leadingCoeff = signOf p₂.leadingCoeff := by
  have hcz : ∀ m, p₁.coeff m = 0 ↔ p₂.coeff m = 0 := by
    intro m
    by_cases hm : m ≤ B
    · have := hcoeff ⟨m, Nat.lt_succ_of_le hm⟩
      simp only [← signOf_eq_zero, this]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hzero : p₁ = 0 ↔ p₂ = 0 := by
    simp only [Polynomial.ext_iff, Polynomial.coeff_zero, hcz]
  have hdeg : p₁.natDegree = p₂.natDegree := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      exact (hcz m).mpr (Polynomial.coeff_eq_zero_of_natDegree_lt hm)
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
      exact (hcz m).mp (Polynomial.coeff_eq_zero_of_natDegree_lt hm)
  have hlc : signOf p₁.leadingCoeff = signOf p₂.leadingCoeff := by
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, ← hdeg]
    exact hcoeff ⟨p₁.natDegree, Nat.lt_succ_of_le h1⟩
  exact ⟨hzero, hdeg, hlc⟩

/-- Interval endpoints `(lo, hi)` for the `u`-th open interval of a sorted list `R`. -/
def intervalLo (R : List ℝ) (u : ℕ) : Option ℝ :=
  if h : 0 < u ∧ u - 1 < R.length then some (R[u - 1]'h.2) else none

def intervalHi (R : List ℝ) (u : ℕ) : Option ℝ :=
  if h : u < R.length then some (R[u]'h) else none

lemma validBounds_interval (R : List ℝ) (hR : R.Pairwise (· < ·)) (u : ℕ) :
    validBounds (intervalLo R u) (intervalHi R u) := by
  intro a b ha hb
  simp only [intervalLo] at ha
  simp only [intervalHi] at hb
  split_ifs at ha with h1
  split_ifs at hb with h2
  injection ha with ha'
  injection hb with hb'
  subst ha'; subst hb'
  exact (List.pairwise_iff_getElem.mp hR) (u - 1) u h1.2 h2 (by omega)

/-- Extract matching sub-root lists `R₁, R₂` and matching open-interval witnesses from two
matching `samplePoints` evaluations. -/
lemma extract_subroots_from_samplePoints {α : Type*}
    {U₁ U₂ R₁ R₂ : List ℝ}
    (hU₁ : U₁.Pairwise (· < ·)) (hU₂ : U₂.Pairwise (· < ·))
    (hR₁ : R₁.Pairwise (· < ·)) (hR₂ : R₂.Pairwise (· < ·))
    (f₁ f₂ : ℝ → α) (isRoot : α → Bool)
    (hf : (samplePoints U₁).map f₁ = (samplePoints U₂).map f₂)
    (hsub₁ : ∀ r ∈ R₁, r ∈ U₁) (hsub₂ : ∀ r ∈ R₂, r ∈ U₂)
    (his₁ : ∀ (p : ℕ) (hp : p < (samplePoints U₁).length),
      isRoot (f₁ ((samplePoints U₁)[p]'hp)) = true ↔ (samplePoints U₁)[p]'hp ∈ R₁)
    (his₂ : ∀ (p : ℕ) (hp : p < (samplePoints U₂).length),
      isRoot (f₂ ((samplePoints U₂)[p]'hp)) = true ↔ (samplePoints U₂)[p]'hp ∈ R₂) :
    ∃ hlen : R₁.length = R₂.length,
      (∀ (u : ℕ) (hu : u < R₁.length), f₁ (R₁[u]'hu) = f₂ (R₂[u]'(hlen ▸ hu))) ∧
      (∀ (u : ℕ) (_hu : u ≤ R₁.length),
        ∃ s₁ ∈ openI (intervalLo R₁ u) (intervalHi R₁ u),
        ∃ s₂ ∈ openI (intervalLo R₂ u) (intervalHi R₂ u), f₁ s₁ = f₂ s₂) := by
  set S₁ := samplePoints U₁
  set S₂ := samplePoints U₂
  have hS₁_pw : S₁.Pairwise (· < ·) := samplePoints_pairwise_lt U₁ hU₁
  have hS₂_pw : S₂.Pairwise (· < ·) := samplePoints_pairwise_lt U₂ hU₂
  have hS_len : S₁.length = S₂.length := by
    have := congrArg List.length hf; simpa [S₁, S₂] using this
  have hS_get : ∀ (p : ℕ) (hp : p < S₁.length),
      f₁ (S₁[p]'hp) = f₂ (S₂[p]'(hS_len ▸ hp)) := by
    intro p hp
    have := congrArg (fun L => L[p]?) hf
    simp only [List.getElem?_map, List.getElem?_eq_getElem hp,
      List.getElem?_eq_getElem (hS_len ▸ hp), Option.map_some, Option.some.injEq] at this
    exact this
  set idxs := (List.range S₁.length).filter fun p =>
    if hp : p < S₁.length then isRoot (f₁ (S₁[p]'hp)) else false
  have hidxs_lt : ∀ p ∈ idxs, p < S₁.length := fun p hp =>
    List.mem_range.mp (List.mem_filter.mp hp).1
  have hidxs_lt₂ : ∀ p ∈ idxs, p < S₂.length := fun p hp => hS_len ▸ hidxs_lt p hp
  have hidxs_pw : idxs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hidxs_mem₁ : ∀ (p : ℕ) (hp : p < S₁.length), p ∈ idxs ↔ S₁[p]'hp ∈ R₁ := by
    intro p hp
    simp only [idxs, List.mem_filter, List.mem_range, hp, ↓reduceDIte, true_and]
    exact his₁ p hp
  have hidxs_mem₂ : ∀ (p : ℕ) (hp : p < S₂.length), p ∈ idxs ↔ S₂[p]'hp ∈ R₂ := by
    intro p hp
    have hp1 : p < S₁.length := hS_len.symm ▸ hp
    simp only [idxs, List.mem_filter, List.mem_range, hp1, ↓reduceDIte, true_and]
    rw [hS_get p hp1]
    exact his₂ p hp
  have hidxs_odd : ∀ p ∈ idxs, Odd p := by
    intro p hp
    have hp1 : p < S₁.length := hidxs_lt p hp
    have hrU : S₁[p]'hp1 ∈ U₁ := hsub₁ _ ((hidxs_mem₁ p hp1).mp hp)
    rcases List.mem_iff_getElem.mp hrU with ⟨q, hq, hqeq⟩
    have hodd : S₁[2 * q + 1]'(by simp [S₁, samplePoints_length]; omega) = U₁[q]'hq :=
      samplePoints_getElem_odd U₁ q hq
    have hp_eq : p = 2 * q + 1 := by
      have := (List.nodup_iff_injective_getElem.mp hS₁_pw.nodup) (a₁ := ⟨p, hp1⟩)
        (a₂ := ⟨2 * q + 1, by simp [S₁, samplePoints_length]; omega⟩)
        (by simpa [hqeq] using hodd.symm)
      simpa using this
    exact ⟨q, hp_eq⟩
  have hR₁_eq : R₁ = idxs.pmap (fun p hp => S₁[p]'hp) hidxs_lt := by
    refine list_eq_of_pairwise_lt_of_mem_iff hR₁ ?_ fun r => ?_
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_pmap]
      exact (List.pairwise_iff_getElem.mp hS₁_pw) _ _ _ _
        ((List.pairwise_iff_getElem.mp hidxs_pw) i j (by simpa using hi) (by simpa using hj) hij)
    · constructor
      · intro hr
        rcases List.mem_iff_getElem.mp (mem_samplePoints_of_mem (hsub₁ r hr)) with ⟨p, hp, rfl⟩
        exact List.mem_pmap.mpr ⟨p, (hidxs_mem₁ p hp).mpr hr, rfl⟩
      · intro hr
        rcases List.mem_pmap.mp hr with ⟨p, hp, rfl⟩
        exact (hidxs_mem₁ p (hidxs_lt p hp)).mp hp
  have hR₂_eq : R₂ = idxs.pmap (fun p hp => S₂[p]'hp) hidxs_lt₂ := by
    refine list_eq_of_pairwise_lt_of_mem_iff hR₂ ?_ fun r => ?_
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_pmap]
      exact (List.pairwise_iff_getElem.mp hS₂_pw) _ _ _ _
        ((List.pairwise_iff_getElem.mp hidxs_pw) i j (by simpa using hi) (by simpa using hj) hij)
    · constructor
      · intro hr
        rcases List.mem_iff_getElem.mp (mem_samplePoints_of_mem (hsub₂ r hr)) with ⟨p, hp, rfl⟩
        exact List.mem_pmap.mpr ⟨p, (hidxs_mem₂ p hp).mpr hr, rfl⟩
      · intro hr
        rcases List.mem_pmap.mp hr with ⟨p, hp, rfl⟩
        exact (hidxs_mem₂ p (hidxs_lt₂ p hp)).mp hp
  have hlen : R₁.length = R₂.length := by rw [hR₁_eq, hR₂_eq]; simp
  have hlen_i : R₁.length = idxs.length := by rw [hR₁_eq]; simp
  refine ⟨hlen, ?_, ?_⟩
  · intro u hu
    have hu' : u < idxs.length := hlen_i ▸ hu
    have hr1 : R₁[u]'hu = S₁[idxs[u]'hu']'(hidxs_lt _ (List.getElem_mem hu')) := by simp [hR₁_eq]
    have hr2 : R₂[u]'(hlen ▸ hu) = S₂[idxs[u]'hu']'(hidxs_lt₂ _ (List.getElem_mem hu')) := by simp [hR₂_eq]
    rw [hr1, hr2]
    exact hS_get (idxs[u]'hu') (hidxs_lt _ (List.getElem_mem hu'))
  · intro u hu
    have h0_lt : 0 < S₁.length := by simp [S₁, samplePoints_length]
    let p_u : ℕ := if h0 : u = 0 then 0 else idxs[u - 1]'(by omega) + 1
    have hp_lt₁ : p_u < S₁.length := by
      dsimp only [p_u]; split_ifs with h0
      · exact h0_lt
      · have hu1 : u - 1 < idxs.length := by omega
        rcases hidxs_odd _ (List.getElem_mem hu1) with ⟨q, hq⟩
        have hlt := hidxs_lt _ (List.getElem_mem hu1)
        have hlen_odd : S₁.length = 2 * U₁.length + 1 := samplePoints_length U₁
        omega
    have hp_lt₂ : p_u < S₂.length := hS_len ▸ hp_lt₁
    have hmem_open : ∀ (S R : List ℝ) (hS_pw : S.Pairwise (· < ·))
        (h_lt : ∀ p ∈ idxs, p < S.length) (hp_lt : p_u < S.length)
        (hReq : R = idxs.pmap (fun p hp => S[p]'hp) h_lt),
        S[p_u]'hp_lt ∈ openI (intervalLo R u) (intervalHi R u) := by
      intro S R hS_pw h_lt hp_lt hReq
      have hRlen : R.length = idxs.length := by rw [hReq]; simp
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · simp only [intervalLo] at ha; split_ifs at ha with h1
        injection ha with ha'; subst ha'
        have hu1 : u - 1 < idxs.length := by omega
        have hpu_gt : idxs[u - 1]'hu1 < p_u := by
          dsimp only [p_u]; split_ifs with h0
          · omega
          · omega
        have hr : R[u - 1]'h1.2 = S[idxs[u - 1]'hu1]'(h_lt _ (List.getElem_mem hu1)) := by simp [hReq]
        rw [hr]
        exact (List.pairwise_iff_getElem.mp hS_pw) _ _ _ _ hpu_gt
      · simp only [intervalHi] at hb; split_ifs at hb with h2
        injection hb with hb'; subst hb'
        have hu_lt : u < idxs.length := by omega
        have hpu_lt : p_u < idxs[u]'hu_lt := by
          dsimp only [p_u]; split_ifs with h0
          · subst h0
            rcases hidxs_odd _ (List.getElem_mem hu_lt) with ⟨q, hq⟩; omega
          · have hu1 : u - 1 < idxs.length := by omega
            have h1 := (List.pairwise_iff_getElem.mp hidxs_pw) (u - 1) u hu1 hu_lt (by omega)
            rcases hidxs_odd _ (List.getElem_mem hu1) with ⟨q₁, hq₁⟩
            rcases hidxs_odd _ (List.getElem_mem hu_lt) with ⟨q₂, hq₂⟩
            omega
        have hr : R[u]'h2 = S[idxs[u]'hu_lt]'(h_lt _ (List.getElem_mem hu_lt)) := by simp [hReq]
        rw [hr]
        exact (List.pairwise_iff_getElem.mp hS_pw) _ _ _ _ hpu_lt
    exact ⟨S₁[p_u]'hp_lt₁, hmem_open S₁ R₁ hS₁_pw hidxs_lt hp_lt₁ hR₁_eq,
           S₂[p_u]'hp_lt₂, hmem_open S₂ R₂ hS₂_pw hidxs_lt₂ hp_lt₂ hR₂_eq,
           hS_get p_u hp_lt₁⟩

lemma no_roots_in_openI {R : List ℝ} (hR : R.Pairwise (· < ·)) {u : ℕ} (hu : u ≤ R.length)
    {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ openI (intervalLo R u) (intervalHi R u))
    (hz₂ : z₂ ∈ openI (intervalLo R u) (intervalHi R u)) :
    ∀ r ∈ R, ¬ (min z₁ z₂ ≤ r ∧ r ≤ max z₁ z₂) := by
  intro r hr ⟨hmin, hmax⟩
  rcases List.mem_iff_getElem.mp hr with ⟨j, hj, rfl⟩
  rcases lt_or_ge j u with hju | huj
  · have hle : R[j]'hj ≤ R[u - 1]'(by omega) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hju) with heq | hlt
      · subst heq; exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hR) j (u - 1) hj (by omega) hlt)
    have hlo : intervalLo R u = some (R[u - 1]'(by omega)) := by
      simp [intervalLo, show 0 < u ∧ u - 1 < R.length by omega]
    have h1 := lt_of_le_of_lt hle (hz₁.1 _ hlo)
    have h2 := lt_of_le_of_lt hle (hz₂.1 _ hlo)
    have : R[j]'hj < min z₁ z₂ := lt_min h1 h2
    linarith
  · have hle : R[u]'(by omega) ≤ R[j]'hj := by
      rcases eq_or_lt_of_le huj with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hR) u j (by omega) hj hlt)
    have hhi : intervalHi R u = some (R[u]'(by omega)) := by
      simp [intervalHi, show u < R.length by omega]
    have h1 := lt_of_lt_of_le (hz₁.2 _ hhi) hle
    have h2 := lt_of_lt_of_le (hz₂.2 _ hhi) hle
    have : max z₁ z₂ < R[j]'hj := max_lt h1 h2
    linarith

lemma openI_nonempty {R : List ℝ} (hR : R.Pairwise (· < ·)) (u : ℕ) :
    ∃ t, t ∈ openI (intervalLo R u) (intervalHi R u) := by
  have hv := validBounds_interval R hR u
  cases hlo : intervalLo R u with
  | none =>
    cases hhi : intervalHi R u with
    | none => exact ⟨0, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | some b => exact ⟨b - 1, (fun _ h => by cases h), fun b' hb' => by injection hb' with hb''; subst hb''; linarith⟩
  | some a =>
    cases hhi : intervalHi R u with
    | none => exact ⟨a + 1, (fun a' ha' => by injection ha' with ha''; subst ha''; linarith), (fun _ h => by cases h)⟩
    | some b =>
      have hab := hv a b hlo hhi
      exact ⟨(a + b) / 2, (fun a' ha' => by injection ha' with ha''; subst ha''; linarith),
        (fun b' hb' => by injection hb' with hb''; subst hb''; linarith)⟩

lemma R_openI_order {R : List ℝ} (hR : R.Pairwise (· < ·)) {u v : ℕ}
    (hu : u < R.length) (hv : v ≤ R.length) {x : ℝ}
    (hx : x ∈ openI (intervalLo R v) (intervalHi R v)) :
    (R[u]'hu < x ↔ u < v) ∧ (x < R[u]'hu ↔ v ≤ u) := by
  have hlt_imp : u < v → R[u]'hu < x := by
    intro huv
    have hle : R[u]'hu ≤ R[v - 1]'(by omega) := by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt huv) with heq | hlt
      · subst heq; exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hR) u (v - 1) hu (by omega) hlt)
    have hlo : intervalLo R v = some (R[v - 1]'(by omega)) := by
      simp [intervalLo, show 0 < v ∧ v - 1 < R.length by omega]
    exact lt_of_le_of_lt hle (hx.1 _ hlo)
  have hgt_imp : v ≤ u → x < R[u]'hu := by
    intro hvu
    have hle : R[v]'(by omega) ≤ R[u]'hu := by
      rcases eq_or_lt_of_le hvu with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hR) v u (by omega) hu hlt)
    have hhi : intervalHi R v = some (R[v]'(by omega)) := by
      simp [intervalHi, show v < R.length by omega]
    exact lt_of_lt_of_le (hx.2 _ hhi) hle
  constructor
  · exact ⟨fun h => by by_contra hge; push Not at hge; linarith [hgt_imp hge], hlt_imp⟩
  · exact ⟨fun h => by by_contra hlt; push Not at hlt; linarith [hlt_imp hlt], hgt_imp⟩

lemma openI_lt_openI {R : List ℝ} (hR : R.Pairwise (· < ·)) {u v : ℕ}
    (hu : u ≤ R.length) (hv : v ≤ R.length) (huv : u < v) {x y : ℝ}
    (hx : x ∈ openI (intervalLo R u) (intervalHi R u))
    (hy : y ∈ openI (intervalLo R v) (intervalHi R v)) : x < y := by
  have h1 := (R_openI_order hR (by omega) hu hx).2.mpr le_rfl
  have h2 := (R_openI_order hR (by omega) hv hy).1.mpr huv
  exact lt_trans h1 h2

lemma gap_side_preservation {U₁ U₂ : List ℝ} {φ : ℝ → ℝ}
    (hU₁ : U₁.Pairwise (· < ·)) (hU₂ : U₂.Pairwise (· < ·))
    (hmap : U₂ = U₁.map φ)
    {j : ℕ} (hj : j ≤ U₁.length) {t₁ t₂ : ℝ}
    (h1lo : ∀ (h0 : 0 < j), U₁[j - 1]'(by omega) < t₁)
    (h1hi : ∀ (hl : j < U₁.length), t₁ < U₁[j]'hl)
    (h2lo : ∀ (h0 : 0 < j), U₂[j - 1]'(by rw [hmap, List.length_map]; omega) < t₂)
    (h2hi : ∀ (hl : j < U₂.length), t₂ < U₂[j]'hl) :
    (∀ a ∈ U₁, (a < t₁ ↔ φ a < t₂) ∧ (t₁ < a ↔ t₂ < φ a)) ∧ (∀ a ∈ U₁, t₁ ≠ a) := by
  have hlen : U₁.length = U₂.length := by rw [hmap, List.length_map]
  have hget : ∀ (q : ℕ) (hq : q < U₁.length), U₂[q]'(hlen ▸ hq) = φ (U₁[q]'hq) := by
    intro q hq; simp [hmap]
  have hmain : ∀ (q : ℕ) (hq : q < U₁.length),
      (U₁[q]'hq < t₁ ↔ q < j) ∧ (U₂[q]'(hlen ▸ hq) < t₂ ↔ q < j) ∧
      (t₁ < U₁[q]'hq ↔ j ≤ q) ∧ (t₂ < U₂[q]'(hlen ▸ hq) ↔ j ≤ q) := by
    intro q hq
    have hlt₁ : U₁[q]'hq < t₁ ↔ q < j := by
      constructor
      · intro hlt; by_contra hge; push Not at hge
        have hle : U₁[j]'(by omega) ≤ U₁[q]'hq := by
          rcases eq_or_lt_of_le hge with rfl | hlt'
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hU₁) j q (by omega) hq hlt')
        linarith [h1hi (by omega)]
      · intro hqj
        have hle : U₁[q]'hq ≤ U₁[j - 1]'(by omega) := by
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hqj) with heq | hlt'
          · subst heq; exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hU₁) q (j - 1) hq (by omega) hlt')
        exact lt_of_le_of_lt hle (h1lo (by omega))
    have hlt₂ : U₂[q]'(hlen ▸ hq) < t₂ ↔ q < j := by
      constructor
      · intro hlt; by_contra hge; push Not at hge
        have hle : U₂[j]'(by omega) ≤ U₂[q]'(hlen ▸ hq) := by
          rcases eq_or_lt_of_le hge with rfl | hlt'
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hU₂) j q (by omega) (hlen ▸ hq) hlt')
        linarith [h2hi (by omega)]
      · intro hqj
        have hle : U₂[q]'(hlen ▸ hq) ≤ U₂[j - 1]'(by omega) := by
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hqj) with heq | hlt'
          · subst heq; exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hU₂) q (j - 1) (hlen ▸ hq) (by omega) hlt')
        exact lt_of_le_of_lt hle (h2lo (by omega))
    have hgt₁ : t₁ < U₁[q]'hq ↔ j ≤ q := by
      constructor
      · intro hgt; by_contra hlt; push Not at hlt; linarith [hlt₁.mpr hlt]
      · intro hjq
        have hle : U₁[j]'(by omega) ≤ U₁[q]'hq := by
          rcases eq_or_lt_of_le hjq with rfl | hlt'
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hU₁) j q (by omega) hq hlt')
        exact lt_of_lt_of_le (h1hi (by omega)) hle
    have hgt₂ : t₂ < U₂[q]'(hlen ▸ hq) ↔ j ≤ q := by
      constructor
      · intro hgt; by_contra hlt; push Not at hlt; linarith [hlt₂.mpr hlt]
      · intro hjq
        have hle : U₂[j]'(by omega) ≤ U₂[q]'(hlen ▸ hq) := by
          rcases eq_or_lt_of_le hjq with rfl | hlt'
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hU₂) j q (by omega) (hlen ▸ hq) hlt')
        exact lt_of_lt_of_le (h2hi (by omega)) hle
    exact ⟨hlt₁, hlt₂, hgt₁, hgt₂⟩
  constructor
  · intro a ha
    rcases List.mem_iff_getElem.mp ha with ⟨q, hq, rfl⟩
    rw [← hget q hq]
    rcases hmain q hq with ⟨h1, h2, h3, h4⟩
    exact ⟨h1.trans h2.symm, h3.trans h4.symm⟩
  · intro a ha heq
    subst heq
    rcases List.mem_iff_getElem.mp ha with ⟨q, hq, hqeq⟩
    rcases hmain q hq with ⟨h1, _, h3, _⟩
    rcases lt_or_ge q j with hlt | hge
    · have := h1.mpr hlt; linarith
    · have := h3.mpr hge; linarith

/-- Abstract Cohen–Hörmander gluing theorem: given two polynomial families `P₁, P₂` of degree
`≤ D + 1` and two strictly sorted root grids `R₁, R₂` of equal length on which `P₁` and `P₂`
share degrees, leading signs, grid-point signs, low-degree interval signs, top-degree derivative
signs, and top-degree root signs, their real sign tables coincide. -/
lemma signTable_eq_of_abstract_Q1_match {D k : ℕ}
    (P₁ P₂ : Fin k → Polynomial ℝ) (R₁ R₂ : List ℝ)
    (hD₁ : ∀ i, (P₁ i).natDegree ≤ D + 1) (hD₂ : ∀ i, (P₂ i).natDegree ≤ D + 1)
    (hP_deg : ∀ i, (P₁ i = 0 ↔ P₂ i = 0) ∧ (P₁ i).natDegree = (P₂ i).natDegree ∧
      signOf (P₁ i).leadingCoeff = signOf (P₂ i).leadingCoeff)
    (hR₁_pw : R₁.Pairwise (· < ·)) (hR₂_pw : R₂.Pairwise (· < ·))
    (hR_len : R₁.length = R₂.length)
    (hP_at_R : ∀ (u : ℕ) (hu : u < R₁.length),
      signVec P₁ (R₁[u]'hu) = signVec P₂ (R₂[u]'(hR_len ▸ hu)))
    (hLow_in_R₁ : ∀ i, (P₁ i).natDegree ≤ D → P₁ i ≠ 0 → ∀ r, (P₁ i).eval r = 0 → r ∈ R₁)
    (hLow_in_R₂ : ∀ i, (P₂ i).natDegree ≤ D → P₂ i ≠ 0 → ∀ r, (P₂ i).eval r = 0 → r ∈ R₂)
    (hLow_open : ∀ (u : ℕ) (_hu : u ≤ R₁.length) (t₁ t₂ : ℝ),
      t₁ ∈ openI (intervalLo R₁ u) (intervalHi R₁ u) →
      t₂ ∈ openI (intervalLo R₂ u) (intervalHi R₂ u) →
      ∀ i, (P₁ i).natDegree ≤ D → signOf ((P₁ i).eval t₁) = signOf ((P₂ i).eval t₂))
    (hP_top_deriv_sign : ∀ (u : ℕ) (_hu : u ≤ R₁.length) (i : Fin k) (_hi : (P₁ i).natDegree = D + 1),
      ∃ s' : Sign3, s' ≠ .zero ∧
        (∀ t₁ ∈ openI (intervalLo R₁ u) (intervalHi R₁ u), signOf ((P₁ i).derivative.eval t₁) = s') ∧
        (∀ t₂ ∈ openI (intervalLo R₂ u) (intervalHi R₂ u), signOf ((P₂ i).derivative.eval t₂) = s'))
    (hP_at_top_root : ∀ (u : ℕ) (_hu : u ≤ R₁.length) (i : Fin k) (_hi : (P₁ i).natDegree = D + 1)
      (r₁ r₂ : ℝ),
      r₁ ∈ openI (intervalLo R₁ u) (intervalHi R₁ u) → (P₁ i).eval r₁ = 0 →
      r₂ ∈ openI (intervalLo R₂ u) (intervalHi R₂ u) → (P₂ i).eval r₂ = 0 →
      signVec P₁ r₁ = signVec P₂ r₂) :
    signTable P₁ = signTable P₂ := by
  classical
  have hBdy_left : ∀ (u : ℕ) (hu : u ≤ R₁.length) (i : Fin k),
      leftBoundarySign (intervalLo R₁ u) (P₁ i) = leftBoundarySign (intervalLo R₂ u) (P₂ i) := by
    intro u hu i
    by_cases h0 : u = 0
    · subst h0; simp only [intervalLo, lt_self_iff_false, false_and, ↓reduceDIte, leftBoundarySign]
      rw [(hP_deg i).2.1, (hP_deg i).2.2]
    · have h1 : 0 < u ∧ u - 1 < R₁.length := by omega
      have h2 : 0 < u ∧ u - 1 < R₂.length := by omega
      simp only [intervalLo, h1, h2, leftBoundarySign]
      exact congrFun (hP_at_R (u - 1) (by omega)) i
  have hBdy_right : ∀ (u : ℕ) (hu : u ≤ R₁.length) (i : Fin k),
      rightBoundarySign (intervalHi R₁ u) (P₁ i) = rightBoundarySign (intervalHi R₂ u) (P₂ i) := by
    intro u hu i
    by_cases hl : u < R₁.length
    · have hl2 : u < R₂.length := hR_len ▸ hl
      simp only [intervalHi, hl, hl2, ↓reduceDIte, rightBoundarySign]
      exact congrFun (hP_at_R u hl) i
    · have hl2 : ¬ u < R₂.length := hR_len ▸ hl
      simp only [intervalHi, hl, hl2, ↓reduceDIte, rightBoundarySign]
      exact (hP_deg i).2.2
  have hTop_root_iff : ∀ (u : ℕ) (hu : u ≤ R₁.length) (i : Fin k) (hi : (P₁ i).natDegree = D + 1),
      (∃ r₁ ∈ openI (intervalLo R₁ u) (intervalHi R₁ u), (P₁ i).eval r₁ = 0) ↔
      (∃ r₂ ∈ openI (intervalLo R₂ u) (intervalHi R₂ u), (P₂ i).eval r₂ = 0) := by
    intro u hu i hi
    have hp1 : P₁ i ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hi; omega
    have hp2 : P₂ i ≠ 0 := (not_iff_not.mpr (hP_deg i).1).mp hp1
    rcases hP_top_deriv_sign u hu i hi with ⟨s', hs'_ne, hd1, hd2⟩
    cases s' with
    | zero => exact absurd rfl hs'_ne
    | pos =>
      rw [exists_root_openI_iff_of_deriv_pos (P₁ i) hp1 _ _ (validBounds_interval R₁ hR₁_pw u)
            (fun t ht => signOf_eq_pos.mp (hd1 t ht)),
          exists_root_openI_iff_of_deriv_pos (P₂ i) hp2 _ _ (validBounds_interval R₂ hR₂_pw u)
            (fun t ht => signOf_eq_pos.mp (hd2 t ht)),
          hBdy_left u hu i, hBdy_right u hu i]
    | neg =>
      rw [exists_root_openI_iff_of_deriv_neg (P₁ i) hp1 _ _ (validBounds_interval R₁ hR₁_pw u)
            (fun t ht => signOf_eq_neg.mp (hd1 t ht)),
          exists_root_openI_iff_of_deriv_neg (P₂ i) hp2 _ _ (validBounds_interval R₂ hR₂_pw u)
            (fun t ht => signOf_eq_neg.mp (hd2 t ht)),
          hBdy_left u hu i, hBdy_right u hu i]
  have hTop_root_order : ∀ (u : ℕ) (hu : u ≤ R₁.length) (i j : Fin k)
      (hi : (P₁ i).natDegree = D + 1) (hj : (P₁ j).natDegree = D + 1)
      (r₁ r₁' r₂ r₂' : ℝ),
      r₁ ∈ openI (intervalLo R₁ u) (intervalHi R₁ u) → (P₁ i).eval r₁ = 0 →
      r₁' ∈ openI (intervalLo R₁ u) (intervalHi R₁ u) → (P₁ j).eval r₁' = 0 →
      r₂ ∈ openI (intervalLo R₂ u) (intervalHi R₂ u) → (P₂ i).eval r₂ = 0 →
      r₂' ∈ openI (intervalLo R₂ u) (intervalHi R₂ u) → (P₂ j).eval r₂' = 0 →
      (r₁ < r₁' ↔ r₂ < r₂') ∧ (r₁ = r₁' ↔ r₂ = r₂') := by
    intro u hu i j hi hj r₁ r₁' r₂ r₂' hr₁ h0₁ hr₁' h0₁' hr₂ h0₂ hr₂' h0₂'
    have hsign_j : signOf ((P₁ j).eval r₁) = signOf ((P₂ j).eval r₂) :=
      congrFun (hP_at_top_root u hu i hi r₁ r₂ hr₁ h0₁ hr₂ h0₂) j
    rcases hP_top_deriv_sign u hu j hj with ⟨s', hs'_ne, hd1, hd2⟩
    cases s' with
    | zero => exact absurd rfl hs'_ne
    | pos =>
      have hm1 := strictMonoOn_poly_of_deriv_pos (P₁ j) _ _ (fun t ht => signOf_eq_pos.mp (hd1 t ht))
      have hm2 := strictMonoOn_poly_of_deriv_pos (P₂ j) _ _ (fun t ht => signOf_eq_pos.mp (hd2 t ht))
      have h1lt : r₁ < r₁' ↔ signOf ((P₁ j).eval r₁) = .neg := by
        rw [signOf_eq_neg]
        exact ⟨fun h => h0₁' ▸ hm1 (openI_subset_closedI _ _ hr₁) (openI_subset_closedI _ _ hr₁') h,
          fun h => by by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with rfl | hgt; · linarith
                      · linarith [hm1 (openI_subset_closedI _ _ hr₁') (openI_subset_closedI _ _ hr₁) hgt]⟩
      have h2lt : r₂ < r₂' ↔ signOf ((P₂ j).eval r₂) = .neg := by
        rw [signOf_eq_neg]
        exact ⟨fun h => h0₂' ▸ hm2 (openI_subset_closedI _ _ hr₂) (openI_subset_closedI _ _ hr₂') h,
          fun h => by by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with rfl | hgt; · linarith
                      · linarith [hm2 (openI_subset_closedI _ _ hr₂') (openI_subset_closedI _ _ hr₂) hgt]⟩
      have h1eq : r₁ = r₁' ↔ signOf ((P₁ j).eval r₁) = .zero := by
        rw [signOf_eq_zero]
        exact ⟨fun h => h ▸ h0₁', fun h => hm1.injOn (openI_subset_closedI _ _ hr₁) (openI_subset_closedI _ _ hr₁') (h.trans h0₁'.symm)⟩
      have h2eq : r₂ = r₂' ↔ signOf ((P₂ j).eval r₂) = .zero := by
        rw [signOf_eq_zero]
        exact ⟨fun h => h ▸ h0₂', fun h => hm2.injOn (openI_subset_closedI _ _ hr₂) (openI_subset_closedI _ _ hr₂') (h.trans h0₂'.symm)⟩
      rw [h1lt, h2lt, h1eq, h2eq, hsign_j]; exact ⟨Iff.rfl, Iff.rfl⟩
    | neg =>
      have hm1 := strictAntiOn_poly_of_deriv_neg (P₁ j) _ _ (fun t ht => signOf_eq_neg.mp (hd1 t ht))
      have hm2 := strictAntiOn_poly_of_deriv_neg (P₂ j) _ _ (fun t ht => signOf_eq_neg.mp (hd2 t ht))
      have h1lt : r₁ < r₁' ↔ signOf ((P₁ j).eval r₁) = .pos := by
        rw [signOf_eq_pos]
        exact ⟨fun h => h0₁' ▸ hm1 (openI_subset_closedI _ _ hr₁) (openI_subset_closedI _ _ hr₁') h,
          fun h => by by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with rfl | hgt; · linarith
                      · linarith [hm1 (openI_subset_closedI _ _ hr₁') (openI_subset_closedI _ _ hr₁) hgt]⟩
      have h2lt : r₂ < r₂' ↔ signOf ((P₂ j).eval r₂) = .pos := by
        rw [signOf_eq_pos]
        exact ⟨fun h => h0₂' ▸ hm2 (openI_subset_closedI _ _ hr₂) (openI_subset_closedI _ _ hr₂') h,
          fun h => by by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with rfl | hgt; · linarith
                      · linarith [hm2 (openI_subset_closedI _ _ hr₂') (openI_subset_closedI _ _ hr₂) hgt]⟩
      have h1eq : r₁ = r₁' ↔ signOf ((P₁ j).eval r₁) = .zero := by
        rw [signOf_eq_zero]
        exact ⟨fun h => h ▸ h0₁', fun h => hm1.injOn (openI_subset_closedI _ _ hr₁) (openI_subset_closedI _ _ hr₁') (h.trans h0₁'.symm)⟩
      have h2eq : r₂ = r₂' ↔ signOf ((P₂ j).eval r₂) = .zero := by
        rw [signOf_eq_zero]
        exact ⟨fun h => h ▸ h0₂', fun h => hm2.injOn (openI_subset_closedI _ _ hr₂) (openI_subset_closedI _ _ hr₂') (h.trans h0₂'.symm)⟩
      rw [h1lt, h2lt, h1eq, h2eq, hsign_j]; exact ⟨Iff.rfl, Iff.rfl⟩
  set S₁ : Finset ℝ := R₁.toFinset ∪ rootFinset P₁
  set S₂ : Finset ℝ := R₂.toFinset ∪ rootFinset P₂
  let MatchPair : ℝ → ℝ → Prop := fun a b =>
    (∃ (u : ℕ) (hu : u < R₁.length), a = R₁[u]'hu ∧ b = R₂[u]'(hR_len ▸ hu)) ∨
    (∃ (u : ℕ) (_hu : u ≤ R₁.length) (i : Fin k), (P₁ i).natDegree = D + 1 ∧
      a ∈ openI (intervalLo R₁ u) (intervalHi R₁ u) ∧ (P₁ i).eval a = 0 ∧
      b ∈ openI (intervalLo R₂ u) (intervalHi R₂ u) ∧ (P₂ i).eval b = 0)
  have hMatch_order : ∀ a₁ b₁ a₂ b₂, MatchPair a₁ b₁ → MatchPair a₂ b₂ →
      (a₁ < a₂ ↔ b₁ < b₂) ∧ (a₁ = a₂ ↔ b₁ = b₂) := by
    intro a₁ b₁ a₂ b₂ hm₁ hm₂
    rcases hm₁ with ⟨u, hu, rfl, rfl⟩ | ⟨u, hu, i, hi, ha₁, h0₁, hb₁, h0b₁⟩
    · rcases hm₂ with ⟨v, hv, rfl, rfl⟩ | ⟨v, hv, j, hj, ha₂, h0₂, hb₂, h0b₂⟩
      · constructor
        · constructor
          · intro hlt
            have huv : u < v := by
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hgt; · linarith
              · linarith [(List.pairwise_iff_getElem.mp hR₁_pw) v u hv hu hgt]
            exact (List.pairwise_iff_getElem.mp hR₂_pw) u v (hR_len ▸ hu) (hR_len ▸ hv) huv
          · intro hlt
            have huv : u < v := by
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hgt; · linarith
              · linarith [(List.pairwise_iff_getElem.mp hR₂_pw) v u (hR_len ▸ hv) (hR_len ▸ hu) hgt]
            exact (List.pairwise_iff_getElem.mp hR₁_pw) u v hu hv huv
        · constructor
          · intro heq
            have huv : u = v := by
              have := (List.nodup_iff_injective_getElem.mp hR₁_pw.nodup) (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) heq
              simpa using this
            subst huv; rfl
          · intro heq
            have huv : u = v := by
              have := (List.nodup_iff_injective_getElem.mp hR₂_pw.nodup) (a₁ := ⟨u, hR_len ▸ hu⟩) (a₂ := ⟨v, hR_len ▸ hv⟩) heq
              simpa using this
            subst huv; rfl
      · have h1 := (R_openI_order hR₁_pw hu hv ha₂).1
        have h2 := (R_openI_order hR₂_pw (hR_len ▸ hu) (hR_len ▸ hv) hb₂).1
        have hne1 : R₁[u]'hu ≠ a₂ := by
          rcases lt_or_ge u v with hlt | hge
          · exact ne_of_lt (h1.mpr hlt)
          · exact ne_of_gt ((R_openI_order hR₁_pw hu hv ha₂).2.mpr hge)
        have hne2 : R₂[u]'(hR_len ▸ hu) ≠ b₂ := by
          rcases lt_or_ge u v with hlt | hge
          · exact ne_of_lt (h2.mpr hlt)
          · exact ne_of_gt ((R_openI_order hR₂_pw (hR_len ▸ hu) (hR_len ▸ hv) hb₂).2.mpr hge)
        exact ⟨h1.trans h2.symm, ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩⟩
    · rcases hm₂ with ⟨v, hv, rfl, rfl⟩ | ⟨v, hv, j, hj, ha₂, h0₂, hb₂, h0b₂⟩
      · have h1 := (R_openI_order hR₁_pw hv hu ha₁).2
        have h2 := (R_openI_order hR₂_pw (hR_len ▸ hv) (hR_len ▸ hu) hb₁).2
        have hne1 : a₁ ≠ R₁[v]'hv := by
          rcases lt_or_ge v u with hlt | hge
          · exact ne_of_gt ((R_openI_order hR₁_pw hv hu ha₁).1.mpr hlt)
          · exact ne_of_lt (h1.mpr hge)
        have hne2 : b₁ ≠ R₂[v]'(hR_len ▸ hv) := by
          rcases lt_or_ge v u with hlt | hge
          · exact ne_of_gt ((R_openI_order hR₂_pw (hR_len ▸ hv) (hR_len ▸ hu) hb₁).1.mpr hlt)
          · exact ne_of_lt (h2.mpr hge)
        exact ⟨h1.trans h2.symm, ⟨fun h => absurd h hne1, fun h => absurd h hne2⟩⟩
      · rcases lt_trichotomy u v with huv | rfl | hvu
        · have h1 := openI_lt_openI hR₁_pw hu hv huv ha₁ ha₂
          have h2 := openI_lt_openI hR₂_pw (hR_len ▸ hu) (hR_len ▸ hv) huv hb₁ hb₂
          exact ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun h => absurd h (ne_of_lt h1), fun h => absurd h (ne_of_lt h2)⟩⟩
        · exact hTop_root_order u hu i j hi hj a₁ a₂ b₁ b₂ ha₁ h0₁ ha₂ h0₂ hb₁ h0b₁ hb₂ h0b₂
        · have h1 := openI_lt_openI hR₁_pw hv hu hvu ha₂ ha₁
          have h2 := openI_lt_openI hR₂_pw (hR_len ▸ hv) (hR_len ▸ hu) hvu hb₂ hb₁
          exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
                 ⟨fun h => absurd h (ne_of_gt h1), fun h => absurd h (ne_of_gt h2)⟩⟩
  have hMatch_total₁ : ∀ a ∈ S₁, ∃ b, MatchPair a b := by
    intro a ha
    by_cases haR : a ∈ R₁
    · rcases List.mem_iff_getElem.mp haR with ⟨u, hu, rfl⟩
      exact ⟨R₂[u]'(hR_len ▸ hu), Or.inl ⟨u, hu, rfl, rfl⟩⟩
    · have haP : a ∈ rootFinset P₁ :=
        (Finset.mem_union.mp ha).resolve_left fun hQ => haR (List.mem_toFinset.mp hQ)
      rcases (mem_rootFinset P₁ a).mp haP with ⟨i, hi0, ha0⟩
      have hi_deg : (P₁ i).natDegree = D + 1 := by
        have hle := hD₁ i
        by_contra hne
        exact haR (hLow_in_R₁ i (by omega) hi0 a ha0)
      rcases exists_gap_of_not_mem hR₁_pw haR with ⟨u, hu, hlo, hhi⟩
      have ha_open : a ∈ openI (intervalLo R₁ u) (intervalHi R₁ u) := by
        refine ⟨fun c hc => ?_, fun c hc => ?_⟩
        · simp only [intervalLo] at hc; split_ifs at hc with h1; injection hc with hc'; subst hc'; exact hlo h1.1
        · simp only [intervalHi] at hc; split_ifs at hc with h2; injection hc with hc'; subst hc'; exact hhi h2
      rcases (hTop_root_iff u hu i hi_deg).mp ⟨a, ha_open, ha0⟩ with ⟨b, hb_open, hb0⟩
      exact ⟨b, Or.inr ⟨u, hu, i, hi_deg, ha_open, ha0, hb_open, hb0⟩⟩
  have hMatch_total₂ : ∀ b ∈ S₂, ∃ a, MatchPair a b := by
    intro b hb
    by_cases hbR : b ∈ R₂
    · rcases List.mem_iff_getElem.mp hbR with ⟨u, hu, rfl⟩
      exact ⟨R₁[u]'(hR_len.symm ▸ hu), Or.inl ⟨u, hR_len.symm ▸ hu, rfl, rfl⟩⟩
    · have hbP : b ∈ rootFinset P₂ :=
        (Finset.mem_union.mp hb).resolve_left fun hQ => hbR (List.mem_toFinset.mp hQ)
      rcases (mem_rootFinset P₂ b).mp hbP with ⟨i, hi0, hb0⟩
      have hi_deg₂ : (P₂ i).natDegree = D + 1 := by
        have hle := hD₂ i
        by_contra hne
        exact hbR (hLow_in_R₂ i (by omega) hi0 b hb0)
      have hi_deg : (P₁ i).natDegree = D + 1 := (hP_deg i).2.1.trans hi_deg₂
      rcases exists_gap_of_not_mem hR₂_pw hbR with ⟨u, hu, hlo, hhi⟩
      have hb_open : b ∈ openI (intervalLo R₂ u) (intervalHi R₂ u) := by
        refine ⟨fun c hc => ?_, fun c hc => ?_⟩
        · simp only [intervalLo] at hc; split_ifs at hc with h1; injection hc with hc'; subst hc'; exact hlo h1.1
        · simp only [intervalHi] at hc; split_ifs at hc with h2; injection hc with hc'; subst hc'; exact hhi h2
      rcases (hTop_root_iff u (hR_len.symm ▸ hu) i hi_deg).mpr ⟨b, hb_open, hb0⟩ with ⟨a, ha_open, ha0⟩
      exact ⟨a, Or.inr ⟨u, hR_len.symm ▸ hu, i, hi_deg, ha_open, ha0, hb_open, hb0⟩⟩
  let φ : ℝ → ℝ := fun a => if h : a ∈ S₁ then Classical.choose (hMatch_total₁ a h) else 0
  have hφ_match : ∀ a ∈ S₁, MatchPair a (φ a) := fun a ha => by
    simp only [φ, ha, ↓reduceDIte]; exact Classical.choose_spec (hMatch_total₁ a ha)
  set U₁ := S₁.sort (· ≤ ·)
  set U₂ := S₂.sort (· ≤ ·)
  have hU₁_pw : U₁.Pairwise (· < ·) := finset_sort_pairwise_lt S₁
  have hU₂_pw : U₂.Pairwise (· < ·) := finset_sort_pairwise_lt S₂
  have hU₂_eq_map : U₂ = U₁.map φ := by
    refine list_eq_of_pairwise_lt_of_mem_iff hU₂_pw ?_ fun b => ?_
    · rw [List.pairwise_map]
      refine hU₁_pw.imp_of_mem fun {a₁ a₂} ha₁ ha₂ hlt => ?_
      exact (hMatch_order a₁ (φ a₁) a₂ (φ a₂)
        (hφ_match a₁ ((Finset.mem_sort (· ≤ ·)).mp ha₁))
        (hφ_match a₂ ((Finset.mem_sort (· ≤ ·)).mp ha₂))).1.mp hlt
    · rw [Finset.mem_sort, List.mem_map]
      constructor
      · intro hb
        rcases hMatch_total₂ b hb with ⟨a, hab⟩
        have haS : a ∈ S₁ := by
          rcases hab with ⟨u, hu, rfl, _⟩ | ⟨_, _, i, hi, _, h0₁, _, _⟩
          · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hu))
          · exact Finset.mem_union_right _ ((mem_rootFinset P₁ a).mpr ⟨i, by intro h; rw [h, Polynomial.natDegree_zero] at hi; omega, h0₁⟩)
        exact ⟨a, (Finset.mem_sort (· ≤ ·)).mpr haS,
          (hMatch_order a (φ a) a b (hφ_match a haS) hab).2.mp rfl⟩
      · rintro ⟨a, ha, rfl⟩
        rcases hφ_match a ((Finset.mem_sort (· ≤ ·)).mp ha) with ⟨u, hu, _, h2⟩ | ⟨_, _, i, hi, _, _, _, h0₂⟩
        · rw [h2]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem (hR_len ▸ hu)))
        · have hi2 : (P₂ i).natDegree = D + 1 := (hP_deg i).2.1 ▸ hi
          exact Finset.mem_union_right _ ((mem_rootFinset P₂ _).mpr ⟨i, by intro h; rw [h, Polynomial.natDegree_zero] at hi2; omega, h0₂⟩)
  have hSample_eq : (samplePoints U₁).map (signVec P₁) = (samplePoints U₂).map (signVec P₂) := by
    refine map_samplePoints_eq_of_length_eq hU₁_pw hU₂_pw (by rw [hU₂_eq_map, List.length_map])
      (signVec P₁) (signVec P₂) ?_ ?_
    · intro j hj
      have hget : U₂[j]'(by rw [hU₂_eq_map, List.length_map]; exact hj) = φ (U₁[j]'hj) := by simp [hU₂_eq_map]
      rw [hget]
      rcases hφ_match (U₁[j]'hj) ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))
        with ⟨u, hu, h1, h2⟩ | ⟨u, hu, i, hi, ha₁, h0₁, hb₁, h0b₁⟩
      · rw [h2, h1]; exact hP_at_R u hu
      · exact hP_at_top_root u hu i hi _ _ ha₁ h0₁ hb₁ h0b₁
    · intro j hj t₁ t₂ h1lo h1hi h2lo h2hi
      rcases gap_side_preservation hU₁_pw hU₂_pw hU₂_eq_map hj h1lo h1hi h2lo h2hi with ⟨hside, hne_U⟩
      have ht₁_not_R : t₁ ∉ R₁ := fun h =>
        hne_U t₁ ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ (List.mem_toFinset.mpr h))) rfl
      rcases exists_gap_of_not_mem hR₁_pw ht₁_not_R with ⟨u, hu, hu_lo, hu_hi⟩
      have ht₁_Iu : t₁ ∈ openI (intervalLo R₁ u) (intervalHi R₁ u) := by
        refine ⟨fun c hc => ?_, fun c hc => ?_⟩
        · simp only [intervalLo] at hc; split_ifs at hc with h1; injection hc with hc'; subst hc'; exact hu_lo h1.1
        · simp only [intervalHi] at hc; split_ifs at hc with h2; injection hc with hc'; subst hc'; exact hu_hi h2
      have hφ_R : ∀ (v : ℕ) (hv : v < R₁.length), φ (R₁[v]'hv) = R₂[v]'(hR_len ▸ hv) := fun v hv =>
        (hMatch_order _ _ _ _ (hφ_match _ (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hv))))
          (Or.inl ⟨v, hv, rfl, rfl⟩)).2.mp rfl
      have ht₂_Iu : t₂ ∈ openI (intervalLo R₂ u) (intervalHi R₂ u) := by
        refine ⟨fun c hc => ?_, fun c hc => ?_⟩
        · simp only [intervalLo] at hc; split_ifs at hc with h1; injection hc with hc'; subst hc'
          have hu1 : u - 1 < R₁.length := by omega
          have hmem : R₁[u - 1]'hu1 ∈ U₁ :=
            (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hu1)))
          rw [← hφ_R (u - 1) hu1]; exact (hside _ hmem).1.mp (hu_lo h1.1)
        · simp only [intervalHi] at hc; split_ifs at hc with h2; injection hc with hc'; subst hc'
          have hu_lt : u < R₁.length := hR_len.symm ▸ h2
          have hmem : R₁[u]'hu_lt ∈ U₁ :=
            (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hu_lt)))
          rw [← hφ_R u hu_lt]; exact (hside _ hmem).2.mp (hu_hi hu_lt)
      ext i; simp only [signVec]
      by_cases hi_top : (P₁ i).natDegree = D + 1
      · have hp1 : P₁ i ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hi_top; omega
        have hp2 : P₂ i ≠ 0 := (not_iff_not.mpr (hP_deg i).1).mp hp1
        rcases hP_top_deriv_sign u hu i hi_top with ⟨s', hs'_ne, hd1, hd2⟩
        by_cases hroot : ∃ r₁ ∈ openI (intervalLo R₁ u) (intervalHi R₁ u), (P₁ i).eval r₁ = 0
        · rcases hroot with ⟨r₁, hr₁, h0₁⟩
          rcases (hTop_root_iff u hu i hi_top).mp ⟨r₁, hr₁, h0₁⟩ with ⟨r₂, hr₂, h0₂⟩
          have hr₁S : r₁ ∈ S₁ := Finset.mem_union_right _ ((mem_rootFinset P₁ r₁).mpr ⟨i, hp1, h0₁⟩)
          have hr₁U : r₁ ∈ U₁ := (Finset.mem_sort (· ≤ ·)).mpr hr₁S
          have hφr : φ r₁ = r₂ := (hMatch_order r₁ (φ r₁) r₁ r₂ (hφ_match r₁ hr₁S)
            (Or.inr ⟨u, hu, i, hi_top, hr₁, h0₁, hr₂, h0₂⟩)).2.mp rfl
          have ht₁_ne : t₁ ≠ r₁ := hne_U r₁ hr₁U
          cases s' with
          | zero => exact absurd rfl hs'_ne
          | pos =>
            have hm1 := strictMonoOn_poly_of_deriv_pos (P₁ i) _ _ (fun t ht => signOf_eq_pos.mp (hd1 t ht))
            have hm2 := strictMonoOn_poly_of_deriv_pos (P₂ i) _ _ (fun t ht => signOf_eq_pos.mp (hd2 t ht))
            rcases lt_or_gt_of_ne ht₁_ne with hlt | hgt
            · have hlt₂ : t₂ < r₂ := hφr ▸ (hside r₁ hr₁U).2.mp hlt
              rw [signOf_eq_neg.mpr (h0₁ ▸ hm1 (openI_subset_closedI _ _ ht₁_Iu) (openI_subset_closedI _ _ hr₁) hlt),
                  signOf_eq_neg.mpr (h0₂ ▸ hm2 (openI_subset_closedI _ _ ht₂_Iu) (openI_subset_closedI _ _ hr₂) hlt₂)]
            · have hgt₂ : r₂ < t₂ := hφr ▸ (hside r₁ hr₁U).1.mp hgt
              rw [signOf_eq_pos.mpr (h0₁ ▸ hm1 (openI_subset_closedI _ _ hr₁) (openI_subset_closedI _ _ ht₁_Iu) hgt),
                  signOf_eq_pos.mpr (h0₂ ▸ hm2 (openI_subset_closedI _ _ hr₂) (openI_subset_closedI _ _ ht₂_Iu) hgt₂)]
          | neg =>
            have hm1 := strictAntiOn_poly_of_deriv_neg (P₁ i) _ _ (fun t ht => signOf_eq_neg.mp (hd1 t ht))
            have hm2 := strictAntiOn_poly_of_deriv_neg (P₂ i) _ _ (fun t ht => signOf_eq_neg.mp (hd2 t ht))
            rcases lt_or_gt_of_ne ht₁_ne with hlt | hgt
            · have hlt₂ : t₂ < r₂ := hφr ▸ (hside r₁ hr₁U).2.mp hlt
              rw [signOf_eq_pos.mpr (h0₁ ▸ hm1 (openI_subset_closedI _ _ ht₁_Iu) (openI_subset_closedI _ _ hr₁) hlt),
                  signOf_eq_pos.mpr (h0₂ ▸ hm2 (openI_subset_closedI _ _ ht₂_Iu) (openI_subset_closedI _ _ hr₂) hlt₂)]
            · have hgt₂ : r₂ < t₂ := hφr ▸ (hside r₁ hr₁U).1.mp hgt
              rw [signOf_eq_neg.mpr (h0₁ ▸ hm1 (openI_subset_closedI _ _ hr₁) (openI_subset_closedI _ _ ht₁_Iu) hgt),
                  signOf_eq_neg.mpr (h0₂ ▸ hm2 (openI_subset_closedI _ _ hr₂) (openI_subset_closedI _ _ ht₂_Iu) hgt₂)]
        · have hno₂ : ¬ ∃ r₂ ∈ openI (intervalLo R₂ u) (intervalHi R₂ u), (P₂ i).eval r₂ = 0 :=
            fun h => hroot ((hTop_root_iff u hu i hi_top).mpr h)
          rw [sign_on_openI_of_no_root (P₁ i) hp1 _ _ (validBounds_interval R₁ hR₁_pw u) s' hs'_ne hd1 hroot t₁ ht₁_Iu,
              sign_on_openI_of_no_root (P₂ i) hp2 _ _ (validBounds_interval R₂ hR₂_pw u) s' hs'_ne hd2 hno₂ t₂ ht₂_Iu,
              hBdy_left u hu i]
      · exact hLow_open u hu t₁ t₂ ht₁_Iu ht₂_Iu i (by have := hD₁ i; omega)
  have hsub₁ : ∀ r ∈ rootsList P₁, r ∈ U₁ := fun r hr =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ ((Finset.mem_sort (· ≤ ·)).mp hr))
  have hsub₂ : ∀ r ∈ rootsList P₂, r ∈ U₂ := fun r hr =>
    (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right _ ((Finset.mem_sort (· ≤ ·)).mp hr))
  rw [← collapseDup_map_samplePoints_eq_signTable P₁ U₁ hU₁_pw hsub₁,
      ← collapseDup_map_samplePoints_eq_signTable P₂ U₂ hU₂_pw hsub₂,
      hSample_eq]

/-- Core Cohen–Hörmander determinism theorem: equal sign tables on `Q₂` force equal sign tables on `P`. -/
theorem signTable_P_eq_of_signTable_Q2_eq {n D k : ℕ}
    (P : Fin k → Polynomial (MvPolynomial (Fin n) ℝ))
    (hD : ∀ i, (P i).natDegree ≤ D + 1)
    (x₁ x₂ : Fin n → ℝ)
    (e₂ : Q2Idx D k ≃ Fin (Fintype.card (Q2Idx D k)))
    (hQ2 : signTable (fun j => (buildQ2 (D := D) P (e₂.symm j)).map (MvPolynomial.eval x₁)) =
           signTable (fun j => (buildQ2 (D := D) P (e₂.symm j)).map (MvPolynomial.eval x₂))) :
    signTable (fun i => (P i).map (MvPolynomial.eval x₁)) =
    signTable (fun i => (P i).map (MvPolynomial.eval x₂)) := by
  classical
  let P₁ : Fin k → Polynomial ℝ := fun i => (P i).map (MvPolynomial.eval x₁)
  let P₂ : Fin k → Polynomial ℝ := fun i => (P i).map (MvPolynomial.eval x₂)
  let Q₁₁ : Q1Idx k → Polynomial ℝ := fun a => (buildQ1 (D := D) P a).map (MvPolynomial.eval x₁)
  let Q₁₂ : Q1Idx k → Polynomial ℝ := fun a => (buildQ1 (D := D) P a).map (MvPolynomial.eval x₂)
  let m := Fintype.card (Q2Idx D k)
  let Q₂₁ : Fin m → Polynomial ℝ := fun j => (buildQ2 (D := D) P (e₂.symm j)).map (MvPolynomial.eval x₁)
  let Q₂₂ : Fin m → Polynomial ℝ := fun j => (buildQ2 (D := D) P (e₂.symm j)).map (MvPolynomial.eval x₂)
  change signTable P₁ = signTable P₂
  change signTable Q₂₁ = signTable Q₂₂ at hQ2
  have hQ2_0 : signVec Q₂₁ ((samplePoints (rootsList Q₂₁))[0]'(by rw [samplePoints_length]; omega)) =
      signVec Q₂₂ ((samplePoints (rootsList Q₂₂))[0]'(by rw [samplePoints_length]; omega)) := by
    have h := congrArg (fun L => L[0]?) hQ2
    simp only [signTable, List.getElem?_map,
      List.getElem?_eq_getElem (show 0 < (samplePoints (rootsList Q₂₁)).length by rw [samplePoints_length]; omega),
      List.getElem?_eq_getElem (show 0 < (samplePoints (rootsList Q₂₂)).length by rw [samplePoints_length]; omega),
      Option.map_some, Option.some.injEq] at h
    exact h
  have hP_deg : ∀ i, (P₁ i = 0 ↔ P₂ i = 0) ∧ (P₁ i).natDegree = (P₂ i).natDegree ∧
      signOf (P₁ i).leadingCoeff = signOf (P₂ i).leadingCoeff := fun i =>
    poly_deg_eq_of_coeff_signs
      (le_trans Polynomial.natDegree_map_le (hD i))
      (le_trans Polynomial.natDegree_map_le (hD i))
      fun m₀ => by
        have h0 := congrFun hQ2_0 (e₂ (Sum.inr (Sum.inr (Sum.inl (i, m₀)))))
        simpa [signVec, Q₂₁, Q₂₂, P₁, P₂, buildQ2, Polynomial.map_C, Polynomial.eval_C,
          Polynomial.coeff_map] using h0
  have hQ1_deg : ∀ a, (Q₁₁ a = 0 ↔ Q₁₂ a = 0) ∧ (Q₁₁ a).natDegree = (Q₁₂ a).natDegree ∧
      signOf (Q₁₁ a).leadingCoeff = signOf (Q₁₂ a).leadingCoeff := fun a =>
    poly_deg_eq_of_coeff_signs
      (le_trans Polynomial.natDegree_map_le (natDegree_buildQ1_le P hD a))
      (le_trans Polynomial.natDegree_map_le (natDegree_buildQ1_le P hD a))
      fun m₀ => by
        have h0 := congrFun hQ2_0 (e₂ (Sum.inr (Sum.inl (a, m₀))))
        simpa [signVec, Q₂₁, Q₂₂, Q₁₁, Q₁₂, buildQ2, Polynomial.map_C, Polynomial.eval_C,
          Polynomial.coeff_map] using h0
  let e₁ := Fintype.equivFin (Q1Idx k)
  let Q₁₁F : Fin (Fintype.card (Q1Idx k)) → Polynomial ℝ := fun c => Q₁₁ (e₁.symm c)
  let Q₁₂F : Fin (Fintype.card (Q1Idx k)) → Polynomial ℝ := fun c => Q₁₂ (e₁.symm c)
  set R₁ := rootsList Q₁₁F
  set R₂ := rootsList Q₁₂F
  have hR₁_pw : R₁.Pairwise (· < ·) := rootsList_pairwise_lt Q₁₁F
  have hR₂_pw : R₂.Pairwise (· < ·) := rootsList_pairwise_lt Q₁₂F
  have mem_R₁ : ∀ r, r ∈ R₁ ↔ ∃ a : Q1Idx k, Q₁₁ a ≠ 0 ∧ (Q₁₁ a).eval r = 0 := by
    intro r; rw [mem_rootsList]
    exact ⟨fun ⟨c, h1, h2⟩ => ⟨e₁.symm c, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨e₁ a, by simpa [Q₁₁F] using h1, by simpa [Q₁₁F] using h2⟩⟩
  have mem_R₂ : ∀ r, r ∈ R₂ ↔ ∃ a : Q1Idx k, Q₁₂ a ≠ 0 ∧ (Q₁₂ a).eval r = 0 := by
    intro r; rw [mem_rootsList]
    exact ⟨fun ⟨c, h1, h2⟩ => ⟨e₁.symm c, h1, h2⟩, fun ⟨a, h1, h2⟩ => ⟨e₁ a, by simpa [Q₁₂F] using h1, by simpa [Q₁₂F] using h2⟩⟩
  let isQ1Root : (Fin m → Sign3) → Bool := fun v =>
    decide (∃ a : Q1Idx k, Q₁₁ a ≠ 0 ∧ v (e₂ (Sum.inl a)) = .zero)
  rcases extract_subroots_from_samplePoints
      (rootsList_pairwise_lt Q₂₁) (rootsList_pairwise_lt Q₂₂) hR₁_pw hR₂_pw
      (signVec Q₂₁) (signVec Q₂₂) isQ1Root hQ2
      (fun r hr => by
        rcases (mem_R₁ r).mp hr with ⟨a, ha0, har⟩
        exact (mem_rootsList Q₂₁ r).mpr ⟨e₂ (Sum.inl a), by simpa [Q₂₁, Q₁₁, buildQ2] using ha0,
          by simpa [Q₂₁, Q₁₁, buildQ2] using har⟩)
      (fun r hr => by
        rcases (mem_R₂ r).mp hr with ⟨a, ha0, har⟩
        exact (mem_rootsList Q₂₂ r).mpr ⟨e₂ (Sum.inl a), by simpa [Q₂₂, Q₁₂, buildQ2] using ha0,
          by simpa [Q₂₂, Q₁₂, buildQ2] using har⟩)
      (fun p hp => by
        simp only [isQ1Root, decide_eq_true_eq, mem_R₁, signVec, Q₂₁, Equiv.symm_apply_apply,
          buildQ2, signOf_eq_zero, Q₁₁])
      (fun p hp => by
        simp only [isQ1Root, decide_eq_true_eq, mem_R₂, signVec, Q₂₂, Equiv.symm_apply_apply,
          buildQ2, signOf_eq_zero, Q₁₂]
        exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, (not_iff_not.mpr (hQ1_deg a).1).mp h1, h2⟩,
               fun ⟨a, h1, h2⟩ => ⟨a, (not_iff_not.mpr (hQ1_deg a).1).mpr h1, h2⟩⟩)
    with ⟨hR_len, hQ2_at_R, hQ2_open⟩
  have hQ1_on_open : ∀ (u : ℕ) (hu : u ≤ R₁.length) (t₁ t₂ : ℝ),
      t₁ ∈ openI (intervalLo R₁ u) (intervalHi R₁ u) →
      t₂ ∈ openI (intervalLo R₂ u) (intervalHi R₂ u) →
      ∀ a : Q1Idx k, signOf ((Q₁₁ a).eval t₁) = signOf ((Q₁₂ a).eval t₂) := by
    intro u hu t₁ t₂ ht₁ ht₂ a
    rcases hQ2_open u hu with ⟨s₁, hs₁, s₂, hs₂, hmid⟩
    have heq₁ := congrFun (signVec_eq_of_no_roots Q₁₁F (no_roots_in_openI hR₁_pw hu ht₁ hs₁)) (e₁ a)
    have heq₂ := congrFun (signVec_eq_of_no_roots Q₁₂F (no_roots_in_openI hR₂_pw (hR_len ▸ hu) ht₂ hs₂)) (e₁ a)
    have hm := congrFun hmid (e₂ (Sum.inl a))
    simp only [signVec, Q₁₁F, Q₁₂F, Q₂₁, Q₂₂, buildQ2, Equiv.symm_apply_apply] at heq₁ heq₂ hm
    exact heq₁.trans (hm.trans heq₂.symm)
  refine signTable_eq_of_abstract_Q1_match (D := D) P₁ P₂ R₁ R₂
    (fun i => le_trans Polynomial.natDegree_map_le (hD i))
    (fun i => le_trans Polynomial.natDegree_map_le (hD i))
    hP_deg hR₁_pw hR₂_pw hR_len ?_ ?_ ?_ ?_ ?_ ?_
  · -- hP_at_R:
    intro u hu
    rcases (mem_R₁ _).mp (List.getElem_mem hu) with ⟨a, ha0, har1⟩
    have ha0₂ : Q₁₂ a ≠ 0 := (not_iff_not.mpr (hQ1_deg a).1).mp ha0
    have hQ2_u := hQ2_at_R u hu
    have har2 : (Q₁₂ a).eval (R₂[u]'(hR_len ▸ hu)) = 0 := by
      have h := congrFun hQ2_u (e₂ (Sum.inl a))
      have hz1 : signOf ((Q₁₁ a).eval (R₁[u]'hu)) = .zero := signOf_eq_zero.mpr har1
      simpa [signVec, Q₂₁, Q₂₂, Q₁₁, Q₁₂, buildQ2, hz1, signOf_eq_zero] using h.symm
    have hda_pos : 1 ≤ (Q₁₁ a).natDegree := by
      by_contra h0; push Not at h0
      have hd0 : (Q₁₁ a).natDegree = 0 := by omega
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hcoeff : (Q₁₁ a).coeff 0 ≠ 0 := fun hc => ha0 (by rw [hC, hc, map_zero])
      rw [hC, Polynomial.eval_C] at har1
      exact hcoeff har1
    have hda_le : (Q₁₁ a).natDegree ≤ D := le_trans Polynomial.natDegree_map_le (natDegree_buildQ1_le P hD a)
    let dFin : Fin D := ⟨(Q₁₁ a).natDegree - 1, by omega⟩
    have hdFin : dFin.val + 1 = (Q₁₁ a).natDegree := by dsimp [dFin]; omega
    have hda2 : (Q₁₂ a).natDegree = dFin.val + 1 := by rw [hdFin, (hQ1_deg a).2.1]
    have hlead1 : MvPolynomial.eval x₁ ((buildQ1 (D := D) P a).coeff (dFin.val + 1)) ≠ 0 := by
      rw [← Polynomial.coeff_map, hdFin]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
    have hlead2 : MvPolynomial.eval x₂ ((buildQ1 (D := D) P a).coeff (dFin.val + 1)) ≠ 0 := by
      rw [← Polynomial.coeff_map, ← hda2]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0₂
    ext i; simp only [signVec]
    rw [sign_eval_evenPremD (P i) (buildQ1 (D := D) P a) x₁ (R₁[u]'hu) (by rw [hdFin]) hlead1 har1,
        sign_eval_evenPremD (P i) (buildQ1 (D := D) P a) x₂ (R₂[u]'(hR_len ▸ hu)) (by rw [hda2]) hlead2 har2]
    have h := congrFun hQ2_u (e₂ (Sum.inr (Sum.inr (Sum.inr (i, a, dFin)))))
    simpa [signVec, Q₂₁, Q₂₂, buildQ2] using h
  · -- hLow_in_R₁:
    intro i hle hp0 r hr0
    have heq : Q₁₁ (Sum.inl i) = P₁ i := by
      dsimp only [Q₁₁, buildQ1, P₁]; rw [map_truncPoly, truncPoly_eq_of_natDegree_le hle]
    exact (mem_R₁ r).mpr ⟨Sum.inl i, heq.symm ▸ hp0, heq.symm ▸ hr0⟩
  · -- hLow_in_R₂:
    intro i hle hp0 r hr0
    have heq : Q₁₂ (Sum.inl i) = P₂ i := by
      dsimp only [Q₁₂, buildQ1, P₂]; rw [map_truncPoly, truncPoly_eq_of_natDegree_le hle]
    exact (mem_R₂ r).mpr ⟨Sum.inl i, heq.symm ▸ hp0, heq.symm ▸ hr0⟩
  · -- hLow_open:
    intro u hu t₁ t₂ ht₁ ht₂ i hle1
    have hle2 : (P₂ i).natDegree ≤ D := (hP_deg i).2.1 ▸ hle1
    have heq1 : Q₁₁ (Sum.inl i) = P₁ i := by dsimp only [Q₁₁, buildQ1, P₁]; rw [map_truncPoly, truncPoly_eq_of_natDegree_le hle1]
    have heq2 : Q₁₂ (Sum.inl i) = P₂ i := by dsimp only [Q₁₂, buildQ1, P₂]; rw [map_truncPoly, truncPoly_eq_of_natDegree_le hle2]
    simpa [heq1, heq2] using hQ1_on_open u hu t₁ t₂ ht₁ ht₂ (Sum.inl i)
  · -- hP_top_deriv_sign:
    intro u hu i hi
    have hd1_ne : (P₁ i).derivative ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : Polynomial ℝ => q.coeff D) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
      have hne : (D + 1 : ℝ) ≠ 0 := by positivity
      have hlc : (P₁ i).coeff (D + 1) ≠ 0 := by
        rw [← hi]; exact Polynomial.leadingCoeff_ne_zero.mpr (by intro h; rw [h, Polynomial.natDegree_zero] at hi; omega)
      exact mul_ne_zero hlc hne hc
    rcases openI_nonempty hR₁_pw u with ⟨t₁₀, ht₁₀⟩
    rcases openI_nonempty hR₂_pw u with ⟨t₂₀, ht₂₀⟩
    refine ⟨signOf ((P₁ i).derivative.eval t₁₀), ?_, ?_, ?_⟩
    · intro hz
      have hr0 : (Q₁₁ (Sum.inr (Sum.inl i))).eval t₁₀ = 0 := by
        simpa [Q₁₁, buildQ1, P₁, Polynomial.derivative_map] using signOf_eq_zero.mp hz
      have hqne : Q₁₁ (Sum.inr (Sum.inl i)) ≠ 0 := by
        simpa [Q₁₁, buildQ1, P₁, Polynomial.derivative_map] using hd1_ne
      exact no_roots_in_openI hR₁_pw hu ht₁₀ ht₁₀ t₁₀
        ((mem_R₁ t₁₀).mpr ⟨Sum.inr (Sum.inl i), hqne, hr0⟩) (by simp)
    · intro t₁ ht₁
      have h1 := hQ1_on_open u hu t₁ t₂₀ ht₁ ht₂₀ (Sum.inr (Sum.inl i))
      have h2 := hQ1_on_open u hu t₁₀ t₂₀ ht₁₀ ht₂₀ (Sum.inr (Sum.inl i))
      simpa [Q₁₁, buildQ1, P₁, Polynomial.derivative_map] using h1.trans h2.symm
    · intro t₂ ht₂
      have h1 := hQ1_on_open u hu t₁₀ t₂ ht₁₀ ht₂ (Sum.inr (Sum.inl i))
      simpa [Q₁₁, Q₁₂, buildQ1, P₁, P₂, Polynomial.derivative_map] using h1.symm
  · -- hP_at_top_root:
    intro u hu i hi r₁ r₂ hr₁ h0₁ hr₂ h0₂
    have hi2 : (P₂ i).natDegree = D + 1 := (hP_deg i).2.1 ▸ hi
    have hp1 : P₁ i ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hi; omega
    have hp2 : P₂ i ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hi2; omega
    have hlead1 : MvPolynomial.eval x₁ ((P i).coeff (D + 1)) ≠ 0 := by
      rw [← Polynomial.coeff_map]; change (P₁ i).coeff (D + 1) ≠ 0; rw [← hi]; exact Polynomial.leadingCoeff_ne_zero.mpr hp1
    have hlead2 : MvPolynomial.eval x₂ ((P i).coeff (D + 1)) ≠ 0 := by
      rw [← Polynomial.coeff_map]; change (P₂ i).coeff (D + 1) ≠ 0; rw [← hi2]; exact Polynomial.leadingCoeff_ne_zero.mpr hp2
    ext j; simp only [signVec]
    rw [sign_eval_evenPremD (P j) (P i) x₁ r₁ (by rw [hi]) hlead1 h0₁,
        sign_eval_evenPremD (P j) (P i) x₂ r₂ (by rw [hi2]) hlead2 h0₂]
    exact hQ1_on_open u hu r₁ r₂ hr₁ hr₂ (Sum.inr (Sum.inr (i, j)))

/-! ## 6. Semialgebraicity of Sign Tables and Tarski–Seidenberg Projection -/

/-- Bounded-length sign table representation for finite enumeration. -/
def listOfVec {α : Type*} {M : ℕ} (v : Σ l : Fin (M + 1), Fin l.val → α) : List α :=
  List.ofFn v.2

lemma exists_vec_of_length_le {α : Type*} {M : ℕ} (L : List α) (hL : L.length ≤ M) :
    ∃ v : Σ l : Fin (M + 1), Fin l.val → α, listOfVec v = L := by
  refine ⟨⟨⟨L.length, Nat.lt_succ_of_le hL⟩, fun i => L[i.val]'i.isLt⟩, ?_⟩
  simp [listOfVec]

/-- Main induction theorem: for any degree bound `D`, family `P : Fin k → (MvPolynomial (Fin n) ℝ)[X]`
of degree `≤ D`, and target sign table `T`, the locus `{x | signTable P_x = T}` is semialgebraic. -/
theorem isSemialgebraic_signTable (n D : ℕ) :
    ∀ (k : ℕ) (P : Fin k → Polynomial (MvPolynomial (Fin n) ℝ)),
      (∀ i, (P i).natDegree ≤ D) →
      ∀ T : List (Fin k → Sign3),
        IsSemialgebraic { x : Fin n → ℝ |
          signTable (fun i => (P i).map (MvPolynomial.eval x)) = T } := by
  classical
  induction D with
  | zero =>
    intro k P hD T
    -- Every `(P i)_x` is a constant polynomial, so `rootsList = []` and `signTable = [fun i => signOf (eval x ((P i).coeff 0))]`.
    have hST : ∀ x : Fin n → ℝ,
        signTable (fun i => (P i).map (MvPolynomial.eval x)) =
          [fun i => signOf (MvPolynomial.eval x ((P i).coeff 0))] := by
      intro x
      have hroots : rootsList (fun i => (P i).map (MvPolynomial.eval x)) = [] := by
        have hlen := rootsList_length_le (fun i => (P i).map (MvPolynomial.eval x))
        have hsum : ∑ i : Fin k, ((P i).map (MvPolynomial.eval x)).natDegree = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          exact Nat.eq_zero_of_le_zero (le_trans Polynomial.natDegree_map_le (hD i))
        rw [hsum] at hlen
        exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rw [signTable, hroots]
      simp only [samplePoints, List.map_cons, List.map_nil]
      congr 1; ext i
      dsimp only [signVec]
      have hdeg0 : ((P i).map (MvPolynomial.eval x)).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (le_trans Polynomial.natDegree_map_le (hD i))
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      conv_lhs => rw [hC]
      simp [Polynomial.coeff_map]
    cases T with
    | nil =>
      have : { x : Fin n → ℝ | signTable (fun i => (P i).map (MvPolynomial.eval x)) = [] } = ∅ := by
        ext x; simp [hST x]
      rw [this]; exact isSemialgebraic_empty n
    | cons τ rest =>
      cases rest with
      | nil =>
        have heq : { x : Fin n → ℝ | signTable (fun i => (P i).map (MvPolynomial.eval x)) = [τ] } =
            ⋂ i ∈ (Finset.univ : Finset (Fin k)),
              { x : Fin n → ℝ | signOf (MvPolynomial.eval x ((P i).coeff 0)) = τ i } := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_imp_iff, hST x,
            List.cons.injEq, and_true, funext_iff]
        rw [heq]
        exact isSemialgebraic_biInter Finset.univ _ fun i _ =>
          isSemialgebraic_signAtom ((P i).coeff 0) (τ i)
      | cons τ₂ rest' =>
        have : { x : Fin n → ℝ | signTable (fun i => (P i).map (MvPolynomial.eval x)) = τ :: τ₂ :: rest' } = ∅ := by
          ext x; simp [hST x]
        rw [this]; exact isSemialgebraic_empty n
  | succ D ih =>
    intro k P hD T
    let e₂ := Fintype.equivFin (Q2Idx D k)
    let m := Fintype.card (Q2Idx D k)
    let Q₂ : Fin m → Polynomial (MvPolynomial (Fin n) ℝ) := fun j => buildQ2 (D := D) P (e₂.symm j)
    have hQ₂_deg : ∀ j, (Q₂ j).natDegree ≤ D := fun j => natDegree_buildQ2_le P hD (e₂.symm j)
    let M := 2 * (m * D) + 1
    let Valid : Finset (Σ l : Fin (M + 1), Fin l.val → (Fin m → Sign3)) :=
      Finset.univ.filter fun v =>
        ∃ x : Fin n → ℝ,
          signTable (fun j => (Q₂ j).map (MvPolynomial.eval x)) = listOfVec v ∧
          signTable (fun i => (P i).map (MvPolynomial.eval x)) = T
    have heq : { x : Fin n → ℝ | signTable (fun i => (P i).map (MvPolynomial.eval x)) = T } =
        ⋃ v ∈ Valid, { x : Fin n → ℝ |
          signTable (fun j => (Q₂ j).map (MvPolynomial.eval x)) = listOfVec v } := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Valid, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hT
        have hlen : (signTable (fun j => (Q₂ j).map (MvPolynomial.eval x))).length ≤ M :=
          signTable_length_le _ fun j => le_trans Polynomial.natDegree_map_le (hQ₂_deg j)
        rcases exists_vec_of_length_le _ hlen with ⟨v, hv⟩
        exact ⟨v, ⟨x, hv.symm, hT⟩, hv.symm⟩
      · rintro ⟨v, ⟨x₀, hx₀Q, hx₀P⟩, hxQ⟩
        have hEqQ : signTable (fun j => (Q₂ j).map (MvPolynomial.eval x)) =
            signTable (fun j => (Q₂ j).map (MvPolynomial.eval x₀)) := hxQ.trans hx₀Q.symm
        exact (signTable_P_eq_of_signTable_Q2_eq P hD x x₀ e₂ hEqQ).trans hx₀P
    rw [heq]
    exact isSemialgebraic_biUnion Valid _ fun v _ => ih m Q₂ hQ₂_deg (listOfVec v)

/-- Projection of a basic semialgebraic set in `ℝ^{n+1}` to `ℝ^n` is semialgebraic. -/
lemma isSemialgebraic_proj_basic (n : ℕ) (S : Set (Fin (n + 1) → ℝ))
    (hS : IsBasicSemialgebraic S) :
    IsSemialgebraic { x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S } := by
  classical
  rcases hS with ⟨eqs, pos, rfl⟩
  let eEq := eqs.equivFin
  let ePos := pos.equivFin
  let k₁ := eqs.card
  let k₂ := pos.card
  let k := k₁ + k₂
  let eSum := (finSumFinEquiv (m := k₁) (n := k₂)).symm
  let P : Fin k → Polynomial (MvPolynomial (Fin n) ℝ) := fun i =>
    match eSum i with
    | Sum.inl a => mvToPolyLast n (eEq.symm a).val
    | Sum.inr b => mvToPolyLast n (ePos.symm b).val
  let target : Fin k → Sign3 := fun i =>
    match eSum i with
    | Sum.inl _ => .zero
    | Sum.inr _ => .pos
  let D : ℕ := Finset.univ.sup fun i : Fin k => (P i).natDegree
  have hD : ∀ i, (P i).natDegree ≤ D := fun i =>
    Finset.le_sup (f := fun j : Fin k => (P j).natDegree) (Finset.mem_univ i)
  have hmem_iff : ∀ x t,
      Fin.snoc x t ∈ { y : Fin (n + 1) → ℝ |
        (∀ p ∈ eqs, MvPolynomial.eval y p = 0) ∧ (∀ q ∈ pos, 0 < MvPolynomial.eval y q) } ↔
      signVec (fun i => (P i).map (MvPolynomial.eval x)) t = target := by
    intro x t
    simp only [Set.mem_ofPred_eq, funext_iff, signVec]
    constructor
    · rintro ⟨heq, hpos⟩ i
      dsimp only [P, target]
      cases h : eSum i with
      | inl a =>
        simp only [eval_mvToPolyLast]
        exact signOf_eq_zero.mpr (heq _ (eEq.symm a).property)
      | inr b =>
        simp only [eval_mvToPolyLast]
        exact signOf_eq_pos.mpr (hpos _ (ePos.symm b).property)
    · intro hsig
      constructor
      · intro p hp
        have hi := hsig (finSumFinEquiv (Sum.inl (eEq ⟨p, hp⟩)))
        simpa [P, target, eSum, eval_mvToPolyLast, signOf_eq_zero] using hi
      · intro q hq
        have hi := hsig (finSumFinEquiv (Sum.inr (ePos ⟨q, hq⟩)))
        simpa [P, target, eSum, eval_mvToPolyLast, signOf_eq_pos] using hi
  let M := 2 * (k * D) + 1
  let Good : Finset (Σ l : Fin (M + 1), Fin l.val → (Fin k → Sign3)) :=
    Finset.univ.filter fun v => target ∈ listOfVec v
  have heq_set : { x : Fin n → ℝ | ∃ t : ℝ,
      Fin.snoc x t ∈ { y : Fin (n + 1) → ℝ |
        (∀ p ∈ eqs, MvPolynomial.eval y p = 0) ∧ (∀ q ∈ pos, 0 < MvPolynomial.eval y q) } } =
      ⋃ v ∈ Good, { x : Fin n → ℝ |
        signTable (fun i => (P i).map (MvPolynomial.eval x)) = listOfVec v } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Good, Finset.mem_filter, Finset.mem_univ, true_and,
      hmem_iff, ← mem_signTable_iff]
    constructor
    · intro hmem
      have hlen : (signTable (fun i => (P i).map (MvPolynomial.eval x))).length ≤ M :=
        signTable_length_le _ fun i => le_trans Polynomial.natDegree_map_le (hD i)
      rcases exists_vec_of_length_le _ hlen with ⟨v, hv⟩
      exact ⟨v, hv.symm ▸ hmem, hv.symm⟩
    · rintro ⟨v, hv_mem, hv_eq⟩
      rwa [hv_eq]
  rw [heq_set]
  exact isSemialgebraic_biUnion Good _ fun v _ => isSemialgebraic_signTable n D k P hD (listOfVec v)

/-- Theorem 3.1(a), proof step (Tarski–Seidenberg projection):
the projection of any semialgebraic subset of `ℝ^{n+1}` to `ℝ^n` is semialgebraic. -/
theorem step_tarski_seidenberg_proj_proved (n : ℕ) (S : Set (Fin (n + 1) → ℝ))
    (hS : IsSemialgebraic S) :
    IsSemialgebraic { x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S } := by
  rcases hS with ⟨k, B, hB, rfl⟩
  have heq : { x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ ⋃ i : Fin k, B i } =
      ⋃ i ∈ (Finset.univ : Finset (Fin k)), { x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ B i } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    exact ⟨fun ⟨t, i, hi⟩ => ⟨i, t, hi⟩, fun ⟨i, t, hi⟩ => ⟨t, i, hi⟩⟩
  rw [heq]
  exact isSemialgebraic_biUnion Finset.univ _ fun i _ =>
    isSemialgebraic_proj_basic n (B i) (hB i)

end ConicMIP.Proofs
