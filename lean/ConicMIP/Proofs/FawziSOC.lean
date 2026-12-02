-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Compactness.Compact
public import ConicMIP.Defs.Cones
public import ConicMIP.Defs.Geometry
public import ConicMIP.Defs.SOCRank
public import ConicMIP.Proofs.HierarchyBasics

set_option backward.proofsInPublic true
@[expose] public section

/-!
# `S₃ ∉ MIP-SOCP_{B=∞}`: Tower Reduction, Facial Duality, and Fawzi's Theorem

Proves all five claims for the `MIP-SOCP ⊂neq MIP-PSD` separation in Theorem 3.1(a)
from Lean's three standard axioms alone (including a complete self-contained proof of
Fawzi's theorem `rank_SOC(A_n) → ∞`).
-/

noncomputable section

namespace ConicMIP.Proofs

open ConicMIP

/-! ## 1. Tower-of-Variables Reduction (`L_{m+1} → L₃^{m+1}`) -/

/-- Stronger linear version of Ben-Tal & Nemirovski's tower-of-variables reduction:
for every `m`, there is a linear map `L` into `L₃^{m+1}` such that:
(a) `∀ j, L (p, w) j ∈ L₃ → p ∈ L_{m+1}` (unconditionally), and
(b) `p ∈ L_{m+1} → ∃ w, (∀ j, |w j| ≤ p.1) ∧ ∀ j, L (p, w) j ∈ L₃`. -/
lemma lorentz_tower_linear (m : ℕ) :
    ∃ (L : ((ℝ × (Fin m → ℝ)) × (Fin (m + 1) → ℝ)) →ₗ[ℝ]
             (Fin (m + 1) → ℝ × (Fin 2 → ℝ))),
      (∀ p w, (∀ j, L (p, w) j ∈ LorentzCone 2) → p ∈ LorentzCone m) ∧
      (∀ p, p ∈ LorentzCone m →
        ∃ w : Fin (m + 1) → ℝ, (∀ j, |w j| ≤ p.1) ∧ ∀ j, L (p, w) j ∈ LorentzCone 2) := by
  induction m with
  | zero =>
    let L : ((ℝ × (Fin 0 → ℝ)) × (Fin 1 → ℝ)) →ₗ[ℝ] (Fin 1 → ℝ × (Fin 2 → ℝ)) :=
      { toFun := fun pw _ => (pw.1.1, ![0, 0])
        map_add' := fun a b => by
          funext _; refine Prod.ext rfl (funext fun k => by fin_cases k <;> simp)
        map_smul' := fun c a => by
          funext _; refine Prod.ext rfl (funext fun k => by fin_cases k <;> simp) }
    refine ⟨L, ?_, ?_⟩
    · intro p w h
      have h0 := h 0
      simp only [LorentzCone, Set.mem_setOf_eq, L, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero] at h0
      simp [LorentzCone, h0]
    · intro p hp
      have hp0 : 0 ≤ p.1 := by simpa [LorentzCone] using hp
      refine ⟨fun _ => 0, fun _ => by simpa using hp0, fun _ => ?_⟩
      simp [LorentzCone, L, hp0]
  | succ m ih =>
    rcases ih with ⟨L', hrev', hfwd'⟩
    let L : ((ℝ × (Fin (m + 1) → ℝ)) × (Fin (m + 2) → ℝ)) →ₗ[ℝ]
              (Fin (m + 2) → ℝ × (Fin 2 → ℝ)) :=
      { toFun := fun pw =>
          Fin.snoc
            (L' ((pw.2 (Fin.last (m + 1)), Fin.init pw.1.2), Fin.init pw.2))
            (pw.1.1, ![pw.2 (Fin.last (m + 1)), pw.1.2 (Fin.last m)])
        map_add' := fun a b => by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.snoc_last, Pi.add_apply, Prod.fst_add, Prod.snd_add]
            refine Prod.ext rfl (funext fun k => by fin_cases k <;> simp)
          · intro i
            simp only [Fin.snoc_castSucc, Pi.add_apply, Prod.fst_add, Prod.snd_add]
            have hadd : ((a.2 (Fin.last (m + 1)) + b.2 (Fin.last (m + 1)),
                  Fin.init (a.1.2 + b.1.2)), Fin.init (a.2 + b.2)) =
                ((a.2 (Fin.last (m + 1)), Fin.init a.1.2), Fin.init a.2) +
                ((b.2 (Fin.last (m + 1)), Fin.init b.1.2), Fin.init b.2) := by
              ext <;> simp [Fin.init]
            rw [hadd, map_add, Pi.add_apply]
        map_smul' := fun c a => by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.snoc_last, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul, RingHom.id_apply]
            refine Prod.ext rfl (funext fun k => by fin_cases k <;> simp)
          · intro i
            simp only [Fin.snoc_castSucc, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul, RingHom.id_apply]
            have hsmul : ((c * a.2 (Fin.last (m + 1)), Fin.init (c • a.1.2)),
                  Fin.init (c • a.2)) =
                c • ((a.2 (Fin.last (m + 1)), Fin.init a.1.2), Fin.init a.2) := by
              ext <;> simp [Fin.init]
            rw [hsmul, map_smul, Pi.smul_apply] }
    refine ⟨L, ?_, ?_⟩
    · intro p w h
      have hinit : ∀ i : Fin (m + 1),
          L' ((w (Fin.last (m + 1)), Fin.init p.2), Fin.init w) i ∈ LorentzCone 2 := by
        intro i
        have hi := h i.castSucc
        simpa [L, Fin.snoc_castSucc] using hi
      have hprev : (w (Fin.last (m + 1)), Fin.init p.2) ∈ LorentzCone m := hrev' _ _ hinit
      have hlast : (p.1, ![w (Fin.last (m + 1)), p.2 (Fin.last m)]) ∈ LorentzCone 2 := by
        have hl := h (Fin.last (m + 1))
        simpa [L, Fin.snoc_last] using hl
      rw [LorentzCone, Set.mem_setOf_eq] at hprev hlast ⊢
      have hp0 : 0 ≤ p.1 := le_trans (Real.sqrt_nonneg _) hlast
      have hsq1 : ∑ i : Fin m, (Fin.init p.2 i) ^ 2 ≤ (w (Fin.last (m + 1))) ^ 2 := by
        have := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (Fin.init p.2 i))
        nlinarith [Real.sqrt_nonneg (∑ i : Fin m, (Fin.init p.2 i) ^ 2)]
      have hsq2 : (w (Fin.last (m + 1))) ^ 2 + (p.2 (Fin.last m)) ^ 2 ≤ p.1 ^ 2 := by
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hlast
        have hnn : 0 ≤ (w (Fin.last (m + 1))) ^ 2 + (p.2 (Fin.last m)) ^ 2 := by positivity
        have := Real.sq_sqrt hnn
        nlinarith [Real.sqrt_nonneg ((w (Fin.last (m + 1))) ^ 2 + (p.2 (Fin.last m)) ^ 2)]
      rw [Real.sqrt_le_iff]
      refine ⟨hp0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin m, (Fin.init p.2 i) ^ 2) + (p.2 (Fin.last m)) ^ 2 ≤ p.1 ^ 2
      linarith
    · intro p hp
      rw [LorentzCone, Set.mem_setOf_eq] at hp
      have hp0 : 0 ≤ p.1 := le_trans (Real.sqrt_nonneg _) hp
      let s₀ : ℝ := Real.sqrt (∑ i : Fin m, (Fin.init p.2 i) ^ 2)
      have hs₀_nn : 0 ≤ s₀ := Real.sqrt_nonneg _
      have hs₀_le : s₀ ≤ p.1 := by
        refine le_trans (Real.sqrt_le_sqrt ?_) hp
        rw [Fin.sum_univ_castSucc]
        have : 0 ≤ (p.2 (Fin.last m)) ^ 2 := sq_nonneg _
        change (∑ i : Fin m, (Fin.init p.2 i) ^ 2) ≤
          (∑ i : Fin m, (Fin.init p.2 i) ^ 2) + (p.2 (Fin.last m)) ^ 2
        linarith
      have hprev_mem : (s₀, Fin.init p.2) ∈ LorentzCone m := by simp [LorentzCone, s₀]
      rcases hfwd' (s₀, Fin.init p.2) hprev_mem with ⟨w_init, hw_bd, hw_cone⟩
      refine ⟨Fin.snoc w_init s₀, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [Fin.snoc_last, abs_of_nonneg hs₀_nn]; exact hs₀_le
        · intro i
          simp only [Fin.snoc_castSucc]
          exact le_trans (hw_bd i) hs₀_le
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, LorentzCone,
            Set.mem_setOf_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsq : s₀ ^ 2 = ∑ i : Fin m, (Fin.init p.2 i) ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
          rw [hsq]
          have hsum : (∑ i : Fin m, (Fin.init p.2 i) ^ 2) + (p.2 (Fin.last m)) ^ 2 =
              ∑ i : Fin (m + 1), (p.2 i) ^ 2 := by
            rw [Fin.sum_univ_castSucc]; rfl
          rw [hsum]
          exact hp
        · intro i
          have hinit_eq : Fin.init (Fin.snoc w_init s₀ : Fin (m + 2) → ℝ) = w_init := by
            funext k; simp [Fin.init]
          have hlast_eq : (Fin.snoc w_init s₀ : Fin (m + 2) → ℝ) (Fin.last (m + 1)) = s₀ := by
            simp
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, hinit_eq, hlast_eq]
          exact hw_cone i

theorem step_lorentz_tower_reduction_proved (m : ℕ) :
    ∃ (s : ℕ), s ≤ m + 1 ∧
      ∃ (L : AffineMap ℝ ((ℝ × (Fin m → ℝ)) × (Fin s → ℝ)) (Fin s → ℝ × (Fin 2 → ℝ))),
        ∀ p : ℝ × (Fin m → ℝ),
          p ∈ LorentzCone m ↔
            ∃ w : Fin s → ℝ, (∀ j, |w j| ≤ p.1) ∧ ∀ j, L (p, w) j ∈ LorentzCone 2 := by
  rcases lorentz_tower_linear m with ⟨L, hrev, hfwd⟩
  refine ⟨m + 1, le_rfl, L.toAffineMap, fun p => ⟨hfwd p, ?_⟩⟩
  rintro ⟨w, _, hw⟩
  exact hrev p w hw

/-! ## 2. Moment-Curve Scaling Matrix `T(a, h)` -/

/-- Explicit inverse of `momentScaleMatrix a h` for `h ≠ 0`. -/
def momentScaleInv (a h : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![-a / h, 1 / h, 0], ![a ^ 2 / h ^ 2, -2 * a / h ^ 2, 1 / h ^ 2]]

lemma momentScaleMatrix_mul_inv (a h : ℝ) (hh : h ≠ 0) :
    momentScaleMatrix a h * momentScaleInv a h = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [momentScaleMatrix, momentScaleInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hh] <;> ring

lemma momentScaleMatrix_det (a h : ℝ) :
    (momentScaleMatrix a h).det = h ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [momentScaleMatrix]
  ring

lemma momentScaleMatrix_inv_eq (a h : ℝ) (hh : h ≠ 0) :
    (momentScaleMatrix a h)⁻¹ = momentScaleInv a h := by
  have hdet : IsUnit (momentScaleMatrix a h).det := by
    rw [momentScaleMatrix_det]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hh)
  exact Matrix.inv_eq_right_inv (momentScaleMatrix_mul_inv a h hh)

lemma frobInner_momentMat (W : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    frobInner W (Matrix.of fun i j => v i * v j) = dotProduct (star v) (W.mulVec v) := by
  simp only [frobInner, dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three,
    Matrix.of_apply]
  ring

theorem step_moment_curve_scaling_proved (a h : ℝ) (hh : 0 < h) (s : ℝ)
    (W : Matrix (Fin 3) (Fin 3) ℝ) (hW : W.PosSemidef) :
    IsUnit (momentScaleMatrix a h).det ∧
    (momentScaleMatrix a h).mulVec (momentVec s) = momentVec (a + s * h) ∧
    let Tinv := (momentScaleMatrix a h)⁻¹
    let Wtilde := Tinv.transpose * W * Tinv
    Wtilde.PosSemidef ∧
    frobInner Wtilde (momentCurvePoint (a + s * h)) =
      frobInner W (momentMat s) / (1 + (a + s * h) ^ 2 + (a + s * h) ^ 4) := by
  have hhne : h ≠ 0 := ne_of_gt hh
  have hdet : IsUnit (momentScaleMatrix a h).det := by
    rw [momentScaleMatrix_det]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 3 hhne)
  have hmulVec : (momentScaleMatrix a h).mulVec (momentVec s) = momentVec (a + s * h) := by
    ext i
    fin_cases i <;>
      simp [momentScaleMatrix, momentVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      ring
  have hTinv : (momentScaleMatrix a h)⁻¹ = momentScaleInv a h := momentScaleMatrix_inv_eq a h hhne
  have hTinv_vec : (momentScaleMatrix a h)⁻¹.mulVec (momentVec (a + s * h)) = momentVec s := by
    rw [hTinv]
    ext i
    fin_cases i <;>
      simp [momentScaleInv, momentVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      field_simp [hhne] <;> ring
  refine ⟨hdet, hmulVec, ?_, ?_⟩
  · -- Wtilde.PosSemidef
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hW ⊢
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      have hsym := hW.1
      simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.transpose_apply,
        star_trivial]
      have hWsym : ∀ x y : Fin 3, W y x = W x y := fun x y => by
        have := congrFun (congrFun hsym x) y; simpa [Matrix.conjTranspose_apply] using this
      simp only [Fin.sum_univ_three]
      rw [hWsym 0 1, hWsym 0 2, hWsym 1 2]
      ring
    · have hq : dotProduct (star v) (((momentScaleMatrix a h)⁻¹.transpose * W *
          (momentScaleMatrix a h)⁻¹).mulVec v) =
          dotProduct (star ((momentScaleMatrix a h)⁻¹.mulVec v))
            (W.mulVec ((momentScaleMatrix a h)⁻¹.mulVec v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, star_trivial,
          Fin.sum_univ_three]
        ring
      rw [hq]
      exact hW.2 _
  · -- frobInner identity
    have hscale : ∀ c : ℝ, ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
        frobInner A (c • B) = c * frobInner A B := by
      intro c A B
      simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [momentCurvePoint, hscale, one_div, inv_mul_eq_div]
    congr 1
    rw [momentMat, momentMat, frobInner_momentMat, frobInner_momentMat]
    have hq : dotProduct (star (momentVec (a + s * h)))
        (((momentScaleMatrix a h)⁻¹.transpose * W * (momentScaleMatrix a h)⁻¹).mulVec
          (momentVec (a + s * h))) =
        dotProduct (star ((momentScaleMatrix a h)⁻¹.mulVec (momentVec (a + s * h))))
          (W.mulVec ((momentScaleMatrix a h)⁻¹.mulVec (momentVec (a + s * h)))) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, star_trivial,
        Fin.sum_univ_three]
      ring
    rw [hq, hTinv_vec]

/-! ## 3. Minimal-Face Self-Duality and Strong Conic Duality on `L₃^m` -/

/-- Basic Cauchy-Schwarz / self-duality of `L₃`: `lorentzInner a b ≥ 0` for `a, b ∈ L₃`. -/
lemma lorentzInner_nonneg_L3 {a b : ℝ × (Fin 2 → ℝ)}
    (ha : a ∈ LorentzCone 2) (hb : b ∈ LorentzCone 2) :
    0 ≤ lorentzInner a b := by
  rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two] at ha hb
  have ha0 : 0 ≤ a.1 := le_trans (Real.sqrt_nonneg _) ha
  have hb0 : 0 ≤ b.1 := le_trans (Real.sqrt_nonneg _) hb
  have ha_sq : (a.2 0) ^ 2 + (a.2 1) ^ 2 ≤ a.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (a.2 0) ^ 2 + (a.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((a.2 0) ^ 2 + (a.2 1) ^ 2)]
  have hb_sq : (b.2 0) ^ 2 + (b.2 1) ^ 2 ≤ b.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (b.2 0) ^ 2 + (b.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((b.2 0) ^ 2 + (b.2 1) ^ 2)]
  have hcs : (a.2 0 * b.2 0 + a.2 1 * b.2 1) ^ 2 ≤
      ((a.2 0) ^ 2 + (a.2 1) ^ 2) * ((b.2 0) ^ 2 + (b.2 1) ^ 2) := by
    nlinarith [sq_nonneg (a.2 0 * b.2 1 - a.2 1 * b.2 0)]
  have hprod : (a.2 0 * b.2 0 + a.2 1 * b.2 1) ^ 2 ≤ (a.1 * b.1) ^ 2 := by
    have h1 : ((a.2 0) ^ 2 + (a.2 1) ^ 2) * ((b.2 0) ^ 2 + (b.2 1) ^ 2) ≤ a.1 ^ 2 * b.1 ^ 2 :=
      mul_le_mul ha_sq hb_sq (by positivity) (by positivity)
    linarith [show a.1 ^ 2 * b.1 ^ 2 = (a.1 * b.1) ^ 2 by ring]
  simp only [lorentzInner, Fin.sum_univ_two]
  nlinarith [mul_nonneg ha0 hb0]

/-- Self-duality converse for `L₃`: if `∀ u ∈ L₃, 0 ≤ lorentzInner w u`, then `w ∈ L₃`. -/
lemma mem_L3_of_forall_lorentzInner_nonneg {w : ℝ × (Fin 2 → ℝ)}
    (hw : ∀ u : ℝ × (Fin 2 → ℝ), u ∈ LorentzCone 2 → 0 ≤ lorentzInner w u) :
    w ∈ LorentzCone 2 := by
  have hw0 : 0 ≤ w.1 := by
    have h := hw (1, ![0, 0]) (by simp [LorentzCone])
    simpa [lorentzInner] using h
  let r : ℝ := Real.sqrt ((w.2 0) ^ 2 + (w.2 1) ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (w.2 0) ^ 2 + (w.2 1) ^ 2 := Real.sq_sqrt (by positivity)
  have hu_mem : (r, ![-(w.2 0), -(w.2 1)]) ∈ LorentzCone 2 := by
    simp only [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_sq]
    exact le_rfl
  have h := hw (r, ![-(w.2 0), -(w.2 1)]) hu_mem
  simp only [lorentzInner, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h1 : r * (w.1 - r) ≥ 0 := by nlinarith
  rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two]
  by_cases hr0 : r = 0
  · change r ≤ w.1; linarith
  · have hrpos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    change r ≤ w.1; nlinarith

/-- Strict interior of `L₃`: `√(u₀² + u₁²) < t`. -/
def InIntL3 (p : ℝ × (Fin 2 → ℝ)) : Prop :=
  Real.sqrt ((p.2 0) ^ 2 + (p.2 1) ^ 2) < p.1

lemma L3_add_mem {a b : ℝ × (Fin 2 → ℝ)} (ha : a ∈ LorentzCone 2) (hb : b ∈ LorentzCone 2) :
    a + b ∈ LorentzCone 2 := by
  rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two] at ha hb ⊢
  have ha0 : 0 ≤ a.1 := le_trans (Real.sqrt_nonneg _) ha
  have hb0 : 0 ≤ b.1 := le_trans (Real.sqrt_nonneg _) hb
  have ha_sq : (a.2 0) ^ 2 + (a.2 1) ^ 2 ≤ a.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (a.2 0) ^ 2 + (a.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((a.2 0) ^ 2 + (a.2 1) ^ 2)]
  have hb_sq : (b.2 0) ^ 2 + (b.2 1) ^ 2 ≤ b.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (b.2 0) ^ 2 + (b.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((b.2 0) ^ 2 + (b.2 1) ^ 2)]
  have hcs : (a.2 0 * b.2 0 + a.2 1 * b.2 1) ^ 2 ≤ (a.1 * b.1) ^ 2 := by
    have h1 : (a.2 0 * b.2 0 + a.2 1 * b.2 1) ^ 2 ≤
        ((a.2 0) ^ 2 + (a.2 1) ^ 2) * ((b.2 0) ^ 2 + (b.2 1) ^ 2) := by
      nlinarith [sq_nonneg (a.2 0 * b.2 1 - a.2 1 * b.2 0)]
    have h2 : ((a.2 0) ^ 2 + (a.2 1) ^ 2) * ((b.2 0) ^ 2 + (b.2 1) ^ 2) ≤ a.1 ^ 2 * b.1 ^ 2 :=
      mul_le_mul ha_sq hb_sq (by positivity) (by positivity)
    linarith [show a.1 ^ 2 * b.1 ^ 2 = (a.1 * b.1) ^ 2 by ring]
  have hab : a.2 0 * b.2 0 + a.2 1 * b.2 1 ≤ a.1 * b.1 := by nlinarith [mul_nonneg ha0 hb0]
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have h1 : (a.2 0 + b.2 0) ^ 2 + (a.2 1 + b.2 1) ^ 2 =
      ((a.2 0) ^ 2 + (a.2 1) ^ 2) + ((b.2 0) ^ 2 + (b.2 1) ^ 2) +
      2 * (a.2 0 * b.2 0 + a.2 1 * b.2 1) := by ring
  have h2 : (a.1 + b.1) ^ 2 = a.1 ^ 2 + b.1 ^ 2 + 2 * (a.1 * b.1) := by ring
  linarith

lemma L3_smul_mem {a : ℝ × (Fin 2 → ℝ)} {c : ℝ} (hc : 0 ≤ c) (ha : a ∈ LorentzCone 2) :
    c • a ∈ LorentzCone 2 := by
  rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two] at ha ⊢
  have ha0 : 0 ≤ a.1 := le_trans (Real.sqrt_nonneg _) ha
  have ha_sq : (a.2 0) ^ 2 + (a.2 1) ^ 2 ≤ a.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (a.2 0) ^ 2 + (a.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((a.2 0) ^ 2 + (a.2 1) ^ 2)]
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg hc ha0, ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  nlinarith [sq_nonneg c]

lemma intL3_add_L3 {a b : ℝ × (Fin 2 → ℝ)} (ha : InIntL3 a) (hb : b ∈ LorentzCone 2) :
    InIntL3 (a + b) := by
  unfold InIntL3 at ha ⊢
  rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two] at hb
  have ha0 : 0 < a.1 := lt_of_le_of_lt (Real.sqrt_nonneg _) ha
  have hb0 : 0 ≤ b.1 := le_trans (Real.sqrt_nonneg _) hb
  have ha_sq : (a.2 0) ^ 2 + (a.2 1) ^ 2 < a.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (a.2 0) ^ 2 + (a.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((a.2 0) ^ 2 + (a.2 1) ^ 2)]
  have hb_sq : (b.2 0) ^ 2 + (b.2 1) ^ 2 ≤ b.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (b.2 0) ^ 2 + (b.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((b.2 0) ^ 2 + (b.2 1) ^ 2)]
  have hcs : (a.2 0 * b.2 0 + a.2 1 * b.2 1) ^ 2 ≤ (a.1 * b.1) ^ 2 := by
    have h1 : (a.2 0 * b.2 0 + a.2 1 * b.2 1) ^ 2 ≤
        ((a.2 0) ^ 2 + (a.2 1) ^ 2) * ((b.2 0) ^ 2 + (b.2 1) ^ 2) := by
      nlinarith [sq_nonneg (a.2 0 * b.2 1 - a.2 1 * b.2 0)]
    have h2 : ((a.2 0) ^ 2 + (a.2 1) ^ 2) * ((b.2 0) ^ 2 + (b.2 1) ^ 2) ≤ a.1 ^ 2 * b.1 ^ 2 :=
      mul_le_mul (le_of_lt ha_sq) hb_sq (by positivity) (by positivity)
    linarith [show a.1 ^ 2 * b.1 ^ 2 = (a.1 * b.1) ^ 2 by ring]
  have hab : a.2 0 * b.2 0 + a.2 1 * b.2 1 ≤ a.1 * b.1 := by nlinarith [mul_nonneg (le_of_lt ha0) hb0]
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [Real.sqrt_lt' (by linarith)]
  have h1 : (a.2 0 + b.2 0) ^ 2 + (a.2 1 + b.2 1) ^ 2 =
      ((a.2 0) ^ 2 + (a.2 1) ^ 2) + ((b.2 0) ^ 2 + (b.2 1) ^ 2) +
      2 * (a.2 0 * b.2 0 + a.2 1 * b.2 1) := by ring
  have h2 : (a.1 + b.1) ^ 2 = a.1 ^ 2 + b.1 ^ 2 + 2 * (a.1 * b.1) := by ring
  linarith

lemma intL3_smul {a : ℝ × (Fin 2 → ℝ)} {c : ℝ} (hc : 0 < c) (ha : InIntL3 a) :
    InIntL3 (c • a) := by
  unfold InIntL3 at ha ⊢
  have ha0 : 0 < a.1 := lt_of_le_of_lt (Real.sqrt_nonneg _) ha
  have ha_sq : (a.2 0) ^ 2 + (a.2 1) ^ 2 < a.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (a.2 0) ^ 2 + (a.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((a.2 0) ^ 2 + (a.2 1) ^ 2)]
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  rw [Real.sqrt_lt' (mul_pos hc ha0)]
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  nlinarith

/-- Two nonzero elements of `L₃` that are not positive multiples of each other have their sum
in the strict interior of `L₃`. -/
lemma add_mem_intL3_of_not_ray {a b : ℝ × (Fin 2 → ℝ)}
    (ha : a ∈ LorentzCone 2) (hb : b ∈ LorentzCone 2)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hnot : ¬ ∃ α : ℝ, 0 ≤ α ∧ b = α • a) :
    InIntL3 (a + b) := by
  rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two] at ha hb
  have hat_nn : 0 ≤ a.1 := le_trans (Real.sqrt_nonneg _) ha
  have hbt_nn : 0 ≤ b.1 := le_trans (Real.sqrt_nonneg _) hb
  have ha_sq : (a.2 0) ^ 2 + (a.2 1) ^ 2 ≤ a.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (a.2 0) ^ 2 + (a.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((a.2 0) ^ 2 + (a.2 1) ^ 2)]
  have hb_sq : (b.2 0) ^ 2 + (b.2 1) ^ 2 ≤ b.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (b.2 0) ^ 2 + (b.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((b.2 0) ^ 2 + (b.2 1) ^ 2)]
  have hat : 0 < a.1 := by
    by_contra hle
    have h0 : a.1 = 0 := le_antisymm (le_of_not_gt hle) hat_nn
    have hu0 : a.2 0 = 0 := by nlinarith [sq_nonneg (a.2 0), sq_nonneg (a.2 1)]
    have hu1 : a.2 1 = 0 := by nlinarith [sq_nonneg (a.2 0), sq_nonneg (a.2 1)]
    exact ha0 (Prod.ext h0 (funext fun k => by fin_cases k <;> assumption))
  have hbt : 0 < b.1 := by
    by_contra hle
    have h0 : b.1 = 0 := le_antisymm (le_of_not_gt hle) hbt_nn
    have hu0 : b.2 0 = 0 := by nlinarith [sq_nonneg (b.2 0), sq_nonneg (b.2 1)]
    have hu1 : b.2 1 = 0 := by nlinarith [sq_nonneg (b.2 0), sq_nonneg (b.2 1)]
    exact hb0 (Prod.ext h0 (funext fun k => by fin_cases k <;> assumption))
  unfold InIntL3
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [Real.sqrt_lt' (by linarith)]
  by_contra hge
  have hle : (a.1 + b.1) ^ 2 ≤ (a.2 0 + b.2 0) ^ 2 + (a.2 1 + b.2 1) ^ 2 := le_of_not_gt hge
  have hcs : (a.2 0 * b.2 0 + a.2 1 * b.2 1) ^ 2 + (a.2 0 * b.2 1 - a.2 1 * b.2 0) ^ 2 =
      ((a.2 0) ^ 2 + (a.2 1) ^ 2) * ((b.2 0) ^ 2 + (b.2 1) ^ 2) := by ring
  have hprod : ((a.2 0) ^ 2 + (a.2 1) ^ 2) * ((b.2 0) ^ 2 + (b.2 1) ^ 2) ≤ (a.1 * b.1) ^ 2 := by
    have := mul_le_mul ha_sq hb_sq (by positivity) (by positivity)
    linarith [show a.1 ^ 2 * b.1 ^ 2 = (a.1 * b.1) ^ 2 by ring]
  have hab_ge : a.1 * b.1 ≤ a.2 0 * b.2 0 + a.2 1 * b.2 1 := by nlinarith
  have hdiff_sq : (b.1 * a.2 0 - a.1 * b.2 0) ^ 2 + (b.1 * a.2 1 - a.1 * b.2 1) ^ 2 ≤ 0 := by
    have hid : (b.1 * a.2 0 - a.1 * b.2 0) ^ 2 + (b.1 * a.2 1 - a.1 * b.2 1) ^ 2 =
        b.1 ^ 2 * ((a.2 0) ^ 2 + (a.2 1) ^ 2) + a.1 ^ 2 * ((b.2 0) ^ 2 + (b.2 1) ^ 2) -
        2 * (a.1 * b.1) * (a.2 0 * b.2 0 + a.2 1 * b.2 1) := by ring
    have h1 : b.1 ^ 2 * ((a.2 0) ^ 2 + (a.2 1) ^ 2) ≤ b.1 ^ 2 * a.1 ^ 2 :=
      mul_le_mul_of_nonneg_left ha_sq (sq_nonneg _)
    have h2 : a.1 ^ 2 * ((b.2 0) ^ 2 + (b.2 1) ^ 2) ≤ a.1 ^ 2 * b.1 ^ 2 :=
      mul_le_mul_of_nonneg_left hb_sq (sq_nonneg _)
    have h3 : (a.1 * b.1) * (a.1 * b.1) ≤ (a.1 * b.1) * (a.2 0 * b.2 0 + a.2 1 * b.2 1) :=
      mul_le_mul_of_nonneg_left hab_ge (mul_nonneg hat_nn hbt_nn)
    nlinarith
  have h0 : b.1 * a.2 0 = a.1 * b.2 0 := by nlinarith [sq_nonneg (b.1 * a.2 0 - a.1 * b.2 0), sq_nonneg (b.1 * a.2 1 - a.1 * b.2 1)]
  have h1 : b.1 * a.2 1 = a.1 * b.2 1 := by nlinarith [sq_nonneg (b.1 * a.2 0 - a.1 * b.2 0), sq_nonneg (b.1 * a.2 1 - a.1 * b.2 1)]
  refine hnot ⟨b.1 / a.1, div_nonneg (le_of_lt hbt) (le_of_lt hat), ?_⟩
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp [div_mul_cancel₀ _ (ne_of_gt hat)]
  · fin_cases k
    · change b.2 0 = (b.1 / a.1) * a.2 0
      field_simp [ne_of_gt hat]; linarith
    · change b.2 1 = (b.1 / a.1) * a.2 1
      field_simp [ne_of_gt hat]; linarith

/-- Linear equivalence between `Fin m → ℝ × (Fin 2 → ℝ)` and `EuclideanSpace ℝ (Fin m × Fin 3)`
preserving the product Lorentz inner product. -/
def l3ProdToEucl (m : ℕ) :
    (Fin m → ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin 3) where
  toFun u := WithLp.toLp 2 fun p =>
    match p.2 with
    | ⟨0, _⟩ => (u p.1).1
    | ⟨1, _⟩ => (u p.1).2 0
    | ⟨2, _⟩ => (u p.1).2 1
  invFun v j := (v (j, 0), ![v (j, 1), v (j, 2)])
  map_add' u v := by
    ext ⟨j, k⟩; fin_cases k <;> rfl
  map_smul' c u := by
    ext ⟨j, k⟩; fin_cases k <;> rfl
  left_inv u := by
    funext j; refine Prod.ext rfl (funext fun k => by fin_cases k <;> rfl)
  right_inv v := by
    ext ⟨j, k⟩; fin_cases k <;> rfl

lemma inner_l3ProdToEucl (m : ℕ) (u v : Fin m → ℝ × (Fin 2 → ℝ)) :
    inner ℝ (l3ProdToEucl m u) (l3ProdToEucl m v) = ∑ j : Fin m, lorentzInner (u j) (v j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_three, lorentzInner, Fin.sum_univ_two, l3ProdToEucl,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
  ring

set_option maxHeartbeats 400000 in
theorem step_soc_facial_duality_proved (m : ℕ)
    (L : AffineSubspace ℝ (Fin m → ℝ × (Fin 2 → ℝ)))
    (g : AffineMap ℝ (Fin m → ℝ × (Fin 2 → ℝ)) ℝ)
    (C : Set (Fin m → ℝ × (Fin 2 → ℝ)))
    (hC_eq : C = (L : Set _) ∩ { u | ∀ j, u j ∈ LorentzCone 2 })
    (hC_ne : C.Nonempty) (hC_compact : IsCompact C)
    (hg_nonneg : ∀ u ∈ C, 0 ≤ g u) :
    ∃ (c : ℝ) (w : Fin m → ℝ × (Fin 2 → ℝ)),
      0 ≤ c ∧ (∀ j, w j ∈ LorentzCone 2) ∧
      ∀ u ∈ C, g u = (∑ j : Fin m, lorentzInner (u j) (w j)) + c := by
  -- Transport everything to E = EuclideanSpace ℝ (Fin m × Fin 3) via Φ = l3ProdToEucl m
  let Φ := l3ProdToEucl m
  let Φ_homeo : (Fin m → ℝ × (Fin 2 → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin m × Fin 3) :=
    Φ.toContinuousLinearEquiv
  -- Attain minimum c = g u_min ≥ 0 on compact nonempty C
  have hg_cont : Continuous g := by
    have hlin : Continuous g.linear := g.linear.continuous_of_finiteDimensional
    have hfun : (g : _ → ℝ) = fun u => g.linear (u - 0) + g 0 := by
      funext u
      have := g.map_vadd 0 u
      simpa [vadd_eq_add] using this
    rw [hfun]
    fun_prop
  rcases hC_compact.exists_isMinOn hC_ne hg_cont.continuousOn with ⟨u_min, hu_min_C, hmin⟩
  let c : ℝ := g u_min
  have hc0 : 0 ≤ c := hg_nonneg u_min hu_min_C
  have hg_ge : ∀ u ∈ C, c ≤ g u := fun u hu => hmin hu
  -- Handle m = 0 trivially
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨c, fun j => j.elim0, hc0, fun j => j.elim0, fun u hu => ?_⟩
    have hu_eq : u = u_min := funext fun j => j.elim0
    simp [hu_eq, c]
  -- Classify each coordinate j : Fin m into its minimal face of L₃
  have hC_conv : Convex ℝ C := by
    rw [hC_eq]
    refine L.convex.inter ?_
    intro u hu v hv a b ha hb _ j
    exact L3_add_mem (L3_smul_mem ha (hu j)) (L3_smul_mem hb (hv j))
  -- For each j, build minimal face subspace V_j, face F_j, and Slater point u_j ∈ C
  have hface_data : ∀ j : Fin m,
      ∃ (Vj : Submodule ℝ (ℝ × (Fin 2 → ℝ)))
        (uj : Fin m → ℝ × (Fin 2 → ℝ)),
        uj ∈ C ∧
        (∀ u ∈ C, u j ∈ Vj) ∧
        (∀ w ∈ Vj, (∀ v ∈ Vj, v ∈ LorentzCone 2 → 0 ≤ lorentzInner w v) → w ∈ LorentzCone 2) ∧
        (∃ ε > 0, ∀ d ∈ Vj, |d.1| + |d.2 0| + |d.2 1| < ε → uj j + d ∈ LorentzCone 2) := by
    intro j
    by_cases hzero : ∀ u ∈ C, u j = 0
    · refine ⟨⊥, u_min, hu_min_C, fun u hu => by simp [hzero u hu], ?_, ?_⟩
      · intro w hw _; have hw0 : w = 0 := hw; rw [hw0]; simp [LorentzCone]
      · refine ⟨1, zero_lt_one, fun d hd _ => ?_⟩
        have hd0 : d = 0 := hd
        rw [hd0, hzero u_min hu_min_C, add_zero]; simp [LorentzCone]
    · push_neg at hzero
      rcases hzero with ⟨u₀, hu₀_C, hu₀_ne⟩
      have hu₀_cone : u₀ j ∈ LorentzCone 2 := by rw [hC_eq] at hu₀_C; exact hu₀_C.2 j
      by_cases hray : ∀ u ∈ C, ∃ α : ℝ, 0 ≤ α ∧ u j = α • u₀ j
      · refine ⟨Submodule.span ℝ {u₀ j}, u₀, hu₀_C, ?_, ?_, ?_⟩
        · intro u hu
          rcases hray u hu with ⟨α, _, hα⟩
          rw [hα, Submodule.mem_span_singleton]
          exact ⟨α, rfl⟩
        · intro w hw hdual
          rw [Submodule.mem_span_singleton] at hw
          rcases hw with ⟨β, rfl⟩
          have h0 := hdual (u₀ j) (Submodule.subset_span rfl) hu₀_cone
          have hpos_sq : 0 < lorentzInner (u₀ j) (u₀ j) := by
            simp only [lorentzInner, Fin.sum_univ_two]
            by_contra hle
            have hsum0 : (u₀ j).1 * (u₀ j).1 + ((u₀ j).2 0 * (u₀ j).2 0 + (u₀ j).2 1 * (u₀ j).2 1) = 0 :=
              le_antisymm (le_of_not_gt hle) (by nlinarith [sq_nonneg (u₀ j).1, sq_nonneg ((u₀ j).2 0), sq_nonneg ((u₀ j).2 1)])
            have h1 : (u₀ j).1 = 0 := by nlinarith [sq_nonneg (u₀ j).1, sq_nonneg ((u₀ j).2 0), sq_nonneg ((u₀ j).2 1)]
            have h2 : (u₀ j).2 0 = 0 := by nlinarith [sq_nonneg (u₀ j).1, sq_nonneg ((u₀ j).2 0), sq_nonneg ((u₀ j).2 1)]
            have h3 : (u₀ j).2 1 = 0 := by nlinarith [sq_nonneg (u₀ j).1, sq_nonneg ((u₀ j).2 0), sq_nonneg ((u₀ j).2 1)]
            exact hu₀_ne (Prod.ext h1 (funext fun k => by fin_cases k <;> assumption))
          have hlin : lorentzInner (β • u₀ j) (u₀ j) = β * lorentzInner (u₀ j) (u₀ j) := by
            simp only [lorentzInner, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd,
              Pi.smul_apply, smul_eq_mul]; ring
          rw [hlin] at h0
          have hβ : 0 ≤ β := by nlinarith
          exact L3_smul_mem hβ hu₀_cone
        · have hu₀_norm : 0 < |(u₀ j).1| + |(u₀ j).2 0| + |(u₀ j).2 1| := by
            by_contra hle
            have h0 : |(u₀ j).1| + |(u₀ j).2 0| + |(u₀ j).2 1| = 0 :=
              le_antisymm (le_of_not_gt hle) (by positivity)
            have h1 : (u₀ j).1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (u₀ j).1, abs_nonneg ((u₀ j).2 0), abs_nonneg ((u₀ j).2 1)])
            have h2 : (u₀ j).2 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (u₀ j).1, abs_nonneg ((u₀ j).2 0), abs_nonneg ((u₀ j).2 1)])
            have h3 : (u₀ j).2 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (u₀ j).1, abs_nonneg ((u₀ j).2 0), abs_nonneg ((u₀ j).2 1)])
            exact hu₀_ne (Prod.ext h1 (funext fun k => by fin_cases k <;> assumption))
          refine ⟨|(u₀ j).1| + |(u₀ j).2 0| + |(u₀ j).2 1|, hu₀_norm, fun d hd hdb => ?_⟩
          rw [Submodule.mem_span_singleton] at hd
          rcases hd with ⟨α, rfl⟩
          have hα_abs : |α| < 1 := by
            have h1 : |α * (u₀ j).1| + |α * (u₀ j).2 0| + |α * (u₀ j).2 1| =
                |α| * (|(u₀ j).1| + |(u₀ j).2 0| + |(u₀ j).2 1|) := by
              simp only [abs_mul]; ring
            have hdb' : |α * (u₀ j).1| + |α * (u₀ j).2 0| + |α * (u₀ j).2 1| <
                |(u₀ j).1| + |(u₀ j).2 0| + |(u₀ j).2 1| := hdb
            have h2 : |α| * (|(u₀ j).1| + |(u₀ j).2 0| + |(u₀ j).2 1|) <
                |(u₀ j).1| + |(u₀ j).2 0| + |(u₀ j).2 1| := by linarith
            nlinarith
          have h1α : 0 ≤ 1 + α := by linarith [(abs_lt.mp hα_abs).1]
          have hsum : u₀ j + α • u₀ j = (1 + α) • u₀ j := by rw [add_smul, one_smul]
          rw [hsum]
          exact L3_smul_mem h1α hu₀_cone
      · push_neg at hray
        rcases hray with ⟨u₁, hu₁_C, hu₁_not⟩
        have hu₁_cone : u₁ j ∈ LorentzCone 2 := by rw [hC_eq] at hu₁_C; exact hu₁_C.2 j
        have hu₁_ne : u₁ j ≠ 0 := by
          intro h0; exact hu₁_not 0 le_rfl (by simp [h0])
        let u_mid := (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u₁
        have hu_mid_C : u_mid ∈ C := hC_conv hu₀_C hu₁_C (by norm_num) (by norm_num) (by norm_num)
        have hu_mid_int : InIntL3 (u_mid j) := by
          have hadd : InIntL3 (u₀ j + u₁ j) :=
            add_mem_intL3_of_not_ray hu₀_cone hu₁_cone hu₀_ne hu₁_ne (fun ⟨α, hα, heq⟩ => hu₁_not α hα heq)
          have heq : u_mid j = (1 / 2 : ℝ) • (u₀ j + u₁ j) := by
            simp only [u_mid, Pi.add_apply, Pi.smul_apply, smul_add]
          rw [heq]
          exact intL3_smul (by norm_num) hadd
        refine ⟨⊤, u_mid, hu_mid_C, fun _ _ => trivial, ?_, ?_⟩
        · intro w _ hdual
          exact mem_L3_of_forall_lorentzInner_nonneg fun v hv => hdual v trivial hv
        · let gap : ℝ := (u_mid j).1 - Real.sqrt (((u_mid j).2 0) ^ 2 + ((u_mid j).2 1) ^ 2)
          have hgap : 0 < gap := sub_pos.mpr hu_mid_int
          refine ⟨gap / 2, half_pos hgap, fun d _ hdb => ?_⟩
          rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two]
          -- Triangle inequality: √((a+d)₂²) ≤ √(a₂²) + |d₂₀| + |d₂₁| ≤ a₁ - gap + |d₂₀| + |d₂₁| ≤ a₁ + d₁
          have htri : Real.sqrt (((u_mid j).2 0 + d.2 0) ^ 2 + ((u_mid j).2 1 + d.2 1) ^ 2) ≤
              Real.sqrt (((u_mid j).2 0) ^ 2 + ((u_mid j).2 1) ^ 2) + (|d.2 0| + |d.2 1|) := by
            have hnn1 : 0 ≤ Real.sqrt (((u_mid j).2 0) ^ 2 + ((u_mid j).2 1) ^ 2) := Real.sqrt_nonneg _
            have hnn2 : 0 ≤ |d.2 0| + |d.2 1| := by positivity
            rw [Real.sqrt_le_iff]
            refine ⟨by linarith, ?_⟩
            have hsq1 : Real.sqrt (((u_mid j).2 0) ^ 2 + ((u_mid j).2 1) ^ 2) ^ 2 =
                ((u_mid j).2 0) ^ 2 + ((u_mid j).2 1) ^ 2 := Real.sq_sqrt (by positivity)
            have hcs : ((u_mid j).2 0) * d.2 0 + ((u_mid j).2 1) * d.2 1 ≤
                Real.sqrt (((u_mid j).2 0) ^ 2 + ((u_mid j).2 1) ^ 2) * (|d.2 0| + |d.2 1|) := by
              have h0le : |(u_mid j).2 0| ≤ Real.sqrt (((u_mid j).2 0) ^ 2 + ((u_mid j).2 1) ^ 2) := by
                rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((u_mid j).2 1)])
              have h1le : |(u_mid j).2 1| ≤ Real.sqrt (((u_mid j).2 0) ^ 2 + ((u_mid j).2 1) ^ 2) := by
                rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((u_mid j).2 0)])
              have ha0 : (u_mid j).2 0 * d.2 0 ≤ |(u_mid j).2 0| * |d.2 0| := by
                rw [← abs_mul]; exact le_abs_self _
              have ha1 : (u_mid j).2 1 * d.2 1 ≤ |(u_mid j).2 1| * |d.2 1| := by
                rw [← abs_mul]; exact le_abs_self _
              nlinarith [abs_nonneg (d.2 0), abs_nonneg (d.2 1)]
            nlinarith [sq_abs (d.2 0), sq_abs (d.2 1), abs_nonneg (d.2 0), abs_nonneg (d.2 1)]
          have hd1 : -|d.1| ≤ d.1 := neg_abs_le d.1
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
          linarith
  choose Vj uj huj_C hC_sub_Vj hVj_selfdual huj_open using hface_data
  -- Form Slater point u_slater = (1 / m) • ∑ j, uj ∈ C
  let u_slater : Fin m → ℝ × (Fin 2 → ℝ) := (1 / (m : ℝ)) • ∑ j : Fin m, uj j
  have hu_slater_C : u_slater ∈ C := by
    have hsum : u_slater = Finset.univ.centerMass (fun _ => (1 : ℝ)) uj := by
      simp [u_slater, Finset.centerMass, one_div]
    rw [hsum]
    exact hC_conv.centerMass_mem (fun _ _ => zero_le_one)
      (by simp [Nat.cast_pos.mpr hm_pos]) (fun j _ => huj_C j)
  -- Subspace V ⊆ EuclideanSpace ℝ (Fin m × Fin 3) = Φ(∏_j Vj)
  let V_prod : Submodule ℝ (Fin m → ℝ × (Fin 2 → ℝ)) :=
    { carrier := { u | ∀ j, u j ∈ Vj j }
      add_mem' := fun ha hb j => (Vj j).add_mem (ha j) (hb j)
      zero_mem' := fun j => (Vj j).zero_mem
      smul_mem' := fun r _ ha j => (Vj j).smul_mem r (ha j) }
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin m × Fin 3)) := V_prod.map Φ.toLinearMap
  have hmemV : ∀ u, Φ u ∈ V ↔ ∀ j, u j ∈ Vj j := by
    intro u
    simp only [V, Submodule.mem_map, LinearEquiv.coe_toLinearMap, V_prod, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · rintro ⟨u', hu', heq⟩; rw [← Φ.injective heq]; exact hu'
    · intro hu; exact ⟨u, hu, rfl⟩
  -- Define F_V = {v : V | ∀ j, (Φ.symm v.1) j ∈ L₃} and show Φ u_slater ∈ interior F_V in V
  let F_V : Set V := { v | ∀ j, (Φ.symm v.1) j ∈ LorentzCone 2 }
  have hF_V_conv : Convex ℝ F_V := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb _ j
    have : (Φ.symm (a • v₁ + b • v₂).1) j = a • (Φ.symm v₁.1) j + b • (Φ.symm v₂.1) j := by
      simp [map_add, map_smul]
    rw [this]
    exact L3_add_mem (L3_smul_mem ha (hv₁ j)) (L3_smul_mem hb (hv₂ j))
  have hF_V_smul : ∀ v ∈ F_V, ∀ t : ℝ, 0 ≤ t → t • v ∈ F_V := by
    intro v hv t ht j
    have : (Φ.symm (t • v).1) j = t • (Φ.symm v.1) j := by simp [map_smul]
    rw [this]; exact L3_smul_mem ht (hv j)
  let v_slater : V := ⟨Φ u_slater, (hmemV u_slater).mpr fun j => hC_sub_Vj j u_slater hu_slater_C⟩
  have hv_slater_int : v_slater ∈ interior F_V := by
    -- Pick ε_min = min_j ε_j / (3 * m) > 0
    choose εj hεj_pos hεj_ball using huj_open
    have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm_pos)
    let ε₀ : ℝ := Finset.univ.inf' hm_ne εj
    have hε₀_pos : 0 < ε₀ := (Finset.lt_inf'_iff hm_ne).mpr fun j _ => hεj_pos j
    let r : ℝ := ε₀ / (3 * (m : ℝ))
    have hr_pos : 0 < r := div_pos hε₀_pos (by positivity)
    refine mem_interior.mpr ⟨Metric.ball v_slater r, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩
    intro v hv j
    let d : Fin m → ℝ × (Fin 2 → ℝ) := Φ.symm v.1 - u_slater
    have hd_Vj : d j ∈ Vj j := by
      have hvV : ∀ k, (Φ.symm v.1) k ∈ Vj k := by
        have := v.2; rw [← Φ.apply_symm_apply v.1, hmemV] at this; exact this
      exact (Vj j).sub_mem (hvV j) (hC_sub_Vj j u_slater hu_slater_C)
    have hnorm : ‖Φ d‖ < r := by
      have heq : Φ d = v.1 - v_slater.1 := by
        simp only [d, map_sub, LinearEquiv.apply_symm_apply, v_slater]
      rw [heq]
      have hv' : ‖v - v_slater‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      exact hv'
    have hd_coord : |(d j).1| + |(d j).2 0| + |(d j).2 1| < 3 * r := by
      have h0 : |(d j).1| ≤ ‖Φ d‖ := by
        simpa [Φ, l3ProdToEucl, Real.norm_eq_abs] using PiLp.norm_apply_le (Φ d) (j, (0 : Fin 3))
      have h1 : |(d j).2 0| ≤ ‖Φ d‖ := by
        simpa [Φ, l3ProdToEucl, Real.norm_eq_abs] using PiLp.norm_apply_le (Φ d) (j, (1 : Fin 3))
      have h2 : |(d j).2 1| ≤ ‖Φ d‖ := by
        simpa [Φ, l3ProdToEucl, Real.norm_eq_abs] using PiLp.norm_apply_le (Φ d) (j, (2 : Fin 3))
      linarith
    -- Write (Φ.symm v.1) j = (1/m) • (uj j + m • d j) + (1/m) • ∑_{k ≠ j} (uj k j)
    have hmd_norm : |((m : ℝ) • d j).1| + |((m : ℝ) • d j).2 0| + |((m : ℝ) • d j).2 1| < εj j := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hscale : |((m : ℝ) • d j).1| + |((m : ℝ) • d j).2 0| + |((m : ℝ) • d j).2 1| =
          (m : ℝ) * (|(d j).1| + |(d j).2 0| + |(d j).2 1|) := by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_nonneg hm_nn]; ring
      rw [hscale]
      have hle : ε₀ ≤ εj j := Finset.inf'_le _ (Finset.mem_univ j)
      have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      have h3r : (m : ℝ) * (3 * r) = ε₀ := by
        simp only [r]; field_simp [ne_of_gt hm_pos_r]
      nlinarith
    have hpert : uj j j + (m : ℝ) • d j ∈ LorentzCone 2 :=
      hεj_ball j ((m : ℝ) • d j) ((Vj j).smul_mem (m : ℝ) hd_Vj) hmd_norm
    have hrest : ∑ k ∈ Finset.univ.erase j, uj k j ∈ LorentzCone 2 := by
      have hsum_L3 : ∀ s : Finset (Fin m), (∀ k ∈ s, uj k j ∈ LorentzCone 2) →
          ∑ k ∈ s, uj k j ∈ LorentzCone 2 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp [LorentzCone]
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha]
          exact L3_add_mem (hs a (Finset.mem_insert_self a s))
            (ihs fun k hk => hs k (Finset.mem_insert_of_mem hk))
      exact hsum_L3 _ fun k _ => by have := huj_C k; rw [hC_eq] at this; exact this.2 j
    have hcomb : (1 / (m : ℝ)) • ((uj j j + (m : ℝ) • d j) + ∑ k ∈ Finset.univ.erase j, uj k j) ∈
        LorentzCone 2 :=
      L3_smul_mem (by positivity) (L3_add_mem hpert hrest)
    have heq : (Φ.symm v.1) j =
        (1 / (m : ℝ)) • ((uj j j + (m : ℝ) • d j) + ∑ k ∈ Finset.univ.erase j, uj k j) := by
      have hsum_all : (∑ k : Fin m, uj k) j = uj j j + ∑ k ∈ Finset.univ.erase j, uj k j := by
        rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hm_ne_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm_pos)
      have h1 : (Φ.symm v.1) j = u_slater j + d j := by simp [d]
      rw [h1]
      simp only [u_slater, Pi.smul_apply, hsum_all, smul_add, smul_smul, one_div,
        inv_mul_cancel₀ hm_ne_r, one_smul]
      abel
    rw [heq]; exact hcomb
  -- Affine subspace L_V = {v : V | Φ.symm v.1 ∈ L} and affine map g_V = g ∘ Φ.symm
  let L_V : Set V := { v | Φ.symm v.1 ∈ L }
  have hL_V_conv : Convex ℝ L_V := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    have : Φ.symm (a • v₁ + b • v₂).1 = a • Φ.symm v₁.1 + b • Φ.symm v₂.1 := by
      simp [map_add, map_smul]
    show Φ.symm (a • v₁ + b • v₂).1 ∈ L
    rw [this]
    exact L.convex hv₁ hv₂ ha hb hab
  -- Case split: is g(Φ.symm v.1) < c anywhere on L_V?
  by_cases hbelow : ∃ v_neg ∈ L_V, g (Φ.symm v_neg.1) < c
  · -- Nonempty convex set H = {v ∈ L_V | g(Φ.symm v.1) < c}, disjoint from interior F_V
    let H : Set V := { v ∈ L_V | g (Φ.symm v.1) < c }
    have hH_ne : H.Nonempty := by rcases hbelow with ⟨v_neg, hvL, hvg⟩; exact ⟨v_neg, hvL, hvg⟩
    have hH_conv : Convex ℝ H := by
      intro v₁ ⟨hL₁, hg₁⟩ v₂ ⟨hL₂, hg₂⟩ a b ha hb hab
      refine ⟨hL_V_conv hL₁ hL₂ ha hb hab, ?_⟩
      have haff : g (Φ.symm (a • v₁ + b • v₂).1) =
          a * g (Φ.symm v₁.1) + b * g (Φ.symm v₂.1) := by
        have hlin : Φ.symm (a • v₁ + b • v₂).1 =
            a • Φ.symm v₁.1 + b • Φ.symm v₂.1 := by simp [map_add, map_smul]
        rw [hlin]
        have := AffineMap.apply_lineMap g (Φ.symm v₁.1) (Φ.symm v₂.1) b
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        simpa [AffineMap.lineMap_apply_module, smul_eq_mul, add_comm] using this
      rw [haff]
      have h1 : a * g (Φ.symm v₁.1) ≤ a * c := mul_le_mul_of_nonneg_left (le_of_lt hg₁) ha
      have h2 : b * g (Φ.symm v₂.1) ≤ b * c := mul_le_mul_of_nonneg_left (le_of_lt hg₂) hb
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1s : a * g (Φ.symm v₁.1) < a * c := mul_lt_mul_of_pos_left hg₁ ha_pos
        have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
        linarith
    have hdisj : Disjoint (interior F_V) H := by
      rw [Set.disjoint_left]
      intro v hv_int ⟨hv_L, hv_lt⟩
      have hv_F : v ∈ F_V := interior_subset hv_int
      have hv_C : Φ.symm v.1 ∈ C := by
        rw [hC_eq]; exact ⟨hv_L, hv_F⟩
      linarith [hg_ge _ hv_C]
    -- Apply geometric Hahn-Banach separation to open convex `interior F_V` and convex `H`
    rcases geometric_hahn_banach_open (hF_V_conv.interior) isOpen_interior hH_conv hdisj with
      ⟨f, r, hf_int, hf_H⟩
    -- Negate to get φ = -f: φ(v) > -r on interior F_V, φ(v) ≤ -r on H
    let φ : V →L[ℝ] ℝ := -f
    let r' : ℝ := -r
    have hφ_int : ∀ v ∈ interior F_V, r' < φ v := fun v hv => by
      simp only [φ, r', ContinuousLinearMap.neg_apply, neg_lt_neg_iff]; exact hf_int v hv
    have hφ_H : ∀ v ∈ H, φ v ≤ r' := fun v hv => by
      simp only [φ, r', ContinuousLinearMap.neg_apply, neg_le_neg_iff]; exact hf_H v hv
    -- By continuity on the ray from v_slater to any v ∈ F_V, r' ≤ φ v for all v ∈ F_V
    have hφ_F : ∀ v ∈ F_V, r' ≤ φ v := by
      intro v hv
      have hseg : ∀ t : ℝ, 0 < t → t ≤ 1 → (1 - t) • v + t • v_slater ∈ interior F_V := by
        intro t ht0 ht1
        have hmem := hF_V_conv.add_smul_sub_mem_interior hv hv_slater_int ⟨ht0, ht1⟩
        have heq : (1 - t) • v + t • v_slater = v + t • (v_slater - v) := by module
        rw [heq]; exact hmem
      by_contra hlt
      have hlt' : φ v < r' := lt_of_not_ge hlt
      have hpos : 0 < φ v_slater - φ v := by linarith [hφ_int v_slater hv_slater_int]
      let t : ℝ := min (1 / 2) ((r' - φ v) / (2 * (φ v_slater - φ v)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
      have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hgt := hφ_int _ (hseg t ht0 ht1)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hgt
      have ht_le : t ≤ (r' - φ v) / (2 * (φ v_slater - φ v)) := min_le_right _ _
      have hmul : t * (φ v_slater - φ v) ≤ (r' - φ v) / 2 := by
        have := mul_le_mul_of_nonneg_right ht_le (le_of_lt hpos)
        have hsimp : (r' - φ v) / (2 * (φ v_slater - φ v)) * (φ v_slater - φ v) = (r' - φ v) / 2 := by
          field_simp [ne_of_gt hpos]
        linarith
      linarith
    -- Since 0 ∈ F_V and F_V is a cone, r' ≤ 0 and φ ≥ 0 on F_V
    have hr'_le : r' ≤ 0 := by
      have h0 : (0 : V) ∈ F_V := fun j => by simp [LorentzCone]
      have := hφ_F 0 h0
      simpa using this
    have hφ_nonneg : ∀ v ∈ F_V, 0 ≤ φ v := by
      intro v hv
      by_contra hlt
      have hlt' : φ v < 0 := lt_of_not_ge hlt
      let t : ℝ := (r' - 1) / φ v
      have ht0 : 0 ≤ t := div_nonneg_of_nonpos (by linarith) (le_of_lt hlt')
      have htv := hφ_F (t • v) (hF_V_smul v hv t ht0)
      rw [map_smul, smul_eq_mul] at htv
      have hsimp : t * φ v = r' - 1 := div_mul_cancel₀ (r' - 1) (ne_of_gt (neg_pos.mpr hlt') |> fun h => by linarith)
      linarith
    -- Riesz representation in V: φ(v) = inner ℝ w_V v for some w_V ∈ V
    let w_V : V := (InnerProductSpace.toDual ℝ V).symm φ
    have hφ_eq : ∀ v : V, φ v = inner ℝ w_V v := fun v => by
      simp [w_V]
    let w₀ : Fin m → ℝ × (Fin 2 → ℝ) := Φ.symm w_V.1
    have hw₀_inner : ∀ v : V, φ v = ∑ j : Fin m, lorentzInner (Φ.symm v.1 j) (w₀ j) := by
      intro v
      rw [hφ_eq v]
      change inner ℝ w_V.1 v.1 = _
      have h1 : inner ℝ w_V.1 v.1 = inner ℝ (Φ (Φ.symm w_V.1)) (Φ (Φ.symm v.1)) := by
        rw [Φ.apply_symm_apply, Φ.apply_symm_apply]
      rw [h1, inner_l3ProdToEucl]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w₀, lorentzInner, Fin.sum_univ_two]; ring
    -- Self-duality of V_j ∩ L₃ implies w₀ j ∈ L₃ for every j!
    have hw₀_cone : ∀ j, w₀ j ∈ LorentzCone 2 := by
      intro j
      have hw₀_Vj : w₀ j ∈ Vj j := by
        have := w_V.2; rw [← Φ.apply_symm_apply w_V.1, hmemV] at this; exact this j
      refine hVj_selfdual j (w₀ j) hw₀_Vj fun a haVj haL3 => ?_
      let u_a : Fin m → ℝ × (Fin 2 → ℝ) := Pi.single j a
      have hu_a_V : Φ u_a ∈ V := (hmemV u_a).mpr fun k => by
        by_cases hk : k = j
        · subst hk; simpa [u_a] using haVj
        · simp [u_a, Pi.single_eq_of_ne hk]
      let v_a : V := ⟨Φ u_a, hu_a_V⟩
      have hv_a_F : v_a ∈ F_V := fun k => by
        simp only [v_a, LinearEquiv.symm_apply_apply]
        by_cases hk : k = j
        · subst hk; simpa [u_a] using haL3
        · simp [u_a, Pi.single_eq_of_ne hk, LorentzCone]
      have h0 := hφ_nonneg v_a hv_a_F
      rw [hw₀_inner v_a] at h0
      simp only [v_a, LinearEquiv.symm_apply_apply] at h0
      rw [Finset.sum_eq_single j] at h0
      · have hcomm : lorentzInner (u_a j) (w₀ j) = lorentzInner (w₀ j) a := by
          simp only [u_a, Pi.single_eq_same, lorentzInner, Fin.sum_univ_two]; ring
        linarith
      · intro k _ hkj; simp [u_a, Pi.single_eq_of_ne hkj, lorentzInner]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    -- Now show φ is an affine multiple λ * (g - c) on L_V with λ > 0
    let v_min : V := ⟨Φ u_min, (hmemV u_min).mpr fun j => hC_sub_Vj j u_min hu_min_C⟩
    have hv_min_L : v_min ∈ L_V := by
      show Φ.symm v_min.1 ∈ L
      simp only [v_min, LinearEquiv.symm_apply_apply]
      rw [hC_eq] at hu_min_C; exact hu_min_C.1
    have hv_min_F : v_min ∈ F_V := fun j => by
      simp only [v_min, LinearEquiv.symm_apply_apply]
      rw [hC_eq] at hu_min_C; exact hu_min_C.2 j
    rcases hbelow with ⟨v_neg, hv_neg_L, hv_neg_lt⟩
    -- Direction d₀ = v_min - v_neg satisfies g.linear (Φ.symm d₀.1) > 0
    let g_lin : V →ₗ[ℝ] ℝ := g.linear.comp (Φ.symm.toLinearMap.comp V.subtype)
    have hg_diff : ∀ v₁ v₂ : V, g (Φ.symm v₁.1) - g (Φ.symm v₂.1) = g_lin (v₁ - v₂) := by
      intro v₁ v₂
      have h1 := g.map_vadd (Φ.symm v₂.1) (Φ.symm (v₁ - v₂).1)
      have h2 : Φ.symm (v₁ - v₂).1 +ᵥ Φ.symm v₂.1 = Φ.symm v₁.1 := by
        simp [vadd_eq_add, map_sub]
      rw [h2] at h1
      simp only [g_lin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
        vadd_eq_add] at h1 ⊢
      linarith
    have hL_V_shift : ∀ v₁ ∈ L_V, ∀ v₂ ∈ L_V, ∀ v₃ ∈ L_V, ∀ t : ℝ,
        v₁ + t • (v₂ - v₃) ∈ L_V := by
      intro v₁ hv₁ v₂ hv₂ v₃ hv₃ t
      show Φ.symm (v₁ + t • (v₂ - v₃)).1 ∈ L
      have heq : Φ.symm (v₁ + t • (v₂ - v₃)).1 =
          t • (Φ.symm v₂.1 -ᵥ Φ.symm v₃.1) +ᵥ Φ.symm v₁.1 := by
        simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub,
          vadd_eq_add, vsub_eq_sub, map_add, map_smul, map_sub]
        exact add_comm _ _
      rw [heq]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem L.direction t (AffineSubspace.vsub_mem_direction hv₂ hv₃)) hv₁
    have hker : ∀ v₁ ∈ L_V, ∀ v₂ ∈ L_V, g_lin (v₁ - v₂) = 0 → φ (v₁ - v₂) = 0 := by
      intro v₁ hv₁ v₂ hv₂ hg0
      by_contra hne
      let d := v₁ - v₂
      let t : ℝ := (r' + 1 - φ v_neg) / φ d
      have hv_mem : v_neg + t • d ∈ H := by
        refine ⟨hL_V_shift v_neg hv_neg_L v₁ hv₁ v₂ hv₂ t, ?_⟩
        have hdiff := hg_diff (v_neg + t • d) v_neg
        simp only [add_sub_cancel_left, map_smul, smul_eq_mul, d, hg0, mul_zero] at hdiff
        linarith
      have hle := hφ_H _ hv_mem
      rw [map_add, map_smul, smul_eq_mul] at hle
      have hmul : t * φ d = r' + 1 - φ v_neg := div_mul_cancel₀ _ hne
      linarith
    let d₀ : V := v_min - v_neg
    have hd₀_pos : 0 < g_lin d₀ := by
      have := hg_diff v_min v_neg
      have hmin_eq : g (Φ.symm v_min.1) = c := by simp [v_min, c]
      linarith
    let lam : ℝ := φ d₀ / g_lin d₀
    -- For every v ∈ L_V: φ(v) - φ(v_min) = lam * (g(Φ.symm v.1) - c)
    have hφ_aff : ∀ v ∈ L_V, φ v - φ v_min = lam * (g (Φ.symm v.1) - c) := by
      intro v hv
      let α : ℝ := g_lin (v - v_min) / g_lin d₀
      let v' : V := v_min + α • d₀
      have hv'_L : v' ∈ L_V := hL_V_shift v_min hv_min_L v_min hv_min_L v_neg hv_neg_L α
      have hsub : v - v' = (v - v_min) - α • d₀ := by simp only [v']; abel
      have hker0 : g_lin (v - v') = 0 := by
        rw [hsub, map_sub, map_smul, smul_eq_mul]
        have : α * g_lin d₀ = g_lin (v - v_min) := div_mul_cancel₀ _ (ne_of_gt hd₀_pos)
        linarith
      have hφ0 := hker v hv v' hv'_L hker0
      rw [hsub, map_sub, map_sub, map_smul, smul_eq_mul] at hφ0
      have hg_v : g_lin (v - v_min) = g (Φ.symm v.1) - c := by
        have := hg_diff v v_min
        have hmin_eq : g (Φ.symm v_min.1) = c := by simp [v_min, c]
        linarith
      have hcalc : α * φ d₀ = lam * (g (Φ.symm v.1) - c) := by
        simp only [α, lam, hg_v]; field_simp [ne_of_gt hd₀_pos]
      linarith
    -- Show φ(v_min) = 0 and lam > 0
    have hφ_vmin_le : φ v_min ≤ r' := by
      by_contra hgt
      have hgt' : r' < φ v_min := lt_of_not_ge hgt
      -- Approach v_min from v_neg: v_min - t • d₀ ∈ H for every t > 0
      have hmemH : ∀ t : ℝ, 0 < t → v_min + (-t) • d₀ ∈ H := by
        intro t ht
        refine ⟨hL_V_shift v_min hv_min_L v_min hv_min_L v_neg hv_neg_L (-t), ?_⟩
        have := hg_diff (v_min + (-t) • d₀) v_min
        have hmin_eq : g (Φ.symm v_min.1) = c := by simp [v_min, c]
        simp only [add_sub_cancel_left, map_smul, smul_eq_mul] at this
        nlinarith
      have hlim : ∀ t : ℝ, 0 < t → φ v_min - t * φ d₀ ≤ r' := by
        intro t ht
        have := hφ_H _ (hmemH t ht)
        rw [map_add, map_smul, neg_smul, smul_eq_mul] at this
        linarith
      -- Pick small t > 0 so t * |φ d₀| < (φ v_min - r') / 2
      let t : ℝ := (φ v_min - r') / (2 * (|φ d₀| + 1))
      have ht : 0 < t := div_pos (by linarith) (by positivity)
      have hle := hlim t ht
      have hbound : t * φ d₀ ≤ t * (|φ d₀| + 1) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by linarith)) (le_of_lt ht)
      have hsimp : t * (|φ d₀| + 1) = (φ v_min - r') / 2 := by
        simp only [t]; field_simp [show |φ d₀| + 1 ≠ 0 by positivity]
      linarith
    have hφ_vmin_0 : φ v_min = 0 :=
      le_antisymm (le_trans hφ_vmin_le hr'_le) (hφ_nonneg v_min hv_min_F)
    have hr'_0 : r' = 0 := le_antisymm hr'_le (by linarith)
    have hv_slater_L : v_slater ∈ L_V := by
      show Φ.symm v_slater.1 ∈ L
      simp only [v_slater, LinearEquiv.symm_apply_apply]
      rw [hC_eq] at hu_slater_C; exact hu_slater_C.1
    have hφ_slater_pos : 0 < φ v_slater := by linarith [hφ_int v_slater hv_slater_int]
    have hlam_pos : 0 < lam := by
      have h1 := hφ_aff v_slater hv_slater_L
      rw [hφ_vmin_0, sub_zero] at h1
      have hg_slater : c ≤ g (Φ.symm v_slater.1) := by
        simpa [v_slater] using hg_ge u_slater hu_slater_C
      have hg_pos : 0 ≤ g (Φ.symm v_slater.1) - c := sub_nonneg.mpr hg_slater
      by_contra hle
      have : lam * (g (Φ.symm v_slater.1) - c) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hle) hg_pos
      linarith
    refine ⟨c, fun j => lam⁻¹ • w₀ j, hc0,
      fun j => L3_smul_mem (inv_nonneg.mpr (le_of_lt hlam_pos)) (hw₀_cone j), fun u hu => ?_⟩
    let v : V := ⟨Φ u, (hmemV u).mpr fun j => hC_sub_Vj j u hu⟩
    have hv_L : v ∈ L_V := by
      show Φ.symm v.1 ∈ L; simp only [v, LinearEquiv.symm_apply_apply]
      rw [hC_eq] at hu; exact hu.1
    have h1 := hφ_aff v hv_L
    rw [hφ_vmin_0, sub_zero, hw₀_inner v] at h1
    simp only [v, LinearEquiv.symm_apply_apply] at h1
    have hsum_scale : ∑ j : Fin m, lorentzInner (u j) (lam⁻¹ • w₀ j) =
        lam⁻¹ * ∑ j : Fin m, lorentzInner (u j) (w₀ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [lorentzInner, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum_scale, h1]
    field_simp [ne_of_gt hlam_pos]
    ring
  · -- g(Φ.symm v.1) ≥ c on all of L_V; since g(u_min) = c and L_V is affine, g ≡ c on L_V!
    push_neg at hbelow
    refine ⟨c, 0, hc0, fun _ => by simp [LorentzCone], fun u hu => ?_⟩
    have hsum0 : ∑ j : Fin m, lorentzInner (u j) ((0 : Fin m → ℝ × (Fin 2 → ℝ)) j) = 0 := by
      simp [lorentzInner]
    rw [hsum0, zero_add]
    let v : V := ⟨Φ u, (hmemV u).mpr fun j => hC_sub_Vj j u hu⟩
    let v_min : V := ⟨Φ u_min, (hmemV u_min).mpr fun j => hC_sub_Vj j u_min hu_min_C⟩
    have hv_L : v ∈ L_V := by
      show Φ.symm v.1 ∈ L; simp only [v, LinearEquiv.symm_apply_apply]
      rw [hC_eq] at hu; exact hu.1
    have hv_min_L : v_min ∈ L_V := by
      show Φ.symm v_min.1 ∈ L; simp only [v_min, LinearEquiv.symm_apply_apply]
      rw [hC_eq] at hu_min_C; exact hu_min_C.1
    -- Reflection 2 v_min - v also lies in L_V, so g(2 u_min - u) ≥ c ⇒ g u ≤ c
    let v_refl : V := (2 : ℝ) • v_min - v
    have hv_refl_L : v_refl ∈ L_V := by
      show Φ.symm v_refl.1 ∈ L
      have heq : Φ.symm v_refl.1 = (1 : ℝ) • (u_min -ᵥ u) +ᵥ u_min := by
        have h1 : Φ.symm v_refl.1 = (2 : ℝ) • u_min - u := by
          simp only [v_refl, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
            v_min, v, LinearEquiv.symm_apply_apply]
        rw [h1, vadd_eq_add, vsub_eq_sub, one_smul, two_smul]
        abel
      rw [heq]
      rw [hC_eq] at hu hu_min_C
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem L.direction 1 (AffineSubspace.vsub_mem_direction hu_min_C.1 hu.1))
        hu_min_C.1
    have hrefl_ge : c ≤ g (Φ.symm v_refl.1) := hbelow v_refl hv_refl_L
    have hrefl_val : g (Φ.symm v_refl.1) = 2 * c - g u := by
      have heq : Φ.symm v_refl.1 = (u_min - u) +ᵥ u_min := by
        have h1 : Φ.symm v_refl.1 = (2 : ℝ) • u_min - u := by
          simp only [v_refl, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul,
            v_min, v, LinearEquiv.symm_apply_apply]
        rw [h1, vadd_eq_add, two_smul]
        abel
      rw [heq, g.map_vadd]
      have hdiff : g u - g u_min = g.linear (u - u_min) := by
        have := g.map_vadd u_min (u - u_min)
        simp only [vadd_eq_add, sub_add_cancel] at this
        linarith
      have hneg : g.linear (u_min - u) = -(g.linear (u - u_min)) := by
        rw [← map_neg, neg_sub]
      simp only [vadd_eq_add, c] at hdiff ⊢
      linarith
    linarith [hg_ge u hu]

/-! ## 4. Fawzi's Theorem (`rank_SOC(A_n) → ∞`) — Complete Self-Contained Proof -/

/-- Orthogonal ray uniqueness in `L₃`: if `p, q ∈ L₃` are nonzero and `⟨p, q⟩ = 0`,
then `p.2 / p.1 = -(q.2 / q.1)` (so `q` uniquely determines the direction of `p`). -/
lemma lorentzInner_eq_zero_dir {p q : ℝ × (Fin 2 → ℝ)}
    (hp : p ∈ LorentzCone 2) (hq : q ∈ LorentzCone 2)
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hzero : lorentzInner p q = 0) :
    0 < p.1 ∧ 0 < q.1 ∧ (∀ k : Fin 2, p.2 k / p.1 = -(q.2 k / q.1)) := by
  rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two] at hp hq
  have hp_nn : 0 ≤ p.1 := le_trans (Real.sqrt_nonneg _) hp
  have hq_nn : 0 ≤ q.1 := le_trans (Real.sqrt_nonneg _) hq
  have hp_sq : (p.2 0) ^ 2 + (p.2 1) ^ 2 ≤ p.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (p.2 0) ^ 2 + (p.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((p.2 0) ^ 2 + (p.2 1) ^ 2)]
  have hq_sq : (q.2 0) ^ 2 + (q.2 1) ^ 2 ≤ q.1 ^ 2 := by
    have := Real.sq_sqrt (by positivity : 0 ≤ (q.2 0) ^ 2 + (q.2 1) ^ 2)
    nlinarith [Real.sqrt_nonneg ((q.2 0) ^ 2 + (q.2 1) ^ 2)]
  have hpt : 0 < p.1 := by
    by_contra hle
    have h0 : p.1 = 0 := le_antisymm (le_of_not_gt hle) hp_nn
    have hp0' : p.2 0 = 0 := by nlinarith [sq_nonneg (p.2 0), sq_nonneg (p.2 1)]
    have hp1' : p.2 1 = 0 := by nlinarith [sq_nonneg (p.2 0), sq_nonneg (p.2 1)]
    exact hp0 (Prod.ext h0 (funext fun k => by fin_cases k <;> assumption))
  have hqt : 0 < q.1 := by
    by_contra hle
    have h0 : q.1 = 0 := le_antisymm (le_of_not_gt hle) hq_nn
    have hq0' : q.2 0 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
    have hq1' : q.2 1 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
    exact hq0 (Prod.ext h0 (funext fun k => by fin_cases k <;> assumption))
  refine ⟨hpt, hqt, fun k => ?_⟩
  simp only [lorentzInner, Fin.sum_univ_two] at hzero
  have hsum : (p.2 0 / p.1 + q.2 0 / q.1) ^ 2 + (p.2 1 / p.1 + q.2 1 / q.1) ^ 2 ≤ 0 := by
    have h1 : (p.2 0 / p.1) ^ 2 + (p.2 1 / p.1) ^ 2 ≤ 1 := by
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hpt)]; exact hp_sq
    have h2 : (q.2 0 / q.1) ^ 2 + (q.2 1 / q.1) ^ 2 ≤ 1 := by
      rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hqt)]; exact hq_sq
    have h3 : (p.2 0 / p.1) * (q.2 0 / q.1) + (p.2 1 / p.1) * (q.2 1 / q.1) = -1 := by
      field_simp [ne_of_gt hpt, ne_of_gt hqt]
      linarith
    nlinarith
  have h0eq : p.2 0 / p.1 = -(q.2 0 / q.1) := by
    have : p.2 0 / p.1 + q.2 0 / q.1 = 0 := by
      nlinarith [sq_nonneg (p.2 0 / p.1 + q.2 0 / q.1), sq_nonneg (p.2 1 / p.1 + q.2 1 / q.1)]
    linarith
  have h1eq : p.2 1 / p.1 = -(q.2 1 / q.1) := by
    have : p.2 1 / p.1 + q.2 1 / q.1 = 0 := by
      nlinarith [sq_nonneg (p.2 0 / p.1 + q.2 0 / q.1), sq_nonneg (p.2 1 / p.1 + q.2 1 / q.1)]
    linarith
  fin_cases k
  · exact h0eq
  · exact h1eq

/-- Recursive size threshold `fawziBound 0 = 3`, `fawziBound (m + 1) = (fawziBound m)^2`. -/
def fawziBound : ℕ → ℕ
  | 0 => 3
  | m + 1 => (fawziBound m) ^ 2

lemma fawziBound_ge_three (m : ℕ) : 3 ≤ fawziBound m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => simp only [fawziBound]; nlinarith

/-- Key Fawzi induction: no set `S` of size `≥ fawziBound m` admits an `L₃^m` factorization
whose zero pattern on `S × {(a, b) ∈ S² | a < b}` is `i ∈ {a, b}`. -/
lemma fawzi_no_factorization_on_subset {n : ℕ} (m : ℕ) :
    ∀ (S : Finset (Fin n)), fawziBound m ≤ S.card →
    ∀ (p : Fin n → Fin m → ℝ × (Fin 2 → ℝ))
      (q : { e : Fin n × Fin n // e.1 < e.2 } → Fin m → ℝ × (Fin 2 → ℝ)),
      (∀ i l, p i l ∈ LorentzCone 2) →
      (∀ e l, q e l ∈ LorentzCone 2) →
      (∀ i ∈ S, ∀ e : { e : Fin n × Fin n // e.1 < e.2 }, e.1.1 ∈ S → e.1.2 ∈ S →
        (∑ l : Fin m, lorentzInner (p i l) (q e l) = 0 ↔ i = e.1.1 ∨ i = e.1.2)) →
      False := by
  induction m with
  | zero =>
    intro S hS p q _ _ hpat
    have h3 : 2 < S.card := by have := fawziBound_ge_three 0; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hS2 : (S.erase a |>.erase b).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
      have h2 : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      have h3' : ((S.erase a).erase b).card = (S.erase a).card - 1 := Finset.card_erase_of_mem h2
      omega
    rcases hS2 with ⟨c, hc⟩
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcS : c ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h0 := (hpat c hcS ⟨(a, b), hlt⟩ ha hb).mp (by simp)
      rcases h0 with rfl | rfl <;> contradiction
    · have h0 := (hpat c hcS ⟨(b, a), hgt⟩ hb ha).mp (by simp)
      rcases h0 with rfl | rfl <;> contradiction
  | succ m ih =>
    intro S hS p q hp hq hpat
    let n₀ := fawziBound m
    have hn₀_pos : 1 ≤ n₀ := le_trans (by norm_num) (fawziBound_ge_three m)
    -- Every coordinate 0 term vanishes on incidences i ∈ {a, b}
    have hzero0 : ∀ e : { e : Fin n × Fin n // e.1 < e.2 }, e.1.1 ∈ S → e.1.2 ∈ S →
        lorentzInner (p e.1.1 0) (q e 0) = 0 ∧ lorentzInner (p e.1.2 0) (q e 0) = 0 := by
      intro e ha hb
      have hnn : ∀ i l, 0 ≤ lorentzInner (p i l) (q e l) := fun i l =>
        lorentzInner_nonneg_L3 (hp i l) (hq e l)
      have hsum_a : ∑ l : Fin (m + 1), lorentzInner (p e.1.1 l) (q e l) = 0 :=
        (hpat e.1.1 ha e ha hb).mpr (Or.inl rfl)
      have hsum_b : ∑ l : Fin (m + 1), lorentzInner (p e.1.2 l) (q e l) = 0 :=
        (hpat e.1.2 hb e ha hb).mpr (Or.inr rfl)
      exact ⟨(Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn e.1.1 l)).mp hsum_a 0 (Finset.mem_univ 0),
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => hnn e.1.2 l)).mp hsum_b 0 (Finset.mem_univ 0)⟩
    -- Partition S by direction of p i 0
    let dir : Fin n → Option (Fin 2 → ℝ) := fun i =>
      if p i 0 = 0 then none else some (fun k => (p i 0).2 k / (p i 0).1)
    -- Find C ⊆ S with C.card ≥ n₀ such that lorentzInner (p i 0) (q e 0) = 0 on all of C × C^{(2)}
    have hC_exists : ∃ C ⊆ S, n₀ ≤ C.card ∧
        ∀ i ∈ C, ∀ e : { e : Fin n × Fin n // e.1 < e.2 }, e.1.1 ∈ C → e.1.2 ∈ C →
          lorentzInner (p i 0) (q e 0) = 0 := by
      by_cases hfiber : ∃ d : Option (Fin 2 → ℝ), n₀ ≤ (S.filter (fun i => dir i = d)).card
      · rcases hfiber with ⟨d, hd⟩
        refine ⟨S.filter (fun i => dir i = d), Finset.filter_subset _ _, hd, ?_⟩
        intro i hi e ha hb
        have haS : e.1.1 ∈ S := Finset.filter_subset _ _ ha
        have hbS : e.1.2 ∈ S := Finset.filter_subset _ _ hb
        have hza := (hzero0 e haS hbS).1
        have hdi : dir i = d := (Finset.mem_filter.mp hi).2
        have hda : dir e.1.1 = d := (Finset.mem_filter.mp ha).2
        cases d with
        | none =>
          have hpi0 : p i 0 = 0 := by
            simp only [dir] at hdi; split_ifs at hdi with h; exact h
          simp [hpi0, lorentzInner]
        | some v =>
          have hpi_ne : p i 0 ≠ 0 := by
            simp only [dir] at hdi; split_ifs at hdi with h; exact h
          have hpa_ne : p e.1.1 0 ≠ 0 := by
            simp only [dir] at hda; split_ifs at hda with h; exact h
          have hpi_dir : (fun k => (p i 0).2 k / (p i 0).1) = v := by
            simp only [dir, hpi_ne, ↓reduceIte, Option.some.injEq] at hdi; exact hdi
          have hpa_dir : (fun k => (p e.1.1 0).2 k / (p e.1.1 0).1) = v := by
            simp only [dir, hpa_ne, ↓reduceIte, Option.some.injEq] at hda; exact hda
          -- p i 0 = ((p i 0).1 / (p e.1.1 0).1) • p e.1.1 0
          have hpa_t : (p e.1.1 0).1 ≠ 0 := by
            intro h0
            have hcone := hp e.1.1 0
            rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two, h0] at hcone
            have hsq : ((p e.1.1 0).2 0) ^ 2 + ((p e.1.1 0).2 1) ^ 2 ≤ 0 := by
              have := Real.sq_sqrt (by positivity : 0 ≤ ((p e.1.1 0).2 0) ^ 2 + ((p e.1.1 0).2 1) ^ 2)
              nlinarith [Real.sqrt_nonneg (((p e.1.1 0).2 0) ^ 2 + ((p e.1.1 0).2 1) ^ 2)]
            have hpa0 : (p e.1.1 0).2 0 = 0 := by
              nlinarith [sq_nonneg ((p e.1.1 0).2 0), sq_nonneg ((p e.1.1 0).2 1)]
            have hpa1 : (p e.1.1 0).2 1 = 0 := by
              nlinarith [sq_nonneg ((p e.1.1 0).2 0), sq_nonneg ((p e.1.1 0).2 1)]
            exact hpa_ne (Prod.ext h0 (funext fun k => by fin_cases k <;> assumption))
          have hpi_t : (p i 0).1 ≠ 0 := by
            intro h0
            have hcone := hp i 0
            rw [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two, h0] at hcone
            have hsq : ((p i 0).2 0) ^ 2 + ((p i 0).2 1) ^ 2 ≤ 0 := by
              have := Real.sq_sqrt (by positivity : 0 ≤ ((p i 0).2 0) ^ 2 + ((p i 0).2 1) ^ 2)
              nlinarith [Real.sqrt_nonneg (((p i 0).2 0) ^ 2 + ((p i 0).2 1) ^ 2)]
            have hpi0 : (p i 0).2 0 = 0 := by
              nlinarith [sq_nonneg ((p i 0).2 0), sq_nonneg ((p i 0).2 1)]
            have hpi1 : (p i 0).2 1 = 0 := by
              nlinarith [sq_nonneg ((p i 0).2 0), sq_nonneg ((p i 0).2 1)]
            exact hpi_ne (Prod.ext h0 (funext fun k => by fin_cases k <;> assumption))
          have hscale : p i 0 = ((p i 0).1 / (p e.1.1 0).1) • p e.1.1 0 := by
            refine Prod.ext (by simp [div_mul_cancel₀ _ hpa_t]) (funext fun k => ?_)
            have hk : (p i 0).2 k / (p i 0).1 = (p e.1.1 0).2 k / (p e.1.1 0).1 := by
              rw [congrFun hpi_dir k, congrFun hpa_dir k]
            simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
            field_simp [hpa_t, hpi_t] at hk ⊢
            linarith
          rw [hscale]
          have hlin : lorentzInner (((p i 0).1 / (p e.1.1 0).1) • p e.1.1 0) (q e 0) =
              ((p i 0).1 / (p e.1.1 0).1) * lorentzInner (p e.1.1 0) (q e 0) := by
            simp only [lorentzInner, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd,
              Pi.smul_apply, smul_eq_mul]; ring
          rw [hlin, hza, mul_zero]
      · -- Every fiber has size < n₀, so ≥ n₀ distinct `some` directions exist!
        push_neg at hfiber
        let S_nz := S.filter (fun i => dir i ≠ none)
        have hnone_lt : (S.filter (fun i => dir i = none)).card < n₀ := hfiber none
        have hS_split : S.card = S_nz.card + (S.filter (fun i => dir i = none)).card := by
          have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun i => dir i = none)
          change (S.filter (fun i => dir i = none)).card + S_nz.card = S.card at h
          omega
        let imgs := S_nz.image dir
        have hsum_fib : S_nz.card = ∑ d ∈ imgs, (S_nz.filter (fun i => dir i = d)).card := by
          rw [Finset.card_eq_sum_card_image dir S_nz]
        have hfib_le : ∀ d ∈ imgs, (S_nz.filter (fun i => dir i = d)).card ≤ n₀ - 1 := by
          intro d _
          have hsub : S_nz.filter (fun i => dir i = d) ⊆ S.filter (fun i => dir i = d) := by
            intro i hi
            rw [Finset.mem_filter] at hi ⊢
            exact ⟨(Finset.mem_filter.mp hi.1).1, hi.2⟩
          have := le_trans (Finset.card_le_card hsub) (Nat.le_sub_one_of_lt (hfiber d))
          exact this
        have hS_nz_le : S_nz.card ≤ imgs.card * (n₀ - 1) := by
          calc S_nz.card = ∑ d ∈ imgs, (S_nz.filter (fun i => dir i = d)).card := hsum_fib
            _ ≤ ∑ _d ∈ imgs, (n₀ - 1) := Finset.sum_le_sum hfib_le
            _ = imgs.card * (n₀ - 1) := by simp
        have himgs_ge : n₀ ≤ imgs.card := by
          have hS_ge : n₀ * n₀ ≤ S.card := by simpa [fawziBound, sq] using hS
          have h1 : n₀ * (n₀ - 1) < S_nz.card := by
            have : n₀ * n₀ = n₀ * (n₀ - 1) + n₀ := by
              cases n₀ with
              | zero => omega
              | succ k => simp [Nat.mul_succ, Nat.add_comm]
            omega
          by_contra hlt
          have hlt' : imgs.card ≤ n₀ - 1 := Nat.le_sub_one_of_lt (lt_of_not_ge hlt)
          have h2 : imgs.card * (n₀ - 1) ≤ (n₀ - 1) * (n₀ - 1) := Nat.mul_le_mul_right _ hlt'
          have h3 : (n₀ - 1) * (n₀ - 1) ≤ n₀ * (n₀ - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          omega
        -- Pick one representative i ∈ S_nz for each distinct direction d ∈ imgs
        have hrep : ∀ d : Option (Fin 2 → ℝ), d ∈ imgs → ∃ i ∈ S_nz, dir i = d := by
          intro d hd; exact Finset.mem_image.mp hd
        choose rep hrep_mem hrep_dir using hrep
        let C : Finset (Fin n) := imgs.attach.image fun d => rep d.1 d.2
        have hC_sub : C ⊆ S := by
          intro i hi
          rcases Finset.mem_image.mp hi with ⟨d, _, rfl⟩
          exact (Finset.mem_filter.mp (hrep_mem d.1 d.2)).1
        have hC_card : C.card = imgs.card := by
          rw [Finset.card_image_of_injective]
          · exact Finset.card_attach
          · intro d₁ d₂ heq
            dsimp only at heq
            have h1 := hrep_dir d₁.1 d₁.2
            have h2 := hrep_dir d₂.1 d₂.2
            rw [heq] at h1
            exact Subtype.ext (h1.symm.trans h2)
        have hC_inj : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → dir a ≠ dir b := by
          intro a ha b hb hab
          rcases Finset.mem_image.mp ha with ⟨d₁, _, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨d₂, _, rfl⟩
          rw [hrep_dir d₁.1 d₁.2, hrep_dir d₂.1 d₂.2]
          intro heq
          have hd : d₁ = d₂ := Subtype.ext heq
          subst hd; exact hab rfl
        have hC_nz : ∀ a ∈ C, p a 0 ≠ 0 := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨d, _, rfl⟩
          have hne := (Finset.mem_filter.mp (hrep_mem d.1 d.2)).2
          intro hp0; apply hne; simp [dir, hp0]
        refine ⟨C, hC_sub, by omega, fun i _ e ha hb => ?_⟩
        -- Since a, b ∈ C with a < b have p a 0 ≠ 0, p b 0 ≠ 0, dir a ≠ dir b, q e 0 MUST be 0!
        have hqe0 : q e 0 = 0 := by
          by_contra hqne
          have hza := (hzero0 e (hC_sub ha) (hC_sub hb)).1
          have hzb := (hzero0 e (hC_sub ha) (hC_sub hb)).2
          have hda := lorentzInner_eq_zero_dir (hp e.1.1 0) (hq e 0) (hC_nz _ ha) hqne hza
          have hdb := lorentzInner_eq_zero_dir (hp e.1.2 0) (hq e 0) (hC_nz _ hb) hqne hzb
          have hdir_eq : dir e.1.1 = dir e.1.2 := by
            simp only [dir, hC_nz _ ha, hC_nz _ hb, ↓reduceIte, Option.some.injEq]
            funext k; rw [hda.2.2 k, hdb.2.2 k]
          exact hC_inj _ ha _ hb (ne_of_lt e.2) hdir_eq
        simp [hqe0, lorentzInner]
    rcases hC_exists with ⟨C, hCS, hC_card, hC_zero0⟩
    -- Drop coordinate 0 and apply IH to C!
    refine ih C hC_card (fun i l => p i l.succ) (fun e l => q e l.succ)
      (fun i l => hp i l.succ) (fun e l => hq e l.succ) ?_
    intro i hi e ha hb
    have hfull := hpat i (hCS hi) e (hCS ha) (hCS hb)
    rw [Fin.sum_univ_succ, hC_zero0 i hi e ha hb, zero_add] at hfull
    exact hfull

lemma fawziSlackMatrix_eval (n : ℕ) (i : Fin n) (e : { p : Fin n × Fin n // p.1 < p.2 }) :
    fawziSlackMatrix n i e = (((i : ℝ) - (e.1.1 : ℝ)) * ((i : ℝ) - (e.1.2 : ℝ))) ^ 2 := by
  simp only [fawziSlackMatrix, fawziWitnessMat, fawziWitnessVec, momentMat, momentVec,
    frobInner, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  ring

theorem step_fawzi_soc_rank_unbounded_proved (m : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → ¬ HasL3Factorization (fawziSlackMatrix n) m := by
  refine ⟨fawziBound m, le_trans (by norm_num) (fawziBound_ge_three m), fun n hn hfac => ?_⟩
  rcases hfac with ⟨p, q, hp, hq, hM⟩
  refine fawzi_no_factorization_on_subset m (Finset.univ : Finset (Fin n))
    (by simpa using hn) p q hp hq ?_
  intro i _ e _ _
  rw [← hM i e, fawziSlackMatrix_eval]
  constructor
  · intro h
    have hprod : ((i : ℝ) - (e.1.1 : ℝ)) * ((i : ℝ) - (e.1.2 : ℝ)) = 0 := sq_eq_zero_iff.mp h
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left; exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp h1))
    · right; exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp h2))
  · rintro (rfl | rfl) <;> simp

/-! ## 5. Full Separation: `S₃ ∉ MIP-SOCP_{B=∞}` -/

/-- Inverse coordinates `Matrix (Fin 3) (Fin 3) ℝ → ℝ⁵` on trace-1 symmetric matrices. -/
def sym3ToR5 (X : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![X 0 0, X 1 1, X 0 1, X 0 2, X 1 2]

lemma sym3Trace1Map_sym3ToR5_momentCurve (t : ℝ) :
    sym3Trace1Map (sym3ToR5 (momentCurvePoint t)) = momentCurvePoint t := by
  have hden : 1 + t ^ 2 + t ^ 4 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym3Trace1Map, sym3Trace1Linear, sym3ToR5, momentCurvePoint, momentMat, momentVec, hden] <;>
    field_simp [hden] <;> ring

lemma momentCurvePoint_posSemidef (t : ℝ) : (momentCurvePoint t).PosSemidef := by
  have hden : (0 : ℝ) < 1 + t ^ 2 + t ^ 4 := by positivity
  have hden_ne : 1 + t ^ 2 + t ^ 4 ≠ 0 := ne_of_gt hden
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, momentCurvePoint, momentMat, momentVec, hden_ne] <;>
      try ring
  · have hq : dotProduct (star v) ((momentCurvePoint t).mulVec v) =
        (v 0 + t * v 1 + t ^ 2 * v 2) ^ 2 / (1 + t ^ 2 + t ^ 4) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three,
        momentCurvePoint, momentMat, momentVec, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, one_div, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      field_simp [hden_ne]
    rw [hq]
    exact div_nonneg (sq_nonneg _) (le_of_lt hden)

lemma fawziWitnessMat_posSemidef (a b : ℝ) : (fawziWitnessMat a b).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, fawziWitnessMat, fawziWitnessVec] <;> ring
  · have hq : dotProduct (star v) ((fawziWitnessMat a b).mulVec v) =
        (a * b * v 0 - (a + b) * v 1 + v 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three,
        fawziWitnessMat, fawziWitnessVec, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      ring
    rw [hq]
    exact sq_nonneg _

lemma frobInner_rank1_nonneg (w : Fin 3 → ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hX : X.PosSemidef) :
    0 ≤ frobInner (Matrix.of fun i j => w i * w j) X := by
  have h1 : frobInner (Matrix.of fun i j => w i * w j) X = dotProduct (star w) (X.mulVec w) := by
    simp only [frobInner, dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three,
      Matrix.of_apply]
    ring
  rw [h1]
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2 w

set_option maxHeartbeats 600000 in
/-- Core separation in `ℝ⁵`: `DensityMatrixS3_R5 ∉ MIP-SOCP_{B=∞}`. -/
lemma not_inMipSOCP_S3_R5 : ¬ InMipSOCP DensityMatrixS3_R5 := by
  rintro ⟨R, m, k, s_cont, A, hS3⟩
  -- Apply tower-of-variables reduction to each Lorentz cone factor r : Fin R
  choose Lr hLr_rev hLr_fwd using fun r : Fin R => lorentz_tower_linear (m r)
  -- Index all lifted L₃ cones by σ₁ := Σ r : Fin R, Fin (m r + 1)
  let e1 := Fintype.equivFin (Σ r : Fin R, Fin (m r + 1))
  let s1 : ℕ := Fintype.card (Σ r : Fin R, Fin (m r + 1))
  -- Total lifted L₃ cone count s'' = s1 + 2 * (5 + s_cont + s1) (tower + box slacks on x, z, w)
  let Nvar : ℕ := 5 + s_cont + s1
  let s'' : ℕ := s1 + 2 * Nvar
  -- For each (y : Fin k → ℤ) and (M : ℕ), define compact truncated projection S_{y, M}
  let box (M : ℕ) : Set (EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ)) :=
    { xz | (∀ j : Fin 5, |xz.1 j| ≤ (M : ℝ)) ∧ (∀ l : Fin s_cont, |xz.2 l| ≤ (M : ℝ)) }
  have hbox_compact : ∀ M : ℕ, IsCompact (box M) := by
    intro M
    have h1 : IsCompact { x : EuclideanSpace ℝ (Fin 5) | ∀ j : Fin 5, |x j| ≤ (M : ℝ) } := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · have heq : { x : EuclideanSpace ℝ (Fin 5) | ∀ j : Fin 5, |x j| ≤ (M : ℝ) } =
            ⋂ j : Fin 5, { x | |x j| ≤ (M : ℝ) } := by ext x; simp
        rw [heq]
        refine isClosed_iInter fun j => isClosed_le ?_ continuous_const
        exact continuous_abs.comp (PiLp.continuous_apply 2 _ j)
      · rw [Metric.isBounded_iff_subset_closedBall 0]
        refine ⟨Real.sqrt 5 * (M : ℝ), fun x hx => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
        have hsq : ∑ j : Fin 5, ‖x j‖ ^ 2 ≤ 5 * (M : ℝ) ^ 2 := by
          have : ∀ j : Fin 5, ‖x j‖ ^ 2 ≤ (M : ℝ) ^ 2 := fun j => by
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq.mpr (by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M)]; exact hx j)
          calc ∑ j : Fin 5, ‖x j‖ ^ 2 ≤ ∑ _j : Fin 5, (M : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => this j
            _ = 5 * (M : ℝ) ^ 2 := by simp
        calc Real.sqrt (∑ j : Fin 5, ‖x j‖ ^ 2)
            ≤ Real.sqrt (5 * (M : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt 5 * Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_mul (by norm_num) _
          _ = Real.sqrt 5 * (M : ℝ) := by rw [Real.sqrt_sq (Nat.cast_nonneg M)]
    have h2 : IsCompact { z : Fin s_cont → ℝ | ∀ l : Fin s_cont, |z l| ≤ (M : ℝ) } := by
      have heq : { z : Fin s_cont → ℝ | ∀ l : Fin s_cont, |z l| ≤ (M : ℝ) } =
          Set.pi Set.univ (fun _ => Set.Icc (-(M : ℝ)) (M : ℝ)) := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
      rw [heq]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    have hprod_eq : box M =
        { x : EuclideanSpace ℝ (Fin 5) | ∀ j : Fin 5, |x j| ≤ (M : ℝ) } ×ˢ
        { z : Fin s_cont → ℝ | ∀ l : Fin s_cont, |z l| ≤ (M : ℝ) } := by
      ext ⟨x, z⟩; rfl
    rw [hprod_eq]
    exact h1.prod h2
  let Qhat (y : Fin k → ℤ) : Set (EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ)) :=
    { xz | A (xz.1, intToReal y, xz.2) ∈ LorentzConeProd m }
  have hA_cont : Continuous fun xz : EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ) =>
      A (xz.1, intToReal (0 : Fin k → ℤ), xz.2) := by
    have hlin : Continuous A.linear := A.linear.continuous_of_finiteDimensional
    let f : EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ) →
        EuclideanSpace ℝ (Fin 5) × (Fin k → ℝ) × (Fin s_cont → ℝ) :=
      fun xz => (xz.1, intToReal 0, xz.2)
    have hf : Continuous f := Continuous.prodMk continuous_fst
      (Continuous.prodMk continuous_const continuous_snd)
    have hA_c : Continuous A := by
      have hfun : (A : _ → _) = fun p => A.linear (p - 0) + A 0 := by
        funext p; have := A.map_vadd 0 p; simpa [vadd_eq_add] using this
      rw [hfun]; fun_prop
    exact hA_c.comp hf
  have hQhat_closed : ∀ y : Fin k → ℤ, IsClosed (Qhat y) := by
    intro y
    have hA_c : Continuous A := by
      have hlin : Continuous A.linear := A.linear.continuous_of_finiteDimensional
      have hfun : (A : _ → _) = fun p => A.linear (p - 0) + A 0 := by
        funext p; have := A.map_vadd 0 p; simpa [vadd_eq_add] using this
      rw [hfun]; fun_prop
    have hf : Continuous fun xz : EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ) =>
        A (xz.1, intToReal y, xz.2) :=
      hA_c.comp (Continuous.prodMk continuous_fst (Continuous.prodMk continuous_const continuous_snd))
    have hcone_closed : IsClosed (LorentzConeProd m) := by
      have heq : LorentzConeProd m = ⋂ r : Fin R,
          { v : ∀ r : Fin R, ℝ × (Fin (m r) → ℝ) |
            Real.sqrt (∑ i : Fin (m r), ((v r).2 i) ^ 2) ≤ (v r).1 } := by
        ext v; simp [LorentzConeProd, LorentzCone]
      rw [heq]
      refine isClosed_iInter fun r => isClosed_le ?_ ((continuous_fst).comp (continuous_apply r))
      refine Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ => ?_)
      exact ((continuous_apply i).comp ((continuous_snd).comp (continuous_apply r))).pow 2
    exact hcone_closed.preimage hf
  let S_trunc (y : Fin k → ℤ) (M : ℕ) : Set (EuclideanSpace ℝ (Fin 5)) :=
    Prod.fst '' (Qhat y ∩ box M)
  have hS_trunc_closed : ∀ y M, IsClosed (S_trunc y M) := fun y M =>
    (((hbox_compact M).inter_left (hQhat_closed y)).image continuous_fst).isClosed
  -- Moment curve γ : [0, 1] → DensityMatrixS3_R5
  let γ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t => sym3ToR5 (momentCurvePoint t)
  have hγ_cont : Continuous γ := by
    have hbase : Continuous fun t : ℝ => (1 + t ^ 2 + t ^ 4)⁻¹ :=
      Continuous.inv₀ (by fun_prop) (fun t => by positivity)
    rw [continuous_iff_continuousAt]
    intro t
    have hcoords : ∀ i : Fin 5, Continuous fun s : ℝ => γ s i := by
      intro i
      fin_cases i <;>
        simp only [γ, sym3ToR5, momentCurvePoint, momentMat, momentVec,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, one_div,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons] <;>
        fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).continuousAt.comp
      (continuous_pi hcoords).continuousAt
  have hγ_mem : ∀ t : ℝ, γ t ∈ DensityMatrixS3_R5 := by
    intro t
    show (sym3Trace1Map (γ t)).PosSemidef
    rw [sym3Trace1Map_sym3ToR5_momentCurve]
    exact momentCurvePoint_posSemidef t
  -- Cover Set.Icc (0 : ℝ) 1 by countably many closed sets F_{y, M} = {t ∈ [0, 1] | γ t ∈ S_trunc y M}
  have hcover : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) =
      ⋃ p : (Fin k → ℤ) × ℕ, { t : Set.Icc (0 : ℝ) 1 | γ t.1 ∈ S_trunc p.1 p.2 } := by
    ext t
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
    have hmem : γ t.1 ∈ DensityMatrixS3_R5 := hγ_mem t.1
    rw [hS3] at hmem
    rcases hmem with ⟨y, z, hz⟩
    let M : ℕ := Nat.ceil (1 + (∑ j : Fin 5, |γ t.1 j|) + (∑ l : Fin s_cont, |z l|))
    refine ⟨(y, M), (γ t.1, z), ⟨hz, ?_, ?_⟩, rfl⟩
    · intro j
      have h1 : |γ t.1 j| ≤ ∑ i : Fin 5, |γ t.1 i| :=
        Finset.single_le_sum (f := fun i : Fin 5 => |γ t.1 i|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ l : Fin s_cont, |z l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact le_trans (by linarith) (Nat.le_ceil _)
    · intro l
      have h1 : |z l| ≤ ∑ i : Fin s_cont, |z i| :=
        Finset.single_le_sum (f := fun i : Fin s_cont => |z i|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ l)
      have h2 : 0 ≤ ∑ j : Fin 5, |γ t.1 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact le_trans (by linarith) (Nat.le_ceil _)
  -- Baire category on the complete metric space Set.Icc (0 : ℝ) 1
  have hbaire : ∃ p : (Fin k → ℤ) × ℕ,
      (interior { t : Set.Icc (0 : ℝ) 1 | γ t.1 ∈ S_trunc p.1 p.2 }).Nonempty := by
    by_contra hall
    push_neg at hall
    have hEmpty : interior (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = ∅ := by
      rw [hcover]
      refine interior_iUnion_of_isClosed ?_ ?_
      · intro p
        exact (hS_trunc_closed p.1 p.2).preimage (hγ_cont.comp continuous_subtype_val)
      · intro p
        have hcl : IsClosed { t : Set.Icc (0 : ℝ) 1 | γ t.1 ∈ S_trunc p.1 p.2 } :=
          (hS_trunc_closed p.1 p.2).preimage (hγ_cont.comp continuous_subtype_val)
        rw [IsNowhereDense, hcl.closure_eq]
        exact hall p
    rw [interior_univ] at hEmpty
    have hne : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Nonempty :=
      ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, trivial⟩
    exact hne.ne_empty hEmpty
  rcases hbaire with ⟨⟨ystar, Mstar⟩, ⟨t₀, ht₀_int⟩⟩
  -- Extract open interval (a, b) ⊆ [0, 1] with a < b such that ∀ t ∈ (a, b), γ t ∈ S_trunc ystar Mstar
  rcases Metric.isOpen_iff.mp isOpen_interior t₀ ht₀_int with ⟨δ, hδ_pos, hball⟩
  let a : ℝ := max 0 (t₀.1 - δ / 2)
  let b : ℝ := min 1 (t₀.1 + δ / 2)
  have hab : a < b := by
    have h0 : (0 : ℝ) ≤ t₀.1 := t₀.2.1
    have h1 : t₀.1 ≤ 1 := t₀.2.2
    simp only [a, b, max_lt_iff, lt_min_iff]
    exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have harc : ∀ t ∈ Set.Ioo a b, γ t ∈ S_trunc ystar Mstar := by
    intro t ⟨hta, htb⟩
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans (le_max_left _ _) (le_of_lt hta), le_trans (le_of_lt htb) (min_le_left _ _)⟩
    have hdist : dist (⟨t, ht_icc⟩ : Set.Icc (0 : ℝ) 1) t₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have ha2 : t₀.1 - δ / 2 < t := lt_of_le_of_lt (le_max_right _ _) hta
      have hb2 : t < t₀.1 + δ / 2 := lt_of_lt_of_le htb (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hmem : (⟨t, ht_icc⟩ : Set.Icc (0 : ℝ) 1) ∈
        { t : Set.Icc (0 : ℝ) 1 | γ t.1 ∈ S_trunc ystar Mstar } := interior_subset (hball hdist)
    exact hmem
  -- Bound the apex coordinates of A(x, ystar, z) on the compact box (Mstar) by a finite constant C_apex ≥ Mstar
  have hC_apex_ex : ∃ C_apex : ℝ, (Mstar : ℝ) ≤ C_apex ∧ 0 ≤ C_apex ∧
      ∀ xz ∈ box Mstar, ∀ r : Fin R, (A (xz.1, intToReal ystar, xz.2) r).1 ≤ C_apex := by
    have hA_c : Continuous fun xz : EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ) =>
        A (xz.1, intToReal ystar, xz.2) := by
      have hlin : Continuous A.linear := A.linear.continuous_of_finiteDimensional
      have hfun : (A : _ → _) = fun p => A.linear (p - 0) + A 0 := by
        funext p; have := A.map_vadd 0 p; simpa [vadd_eq_add] using this
      have hAc : Continuous A := by rw [hfun]; fun_prop
      exact hAc.comp (Continuous.prodMk continuous_fst (Continuous.prodMk continuous_const continuous_snd))
    have hbd_r : ∀ r : Fin R, ∃ B : ℝ, ∀ xz ∈ box Mstar, (A (xz.1, intToReal ystar, xz.2) r).1 ≤ B := by
      intro r
      have hcont_r : Continuous fun xz : EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ) =>
          (A (xz.1, intToReal ystar, xz.2) r).1 :=
        continuous_fst.comp ((continuous_apply r).comp hA_c)
      have hcomp := (hbox_compact Mstar).image hcont_r
      rcases hcomp.bddAbove with ⟨B, hB⟩
      exact ⟨B, fun xz hxz => hB ⟨xz, hxz, rfl⟩⟩
    choose Br hBr using hbd_r
    refine ⟨(Mstar : ℝ) + ∑ r : Fin R, |Br r|, ?_, ?_, ?_⟩
    · linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ => abs_nonneg (Br r)]
    · positivity
    · intro xz hxz r
      have h1 := hBr r xz hxz
      have h2 : Br r ≤ |Br r| := le_abs_self _
      have h3 : |Br r| ≤ ∑ r' : Fin R, |Br r'| :=
        Finset.single_le_sum (fun r' _ => abs_nonneg (Br r')) (Finset.mem_univ r)
      linarith [Nat.cast_nonneg (α := ℝ) Mstar]
  rcases hC_apex_ex with ⟨C_apex, hM_le_C, hC_nn, hC_apex⟩
  -- Build affine lift Φ_lift : (ℝ⁵ × ℝ^{s_cont} × ℝ^{s1}) →ᵃ[ℝ] (Fin s'' → ℝ × (Fin 2 → ℝ))
  -- First block (j < s1): tower L₃ cones Lr r (A(x, ystar, z) r, w_r)
  -- Second block (s1 + l, l < Nvar): box upper slack (C_apex - var_l, 0, 0)
  -- Third block (s1 + Nvar + l, l < Nvar): box lower slack (C_apex + var_l, 0, 0)
  let getVar : (EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ) × (Fin s1 → ℝ)) →ₗ[ℝ]
      (Fin Nvar → ℝ) :=
    { toFun := fun xzw idx =>
        if h1 : idx.val < 5 then xzw.1 ⟨idx.val, h1⟩
        else if h2 : idx.val < 5 + s_cont then xzw.2.1 ⟨idx.val - 5, by omega⟩
        else xzw.2.2 ⟨idx.val - (5 + s_cont), by omega⟩
      map_add' := fun a b => by
        ext idx; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
      map_smul' := fun c a => by
        ext idx; simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply]; split_ifs <;> rfl }
  let getW_r (r : Fin R) : (Fin s1 → ℝ) →ₗ[ℝ] (Fin (m r + 1) → ℝ) :=
    { toFun := fun w k => w (e1 ⟨r, k⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let towerAff : AffineMap ℝ (EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ) × (Fin s1 → ℝ))
      (Fin s1 → ℝ × (Fin 2 → ℝ)) :=
    { toFun := fun xzw i =>
        let rk := e1.symm i
        Lr rk.1 (A (xzw.1, intToReal ystar, xzw.2.1) rk.1, getW_r rk.1 xzw.2.2) rk.2
      linear :=
        { toFun := fun xzw i =>
            let rk := e1.symm i
            Lr rk.1 (A.linear (xzw.1, 0, xzw.2.1) rk.1, getW_r rk.1 xzw.2.2) rk.2
          map_add' := fun a b => by
            funext i
            simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
            have hA := A.linear.map_add (a.1, (0 : Fin k → ℝ), a.2.1) (b.1, 0, b.2.1)
            have h1 : ((A.linear (a.1 + b.1, 0, a.2.1 + b.2.1)) (e1.symm i).1,
                getW_r (e1.symm i).1 (a.2.2 + b.2.2)) =
              (A.linear (a.1, 0, a.2.1) (e1.symm i).1, getW_r (e1.symm i).1 a.2.2) +
              (A.linear (b.1, 0, b.2.1) (e1.symm i).1, getW_r (e1.symm i).1 b.2.2) := by
              have h0 : (a.1 + b.1, (0 : Fin k → ℝ), a.2.1 + b.2.1) =
                  (a.1, 0, a.2.1) + (b.1, 0, b.2.1) := by ext <;> simp
              rw [h0, hA, Pi.add_apply, map_add]; rfl
            rw [h1, map_add, Pi.add_apply]
          map_smul' := fun c a => by
            funext i
            simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
            have hA := A.linear.map_smul c (a.1, (0 : Fin k → ℝ), a.2.1)
            have h1 : ((A.linear (c • a.1, 0, c • a.2.1)) (e1.symm i).1,
                getW_r (e1.symm i).1 (c • a.2.2)) =
              c • (A.linear (a.1, 0, a.2.1) (e1.symm i).1, getW_r (e1.symm i).1 a.2.2) := by
              have h0 : (c • a.1, (0 : Fin k → ℝ), c • a.2.1) =
                  c • (a.1, (0 : Fin k → ℝ), a.2.1) := by ext <;> simp
              rw [h0, hA, Pi.smul_apply, map_smul]; rfl
            rw [h1, map_smul, Pi.smul_apply] }
      map_vadd' := fun p v => by
        funext i
        change (Lr (e1.symm i).1)
            (A ((v + p).1, intToReal ystar, (v + p).2.1) (e1.symm i).1,
              getW_r (e1.symm i).1 (v + p).2.2) (e1.symm i).2 =
          (Lr (e1.symm i).1)
            (A.linear (v.1, 0, v.2.1) (e1.symm i).1, getW_r (e1.symm i).1 v.2.2) (e1.symm i).2 +
          (Lr (e1.symm i).1)
            (A (p.1, intToReal ystar, p.2.1) (e1.symm i).1, getW_r (e1.symm i).1 p.2.2) (e1.symm i).2
        have hA := A.map_vadd (p.1, intToReal ystar, p.2.1) (v.1, (0 : Fin k → ℝ), v.2.1)
        simp only [vadd_eq_add, Prod.mk_add_mk, zero_add] at hA
        have h1 : (A ((v + p).1, intToReal ystar, (v + p).2.1) (e1.symm i).1,
            getW_r (e1.symm i).1 (v + p).2.2) =
          (A.linear (v.1, 0, v.2.1) (e1.symm i).1, getW_r (e1.symm i).1 v.2.2) +
          (A (p.1, intToReal ystar, p.2.1) (e1.symm i).1, getW_r (e1.symm i).1 p.2.2) := by
          simp only [Prod.fst_add, Prod.snd_add, hA, Pi.add_apply, map_add]; rfl
        rw [h1, map_add, Pi.add_apply] }
  let liftAff : AffineMap ℝ (EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ) × (Fin s1 → ℝ))
      (Fin s'' → ℝ × (Fin 2 → ℝ)) :=
    { toFun := fun xzw j =>
        if h1 : j.val < s1 then towerAff xzw ⟨j.val, h1⟩
        else if h2 : j.val < s1 + Nvar then
          (C_apex - getVar xzw ⟨j.val - s1, by omega⟩, ![0, 0])
        else
          (C_apex + getVar xzw ⟨j.val - (s1 + Nvar), by omega⟩, ![0, 0])
      linear :=
        { toFun := fun xzw j =>
            if h1 : j.val < s1 then towerAff.linear xzw ⟨j.val, h1⟩
            else if h2 : j.val < s1 + Nvar then
              (-(getVar xzw ⟨j.val - s1, by omega⟩), ![0, 0])
            else
              (getVar xzw ⟨j.val - (s1 + Nvar), by omega⟩, ![0, 0])
          map_add' := fun a b => by
            funext j
            simp only [Pi.add_apply]
            by_cases h1 : j.val < s1
            · simp only [h1, ↓reduceDIte, map_add, Pi.add_apply]
            · by_cases h2 : j.val < s1 + Nvar
              · simp only [h1, h2, ↓reduceDIte, map_add, Pi.add_apply, Prod.mk_add_mk]
                refine Prod.ext (by ring) (funext fun k => by fin_cases k <;> simp)
              · simp only [h1, h2, ↓reduceDIte, map_add, Pi.add_apply, Prod.mk_add_mk]
                refine Prod.ext rfl (funext fun k => by fin_cases k <;> simp)
          map_smul' := fun c a => by
            funext j
            simp only [Pi.smul_apply, RingHom.id_apply]
            by_cases h1 : j.val < s1
            · simp only [h1, ↓reduceDIte, map_smul, Pi.smul_apply]
            · by_cases h2 : j.val < s1 + Nvar
              · simp only [h1, h2, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul, Prod.smul_mk]
                refine Prod.ext (by ring) (funext fun k => by fin_cases k <;> simp)
              · simp only [h1, h2, ↓reduceDIte, map_smul, Pi.smul_apply, smul_eq_mul, Prod.smul_mk]
                refine Prod.ext rfl (funext fun k => by fin_cases k <;> simp) }
      map_vadd' := fun p v => by
        funext j
        simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h1 : j.val < s1
        · simp only [h1, ↓reduceDIte]
          have := congrFun (towerAff.map_vadd p v) ⟨j.val, h1⟩
          simpa [vadd_eq_add] using this
        · by_cases h2 : j.val < s1 + Nvar
          · simp only [h1, h2, ↓reduceDIte, map_add, Pi.add_apply, Prod.mk_add_mk]
            refine Prod.ext (by ring) (funext fun k => by fin_cases k <;> simp)
          · simp only [h1, h2, ↓reduceDIte, map_add, Pi.add_apply, Prod.mk_add_mk]
            refine Prod.ext (by ring) (funext fun k => by fin_cases k <;> simp) }
  let recX : (Fin s'' → ℝ × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    { toFun := fun u => WithLp.toLp 2 fun j : Fin 5 =>
        ((u ⟨s1 + Nvar + j.val, by omega⟩).1 - (u ⟨s1 + j.val, by omega⟩).1) / 2
      map_add' := fun u v => by
        ext j
        change (((u + v) ⟨s1 + Nvar + j.val, by omega⟩).1 - ((u + v) ⟨s1 + j.val, by omega⟩).1) / 2 =
          ((u ⟨s1 + Nvar + j.val, by omega⟩).1 - (u ⟨s1 + j.val, by omega⟩).1) / 2 +
          ((v ⟨s1 + Nvar + j.val, by omega⟩).1 - (v ⟨s1 + j.val, by omega⟩).1) / 2
        simp only [Pi.add_apply, Prod.fst_add]; ring
      map_smul' := fun c u => by
        ext j
        change (((c • u) ⟨s1 + Nvar + j.val, by omega⟩).1 - ((c • u) ⟨s1 + j.val, by omega⟩).1) / 2 =
          c * (((u ⟨s1 + Nvar + j.val, by omega⟩).1 - (u ⟨s1 + j.val, by omega⟩).1) / 2)
        simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul]; ring }
  let X_aff : AffineMap ℝ (Fin s'' → ℝ × (Fin 2 → ℝ)) (Matrix (Fin 3) (Fin 3) ℝ) :=
    sym3Trace1Map.comp recX.toAffineMap
  have hrecX_lift : ∀ xzw, recX (liftAff xzw) = xzw.1 := by
    intro xzw
    ext j
    have h1 : ¬ (s1 + Nvar + j.val < s1) := by omega
    have h2 : ¬ (s1 + Nvar + j.val < s1 + Nvar) := by omega
    have h3 : ¬ (s1 + j.val < s1) := by omega
    have h4 : s1 + j.val < s1 + Nvar := by omega
    simp only [recX, liftAff, LinearMap.coe_mk, AddHom.coe_mk, AffineMap.coe_mk,
      h1, h2, h3, h4, ↓reduceDIte]
    have hj1 : s1 + Nvar + j.val - (s1 + Nvar) = j.val := by omega
    have hj2 : s1 + j.val - s1 = j.val := by omega
    have hj5 : j.val < 5 := j.isLt
    simp only [getVar, LinearMap.coe_mk, AddHom.coe_mk, hj1, hj2, hj5, ↓reduceDIte]
    ring
  -- Let L* be the affine image of ⊤ under liftAff, and C* = L* ∩ L₃^{s''}
  let Lstar : AffineSubspace ℝ (Fin s'' → ℝ × (Fin 2 → ℝ)) := AffineSubspace.map liftAff ⊤
  have hLstar_mem : ∀ u, u ∈ (Lstar : Set _) ↔ ∃ xzw, liftAff xzw = u := by
    intro u
    simp [Lstar, AffineSubspace.mem_map]
  let Cstar : Set (Fin s'' → ℝ × (Fin 2 → ℝ)) :=
    (Lstar : Set _) ∩ { u | ∀ j, u j ∈ LorentzCone 2 }
  have hCstar_psd : ∀ u ∈ Cstar, (X_aff u).PosSemidef := by
    intro u ⟨huL, huC⟩
    rcases (hLstar_mem u).mp huL with ⟨xzw, rfl⟩
    have hcone : A (xzw.1, intToReal ystar, xzw.2.1) ∈ LorentzConeProd m := by
      intro r
      refine hLr_rev r _ (getW_r r xzw.2.2) fun k => ?_
      let idx : Fin s'' := ⟨(e1 ⟨r, k⟩).val, lt_of_lt_of_le (e1 ⟨r, k⟩).isLt (Nat.le_add_right _ _)⟩
      have hidx := huC idx
      have hlt : idx.val < s1 := (e1 ⟨r, k⟩).isLt
      simp only [liftAff, AffineMap.coe_mk, hlt, ↓reduceDIte, towerAff] at hidx
      have heq : (⟨idx.val, hlt⟩ : Fin s1) = e1 ⟨r, k⟩ := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply] at hidx
      exact hidx
    have hx_mem : xzw.1 ∈ DensityMatrixS3_R5 := by
      rw [hS3]; exact ⟨ystar, xzw.2.1, hcone⟩
    simp only [X_aff, AffineMap.comp_apply, LinearMap.coe_toAffineMap, hrecX_lift]
    exact hx_mem
  -- Cstar is compact: it is the continuous image of a closed subset of the compact box [-C_apex, C_apex]^{Nvar}
  have hCstar_compact : IsCompact Cstar := by
    let BigBox : Set (EuclideanSpace ℝ (Fin 5) × (Fin s_cont → ℝ) × (Fin s1 → ℝ)) :=
      { xzw | ∀ idx : Fin Nvar, |getVar xzw idx| ≤ C_apex }
    have hBig_compact : IsCompact BigBox := by
      have h1 : IsCompact { x : EuclideanSpace ℝ (Fin 5) | ∀ j : Fin 5, |x j| ≤ C_apex } := by
        refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
        · have heq : { x : EuclideanSpace ℝ (Fin 5) | ∀ j : Fin 5, |x j| ≤ C_apex } =
              ⋂ j : Fin 5, { x | |x j| ≤ C_apex } := by ext x; simp
          rw [heq]
          exact isClosed_iInter fun j => isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 _ j)) continuous_const
        · rw [Metric.isBounded_iff_subset_closedBall 0]
          refine ⟨Real.sqrt 5 * C_apex, fun x hx => ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
          have hsq : ∑ j : Fin 5, ‖x j‖ ^ 2 ≤ 5 * C_apex ^ 2 := by
            calc ∑ j : Fin 5, ‖x j‖ ^ 2 ≤ ∑ _j : Fin 5, C_apex ^ 2 :=
                  Finset.sum_le_sum fun j _ => by
                    rw [Real.norm_eq_abs, sq_abs]
                    exact sq_le_sq.mpr (by rw [abs_of_nonneg hC_nn]; exact hx j)
              _ = 5 * C_apex ^ 2 := by simp
          calc Real.sqrt (∑ j : Fin 5, ‖x j‖ ^ 2)
              ≤ Real.sqrt (5 * C_apex ^ 2) := Real.sqrt_le_sqrt hsq
            _ = Real.sqrt 5 * Real.sqrt (C_apex ^ 2) := Real.sqrt_mul (by norm_num) _
            _ = Real.sqrt 5 * C_apex := by rw [Real.sqrt_sq hC_nn]
      have h2 : IsCompact { z : Fin s_cont → ℝ | ∀ l : Fin s_cont, |z l| ≤ C_apex } := by
        have heq : { z : Fin s_cont → ℝ | ∀ l : Fin s_cont, |z l| ≤ C_apex } =
            Set.pi Set.univ fun _ => Set.Icc (-C_apex) C_apex := by
          ext z; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
        rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc
      have h3 : IsCompact { w : Fin s1 → ℝ | ∀ i : Fin s1, |w i| ≤ C_apex } := by
        have heq : { w : Fin s1 → ℝ | ∀ i : Fin s1, |w i| ≤ C_apex } =
            Set.pi Set.univ fun _ => Set.Icc (-C_apex) C_apex := by
          ext w; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, abs_le]
        rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc
      have hsub : BigBox =
          { x : EuclideanSpace ℝ (Fin 5) | ∀ j : Fin 5, |x j| ≤ C_apex } ×ˢ
          ({ z : Fin s_cont → ℝ | ∀ l : Fin s_cont, |z l| ≤ C_apex } ×ˢ
           { w : Fin s1 → ℝ | ∀ i : Fin s1, |w i| ≤ C_apex }) := by
        ext ⟨x, z, w⟩
        simp only [BigBox, Set.mem_setOf_eq, Set.mem_prod]
        constructor
        · intro h
          refine ⟨fun j => ?_, fun l => ?_, fun i => ?_⟩
          · simpa [getVar, j.isLt] using h ⟨j.val, by omega⟩
          · have h1 : ¬ (5 + l.val < 5) := by omega
            have h2 : 5 + l.val < 5 + s_cont := by omega
            simpa [getVar, h1, h2] using h ⟨5 + l.val, by omega⟩
          · have h1 : ¬ (5 + s_cont + i.val < 5) := by omega
            have h2 : ¬ (5 + s_cont + i.val < 5 + s_cont) := by omega
            simpa [getVar, h1, h2] using h ⟨5 + s_cont + i.val, by omega⟩
        · rintro ⟨hx, hz, hw⟩ idx
          simp only [getVar, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs
          · exact hx _
          · exact hz _
          · exact hw _
      rw [hsub]
      exact h1.prod (h2.prod h3)
    have hlift_cont : Continuous liftAff := by
      have hlin : Continuous liftAff.linear := liftAff.linear.continuous_of_finiteDimensional
      have hfun : (liftAff : _ → _) = fun p => liftAff.linear (p - 0) + liftAff 0 := by
        funext p; have := liftAff.map_vadd 0 p; simpa [vadd_eq_add] using this
      rw [hfun]; fun_prop
    have hcone_closed : IsClosed { u : Fin s'' → ℝ × (Fin 2 → ℝ) | ∀ j, u j ∈ LorentzCone 2 } := by
      have heq : { u : Fin s'' → ℝ × (Fin 2 → ℝ) | ∀ j, u j ∈ LorentzCone 2 } =
          ⋂ j : Fin s'', { u : Fin s'' → ℝ × (Fin 2 → ℝ) |
            Real.sqrt (∑ i : Fin 2, ((u j).2 i) ^ 2) ≤ (u j).1 } := by
        ext u; simp [LorentzCone]
      rw [heq]
      refine isClosed_iInter fun j => isClosed_le ?_ (continuous_fst.comp (continuous_apply j))
      refine Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ => ?_)
      exact ((continuous_apply i).comp (continuous_snd.comp (continuous_apply j))).pow 2
    have hpre_eq : Cstar = liftAff '' (BigBox ∩ liftAff ⁻¹' { u | ∀ j, u j ∈ LorentzCone 2 }) := by
      ext u
      simp only [Cstar, Set.mem_inter_iff, hLstar_mem, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨⟨xzw, rfl⟩, huC⟩
        refine ⟨xzw, ⟨fun idx => ?_, huC⟩, rfl⟩
        have hup := huC ⟨s1 + idx.val, by omega⟩
        have hlo := huC ⟨s1 + Nvar + idx.val, by omega⟩
        have h1 : ¬ (s1 + idx.val < s1) := by omega
        have h2 : s1 + idx.val < s1 + Nvar := by omega
        have h3 : ¬ (s1 + Nvar + idx.val < s1) := by omega
        have h4 : ¬ (s1 + Nvar + idx.val < s1 + Nvar) := by omega
        simp only [liftAff, AffineMap.coe_mk, h1, h2, h3, h4, ↓reduceDIte,
          LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, Real.sqrt_zero] at hup hlo
        have hi1 : s1 + idx.val - s1 = idx.val := by omega
        have hi2 : s1 + Nvar + idx.val - (s1 + Nvar) = idx.val := by omega
        simp only [hi1] at hup; simp only [hi2] at hlo
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rintro ⟨xzw, ⟨_, huC⟩, rfl⟩
        exact ⟨⟨xzw, rfl⟩, huC⟩
    rw [hpre_eq]
    exact (hBig_compact.inter_right (hcone_closed.preimage hlift_cont)).image hlift_cont
  -- Every point x ∈ S_trunc ystar Mstar lifts to some u ∈ Cstar with X_aff u = sym3Trace1Map x
  have hlift_arc : ∀ t ∈ Set.Ioo a b, ∃ u ∈ Cstar, X_aff u = momentCurvePoint t := by
    intro t ht
    rcases harc t ht with ⟨⟨x, z⟩, ⟨hQ, hbox⟩, hxt⟩
    dsimp only at hxt
    have hwx : ∀ r : Fin R, ∃ w : Fin (m r + 1) → ℝ,
        (∀ l, |w l| ≤ (A (x, intToReal ystar, z) r).1) ∧
        ∀ l, Lr r (A (x, intToReal ystar, z) r, w) l ∈ LorentzCone 2 :=
      fun r => hLr_fwd r _ (hQ r)
    choose wr hwr_bd hwr_cone using hwx
    let w : Fin s1 → ℝ := fun i => wr (e1.symm i).1 (e1.symm i).2
    refine ⟨liftAff (x, z, w), ⟨(hLstar_mem _).mpr ⟨(x, z, w), rfl⟩, fun j => ?_⟩, ?_⟩
    · simp only [liftAff, AffineMap.coe_mk]
      split_ifs with h1 h2
      · simp only [towerAff, AffineMap.coe_mk]
        have hw_eq : getW_r (e1.symm ⟨j.val, h1⟩).1 w = wr (e1.symm ⟨j.val, h1⟩).1 := by
          funext l
          simp only [getW_r, LinearMap.coe_mk, AddHom.coe_mk, w]
          rw [Equiv.symm_apply_apply]
        rw [hw_eq]
        exact hwr_cone _ _
      · simp only [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, Real.sqrt_zero, sub_nonneg]
        have hvar_le : |getVar (x, z, w) ⟨j.val - s1, by omega⟩| ≤ C_apex := by
          simp only [getVar, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs
          · exact le_trans (hbox.1 _) hM_le_C
          · exact le_trans (hbox.2 _) hM_le_C
          · exact le_trans (hwr_bd _ _) (hC_apex (x, z) hbox _)
        exact le_trans (le_abs_self _) hvar_le
      · simp only [LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, Real.sqrt_zero]
        have hvar_le : |getVar (x, z, w) ⟨j.val - (s1 + Nvar), by omega⟩| ≤ C_apex := by
          simp only [getVar, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs
          · exact le_trans (hbox.1 _) hM_le_C
          · exact le_trans (hbox.2 _) hM_le_C
          · exact le_trans (hwr_bd _ _) (hC_apex (x, z) hbox _)
        linarith [(abs_le.mp hvar_le).1]
    · simp only [X_aff, AffineMap.comp_apply, LinearMap.coe_toAffineMap, hrecX_lift, hxt]
      exact sym3Trace1Map_sym3ToR5_momentCurve t
  -- Now contradict Fawzi's theorem at rank s'' + 1!
  rcases step_fawzi_soc_rank_unbounded_proved (s'' + 1) with ⟨N, hN1, hN_no⟩
  let h : ℝ := (b - a) / ((N : ℝ) + 1)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by positivity)
  let a' : ℝ := a + h
  have ht_in : ∀ i : Fin N, a' + (i : ℝ) * h ∈ Set.Ioo a b := by
    intro i
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
    have hiN : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
    refine ⟨by simp only [a']; nlinarith, ?_⟩
    simp only [a', h]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [show a + (b - a) / ((N : ℝ) + 1) + (i : ℝ) * ((b - a) / ((N : ℝ) + 1)) =
        a + ((i : ℝ) + 1) / ((N : ℝ) + 1) * (b - a) by field_simp [ne_of_gt hpos]; ring]
    have hfrac : ((i : ℝ) + 1) / ((N : ℝ) + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    nlinarith
  choose ui hui_C hui_X using fun i : Fin N => hlift_arc (a' + (i : ℝ) * h) (ht_in i)
  have hCstar_ne : Cstar.Nonempty := ⟨ui ⟨0, by omega⟩, hui_C ⟨0, by omega⟩⟩
  -- For each pair e = (p₁, p₂), apply strong conic duality to g_e(u) = ⟨W̃_e, X_aff u⟩
  have hdual_e : ∀ e : { p : Fin N × Fin N // p.1 < p.2 },
      ∃ (ce : ℝ) (we : Fin s'' → ℝ × (Fin 2 → ℝ)),
        0 ≤ ce ∧ (∀ j, we j ∈ LorentzCone 2) ∧
        ∀ i : Fin N,
          fawziSlackMatrix N i e / (1 + (a' + (i : ℝ) * h) ^ 2 + (a' + (i : ℝ) * h) ^ 4) =
            (∑ j : Fin s'', lorentzInner (ui i j) (we j)) + ce := by
    intro e
    let Tinv := (momentScaleMatrix a' h)⁻¹
    let W_e := fawziWitnessMat (e.1.1 : ℝ) (e.1.2 : ℝ)
    let Wtilde := Tinv.transpose * W_e * Tinv
    let frobLin : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun X => frobInner Wtilde X
        map_add' := fun X Y => by simp only [frobInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r X => by
          simp only [frobInner, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring }
    let g_e : AffineMap ℝ (Fin s'' → ℝ × (Fin 2 → ℝ)) ℝ := frobLin.toAffineMap.comp X_aff
    have hg_nn : ∀ u ∈ Cstar, 0 ≤ g_e u := by
      intro u hu
      have hX_psd := hCstar_psd u hu
      -- Wtilde = wtilde wtildeᵀ where wtilde = Tinvᵀ (fawziWitnessVec ...)
      let wtilde : Fin 3 → ℝ := Tinv.transpose.mulVec (fawziWitnessVec (e.1.1 : ℝ) (e.1.2 : ℝ))
      have hWtilde_eq : Wtilde = Matrix.of fun i j => wtilde i * wtilde j := by
        ext i j
        simp only [Wtilde, W_e, fawziWitnessMat, wtilde, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three]
        ring
      simp only [g_e, AffineMap.comp_apply, LinearMap.coe_toAffineMap, frobLin,
        LinearMap.coe_mk, AddHom.coe_mk, hWtilde_eq]
      exact frobInner_rank1_nonneg wtilde (X_aff u) hX_psd
    rcases step_soc_facial_duality_proved s'' Lstar g_e Cstar rfl hCstar_ne hCstar_compact hg_nn with
      ⟨ce, we, hce, hwe, hg_eq⟩
    refine ⟨ce, we, hce, hwe, fun i => ?_⟩
    have hsc := step_moment_curve_scaling_proved a' h hh_pos (i : ℝ) W_e
      (fawziWitnessMat_posSemidef _ _)
    have hval := hg_eq (ui i) (hui_C i)
    simp only [g_e, AffineMap.comp_apply, LinearMap.coe_toAffineMap, frobLin,
      LinearMap.coe_mk, AddHom.coe_mk, hui_X i] at hval
    have hsc2 : frobInner Wtilde (momentCurvePoint (a' + (i : ℝ) * h)) =
        frobInner W_e (momentMat (i : ℝ)) /
          (1 + (a' + (i : ℝ) * h) ^ 2 + (a' + (i : ℝ) * h) ^ 4) := hsc.2.2.2
    simpa [fawziSlackMatrix, W_e] using hsc2.symm.trans hval
  choose ce we hce_nn hwe_cone hwe_eq using hdual_e
  -- Assemble an L₃^{s'' + 1} factorization of fawziSlackMatrix N!
  refine hN_no N le_rfl ?_
  let p_fac : Fin N → Fin (s'' + 1) → ℝ × (Fin 2 → ℝ) := fun i =>
    Fin.snoc
      (fun j => (1 + (a' + (i : ℝ) * h) ^ 2 + (a' + (i : ℝ) * h) ^ 4) • ui i j)
      (1 + (a' + (i : ℝ) * h) ^ 2 + (a' + (i : ℝ) * h) ^ 4, ![0, 0])
  let q_fac : { p : Fin N × Fin N // p.1 < p.2 } → Fin (s'' + 1) → ℝ × (Fin 2 → ℝ) := fun e =>
    Fin.snoc (we e) (ce e, ![0, 0])
  refine ⟨p_fac, q_fac, ?_, ?_, ?_⟩
  · intro i l
    refine Fin.lastCases ?_ ?_ l
    · simp only [p_fac, Fin.snoc_last, LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero]
      positivity
    · intro j
      simp only [p_fac, Fin.snoc_castSucc]
      exact L3_smul_mem (by positivity) ((hui_C i).2 j)
  · intro e l
    refine Fin.lastCases ?_ ?_ l
    · simp only [q_fac, Fin.snoc_last, LorentzCone, Set.mem_setOf_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero]
      exact hce_nn e
    · intro j
      simp only [q_fac, Fin.snoc_castSucc]
      exact hwe_cone e j
  · intro i e
    rw [Fin.sum_univ_castSucc]
    simp only [p_fac, q_fac, Fin.snoc_castSucc, Fin.snoc_last]
    have hden_pos : (0 : ℝ) < 1 + (a' + (i : ℝ) * h) ^ 2 + (a' + (i : ℝ) * h) ^ 4 := by positivity
    let scale_i : ℝ := 1 + (a' + (i : ℝ) * h) ^ 2 + (a' + (i : ℝ) * h) ^ 4
    have hlast : lorentzInner (scale_i, ![0, 0]) (ce e, ![0, 0]) = scale_i * ce e := by
      simp [lorentzInner]
    have hsum : ∑ j : Fin s'', lorentzInner (scale_i • ui i j) (we e j) =
        scale_i * ∑ j : Fin s'', lorentzInner (ui i j) (we e j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [lorentzInner, Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul]; ring
    change fawziSlackMatrix N i e =
      (∑ j : Fin s'', lorentzInner (scale_i • ui i j) (we e j)) +
      lorentzInner (scale_i, ![0, 0]) (ce e, ![0, 0])
    rw [hsum, hlast, ← mul_add, ← hwe_eq e i]
    exact (mul_div_cancel₀ _ (ne_of_gt hden_pos)).symm

theorem witness_S3_not_in_mip_socp_proved :
    ¬ InMipSOCP DensityMatrixS3 ∧ ¬ InMipSOCP DensityMatrixS3_R5 := by
  refine ⟨?_, not_inMipSOCP_S3_R5⟩
  rintro ⟨R, m, k, s_cont, A, hS3⟩
  apply not_inMipSOCP_S3_R5
  let embed : AffineMap ℝ
      (EuclideanSpace ℝ (Fin 5) × (Fin k → ℝ) × (Fin s_cont → ℝ))
      (Matrix (Fin 3) (Fin 3) ℝ × (Fin k → ℝ) × (Fin s_cont → ℝ)) :=
    { toFun := fun p => (sym3Trace1Map p.1, p.2)
      linear :=
        { toFun := fun p => (sym3Trace1Linear p.1, p.2)
          map_add' := fun a b => by ext <;> simp [map_add]
          map_smul' := fun c a => by ext <;> simp [map_smul] }
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, Prod.mk_add_mk]
        refine Prod.ext ?_ rfl
        have := sym3Trace1Map.map_vadd p.1 v.1
        exact this }
  refine ⟨R, m, k, s_cont, A.comp embed, ?_⟩
  ext x
  have hmem : x ∈ DensityMatrixS3_R5 ↔ sym3Trace1Map x ∈ DensityMatrixS3 := by
    simp only [DensityMatrixS3_R5, DensityMatrixS3, Set.mem_setOf_eq]
    constructor
    · intro hx; refine ⟨hx, ?_⟩
      simp [sym3Trace1Map, sym3Trace1Linear, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
      ring
    · exact And.left
  rw [hmem, hS3]
  rfl

end ConicMIP.Proofs
