-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import ConicMIP.Defs.Geometry
public import ConicMIP.Defs.DirectMipLP
public import ConicMIP.Proofs.SpernerFibers
public import ConicMIP.Proofs.MipLPCollapse

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 4: Euclidean and `ℓ_p`-Ball Approximation Lower Bounds (Theorem 4.2(b, c))

Self-contained proofs from Lean's three standard axioms alone for:
- `step_spherical_cap_integral_bound` (sine-power integral bound via `sin θ = sin α sin φ`)
- `thm_miplp_collapse_b` (Euclidean ball `B₂^n` lower bound via Fubini sector volumes)
- `step_clarkson_inequality` (Clarkson's inequality for `r ≥ 2`)
- `thm_miplp_collapse_c` (`ℓ_p`-ball `B_p^n` lower bound for all `1 < p < ∞`)
- `cor_miplp_collapse_c_asymptotic` (`Ω_p(n log(1/ε))` asymptotic corollary)
-/

noncomputable section

namespace ConicMIP.Proofs

open ConicMIP
open scoped BigOperators Pointwise

/-! ### Part 1: Spherical-Cap Sine-Power Integral Bound -/

private lemma sin_pow_integral_pos (m : ℕ) :
    0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ m := by
  have hcont : Continuous (fun θ : ℝ => (Real.sin θ) ^ m) := Real.continuous_sin.pow m
  apply intervalIntegral.integral_pos (by positivity : (0 : ℝ) < Real.pi / 2) hcont.continuousOn
  · intro θ hθ
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ.1) (by linarith [hθ.2, Real.pi_pos])) m
  · refine ⟨Real.pi / 2, ⟨le_of_lt (by positivity), le_refl _⟩, ?_⟩
    rw [Real.sin_pi_div_two, one_pow]
    norm_num

/-- Theorem 4.2(b), proof step: spherical-cap sine-power integral bound. -/
theorem step_spherical_cap_integral_bound (n : ℕ) (hn : 2 ≤ n) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) :
    (∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ (n - 2)) /
      (2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (n - 2)) ≤
    (1 / 2 : ℝ) * (Real.sin α) ^ (n - 1) := by
  have hIpos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (n - 2) :=
    sin_pow_integral_pos (n - 2)
  rw [div_le_iff₀ (by positivity : 0 < 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (n - 2))]
  have hgoal_rew : (1 / 2 : ℝ) * (Real.sin α) ^ (n - 1) *
      (2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (n - 2)) =
      (Real.sin α) ^ (n - 1) * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (n - 2) := by ring
  rw [hgoal_rew]
  -- Edge cases α = 0 and α = π/2.
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp [zero_pow (by omega : n - 1 ≠ 0)]
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · rw [Real.sin_pi_div_two, one_pow, one_mul]
  -- Interior case 0 < α < π/2: substitute θ = arcsin(sin α * sin φ) on [0, π/2].
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hsinα_lt1 : Real.sin α < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_refl _) hα_lt
  let g : ℝ → ℝ := fun φ => Real.arcsin (Real.sin α * Real.sin φ)
  let g' : ℝ → ℝ := fun φ =>
    Real.sin α * Real.cos φ / Real.sqrt (1 - (Real.sin α * Real.sin φ) ^ 2)
  have hg_deriv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt g (g' φ) φ := by
    intro φ hφ
    have hφ' : 0 ≤ φ ∧ φ ≤ Real.pi / 2 := by
      simpa [Set.uIcc_of_le (le_of_lt (by positivity : (0 : ℝ) < Real.pi / 2))] using hφ
    have hsinφ_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ'.1 (by linarith [hφ'.2, Real.pi_pos])
    have hsinφ_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
    have hne1 : Real.sin α * Real.sin φ ≠ 1 := by nlinarith
    have hne_neg1 : Real.sin α * Real.sin φ ≠ -1 := by nlinarith
    have h1 := (Real.hasDerivAt_arcsin hne_neg1 hne1).comp φ
      ((Real.hasDerivAt_sin φ).const_mul (Real.sin α))
    refine h1.congr_deriv ?_
    dsimp only [g']
    ring
  have hg'_cont : ContinuousOn g' (Set.uIcc (0 : ℝ) (Real.pi / 2)) := by
    have hden_ne : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
        Real.sqrt (1 - (Real.sin α * Real.sin φ) ^ 2) ≠ 0 := by
      intro φ hφ
      have hφ' : 0 ≤ φ ∧ φ ≤ Real.pi / 2 := by
        simpa [Set.uIcc_of_le (le_of_lt (by positivity : (0 : ℝ) < Real.pi / 2))] using hφ
      have hsinφ_nn : 0 ≤ Real.sin φ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hφ'.1 (by linarith [hφ'.2, Real.pi_pos])
      have hsinφ_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
      have hprod_nn : 0 ≤ Real.sin α * Real.sin φ := mul_nonneg (le_of_lt hsinα_pos) hsinφ_nn
      have hprod_lt1 : Real.sin α * Real.sin φ < 1 := by
        calc Real.sin α * Real.sin φ ≤ Real.sin α * 1 :=
              mul_le_mul_of_nonneg_left hsinφ_le1 (le_of_lt hsinα_pos)
          _ = Real.sin α := mul_one _
          _ < 1 := hsinα_lt1
      have hpos : 0 < 1 - (Real.sin α * Real.sin φ) ^ 2 := by nlinarith
      exact ne_of_gt (Real.sqrt_pos.mpr hpos)
    exact ((continuous_const.mul Real.continuous_cos).continuousOn).div
      ((continuous_const.sub ((continuous_const.mul Real.continuous_sin).pow 2)).sqrt.continuousOn)
      hden_ne
  have hg0 : g 0 = 0 := by simp [g]
  have hg_pi2 : g (Real.pi / 2) = α := by
    simp only [g, Real.sin_pi_div_two, mul_one]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (le_of_lt hα_lt)
  have hsubst :
      ∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ (n - 2) =
        ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin (g φ)) ^ (n - 2) * g' φ := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := g) (f' := g') (g := fun θ => (Real.sin θ) ^ (n - 2))
      hg_deriv hg'_cont (Real.continuous_sin.pow (n - 2)).continuousOn
    rw [hg0, hg_pi2] at hcomp
    exact hcomp.symm
  rw [hsubst]
  -- Pointwise comparison on [0, π/2]: (sin (g φ))^(n-2) * g' φ ≤ (sin α)^(n-1) * (sin φ)^(n-2).
  have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      (Real.sin (g φ)) ^ (n - 2) * g' φ ≤
        (Real.sin α) ^ (n - 1) * (Real.sin φ) ^ (n - 2) := by
    intro φ hφ
    have hsinφ_nn : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
    have hsinφ_le1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
    have hcosφ_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
    have hprod_nn : 0 ≤ Real.sin α * Real.sin φ := mul_nonneg (le_of_lt hsinα_pos) hsinφ_nn
    have hprod_le_sinφ : Real.sin α * Real.sin φ ≤ Real.sin φ := by nlinarith
    have hprod_lt1 : Real.sin α * Real.sin φ < 1 := by
      calc Real.sin α * Real.sin φ ≤ Real.sin α * 1 :=
            mul_le_mul_of_nonneg_left hsinφ_le1 (le_of_lt hsinα_pos)
        _ = Real.sin α := mul_one _
        _ < 1 := hsinα_lt1
    have hsin_g : Real.sin (g φ) = Real.sin α * Real.sin φ :=
      Real.sin_arcsin (by linarith) (le_of_lt hprod_lt1)
    have hg'_le : g' φ ≤ Real.sin α := by
      dsimp [g']
      have hsq_ge : (Real.cos φ) ^ 2 ≤ 1 - (Real.sin α * Real.sin φ) ^ 2 := by
        have hpyth := Real.sin_sq_add_cos_sq φ
        have h1 : (Real.sin α * Real.sin φ) ^ 2 ≤ (Real.sin φ) ^ 2 :=
          pow_le_pow_left₀ hprod_nn hprod_le_sinφ 2
        linarith
      have hsqrt_pos : 0 < Real.sqrt (1 - (Real.sin α * Real.sin φ) ^ 2) :=
        Real.sqrt_pos.mpr (by nlinarith)
      have hcos_le_sqrt : Real.cos φ ≤ Real.sqrt (1 - (Real.sin α * Real.sin φ) ^ 2) :=
        Real.le_sqrt_of_sq_le hsq_ge
      rw [div_le_iff₀ hsqrt_pos]
      exact mul_le_mul_of_nonneg_left hcos_le_sqrt (le_of_lt hsinα_pos)
    rw [hsin_g, mul_pow]
    have hpow_split : (Real.sin α) ^ (n - 1) = (Real.sin α) ^ (n - 2) * Real.sin α := by
      have h1 : n - 1 = (n - 2) + 1 := by omega
      rw [h1, pow_succ]
    rw [hpow_split]
    have hnn : 0 ≤ (Real.sin α) ^ (n - 2) * (Real.sin φ) ^ (n - 2) :=
      mul_nonneg (pow_nonneg (le_of_lt hsinα_pos) _) (pow_nonneg hsinφ_nn _)
    have hmul := mul_le_mul_of_nonneg_left hg'_le hnn
    linarith
  have hint_lhs : IntervalIntegrable
      (fun φ => (Real.sin (g φ)) ^ (n - 2) * g' φ) MeasureTheory.volume 0 (Real.pi / 2) := by
    have hcont_g : ContinuousOn g (Set.uIcc 0 (Real.pi / 2)) :=
      fun φ hφ => (hg_deriv φ hφ).continuousAt.continuousWithinAt
    exact (((Real.continuous_sin.pow (n - 2)).comp_continuousOn hcont_g).mul hg'_cont).intervalIntegrable
  have hint_rhs : IntervalIntegrable
      (fun φ => (Real.sin α) ^ (n - 1) * (Real.sin φ) ^ (n - 2)) MeasureTheory.volume 0 (Real.pi / 2) :=
    (continuous_const.mul (Real.continuous_sin.pow (n - 2))).intervalIntegrable _ _
  calc ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin (g φ)) ^ (n - 2) * g' φ
      ≤ ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin α) ^ (n - 1) * (Real.sin φ) ^ (n - 2) :=
        intervalIntegral.integral_mono_on (by positivity) hint_lhs hint_rhs hpt
    _ = (Real.sin α) ^ (n - 1) * ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin φ) ^ (n - 2) :=
        intervalIntegral.integral_const_mul _ _

/-! ### Part 2: Spherical Sector Volume Bound & Theorem 4.2(b) -/

/-- Householder reflection linear isometry mapping any unit vector `ν` to `e₀`. -/
private lemma exists_linearIsometryEquiv_unit_to_e0 {n : ℕ} (hn : 1 ≤ n)
    (ν : EuclideanSpace ℝ (Fin n)) (hν : ‖ν‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      U ν = EuclideanSpace.single ⟨0, hn⟩ 1 := by
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  by_cases hEq : ν = e0
  · exact ⟨LinearIsometryEquiv.refl ℝ _, hEq⟩
  · let v : EuclideanSpace ℝ (Fin n) := ν - e0
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hEq
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    let f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.id - (2 / ‖v‖ ^ 2) • ((innerSL ℝ v).toLinearMap.smulRight v)
    have hf_apply : ∀ x, f x = x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v := by
      intro x
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_smul]
      congr 2; ring
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := by
      intro x
      rw [hf_apply]
      have hsq : ‖x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm x v,
          Real.norm_eq_abs, mul_pow, sq_abs]
        have hne : ‖v‖ ^ 2 ≠ 0 := ne_of_gt hv_sq_pos
        field_simp [hne]
        ring
      nlinarith [norm_nonneg (x - (2 * inner ℝ v x / ‖v‖ ^ 2) • v), norm_nonneg x]
    have hf_inv : ∀ x, f (f x) = x := by
      intro x
      rw [hf_apply, hf_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hne : ‖v‖ ^ 2 ≠ 0 := ne_of_gt hv_sq_pos
      have hcoeff : 2 * (inner ℝ v x - 2 * inner ℝ v x / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ v x / ‖v‖ ^ 2) := by
        field_simp [hne]; ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toLinearEquiv := LinearEquiv.ofInvolutive f hf_inv
        norm_map' := hf_norm }
    refine ⟨U, ?_⟩
    change f ν = e0
    rw [hf_apply]
    have hcoeff : 2 * inner ℝ v ν / ‖v‖ ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 2 - 2 * inner ℝ e0 ν := by
        dsimp [v]; rw [norm_sub_sq_real, hν, he0, real_inner_comm]; ring
      have h2 : 2 * inner ℝ v ν = 2 - 2 * inner ℝ e0 ν := by
        dsimp [v]; rw [inner_sub_left, real_inner_self_eq_norm_sq, hν]; ring
      rw [h2, ← h1, div_self (ne_of_gt hv_sq_pos)]
    rw [hcoeff, one_smul]
    dsimp [v]; abel

/-- FTC identity linking the Fubini sector slice integral to `∫_0^α sin^{m-1} θ dθ`. -/
private lemma sector_slice_ftc_identity (m : ℕ) (hm : 1 ≤ m) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) :
    ((Real.sin α) ^ m * Real.cos α) / ((m : ℝ) + 1) +
      ∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ (m + 1) =
    ((m : ℝ) / ((m : ℝ) + 1)) * ∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ (m - 1) := by
  let F : ℝ → ℝ := fun t =>
    ((Real.sin t) ^ m * Real.cos t) / ((m : ℝ) + 1) +
      ∫ θ in (0 : ℝ)..t, (Real.sin θ) ^ (m + 1)
  have hF_deriv : ∀ t, HasDerivAt F (((m : ℝ) / ((m : ℝ) + 1)) * (Real.sin t) ^ (m - 1)) t := by
    intro t
    have hd1 : HasDerivAt (fun s => (Real.sin s) ^ m)
        ((m : ℝ) * (Real.sin t) ^ (m - 1) * Real.cos t) t :=
      (Real.hasDerivAt_sin t).pow m
    have hd2 : HasDerivAt (fun s => (Real.sin s) ^ m * Real.cos s)
        ((m : ℝ) * (Real.sin t) ^ (m - 1) * Real.cos t * Real.cos t +
          (Real.sin t) ^ m * (-Real.sin t)) t :=
      hd1.mul (Real.hasDerivAt_cos t)
    have hd3 : HasDerivAt (fun s => ((Real.sin s) ^ m * Real.cos s) / ((m : ℝ) + 1))
        (((m : ℝ) * (Real.sin t) ^ (m - 1) * Real.cos t * Real.cos t +
          (Real.sin t) ^ m * (-Real.sin t)) / ((m : ℝ) + 1)) t :=
      hd2.div_const ((m : ℝ) + 1)
    have hd4 : HasDerivAt (fun s => ∫ θ in (0 : ℝ)..s, (Real.sin θ) ^ (m + 1))
        ((Real.sin t) ^ (m + 1)) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((Real.continuous_sin.pow (m + 1)).intervalIntegrable 0 t)
        ((Real.continuous_sin.pow (m + 1)).stronglyMeasurableAtFilter _ _)
        (Real.continuous_sin.pow (m + 1)).continuousAt
    convert hd3.add hd4 using 1
    have hpow_m : (Real.sin t) ^ m = (Real.sin t) ^ (m - 1) * Real.sin t := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      rw [pow_succ]
    have hpow_m1 : (Real.sin t) ^ (m + 1) = (Real.sin t) ^ (m - 1) * (Real.sin t) ^ 2 := by
      rw [pow_succ, hpow_m]; ring
    have hpyth := Real.sin_sq_add_cos_sq t
    have hden : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [hpow_m, hpow_m1]
    field_simp [hden]
    have hfactor : (Real.sin t) ^ (m - 1) *
        ((m : ℝ) * (Real.cos t) ^ 2 + -(Real.sin t) ^ 2 + ((m : ℝ) + 1) * (Real.sin t) ^ 2) =
        (m : ℝ) * (Real.sin t) ^ (m - 1) * ((Real.sin t) ^ 2 + (Real.cos t) ^ 2) := by ring
    rw [hfactor, hpyth, mul_one]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
    ((continuous_const.mul (Real.continuous_sin.pow (m - 1))).intervalIntegrable 0 α)
  rw [intervalIntegral.integral_const_mul] at hFTC
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [Real.sin_zero, zero_pow (by omega : m ≠ 0), zero_mul, zero_div,
      intervalIntegral.integral_same, add_zero]
  rw [hF0, sub_zero] at hFTC
  exact hFTC.symm

/-- Measure-preserving splitting `EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m)`. -/
private def splitEucMeasEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))))

private lemma splitEucMeasEquiv_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    splitEucMeasEquiv m x = (x 0, WithLp.toLp 2 (fun j : Fin m => x j.succ)) := by
  rfl

private lemma splitEucMeasEquiv_measurePreserving (m : ℕ) :
    MeasureTheory.MeasurePreserving (splitEucMeasEquiv m)
      MeasureTheory.volume (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))
  have h2 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have h3 := (MeasureTheory.MeasurePreserving.id (MeasureTheory.volume : MeasureTheory.Measure ℝ)).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm
  exact (h3.comp (h2.comp h1))

private lemma volume_closedBall_euc (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr : 0 ≤ r) :
    MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r) =
      ENNReal.ofReal (r ^ m) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · cases m with
    | zero => omega
    | succ k =>
      have h0 : MeasureTheory.volume ({0} : Set (EuclideanSpace ℝ (Fin (k + 1)))) = 0 := by
        have hpre : ({0} : Set (EuclideanSpace ℝ (Fin (k + 1)))) =
            (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm ⁻¹' {0} := by
          ext x; simp [Set.mem_singleton_iff]
        rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))).measure_preimage_emb
          (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.measurableEmbedding]
        exact MeasureTheory.measure_singleton (0 : Fin (k + 1) → ℝ)
      simp only [zero_pow (Nat.succ_ne_zero k), ENNReal.ofReal_zero, zero_mul,
        Metric.closedBall_zero, h0]
  · have hsmul : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r =
        r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      ext x
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt hr_pos) x⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr_pos))]
        exact (inv_mul_le_iff₀ hr_pos).mpr (by linarith)
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos)]
        nlinarith
    rw [hsmul, MeasureTheory.Measure.addHaar_smul]
    simp only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr_pos m)]

/-- Core spherical-sector volume bound: for `n ≥ 2`, `‖ν‖ = 1`, `α ∈ (0, π/2)`,
`vol({x ∈ B₂^n | cos α ‖x‖ ≤ ⟪ν, x⟫}) ≤ (1/2) (sin α)^{n-1} vol(B₂^n)`. -/
private lemma volume_spherical_sector_le (n : ℕ) (hn : 2 ≤ n)
    (ν : EuclideanSpace ℝ (Fin n)) (hν : ‖ν‖ = 1)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < Real.pi / 2) :
    MeasureTheory.volume { x ∈ UnitL2Ball n | Real.cos α * ‖x‖ ≤ inner ℝ ν x } ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.sin α) ^ (n - 1)) *
        MeasureTheory.volume (UnitL2Ball n) := by
  -- Write n = m + 1 with m ≥ 1.
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  -- Step 1: Rotate ν to e0 via Householder reflection U.
  rcases exists_linearIsometryEquiv_unit_to_e0 (by omega : 1 ≤ m + 1) ν hν with ⟨U, hUν⟩
  let e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hvol_rot :
      MeasureTheory.volume { x ∈ UnitL2Ball (m + 1) | Real.cos α * ‖x‖ ≤ inner ℝ ν x } =
      MeasureTheory.volume { x ∈ UnitL2Ball (m + 1) | Real.cos α * ‖x‖ ≤ inner ℝ e0 x } := by
    have hpre : { x ∈ UnitL2Ball (m + 1) | Real.cos α * ‖x‖ ≤ inner ℝ ν x } =
        U ⁻¹' { y ∈ UnitL2Ball (m + 1) | Real.cos α * ‖y‖ ≤ inner ℝ e0 y } := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, UnitL2Ball, Metric.mem_closedBall,
        dist_zero_right, U.norm_map]
      have hinner : inner ℝ e0 (U x) = inner ℝ ν x := by
        dsimp only [e0]
        rw [← hUν, U.inner_map_map]
      rw [hinner]
    rw [hpre]
    exact U.measurePreserving.measure_preimage_emb U.toHomeomorph.toMeasurableEquiv.measurableEmbedding _
  rw [hvol_rot]
  -- Step 2: Push forward via splitEucMeasEquiv m to ℝ × EuclideanSpace ℝ (Fin m).
  let mp := splitEucMeasEquiv_measurePreserving m
  let Vm := MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  -- Helper: compute volume of a slice set {(t, y) | a ≤ t ≤ b ∧ ‖y‖ ≤ rad t}.
  have hslice_vol : ∀ (a b : ℝ) (hab : a ≤ b) (rad : ℝ → ℝ)
      (hrad_cont : ContinuousOn rad (Set.Icc a b))
      (hrad_nn : ∀ t ∈ Set.Icc a b, 0 ≤ rad t),
      MeasureTheory.volume.prod MeasureTheory.volume
        { p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ∈ Set.Icc a b ∧ ‖p.2‖ ≤ rad p.1 } =
      ENNReal.ofReal (∫ t in a..b, (rad t) ^ m) * Vm := by
    intro a b hab rad hrad_cont hrad_nn
    let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
      { p | p.1 ∈ Set.Icc a b ∧ ‖p.2‖ ≤ rad p.1 }
    have hS_meas : MeasurableSet S := by
      have hclosed : IsClosed S := by
        have hcont_sub : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) => rad p.1 - ‖p.2‖)
            (Set.Icc a b ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) :=
          (hrad_cont.comp continuous_fst.continuousOn (fun p (hp : p ∈ Set.Icc a b ×ˢ Set.univ) => hp.1)).sub
            (continuous_norm.comp continuous_snd).continuousOn
        have hcl_dom : IsClosed (Set.Icc a b ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) :=
          isClosed_Icc.prod isClosed_univ
        have hEq : S = (Set.Icc a b ×ˢ Set.univ) ∩
            (fun p : ℝ × EuclideanSpace ℝ (Fin m) => rad p.1 - ‖p.2‖) ⁻¹' Set.Ici 0 := by
          ext p; simp [S, sub_nonneg]
        rw [hEq]
        exact hcont_sub.preimage_isClosed_of_isClosed hcl_dom isClosed_Ici
      exact hclosed.measurableSet
    rw [MeasureTheory.Measure.prod_apply hS_meas]
    have hfib : ∀ t : ℝ, MeasureTheory.volume (Prod.mk t ⁻¹' S) =
        (Set.Icc a b).indicator (fun t => ENNReal.ofReal ((rad t) ^ m) * Vm) t := by
      intro t
      by_cases ht : t ∈ Set.Icc a b
      · rw [Set.indicator_of_mem ht]
        have hpre : Prod.mk t ⁻¹' S = Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (rad t) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, S]
          exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
        rw [hpre, volume_closedBall_euc m hm (rad t) (hrad_nn t ht)]
      · rw [Set.indicator_of_notMem ht]
        have hpre : Prod.mk t ⁻¹' S = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
          intro h; exact ht h.1
        rw [hpre, MeasureTheory.measure_empty]
    simp_rw [hfib]
    have hVm_ne_top : Vm ≠ ⊤ := ne_of_lt (isCompact_closedBall _ _).measure_lt_top
    rw [MeasureTheory.lintegral_indicator measurableSet_Icc,
      MeasureTheory.lintegral_mul_const' _ _ hVm_ne_top]
    congr 1
    have hIcc_eq : ∫⁻ t in Set.Icc a b, ENNReal.ofReal ((rad t) ^ m) =
        ∫⁻ t in Set.Ioc a b, ENNReal.ofReal ((rad t) ^ m) :=
      MeasureTheory.setLIntegral_congr MeasureTheory.Ioc_ae_eq_Icc.symm
    rw [hIcc_eq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · rw [intervalIntegral.integral_of_le hab]
    · exact (hrad_cont.pow m).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      exact pow_nonneg (hrad_nn t (Set.Ioc_subset_Icc_self ht)) m
  -- Evaluate volume (UnitL2Ball (m + 1)) = ENNReal.ofReal (2 * ∫_0^1 (√(1 - t²))^m dt) * Vm.
  have hB_vol : MeasureTheory.volume (UnitL2Ball (m + 1)) =
      ENNReal.ofReal (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m) * Vm := by
    have hpre : UnitL2Ball (m + 1) = (splitEucMeasEquiv m) ⁻¹'
        { p : ℝ × EuclideanSpace ℝ (Fin m) |
          p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ ‖p.2‖ ≤ Real.sqrt (1 - p.1 ^ 2) } := by
      ext x
      simp only [UnitL2Ball, Metric.mem_closedBall, dist_zero_right, Set.mem_preimage,
        Set.mem_ofPred_eq, Set.mem_Icc, splitEucMeasEquiv_apply]
      have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + ‖WithLp.toLp 2 (fun j : Fin m => x j.succ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [Real.norm_eq_abs, sq_abs]
      constructor
      · intro hx
        have hsq : (x 0) ^ 2 + ‖WithLp.toLp 2 (fun j : Fin m => x j.succ)‖ ^ 2 ≤ 1 := by
          rw [← hnorm_sq]; nlinarith [norm_nonneg x]
        have hx0_sq : (x 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖WithLp.toLp 2 (fun j : Fin m => x j.succ)‖]
        refine ⟨⟨by nlinarith, by nlinarith⟩, Real.le_sqrt_of_sq_le (by linarith)⟩
      · rintro ⟨⟨h1, h2⟩, hrad⟩
        have hsq : ‖WithLp.toLp 2 (fun j : Fin m => x j.succ)‖ ^ 2 ≤ 1 - (x 0) ^ 2 := by
          have h3 := pow_le_pow_left₀ (norm_nonneg _) hrad 2
          rwa [Real.sq_sqrt (by nlinarith)] at h3
        have : ‖x‖ ^ 2 ≤ 1 := by rw [hnorm_sq]; linarith
        nlinarith [norm_nonneg x]
    rw [hpre, mp.measure_preimage_emb (splitEucMeasEquiv m).measurableEmbedding,
      hslice_vol (-1) 1 (by norm_num) (fun t => Real.sqrt (1 - t ^ 2))
        ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn)
        (fun _ _ => Real.sqrt_nonneg _)]
    congr 2
    -- Even integrand on [-1, 1] equals 2 * ∫_0^1.
    have hsplit : ∫ t in (-1 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m =
        (∫ t in (-1 : ℝ)..0, (Real.sqrt (1 - t ^ 2)) ^ m) +
        (∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (((continuous_const.sub (continuous_id.pow 2)).sqrt.pow m).intervalIntegrable _ _)
        (((continuous_const.sub (continuous_id.pow 2)).sqrt.pow m).intervalIntegrable _ _)).symm
    have heven : ∫ t in (-1 : ℝ)..0, (Real.sqrt (1 - t ^ 2)) ^ m =
        ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m := by
      have hsub := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (Real.sqrt (1 - t ^ 2)) ^ m)
        (a := (-1 : ℝ)) (b := 0)
      simp only [neg_zero, neg_neg, neg_sq] at hsub
      exact hsub
    linarith
  -- Evaluate volume of the sector S_e0 ≤ ENNReal.ofReal (F α) * Vm by splitting at t = cos α.
  have hS_vol : MeasureTheory.volume { x ∈ UnitL2Ball (m + 1) | Real.cos α * ‖x‖ ≤ inner ℝ e0 x } ≤
      ENNReal.ofReal ((∫ t in (0 : ℝ)..(Real.cos α), (t * Real.tan α) ^ m) +
        (∫ t in (Real.cos α)..1, (Real.sqrt (1 - t ^ 2)) ^ m)) * Vm := by
    let P1 : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
      { p | p.1 ∈ Set.Icc (0 : ℝ) (Real.cos α) ∧ ‖p.2‖ ≤ p.1 * Real.tan α }
    let P2 : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
      { p | p.1 ∈ Set.Icc (Real.cos α) 1 ∧ ‖p.2‖ ≤ Real.sqrt (1 - p.1 ^ 2) }
    have hsub : { x ∈ UnitL2Ball (m + 1) | Real.cos α * ‖x‖ ≤ inner ℝ e0 x } ⊆
        (splitEucMeasEquiv m) ⁻¹' (P1 ∪ P2) := by
      intro x ⟨hxB, hxC⟩
      have hinner_e0 : inner ℝ e0 x = x 0 := by
        dsimp [e0]
        rw [EuclideanSpace.inner_single_left]
        simp
      rw [hinner_e0] at hxC
      have hx_norm1 : ‖x‖ ≤ 1 := by simpa [UnitL2Ball, Metric.mem_closedBall, dist_zero_right] using hxB
      have hx0_nn : 0 ≤ x 0 := le_trans (mul_nonneg (le_of_lt hcos_pos) (norm_nonneg x)) hxC
      have hnorm_sq : ‖x‖ ^ 2 = (x 0) ^ 2 + ‖WithLp.toLp 2 (fun j : Fin m => x j.succ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [Real.norm_eq_abs, sq_abs]
      have hx0_le1 : x 0 ≤ 1 := by
        have hsq : (x 0) ^ 2 ≤ 1 := by
          have : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
          nlinarith [sq_nonneg ‖WithLp.toLp 2 (fun j : Fin m => x j.succ)‖]
        nlinarith
      simp only [Set.mem_preimage, Set.mem_union, splitEucMeasEquiv_apply]
      by_cases hle : x 0 ≤ Real.cos α
      · left
        refine ⟨⟨hx0_nn, hle⟩, ?_⟩
        -- cos α * ‖x‖ ≤ x 0 ⇒ (cos α)² * (x₀² + ‖y‖²) ≤ x₀² ⇒ ‖y‖ ≤ x₀ * tan α.
        have hsq : (Real.cos α) ^ 2 * ‖x‖ ^ 2 ≤ (x 0) ^ 2 := by
          have := pow_le_pow_left₀ (mul_nonneg (le_of_lt hcos_pos) (norm_nonneg x)) hxC 2
          rwa [mul_pow] at this
        rw [hnorm_sq] at hsq
        have hpyth := Real.sin_sq_add_cos_sq α
        have hysq : (Real.cos α) ^ 2 * ‖WithLp.toLp 2 (fun j : Fin m => x j.succ)‖ ^ 2 ≤
            (Real.sin α) ^ 2 * (x 0) ^ 2 := by nlinarith
        have htan : (x 0 * Real.tan α) ^ 2 = (Real.sin α) ^ 2 * (x 0) ^ 2 / (Real.cos α) ^ 2 := by
          rw [Real.tan_eq_sin_div_cos]; field_simp [ne_of_gt hcos_pos]
        have hyle : ‖WithLp.toLp 2 (fun j : Fin m => x j.succ)‖ ^ 2 ≤ (x 0 * Real.tan α) ^ 2 := by
          rw [htan, le_div_iff₀ (sq_pos_of_pos hcos_pos)]
          linarith
        have htan_nn : 0 ≤ Real.tan α := by
          rw [Real.tan_eq_sin_div_cos]; exact div_nonneg (le_of_lt hsin_pos) (le_of_lt hcos_pos)
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun j : Fin m => x j.succ)), mul_nonneg hx0_nn htan_nn]
      · right
        push Not at hle
        refine ⟨⟨le_of_lt hle, hx0_le1⟩, ?_⟩
        have hsq : (x 0) ^ 2 + ‖WithLp.toLp 2 (fun j : Fin m => x j.succ)‖ ^ 2 ≤ 1 := by
          rw [← hnorm_sq]; nlinarith [norm_nonneg x]
        exact Real.le_sqrt_of_sq_le (by linarith)
    have htan_nn : 0 ≤ Real.tan α := by
      rw [Real.tan_eq_sin_div_cos]; exact div_nonneg (le_of_lt hsin_pos) (le_of_lt hcos_pos)
    have h1 := hslice_vol 0 (Real.cos α) (le_of_lt hcos_pos) (fun t => t * Real.tan α)
      (continuous_id.mul continuous_const).continuousOn (fun t ht => mul_nonneg ht.1 htan_nn)
    have h2 := hslice_vol (Real.cos α) 1 (Real.cos_le_one α) (fun t => Real.sqrt (1 - t ^ 2))
      ((continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn) (fun _ _ => Real.sqrt_nonneg _)
    have hint1_nn : 0 ≤ ∫ t in (0 : ℝ)..(Real.cos α), (t * Real.tan α) ^ m :=
      intervalIntegral.integral_nonneg (le_of_lt hcos_pos) fun t ht =>
        pow_nonneg (mul_nonneg ht.1 htan_nn) m
    have hint2_nn : 0 ≤ ∫ t in (Real.cos α)..1, (Real.sqrt (1 - t ^ 2)) ^ m :=
      intervalIntegral.integral_nonneg (Real.cos_le_one α) fun t _ =>
        pow_nonneg (Real.sqrt_nonneg _) m
    calc MeasureTheory.volume { x ∈ UnitL2Ball (m + 1) | Real.cos α * ‖x‖ ≤ inner ℝ e0 x }
        ≤ MeasureTheory.volume ((splitEucMeasEquiv m) ⁻¹' (P1 ∪ P2)) :=
          MeasureTheory.measure_mono hsub
      _ = (MeasureTheory.volume.prod MeasureTheory.volume) (P1 ∪ P2) :=
          mp.measure_preimage_emb (splitEucMeasEquiv m).measurableEmbedding _
      _ ≤ (MeasureTheory.volume.prod MeasureTheory.volume) P1 +
            (MeasureTheory.volume.prod MeasureTheory.volume) P2 :=
          MeasureTheory.measure_union_le P1 P2
      _ = ENNReal.ofReal (∫ t in (0 : ℝ)..(Real.cos α), (t * Real.tan α) ^ m) * Vm +
            ENNReal.ofReal (∫ t in (Real.cos α)..1, (Real.sqrt (1 - t ^ 2)) ^ m) * Vm := by
          rw [h1, h2]
      _ = ENNReal.ofReal ((∫ t in (0 : ℝ)..(Real.cos α), (t * Real.tan α) ^ m) +
            (∫ t in (Real.cos α)..1, (Real.sqrt (1 - t ^ 2)) ^ m)) * Vm := by
          rw [← add_mul, ← ENNReal.ofReal_add hint1_nn hint2_nn]
  -- Evaluate the two 1D integrals via substitution t = cos θ and apply FTC + step_spherical_cap_integral_bound.
  have hI1 : ∫ t in (0 : ℝ)..(Real.cos α), (t * Real.tan α) ^ m =
      ((Real.sin α) ^ m * Real.cos α) / ((m : ℝ) + 1) := by
    have hrew : (fun t : ℝ => (t * Real.tan α) ^ m) =
        fun t : ℝ => (Real.tan α) ^ m * t ^ m := by
      ext t; rw [mul_pow, mul_comm]
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero m), sub_zero]
    rw [Real.tan_eq_sin_div_cos, div_pow, pow_succ]
    have hne : Real.cos α ≠ 0 := ne_of_gt hcos_pos
    field_simp [hne]
  have hI2_general : ∀ β : ℝ, 0 ≤ β → β ≤ Real.pi / 2 →
      ∫ t in (Real.cos β)..1, (Real.sqrt (1 - t ^ 2)) ^ m =
        ∫ θ in (0 : ℝ)..β, (Real.sin θ) ^ (m + 1) := by
    intro β hβ0 hβ1
    have hsubst := intervalIntegral.integral_comp_mul_deriv'
      (a := (0 : ℝ)) (b := β)
      (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (g := fun t => (Real.sqrt (1 - t ^ 2)) ^ m)
      (fun θ _ => Real.hasDerivAt_cos θ)
      Real.continuous_sin.neg.continuousOn
      ((continuous_const.sub (continuous_id.pow 2)).sqrt.pow m).continuousOn
    rw [Real.cos_zero] at hsubst
    rw [intervalIntegral.integral_symm, ← hsubst]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    have hθ' : 0 ≤ θ ∧ θ ≤ β := by simpa [Set.uIcc_of_le hβ0] using hθ
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ'.1 (by linarith [hθ'.2, Real.pi_pos])
    have hsq : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [Function.comp_apply]
    rw [hsq, Real.sqrt_sq hsin_nn, pow_succ]
    ring
  have hI2_α := hI2_general α (le_of_lt hα0) (le_of_lt hα1)
  have hI2_pi2 : ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (m + 1) := by
    simpa [Real.cos_pi_div_two] using hI2_general (Real.pi / 2) (by positivity) (le_refl _)
  have hFTC_α := sector_slice_ftc_identity m hm α (le_of_lt hα0) (le_of_lt hα1)
  have hFTC_pi2 := sector_slice_ftc_identity m hm (Real.pi / 2) (by positivity) (le_refl _)
  rw [Real.cos_pi_div_two, mul_zero, zero_div, zero_add] at hFTC_pi2
  -- Combine with step_spherical_cap_integral_bound!
  have hcap := step_spherical_cap_integral_bound (m + 1) (by omega) α (le_of_lt hα0) (le_of_lt hα1)
  have hI_pi2_pos : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (m - 1) :=
    sin_pow_integral_pos (m - 1)
  have hcap_mul : ∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ (m - 1) ≤
      (1 / 2 : ℝ) * (Real.sin α) ^ m *
        (2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sin θ) ^ (m - 1)) := by
    have h1 : (m + 1) - 2 = m - 1 := by omega
    have h2 : (m + 1) - 1 = m := by omega
    rw [h1, h2] at hcap
    exact (div_le_iff₀ (by positivity)).mp hcap
  have hratio_real :
      (∫ t in (0 : ℝ)..(Real.cos α), (t * Real.tan α) ^ m) +
        (∫ t in (Real.cos α)..1, (Real.sqrt (1 - t ^ 2)) ^ m) ≤
      (1 / 2 : ℝ) * (Real.sin α) ^ m *
        (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m) := by
    rw [hI1, hI2_α, hFTC_α, hI2_pi2, hFTC_pi2]
    have hfac_nn : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcap_mul hfac_nn
    linarith
  have hRHS_nn : 0 ≤ 2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m := by
    have : 0 ≤ ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => pow_nonneg (Real.sqrt_nonneg _) m
    linarith
  have hm_eq : (m + 1) - 1 = m := by omega
  rw [hm_eq, hB_vol]
  calc MeasureTheory.volume { x ∈ UnitL2Ball (m + 1) | Real.cos α * ‖x‖ ≤ inner ℝ e0 x }
      ≤ ENNReal.ofReal ((∫ t in (0 : ℝ)..(Real.cos α), (t * Real.tan α) ^ m) +
          (∫ t in (Real.cos α)..1, (Real.sqrt (1 - t ^ 2)) ^ m)) * Vm := hS_vol
    _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (Real.sin α) ^ m *
          (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m)) * Vm :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hratio_real) bot_le
    _ = ENNReal.ofReal ((1 / 2 : ℝ) * (Real.sin α) ^ m) *
          (ENNReal.ofReal (2 * ∫ t in (0 : ℝ)..1, (Real.sqrt (1 - t ^ 2)) ^ m) * Vm) := by
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Theorem 4.2(b): Euclidean ball `B₂^n` lower bound. -/
theorem thm_miplp_collapse_b (n : ℕ) (hn : 2 ≤ n) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : CompactConvexBody K) (hR : HasDirectMipLPRepr f k s_cont K)
    (hInner : UnitL2Ball n ⊆ K)
    (hOuter : K ⊆ (1 + ε) • UnitL2Ball n) :
    ((n : ℝ) - 1) / 2 * Real.logb 2 ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) + 1 < (f : ℝ) ∧
    ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / (2 * ε)) + 1 ≤
      ((n : ℝ) - 1) / 2 * Real.logb 2 ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) + 1 := by
  rcases thm_miplp_collapse_a n hn f k s_cont hf K hK hR with
    ⟨_, N, hN_card, hN_unit, hK_poly, _⟩
  have hN_lt_2f : N.card < 2 ^ f :=
    lt_of_le_of_lt hN_card (choose_div_two_lt_two_pow hf)
  -- For every ν ∈ N, supportFun K ν ≥ 1 (from UnitL2Ball n ⊆ K).
  have hsup_ge1 : ∀ ν ∈ N, 1 ≤ supportFun K ν := by
    intro ν hν
    have hν_B : ν ∈ UnitL2Ball n := by
      simp [UnitL2Ball, Metric.mem_closedBall, dist_zero_right, hN_unit ν hν]
    have hle := supportFun_ge_inner hK.1 ν (hInner hν_B)
    rw [real_inner_self_eq_norm_sq, hN_unit ν hν] at hle
    linarith
  -- Set α = arccos(1 / (1 + ε)) ∈ (0, π / 2).
  let α : ℝ := Real.arccos (1 / (1 + ε))
  have hcos_val : Real.cos α = 1 / (1 + ε) :=
    Real.cos_arccos (by have h0 : (0 : ℝ) < 1 / (1 + ε) := by positivity
                        linarith)
      ((div_le_one (by linarith)).mpr (by linarith))
  have hα0 : 0 < α := by
    dsimp [α]
    rw [Real.arccos_pos]
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hα1 : α < Real.pi / 2 := by
    dsimp [α]
    rw [Real.arccos_lt_pi_div_two]
    positivity
  have hsin_sq : (Real.sin α) ^ 2 = (2 * ε + ε ^ 2) / (1 + ε) ^ 2 := by
    have hpyth := Real.sin_sq_add_cos_sq α
    rw [hcos_val] at hpyth
    have hne : (1 + ε) ≠ 0 := by linarith
    have h1 : (Real.sin α) ^ 2 = 1 - (1 / (1 + ε)) ^ 2 := by linarith
    rw [h1]
    field_simp [hne]
    ring
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  -- Cover UnitL2Ball n \ {0} by the spherical sectors Sec(ν, α) for ν ∈ N.
  have hcov : UnitL2Ball n \ {0} ⊆
      ⋃ ν ∈ N, { x ∈ UnitL2Ball n | Real.cos α * ‖x‖ ≤ inner ℝ ν x } := by
    intro x ⟨hxB, hx0⟩
    have hx_ne : x ≠ 0 := by simpa using hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hx_pos)),
        inv_mul_cancel₀ (ne_of_gt hx_pos)]
    -- Show ∃ ν ∈ N, 1 / (1 + ε) ≤ inner ℝ ν u.
    have hex_ν : ∃ ν ∈ N, 1 / (1 + ε) ≤ inner ℝ ν u := by
      by_contra hno
      push Not at hno
      -- If N is empty, K = univ contradicting hOuter; else pick t > 1 + ε with t • u ∈ K.
      by_cases hN_ne : N.Nonempty
      · let ratios := N.image (fun ν => inner ℝ ν u / supportFun K ν)
        let M := ratios.max' (hN_ne.image _)
        have hM_lt : M < 1 / (1 + ε) := by
          rcases Finset.mem_image.mp (Finset.max'_mem ratios (hN_ne.image _)) with ⟨ν, hνN, heq⟩
          dsimp only [M]
          rw [← heq]
          have hs1 : 1 ≤ supportFun K ν := hsup_ge1 ν hνN
          have hlt := hno ν hνN
          have hle : inner ℝ ν u / supportFun K ν ≤ max (inner ℝ ν u) 0 := by
            by_cases h0 : 0 ≤ inner ℝ ν u
            · rw [max_eq_left h0]
              exact div_le_self h0 hs1
            · push Not at h0
              rw [max_eq_right (le_of_lt h0)]
              exact div_nonpos_of_nonpos_of_nonneg (le_of_lt h0) (by linarith)
          have hmax_lt : max (inner ℝ ν u) 0 < 1 / (1 + ε) :=
            max_lt hlt (by positivity)
          exact lt_of_le_of_lt hle hmax_lt
        let M' : ℝ := max M 0
        have hM'_lt : M' < 1 / (1 + ε) := max_lt hM_lt (by positivity)
        let t : ℝ := (1 + ε) + ((1 - (1 + ε) * M') / 2) / (M' + 1)
        have h1M : 0 < 1 - (1 + ε) * M' := by
          have := (lt_div_iff₀ (by linarith : 0 < 1 + ε)).mp hM'_lt
          linarith
        have ht_gt : 1 + ε < t := by
          dsimp [t]
          have : 0 < ((1 - (1 + ε) * M') / 2) / (M' + 1) := by
            have hM'_nn : 0 ≤ M' := le_max_right M 0
            positivity
          linarith
        have htM : t * M' ≤ 1 := by
          dsimp [t]
          have hM'_nn : 0 ≤ M' := le_max_right M 0
          have hden : 0 < M' + 1 := by linarith
          have hfrac : ((1 - (1 + ε) * M') / 2) / (M' + 1) * M' ≤ (1 - (1 + ε) * M') / 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hden]
            nlinarith
          nlinarith
        have htu_K : t • u ∈ K := by
          rw [hK_poly]
          simp only [Set.mem_iInter, Set.mem_ofPred_eq]
          intro ν hνN
          rw [inner_smul_right]
          have hs_pos : 0 < supportFun K ν := lt_of_lt_of_le (by norm_num) (hsup_ge1 ν hνN)
          have hle_M : inner ℝ ν u / supportFun K ν ≤ M :=
            Finset.le_max' ratios _ (Finset.mem_image.mpr ⟨ν, hνN, rfl⟩)
          have hle_M' : inner ℝ ν u / supportFun K ν ≤ M' := le_trans hle_M (le_max_left M 0)
          have hinner_le : inner ℝ ν u ≤ M' * supportFun K ν := (div_le_iff₀ hs_pos).mp hle_M'
          have hmul := mul_le_mul_of_nonneg_left hinner_le (by linarith : 0 ≤ t)
          nlinarith
        have htu_out := hOuter htu_K
        rcases Set.mem_smul_set.mp htu_out with ⟨z, hzB, hzeq⟩
        have hz1 : ‖z‖ ≤ 1 := by simpa [UnitL2Ball, Metric.mem_closedBall, dist_zero_right] using hzB
        have hnorm_tu : ‖t • u‖ = t := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
        have hnorm_z : ‖(1 + ε) • z‖ ≤ 1 + ε := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
        rw [hzeq] at hnorm_z
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hN_ne
        have hK_univ : K = Set.univ := by rw [hK_poly, hN_ne]; simp
        have hmem : ((2 + ε) • u) ∈ K := by rw [hK_univ]; trivial
        rcases Set.mem_smul_set.mp (hOuter hmem) with ⟨z, hzB, hzeq⟩
        have hz1 : ‖z‖ ≤ 1 := by simpa [UnitL2Ball, Metric.mem_closedBall, dist_zero_right] using hzB
        have hnorm_l : ‖(2 + ε) • u‖ = 2 + ε := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
        have hnorm_r : ‖(1 + ε) • z‖ ≤ 1 + ε := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
        rw [hzeq] at hnorm_r
        linarith
    rcases hex_ν with ⟨ν, hνN, hν_ge⟩
    refine Set.mem_iUnion₂.mpr ⟨ν, hνN, hxB, ?_⟩
    rw [hcos_val]
    have hmul := mul_le_mul_of_nonneg_right hν_ge (le_of_lt hx_pos)
    have hrew : inner ℝ ν u * ‖x‖ = inner ℝ ν x := by
      dsimp [u]
      rw [inner_smul_right, mul_comm, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hx_pos), one_mul]
    linarith
  -- Volume comparison cancels vol(UnitL2Ball n) > 0.
  have hB_pos : 0 < MeasureTheory.volume (UnitL2Ball n) := by
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ UnitL2Ball n :=
      Metric.ball_subset_closedBall
    exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self (by norm_num)⟩)
      (MeasureTheory.measure_mono hsub)
  have hB_fin : MeasureTheory.volume (UnitL2Ball n) ≠ ⊤ :=
    ne_of_lt (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top
  have h0_vol : MeasureTheory.volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    rw [← Metric.closedBall_zero, volume_closedBall_euc n (by omega) 0 (le_refl 0),
      zero_pow (by omega : n ≠ 0), ENNReal.ofReal_zero, zero_mul]
  have hdiff_eq : MeasureTheory.volume (UnitL2Ball n \ {0}) = MeasureTheory.volume (UnitL2Ball n) :=
    MeasureTheory.measure_sdiff_null h0_vol
  have hvol_le : MeasureTheory.volume (UnitL2Ball n) ≤
      ENNReal.ofReal ((N.card : ℝ) * ((1 / 2 : ℝ) * (Real.sin α) ^ (n - 1))) *
        MeasureTheory.volume (UnitL2Ball n) := by
    conv_lhs => rw [← hdiff_eq]
    calc MeasureTheory.volume (UnitL2Ball n \ {0})
        ≤ MeasureTheory.volume (⋃ ν ∈ N, { x ∈ UnitL2Ball n | Real.cos α * ‖x‖ ≤ inner ℝ ν x }) :=
          MeasureTheory.measure_mono hcov
      _ ≤ ∑ ν ∈ N, MeasureTheory.volume { x ∈ UnitL2Ball n | Real.cos α * ‖x‖ ≤ inner ℝ ν x } :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ ≤ ∑ _ν ∈ N, ENNReal.ofReal ((1 / 2 : ℝ) * (Real.sin α) ^ (n - 1)) *
            MeasureTheory.volume (UnitL2Ball n) :=
          Finset.sum_le_sum fun ν hν => volume_spherical_sector_le n hn ν (hN_unit ν hν) α hα0 hα1
      _ = ENNReal.ofReal ((N.card : ℝ) * ((1 / 2 : ℝ) * (Real.sin α) ^ (n - 1))) *
            MeasureTheory.volume (UnitL2Ball n) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h1_le : (1 : ℝ) ≤ (N.card : ℝ) * ((1 / 2 : ℝ) * (Real.sin α) ^ (n - 1)) := by
    have hof : ENNReal.ofReal 1 ≤ ENNReal.ofReal ((N.card : ℝ) * ((1 / 2 : ℝ) * (Real.sin α) ^ (n - 1))) := by
      by_contra hlt
      push Not at hlt
      have hstrict : ENNReal.ofReal ((N.card : ℝ) * ((1 / 2 : ℝ) * (Real.sin α) ^ (n - 1))) *
            MeasureTheory.volume (UnitL2Ball n) <
          ENNReal.ofReal 1 * MeasureTheory.volume (UnitL2Ball n) := by
        rw [mul_comm _ (MeasureTheory.volume (UnitL2Ball n)), mul_comm _ (MeasureTheory.volume (UnitL2Ball n))]
        exact ENNReal.mul_lt_mul_right (ne_of_gt hB_pos) hB_fin hlt
      simp only [ENNReal.ofReal_one, one_mul] at hstrict
      exact not_lt_of_ge hvol_le hstrict
    have hrhs_nn : 0 ≤ (N.card : ℝ) * ((1 / 2 : ℝ) * (Real.sin α) ^ (n - 1)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hsin_pos) _))
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hof
  -- Deduce 2 * ((1 + ε)² / (2ε + ε²))^((n - 1)/2) ≤ N.card < 2^f.
  have hpow_sin : ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) ^ (((n : ℝ) - 1) / 2) =
      1 / (Real.sin α) ^ (n - 1) := by
    have hratio_eq : (1 + ε) ^ 2 / (2 * ε + ε ^ 2) = ((Real.sin α) ^ 2)⁻¹ := by
      rw [hsin_sq, inv_div]
    rw [hratio_eq, Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast (Real.sin α) 2,
      ← Real.rpow_mul (le_of_lt hsin_pos), Nat.cast_ofNat]
    have hexp : (2 : ℝ) * (((n : ℝ) - 1) / 2) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    rw [hexp, Real.rpow_natCast, one_div]
  have hlower_lt_2f : 2 * ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) ^ (((n : ℝ) - 1) / 2) < (2 : ℝ) ^ f := by
    have hN_ge : 2 * (1 / (Real.sin α) ^ (n - 1)) ≤ (N.card : ℝ) := by
      have hsp : 0 < (Real.sin α) ^ (n - 1) := pow_pos hsin_pos _
      rw [mul_one_div, div_le_iff₀ hsp]
      linarith
    have hN_ltR : (N.card : ℝ) < (2 : ℝ) ^ f := by exact_mod_cast hN_lt_2f
    rw [hpow_sin]
    linarith
  have hpart1 : ((n : ℝ) - 1) / 2 * Real.logb 2 ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) + 1 < (f : ℝ) := by
    have hratio_pos : 0 < (1 + ε) ^ 2 / (2 * ε + ε ^ 2) := by positivity
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlower_lt_2f
    rw [Real.logb_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hratio_pos _)),
      Real.logb_self_eq_one (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos hratio_pos,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    linarith
  have hpart2 : ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / (2 * ε)) + 1 ≤
      ((n : ℝ) - 1) / 2 * Real.logb 2 ((1 + ε) ^ 2 / (2 * ε + ε ^ 2)) + 1 := by
    have harg : 1 / (2 * ε) ≤ (1 + ε) ^ 2 / (2 * ε + ε ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hlog_le := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) harg
    have hn_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    nlinarith
  exact ⟨hpart1, hpart2⟩

/-! ### Part 3: Clarkson's Inequality & `ℓ_p`-Ball Lower Bounds (Theorem 4.2(c)) -/

/-- Scalar Clarkson inequality for `r ≥ 2`: `|(a+b)/2|^r + |(a-b)/2|^r ≤ (|a|^r + |b|^r)/2`. -/
private lemma clarkson_scalar {r : ℝ} (hr : 2 ≤ r) (a b : ℝ) :
    |(a + b) / 2| ^ r + |(a - b) / 2| ^ r ≤ (|a| ^ r + |b| ^ r) / 2 := by
  let s : ℝ := r / 2
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hr_eq : r = 2 * s := by dsimp [s]; ring
  let x : ℝ := ((a + b) / 2) ^ 2
  let y : ℝ := ((a - b) / 2) ^ 2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  have h1 : |(a + b) / 2| ^ r = x ^ s := by
    rw [hr_eq, Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  have h2 : |(a - b) / 2| ^ r = y ^ s := by
    rw [hr_eq, Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  have ha : |a| ^ r = (a ^ 2) ^ s := by
    rw [hr_eq, Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  have hb : |b| ^ r = (b ^ 2) ^ s := by
    rw [hr_eq, Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  rw [h1, h2, ha, hb]
  -- Superadditivity: x^s + y^s ≤ (x + y)^s for x, y ≥ 0 and s ≥ 1.
  have hsuper : x ^ s + y ^ s ≤ (x + y) ^ s := by
    rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      rw [hx0, hy0, add_zero, Real.zero_rpow (by linarith)]
      linarith
    · have hu_le : x / (x + y) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hv_le : y / (x + y) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hu_pow : (x / (x + y)) ^ s ≤ x / (x + y) :=
        Real.rpow_le_self_of_le_one (div_nonneg hx (le_of_lt hpos)) hu_le hs
      have hv_pow : (y / (x + y)) ^ s ≤ y / (x + y) :=
        Real.rpow_le_self_of_le_one (div_nonneg hy (le_of_lt hpos)) hv_le hs
      rw [Real.div_rpow hx (le_of_lt hpos)] at hu_pow
      rw [Real.div_rpow hy (le_of_lt hpos)] at hv_pow
      have hsum : x ^ s / (x + y) ^ s + y ^ s / (x + y) ^ s ≤ 1 := by
        have hxy : x / (x + y) + y / (x + y) = 1 := by
          rw [← add_div, div_self (ne_of_gt hpos)]
        linarith
      rw [← add_div, div_le_one (Real.rpow_pos_of_pos hpos s)] at hsum
      exact hsum
  -- Convexity of t ↦ t^s on [0, ∞) for s ≥ 1: ((a² + b²)/2)^s ≤ ((a²)^s + (b²)^s)/2.
  have hxy_eq : x + y = (1 / 2 : ℝ) * a ^ 2 + (1 / 2 : ℝ) * b ^ 2 := by
    dsimp [x, y]; ring
  have hconv := (convexOn_rpow hs).2 (Set.mem_Ici.mpr (sq_nonneg a)) (Set.mem_Ici.mpr (sq_nonneg b))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  rw [← hxy_eq] at hconv
  linarith

/-- Theorem 4.2(c), proof step: Clarkson's inequality for `r ≥ 2`. -/
theorem step_clarkson_inequality {n : ℕ} (r : ℝ) (hr : 2 ≤ r)
    (u v : EuclideanSpace ℝ (Fin n)) :
    (lpNorm r ((1 / 2 : ℝ) • (u + v))) ^ r + (lpNorm r ((1 / 2 : ℝ) • (u - v))) ^ r ≤
      ((lpNorm r u) ^ r + (lpNorm r v) ^ r) / 2 := by
  have hr_pos : 0 < r := by linarith
  have hlp_pow : ∀ w : EuclideanSpace ℝ (Fin n),
      (lpNorm r w) ^ r = ∑ i : Fin n, |w i| ^ r := by
    intro w
    unfold lpNorm
    rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel (ne_of_gt hr_pos), Real.rpow_one]
  rw [hlp_pow, hlp_pow, hlp_pow, hlp_pow, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ((1 / 2 : ℝ) • (u + v)) i = (u i + v i) / 2 := by simp; ring
  have h2 : ((1 / 2 : ℝ) • (u - v)) i = (u i - v i) / 2 := by simp; ring
  rw [h1, h2]
  exact clarkson_scalar hr (u i) (v i)

/-! ### Part 3b: `ℓ_p` Norm Helpers, Hölder, Dual Witness, and Theorem 4.2(c) -/

private lemma lpNorm_nonneg {n : ℕ} {p : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lpNorm p x := by
  unfold lpNorm
  exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) _

private lemma lpNorm_rpow_eq_sum {n : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    (lpNorm p x) ^ p = ∑ i : Fin n, |x i| ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel (ne_of_gt hp), Real.rpow_one]

private lemma lpNorm_eq_zero_iff {n : ℕ} {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h0
    have hsum : ∑ i : Fin n, |x i| ^ p = 0 := by
      rw [← lpNorm_rpow_eq_sum hp x, h0, Real.zero_rpow (ne_of_gt hp)]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Real.rpow_nonneg (abs_nonneg (x i)) p).mp hsum
    ext i
    have hi := hall i (Finset.mem_univ i)
    have habs : |x i| = 0 := by
      by_contra hne
      have hpos : 0 < |x i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos p) hi
    exact abs_eq_zero.mp habs
  · rintro rfl
    unfold lpNorm
    simp only [PiLp.zero_apply, abs_zero, Real.zero_rpow (ne_of_gt hp), Finset.sum_const_zero,
      Real.zero_rpow (ne_of_gt (one_div_pos.mpr hp))]

private lemma lpNorm_smul {n : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  have hrew : ∑ i : Fin n, |(c • x) i| ^ p = |c| ^ p * ∑ i : Fin n, |x i| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
  rw [hrew, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel (ne_of_gt hp), Real.rpow_one]

private lemma lpNorm_add_le {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  unfold lpNorm
  simpa only [PiLp.add_apply] using
    Real.Lp_add_le (s := (Finset.univ : Finset (Fin n))) (f := fun i => x i) (g := fun i => y i) hp

private lemma lpNorm_holder {n : ℕ} {p : ℝ} (hp : 1 < p) (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u v ≤ lpNorm p u * lpNorm (p / (p - 1)) v := by
  have hconj : Real.HolderConjugate p (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have h1 : inner ℝ u v ≤ ∑ i : Fin n, |u i| * |v i| := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact le_trans (le_abs_self _) (by rw [abs_mul])
  have h2 := Real.inner_le_Lp_mul_Lq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => |u i|) (g := fun i => |v i|) hconj
  simp only [abs_abs] at h2
  exact le_trans h1 h2

private lemma exists_lp_dual_witness {n : ℕ} {p : ℝ} (hp : 1 < p)
    (u : EuclideanSpace ℝ (Fin n)) (hu : u ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin n),
      lpNorm p w = 1 ∧ inner ℝ u w = lpNorm (p / (p - 1)) u := by
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := by
    dsimp [q]; rw [one_lt_div (by linarith : 0 < p - 1)]; linarith
  have hq_pos : 0 < q := by linarith
  have hp_pos : 0 < p := by linarith
  have hqp : (q - 1) * p = q := by
    dsimp [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring
  let M : ℝ := lpNorm q u
  have hM_pos : 0 < M := lt_of_le_of_ne (lpNorm_nonneg u) (Ne.symm (mt (lpNorm_eq_zero_iff hq_pos u).mp hu))
  let w : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n => (if 0 ≤ u i then (1 : ℝ) else -1) * (|u i| / M) ^ (q - 1))
  have hw_abs : ∀ i : Fin n, |w i| = (|u i| / M) ^ (q - 1) := by
    intro i
    simp only [w, abs_mul]
    have hsgn : |if 0 ≤ u i then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
    rw [hsgn, one_mul, abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) (le_of_lt hM_pos)) _)]
  have hw_norm : lpNorm p w = 1 := by
    have hpow : (lpNorm p w) ^ p = 1 := by
      rw [lpNorm_rpow_eq_sum hp_pos]
      have hterm : ∀ i : Fin n, |w i| ^ p = |u i| ^ q / M ^ q := by
        intro i
        rw [hw_abs i, ← Real.rpow_mul (div_nonneg (abs_nonneg _) (le_of_lt hM_pos)), hqp,
          Real.div_rpow (abs_nonneg _) (le_of_lt hM_pos)]
      simp_rw [hterm, ← Finset.sum_div, ← lpNorm_rpow_eq_sum hq_pos u]
      exact div_self (ne_of_gt (Real.rpow_pos_of_pos hM_pos q))
    have hnn := lpNorm_nonneg (p := p) w
    have h1 : ((lpNorm p w) ^ p) ^ (1 / p) = (1 : ℝ) ^ (1 / p) := by rw [hpow]
    rwa [← Real.rpow_mul hnn, mul_one_div_cancel (ne_of_gt hp_pos), Real.rpow_one, Real.one_rpow] at h1
  have hinner : inner ℝ u w = M := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    have hterm : ∀ i : Fin n, w i * u i = |u i| ^ q / M ^ (q - 1) := by
      intro i
      dsimp only [w]
      have hsgn : (if 0 ≤ u i then (1 : ℝ) else -1) * u i = |u i| := by
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push Not at h; rw [neg_one_mul, abs_of_neg h]
      calc (if 0 ≤ u i then (1 : ℝ) else -1) * (|u i| / M) ^ (q - 1) * u i
          = (|u i| / M) ^ (q - 1) * ((if 0 ≤ u i then (1 : ℝ) else -1) * u i) := by ring
        _ = (|u i| / M) ^ (q - 1) * |u i| := by rw [hsgn]
        _ = |u i| ^ (q - 1) / M ^ (q - 1) * |u i| := by
            rw [Real.div_rpow (abs_nonneg _) (le_of_lt hM_pos)]
        _ = (|u i| ^ (q - 1) * |u i| ^ (1 : ℝ)) / M ^ (q - 1) := by rw [Real.rpow_one]; ring
        _ = |u i| ^ q / M ^ (q - 1) := by
            by_cases hui : u i = 0
            · simp [hui, Real.zero_rpow (ne_of_gt hq_pos)]
            · rw [← Real.rpow_add (abs_pos.mpr hui), sub_add_cancel]
    simp_rw [hterm, ← Finset.sum_div, ← lpNorm_rpow_eq_sum hq_pos u]
    have hMq : M ^ q = M ^ (q - 1) * M := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add hM_pos, Real.rpow_one]
    rw [hMq, mul_div_cancel_left₀ _ (ne_of_gt (Real.rpow_pos_of_pos hM_pos _))]
  exact ⟨w, hw_norm, hinner⟩

private lemma bernoulli_rpow_ge {r t : ℝ} (hr : 1 ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - r * t ≤ (1 - t) ^ r := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  have h1t : 1 - t < 1 := by linarith
  have hderiv : ∀ s ∈ Set.Ioo (1 - t) 1, HasDerivAt (fun x : ℝ => x ^ r) (r * s ^ (r - 1)) s := by
    intro s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hs_pos))
  have hcont : ContinuousOn (fun x : ℝ => x ^ r) (Set.Icc (1 - t) 1) :=
    fun s hs => (Real.continuousAt_rpow_const s r (Or.inr (by linarith))).continuousWithinAt
  rcases exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ r) (fun s => r * s ^ (r - 1))
      h1t hcont hderiv with ⟨c, ⟨hc1, hc2⟩, hslope⟩
  rw [Real.one_rpow] at hslope
  have hdiff : 1 - (1 - t) ^ r = r * c ^ (r - 1) * t := by
    have hden : (1 : ℝ) - (1 - t) = t := by ring
    rw [hden, eq_div_iff (ne_of_gt ht_pos)] at hslope
    linarith
  have hc_pow : c ^ (r - 1) ≤ 1 :=
    Real.rpow_le_one (by linarith) (le_of_lt hc2) (by linarith)
  have hmul_le : r * c ^ (r - 1) * t ≤ r * 1 * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_pow (by linarith)) (le_of_lt ht_pos)
  linarith

private lemma unitLpBall_volume_props (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr : 1 < r) :
    0 < MeasureTheory.volume (UnitLpBall n r) ∧
    MeasureTheory.volume (UnitLpBall n r) ≠ ⊤ ∧
    MeasurableSet (UnitLpBall n r) := by
  have hr_pos : 0 < r := by linarith
  have hclosed : IsClosed (UnitLpBall n r) := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) => lpNorm r x) := by
      unfold lpNorm
      refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
      exact continuous_finsetSum Finset.univ fun i _ =>
        ((EuclideanSpace.proj i).continuous.abs).rpow_const (fun _ => Or.inr (le_of_lt hr_pos))
    exact isClosed_le hcont continuous_const
  have hsub_outer : UnitLpBall n r ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ)) := by
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i : Fin n, |x i| ≤ 1 := by
      intro i
      have h1 : |x i| ^ r ≤ ∑ j : Fin n, |x j| ^ r :=
        Finset.single_le_sum (fun j _ => Real.rpow_nonneg (abs_nonneg _) r) (Finset.mem_univ i)
      have h2 : ∑ j : Fin n, |x j| ^ r ≤ 1 := by
        rw [← lpNorm_rpow_eq_sum hr_pos]
        exact Real.rpow_le_one (lpNorm_nonneg x) hx (le_of_lt hr_pos)
      have h3 : |x i| ^ r ≤ (1 : ℝ) ^ r := by rw [Real.one_rpow]; linarith
      exact (Real.rpow_le_rpow_iff (abs_nonneg _) (by norm_num) hr_pos).mp h3
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Real.norm_eq_abs]
          nlinarith [hcoord i, abs_nonneg (x i)]
      _ = (n : ℝ) := by simp
  have hcomp : IsCompact (UnitLpBall n r) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt (n : ℝ))).of_isClosed_subset
      hclosed hsub_outer
  have hsub_inner : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) ^ (-(1 / r))) ⊆ UnitLpBall n r := by
    intro x hx
    have hrad : ‖x‖ < (n : ℝ) ^ (-(1 / r)) := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsum : ∑ i : Fin n, |x i| ^ r ≤ 1 := by
      calc ∑ i : Fin n, |x i| ^ r
          ≤ ∑ _i : Fin n, ((n : ℝ) ^ (-(1 / r))) ^ r := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle : |x i| ≤ (n : ℝ) ^ (-(1 / r)) :=
              le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) (le_of_lt hrad)
            exact Real.rpow_le_rpow (abs_nonneg _) hle (le_of_lt hr_pos)
        _ = (n : ℝ) * ((n : ℝ) ^ (-(1 / r))) ^ r := by simp
        _ = 1 := by
            rw [← Real.rpow_mul (le_of_lt hn_pos), neg_mul, one_div_mul_cancel (ne_of_gt hr_pos),
              Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hn_pos)]
    unfold UnitLpBall lpNorm
    change (∑ i : Fin n, |x i| ^ r) ^ (1 / r) ≤ 1
    exact Real.rpow_le_one (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hsum
      (by positivity)
  have hpos : 0 < MeasureTheory.volume (UnitLpBall n r) :=
    lt_of_lt_of_le (Metric.isOpen_ball.measure_pos _
      ⟨0, Metric.mem_ball_self (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)⟩)
      (MeasureTheory.measure_mono hsub_inner)
  exact ⟨hpos, ne_of_lt hcomp.measure_lt_top, hclosed.measurableSet⟩

/-- Theorem 4.2(c): `ℓ_p`-ball lower bound for all `1 < p < ∞`. -/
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
  dsimp only
  let q : ℝ := p / (p - 1)
  let r : ℝ := max p q
  have hp_pos : 0 < p := by linarith
  have hq : 1 < q := by dsimp [q]; rw [one_lt_div (by linarith : 0 < p - 1)]; linarith
  have hq_pos : 0 < q := by linarith
  have hqp_dual : q / (q - 1) = p := by
    dsimp [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring
  have hr_ge2 : 2 ≤ r := by
    by_cases hp2 : 2 ≤ p
    · exact le_trans hp2 (le_max_left p q)
    · push Not at hp2
      have hq2 : 2 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by linarith : 0 < p - 1)]; linarith
      exact le_trans hq2 (le_max_right p q)
  have hr_pos : 0 < r := by linarith
  have hr_gt1 : 1 < r := by linarith
  -- Collapse K to a polytope with N.card < 2^f facets.
  rcases thm_miplp_collapse_a n hn f k s_cont hf K hK hR with
    ⟨_, N, hN_card, hN_unit, hK_poly, _⟩
  have hN_lt_2f : N.card < 2 ^ f := lt_of_le_of_lt hN_card (choose_div_two_lt_two_pow hf)
  -- Every ν ∈ N has supportFun K ν > 0 (since 0 ∈ interior (UnitLpBall n p) ⊆ K).
  have hsup_pos : ∀ ν ∈ N, 0 < supportFun K ν := by
    intro ν hν
    have hν_ne : ν ≠ 0 := by
      intro h
      have h1 := hN_unit ν hν
      rw [h, norm_zero] at h1
      norm_num at h1
    have hν_lp_pos : 0 < lpNorm p ν :=
      lt_of_le_of_ne (lpNorm_nonneg ν) (Ne.symm (mt (lpNorm_eq_zero_iff hp_pos ν).mp hν_ne))
    let z : EuclideanSpace ℝ (Fin n) := (lpNorm p ν)⁻¹ • ν
    have hz_B : z ∈ UnitLpBall n p := by
      unfold UnitLpBall
      change lpNorm p ((lpNorm p ν)⁻¹ • ν) ≤ 1
      rw [lpNorm_smul hp_pos, abs_of_pos (inv_pos.mpr hν_lp_pos), inv_mul_cancel₀ (ne_of_gt hν_lp_pos)]
    have hle := supportFun_ge_inner hK.1 ν (hInner hz_B)
    have hpos_in : 0 < inner ℝ ν z := by
      dsimp [z]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hN_unit ν hν]
      positivity
    linarith
  -- Rescale normals ν' ν := (supportFun K ν)⁻¹ • ν so K = ⋂ ν ∈ N, {x | ⟪ν' ν, x⟫ ≤ 1} and lpNorm q (ν' ν) ≤ 1.
  let ν' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun ν => (supportFun K ν)⁻¹ • ν
  have hν'_ne : ∀ ν ∈ N, ν' ν ≠ 0 := by
    intro ν hν h0
    have h1 := congr_arg norm h0
    rw [norm_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (hsup_pos ν hν))),
      hN_unit ν hν, mul_one] at h1
    exact ne_of_gt (inv_pos.mpr (hsup_pos ν hν)) h1
  have hν'_K : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ K ↔ ∀ ν ∈ N, inner ℝ (ν' ν) x ≤ 1 := by
    intro x
    rw [hK_poly]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall₂_congr fun ν hν => ?_
    dsimp [ν']
    rw [inner_smul_left, starRingEnd_apply, star_trivial,
      inv_mul_le_iff₀ (hsup_pos ν hν), mul_one]
  have hν'_q_le1 : ∀ ν ∈ N, lpNorm q (ν' ν) ≤ 1 := by
    intro ν hν
    rcases exists_lp_dual_witness hp (ν' ν) (hν'_ne ν hν) with ⟨w, hw_norm, hw_in⟩
    have hw_B : w ∈ UnitLpBall n p := by unfold UnitLpBall; exact le_of_eq hw_norm
    have hle := (hν'_K w).mp (hInner hw_B) ν hν
    linarith
  -- Every w with lpNorm p w = 1 has some ν ∈ N with inner ℝ (ν' ν) w ≥ 1 / (1 + ε).
  have hcover_p : ∀ w : EuclideanSpace ℝ (Fin n), lpNorm p w = 1 →
      ∃ ν ∈ N, 1 / (1 + ε) ≤ inner ℝ (ν' ν) w := by
    intro w hw1
    by_contra hno
    push Not at hno
    by_cases hN_ne : N.Nonempty
    · let vals := N.image (fun ν => inner ℝ (ν' ν) w)
      let M := vals.max' (hN_ne.image _)
      have hM_lt : M < 1 / (1 + ε) := by
        rcases Finset.mem_image.mp (Finset.max'_mem vals (hN_ne.image _)) with ⟨ν, hνN, heq⟩
        dsimp only [M]
        rw [← heq]; exact hno ν hνN
      let M' := max M 0
      have hM'_lt : M' < 1 / (1 + ε) := max_lt hM_lt (by positivity)
      have h1M : 0 < 1 - (1 + ε) * M' := by
        have := (lt_div_iff₀ (by linarith : 0 < 1 + ε)).mp hM'_lt; linarith
      let t : ℝ := (1 + ε) + ((1 - (1 + ε) * M') / 2) / (M' + 1)
      have ht_gt : 1 + ε < t := by
        dsimp [t]; have : 0 ≤ M' := le_max_right M 0; linarith [show 0 < ((1 - (1 + ε) * M') / 2) / (M' + 1) by positivity]
      have htM : t * M' ≤ 1 := by
        dsimp [t]; have hM'_nn : 0 ≤ M' := le_max_right M 0
        have hfrac : ((1 - (1 + ε) * M') / 2) / (M' + 1) * M' ≤ (1 - (1 + ε) * M') / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < M' + 1)]; nlinarith
        nlinarith
      have htw_K : t • w ∈ K := by
        rw [hν'_K]; intro ν hνN
        rw [inner_smul_right]
        have hle : inner ℝ (ν' ν) w ≤ M' :=
          le_trans (Finset.le_max' vals _ (Finset.mem_image.mpr ⟨ν, hνN, rfl⟩)) (le_max_left M 0)
        have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ t)
        linarith
      rcases Set.mem_smul_set.mp (hOuter htw_K) with ⟨z, hzB, hzeq⟩
      have hnorm_tw : lpNorm p (t • w) = t := by
        rw [lpNorm_smul hp_pos, abs_of_pos (by linarith), hw1, mul_one]
      have hnorm_z : lpNorm p ((1 + ε) • z) ≤ 1 + ε := by
        rw [lpNorm_smul hp_pos, abs_of_pos (by linarith)]
        have hz1 : lpNorm p z ≤ 1 := hzB
        nlinarith
      rw [hzeq] at hnorm_z
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hN_ne
      have htw_K : ((2 + ε) • w) ∈ K := by rw [hν'_K]; intro ν hν; simp [hN_ne] at hν
      rcases Set.mem_smul_set.mp (hOuter htw_K) with ⟨z, hzB, hzeq⟩
      have hnorm_tw : lpNorm p ((2 + ε) • w) = 2 + ε := by
        rw [lpNorm_smul hp_pos, abs_of_pos (by linarith), hw1, mul_one]
      have hnorm_z : lpNorm p ((1 + ε) • z) ≤ 1 + ε := by
        rw [lpNorm_smul hp_pos, abs_of_pos (by linarith)]
        have hz1 : lpNorm p z ≤ 1 := hzB
        nlinarith
      rw [hzeq] at hnorm_z
      linarith
  -- Construct centers v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) in B_r^n
  -- such that every x ∈ ∂B_r^n has some ν ∈ N with lpNorm r ((x + v ν)/2) ≥ 1 - ε/(2(1+ε)).
  have hex_centers : ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ ν ∈ N, lpNorm r (v ν) ≤ 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), lpNorm r x = 1 →
        ∃ ν ∈ N, 1 - ε / (2 * (1 + ε)) ≤ lpNorm r ((1 / 2 : ℝ) • (x + v ν)) := by
    by_cases hp2 : 2 ≤ p
    · have hr_eq_p : r = p := by
        dsimp [r]
        have hq_le_p : q ≤ p := by dsimp [q]; rw [div_le_iff₀ (by linarith : 0 < p - 1)]; nlinarith
        exact max_eq_left hq_le_p
      -- For each ν ∈ N, choose support point v_ν ∈ ∂B_p^n with ⟪ν' ν, v_ν⟫ = ‖ν' ν‖_q.
      have hsup_pt : ∀ ν : EuclideanSpace ℝ (Fin n), ν ∈ N →
          ∃ z : EuclideanSpace ℝ (Fin n), lpNorm p z = 1 ∧ inner ℝ (ν' ν) z = lpNorm q (ν' ν) :=
        fun ν hν => exists_lp_dual_witness hp (ν' ν) (hν'_ne ν hν)
      choose v hv_norm hv_in using hsup_pt
      refine ⟨fun ν => if h : ν ∈ N then v ν h else 0, ?_, ?_⟩
      · intro ν hν
        simp only [hν, dite_true, hr_eq_p, hv_norm ν hν, le_refl]
      · intro x hx
        rw [hr_eq_p] at hx ⊢
        rcases hcover_p x hx with ⟨ν, hνN, hνx⟩
        refine ⟨ν, hνN, ?_⟩
        simp only [hνN, dite_true]
        have hq_pos_ν : 0 < lpNorm q (ν' ν) :=
          lt_of_le_of_ne (lpNorm_nonneg _) (Ne.symm (mt (lpNorm_eq_zero_iff hq_pos _).mp (hν'_ne ν hνN)))
        have hq_le1 := hν'_q_le1 ν hνN
        let tilde : EuclideanSpace ℝ (Fin n) := (lpNorm q (ν' ν))⁻¹ • ν' ν
        have htilde_q : lpNorm q tilde = 1 := by
          dsimp [tilde]
          rw [lpNorm_smul hq_pos, abs_of_pos (inv_pos.mpr hq_pos_ν), inv_mul_cancel₀ (ne_of_gt hq_pos_ν)]
        have hhold := lpNorm_holder hp ((1 / 2 : ℝ) • (x + v ν hνN)) tilde
        rw [show p / (p - 1) = q from rfl, htilde_q, mul_one] at hhold
        have h1 : inner ℝ tilde (v ν hνN) = 1 := by
          dsimp [tilde]
          rw [inner_smul_left, starRingEnd_apply, star_trivial, hv_in ν hνN,
            inv_mul_cancel₀ (ne_of_gt hq_pos_ν)]
        have h2 : 1 / (1 + ε) ≤ inner ℝ tilde x := by
          dsimp [tilde]
          rw [inner_smul_left, starRingEnd_apply, star_trivial]
          have hinv_ge1 : 1 ≤ (lpNorm q (ν' ν))⁻¹ := (one_le_inv₀ hq_pos_ν).mpr hq_le1
          have hx_nn : 0 ≤ inner ℝ (ν' ν) x := le_trans (by positivity) hνx
          nlinarith
        have h3 : inner ℝ ((1 / 2 : ℝ) • (x + v ν hνN)) tilde =
            (inner ℝ tilde x + inner ℝ tilde (v ν hνN)) / 2 := by
          rw [real_inner_comm, inner_smul_right, inner_add_right]; ring
        have halg : (1 / (1 + ε) + 1) / 2 = 1 - ε / (2 * (1 + ε)) := by
          field_simp [show 1 + ε ≠ 0 by linarith]; ring
        linarith
    · push Not at hp2
      have hr_eq_q : r = q := by
        dsimp [r]
        have hp_le_q : p ≤ q := by dsimp [q]; rw [le_div_iff₀ (by linarith : 0 < p - 1)]; nlinarith
        exact max_eq_right hp_le_q
      refine ⟨ν', ?_, ?_⟩
      · intro ν hν
        rw [hr_eq_q]; exact hν'_q_le1 ν hν
      · intro x hx
        rw [hr_eq_q] at hx ⊢
        have hx_ne : x ≠ 0 := by intro h; rw [h, (lpNorm_eq_zero_iff hq_pos 0).mpr rfl] at hx; norm_num at hx
        rcases exists_lp_dual_witness hp x hx_ne with ⟨w', hw'_norm, hw'_in⟩
        rcases hcover_p w' hw'_norm with ⟨ν, hνN, hνw⟩
        refine ⟨ν, hνN, ?_⟩
        have hhold := lpNorm_holder hp w' ((1 / 2 : ℝ) • (x + ν' ν))
        rw [show p / (p - 1) = q from rfl, hw'_norm, one_mul] at hhold
        have h1 : inner ℝ w' ((1 / 2 : ℝ) • (x + ν' ν)) =
            (inner ℝ x w' + inner ℝ (ν' ν) w') / 2 := by
          rw [inner_smul_right, inner_add_right, real_inner_comm w' x, real_inner_comm w' (ν' ν)]; ring
        have halg : (1 + 1 / (1 + ε)) / 2 = 1 - ε / (2 * (1 + ε)) := by
          field_simp [show 1 + ε ≠ 0 by linarith]; ring
        linarith
  rcases hex_centers with ⟨v, hv_B, hv_cov⟩
  -- Clarkson + Bernoulli: every x ∈ ∂B_r^n has ∃ ν ∈ N, lpNorm r (x - v ν) ≤ R.
  let R : ℝ := 2 * (r * ε / (2 * (1 + ε))) ^ (1 / r)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hR_le_half : R ≤ 1 / 2 := by
    have hfrac_le : r * ε / (2 * (1 + ε)) ≤ (1 / 4 : ℝ) ^ r := by
      have h1 : ε ≤ 2 / (r * (4 : ℝ) ^ r) := hε1
      have h2 : r * ε ≤ 2 / (4 : ℝ) ^ r := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hr_pos)
        have hrew : r * (2 / (r * (4 : ℝ) ^ r)) = 2 / (4 : ℝ) ^ r := by
          field_simp [ne_of_gt hr_pos, ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) r)]
        linarith
      have h3 : r * ε / (2 * (1 + ε)) ≤ r * ε / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      have h4 : (1 / 4 : ℝ) ^ r = 1 / (4 : ℝ) ^ r := by
        rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]
      have h2div : r * ε / 2 ≤ (2 / (4 : ℝ) ^ r) / 2 := div_le_div_of_nonneg_right h2 (by norm_num)
      have h2simp : (2 / (4 : ℝ) ^ r) / 2 = 1 / (4 : ℝ) ^ r := by ring
      rw [h4]
      linarith
    have hpow : (r * ε / (2 * (1 + ε))) ^ (1 / r) ≤ 1 / 4 := by
      calc (r * ε / (2 * (1 + ε))) ^ (1 / r)
          ≤ ((1 / 4 : ℝ) ^ r) ^ (1 / r) :=
            Real.rpow_le_rpow (by positivity) hfrac_le (by positivity)
        _ = 1 / 4 := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one]
    dsimp [R]; linarith
  have hclark_cov : ∀ x : EuclideanSpace ℝ (Fin n), lpNorm r x = 1 →
      ∃ ν ∈ N, lpNorm r (x - v ν) ≤ R := by
    intro x hx1
    rcases hv_cov x hx1 with ⟨ν, hνN, hmid⟩
    refine ⟨ν, hνN, ?_⟩
    have hcl := step_clarkson_inequality r hr_ge2 x (v ν)
    have hxv_le : ((lpNorm r x) ^ r + (lpNorm r (v ν)) ^ r) / 2 ≤ 1 := by
      rw [hx1, Real.one_rpow]
      have hv1 : (lpNorm r (v ν)) ^ r ≤ 1 :=
        Real.rpow_le_one (lpNorm_nonneg _) (hv_B ν hνN) (le_of_lt hr_pos)
      linarith
    have ht_le1 : ε / (2 * (1 + ε)) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hbern := bernoulli_rpow_ge (by linarith : 1 ≤ r) (by positivity : 0 ≤ ε / (2 * (1 + ε))) ht_le1
    have hmid_pow : (1 - ε / (2 * (1 + ε))) ^ r ≤ (lpNorm r ((1 / 2 : ℝ) • (x + v ν))) ^ r :=
      Real.rpow_le_rpow (by linarith) hmid (le_of_lt hr_pos)
    have hdiff_pow : (lpNorm r ((1 / 2 : ℝ) • (x - v ν))) ^ r ≤ r * ε / (2 * (1 + ε)) := by
      have hrew : r * (ε / (2 * (1 + ε))) = r * ε / (2 * (1 + ε)) := by ring
      linarith
    have hhalf : lpNorm r ((1 / 2 : ℝ) • (x - v ν)) = (1 / 2 : ℝ) * lpNorm r (x - v ν) := by
      rw [lpNorm_smul hr_pos, abs_of_pos (by norm_num)]
    have hdiff_le : lpNorm r ((1 / 2 : ℝ) • (x - v ν)) ≤ (r * ε / (2 * (1 + ε))) ^ (1 / r) := by
      calc lpNorm r ((1 / 2 : ℝ) • (x - v ν))
          = ((lpNorm r ((1 / 2 : ℝ) • (x - v ν))) ^ r) ^ (1 / r) := by
            rw [← Real.rpow_mul (lpNorm_nonneg _), mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one]
        _ ≤ (r * ε / (2 * (1 + ε))) ^ (1 / r) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg _) _) hdiff_pow (by positivity)
    rw [hhalf] at hdiff_le
    dsimp [R]; linarith
  -- Cover the shell B_r^n \ (1 - R) B_r^n by translates v ν + (2 R) B_r^n.
  have hshell_cov :
      UnitLpBall n r \ ((1 - R) • UnitLpBall n r) ⊆
        ⋃ ν ∈ N, (fun z => z + v ν) '' ((2 * R) • UnitLpBall n r) := by
    intro z ⟨hzB, hzNot⟩
    have hz_le1 : lpNorm r z ≤ 1 := hzB
    have hz_gt : 1 - R < lpNorm r z := by
      by_contra hle
      push Not at hle
      apply hzNot
      refine Set.mem_smul_set.mpr ⟨(1 - R)⁻¹ • z, ?_, smul_inv_smul₀ (by linarith) z⟩
      unfold UnitLpBall
      change lpNorm r ((1 - R)⁻¹ • z) ≤ 1
      rw [lpNorm_smul hr_pos, abs_of_pos (inv_pos.mpr (by linarith : 0 < 1 - R)),
        inv_mul_le_iff₀ (by linarith : 0 < 1 - R), mul_one]
      exact hle
    have hz_pos : 0 < lpNorm r z := by linarith
    let x : EuclideanSpace ℝ (Fin n) := (lpNorm r z)⁻¹ • z
    have hx1 : lpNorm r x = 1 := by
      dsimp [x]
      rw [lpNorm_smul hr_pos, abs_of_pos (inv_pos.mpr hz_pos), inv_mul_cancel₀ (ne_of_gt hz_pos)]
    rcases hclark_cov x hx1 with ⟨ν, hνN, hxv⟩
    refine Set.mem_iUnion₂.mpr ⟨ν, hνN, z - v ν, ?_, sub_add_cancel z (v ν)⟩
    refine Set.mem_smul_set.mpr ⟨(2 * R)⁻¹ • (z - v ν), ?_, smul_inv_smul₀ (by positivity) _⟩
    unfold UnitLpBall
    change lpNorm r ((2 * R)⁻¹ • (z - v ν)) ≤ 1
    rw [lpNorm_smul hr_pos, abs_of_pos (inv_pos.mpr (by positivity)),
      inv_mul_le_iff₀ (by positivity), mul_one]
    have hzx : lpNorm r (z - x) ≤ R := by
      have hrew : z - x = (1 - (lpNorm r z)⁻¹) • z := by simp [x, sub_smul]
      rw [hrew, lpNorm_smul hr_pos]
      have hinv_ge1 : 1 ≤ (lpNorm r z)⁻¹ := (one_le_inv₀ hz_pos).mpr hz_le1
      rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, inv_mul_cancel₀ (ne_of_gt hz_pos), one_mul]
      linarith
    have htri : lpNorm r (z - v ν) ≤ lpNorm r (z - x) + lpNorm r (x - v ν) := by
      have hrew : z - v ν = (z - x) + (x - v ν) := by abel
      rw [hrew]
      exact lpNorm_add_le (by linarith) _ _
    linarith
  -- Volume comparison cancels vol(UnitLpBall n r) > 0.
  rcases unitLpBall_volume_props n (by omega) hr_gt1 with ⟨hV_pos, hV_fin, hV_meas⟩
  let V := MeasureTheory.volume (UnitLpBall n r)
  have hvol_smul : ∀ s : ℝ, 0 < s → MeasureTheory.volume (s • UnitLpBall n r) = ENNReal.ofReal (s ^ n) * V := by
    intro s hs
    rw [MeasureTheory.Measure.addHaar_smul]
    simp only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hs n)]
    rfl
  have hvol_trans : ∀ (c : EuclideanSpace ℝ (Fin n)) (s : ℝ), 0 < s →
      MeasureTheory.volume ((fun z => z + c) '' (s • UnitLpBall n r)) = ENNReal.ofReal (s ^ n) * V := by
    intro c s hs
    have himg : (fun z => z + c) '' (s • UnitLpBall n r) =
        (fun z => z + (-c)) ⁻¹' (s • UnitLpBall n r) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, hy⟩ => by rwa [← hy, add_neg_cancel_right],
        fun hy => ⟨y + (-c), hy, by abel⟩⟩
    rw [himg, MeasureTheory.measure_preimage_add_right, hvol_smul s hs]
  have hsub_inner : (1 - R) • UnitLpBall n r ⊆ UnitLpBall n r := by
    rintro _ ⟨z, hz, rfl⟩
    unfold UnitLpBall
    change lpNorm r ((1 - R) • z) ≤ 1
    rw [lpNorm_smul hr_pos, abs_of_pos (by linarith)]
    have hz1 : lpNorm r z ≤ 1 := hz
    nlinarith
  have hmeas_inner : MeasurableSet ((1 - R) • UnitLpBall n r) := by
    have hpre : (1 - R) • UnitLpBall n r = (fun z : EuclideanSpace ℝ (Fin n) => (1 - R)⁻¹ • z) ⁻¹' UnitLpBall n r := by
      ext y; simp only [Set.mem_smul_set, Set.mem_preimage]
      exact ⟨fun ⟨z, hz, hy⟩ => by rw [← hy, inv_smul_smul₀ (by linarith)]; exact hz,
        fun hy => ⟨(1 - R)⁻¹ • y, hy, smul_inv_smul₀ (by linarith) y⟩⟩
    rw [hpre]
    exact hV_meas.preimage (continuous_const_smul _).measurable
  have hmeas_shell : MeasureTheory.volume (UnitLpBall n r \ ((1 - R) • UnitLpBall n r)) =
      ENNReal.ofReal (1 - (1 - R) ^ n) * V := by
    rw [MeasureTheory.measure_sdiff hsub_inner hmeas_inner.nullMeasurableSet
      (by rw [hvol_smul (1 - R) (by linarith)]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV_fin),
      hvol_smul (1 - R) (by linarith)]
    change V - ENNReal.ofReal ((1 - R) ^ n) * V = ENNReal.ofReal (1 - (1 - R) ^ n) * V
    have h1 : V = ENNReal.ofReal 1 * V := by simp
    conv_lhs => arg 1; rw [h1]
    rw [← ENNReal.sub_mul (fun _ _ => hV_fin),
      ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) n)]
  have hmeas_cov :
      MeasureTheory.volume (⋃ ν ∈ N, (fun z => z + v ν) '' ((2 * R) • UnitLpBall n r)) ≤
        ENNReal.ofReal ((N.card : ℝ) * (2 * R) ^ n) * V := by
    calc MeasureTheory.volume (⋃ ν ∈ N, (fun z => z + v ν) '' ((2 * R) • UnitLpBall n r))
        ≤ ∑ ν ∈ N, MeasureTheory.volume ((fun z => z + v ν) '' ((2 * R) • UnitLpBall n r)) :=
          MeasureTheory.measure_biUnion_finset_le _ _
      _ = ∑ _ν ∈ N, ENNReal.ofReal ((2 * R) ^ n) * V :=
          Finset.sum_congr rfl fun ν _ => hvol_trans (v ν) (2 * R) (by positivity)
      _ = ENNReal.ofReal ((N.card : ℝ) * (2 * R) ^ n) * V := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hmono := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hshell_cov).trans hmeas_cov
  rw [hmeas_shell] at hmono
  have hvol_ineq : 1 - (1 - R) ^ n ≤ (N.card : ℝ) * (2 * R) ^ n := by
    have hof : ENNReal.ofReal (1 - (1 - R) ^ n) ≤ ENNReal.ofReal ((N.card : ℝ) * (2 * R) ^ n) := by
      by_contra hlt
      push Not at hlt
      have hstrict : ENNReal.ofReal ((N.card : ℝ) * (2 * R) ^ n) * V <
          ENNReal.ofReal (1 - (1 - R) ^ n) * V := by
        rw [mul_comm _ V, mul_comm _ V]
        exact ENNReal.mul_lt_mul_right (ne_of_gt hV_pos) hV_fin hlt
      exact not_lt_of_ge hmono hstrict
    have hrhs_nn : 0 ≤ (N.card : ℝ) * (2 * R) ^ n :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _)
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hof
  -- Finish algebra: R ≤ 1 - (1 - R)^n ≤ N.card * (2 R)^n ⇒ 2^(-(2n-1)) (2(1+ε)/(rε))^((n-1)/r) ≤ N.card < 2^f.
  have hpow_le : (1 - R) ^ n ≤ 1 - R := by
    calc (1 - R) ^ n = (1 - R) * (1 - R) ^ (n - 1) := by
          cases n with
          | zero => omega
          | succ m => simp [pow_succ']
      _ ≤ (1 - R) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) (by linarith)
      _ = 1 - R := mul_one _
  have hR_le : R ≤ (N.card : ℝ) * (2 * R) ^ n := by linarith
  have hN_ge : (2 : ℝ) ^ (-(2 * (n : ℝ) - 1)) * (2 * (1 + ε) / (r * ε)) ^ (((n : ℝ) - 1) / r) ≤
      (N.card : ℝ) := by
    have h1 : R / (2 * R) ^ n ≤ (N.card : ℝ) := (div_le_iff₀ (by positivity)).mpr hR_le
    have hrew : (2 : ℝ) ^ (-(2 * (n : ℝ) - 1)) * (2 * (1 + ε) / (r * ε)) ^ (((n : ℝ) - 1) / r) =
        R / (2 * R) ^ n := by
      have hR_split : (2 * R) ^ n = (2 : ℝ) ^ n * (R * R ^ (n - 1)) := by
        rw [mul_pow]
        congr 1
        cases n with
        | zero => omega
        | succ m => simp [pow_succ']
      rw [hR_split]
      have hcancel : R / ((2 : ℝ) ^ n * (R * R ^ (n - 1))) = 1 / ((2 : ℝ) ^ n * R ^ (n - 1)) := by
        field_simp [ne_of_gt hR_pos]
      rw [hcancel]
      have hR_pow : R ^ (n - 1) = (2 : ℝ) ^ (n - 1) * (r * ε / (2 * (1 + ε))) ^ (((n : ℝ) - 1) / r) := by
        dsimp [R]
        rw [mul_pow, ← Real.rpow_natCast ((r * ε / (2 * (1 + ε))) ^ (1 / r)) (n - 1),
          ← Real.rpow_mul (by positivity)]
        congr 2
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      have hinv_pow : (2 * (1 + ε) / (r * ε)) ^ (((n : ℝ) - 1) / r) =
          1 / (r * ε / (2 * (1 + ε))) ^ (((n : ℝ) - 1) / r) := by
        rw [show 2 * (1 + ε) / (r * ε) = (r * ε / (2 * (1 + ε)))⁻¹ by rw [inv_div],
          Real.inv_rpow (by positivity), one_div]
      have h2_pow : (2 : ℝ) ^ (-(2 * (n : ℝ) - 1)) = 1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1)) := by
        rw [← pow_add, ← Real.rpow_natCast (2 : ℝ), Real.rpow_neg (by norm_num), one_div]
        congr 2
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
        ring
      rw [hR_pow, hinv_pow, h2_pow]
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 1) := by positivity
      have hpos2 : (0 : ℝ) < (r * ε / (2 * (1 + ε))) ^ (((n : ℝ) - 1) / r) := Real.rpow_pos_of_pos (by positivity) _
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
    rwa [hrew]
  have hlt_2f : (2 : ℝ) ^ (-(2 * (n : ℝ) - 1)) * (2 * (1 + ε) / (r * ε)) ^ (((n : ℝ) - 1) / r) <
      (2 : ℝ) ^ f := by
    have hN_ltR : (N.card : ℝ) < (2 : ℝ) ^ f := by exact_mod_cast hN_lt_2f
    linarith
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by positivity) _)) hlt_2f
  rw [Real.logb_mul (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))
      (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)),
    Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith

/-- Abstract / Table 1 / Figure 1(b) asymptotic corollary of Theorem 4.2(c). -/
theorem cor_miplp_collapse_c_asymptotic (p : ℝ) (hp : 1 < p) :
    ∃ (c_p ε_p : ℝ), 0 < c_p ∧ 0 < ε_p ∧
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (f k s_cont : ℕ), 1 ≤ f →
      ∀ (ε : ℝ), 0 < ε → ε ≤ ε_p →
      ∀ (K : Set (EuclideanSpace ℝ (Fin n))),
        CompactConvexBody K → HasDirectMipLPRepr f k s_cont K →
        UnitLpBall n p ⊆ K → K ⊆ (1 + ε) • UnitLpBall n p →
        c_p * (n : ℝ) * Real.logb 2 (1 / ε) ≤ (f : ℝ) := by
  let q : ℝ := p / (p - 1)
  let r : ℝ := max p q
  have hr_ge2 : 2 ≤ r := by
    by_cases hp2 : 2 ≤ p
    · exact le_trans hp2 (le_max_left p q)
    · push Not at hp2
      have hq2 : 2 ≤ q := by
        dsimp [q]
        rw [le_div_iff₀ (by linarith : 0 < p - 1)]
        linarith
      exact le_trans hq2 (le_max_right p q)
  have hr_pos : 0 < r := by linarith
  let ε_max : ℝ := 2 / (r * (4 : ℝ) ^ r)
  have hε_max_pos : 0 < ε_max := by
    dsimp [ε_max]
    exact div_pos (by norm_num) (mul_pos hr_pos (Real.rpow_pos_of_pos (by norm_num) r))
  -- Choose ε_p = min ε_max (2 ^ (-(8 * r + 2 * logb 2 r + 2))).
  let B : ℝ := 8 * r + 2 * Real.logb 2 r + 2
  have hB_pos : 0 < B := by
    have hlog_ge : 1 ≤ Real.logb 2 r := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 r := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr_ge2
    dsimp [B]; linarith
  let ε_p : ℝ := min ε_max ((2 : ℝ) ^ (-B))
  have hεp_pos : 0 < ε_p := lt_min hε_max_pos (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨1 / (4 * r), ε_p, by positivity, hεp_pos, ?_⟩
  intro n hn f k s_cont hf ε hε0 hε_le K hK hR hInner hOuter
  have hε1 : ε ≤ 2 / (max p (p / (p - 1)) * (4 : ℝ) ^ (max p (p / (p - 1)))) :=
    le_trans hε_le (min_le_left _ _)
  have hthm := thm_miplp_collapse_c n hn f k s_cont hf p hp ε hε0 hε1 K hK hR hInner hOuter
  dsimp only at hthm
  -- Convert bound into c_p * n * log₂(1/ε) ≤ f.
  have hlog_ge_B : B ≤ Real.logb 2 (1 / ε) := by
    have hle : ε ≤ (2 : ℝ) ^ (-B) := le_trans hε_le (min_le_right _ _)
    have hinv : (2 : ℝ) ^ B ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      have h1 : (2 : ℝ) ^ B * (2 : ℝ) ^ (-B) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      have h2 := mul_le_mul_of_nonneg_left hle
        (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) B))
      linarith
    calc B = Real.logb 2 ((2 : ℝ) ^ B) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
      _ ≤ Real.logb 2 (1 / ε) :=
          Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) B) hinv
  have hlog_ratio : Real.logb 2 (1 / ε) - Real.logb 2 r ≤ Real.logb 2 (2 * (1 + ε) / (r * ε)) := by
    have h1 : 1 / (r * ε) ≤ 2 * (1 + ε) / (r * ε) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : Real.logb 2 (1 / (r * ε)) = Real.logb 2 (1 / ε) - Real.logb 2 r := by
      have hrew : 1 / (r * ε) = (1 / ε) / r := by field_simp [ne_of_gt hr_pos, ne_of_gt hε0]
      rw [hrew, Real.logb_div (by positivity) (ne_of_gt hr_pos)]
    rw [← h2]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_pos : 0 ≤ Real.logb 2 (1 / ε) - Real.logb 2 r := by
    dsimp [B] at hlog_ge_B
    have hlog_ge1 : 1 ≤ Real.logb 2 r := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 r := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hr_ge2
    linarith
  have hstep1 : ((n : ℝ) / (2 * r)) * (Real.logb 2 (1 / ε) - Real.logb 2 r) ≤
      ((n : ℝ) - 1) / r * Real.logb 2 (2 * (1 + ε) / (r * ε)) := by
    have h1 : (n : ℝ) / (2 * r) ≤ ((n : ℝ) - 1) / r := by
      rw [div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith
    have hn1_nn : 0 ≤ ((n : ℝ) - 1) / r := div_nonneg (by linarith : 0 ≤ (n : ℝ) - 1) (le_of_lt hr_pos)
    calc ((n : ℝ) / (2 * r)) * (Real.logb 2 (1 / ε) - Real.logb 2 r)
        ≤ (((n : ℝ) - 1) / r) * (Real.logb 2 (1 / ε) - Real.logb 2 r) :=
          mul_le_mul_of_nonneg_right h1 hlog_pos
      _ ≤ (((n : ℝ) - 1) / r) * Real.logb 2 (2 * (1 + ε) / (r * ε)) :=
          mul_le_mul_of_nonneg_left hlog_ratio hn1_nn
  have hmargin : 2 * (n : ℝ) + ((n : ℝ) / (2 * r)) * Real.logb 2 r ≤
      ((n : ℝ) / (4 * r)) * Real.logb 2 (1 / ε) := by
    have h1 : 8 * r + 2 * Real.logb 2 r ≤ Real.logb 2 (1 / ε) := by
      dsimp [B] at hlog_ge_B; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n : ℝ) / (4 * r))
    have hrew : (n : ℝ) / (4 * r) * (8 * r + 2 * Real.logb 2 r) =
        2 * (n : ℝ) + ((n : ℝ) / (2 * r)) * Real.logb 2 r := by
      field_simp [ne_of_gt hr_pos]; ring
    linarith
  have hsplit : ((n : ℝ) / (2 * r)) * (Real.logb 2 (1 / ε) - Real.logb 2 r) - (2 * (n : ℝ) - 1) =
      ((n : ℝ) / (4 * r)) * Real.logb 2 (1 / ε) +
      (((n : ℝ) / (4 * r)) * Real.logb 2 (1 / ε) -
        (2 * (n : ℝ) + ((n : ℝ) / (2 * r)) * Real.logb 2 r)) + 1 := by ring
  have hcp_eq : 1 / (4 * r) * (n : ℝ) * Real.logb 2 (1 / ε) =
      ((n : ℝ) / (4 * r)) * Real.logb 2 (1 / ε) := by ring
  linarith

end ConicMIP.Proofs
