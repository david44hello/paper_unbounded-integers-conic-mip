-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Baire.CompleteMetrizable
public import ConicMIP.Defs.Geometry
public import ConicMIP.Defs.DirectMipLP
public import ConicMIP.Proofs.SpernerFibers

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 4: Direct `MIP-LP` Collapse to Polytopes and Regular `N`-Gon Barrier

Self-contained proofs from Lean's three standard axioms alone for:
- `thm_miplp_collapse_a` (direct `MIP-LP` representation of a compact convex body collapses
  to a polytope with at most `binom(f, ⌊f/2⌋)` facets, proved via Baire category on `∂K`,
  minimal active face sets, and supporting hyperplanes)
- `thm_miplp_collapse_a_ngon` (regular `N`-gon `P_N` requires `f > log₂ N`)
-/

noncomputable section

namespace ConicMIP.Proofs

open ConicMIP
open scoped BigOperators

/-! ### Part 1: Basic Convex-Body & Support-Function Helpers -/

lemma supportFun_ge_inner {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (ν : EuclideanSpace ℝ (Fin n)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    inner ℝ ν x ≤ supportFun K ν := by
  unfold supportFun
  apply le_csSup
  · exact (hK.image (continuous_const.inner continuous_id)).bddAbove
  · exact ⟨x, hx, rfl⟩

private lemma supportFun_pos_of_zero_mem_interior {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : CompactConvexBody K) (h0 : 0 ∈ interior K)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    0 < supportFun K ν := by
  rcases Metric.isOpen_iff.mp isOpen_interior 0 h0 with ⟨ρ, hρ, hball⟩
  have hmem : (ρ / 2) • ν ∈ K := by
    apply interior_subset
    apply hball
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ ρ / 2),
      hν, mul_one]
    linarith
  have hle := supportFun_ge_inner hK.1 ν hmem
  have hin : inner ℝ ν ((ρ / 2) • ν) = ρ / 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hν]; ring
  linarith

private lemma smul_mem_interior_of_mem_of_zero_mem_interior {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ K) (h0 : 0 ∈ interior K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t • x ∈ interior K := by
  rcases Metric.isOpen_iff.mp isOpen_interior 0 h0 with ⟨ρ, hρ, hball⟩
  have h1t : 0 < 1 - t := by linarith
  rw [mem_interior]
  refine ⟨Metric.ball (t • x) ((1 - t) * ρ), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (mul_pos h1t hρ)⟩
  intro y hy
  have hdist : ‖y - t • x‖ < (1 - t) * ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  let b : EuclideanSpace ℝ (Fin n) := (1 - t)⁻¹ • (y - t • x)
  have hb_K : b ∈ K := by
    apply interior_subset
    apply hball
    simp only [Metric.mem_ball, dist_zero_right, b, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt h1t))]
    exact (inv_mul_lt_iff₀ h1t).mpr hdist
  have hy_eq : y = t • x + (1 - t) • b := by
    simp only [b, smul_inv_smul₀ (ne_of_gt h1t)]
    abel
  rw [hy_eq]
  exact hconv hx hb_K ht0 (le_of_lt h1t) (by ring)

private lemma exists_ray_exit_frontier {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : CompactConvexBody K) (h0 : 0 ∈ interior K)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∉ K) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t • u ∈ frontier K := by
  have hu_ne : u ≠ 0 := by
    intro h; subst h; exact hu (interior_subset h0)
  let T : Set ℝ := { t : ℝ | 0 ≤ t ∧ t • u ∈ K }
  have hT_ne : T.Nonempty := ⟨0, le_refl 0, by simpa using interior_subset h0⟩
  have hT_bdd : BddAbove T := by
    rcases hK.1.isBounded.subset_closedBall 0 with ⟨R, hR⟩
    refine ⟨max R 0 / ‖u‖, ?_⟩
    intro t ht
    have hnorm : ‖t • u‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR ht.2
    rw [norm_smul, Real.norm_of_nonneg ht.1] at hnorm
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    rw [le_div_iff₀ hu_pos]
    exact le_trans hnorm (le_max_left R 0)
  have hT_closed : IsClosed T :=
    isClosed_Ici.inter (hK.1.isClosed.preimage (continuous_id.smul continuous_const))
  let t₀ : ℝ := sSup T
  have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
  -- t₀ > 0 because 0 ∈ interior K.
  have ht₀_pos : 0 < t₀ := by
    rcases Metric.isOpen_iff.mp isOpen_interior 0 h0 with ⟨ρ, hρ, hball⟩
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let t₁ : ℝ := ρ / (2 * ‖u‖)
    have ht₁_pos : 0 < t₁ := by positivity
    have ht₁_mem : t₁ ∈ T := by
      refine ⟨le_of_lt ht₁_pos, interior_subset (hball ?_)⟩
      simp only [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht₁_pos), t₁]
      have : ρ / (2 * ‖u‖) * ‖u‖ = ρ / 2 := by field_simp [ne_of_gt hu_pos]
      linarith
    exact lt_of_lt_of_le ht₁_pos (le_csSup hT_bdd ht₁_mem)
  -- t₀ < 1 because u ∉ K and K is convex.
  have ht₀_lt1 : t₀ < 1 := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have h1u : (1 : ℝ) • u ∈ K := by simpa [← heq] using ht₀_mem.2
      rw [one_smul] at h1u
      exact hu h1u
    · have hmem : (t₀⁻¹) • (t₀ • u) + (1 - t₀⁻¹) • (0 : EuclideanSpace ℝ (Fin n)) ∈ K :=
        hK.2.1 ht₀_mem.2 (interior_subset h0) (by positivity)
          (by
            have : t₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_lt hgt)
            linarith) (by ring)
      simp only [smul_smul, inv_mul_cancel₀ (ne_of_gt ht₀_pos), one_smul, smul_zero, add_zero] at hmem
      exact hu hmem
  -- t₀ • u ∈ frontier K = closure K \ interior K.
  have hfront : t₀ • u ∈ frontier K := by
    rw [frontier, hK.1.isClosed.closure_eq]
    refine ⟨ht₀_mem.2, ?_⟩
    intro hint
    rcases Metric.isOpen_iff.mp isOpen_interior (t₀ • u) hint with ⟨ε, hε, hball⟩
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let δ : ℝ := ε / (2 * ‖u‖)
    have hδ_pos : 0 < δ := by positivity
    have hmem : (t₀ + δ) • u ∈ K := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (t₀ + δ) • u - t₀ • u = δ • u := by module
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
      dsimp [δ]
      have : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp [ne_of_gt hu_pos]
      linarith
    have hle := le_csSup hT_bdd ⟨by linarith, hmem⟩
    linarith
  exact ⟨t₀, ht₀_pos, ht₀_lt1, hfront⟩

private lemma exists_supporting_hyperplane {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : CompactConvexBody K) (h0 : 0 ∈ interior K)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ frontier K) :
    ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ ∀ y ∈ K, inner ℝ w y ≤ inner ℝ w x₁ := by
  have hx₁_not_int : x₁ ∉ interior K := hx₁.2
  have hconv_int : Convex ℝ (interior K) := hK.2.1.interior
  rcases geometric_hahn_banach_open_point hconv_int isOpen_interior hx₁_not_int with ⟨f, hf⟩
  let w : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hfw : ∀ y, f y = inner ℝ w y := fun y => by
    have := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply f
    simp [w]
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hlt := hf 0 h0
    rw [hfw, hfw, hw0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  refine ⟨w, hw_ne, fun y hy => ?_⟩
  by_contra hgt
  push Not at hgt
  -- For t ∈ (0, 1) close to 1, t • y ∈ interior K yet inner w (t • y) > inner w x₁.
  have h0_lt : inner ℝ w 0 < inner ℝ w x₁ := by
    rw [← hfw, ← hfw]; exact hf 0 h0
  rw [inner_zero_right] at h0_lt
  have hwy_pos : 0 < inner ℝ w y := lt_trans h0_lt hgt
  let t : ℝ := (inner ℝ w x₁ + inner ℝ w y) / (2 * inner ℝ w y)
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]; rw [div_lt_one (by linarith)]; linarith
  have hty_int : t • y ∈ interior K :=
    smul_mem_interior_of_mem_of_zero_mem_interior hK.2.1 h0 hy ht0 ht1
  have hlt := hf (t • y) hty_int
  rw [hfw, hfw, inner_smul_right] at hlt
  have hcalc : t * inner ℝ w y = (inner ℝ w x₁ + inner ℝ w y) / 2 := by
    dsimp [t]; field_simp [ne_of_gt hwy_pos]
  linarith

private lemma frontier_ball_not_subset_proper_subspace {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : CompactConvexBody K) (h0 : 0 ∈ interior K)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ frontier K) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hsub : Metric.ball x₁ r₁ ∩ frontier K ⊆ (V : Set _)) :
    V = ⊤ := by
  by_contra hV_ne
  have horth_ne : Vᗮ ≠ ⊥ := by
    intro hbot
    apply hV_ne
    have h1 := congr_arg Submodule.orthogonal hbot
    rw [Submodule.orthogonal_orthogonal] at h1
    rw [h1]
    ext x
    simp
  rcases Submodule.exists_mem_ne_zero_of_ne_bot horth_ne with ⟨w, hw_orth, hw_ne⟩
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hx₁_V : x₁ ∈ V := hsub ⟨Metric.mem_ball_self hr₁, hx₁⟩
  have hwx₁ : inner ℝ w x₁ = 0 := by rw [real_inner_comm]; exact hw_orth x₁ hx₁_V
  have hx₁_K : x₁ ∈ K := by
    have := hx₁.1; rwa [hK.1.isClosed.closure_eq] at this
  have hx₁_ne : x₁ ≠ 0 := by
    intro h; subst h; exact hx₁.2 h0
  have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁_ne
  -- Choose δ ∈ (0, 1/2) such that δ * ‖x₁‖ < r₁ / 4.
  let δ : ℝ := min (1 / 4) (r₁ / (8 * ‖x₁‖))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le14 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_mul : δ * ‖x₁‖ ≤ r₁ / 8 := by
    have h1 : δ ≤ r₁ / (8 * ‖x₁‖) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hx₁_pos)
    have h3 : r₁ / (8 * ‖x₁‖) * ‖x₁‖ = r₁ / 8 := by field_simp [ne_of_gt hx₁_pos]
    linarith
  -- (1 - δ) • x₁ ∈ interior K, and (1 + δ) • x₁ ∉ K.
  have h_in : (1 - δ) • x₁ ∈ interior K :=
    smul_mem_interior_of_mem_of_zero_mem_interior hK.2.1 h0 hx₁_K (by linarith) (by linarith)
  have h_out : (1 + δ) • x₁ ∉ K := by
    intro hmem
    have h1 : (1 + δ)⁻¹ • ((1 + δ) • x₁) ∈ interior K :=
      smul_mem_interior_of_mem_of_zero_mem_interior hK.2.1 h0 hmem (by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith))
    rw [smul_smul, inv_mul_cancel₀ (by linarith), one_smul] at h1
    exact hx₁.2 h1
  rcases Metric.isOpen_iff.mp isOpen_interior ((1 - δ) • x₁) h_in with ⟨η₁, hη₁, hball₁⟩
  rcases Metric.isOpen_iff.mp hK.1.isClosed.isOpen_compl ((1 + δ) • x₁) h_out with ⟨η₂, hη₂, hball₂⟩
  -- Pick ε > 0 small enough for all three neighborhoods.
  let ε : ℝ := min (min (η₁ / (2 * ‖w‖)) (η₂ / (4 * ‖w‖))) (r₁ / (8 * ‖w‖))
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  let y : EuclideanSpace ℝ (Fin n) := x₁ + ε • w
  -- Show (1 - δ) • y ∈ interior K and (1 + δ) • y ∉ K.
  have hy_in : (1 - δ) • y ∈ interior K := by
    apply hball₁
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub_y : (1 - δ) • y - (1 - δ) • x₁ = ((1 - δ) * ε) • w := by simp [y]; module
    rw [hsub_y, norm_smul, Real.norm_of_nonneg (by nlinarith)]
    have hε1 : ε ≤ η₁ / (2 * ‖w‖) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h1 : ε * ‖w‖ ≤ η₁ / 2 := by
      have := mul_le_mul_of_nonneg_right hε1 (le_of_lt hw_pos)
      rwa [show η₁ / (2 * ‖w‖) * ‖w‖ = η₁ / 2 by field_simp [ne_of_gt hw_pos]] at this
    nlinarith
  have hy_out : (1 + δ) • y ∉ K := by
    apply hball₂
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub_y : (1 + δ) • y - (1 + δ) • x₁ = ((1 + δ) * ε) • w := by simp [y]; module
    rw [hsub_y, norm_smul, Real.norm_of_nonneg (by nlinarith)]
    have hε2 : ε ≤ η₂ / (4 * ‖w‖) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h1 : ε * ‖w‖ ≤ η₂ / 4 := by
      have := mul_le_mul_of_nonneg_right hε2 (le_of_lt hw_pos)
      rwa [show η₂ / (4 * ‖w‖) * ‖w‖ = η₂ / 4 by field_simp [ne_of_gt hw_pos]] at this
    nlinarith
  -- Apply ray exit to u = (1 + δ) • y ∉ K.
  rcases exists_ray_exit_frontier hK h0 hy_out with ⟨s, hs0, hs1, hs_front⟩
  let t : ℝ := s * (1 + δ)
  have ht_pos : 0 < t := mul_pos hs0 (by linarith)
  have ht_lt : t < 1 + δ := by dsimp [t]; nlinarith
  have ht_front : t • y ∈ frontier K := by
    have hrew : t • y = s • ((1 + δ) • y) := by dsimp [t]; rw [smul_smul]
    rwa [hrew]
  -- Also t > 1 - δ (else (1 - δ) • y ∈ interior K would force t • y ∈ interior K).
  have ht_gt : 1 - δ < t := by
    by_contra hle
    push Not at hle
    have hratio_le : t / (1 - δ) ≤ 1 := (div_le_one (by linarith)).mpr hle
    rcases eq_or_lt_of_le hratio_le with heq | hlt
    · have ht_eq : t = 1 - δ := by
        have h1 := (div_eq_one_iff_eq (by linarith : (1 - δ : ℝ) ≠ 0)).mp heq
        exact h1
      rw [ht_eq] at ht_front
      exact ht_front.2 hy_in
    · have hint : (t / (1 - δ)) • ((1 - δ) • y) ∈ interior K :=
        smul_mem_interior_of_mem_of_zero_mem_interior hK.2.1 h0 (interior_subset hy_in)
          (div_nonneg (le_of_lt ht_pos) (by linarith only [hδ_le14])) hlt
      rw [smul_smul, div_mul_cancel₀ _ (by linarith only [hδ_le14])] at hint
      exact ht_front.2 hint
  -- Hence t • y ∈ Metric.ball x₁ r₁ ∩ frontier K ⊆ V.
  have hty_ball : t • y ∈ Metric.ball x₁ r₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub_t : t • y - x₁ = (t - 1) • x₁ + (t * ε) • w := by simp [y]; module
    rw [hsub_t]
    have htri := norm_add_le ((t - 1) • x₁) ((t * ε) • w)
    rw [norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (le_of_lt ht_pos) (le_of_lt hε_pos))] at htri
    have habs : |t - 1| ≤ δ := abs_le.mpr ⟨by linarith only [ht_gt], by linarith only [ht_lt]⟩
    have hε3 : ε ≤ r₁ / (8 * ‖w‖) := min_le_right _ _
    have h1 : ε * ‖w‖ ≤ r₁ / 8 := by
      have hmul := mul_le_mul_of_nonneg_right hε3 (le_of_lt hw_pos)
      rwa [show r₁ / (8 * ‖w‖) * ‖w‖ = r₁ / 8 by field_simp [ne_of_gt hw_pos]] at hmul
    have h2 : |t - 1| * ‖x₁‖ ≤ r₁ / 8 := le_trans (mul_le_mul_of_nonneg_right habs (le_of_lt hx₁_pos)) hδ_mul
    have ht_le2 : t ≤ 2 := by linarith only [ht_lt, hδ_le14]
    have h3 : t * ε * ‖w‖ ≤ 2 * (r₁ / 8) := by
      have : t * (ε * ‖w‖) ≤ 2 * (r₁ / 8) :=
        mul_le_mul ht_le2 h1 (mul_nonneg (le_of_lt hε_pos) (le_of_lt hw_pos)) (by norm_num)
      linarith only [this]
    linarith only [htri, h2, h3, hr₁]
  have hty_V : t • y ∈ V := hsub ⟨hty_ball, ht_front⟩
  have hy_V : y ∈ V := by
    have hmem := V.smul_mem t⁻¹ hty_V
    rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt ht_pos), one_smul] at hmem
  have hwy0 : inner ℝ w y = 0 := by rw [real_inner_comm]; exact hw_orth y hy_V
  have hwy_pos : inner ℝ w y = ε * ‖w‖ ^ 2 := by
    simp only [y, inner_add_right, inner_smul_right, hwx₁, zero_add, real_inner_self_eq_norm_sq]
  have hpos_val : 0 < ε * ‖w‖ ^ 2 := mul_pos hε_pos (sq_pos_of_pos hw_pos)
  linarith only [hwy0, hwy_pos, hpos_val]

/-! ### Part 2: Finite Closed Cover Interior Lemma (for Facet Covering) -/

private lemma exists_mem_nonempty_interior_of_finset_closed_cover
    {α : Type*} [TopologicalSpace α] {ι : Type*} (S : Finset ι)
    (F : ι → Set α) (hF : ∀ i ∈ S, IsClosed (F i))
    {U : Set α} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hcov : U ⊆ ⋃ i ∈ S, F i) :
    ∃ i ∈ S, (U ∩ interior (F i)).Nonempty := by
  classical
  induction S using Finset.induction generalizing U with
  | empty =>
    rcases hU_ne with ⟨x, hx⟩
    have := hcov hx
    simp at this
  | @insert a s ha ih =>
    by_cases hhit : (U ∩ interior (F a)).Nonempty
    · exact ⟨a, Finset.mem_insert_self a s, hhit⟩
    · -- Then U \ F a is nonempty and open (else U ⊆ F a ⇒ U ⊆ interior (F a), contradiction).
      have hU'_open : IsOpen (U \ F a) := hU_open.sdiff (hF a (Finset.mem_insert_self a s))
      have hU'_ne : (U \ F a).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hsub : U ⊆ interior (F a) := interior_maximal hemp hU_open
        rcases hU_ne with ⟨x, hx⟩
        exact hhit ⟨x, hx, hsub hx⟩
      have hcov' : U \ F a ⊆ ⋃ i ∈ s, F i := by
        intro x ⟨hxU, hxFa⟩
        have hx := hcov hxU
        rcases Set.mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact False.elim (hxFa hxi)
        · exact Set.mem_iUnion₂.mpr ⟨i, his, hxi⟩
      rcases ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) hU'_open hU'_ne hcov' with
        ⟨i, his, ⟨x, ⟨hxU, _⟩, hxi⟩⟩
      exact ⟨i, Finset.mem_insert_of_mem his, ⟨x, hxU, hxi⟩⟩

/-! ### Part 3: Core Collapse Theorem (Assuming `0 ∈ interior K`) -/

private lemma thm_miplp_collapse_a_zero_in_interior (n : ℕ) (hn : 2 ≤ n)
    (f k s_cont : ℕ) (hf : 1 ≤ f)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : CompactConvexBody K) (h0 : 0 ∈ interior K)
    (hR : HasDirectMipLPRepr f k s_cont K) :
    IsPolytopeWithAtMostFacets K (Nat.choose f (f / 2)) := by
  classical
  rcases hR with ⟨R, hK_eq⟩
  rcases lem_sperner_fibers n f s_cont hf R.A R.E with
    ⟨N₀, hN₀_unit, hN₀_card, _, hN₀_fibers⟩
  -- Every exposedFace K ν is closed.
  have hexp_closed : ∀ ν : EuclideanSpace ℝ (Fin n), IsClosed (exposedFace K ν) := by
    intro ν
    exact hK.1.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  -- Key claim: frontier K ⊆ ⋃ ν ∈ N₀, exposedFace K ν.
  have hfront_cov : frontier K ⊆ ⋃ ν ∈ N₀, exposedFace K ν := by
    by_contra hnot
    -- Work on the complete metric space subtype `frontier K`.
    let Fr := { x : EuclideanSpace ℝ (Fin n) // x ∈ frontier K }
    have : CompleteSpace Fr := isClosed_frontier.completeSpace_coe
    let F_exp : Set Fr := { p | p.1 ∈ ⋃ ν ∈ N₀, exposedFace K ν }
    have hF_exp_closed : IsClosed F_exp := by
      have h1 : IsClosed (⋃ ν ∈ N₀, exposedFace K ν) :=
        isClosed_biUnion_finset fun ν _ => hexp_closed ν
      exact h1.preimage continuous_subtype_val
    let U_open : Set Fr := F_expᶜ
    have hU_open : IsOpen U_open := hF_exp_closed.isOpen_compl
    have hU_ne : U_open.Nonempty := by
      rw [Set.not_subset] at hnot
      rcases hnot with ⟨x, hxF, hxnot⟩
      exact ⟨⟨x, hxF⟩, hxnot⟩
    -- Each fiber R.fiber y is closed (empty or finite intersection of closed halfspaces).
    have hfiber_closed : ∀ y : Fin k → ℤ, IsClosed (R.fiber y) := by
      intro y
      by_cases hne : (R.fiber y).Nonempty
      · rcases hN₀_fibers k R.C R.b y hne with ⟨β, hβ⟩
        rw [hβ]
        exact isClosed_biInter fun ν _ =>
          isClosed_le (continuous_const.inner continuous_id) continuous_const
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact isClosed_empty
    let S_fib : (Fin k → ℤ) → Set Fr := fun y => { p | p.1 ∈ R.fiber y }
    have hS_closed : ∀ y, IsClosed (S_fib y) := fun y =>
      (hfiber_closed y).preimage continuous_subtype_val
    -- By Baire Category on Fr, some y has U_open ∩ interior (S_fib y) nonempty.
    have hex_y : ∃ y : Fin k → ℤ, (U_open ∩ interior (S_fib y)).Nonempty := by
      by_contra hno
      push Not at hno
      have hD_open : ∀ y : Fin k → ℤ, IsOpen ((S_fib y)ᶜ ∪ interior (U_openᶜ)) :=
        fun y => (hS_closed y).isOpen_compl.union isOpen_interior
      have hD_dense : ∀ y : Fin k → ℤ, Dense ((S_fib y)ᶜ ∪ interior (U_openᶜ)) := by
        intro y
        rw [dense_iff_inter_open]
        intro G hG_open hG_ne
        by_cases hGU : (G ∩ U_open).Nonempty
        · have hnot_sub : ¬ (G ∩ U_open ⊆ S_fib y) := by
            intro hsub
            have hsub_int : G ∩ U_open ⊆ interior (S_fib y) :=
              interior_maximal hsub (hG_open.inter hU_open)
            rcases hGU with ⟨p, hpG, hpU⟩
            have hemp := hno y
            exact Set.not_nonempty_iff_eq_empty.mpr hemp ⟨p, hpU, hsub_int ⟨hpG, hpU⟩⟩
          rw [Set.not_subset] at hnot_sub
          rcases hnot_sub with ⟨p, ⟨hpG, _⟩, hpnot⟩
          exact ⟨p, hpG, Or.inl hpnot⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hGU
          have hsub : G ⊆ U_openᶜ := Set.subset_compl_iff_disjoint_right.mpr
            (Set.disjoint_iff_inter_eq_empty.mpr hGU)
          have hsub_int : G ⊆ interior (U_openᶜ) := interior_maximal hsub hG_open
          rcases hG_ne with ⟨p, hpG⟩
          exact ⟨p, hpG, Or.inr (hsub_int hpG)⟩
      have hdense_all : Dense (⋂ y : Fin k → ℤ, ((S_fib y)ᶜ ∪ interior (U_openᶜ))) :=
        dense_iInter_of_isOpen hD_open hD_dense
      rcases (dense_iff_inter_open.mp hdense_all) U_open hU_open hU_ne with ⟨p, hpU, hpInter⟩
      have hpK : p.1 ∈ K := by
        have := p.2.1; rwa [hK.1.isClosed.closure_eq] at this
      have hpR : p.1 ∈ R.set := hK_eq ▸ hpK
      rw [DirectMipLPRepr.set] at hpR
      rcases Set.mem_iUnion.mp hpR with ⟨y, hy⟩
      rcases Set.mem_iInter.mp hpInter y with hnotS | hintC
      · exact hnotS hy
      · exact (interior_subset hintC) hpU
    rcases hex_y with ⟨y, ⟨p₀, hp₀_U, hp₀_int⟩⟩
    -- Get the halfspace representation of the nonempty fiber R.fiber y.
    have hy_ne : (R.fiber y).Nonempty := ⟨p₀.1, (interior_subset hp₀_int : p₀ ∈ S_fib y)⟩
    rcases hN₀_fibers k R.C R.b y hy_ne with ⟨β, hβ_eq⟩
    -- Extract an ambient open ball B(p₀.1, r₀) whose intersection with frontier K lies in U_open ∩ S_fib y.
    have hmem_int : p₀ ∈ U_open ∩ interior (S_fib y) := ⟨hp₀_U, hp₀_int⟩
    have hopen_int : IsOpen (U_open ∩ interior (S_fib y)) := hU_open.inter isOpen_interior
    rcases Metric.isOpen_iff.mp hopen_int p₀ hmem_int with ⟨r₀, hr₀, hball₀⟩
    -- Among x ∈ B(p₀.1, r₀) ∩ frontier K, choose x₁ minimizing the active set Act(x) ⊆ N₀.
    let Act : EuclideanSpace ℝ (Fin n) → Finset (EuclideanSpace ℝ (Fin n)) :=
      fun x => N₀.filter (fun ν => inner ℝ ν x = β ν)
    let Uset : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball p₀.1 r₀ ∩ frontier K
    have hUset_sub : ∀ x ∈ Uset, x ∈ R.fiber y ∧ x ∉ ⋃ ν ∈ N₀, exposedFace K ν := by
      intro x ⟨hxb, hxf⟩
      have hp_mem : (⟨x, hxf⟩ : Fr) ∈ Metric.ball p₀ r₀ := hxb
      have hp_in := hball₀ hp_mem
      exact ⟨(interior_subset hp_in.2 : (⟨x, hxf⟩ : Fr) ∈ S_fib y), hp_in.1⟩
    let actCards : Finset ℕ := (Finset.range (N₀.card + 1)).filter
      (fun m => ∃ x ∈ Uset, (Act x).card = m)
    have hact_ne : actCards.Nonempty := by
      refine ⟨(Act p₀.1).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, p₀.1,
        ⟨Metric.mem_ball_self hr₀, p₀.2⟩, rfl⟩⟩
      exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
    let m_min := actCards.min' hact_ne
    rcases (Finset.mem_filter.mp (Finset.min'_mem actCards hact_ne)).2 with ⟨x₁, hx₁_U, hx₁_card⟩
    have hx₁_fib : x₁ ∈ R.fiber y := (hUset_sub x₁ hx₁_U).1
    have hx₁_not_exp : x₁ ∉ ⋃ ν ∈ N₀, exposedFace K ν := (hUset_sub x₁ hx₁_U).2
    -- Shrink to a ball B(x₁, r₁) ⊆ B(p₀.1, r₀) where all inactive ν ∈ N₀ \ Act x₁ are strictly < β ν.
    have hstrict_inact : ∀ ν ∈ N₀ \ Act x₁, inner ℝ ν x₁ < β ν := by
      intro ν hν
      have hν_N : ν ∈ N₀ := (Finset.mem_sdiff.mp hν).1
      have hν_not : ν ∉ Act x₁ := (Finset.mem_sdiff.mp hν).2
      have hle : inner ℝ ν x₁ ≤ β ν := by
        rw [hβ_eq] at hx₁_fib
        exact Set.mem_iInter₂.mp hx₁_fib ν hν_N
      have hne : inner ℝ ν x₁ ≠ β ν := by
        intro heq
        exact hν_not (Finset.mem_filter.mpr ⟨hν_N, heq⟩)
      exact lt_of_le_of_ne hle hne
    have hex_r1 : ∃ r₁ : ℝ, 0 < r₁ ∧ Metric.ball x₁ r₁ ⊆ Metric.ball p₀.1 r₀ ∧
        ∀ x ∈ Metric.ball x₁ r₁, ∀ ν ∈ N₀ \ Act x₁, inner ℝ ν x < β ν := by
      have hopen_all : IsOpen (Metric.ball p₀.1 r₀ ∩
          ⋂ ν ∈ (N₀ \ Act x₁), { x | inner ℝ ν x < β ν }) := by
        refine Metric.isOpen_ball.inter ?_
        exact isOpen_biInter_finset fun ν _ =>
          isOpen_lt (continuous_const.inner continuous_id) continuous_const
      have hx₁_in : x₁ ∈ Metric.ball p₀.1 r₀ ∩
          ⋂ ν ∈ (N₀ \ Act x₁), { x | inner ℝ ν x < β ν } :=
        ⟨hx₁_U.1, Set.mem_iInter₂.mpr fun ν hν => hstrict_inact ν hν⟩
      rcases Metric.isOpen_iff.mp hopen_all x₁ hx₁_in with ⟨r₁, hr₁, hsub⟩
      refine ⟨r₁, hr₁, fun x hx => (hsub hx).1, fun x hx ν hν => Set.mem_iInter₂.mp (hsub hx).2 ν hν⟩
    rcases hex_r1 with ⟨r₁, hr₁, hr₁_sub, hr₁_strict⟩
    -- By minimality of Act x₁, every x ∈ B(x₁, r₁) ∩ frontier K has Act x = Act x₁!
    have hact_const : ∀ x ∈ Metric.ball x₁ r₁ ∩ frontier K, Act x = Act x₁ := by
      intro x ⟨hxb, hxf⟩
      have hx_U : x ∈ Uset := ⟨hr₁_sub hxb, hxf⟩
      have hsub_act : Act x ⊆ Act x₁ := by
        intro ν hν
        have hν_N : ν ∈ N₀ := (Finset.mem_filter.mp hν).1
        have hν_eq : inner ℝ ν x = β ν := (Finset.mem_filter.mp hν).2
        by_contra hnot_a
        have hlt := hr₁_strict x hxb ν (Finset.mem_sdiff.mpr ⟨hν_N, hnot_a⟩)
        linarith
      have hcard_ge : (Act x₁).card ≤ (Act x).card := by
        rw [hx₁_card]
        apply Finset.min'_le
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _)),
          x, hx_U, rfl⟩
      exact Finset.eq_of_subset_of_card_le hsub_act hcard_ge
    -- Check the linear span V_act := span ℝ (Act x₁).
    let V_act : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.span ℝ (Act x₁ : Set (EuclideanSpace ℝ (Fin n)))
    -- Case 1: Act x₁ cannot be empty (else x₁ ∈ interior (R.fiber y) ⊆ interior K).
    have hAct_ne : (Act x₁).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hball_fib : Metric.ball x₁ r₁ ⊆ R.fiber y := by
        intro x hx
        rw [hβ_eq]
        refine Set.mem_iInter₂.mpr fun ν hν => ?_
        have hν_sd : ν ∈ N₀ \ Act x₁ := by rw [hemp]; simp [hν]
        exact le_of_lt (hr₁_strict x hx ν hν_sd)
      have hball_K : Metric.ball x₁ r₁ ⊆ K := by
        intro x hx
        rw [hK_eq, DirectMipLPRepr.set]
        exact Set.mem_iUnion.mpr ⟨y, hball_fib hx⟩
      have hx₁_int : x₁ ∈ interior K :=
        interior_maximal hball_K Metric.isOpen_ball (Metric.mem_ball_self hr₁)
      exact hx₁_U.2.2 hx₁_int
    -- Case 2: finrank V_act ≤ 1 (else B(x₁, r₁) ∩ frontier K ⊆ span({x₁} ∪ V_actᗮ), proper subspace).
    have hfinrank_le1 : Module.finrank ℝ V_act ≤ 1 := by
      let W_span : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
        Submodule.span ℝ ({x₁} ∪ (V_actᗮ : Set (EuclideanSpace ℝ (Fin n))))
      have hsub_W : Metric.ball x₁ r₁ ∩ frontier K ⊆ (W_span : Set _) := by
        intro x hx
        have hact := hact_const x hx
        have hdiff_orth : x - x₁ ∈ V_actᗮ := by
          rw [Submodule.mem_orthogonal]
          intro v hv
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · intro ν hν
            have hν_x : ν ∈ Act x := hact ▸ hν
            have h1 : inner ℝ ν x = β ν := (Finset.mem_filter.mp hν_x).2
            have h2 : inner ℝ ν x₁ = β ν := (Finset.mem_filter.mp hν).2
            rw [inner_sub_right, h1, h2, sub_self]
          · simp
          · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
          · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
        have hx1_in : x₁ ∈ W_span := Submodule.subset_span (Or.inl rfl)
        have hdiff_in : x - x₁ ∈ W_span := Submodule.subset_span (Or.inr hdiff_orth)
        have hsum := W_span.add_mem hx1_in hdiff_in
        simpa [add_sub_cancel] using hsum
      have hW_top : W_span = ⊤ :=
        frontier_ball_not_subset_proper_subspace hK h0 hx₁_U.2 hr₁ W_span hsub_W
      have hW_eq : W_span = (Submodule.span ℝ ({x₁} : Set _)) ⊔ V_actᗮ := by
        dsimp [W_span]
        rw [← Set.singleton_union, Submodule.span_union, Submodule.span_eq]
      have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℝ ({x₁} : Set (EuclideanSpace ℝ (Fin n)))) V_actᗮ
      rw [← hW_eq, hW_top, finrank_top, finrank_euclideanSpace_fin] at hdim_sum
      have hdim_x1 : Module.finrank ℝ (Submodule.span ℝ ({x₁} : Set (EuclideanSpace ℝ (Fin n)))) ≤ 1 := by
        by_cases hx1 : x₁ = 0
        · rw [hx1, Submodule.span_zero_singleton, finrank_bot]; omega
        · rw [finrank_span_singleton hx1]
      have hdim_orth := Submodule.finrank_add_finrank_orthogonal V_act
      rw [finrank_euclideanSpace_fin] at hdim_orth
      omega
    -- Pick ν₀ ∈ Act x₁; every ν ∈ Act x₁ is ±ν₀!
    rcases hAct_ne with ⟨ν₀, hν₀_act⟩
    have hν₀_N : ν₀ ∈ N₀ := (Finset.mem_filter.mp hν₀_act).1
    have hν₀_unit : ‖ν₀‖ = 1 := hN₀_unit ν₀ hν₀_N
    have hν₀_ne : ν₀ ≠ 0 := by intro h; rw [h, norm_zero] at hν₀_unit; norm_num at hν₀_unit
    have hV_eq_span' : Submodule.span ℝ ({ν₀} : Set _) = V_act := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (Set.singleton_subset_iff.mpr hν₀_act)
      · rw [finrank_span_singleton hν₀_ne]
        have hle : 1 ≤ Module.finrank ℝ V_act := by
          rw [← finrank_span_singleton (K := ℝ) hν₀_ne]
          exact Submodule.finrank_mono (Submodule.span_mono (Set.singleton_subset_iff.mpr hν₀_act))
        omega
    have hAct_pm : ∀ ν ∈ Act x₁, ν = ν₀ ∨ ν = -ν₀ := by
      intro ν hν
      have hmem : ν ∈ Submodule.span ℝ ({ν₀} : Set _) := hV_eq_span'.symm ▸ Submodule.subset_span hν
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
      have h1 : ‖c • ν₀‖ = 1 := hN₀_unit _ (Finset.mem_filter.mp hν).1
      rw [norm_smul, hν₀_unit, mul_one, Real.norm_eq_abs] at h1
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h1 with rfl | rfl
      · exact Or.inl (one_smul ℝ ν₀)
      · exact Or.inr (neg_one_smul ℝ ν₀)
    -- Get a supporting hyperplane w ≠ 0 to K at x₁.
    rcases exists_supporting_hyperplane hK h0 hx₁_U.2 with ⟨w, hw_ne, hw_sup⟩
    -- Every small d ⊥ ν₀ keeps x₁ + d in R.fiber y ⊆ K!
    have hd_in_K : ∀ d : EuclideanSpace ℝ (Fin n), inner ℝ ν₀ d = 0 → ‖d‖ < r₁ → x₁ + d ∈ K := by
      intro d hd_orth hd_norm
      have hxb : x₁ + d ∈ Metric.ball x₁ r₁ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hd_norm
      have hxfib : x₁ + d ∈ R.fiber y := by
        rw [hβ_eq]
        refine Set.mem_iInter₂.mpr fun ν hν => ?_
        by_cases hact : ν ∈ Act x₁
        · have hν_eq : inner ℝ ν x₁ = β ν := (Finset.mem_filter.mp hact).2
          change inner ℝ ν (x₁ + d) ≤ β ν
          rcases hAct_pm ν hact with hEq | hEq
          · rw [hEq, inner_add_right, hd_orth, add_zero, ← hEq, hν_eq]
          · rw [hEq, inner_add_right, inner_neg_left, inner_neg_left, hd_orth, neg_zero, add_zero]
            rw [hEq, inner_neg_left] at hν_eq
            linarith only [hν_eq]
        · exact le_of_lt (hr₁_strict (x₁ + d) hxb ν (Finset.mem_sdiff.mpr ⟨hν, hact⟩))
      rw [hK_eq, DirectMipLPRepr.set]
      exact Set.mem_iUnion.mpr ⟨y, hxfib⟩
    -- Hence w ⊥ (ν₀ᗮ), so w = c • ν₀ with c ≠ 0.
    have hw_orth_perp : ∀ d : EuclideanSpace ℝ (Fin n), inner ℝ ν₀ d = 0 → inner ℝ w d = 0 := by
      intro d hd_orth
      by_cases hd0 : d = 0
      · simp [hd0]
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
        let t : ℝ := r₁ / (2 * ‖d‖)
        have ht_pos : 0 < t := by positivity
        have htnorm : ‖t • d‖ < r₁ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          dsimp [t]; have : r₁ / (2 * ‖d‖) * ‖d‖ = r₁ / 2 := by field_simp [ne_of_gt hd_pos]
          linarith
        have hpos_K : x₁ + t • d ∈ K := hd_in_K (t • d) (by rw [inner_smul_right, hd_orth, mul_zero]) htnorm
        have hneg_K : x₁ + (-(t • d)) ∈ K := hd_in_K (-(t • d))
          (by rw [inner_neg_right, inner_smul_right, hd_orth, mul_zero, neg_zero]) (by rwa [norm_neg])
        have h1 := hw_sup (x₁ + t • d) hpos_K
        have h2 := hw_sup (x₁ + -(t • d)) hneg_K
        rw [inner_add_right, inner_smul_right] at h1
        rw [inner_add_right, inner_neg_right, inner_smul_right] at h2
        have ht_mul0 : t * inner ℝ w d = 0 := by linarith
        exact (mul_eq_zero.mp ht_mul0).resolve_left (ne_of_gt ht_pos)
    have hw_mem_span : w ∈ Submodule.span ℝ ({ν₀} : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ ({ν₀} : Set (EuclideanSpace ℝ (Fin n))))]
      rw [Submodule.mem_orthogonal]
      intro d hd
      have hd0 : inner ℝ ν₀ d = 0 := hd ν₀ (Submodule.subset_span rfl)
      rw [real_inner_comm]
      exact hw_orth_perp d hd0
    rcases Submodule.mem_span_singleton.mp hw_mem_span with ⟨c, rfl⟩
    have hc_ne : c ≠ 0 := by intro h; subst h; exact hw_ne (zero_smul ℝ ν₀)
    have hx₁_K : x₁ ∈ K := by have := hx₁_U.2.1; rwa [hK.1.isClosed.closure_eq] at this
    -- Either c > 0 (giving x₁ ∈ exposedFace K ν₀), or c < 0 (requiring -ν₀ ∈ Act x₁ ⊆ N₀, giving x₁ ∈ exposedFace K (-ν₀)).
    rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
    · by_cases hneg_act : -ν₀ ∈ Act x₁
      · have hneg_N : -ν₀ ∈ N₀ := (Finset.mem_filter.mp hneg_act).1
        have hx₁_exp : x₁ ∈ exposedFace K (-ν₀) := by
          refine ⟨hx₁_K, ?_⟩
          apply le_antisymm (supportFun_ge_inner hK.1 (-ν₀) hx₁_K)
          unfold supportFun
          apply csSup_le (Set.Nonempty.image _ ⟨x₁, hx₁_K⟩)
          rintro _ ⟨z, hzK, rfl⟩
          have hsup := hw_sup z hzK
          rw [inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial] at hsup
          change inner ℝ (-ν₀) z ≤ inner ℝ (-ν₀) x₁
          rw [inner_neg_left, inner_neg_left]
          nlinarith only [hsup, hc_neg]
        exact hx₁_not_exp (Set.mem_iUnion₂.mpr ⟨-ν₀, hneg_N, hx₁_exp⟩)
      · -- If -ν₀ ∉ Act x₁, then x₁ - (r₁/2) • ν₀ ∈ R.fiber y ⊆ K, contradicting c < 0!
        have hstep_K : x₁ + (-(r₁ / 2)) • ν₀ ∈ K := by
          have hxb : x₁ + (-(r₁ / 2)) • ν₀ ∈ Metric.ball x₁ r₁ := by
            rw [Metric.mem_ball, dist_eq_norm]
            have hrew : x₁ + (-(r₁ / 2)) • ν₀ - x₁ = (-(r₁ / 2)) • ν₀ := by abel
            rw [hrew, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), hν₀_unit, mul_one]
            linarith
          have hxfib : x₁ + (-(r₁ / 2)) • ν₀ ∈ R.fiber y := by
            rw [hβ_eq]
            refine Set.mem_iInter₂.mpr fun ν hν => ?_
            by_cases hact : ν ∈ Act x₁
            · rcases hAct_pm ν hact with hEq | hEq
              · have hν_eq : inner ℝ ν x₁ = β ν := (Finset.mem_filter.mp hact).2
                change inner ℝ ν (x₁ + (-(r₁ / 2)) • ν₀) ≤ β ν
                rw [hEq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν₀_unit]
                rw [hEq] at hν_eq
                linarith only [hν_eq, hr₁]
              · rw [hEq] at hact
                exact False.elim (hneg_act hact)
            · exact le_of_lt (hr₁_strict _ hxb ν (Finset.mem_sdiff.mpr ⟨hν, hact⟩))
          rw [hK_eq, DirectMipLPRepr.set]
          exact Set.mem_iUnion.mpr ⟨y, hxfib⟩
        have hsup := hw_sup _ hstep_K
        rw [inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
          inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν₀_unit] at hsup
        nlinarith only [hsup, hc_neg, hr₁]
    · have hx₁_exp : x₁ ∈ exposedFace K ν₀ := by
        refine ⟨hx₁_K, ?_⟩
        apply le_antisymm (supportFun_ge_inner hK.1 ν₀ hx₁_K)
        unfold supportFun
        apply csSup_le (Set.Nonempty.image _ ⟨x₁, hx₁_K⟩)
        rintro _ ⟨z, hzK, rfl⟩
        have hsup := hw_sup z hzK
        rw [inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial] at hsup
        change inner ℝ ν₀ z ≤ inner ℝ ν₀ x₁
        nlinarith only [hsup, hc_pos]
      exact hx₁_not_exp (Set.mem_iUnion₂.mpr ⟨ν₀, hν₀_N, hx₁_exp⟩)
  -- Deduce K = ⋂ ν ∈ N₀, {x | inner ℝ ν x ≤ supportFun K ν}.
  have hK_poly : K = ⋂ ν ∈ N₀, { x | inner ℝ ν x ≤ supportFun K ν } := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hu ν _
      exact supportFun_ge_inner hK.1 ν hu
    · intro hle
      by_contra hu
      rcases exists_ray_exit_frontier hK h0 hu with ⟨t, ht0, ht1, ht_front⟩
      rcases Set.mem_iUnion₂.mp (hfront_cov ht_front) with ⟨ν, hν_N, ht_exp⟩
      have hsup_pos := supportFun_pos_of_zero_mem_interior hK h0 (hN₀_unit ν hν_N)
      have h1 : t * inner ℝ ν u = supportFun K ν := by
        simpa [inner_smul_right] using ht_exp.2
      have h2 := hle ν hν_N
      nlinarith
  -- Deduce every facet F of K equals exposedFace K ν for some ν ∈ N₀.
  have hfacets : ∀ F, IsFacet K F → ∃ ν ∈ N₀, F = exposedFace K ν := by
    rintro F ⟨μ, hμ_unit, rfl, x₀, hx₀_F, r, hr_pos, hball_F⟩
    -- Every point of exposedFace K μ lies in frontier K.
    have hexp_sub_front : exposedFace K μ ⊆ frontier K := by
      intro x hx
      rw [frontier, hK.1.isClosed.closure_eq]
      refine ⟨hx.1, ?_⟩
      intro hint
      rcases Metric.isOpen_iff.mp isOpen_interior x hint with ⟨ε, hε, hball⟩
      have hmem : x + (ε / 2) • μ ∈ K := by
        apply interior_subset; apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hrew : x + (ε / 2) • μ - x = (ε / 2) • μ := by abel
        rw [hrew, norm_smul, Real.norm_of_nonneg (by linarith), hμ_unit, mul_one]; linarith
      have hle := supportFun_ge_inner hK.1 μ hmem
      rw [inner_add_right, inner_smul_right, hx.2, real_inner_self_eq_norm_sq, hμ_unit] at hle
      linarith
    -- Cover the open ball of radius r in μᗮ by the finite closed sets {d | x₀ + d ∈ exposedFace K ν}.
    let Hμ : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      (Submodule.span ℝ ({μ} : Set (EuclideanSpace ℝ (Fin n))))ᗮ
    let B : Set Hμ := Metric.ball (0 : Hμ) r
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_ne : B.Nonempty := ⟨0, Metric.mem_ball_self hr_pos⟩
    let Cset : EuclideanSpace ℝ (Fin n) → Set Hμ :=
      fun ν => { d : Hμ | x₀ + d.1 ∈ exposedFace K ν }
    have hC_closed : ∀ ν ∈ N₀, IsClosed (Cset ν) := fun ν _ =>
      (hexp_closed ν).preimage (continuous_const.add continuous_subtype_val)
    have hB_cov : B ⊆ ⋃ ν ∈ N₀, Cset ν := by
      intro d hd
      have hd_orth : inner ℝ μ d.1 = 0 := d.2 μ (Submodule.subset_span rfl)
      have hd_norm : ‖d.1‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hd
      have hmem : x₀ + d.1 ∈ exposedFace K μ := hball_F d.1 hd_orth hd_norm
      have hfr : x₀ + d.1 ∈ frontier K := hexp_sub_front hmem
      rcases Set.mem_iUnion₂.mp (hfront_cov hfr) with ⟨ν, hν_N, hν_mem⟩
      exact Set.mem_iUnion₂.mpr ⟨ν, hν_N, hν_mem⟩
    rcases exists_mem_nonempty_interior_of_finset_closed_cover N₀ Cset hC_closed hB_open hB_ne hB_cov with
      ⟨ν, hν_N, ⟨d₀, hd₀_B, hd₀_int⟩⟩
    rcases Metric.isOpen_iff.mp isOpen_interior d₀ hd₀_int with ⟨r₁, hr₁, hball₁⟩
    -- For every v ∈ Hμ, inner ℝ ν v = 0.
    have hν_orth_H : ∀ v : Hμ, inner ℝ ν v.1 = 0 := by
      intro v
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let t : ℝ := r₁ / (2 * ‖v‖)
        have ht_pos : 0 < t := by positivity
        have hmem1 : d₀ + t • v ∈ Cset ν := by
          apply interior_subset; apply hball₁
          rw [Metric.mem_ball, dist_eq_norm]
          have hrew : d₀ + t • v - d₀ = t • v := by abel
          rw [hrew, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
          dsimp [t]
          have hcalc : r₁ / (2 * ‖v‖) * ‖v‖ = r₁ / 2 := by field_simp [ne_of_gt hv_pos]
          change r₁ / (2 * ‖v‖) * ‖v‖ < r₁
          linarith only [hcalc, hr₁]
        have hmem0 : d₀ ∈ Cset ν := interior_subset hd₀_int
        have h1 : inner ℝ ν (x₀ + d₀.1 + t • v.1) = supportFun K ν := by
          simpa [Cset, exposedFace, add_assoc] using hmem1.2
        have h0' : inner ℝ ν (x₀ + d₀.1) = supportFun K ν := hmem0.2
        rw [inner_add_right, inner_smul_right, h0'] at h1
        have ht_mul0 : t * inner ℝ ν v.1 = 0 := by linarith
        exact (mul_eq_zero.mp ht_mul0).resolve_left (ne_of_gt ht_pos)
    have hν_span : ν ∈ Submodule.span ℝ ({μ} : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ ({μ} : Set (EuclideanSpace ℝ (Fin n))))]
      rw [Submodule.mem_orthogonal]
      intro v hv
      rw [real_inner_comm]
      exact hν_orth_H ⟨v, hv⟩
    rcases Submodule.mem_span_singleton.mp hν_span with ⟨c, rfl⟩
    have hc_abs : |c| = 1 := by
      have h1 := hN₀_unit (c • μ) hν_N
      rwa [norm_smul, hμ_unit, mul_one, Real.norm_eq_abs] at h1
    -- Both support functions are > 0 and attained at x₀ + d₀.1, forcing c = 1.
    have hd₀_orth : inner ℝ μ d₀.1 = 0 := d₀.2 μ (Submodule.subset_span rfl)
    have hd₀_norm : ‖d₀.1‖ < r := by simpa [B, Metric.mem_ball, dist_zero_right] using hd₀_B
    have hmem_μ : x₀ + d₀.1 ∈ exposedFace K μ := hball_F d₀.1 hd₀_orth hd₀_norm
    have hmem_ν : x₀ + d₀.1 ∈ exposedFace K (c • μ) := (interior_subset hd₀_int : d₀ ∈ Cset (c • μ))
    have hpos_μ := supportFun_pos_of_zero_mem_interior hK h0 hμ_unit
    have hpos_ν := supportFun_pos_of_zero_mem_interior hK h0 (hN₀_unit _ hν_N)
    have hrel : supportFun K (c • μ) = c * supportFun K μ := by
      rw [← hmem_ν.2, ← hmem_μ.2, inner_smul_left, starRingEnd_apply, star_trivial]
    have hc_pos : 0 < c := by nlinarith
    have hc_eq1 : c = 1 := by rw [abs_of_pos hc_pos] at hc_abs; exact hc_abs
    rw [hc_eq1, one_smul] at hν_N
    exact ⟨μ, hν_N, rfl⟩
  exact ⟨hK.1, N₀, hN₀_card, hN₀_unit, hK_poly, hfacets⟩

/-! ### Part 4: Translation to General `K` (`thm_miplp_collapse_a`) -/

/-- Theorem 4.2(a): Direct `MIP-LP` collapse to a polytope with at most `binom(f, ⌊f/2⌋)` facets. -/
theorem thm_miplp_collapse_a (n : ℕ) (hn : 2 ≤ n) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (K : Set (EuclideanSpace ℝ (Fin n)))
    (hK : CompactConvexBody K) (hR : HasDirectMipLPRepr f k s_cont K) :
    IsPolytopeWithAtMostFacets K (Nat.choose f (f / 2)) := by
  rcases hK.2.2 with ⟨c, hc_int⟩
  let shift : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x - c
  let K' : Set (EuclideanSpace ℝ (Fin n)) := shift '' K
  -- CompactConvexBody K' with 0 ∈ interior K'.
  have hK'_comp : IsCompact K' := hK.1.image (continuous_id.sub continuous_const)
  have hK'_conv : Convex ℝ K' := by
    intro x' hx' y' hy' a b ha hb hab
    rcases hx' with ⟨x, hx, rfl⟩
    rcases hy' with ⟨y, hy, rfl⟩
    refine ⟨a • x + b • y, hK.2.1 hx hy ha hb hab, ?_⟩
    have hc : c = (a + b) • c := by rw [hab, one_smul]
    dsimp [shift]
    conv_lhs => rw [hc]
    rw [add_smul]; module
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior K' := by
    rcases Metric.isOpen_iff.mp isOpen_interior c hc_int with ⟨ρ, hρ, hball⟩
    rw [mem_interior]
    refine ⟨Metric.ball 0 ρ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hρ⟩
    intro z hz
    refine ⟨z + c, interior_subset (hball ?_), by simp [shift]⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hK' : CompactConvexBody K' := ⟨hK'_comp, hK'_conv, ⟨0, h0_int⟩⟩
  -- Shift the DirectMipLPRepr by c.
  have hR' : HasDirectMipLPRepr f k s_cont K' := by
    rcases hR with ⟨R, hK_eq⟩
    let R' : DirectMipLPRepr n f k s_cont :=
      ⟨R.A, R.C, R.E, fun i => R.b i - ∑ j : Fin n, R.A i j * c j⟩
    refine ⟨R', ?_⟩
    ext x'
    simp only [K', Set.mem_image, shift, DirectMipLPRepr.set, Set.mem_iUnion,
      DirectMipLPRepr.fiber, Set.mem_ofPred_eq, R']
    constructor
    · rintro ⟨x, hxK, rfl⟩
      rw [hK_eq, DirectMipLPRepr.set] at hxK
      rcases Set.mem_iUnion.mp hxK with ⟨y, z, hz⟩
      refine ⟨y, z, fun i => ?_⟩
      have hlin : ∑ j : Fin n, R.A i j * (x - c) j =
          (∑ j : Fin n, R.A i j * x j) - ∑ j : Fin n, R.A i j * c j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_sub]
      linarith [hz i]
    · rintro ⟨y, z, hz⟩
      refine ⟨x' + c, ?_, by abel⟩
      rw [hK_eq, DirectMipLPRepr.set]
      refine Set.mem_iUnion.mpr ⟨y, z, fun i => ?_⟩
      have hlin : ∑ j : Fin n, R.A i j * (x' + c) j =
          (∑ j : Fin n, R.A i j * x' j) + ∑ j : Fin n, R.A i j * c j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_add]
      linarith [hz i]
  -- Apply the 0-in-interior theorem to K'.
  rcases thm_miplp_collapse_a_zero_in_interior n hn f k s_cont hf K' hK' h0_int hR' with
    ⟨_, N, hN_card, hN_unit, hK'_poly, hK'_facets⟩
  -- Relate supportFun and exposedFace between K and K'.
  have hsup_shift : ∀ ν : EuclideanSpace ℝ (Fin n),
      supportFun K' ν = supportFun K ν - inner ℝ ν c := by
    intro ν
    have hK_ne : K.Nonempty := ⟨c, interior_subset hc_int⟩
    have hK'_ne : K'.Nonempty := hK_ne.image shift
    apply le_antisymm
    · unfold supportFun
      apply csSup_le (hK'_ne.image _)
      rintro _ ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
      dsimp [shift]
      rw [inner_sub_right]
      have hle := supportFun_ge_inner hK.1 ν hxK
      unfold supportFun at hle
      linarith
    · rw [sub_le_iff_le_add]
      unfold supportFun
      apply csSup_le (hK_ne.image _)
      rintro _ ⟨x, hxK, rfl⟩
      have hle := supportFun_ge_inner hK'_comp ν ⟨x, hxK, rfl⟩
      dsimp [shift] at hle
      rw [inner_sub_right] at hle
      unfold supportFun at hle
      linarith
  have hexp_shift : ∀ ν : EuclideanSpace ℝ (Fin n),
      exposedFace K' ν = shift '' exposedFace K ν := by
    intro ν
    ext x'
    simp only [exposedFace, Set.mem_ofPred_eq, Set.mem_image, K', shift]
    constructor
    · rintro ⟨⟨x, hxK, rfl⟩, hinner⟩
      refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
      rw [inner_sub_right, hsup_shift] at hinner
      linarith
    · rintro ⟨x, ⟨hxK, hinner⟩, rfl⟩
      refine ⟨⟨x, hxK, rfl⟩, ?_⟩
      rw [inner_sub_right, hsup_shift, hinner]
  refine ⟨hK.1, N, hN_card, hN_unit, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    have hx_iff : x ∈ K ↔ x - c ∈ K' := by
      simp only [K', Set.mem_image, shift]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, heq⟩ => by
        have : y = x := by
          have := congr_arg (· + c) heq
          simpa using this
        rwa [← this]⟩
    rw [hx_iff, hK'_poly]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall₂_congr fun ν _ => ?_
    rw [inner_sub_right, hsup_shift]
    constructor <;> intro h <;> linarith
  · intro F hF
    rcases hF with ⟨μ, hμ_unit, rfl, x₀, hx₀_F, r, hr_pos, hball_F⟩
    have hF' : IsFacet K' (exposedFace K' μ) := by
      refine ⟨μ, hμ_unit, rfl, x₀ - c, ?_, r, hr_pos, ?_⟩
      · rw [hexp_shift]; exact ⟨x₀, hx₀_F, rfl⟩
      · intro d hd_orth hd_norm
        rw [hexp_shift]
        refine ⟨x₀ + d, hball_F d hd_orth hd_norm, ?_⟩
        dsimp [shift]; abel
    rcases hK'_facets (exposedFace K' μ) hF' with ⟨ν, hν_N, hEq'⟩
    refine ⟨ν, hν_N, ?_⟩
    rw [hexp_shift μ, hexp_shift ν] at hEq'
    ext x
    have h1 : shift x ∈ shift '' exposedFace K μ ↔ shift x ∈ shift '' exposedFace K ν := by rw [hEq']
    have hinj : Function.Injective shift := fun a b hab => by
      have := congr_arg (· + c) hab; simpa [shift] using this
    simpa [hinj.mem_set_image] using h1

/-! ### Part 5: Regular `N`-Gon Corollary (`thm_miplp_collapse_a_ngon`) -/

private lemma regularNGonNormal_norm (N : ℕ) (j : Fin N) :
    ‖regularNGonNormal N j‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [regularNGonNormal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma regularNGonNormal_inner (N : ℕ) (i j : Fin N) :
    inner ℝ (regularNGonNormal N i) (regularNGonNormal N j) =
      Real.cos (2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N : ℝ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, regularNGonNormal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdiff : 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N : ℝ) =
      2 * Real.pi * (i : ℝ) / (N : ℝ) - 2 * Real.pi * (j : ℝ) / (N : ℝ) := by ring
  rw [hdiff, Real.cos_sub]
  ring

private lemma regularNGonNormal_inner_lt_one {N : ℕ} (hN : 3 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    inner ℝ (regularNGonNormal N i) (regularNGonNormal N j) < 1 := by
  rw [regularNGonNormal_inner]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let θ : ℝ := 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N : ℝ)
  have hle1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  apply lt_of_le_of_ne hle1
  intro heq
  -- cos θ = 1 ⇒ θ = 2π k for some k ∈ ℤ.
  have hsin0 : Real.sin θ = 0 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    rw [heq] at hsq
    nlinarith
  rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
  -- m * π = 2 * π * (i - j) / N ⇒ m * N = 2 * (i - j).
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hmul : (m : ℝ) * (N : ℝ) = 2 * ((i : ℝ) - (j : ℝ)) := by
    have h1 : (m : ℝ) * Real.pi = 2 * Real.pi * ((i : ℝ) - (j : ℝ)) / (N : ℝ) := hm
    have h2 : (m : ℝ) * Real.pi * (N : ℝ) = 2 * Real.pi * ((i : ℝ) - (j : ℝ)) := by
      rw [h1, div_mul_cancel₀ _ (ne_of_gt hN_pos)]
    have h3 : Real.pi * ((m : ℝ) * (N : ℝ)) = Real.pi * (2 * ((i : ℝ) - (j : ℝ))) := by linarith
    exact mul_left_cancel₀ hpi_ne h3
  have hint : (m : ℤ) * (N : ℤ) = 2 * ((i : ℤ) - (j : ℤ)) := by exact_mod_cast hmul
  -- Also cos (m * π) = 1 forces m to be even.
  have hm_even : Even m := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    rcases hodd with ⟨k, rfl⟩
    have hcos : Real.cos ((2 * k + 1 : ℤ) * Real.pi) = -1 := by
      push_cast
      rw [add_mul, one_mul, Real.cos_add_pi]
      have h2 : ((2 : ℝ) * (k : ℝ)) * Real.pi = (k : ℝ) * (2 * Real.pi) := by ring
      rw [h2, Real.cos_int_mul_two_pi]
    rw [hm] at hcos
    linarith
  rcases hm_even with ⟨k, rfl⟩
  have hk : (k : ℤ) * (N : ℤ) = (i : ℤ) - (j : ℤ) := by linarith
  have hi_lt : (i : ℤ) < (N : ℤ) := by exact_mod_cast i.isLt
  have hj_lt : (j : ℤ) < (N : ℤ) := by exact_mod_cast j.isLt
  have hi_nn : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg _
  have hj_nn : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
  have hk0 : k = 0 := by nlinarith
  subst hk0
  have hij_eq : (i : ℕ) = (j : ℕ) := by omega
  exact hij (Fin.ext hij_eq)

/-- Theorem 4.2(a), corollary (Regular `N`-gon): `f > log₂ N`. -/
theorem thm_miplp_collapse_a_ngon (N : ℕ) (hN : 3 ≤ N) (f k s_cont : ℕ) (hf : 1 ≤ f)
    (hR : HasDirectMipLPRepr f k s_cont (RegularNGon N)) :
    Real.logb 2 (N : ℝ) < (f : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- 1. Show RegularNGon N is a CompactConvexBody.
  have hclosed : IsClosed (RegularNGon N) := by
    have hrew : RegularNGon N = ⋂ j : Fin N, { x | inner ℝ (regularNGonNormal N j) x ≤ 1 } := by
      ext x; simp [RegularNGon]
    rw [hrew]
    exact isClosed_iInter fun j => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hbdd : Bornology.IsBounded (RegularNGon N) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun x hx => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · simp [hx0]
    · -- Let θ = Complex.arg (x 0 + x 1 * I) ∈ (-π, π], pick j : Fin N within π / N of θ.
      let z : ℂ := ⟨x 0, x 1⟩
      have hz_norm : ‖z‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, z]
        congr 1; ring
      have hz_ne : z ≠ 0 := by
        intro h; apply hx0
        have : ‖x‖ = 0 := by rw [← hz_norm, h, norm_zero]
        exact norm_eq_zero.mp this
      let θ : ℝ := Complex.arg z
      have hx0_eq : x 0 = ‖x‖ * Real.cos θ := by
        have h := Complex.cos_arg hz_ne
        have hre : z.re = x 0 := rfl
        rw [hre, hz_norm] at h
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        rw [h]; field_simp [ne_of_gt hpos]
      have hx1_eq : x 1 = ‖x‖ * Real.sin θ := by
        have h := Complex.sin_arg z
        have him : z.im = x 1 := rfl
        rw [him, hz_norm] at h
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        rw [h]; field_simp [ne_of_gt hpos]
      -- Find m ∈ ℤ minimizing |θ - 2π m / N|, then take j = m mod N.
      let t : ℝ := θ * (N : ℝ) / (2 * Real.pi)
      let m : ℤ := round t
      have hm_dist : |t - (m : ℝ)| ≤ 1 / 2 := abs_sub_round t
      let jNat : ℕ := (m % (N : ℤ)).toNat
      have hj_lt : jNat < N := by
        have hmod_nn : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by omega)
        have hmod_lt : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m (by omega)
        omega
      let j : Fin N := ⟨jNat, hj_lt⟩
      let q : ℤ := m / (N : ℤ)
      have hm_eq : (m : ℤ) = (jNat : ℤ) + q * (N : ℤ) := by
        have hmod_nn : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by omega)
        have hdiv := Int.emod_add_mul_ediv m (N : ℤ)
        have hto : (jNat : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hmod_nn
        linarith
      have hinner_j : inner ℝ (regularNGonNormal N j) x =
          ‖x‖ * Real.cos (θ - 2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, regularNGonNormal, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hx0_eq, hx1_eq, Real.cos_sub]
        ring
      have hcos_eq : Real.cos (θ - 2 * Real.pi * (j : ℝ) / (N : ℝ)) =
          Real.cos (θ - 2 * Real.pi * (m : ℝ) / (N : ℝ)) := by
        have hshift : θ - 2 * Real.pi * (j : ℝ) / (N : ℝ) =
            (θ - 2 * Real.pi * (m : ℝ) / (N : ℝ)) + (q : ℝ) * (2 * Real.pi) := by
          have hmR : (m : ℝ) = (j : ℝ) + (q : ℝ) * (N : ℝ) := by exact_mod_cast hm_eq
          rw [hmR]
          field_simp [ne_of_gt hN_pos]
          ring
        rw [hshift, Real.cos_add_int_mul_two_pi]
      have hangle : |θ - 2 * Real.pi * (m : ℝ) / (N : ℝ)| ≤ Real.pi / 3 := by
        have hrew : θ - 2 * Real.pi * (m : ℝ) / (N : ℝ) =
            (t - (m : ℝ)) * (2 * Real.pi / (N : ℝ)) := by
          dsimp [t]
          field_simp [ne_of_gt hN_pos, ne_of_gt Real.pi_pos]
        have h2pi_pos : 0 < 2 * Real.pi / (N : ℝ) :=
          div_pos (mul_pos (by norm_num) Real.pi_pos) hN_pos
        rw [hrew, abs_mul, abs_of_pos h2pi_pos]
        have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hdiv : 2 * Real.pi / (N : ℝ) ≤ 2 * Real.pi / 3 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hN3
        have hmul : |t - (m : ℝ)| * (2 * Real.pi / (N : ℝ)) ≤ (1 / 2) * (2 * Real.pi / 3) :=
          mul_le_mul hm_dist hdiv (le_of_lt h2pi_pos) (by norm_num)
        linarith
      have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (θ - 2 * Real.pi * (m : ℝ) / (N : ℝ)) := by
        rw [← Real.cos_pi_div_three, ← Real.cos_abs (θ - 2 * Real.pi * (m : ℝ) / (N : ℝ))]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle
      have hx_j : inner ℝ (regularNGonNormal N j) x ≤ 1 := hx j
      rw [hinner_j, hcos_eq] at hx_j
      nlinarith [norm_nonneg x]
  have hcomp : IsCompact (RegularNGon N) :=
    Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hconv : Convex ℝ (RegularNGon N) := by
    intro x hx y hy a b ha hb hab j
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hx j) ha
    have h2 := mul_le_mul_of_nonneg_left (hy j) hb
    linarith
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (RegularNGon N) := by
    rw [mem_interior]
    refine ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
    intro x hx j
    have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hcs := abs_real_inner_le_norm (regularNGonNormal N j) x
    rw [regularNGonNormal_norm, one_mul] at hcs
    linarith [(abs_le.mp hcs).2]
  have hK : CompactConvexBody (RegularNGon N) := ⟨hcomp, hconv, ⟨0, h0_int⟩⟩
  -- 2. Apply thm_miplp_collapse_a to RegularNGon N.
  rcases thm_miplp_collapse_a 2 (le_refl 2) f k s_cont hf (RegularNGon N) hK hR with
    ⟨_, Nset, hNset_card, _, _, hNset_facets⟩
  -- 3. Show each regularNGonNormal N j defines a distinct facet F_j of RegularNGon N.
  have hsup_eq1 : ∀ j : Fin N, supportFun (RegularNGon N) (regularNGonNormal N j) = 1 := by
    intro j
    have hj_mem : regularNGonNormal N j ∈ RegularNGon N := by
      intro i
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, regularNGonNormal_norm]; norm_num
      · exact le_of_lt (regularNGonNormal_inner_lt_one hN hij)
    apply le_antisymm
    · unfold supportFun
      apply csSup_le (Set.Nonempty.image _ ⟨regularNGonNormal N j, hj_mem⟩)
      rintro _ ⟨x, hx, rfl⟩
      exact hx j
    · have hle := supportFun_ge_inner hcomp (regularNGonNormal N j) hj_mem
      rw [real_inner_self_eq_norm_sq, regularNGonNormal_norm] at hle
      linarith
  have hfacet_j : ∀ j : Fin N,
      IsFacet (RegularNGon N) (exposedFace (RegularNGon N) (regularNGonNormal N j)) := by
    intro j
    have hj_mem : regularNGonNormal N j ∈ RegularNGon N := by
      intro i
      by_cases hij : i = j
      · subst hij; rw [real_inner_self_eq_norm_sq, regularNGonNormal_norm]; norm_num
      · exact le_of_lt (regularNGonNormal_inner_lt_one hN hij)
    have hj_exp : regularNGonNormal N j ∈ exposedFace (RegularNGon N) (regularNGonNormal N j) := by
      refine ⟨hj_mem, ?_⟩
      rw [hsup_eq1, real_inner_self_eq_norm_sq, regularNGonNormal_norm]; norm_num
    -- Minimum gap 1 - ⟪ν_i, ν_j⟫ > 0 over i ≠ j.
    let others := Finset.univ.erase j
    have hoth_ne : others.Nonempty := by
      have h1 : others.card = N - 1 := by
        dsimp [others]
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
    let gaps := others.image (fun i => 1 - inner ℝ (regularNGonNormal N i) (regularNGonNormal N j))
    let r : ℝ := gaps.min' (hoth_ne.image _)
    have hr_pos : 0 < r := by
      rcases Finset.mem_image.mp (Finset.min'_mem gaps (hoth_ne.image _)) with ⟨i, hi, heq⟩
      dsimp only [r]
      rw [← heq]
      have hlt := regularNGonNormal_inner_lt_one hN (Finset.ne_of_mem_erase hi)
      linarith
    refine ⟨regularNGonNormal N j, regularNGonNormal_norm N j, rfl,
      regularNGonNormal N j, hj_exp, r, hr_pos, fun d hd_orth hd_norm => ?_⟩
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij
        rw [inner_add_right, real_inner_self_eq_norm_sq, regularNGonNormal_norm, hd_orth]; norm_num
      · have hi_mem : i ∈ others := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        have hr_le : r ≤ 1 - inner ℝ (regularNGonNormal N i) (regularNGonNormal N j) :=
          Finset.min'_le gaps _ (Finset.mem_image.mpr ⟨i, hi_mem, rfl⟩)
        have hcs := abs_real_inner_le_norm (regularNGonNormal N i) d
        rw [regularNGonNormal_norm, one_mul] at hcs
        rw [inner_add_right]
        linarith [(abs_le.mp hcs).2]
    · rw [inner_add_right, real_inner_self_eq_norm_sq, regularNGonNormal_norm, hd_orth, hsup_eq1]
      norm_num
  -- Map each j : Fin N to its matching ν_j ∈ Nset; distinct j give distinct facets hence distinct ν_j.
  have hmatch : ∀ j : Fin N, ∃ ν ∈ Nset,
      exposedFace (RegularNGon N) (regularNGonNormal N j) = exposedFace (RegularNGon N) ν :=
    fun j => hNset_facets _ (hfacet_j j)
  choose ν_of hν_in hν_eq using hmatch
  have hinj : Function.Injective ν_of := by
    intro i j heq
    by_contra hne
    have hface_eq : exposedFace (RegularNGon N) (regularNGonNormal N i) =
        exposedFace (RegularNGon N) (regularNGonNormal N j) := by
      rw [hν_eq i, hν_eq j, heq]
    have hj_in_j : regularNGonNormal N j ∈ exposedFace (RegularNGon N) (regularNGonNormal N j) := by
      refine ⟨fun m => ?_, ?_⟩
      · by_cases hmj : m = j
        · subst hmj; rw [real_inner_self_eq_norm_sq, regularNGonNormal_norm]; norm_num
        · exact le_of_lt (regularNGonNormal_inner_lt_one hN hmj)
      · rw [hsup_eq1, real_inner_self_eq_norm_sq, regularNGonNormal_norm]; norm_num
    have hj_in_i : regularNGonNormal N j ∈ exposedFace (RegularNGon N) (regularNGonNormal N i) :=
      hface_eq ▸ hj_in_j
    have h1 : inner ℝ (regularNGonNormal N i) (regularNGonNormal N j) = 1 := by
      simpa [hsup_eq1] using hj_in_i.2
    have hlt := regularNGonNormal_inner_lt_one hN hne
    linarith
  have hN_le_card : N ≤ Nset.card := by
    have h1 : (Finset.univ : Finset (Fin N)).card ≤ Nset.card :=
      Finset.card_le_card_of_injOn ν_of (fun j _ => hν_in j) (fun a _ b _ h => hinj h)
    simpa using h1
  have hN_lt_2f : N < 2 ^ f :=
    lt_of_le_of_lt (le_trans hN_le_card hNset_card) (choose_div_two_lt_two_pow hf)
  have hN_lt_2fR : (N : ℝ) < (2 : ℝ) ^ f := by exact_mod_cast hN_lt_2f
  calc Real.logb 2 (N : ℝ)
      < Real.logb 2 ((2 : ℝ) ^ f) := Real.logb_lt_logb (by norm_num) hN_pos hN_lt_2fR
    _ = (f : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

end ConicMIP.Proofs
