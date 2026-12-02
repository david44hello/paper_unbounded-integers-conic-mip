-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Matrix.Basic
public import ConicMIP.Defs.DirectMipLP

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 4: Projection-Cone Sperner Antichain Bound on All Fibers (Lemma 4.1)

Self-contained proofs from Lean's three standard axioms alone for:
- `step_extreme_ray_support_antichain` (support-minimal ray decomposition + Sperner's theorem)
- `lem_sperner_fibers` (Fourier–Motzkin Farkas lemma + uniform normal set `N ⊂ S^{n-1}`)
-/

noncomputable section

namespace ConicMIP.Proofs

open ConicMIP
open scoped BigOperators

/-! ### Part 1: Extreme Rays and Support Antichain of `ProjectionCone E` -/

private lemma zero_mem_projectionCone {f s_cont : ℕ} (E : Matrix (Fin f) (Fin s_cont) ℝ) :
    (0 : Fin f → ℝ) ∈ ProjectionCone E := by
  refine ⟨fun _ => le_refl 0, fun _ => by simp⟩

private lemma add_mem_projectionCone {f s_cont : ℕ} {E : Matrix (Fin f) (Fin s_cont) ℝ}
    {u v : Fin f → ℝ} (hu : u ∈ ProjectionCone E) (hv : v ∈ ProjectionCone E) :
    u + v ∈ ProjectionCone E := by
  refine ⟨fun i => add_nonneg (hu.1 i) (hv.1 i), fun m => ?_⟩
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hu.2 m, hv.2 m, add_zero]

private lemma smul_mem_projectionCone {f s_cont : ℕ} {E : Matrix (Fin f) (Fin s_cont) ℝ}
    {c : ℝ} (hc : 0 ≤ c) {u : Fin f → ℝ} (hu : u ∈ ProjectionCone E) :
    c • u ∈ ProjectionCone E := by
  refine ⟨fun i => mul_nonneg hc (hu.1 i), fun m => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  have hrew : ∑ i : Fin f, E i m * (c * u i) = c * ∑ i : Fin f, E i m * u i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew, hu.2 m, mul_zero]

private lemma posSupport_nonempty_of_ne_zero {f s_cont : ℕ} {E : Matrix (Fin f) (Fin s_cont) ℝ}
    {u : Fin f → ℝ} (hu : u ∈ ProjectionCone E) (hne : u ≠ 0) :
    (posSupport u).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hne
  ext i
  have hi_not : i ∉ posSupport u := by rw [hemp]; exact Finset.notMem_empty i
  simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
  exact le_antisymm hi_not (hu.1 i)

private lemma posSupport_smul {f : ℕ} {c : ℝ} (hc : 0 < c) (u : Fin f → ℝ) :
    posSupport (c • u) = posSupport u := by
  ext i
  simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul]
  exact mul_pos_iff_of_pos_left hc

/-- Key support-shrinking subtraction lemma in `ProjectionCone E`. -/
private lemma exists_pos_scale_sub_support_ssubset {f s_cont : ℕ}
    {E : Matrix (Fin f) (Fin s_cont) ℝ} {u v : Fin f → ℝ}
    (hu : u ∈ ProjectionCone E) (hv : v ∈ ProjectionCone E)
    (hu_ne : u ≠ 0) (hsub : posSupport u ⊆ posSupport v) :
    ∃ t : ℝ, 0 < t ∧ (v - t • u) ∈ ProjectionCone E ∧
      posSupport (v - t • u) ⊂ posSupport v := by
  have hS_ne : (posSupport u).Nonempty := posSupport_nonempty_of_ne_zero hu hu_ne
  let ratios := (posSupport u).image (fun j => v j / u j)
  have hrat_ne : ratios.Nonempty := hS_ne.image _
  let t : ℝ := ratios.min' hrat_ne
  have ht_mem : t ∈ ratios := Finset.min'_mem ratios hrat_ne
  rcases Finset.mem_image.mp ht_mem with ⟨j₀, hj₀_u, hj₀_eq⟩
  have hj₀_v : j₀ ∈ posSupport v := hsub hj₀_u
  have hu_j₀ : 0 < u j₀ := (Finset.mem_filter.mp hj₀_u).2
  have hv_j₀ : 0 < v j₀ := (Finset.mem_filter.mp hj₀_v).2
  have ht_pos : 0 < t := by rw [← hj₀_eq]; exact div_pos hv_j₀ hu_j₀
  have hle_t : ∀ j ∈ posSupport u, t ≤ v j / u j := fun j hj =>
    Finset.min'_le ratios _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  have hw_nn : ∀ i : Fin f, 0 ≤ (v - t • u) i := by
    intro i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ posSupport u
    · have hui : 0 < u i := (Finset.mem_filter.mp hi).2
      have h1 := (le_div_iff₀ hui).mp (hle_t i hi)
      linarith
    · simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hui0 : u i = 0 := le_antisymm hi (hu.1 i)
      rw [hui0, mul_zero, sub_zero]
      exact hv.1 i
  have hw_cone : v - t • u ∈ ProjectionCone E := by
    refine ⟨hw_nn, fun m => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hrew : ∑ i : Fin f, E i m * (v i - t * u i) =
        (∑ i : Fin f, E i m * v i) - t * ∑ i : Fin f, E i m * u i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, hv.2 m, hu.2 m, mul_zero, sub_zero]
  have hw_sub : posSupport (v - t • u) ⊆ posSupport v := by
    intro i hi
    simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    have : 0 ≤ t * u i := mul_nonneg (le_of_lt ht_pos) (hu.1 i)
    linarith
  have hw_not_j₀ : j₀ ∉ posSupport (v - t • u) := by
    simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, not_lt]
    rw [← hj₀_eq, div_mul_cancel₀ _ (ne_of_gt hu_j₀), sub_self]
  refine ⟨t, ht_pos, hw_cone, Finset.ssubset_iff_subset_ne.mpr ⟨hw_sub, ?_⟩⟩
  intro heq
  exact hw_not_j₀ (heq.symm ▸ hj₀_v)

private lemma extremeRay_support_eq_and_pos_smul {f s_cont : ℕ}
    {E : Matrix (Fin f) (Fin s_cont) ℝ} {u v : Fin f → ℝ}
    (hu : u ∈ ProjectionCone E) (hu_ne : u ≠ 0)
    (hv : IsExtremeRayVec E v) (hsub : posSupport u ⊆ posSupport v) :
    ∃ c : ℝ, 0 < c ∧ u = c • v := by
  rcases exists_pos_scale_sub_support_ssubset hu hv.1 hu_ne hsub with ⟨t, ht_pos, hw_cone, _⟩
  have htu_cone : t • u ∈ ProjectionCone E := smul_mem_projectionCone (le_of_lt ht_pos) hu
  have hsum : ∀ i, (t • u) i + (v - t • u) i = v i := fun i => by simp
  rcases (hv.2.2 (t • u) (v - t • u) htu_cone hw_cone hsum).1 with ⟨α, hα_nn, hα_eq⟩
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_nn with rfl | hpos
    · exfalso
      simp only [zero_smul] at hα_eq
      apply hu_ne
      ext i
      have hi := congr_fun hα_eq i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (ne_of_gt ht_pos)
    · exact hpos
  refine ⟨α / t, div_pos hα_pos ht_pos, ?_⟩
  ext i
  have hi := congr_fun hα_eq i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  field_simp [ht_ne]
  linarith

private lemma isExtremeRayVec_of_minimal_support {f s_cont : ℕ}
    {E : Matrix (Fin f) (Fin s_cont) ℝ} {v : Fin f → ℝ}
    (hv : v ∈ ProjectionCone E) (hv_ne : v ≠ 0)
    (hmin : ∀ u ∈ ProjectionCone E, u ≠ 0 → posSupport u ⊆ posSupport v →
      posSupport u = posSupport v) :
    IsExtremeRayVec E v := by
  refine ⟨hv, hv_ne, ?_⟩
  intro u w hu hw hsum
  have hsub_u : posSupport u ⊆ posSupport v := by
    intro i hi
    simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := hsum i
    have hwi := hw.1 i
    linarith
  have hsub_w : posSupport w ⊆ posSupport v := by
    intro i hi
    simp only [posSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := hsum i
    have hui := hu.1 i
    linarith
  have hpart : ∀ z : Fin f → ℝ, z ∈ ProjectionCone E → posSupport z ⊆ posSupport v →
      ∃ α : ℝ, 0 ≤ α ∧ z = α • v := by
    intro z hz hsubz
    by_cases hz0 : z = 0
    · exact ⟨0, le_refl 0, by simp [hz0]⟩
    · rcases exists_pos_scale_sub_support_ssubset hz hv hz0 hsubz with ⟨t, ht_pos, hrem, hssub⟩
      have hrem0 : v - t • z = 0 := by
        by_contra hne
        have heq := hmin (v - t • z) hrem hne (le_of_lt hssub)
        exact ne_of_lt hssub heq
      refine ⟨t⁻¹, inv_nonneg.mpr (le_of_lt ht_pos), ?_⟩
      ext i
      have hi := congr_fun hrem0 i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      field_simp [ht_ne]
      linarith
  exact ⟨hpart u hu hsub_u, hpart w hw hsub_w⟩

lemma choose_div_two_lt_two_pow {f : ℕ} (hf : 1 ≤ f) :
    Nat.choose f (f / 2) < 2 ^ f := by
  have hlt_f : f / 2 < f := Nat.div_lt_self (by omega) (by norm_num)
  have hsum : ∑ k ∈ Finset.range (f + 1), Nat.choose f k = 2 ^ f := Nat.sum_range_choose f
  have hmem1 : f / 2 ∈ Finset.range (f + 1) := Finset.mem_range.mpr (by omega)
  have hmem2 : f ∈ Finset.range (f + 1) := Finset.mem_range.mpr (by omega)
  have hne : f / 2 ≠ f := ne_of_lt hlt_f
  have hsub : ({f / 2, f} : Finset ℕ) ⊆ Finset.range (f + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hmem1
    · rw [Finset.mem_singleton.mp hx']; exact hmem2
  have hle := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose f k) hsub
  rw [Finset.sum_pair hne, Nat.choose_self, hsum] at hle
  omega

/-- Lemma 4.1, proof step (Sperner antichain of extreme-ray supports). -/
theorem step_extreme_ray_support_antichain (f s_cont : ℕ) (hf : 1 ≤ f)
    (E : Matrix (Fin f) (Fin s_cont) ℝ) :
    ∃ G : Finset (Fin f → ℝ),
      G.card ≤ Nat.choose f (f / 2) ∧
      G.card < 2 ^ f ∧
      (∀ g ∈ G, IsExtremeRayVec E g) ∧
      (∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ¬ (posSupport g₁ ⊆ posSupport g₂)) ∧
      ∀ lam ∈ ProjectionCone E,
        ∃ coeff : (Fin f → ℝ) → ℝ, (∀ g ∈ G, 0 ≤ coeff g) ∧
          ∀ i : Fin f, lam i = ∑ g ∈ G, coeff g * g i := by
  classical
  -- Collect all supports realized by extreme rays of ProjectionCone E.
  let extSups : Finset (Finset (Fin f)) :=
    Finset.univ.filter (fun S => ∃ g : Fin f → ℝ, IsExtremeRayVec E g ∧ posSupport g = S)
  have hex : ∀ S : Finset (Fin f), S ∈ extSups →
      ∃ g : Fin f → ℝ, IsExtremeRayVec E g ∧ posSupport g = S :=
    fun S hS => (Finset.mem_filter.mp hS).2
  choose rep hrep_ext hrep_sup using hex
  let G : Finset (Fin f → ℝ) := extSups.attach.image (fun S => rep S.1 S.2)
  have hG_ext : ∀ g ∈ G, IsExtremeRayVec E g := by
    intro g hg
    rcases Finset.mem_image.mp hg with ⟨S, _, rfl⟩
    exact hrep_ext S.1 S.2
  have hG_anti : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ ≠ g₂ → ¬ (posSupport g₁ ⊆ posSupport g₂) := by
    intro g₁ hg₁ g₂ hg₂ hne hsub
    rcases Finset.mem_image.mp hg₁ with ⟨S₁, _, rfl⟩
    rcases Finset.mem_image.mp hg₂ with ⟨S₂, _, rfl⟩
    have h1_ext := hrep_ext S₁.1 S₁.2
    have h2_ext := hrep_ext S₂.1 S₂.2
    rcases extremeRay_support_eq_and_pos_smul h1_ext.1 h1_ext.2.1 h2_ext hsub with ⟨c, hc, heq⟩
    have hsup_eq : posSupport (rep S₁.1 S₁.2) = posSupport (rep S₂.1 S₂.2) := by
      rw [heq, posSupport_smul hc]
    have hS_eq : S₁.1 = S₂.1 := by
      rw [← hrep_sup S₁.1 S₁.2, ← hrep_sup S₂.1 S₂.2, hsup_eq]
    have hsub_eq : S₁ = S₂ := Subtype.ext hS_eq
    exact hne (by rw [hsub_eq])
  -- Bound G.card via Sperner's theorem on extSups.
  have hanti_sups : IsAntichain (· ⊆ ·) (extSups : Set (Finset (Fin f))) := by
    intro S₁ hS₁ S₂ hS₂ hne hsub
    have h1_in : rep S₁ hS₁ ∈ G := Finset.mem_image.mpr ⟨⟨S₁, hS₁⟩, Finset.mem_attach _ _, rfl⟩
    have h2_in : rep S₂ hS₂ ∈ G := Finset.mem_image.mpr ⟨⟨S₂, hS₂⟩, Finset.mem_attach _ _, rfl⟩
    have hne_rep : rep S₁ hS₁ ≠ rep S₂ hS₂ := by
      intro heq
      have hsup := congr_arg posSupport heq
      rw [hrep_sup S₁ hS₁, hrep_sup S₂ hS₂] at hsup
      exact hne hsup
    rw [← hrep_sup S₁ hS₁, ← hrep_sup S₂ hS₂] at hsub
    exact hG_anti _ h1_in _ h2_in hne_rep hsub
  have hG_card_le : G.card ≤ Nat.choose f (f / 2) := by
    have h1 : G.card ≤ extSups.card := by
      calc G.card ≤ extSups.attach.card := Finset.card_image_le
        _ = extSups.card := Finset.card_attach
    have h2 := hanti_sups.sperner
    simp only [Fintype.card_fin] at h2
    exact le_trans h1 h2
  have hG_card_lt : G.card < 2 ^ f := lt_of_le_of_lt hG_card_le (choose_div_two_lt_two_pow hf)
  -- Strong induction on (posSupport lam).card to decompose every lam ∈ ProjectionCone E.
  have hspan : ∀ m : ℕ, ∀ lam ∈ ProjectionCone E, (posSupport lam).card ≤ m →
      ∃ coeff : (Fin f → ℝ) → ℝ, (∀ g ∈ G, 0 ≤ coeff g) ∧
        ∀ i : Fin f, lam i = ∑ g ∈ G, coeff g * g i := by
    intro m
    induction m with
    | zero =>
      intro lam hlam hcard
      have hemp : posSupport lam = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hlam0 : lam = 0 := by
        by_contra hne
        have := posSupport_nonempty_of_ne_zero hlam hne
        rw [hemp] at this
        exact Finset.not_nonempty_empty this
      refine ⟨fun _ => 0, fun _ _ => le_refl 0, fun i => ?_⟩
      simp [hlam0]
    | succ m ih =>
      intro lam hlam hcard
      by_cases hlam0 : lam = 0
      · refine ⟨fun _ => 0, fun _ _ => le_refl 0, fun i => ?_⟩
        simp [hlam0]
      · -- Choose a minimal-support nonzero vector in ProjectionCone E with support ⊆ posSupport lam.
        let subSups : Finset (Finset (Fin f)) :=
          Finset.univ.filter (fun S => S ⊆ posSupport lam ∧
            ∃ u ∈ ProjectionCone E, u ≠ 0 ∧ posSupport u = S)
        have hsub_ne : subSups.Nonempty :=
          ⟨posSupport lam, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.Subset.refl _, lam, hlam, hlam0, rfl⟩⟩
        rcases Finset.exists_min_image subSups Finset.card hsub_ne with ⟨S₀, hS₀_in, hS₀_min⟩
        rcases (Finset.mem_filter.mp hS₀_in).2 with ⟨hS₀_sub, u₀, hu₀_cone, hu₀_ne, hu₀_sup⟩
        have hu₀_ext : IsExtremeRayVec E u₀ := by
          apply isExtremeRayVec_of_minimal_support hu₀_cone hu₀_ne
          intro u hu hu_ne hsub_u
          have hu_in : posSupport u ∈ subSups :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.Subset.trans hsub_u (hu₀_sup ▸ hS₀_sub), u, hu, hu_ne, rfl⟩
          have hcard_le := hS₀_min (posSupport u) hu_in
          rw [← hu₀_sup] at hcard_le
          exact Finset.eq_of_subset_of_card_le hsub_u hcard_le
        have hS₀_ext : S₀ ∈ extSups :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀_ext, hu₀_sup⟩
        let g₀ : Fin f → ℝ := rep S₀ hS₀_ext
        have hg₀_in : g₀ ∈ G := Finset.mem_image.mpr ⟨⟨S₀, hS₀_ext⟩, Finset.mem_attach _ _, rfl⟩
        have hg₀_ext : IsExtremeRayVec E g₀ := hrep_ext S₀ hS₀_ext
        have hg₀_sub : posSupport g₀ ⊆ posSupport lam := by
          rw [hrep_sup S₀ hS₀_ext]; exact hS₀_sub
        rcases exists_pos_scale_sub_support_ssubset hg₀_ext.1 hlam hg₀_ext.2.1 hg₀_sub with
          ⟨t, ht_pos, hrem_cone, hrem_ssub⟩
        have hrem_card : (posSupport (lam - t • g₀)).card ≤ m := by
          have hlt := Finset.card_lt_card hrem_ssub
          omega
        rcases ih (lam - t • g₀) hrem_cone hrem_card with ⟨coeff', hcoeff'_nn, hcoeff'_eq⟩
        refine ⟨fun g => coeff' g + if g = g₀ then t else 0, ?_, ?_⟩
        · intro g hg
          have h1 := hcoeff'_nn g hg
          dsimp only
          split_ifs <;> linarith
        · intro i
          have h1 := hcoeff'_eq i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
          have hsum_split :
              ∑ g ∈ G, (coeff' g + if g = g₀ then t else 0) * g i =
                (∑ g ∈ G, coeff' g * g i) + t * g₀ i := by
            have hadd : ∀ g ∈ G, (coeff' g + if g = g₀ then t else 0) * g i =
                coeff' g * g i + (if g = g₀ then t * g i else 0) := by
              intro g _; split_ifs <;> ring
            rw [Finset.sum_congr rfl hadd, Finset.sum_add_distrib, Finset.sum_ite_eq' G g₀]
            simp [hg₀_in]
          rw [hsum_split, ← h1]
          ring
  refine ⟨G, hG_card_le, hG_card_lt, hG_ext, hG_anti, ?_⟩
  intro lam hlam
  exact hspan (posSupport lam).card lam hlam (le_refl _)

/-! ### Part 2: Finite-Dimensional Farkas Lemma via Fourier–Motzkin Elimination -/

private lemma farkas_matrix_le {f s : ℕ} (E : Matrix (Fin f) (Fin s) ℝ) (rhs : Fin f → ℝ) :
    (∃ z : Fin s → ℝ, ∀ i : Fin f, ∑ m : Fin s, E i m * z m ≤ rhs i) ↔
    ∀ lam ∈ ProjectionCone E, 0 ≤ ∑ i : Fin f, lam i * rhs i := by
  constructor
  · rintro ⟨z, hz⟩ lam hlam
    have h0 : ∑ i : Fin f, lam i * ∑ m : Fin s, E i m * z m = 0 := by
      calc ∑ i : Fin f, lam i * ∑ m : Fin s, E i m * z m
          = ∑ i : Fin f, ∑ m : Fin s, z m * (E i m * lam i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        _ = ∑ m : Fin s, z m * ∑ i : Fin f, E i m * lam i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by simp [hlam.2]
    rw [← h0]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (hlam.1 i)
  · -- Prove (←) by induction on s (generalizing f, E, rhs).
    revert f
    induction s with
    | zero =>
      intro f E rhs hdual
      refine ⟨Fin.elim0, fun i => ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      let lam : Fin f → ℝ := Pi.single i 1
      have hlam : lam ∈ ProjectionCone E := by
        refine ⟨fun j => ?_, fun m => Fin.elim0 m⟩
        dsimp [lam]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      have h := hdual lam hlam
      have heval : ∑ j : Fin f, lam j * rhs j = rhs i := by
        dsimp [lam]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rwa [heval] at h
    | succ s ih =>
      intro f E rhs hdual
      classical
      let a : Fin f → ℝ := fun i => E i 0
      let E' : Matrix (Fin f) (Fin s) ℝ := fun i m => E i m.succ
      let CombType :=
        Sum { i : Fin f // a i = 0 } ({ i : Fin f // 0 < a i } × { j : Fin f // a j < 0 })
      let f' : ℕ := Fintype.card CombType
      let equiv := (Fintype.equivFin CombType).symm
      let w : CombType → Fin f → ℝ := fun c r =>
        match c with
        | Sum.inl ⟨i, _⟩ => if r = i then 1 else 0
        | Sum.inr (⟨i, _⟩, ⟨j, _⟩) =>
            (if r = i then -a j else 0) + (if r = j then a i else 0)
      have hw_nn : ∀ c r, 0 ≤ w c r := by
        intro c r
        cases c with
        | inl p =>
          dsimp [w]; split_ifs <;> norm_num
        | inr p =>
          rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          dsimp [w]
          have h1 : 0 ≤ (if r = i then -a j else 0) := by split_ifs <;> linarith
          have h2 : 0 ≤ (if r = j then a i else 0) := by split_ifs <;> linarith
          linarith
      have hw_a : ∀ c, ∑ r : Fin f, a r * w c r = 0 := by
        intro c
        cases c with
        | inl p =>
          rcases p with ⟨i, hi⟩
          dsimp [w]
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro r _ hr; simp [hr]
          · intro h; exact False.elim (h (Finset.mem_univ i))
        | inr p =>
          rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          dsimp [w]
          simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
      let E_new : Matrix (Fin f') (Fin s) ℝ := fun k m => ∑ r : Fin f, w (equiv k) r * E' r m
      let rhs_new : Fin f' → ℝ := fun k => ∑ r : Fin f, w (equiv k) r * rhs r
      have hdual_new : ∀ μ ∈ ProjectionCone E_new, 0 ≤ ∑ k : Fin f', μ k * rhs_new k := by
        intro μ hμ
        let lam : Fin f → ℝ := fun r => ∑ k : Fin f', μ k * w (equiv k) r
        have hlam_cone : lam ∈ ProjectionCone E := by
          refine ⟨fun r => Finset.sum_nonneg fun k _ => mul_nonneg (hμ.1 k) (hw_nn _ _), ?_⟩
          intro m
          refine Fin.cases ?_ ?_ m
          · calc ∑ r : Fin f, E r 0 * lam r
                = ∑ r : Fin f, ∑ k : Fin f', μ k * (a r * w (equiv k) r) := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  dsimp [lam, a]; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ k : Fin f', μ k * ∑ r : Fin f, a r * w (equiv k) r := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
              _ = 0 := by simp [hw_a]
          · intro m'
            calc ∑ r : Fin f, E r m'.succ * lam r
                = ∑ r : Fin f, ∑ k : Fin f', (w (equiv k) r * E' r m') * μ k := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  dsimp [lam, E']; rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by ring
              _ = ∑ k : Fin f', E_new k m' * μ k := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun k _ => by
                    dsimp [E_new]; rw [Finset.sum_mul]
              _ = 0 := hμ.2 m'
        have hsum_eq : ∑ k : Fin f', μ k * rhs_new k = ∑ r : Fin f, lam r * rhs r := by
          calc ∑ k : Fin f', μ k * rhs_new k
              = ∑ k : Fin f', ∑ r : Fin f, (μ k * w (equiv k) r) * rhs r := by
                refine Finset.sum_congr rfl fun k _ => ?_
                dsimp [rhs_new]; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => by ring
            _ = ∑ r : Fin f, lam r * rhs r := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
        rw [hsum_eq]
        exact hdual lam hlam_cone
      rcases ih E_new rhs_new hdual_new with ⟨z', hz'⟩
      let r_eff : Fin f → ℝ := fun i => rhs i - ∑ m : Fin s, E' i m * z' m
      have hcomb_ge : ∀ c : CombType, 0 ≤ ∑ r : Fin f, w c r * r_eff r := by
        intro c
        let k := equiv.symm c
        have hk := hz' k
        have hck : equiv k = c := equiv.apply_symm_apply c
        have hrew : ∑ r : Fin f, w c r * r_eff r =
            rhs_new k - ∑ m : Fin s, E_new k m * z' m := by
          dsimp [r_eff, rhs_new, E_new]
          rw [hck]
          have h1 : ∑ m : Fin s, (∑ r : Fin f, w c r * E' r m) * z' m =
              ∑ r : Fin f, w c r * ∑ m : Fin s, E' r m * z' m := by
            calc ∑ m : Fin s, (∑ r : Fin f, w c r * E' r m) * z' m
                = ∑ m : Fin s, ∑ r : Fin f, w c r * (E' r m * z' m) := by
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
              _ = ∑ r : Fin f, ∑ m : Fin s, w c r * (E' r m * z' m) := Finset.sum_comm
              _ = ∑ r : Fin f, w c r * ∑ m : Fin s, E' r m * z' m := by
                  refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          rw [h1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        linarith
      have hzero_ge : ∀ i : Fin f, a i = 0 → 0 ≤ r_eff i := by
        intro i hi
        have h := hcomb_ge (Sum.inl ⟨i, hi⟩)
        dsimp [w] at h
        rw [Finset.sum_eq_single i] at h
        · simpa using h
        · intro r _ hr; simp [hr]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
      have hpair_le : ∀ (i j : Fin f), 0 < a i → a j < 0 → r_eff j / a j ≤ r_eff i / a i := by
        intro i j hi hj
        have h := hcomb_ge (Sum.inr (⟨i, hi⟩, ⟨j, hj⟩))
        dsimp [w] at h
        simp_rw [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
        rw [div_le_iff_of_neg hj]
        have hmul : (r_eff i / a i) * a j = (r_eff i * a j) / a i := by ring
        rw [hmul, div_le_iff₀ hi]
        linarith
      -- Choose z₀ satisfying a i * z₀ ≤ r_eff i for all i.
      let Ineg := Finset.univ.filter (fun j : Fin f => a j < 0)
      let Ipos := Finset.univ.filter (fun i : Fin f => 0 < a i)
      have hex_z0 : ∃ z₀ : ℝ, ∀ i : Fin f, a i * z₀ ≤ r_eff i := by
        by_cases hneg : Ineg.Nonempty
        · let z₀ := (Ineg.image fun j => r_eff j / a j).max' (hneg.image _)
          refine ⟨z₀, fun i => ?_⟩
          rcases lt_trichotomy (a i) 0 with hai | hai | hai
          · have hi_mem : i ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩
            have hle : r_eff i / a i ≤ z₀ :=
              Finset.le_max' (Ineg.image fun j => r_eff j / a j) (r_eff i / a i)
                (Finset.mem_image.mpr ⟨i, hi_mem, rfl⟩)
            have h1 := mul_le_mul_of_nonpos_left hle (le_of_lt hai)
            rwa [mul_div_cancel₀ _ (ne_of_lt hai)] at h1
          · rw [hai, zero_mul]; exact hzero_ge i hai
          · have hle : z₀ ≤ r_eff i / a i := by
              apply Finset.max'_le
              intro v hv
              rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
              exact hpair_le i j hai (Finset.mem_filter.mp hj).2
            have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt hai)
            rwa [mul_div_cancel₀ _ (ne_of_gt hai)] at h1
        · by_cases hpos : Ipos.Nonempty
          · let z₀ := (Ipos.image fun i => r_eff i / a i).min' (hpos.image _)
            refine ⟨z₀, fun i => ?_⟩
            rcases lt_trichotomy (a i) 0 with hai | hai | hai
            · exfalso
              exact hneg ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩⟩
            · rw [hai, zero_mul]; exact hzero_ge i hai
            · have hi_mem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩
              have hle : z₀ ≤ r_eff i / a i :=
                Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, hi_mem, rfl⟩)
              have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt hai)
              rwa [mul_div_cancel₀ _ (ne_of_gt hai)] at h1
          · refine ⟨0, fun i => ?_⟩
            rcases lt_trichotomy (a i) 0 with hai | hai | hai
            · exact False.elim (hneg ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩⟩)
            · rw [hai, zero_mul]; exact hzero_ge i hai
            · exact False.elim (hpos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hai⟩⟩)
      rcases hex_z0 with ⟨z₀, hz₀⟩
      refine ⟨Fin.cons z₀ z', fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have h1 := hz₀ i
      dsimp [a, r_eff, E'] at h1
      linarith

/-! ### Part 3: Lemma 4.1 (Uniform Sperner Normal Set on All Fibers) -/

/-- Lemma 4.1: Projection-cone Sperner antichain bound on all fibers. -/
theorem lem_sperner_fibers (n f s_cont : ℕ) (hf : 1 ≤ f)
    (A : Matrix (Fin f) (Fin n) ℝ) (E : Matrix (Fin f) (Fin s_cont) ℝ) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ ν ∈ N, ‖ν‖ = 1) ∧
      N.card ≤ Nat.choose f (f / 2) ∧
      N.card < 2 ^ f ∧
      ∀ (k : ℕ) (C : Matrix (Fin f) (Fin k) ℝ) (b : Fin f → ℝ) (y : Fin k → ℤ),
        (DirectMipLPRepr.mk A C E b).fiber y |>.Nonempty →
        ∃ β : EuclideanSpace ℝ (Fin n) → ℝ,
          (DirectMipLPRepr.mk A C E b).fiber y =
            ⋂ ν ∈ N, { x | inner ℝ ν x ≤ β ν } := by
  classical
  rcases step_extreme_ray_support_antichain f s_cont hf E with
    ⟨G, hG_card, hG_lt, hG_ext, _, hG_span⟩
  -- For each g ∈ G, form Aᵀ g ∈ EuclideanSpace ℝ (Fin n).
  let vecOf : (Fin f → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun g => WithLp.toLp 2 (fun j : Fin n => ∑ i : Fin f, A i j * g i)
  have hinner_vec : ∀ (g : Fin f → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      inner ℝ (vecOf g) x = ∑ i : Fin f, g i * ∑ j : Fin n, A i j * x j := by
    intro g x
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, vecOf]
    calc ∑ j : Fin n, x j * ∑ i : Fin f, A i j * g i
        = ∑ j : Fin n, ∑ i : Fin f, g i * (A i j * x j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin f, ∑ j : Fin n, g i * (A i j * x j) := Finset.sum_comm
      _ = ∑ i : Fin f, g i * ∑ j : Fin n, A i j * x j := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  let Gnz : Finset (Fin f → ℝ) := G.filter (fun g => vecOf g ≠ 0)
  let normOf : (Fin f → ℝ) → EuclideanSpace ℝ (Fin n) := fun g => ‖vecOf g‖⁻¹ • vecOf g
  let N : Finset (EuclideanSpace ℝ (Fin n)) := Gnz.image normOf
  have hN_unit : ∀ ν ∈ N, ‖ν‖ = 1 := by
    intro ν hν
    rcases Finset.mem_image.mp hν with ⟨g, hg, rfl⟩
    have hne : vecOf g ≠ 0 := (Finset.mem_filter.mp hg).2
    have hpos : 0 < ‖vecOf g‖ := norm_pos_iff.mpr hne
    simp only [normOf, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
      inv_mul_cancel₀ (ne_of_gt hpos)]
  have hN_card : N.card ≤ Nat.choose f (f / 2) :=
    le_trans Finset.card_image_le (le_trans (Finset.card_filter_le _ _) hG_card)
  have hN_lt : N.card < 2 ^ f := lt_of_le_of_lt hN_card (choose_div_two_lt_two_pow hf)
  refine ⟨N, hN_unit, hN_card, hN_lt, ?_⟩
  intro k C b y hne_fiber
  let R : DirectMipLPRepr n f k s_cont := DirectMipLPRepr.mk A C E b
  let rhsBase : Fin f → ℝ := fun i => b i - ∑ l : Fin k, C i l * (y l : ℝ)
  -- Define β ν as the minimum normalized RHS over all g ∈ Gnz with normOf g = ν.
  let valOf : (Fin f → ℝ) → ℝ := fun g => (∑ i : Fin f, g i * rhsBase i) / ‖vecOf g‖
  let β : EuclideanSpace ℝ (Fin n) → ℝ := fun ν =>
    if h : (Gnz.filter (fun g => normOf g = ν)).Nonempty then
      ((Gnz.filter (fun g => normOf g = ν)).image valOf).min' (h.image _)
    else 0
  -- Characterize membership in R.fiber y via G.
  have hfiber_iff_G : ∀ x : EuclideanSpace ℝ (Fin n),
      x ∈ R.fiber y ↔ ∀ g ∈ G, inner ℝ (vecOf g) x ≤ ∑ i : Fin f, g i * rhsBase i := by
    intro x
    have h1 : x ∈ R.fiber y ↔
        ∃ z : Fin s_cont → ℝ, ∀ i : Fin f,
          ∑ m : Fin s_cont, E i m * z m ≤ rhsBase i - ∑ j : Fin n, A i j * x j := by
      simp only [DirectMipLPRepr.fiber, Set.mem_ofPred_eq, R, rhsBase]
      constructor <;> rintro ⟨z, hz⟩ <;> refine ⟨z, fun i => ?_⟩ <;> linarith [hz i]
    rw [h1, farkas_matrix_le]
    constructor
    · intro hdual g hg
      have h := hdual g (hG_ext g hg).1
      rw [hinner_vec]
      have hrew : ∑ i : Fin f, g i * (rhsBase i - ∑ j : Fin n, A i j * x j) =
          (∑ i : Fin f, g i * rhsBase i) - ∑ i : Fin f, g i * ∑ j : Fin n, A i j * x j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    · intro hG lam hlam
      rcases hG_span lam hlam with ⟨coeff, hcoeff_nn, hlam_eq⟩
      have hrew : ∑ i : Fin f, lam i * (rhsBase i - ∑ j : Fin n, A i j * x j) =
          ∑ g ∈ G, coeff g * ((∑ i : Fin f, g i * rhsBase i) - inner ℝ (vecOf g) x) := by
        calc ∑ i : Fin f, lam i * (rhsBase i - ∑ j : Fin n, A i j * x j)
            = ∑ i : Fin f, (∑ g ∈ G, coeff g * g i) * (rhsBase i - ∑ j : Fin n, A i j * x j) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hlam_eq i]
          _ = ∑ i : Fin f, ∑ g ∈ G, coeff g * (g i * (rhsBase i - ∑ j : Fin n, A i j * x j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => by ring
          _ = ∑ g ∈ G, coeff g * ∑ i : Fin f, g i * (rhsBase i - ∑ j : Fin n, A i j * x j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ g ∈ G, coeff g * ((∑ i : Fin f, g i * rhsBase i) - inner ℝ (vecOf g) x) := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [hinner_vec]
              congr 1
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      refine Finset.sum_nonneg fun g hg =>
        mul_nonneg (hcoeff_nn g hg) (sub_nonneg.mpr (hG g hg))
  -- From nonemptiness of R.fiber y, every g ∈ G with vecOf g = 0 has 0 ≤ ∑ g i * rhsBase i.
  rcases hne_fiber with ⟨x₀, hx₀⟩
  have hzero_rhs : ∀ g ∈ G, vecOf g = 0 → 0 ≤ ∑ i : Fin f, g i * rhsBase i := by
    intro g hg h0
    have h := (hfiber_iff_G x₀).mp hx₀ g hg
    rw [h0, inner_zero_left] at h
    exact h
  refine ⟨β, ?_⟩
  ext x
  rw [hfiber_iff_G]
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hG ν hν
    rcases Finset.mem_image.mp hν with ⟨g₀, hg₀, rfl⟩
    have hfil_ne : (Gnz.filter (fun g => normOf g = normOf g₀)).Nonempty :=
      ⟨g₀, Finset.mem_filter.mpr ⟨hg₀, rfl⟩⟩
    dsimp only [β]
    simp only [hfil_ne, dite_true]
    apply Finset.le_min'
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨g, hg_fil, rfl⟩
    have hg_nz : g ∈ Gnz := (Finset.mem_filter.mp hg_fil).1
    have hnorm_eq : normOf g = normOf g₀ := (Finset.mem_filter.mp hg_fil).2
    have hg_G : g ∈ G := (Finset.mem_filter.mp hg_nz).1
    have hne : vecOf g ≠ 0 := (Finset.mem_filter.mp hg_nz).2
    have hpos : 0 < ‖vecOf g‖ := norm_pos_iff.mpr hne
    rw [← hnorm_eq]
    dsimp [normOf, valOf]
    rw [inner_smul_left, starRingEnd_apply, star_trivial, le_div_iff₀ hpos, mul_comm,
      ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
    exact hG g hg_G
  · intro hN g hg
    by_cases h0 : vecOf g = 0
    · rw [h0, inner_zero_left]
      exact hzero_rhs g hg h0
    · have hg_nz : g ∈ Gnz := Finset.mem_filter.mpr ⟨hg, h0⟩
      have hν_in : normOf g ∈ N := Finset.mem_image.mpr ⟨g, hg_nz, rfl⟩
      have h := hN (normOf g) hν_in
      have hfil_ne : (Gnz.filter (fun g' => normOf g' = normOf g)).Nonempty :=
        ⟨g, Finset.mem_filter.mpr ⟨hg_nz, rfl⟩⟩
      let S_g : Finset ℝ := (Gnz.filter (fun g' => normOf g' = normOf g)).image valOf
      have hβ_eq : β (normOf g) = S_g.min' (hfil_ne.image valOf) := by
        dsimp only [β, S_g]
        simp only [hfil_ne, dite_true]
      have hval_mem : valOf g ∈ S_g :=
        Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_nz, rfl⟩, rfl⟩
      have hle_val : β (normOf g) ≤ valOf g := by
        rw [hβ_eq]
        exact Finset.min'_le S_g (valOf g) hval_mem
      have h1 : inner ℝ (normOf g) x ≤ valOf g := le_trans h hle_val
      have hpos : 0 < ‖vecOf g‖ := norm_pos_iff.mpr h0
      dsimp only [normOf, valOf] at h1
      rw [inner_smul_left, starRingEnd_apply, star_trivial, le_div_iff₀ hpos, mul_comm,
        ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos), one_mul] at h1
      exact h1

end ConicMIP.Proofs
