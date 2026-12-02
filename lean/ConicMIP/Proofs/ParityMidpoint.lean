-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ConicMIP.Defs.Cones
public import ConicMIP.Defs.Geometry

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 3(b): Approximate Parity-Midpoint Barrier on `S^{n-1}` and Tightness

Self-contained proofs from Lean's three standard axioms alone for:
- `lem_approx_parity_midpoint` (approximate parity-midpoint lemma on `ℤ^k / 2ℤ^k`)
- `step_binary_gilbert_varshamov` (binary Gilbert–Varshamov lower bound)
- `step_annular_volume_packing` (annular volume packing lower bound)
- `thm_four_way_mip_b` (full Theorem 3.1(b))
- `thm_four_way_mip_b_tightness` (uniform `+ O(n)` tightness via tangent-disk union)
- `cor_sphere_not_mip_convex` (`S^{n-1} ∉ MIP-CONVEX_{B=∞}`)
-/

noncomputable section

namespace ConicMIP.Proofs

open ConicMIP
open scoped BigOperators Pointwise

/-! ### Part 1: Approximate Parity-Midpoint Lemma -/

private lemma exists_pos_ofReal_lt_ennreal {a : ℝ} {b : ENNReal} (_ha : 0 ≤ a)
    (h : ENNReal.ofReal a < b) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (a + 2 * r) < b := by
  cases b with
  | top =>
    refine ⟨1, by norm_num, ?_⟩
    exact ENNReal.ofReal_lt_top
  | coe c =>
    have hc_pos : 0 < (c : ℝ) := by
      have h0 : (0 : ENNReal) < (c : ENNReal) := lt_of_le_of_lt bot_le h
      exact_mod_cast h0
    have hlt : a < (c : ℝ) := by
      have h1 : ENNReal.ofReal a < ENNReal.ofReal (c : ℝ) := by
        simpa [ENNReal.ofReal_coe_nnreal] using h
      exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp h1
    refine ⟨(c - a) / 4, by linarith, ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (by linarith)

/-- Approximate parity-midpoint lemma (Theorem 3.1(b), named proof step). -/
theorem lem_approx_parity_midpoint {n : ℕ} (δ : ℝ) (hδ : 0 ≤ δ)
    (X S : Set (EuclideanSpace ℝ (Fin n))) (k M : ℕ) (hM : 2 ≤ M)
    (x : Fin M → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, x i ∈ X)
    (hmid : ∀ i j : Fin M, i < j →
      ENNReal.ofReal (2 * δ) < Metric.infEDist ((1 / 2 : ℝ) • (x i + x j)) X)
    (hS : InMipConvexWith k S) (hH : HausdorffLe S X δ) :
    M ≤ 2 ^ k ∧ Real.logb 2 (M : ℝ) ≤ (k : ℝ) := by
  have hM_le : M ≤ 2 ^ k := by
    by_contra hlt
    push Not at hlt
    rcases hS with ⟨Q, hQ_conv, hS_eq⟩
    -- Obtain a uniform positive margin ε₀ across all pairs i < j.
    let pairs : Finset (Fin M × Fin M) :=
      Finset.univ.filter (fun p => p.1 < p.2)
    have hpairs_ne : pairs.Nonempty := by
      refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp [pairs]
    have hpair_gap : ∀ p ∈ pairs, ∃ r : ℝ, 0 < r ∧
        ENNReal.ofReal (2 * δ + 2 * r) <
          Metric.infEDist ((1 / 2 : ℝ) • (x p.1 + x p.2)) X := by
      intro p hp
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact exists_pos_ofReal_lt_ennreal (by linarith) (hmid p.1 p.2 hp')
    choose r_of hr_pos hr_lt using hpair_gap
    let img := pairs.attach.image (fun p => r_of p.1 p.2)
    have himg_ne : img.Nonempty := hpairs_ne.attach.image _
    let ε₀ : ℝ := img.min' himg_ne
    have hε₀_pos : 0 < ε₀ := by
      have hmem : ε₀ ∈ img := Finset.min'_mem img himg_ne
      rcases Finset.mem_image.mp hmem with ⟨p, _, hp_eq⟩
      rw [← hp_eq]
      exact hr_pos p.1 p.2
    have hε₀_le : ∀ (i j : Fin M) (hij : i < j),
        ENNReal.ofReal (2 * δ + 2 * ε₀) <
          Metric.infEDist ((1 / 2 : ℝ) • (x i + x j)) X := by
      intro i j hij
      have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle : ε₀ ≤ r_of (i, j) hp := by
        apply Finset.min'_le
        exact Finset.mem_image.mpr ⟨⟨(i, j), hp⟩, Finset.mem_attach _ _, rfl⟩
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) (hr_lt (i, j) hp)
    -- Extract Hausdorff bounds on infEDist.
    have hX_to_S : ∀ y ∈ X, Metric.infEDist y S ≤ ENNReal.ofReal δ := by
      intro y hy
      calc Metric.infEDist y S
          ≤ Metric.hausdorffEDist X S := Metric.infEDist_le_hausdorffEDist_of_mem hy
        _ = Metric.hausdorffEDist S X := Metric.hausdorffEDist_comm
        _ ≤ ENNReal.ofReal δ := hH
    have hS_to_X : ∀ u ∈ S, Metric.infEDist u X ≤ ENNReal.ofReal δ := by
      intro u hu
      exact (Metric.infEDist_le_hausdorffEDist_of_mem hu).trans hH
    -- For each i : Fin M, pick (u_i, y_i) ∈ Q ∩ (ℝ^n × ℤ^k) with ‖u_i - x_i‖ < δ + ε₀.
    have happrox : ∀ i : Fin M, ∃ u : EuclideanSpace ℝ (Fin n), ∃ y : Fin k → ℤ,
        (u, intToReal y) ∈ Q ∧ edist (x i) u < ENNReal.ofReal (δ + ε₀) := by
      intro i
      have hinf_lt : Metric.infEDist (x i) S < ENNReal.ofReal (δ + ε₀) :=
        lt_of_le_of_lt (hX_to_S (x i) (hx i))
          (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith))
      rcases (Metric.infEDist_lt_iff).mp hinf_lt with ⟨u, huS, hdu⟩
      have huS' : ∃ y : Fin k → ℤ, (u, intToReal y) ∈ Q := by
        simpa [hS_eq] using huS
      rcases huS' with ⟨y, hyQ⟩
      exact ⟨u, y, hyQ, hdu⟩
    choose u y hyQ hdu using happrox
    -- Pigeonhole on parity vectors in Fin k → Bool.
    let par : Fin M → (Fin k → Bool) := fun i l => decide (y i l % 2 = 0)
    have hcard : Fintype.card (Fin k → Bool) < Fintype.card (Fin M) := by
      simp [hlt]
    rcases Fintype.exists_ne_map_eq_of_card_lt par hcard with ⟨i₀, j₀, hne, hpar_eq⟩
    -- Order i < j.
    have hex_lt : ∃ i j : Fin M, i < j ∧ par i = par j := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i₀, j₀, h, hpar_eq⟩
      · exact ⟨j₀, i₀, h, hpar_eq.symm⟩
    rcases hex_lt with ⟨i, j, hij, hpar⟩
    -- Midpoint of integer vectors is integral.
    let ybar : Fin k → ℤ := fun l => (y i l + y j l) / 2
    have hybar_real : intToReal ybar = (1 / 2 : ℝ) • (intToReal (y i) + intToReal (y j)) := by
      ext l
      simp only [intToReal, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ybar]
      have hmod_eq : (y i l % 2 = 0) ↔ (y j l % 2 = 0) := by
        have h1 := congr_fun hpar l
        simpa [par] using h1
      have h2div : 2 ∣ (y i l + y j l) := by
        have hi := Int.emod_two_eq_zero_or_one (y i l)
        have hj := Int.emod_two_eq_zero_or_one (y j l)
        omega
      rcases h2div with ⟨m, hm⟩
      have hdiv : (y i l + y j l) / 2 = m := by omega
      rw [hdiv]
      have hmR : (y i l : ℝ) + (y j l : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
      linarith
    -- Convexity of Q places the midpoint ubar in S.
    let ubar : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (u i + u j)
    have hubar_S : ubar ∈ S := by
      rw [hS_eq]
      refine ⟨ybar, ?_⟩
      have hconv := hQ_conv (hyQ i) (hyQ j)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have heq : ((1 / 2 : ℝ) • (u i, intToReal (y i)) +
          (1 / 2 : ℝ) • (u j, intToReal (y j))) = (ubar, intToReal ybar) := by
        ext
        · simp [ubar, smul_add]
        · simp [hybar_real]; ring
      rwa [heq] at hconv
    -- Bound edist from the target midpoint to ubar.
    have hdist_u : ∀ m : Fin M, dist (x m) (u m) < δ + ε₀ := by
      intro m
      have h1 := hdu m
      rw [edist_dist] at h1
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h1
    have hmid_dist : dist ((1 / 2 : ℝ) • (x i + x j)) ubar < δ + ε₀ := by
      rw [dist_eq_norm]
      have hsub : (1 / 2 : ℝ) • (x i + x j) - ubar =
          (1 / 2 : ℝ) • ((x i - u i) + (x j - u j)) := by
        simp only [ubar]
        module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have htri : ‖(x i - u i) + (x j - u j)‖ ≤ ‖x i - u i‖ + ‖x j - u j‖ := norm_add_le _ _
      have hi' : ‖x i - u i‖ < δ + ε₀ := by simpa [dist_eq_norm] using hdist_u i
      have hj' : ‖x j - u j‖ < δ + ε₀ := by simpa [dist_eq_norm] using hdist_u j
      linarith
    have hmid_edist : edist ((1 / 2 : ℝ) • (x i + x j)) ubar ≤ ENNReal.ofReal (δ + ε₀) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hmid_dist)
    -- Triangle inequality for infEDist contradicts hε₀_le.
    have htri_inf :
        Metric.infEDist ((1 / 2 : ℝ) • (x i + x j)) X ≤
          edist ((1 / 2 : ℝ) • (x i + x j)) ubar + Metric.infEDist ubar X :=
      Metric.infEDist_le_edist_add_infEDist
    have hupper : Metric.infEDist ((1 / 2 : ℝ) • (x i + x j)) X ≤
        ENNReal.ofReal (2 * δ + ε₀) := by
      calc Metric.infEDist ((1 / 2 : ℝ) • (x i + x j)) X
          ≤ edist ((1 / 2 : ℝ) • (x i + x j)) ubar + Metric.infEDist ubar X := htri_inf
        _ ≤ ENNReal.ofReal (δ + ε₀) + ENNReal.ofReal δ :=
            add_le_add hmid_edist (hS_to_X ubar hubar_S)
        _ = ENNReal.ofReal (2 * δ + ε₀) := by
            rw [← ENNReal.ofReal_add (by linarith) hδ]
            congr 1; ring
    have hcontra := lt_of_le_of_lt hupper (by
      have h1 : ENNReal.ofReal (2 * δ + ε₀) < ENNReal.ofReal (2 * δ + 2 * ε₀) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      exact lt_trans h1 (hε₀_le i j hij))
    exact lt_irrefl _ hcontra
  refine ⟨hM_le, ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hleR : (M : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hM_le
  calc Real.logb 2 (M : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ k) := Real.logb_le_logb_of_le (by norm_num) hM_pos hleR
    _ = (k : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-! ### Part 2: Binary Gilbert–Varshamov Lower Bound -/

private def hammingCount {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card

private lemma hammingCount_symm {n : ℕ} (u v : Fin n → Bool) :
    hammingCount u v = hammingCount v u := by
  unfold hammingCount
  congr 1; ext i; simp [ne_comm]

private lemma card_hamming_ball {n : ℕ} (u : Fin n → Bool) (r : ℕ) :
    (Finset.univ.filter (fun w : Fin n → Bool => hammingCount u w ≤ r)).card =
      ∑ j ∈ Finset.range (r + 1), Nat.choose n j := by
  -- Bijection between w and the difference set {i | u i ≠ w i} : Finset (Fin n).
  let φ : (Fin n → Bool) → Finset (Fin n) := fun w => Finset.univ.filter (fun i => u i ≠ w i)
  let ψ : Finset (Fin n) → (Fin n → Bool) := fun A i => if i ∈ A then !(u i) else u i
  have hcard_eq :
      (Finset.univ.filter (fun w : Fin n → Bool => hammingCount u w ≤ r)).card =
        (Finset.univ.filter (fun A : Finset (Fin n) => A.card ≤ r)).card := by
    refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ _, hw.2⟩
    · intro w₁ _ w₂ _ h
      ext i
      have hi : (i ∈ φ w₁) ↔ (i ∈ φ w₂) := by rw [h]
      simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hu : u i <;> cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
    · intro A hA
      rw [Finset.mem_filter] at hA
      refine ⟨ψ A, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold hammingCount
        have hφψ : Finset.univ.filter (fun i => u i ≠ ψ A i) = A := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ψ]
          by_cases hi : i ∈ A <;> simp [hi]
        rw [hφψ]
        exact hA.2
      · ext i
        simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and, ψ]
        by_cases hi : i ∈ A <;> simp [hi]
  rw [hcard_eq]
  -- Partition {A : Finset (Fin n) | A.card ≤ r} by cardinality j ∈ range (r + 1).
  have hpart :
      (Finset.univ.filter (fun A : Finset (Fin n) => A.card ≤ r)) =
        (Finset.range (r + 1)).biUnion (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro h; exact ⟨A.card, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩; omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro j₁ _ j₂ _ hne
    exact Finset.disjoint_left.mpr fun A h1 h2 => by
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)

private lemma binaryEntropy_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    binaryEntropy p < 1 := by
  have hq0 : 0 < 1 - p := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (1 / (2 * p)) < 1 / (2 * p) - 1 := by
    apply Real.log_lt_sub_one_of_pos (by positivity)
    intro heq
    have : 2 * p = 1 := by
      have hne : 2 * p ≠ 0 := by linarith
      field_simp at heq
      linarith
    linarith
  have h2 : Real.log (1 / (2 * (1 - p))) < 1 / (2 * (1 - p)) - 1 := by
    apply Real.log_lt_sub_one_of_pos (by positivity)
    intro heq
    have : 2 * (1 - p) = 1 := by
      have hne : 2 * (1 - p) ≠ 0 := by linarith
      field_simp at heq
      linarith
    linarith
  have hcomb : p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) < 0 := by
    have ha := mul_lt_mul_of_pos_left h1 hp0
    have hb := mul_lt_mul_of_pos_left h2 hq0
    have hsum : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
      have hp_ne : p ≠ 0 := ne_of_gt hp0
      have hq_ne : 1 - p ≠ 0 := ne_of_gt hq0
      field_simp
      ring
    linarith
  have hrew : p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) =
      (-p * Real.log p - (1 - p) * Real.log (1 - p)) - Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp0),
      one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hq0)]
    ring
  rw [hrew] at hcomb
  unfold binaryEntropy
  simp only [Real.logb]
  have hdiv : (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2 < 1 :=
    (div_lt_one hlog2).mpr (by linarith)
  have heq_ent : -p * (Real.log p / Real.log 2) - (1 - p) * (Real.log (1 - p) / Real.log 2) =
      (-p * Real.log p - (1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
  linarith

private lemma sum_choose_le_two_rpow_entropy {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (∑ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1), (Nat.choose n j : ℝ)) ≤
      (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hpn_lt : p * (n : ℝ) ≤ (n : ℝ) := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hfloor_le : Nat.floor (p * (n : ℝ)) ≤ n :=
    Nat.floor_le_of_le hpn_lt
  have hbase_le : p / (1 - p) ≤ 1 := by
    rw [div_le_one hq0]; linarith
  have hbase_pos : 0 < p / (1 - p) := div_pos hp0 hq0
  -- Identity: 2^(-H₂(p) * n) = p^(p*n) * (1-p)^((1-p)*n).
  have hpow_id : (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) =
      p ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) := by
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq0, ← Real.exp_add]
    congr 1
    unfold binaryEntropy
    simp only [Real.logb]
    field_simp
    ring
  -- Termwise bound: for j ≤ floor(p * n), p^(p*n) * (1-p)^((1-p)*n) ≤ p^j * (1-p)^(n-j).
  have hterm : ∀ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1),
      p ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) ≤
        p ^ j * (1 - p) ^ (n - j) := by
    intro j hj
    have hj_le_floor : j ≤ Nat.floor (p * (n : ℝ)) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_le_pn : (j : ℝ) ≤ p * (n : ℝ) :=
      le_trans (Nat.cast_le.mpr hj_le_floor) (Nat.floor_le (by positivity))
    have hj_le_n : j ≤ n := le_trans hj_le_floor hfloor_le
    have hratio : (p / (1 - p)) ^ (p * (n : ℝ)) ≤ (p / (1 - p)) ^ (j : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hj_le_pn
    rw [Real.div_rpow (le_of_lt hp0) (le_of_lt hq0),
      Real.div_rpow (le_of_lt hp0) (le_of_lt hq0)] at hratio
    have hmul : p ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) =
        (p ^ (p * (n : ℝ)) / (1 - p) ^ (p * (n : ℝ))) * (1 - p) ^ (n : ℝ) := by
      have hne : (1 - p) ^ (p * (n : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq0 _)
      rw [div_mul_eq_mul_div, eq_div_iff hne, mul_assoc, ← Real.rpow_add hq0]
      congr 2; ring
    have hmul2 : p ^ j * (1 - p) ^ (n - j) =
        (p ^ (j : ℝ) / (1 - p) ^ (j : ℝ)) * (1 - p) ^ (n : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
      have hne : (1 - p) ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hq0)
      have hsplit : (1 - p) ^ n = (1 - p) ^ (n - j) * (1 - p) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj_le_n]
      rw [hsplit]
      field_simp
    rw [hmul, hmul2]
    exact mul_le_mul_of_nonneg_right hratio (le_of_lt (Real.rpow_pos_of_pos hq0 _))
  -- Sum over j ≤ floor(p*n) and compare with (p + (1-p))^n = 1.
  have hsum_le :
      (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) *
        (∑ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1), (Nat.choose n j : ℝ)) ≤ 1 := by
    rw [hpow_id, Finset.mul_sum]
    calc ∑ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1),
            p ^ (p * (n : ℝ)) * (1 - p) ^ ((1 - p) * (n : ℝ)) * (Nat.choose n j : ℝ)
        ≤ ∑ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1),
            p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact mul_le_mul_of_nonneg_right (hterm j hj) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact Finset.range_mono (Nat.succ_le_succ hfloor_le)
          · intro j _ _
            exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hp0) _)
              (pow_nonneg (le_of_lt hq0) _)) (Nat.cast_nonneg _)
      _ = (p + (1 - p)) ^ n := by
          rw [add_pow]
      _ = 1 := by
          have : p + (1 - p) = 1 := by ring
          rw [this, one_pow]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hinv : (2 : ℝ) ^ (-(binaryEntropy p * (n : ℝ))) * (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  have hmul_pos := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hpos)
  rw [mul_one, ← mul_assoc, mul_comm ((2 : ℝ) ^ (binaryEntropy p * (n : ℝ))), hinv, one_mul] at hmul_pos
  exact hmul_pos

private lemma infEDist_sphere_gt_of_norm_lt {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : 0 ≤ t) (hnorm : ‖z‖ < 1 - t) :
    ENNReal.ofReal t < Metric.infEDist z (UnitSphere n) := by
  have hle : ENNReal.ofReal (1 - ‖z‖) ≤ Metric.infEDist z (UnitSphere n) := by
    rw [Metric.le_infEDist]
    intro w hw
    have hw_norm : ‖w‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere] using hw
    rw [edist_dist, dist_eq_norm]
    apply ENNReal.ofReal_le_ofReal
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - z) z
    rw [norm_sub_rev]
    linarith
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hle

/-- Binary Gilbert–Varshamov lower bound (Theorem 3.1(b), named proof step). -/
theorem step_binary_gilbert_varshamov (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : InMipConvexWith k S) (hH : HausdorffLe S (UnitSphere n) δ) :
    (1 - binaryEntropy (4 * δ)) * (n : ℝ) ≤ (k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let p : ℝ := 4 * δ
  have hp0 : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 / 2 := by dsimp [p]; linarith
  -- Choose a maximal Finset C ⊆ (Fin n → Bool) with pairwise Hamming distance ≥ 4δn.
  let valid : Finset (Finset (Fin n → Bool)) :=
    Finset.univ.powerset.filter (fun C =>
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → p * (n : ℝ) ≤ (hammingCount u v : ℝ))
  have hvalid_ne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro u hu; exact False.elim (Finset.notMem_empty u hu)
  rcases Finset.exists_max_image valid Finset.card hvalid_ne with ⟨C, hC_valid, hC_max⟩
  have hC_sep : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → p * (n : ℝ) ≤ (hammingCount u v : ℝ) :=
    (Finset.mem_filter.mp hC_valid).2
  -- Maximality implies the Hamming balls of radius ⌊pn⌋ around C cover all of {0,1}^n.
  have hC_cover : ∀ w : Fin n → Bool, ∃ u ∈ C, hammingCount u w ≤ Nat.floor (p * (n : ℝ)) := by
    intro w
    by_contra hno
    push Not at hno
    have hw_not_mem : w ∉ C := by
      intro hwC
      have h0 := hno w hwC
      have : hammingCount w w = 0 := by simp [hammingCount]
      omega
    have hins_valid : insert w C ∈ valid := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huC <;>
        rcases Finset.mem_insert.mp hv with rfl | hvC
      · exact False.elim (huv rfl)
      · have hgt : Nat.floor (p * (n : ℝ)) < hammingCount v u := hno v hvC
        rw [hammingCount_symm]
        have : p * (n : ℝ) < (Nat.floor (p * (n : ℝ)) + 1 : ℝ) := Nat.lt_floor_add_one _
        have : (Nat.floor (p * (n : ℝ)) + 1 : ℝ) ≤ (hammingCount v u : ℝ) := by
          exact_mod_cast hgt
        linarith
      · have hgt : Nat.floor (p * (n : ℝ)) < hammingCount u v := hno u huC
        have : p * (n : ℝ) < (Nat.floor (p * (n : ℝ)) + 1 : ℝ) := Nat.lt_floor_add_one _
        have : (Nat.floor (p * (n : ℝ)) + 1 : ℝ) ≤ (hammingCount u v : ℝ) := by
          exact_mod_cast hgt
        linarith
      · exact hC_sep u huC v hvC huv
    have hle := hC_max (insert w C) hins_valid
    rw [Finset.card_insert_of_notMem hw_not_mem] at hle
    omega
  -- Counting bound: 2^n ≤ C.card * ∑_{j ≤ ⌊pn⌋} C(n, j).
  have hcount : 2 ^ n ≤ C.card * ∑ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1), Nat.choose n j := by
    have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆
        C.biUnion (fun u => Finset.univ.filter (fun w => hammingCount u w ≤ Nat.floor (p * (n : ℝ)))) := by
      intro w _
      rcases hC_cover w with ⟨u, huC, hle⟩
      exact Finset.mem_biUnion.mpr ⟨u, huC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
    calc 2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by simp
      _ ≤ (C.biUnion (fun u => Finset.univ.filter
            (fun w => hammingCount u w ≤ Nat.floor (p * (n : ℝ))))).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ C, (Finset.univ.filter
            (fun w => hammingCount u w ≤ Nat.floor (p * (n : ℝ)))).card := Finset.card_biUnion_le
      _ = ∑ _u ∈ C, ∑ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1), Nat.choose n j := by
          refine Finset.sum_congr rfl fun u _ => card_hamming_ball u _
      _ = C.card * ∑ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1), Nat.choose n j := by
          simp
  -- Hence C.card ≥ 2^((1 - H₂(4δ)) n).
  have hC_lower : (2 : ℝ) ^ ((1 - binaryEntropy p) * (n : ℝ)) ≤ (C.card : ℝ) := by
    have hcountR : (2 : ℝ) ^ n ≤
        (C.card : ℝ) * ∑ j ∈ Finset.range (Nat.floor (p * (n : ℝ)) + 1), (Nat.choose n j : ℝ) := by
      exact_mod_cast hcount
    have hsum_le := sum_choose_le_two_rpow_entropy (n := n) hp0 hp1
    have h1 : (2 : ℝ) ^ n ≤ (C.card : ℝ) * (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) :=
      le_trans hcountR (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hdiv : (2 : ℝ) ^ n / (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) ≤ (C.card : ℝ) :=
      (div_le_iff₀ hpos).mpr h1
    have hrew : (2 : ℝ) ^ ((1 - binaryEntropy p) * (n : ℝ)) =
        (2 : ℝ) ^ n / (2 : ℝ) ^ (binaryEntropy p * (n : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rwa [hrew]
  -- Deduce C.card ≥ 2 from H₂(4δ) < 1.
  have hC_ge2 : 2 ≤ C.card := by
    have hent : binaryEntropy p < 1 := binaryEntropy_lt_one hp0 hp1
    have hexp_pos : 0 < (1 - binaryEntropy p) * (n : ℝ) := mul_pos (by linarith) hn_pos
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ ((1 - binaryEntropy p) * (n : ℝ)) :=
      Real.one_lt_rpow (by norm_num) hexp_pos
    have hC_gt1 : (1 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le hgt1 hC_lower
    have : 1 < C.card := by exact_mod_cast hC_gt1
    omega
  -- Map C into S^{n-1} via u ↦ (±1 / √n).
  let emb : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) :=
    fun u => WithLp.toLp 2 (fun i => (if u i then (1 : ℝ) else -1) / Real.sqrt (n : ℝ))
  have hemb_sphere : ∀ u, emb u ∈ UnitSphere n := by
    intro u
    simp only [UnitSphere, Metric.mem_sphere, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hsq : ∀ i : Fin n, ‖emb u i‖ ^ 2 = (1 : ℝ) / (n : ℝ) := by
      intro i
      simp only [emb, Real.norm_eq_abs, sq_abs]
      have h1 : (if u i then (1 : ℝ) else -1) ^ 2 = 1 := by cases u i <;> norm_num
      rw [div_pow, h1, Real.sq_sqrt (le_of_lt hn_pos)]
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div_cancel (ne_of_gt hn_pos), Real.sqrt_one]
  have hemb_inner : ∀ u v : Fin n → Bool,
      inner ℝ (emb u) (emb v) = 1 - 2 * (hammingCount u v : ℝ) / (n : ℝ) := by
    intro u v
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, emb]
    have hterm_eq : ∀ i : Fin n,
        ((if v i then (1 : ℝ) else -1) / Real.sqrt n) *
          ((if u i then (1 : ℝ) else -1) / Real.sqrt n) =
        (if u i = v i then (1 : ℝ) else -1) / (n : ℝ) := by
      intro i
      rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hn_pos)]
      cases u i <;> cases v i <;> norm_num
    simp_rw [hterm_eq, ← Finset.sum_div]
    have hsplit : ∑ i : Fin n, (if u i = v i then (1 : ℝ) else -1) =
        (n : ℝ) - 2 * (hammingCount u v : ℝ) := by
      have h1 : ∀ i : Fin n,
          (if u i = v i then (1 : ℝ) else -1) =
            (1 : ℝ) - 2 * (if u i ≠ v i then (1 : ℝ) else 0) := by
        intro i
        by_cases h : u i = v i
        · simp [h]
        · simp [h]; norm_num
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Finset.sum_boole]
      rfl
    rw [hsplit]
    field_simp [ne_of_gt hn_pos]
  -- Enumerate C by Fin C.card and apply lem_approx_parity_midpoint.
  let e := C.equivFin.symm
  let x : Fin C.card → EuclideanSpace ℝ (Fin n) := fun i => emb (e i).1
  have hmid : ∀ i j : Fin C.card, i < j →
      ENNReal.ofReal (2 * δ) < Metric.infEDist ((1 / 2 : ℝ) • (x i + x j)) (UnitSphere n) := by
    intro i j hij
    apply infEDist_sphere_gt_of_norm_lt (by linarith)
    have hne : (e i).1 ≠ (e j).1 := by
      intro heq
      have : e i = e j := Subtype.ext heq
      exact ne_of_lt hij (e.injective this)
    have hsep := hC_sep (e i).1 (e i).2 (e j).1 (e j).2 hne
    have hinner_le : inner ℝ (x i) (x j) ≤ 1 - 8 * δ := by
      dsimp [x]
      rw [hemb_inner]
      have hdiv : 4 * δ ≤ (hammingCount (e i).1 (e j).1 : ℝ) / (n : ℝ) :=
        (le_div_iff₀ hn_pos).mpr hsep
      have hmul2 : 2 * ((hammingCount (e i).1 (e j).1 : ℝ) / (n : ℝ)) =
          2 * (hammingCount (e i).1 (e j).1 : ℝ) / (n : ℝ) := by ring
      linarith
    have hni : ‖x i‖ = 1 := by
      simpa [UnitSphere, Metric.mem_sphere] using hemb_sphere (e i).1
    have hnj : ‖x j‖ = 1 := by
      simpa [UnitSphere, Metric.mem_sphere] using hemb_sphere (e j).1
    have hsq : ‖(1 / 2 : ℝ) • (x i + x j)‖ ^ 2 ≤ 1 - 4 * δ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
        norm_add_sq_real, hni, hnj]
      linarith
    have hlt_sq : ‖(1 / 2 : ℝ) • (x i + x j)‖ ^ 2 < (1 - 2 * δ) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ 1 - 2 * δ := by linarith
    nlinarith [norm_nonneg ((1 / 2 : ℝ) • (x i + x j))]
  have hpar := lem_approx_parity_midpoint δ (le_of_lt hδ0) (UnitSphere n) S k C.card hC_ge2
    x (fun i => hemb_sphere (e i).1) hmid hS hH
  have hlog : (1 - binaryEntropy p) * (n : ℝ) ≤ Real.logb 2 (C.card : ℝ) := by
    calc (1 - binaryEntropy p) * (n : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ ((1 - binaryEntropy p) * (n : ℝ))) := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
      _ ≤ Real.logb 2 (C.card : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hC_lower
  exact le_trans hlog hpar.2

/-! ### Part 3: Shared Sphere Packing & Volume Helpers -/

private lemma exists_maximal_separated_sphere (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ C, x ∈ UnitSphere n) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → η ≤ dist x y) ∧
      ∀ u ∈ UnitSphere n, ∃ x ∈ C, dist u x < η := by
  have hcomp : IsCompact (UnitSphere n) := isCompact_sphere 0 1
  have hcov : UnitSphere n ⊆ ⋃ x ∈ UnitSphere n, Metric.ball x (η / 2) := fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by linarith)⟩
  rcases hcomp.elim_finite_subcover_image (fun x _ => Metric.isOpen_ball) hcov with
    ⟨T, _, hT_fin, hT_cov⟩
  let Tf : Finset (EuclideanSpace ℝ (Fin n)) := hT_fin.toFinset
  have hTf_cov : UnitSphere n ⊆ ⋃ t ∈ Tf, Metric.ball t (η / 2) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hT_cov hx) with ⟨t, htT, hxt⟩
    exact Set.mem_iUnion₂.mpr ⟨t, hT_fin.mem_toFinset.mpr htT, hxt⟩
  -- Every η-separated subset of UnitSphere n has cardinality ≤ Tf.card.
  have hcard_bound : ∀ C : Finset (EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ C, x ∈ UnitSphere n) → (∀ x ∈ C, ∀ y ∈ C, x ≠ y → η ≤ dist x y) →
      C.card ≤ Tf.card := by
    intro C hCs hCsep
    have hex : ∀ x : EuclideanSpace ℝ (Fin n), x ∈ C → ∃ t ∈ Tf, x ∈ Metric.ball t (η / 2) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp (hTf_cov (hCs x hx)) with ⟨t, ht, hxt⟩
      exact ⟨t, ht, hxt⟩
    choose f hfT hfb using hex
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ C then f x hx else 0) ?_ ?_
    · intro x hx
      have hx' : x ∈ C := Finset.mem_coe.mp hx
      simp only [hx', dite_true]
      exact Finset.mem_coe.mpr (hfT x hx')
    · intro x hx y hy heq
      have hx' : x ∈ C := Finset.mem_coe.mp hx
      have hy' : y ∈ C := Finset.mem_coe.mp hy
      simp only [hx', hy', dite_true] at heq
      by_contra hne
      have h1 : dist x (f x hx') < η / 2 := Metric.mem_ball.mp (hfb x hx')
      have h2 : dist y (f x hx') < η / 2 := by
        rw [heq]; exact Metric.mem_ball.mp (hfb y hy')
      have htri : dist x y ≤ dist x (f x hx') + dist (f x hx') y := dist_triangle _ _ _
      rw [dist_comm (f x hx') y] at htri
      linarith [hCsep x hx' y hy' hne]
  -- Pick maximum cardinality m ≤ Tf.card achievable by an η-separated subset.
  let P (m : ℕ) : Prop := ∃ C : Finset (EuclideanSpace ℝ (Fin n)),
    C.card = m ∧ (∀ x ∈ C, x ∈ UnitSphere n) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → η ≤ dist x y)
  classical
  let validM : Finset ℕ := (Finset.range (Tf.card + 1)).filter (fun m => P m)
  have hvalidM_ne : validM.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ?_⟩⟩
    exact ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  let m_max := validM.max' hvalidM_ne
  have hm_mem : P m_max := (Finset.mem_filter.mp (Finset.max'_mem validM hvalidM_ne)).2
  rcases hm_mem with ⟨C, hC_card, hC_sph, hC_sep⟩
  refine ⟨C, hC_sph, hC_sep, ?_⟩
  intro u hu
  by_contra hno
  push Not at hno
  have hu_not_mem : u ∉ C := by
    intro huC
    have := hno u huC
    rw [dist_self] at this
    linarith
  have hins_sph : ∀ x ∈ insert u C, x ∈ UnitSphere n := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxC
    · exact hu
    · exact hC_sph x hxC
  have hins_sep : ∀ x ∈ insert u C, ∀ y ∈ insert u C, x ≠ y → η ≤ dist x y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxC <;>
      rcases Finset.mem_insert.mp hy with rfl | hyC
    · exact False.elim (hxy rfl)
    · exact hno y hyC
    · rw [dist_comm]; exact hno x hxC
    · exact hC_sep x hxC y hyC hxy
  have hleT := hcard_bound (insert u C) hins_sph hins_sep
  rw [Finset.card_insert_of_notMem hu_not_mem, hC_card] at hleT
  have hm1_in : m_max + 1 ∈ validM := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hleT), ?_⟩
    exact ⟨insert u C, by rw [Finset.card_insert_of_notMem hu_not_mem, hC_card], hins_sph, hins_sep⟩
  have hle_max := Finset.le_max' validM (m_max + 1) hm1_in
  omega

private lemma volume_closedBall_eq_rpow_mul (n : ℕ) (c : EuclideanSpace ℝ (Fin n))
    (r : ℝ) (hr : 0 < r) :
    MeasureTheory.volume (Metric.closedBall c r) =
      ENNReal.ofReal (r ^ n) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have htrans : MeasureTheory.volume (Metric.closedBall c r) =
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
    have hpre : Metric.closedBall c r = (fun x => x + (-c)) ⁻¹' Metric.closedBall 0 r := by
      ext x; simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
    rw [hpre, MeasureTheory.measure_preimage_add_right]
  rw [htrans]
  have hsmul : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r =
      r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hx
      refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ (ne_of_gt hr) x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hr))]
      exact (inv_mul_le_iff₀ hr).mpr (by linarith)
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr)]
      nlinarith
  rw [hsmul, MeasureTheory.Measure.addHaar_smul]
  simp only [finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr n)]

private lemma volume_unitL2Ball_pos_and_ne_top (n : ℕ) :
    0 < MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
    MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ := by
  refine ⟨?_, ne_of_lt (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).measure_lt_top⟩
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Metric.closedBall 0 1 :=
    Metric.ball_subset_closedBall
  exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self (by norm_num)⟩)
    (MeasureTheory.measure_mono hsub)

/-! ### Part 4: Annular Volume Packing Lower Bound & Theorem 3.1(b) -/

/-- Annular volume packing lower bound (Theorem 3.1(b), named proof step). -/
theorem step_annular_volume_packing (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : InMipConvexWith k S) (hH : HausdorffLe S (UnitSphere n) δ) :
    ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2) ≤ (k : ℝ) := by
  let η : ℝ := 4 * Real.sqrt δ
  have hη_pos : 0 < η := by positivity
  have hη_lt1 : η < 1 := by
    have hsq : Real.sqrt δ < 1 / 4 := by
      have h14 : (1 / 4 : ℝ) = Real.sqrt (1 / 16) := by
        rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h14]
      exact Real.sqrt_lt_sqrt (le_of_lt hδ0) hδ1
    dsimp [η]; linarith
  rcases exists_maximal_separated_sphere n η hη_pos with ⟨C, hC_sph, hC_sep, hC_cov⟩
  -- Cover the shell closedBall 0 1 \ closedBall 0 (1 - η) by balls closedBall x (2η), x ∈ C.
  have hshell_sub :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - η) ⊆
      ⋃ x ∈ C, Metric.closedBall x (2 * η) := by
    intro z hz
    rcases hz with ⟨hz_le, hz_not⟩
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz_le hz_not
    have hz_pos : 0 < ‖z‖ := by linarith
    let u : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
    have hu_sph : u ∈ UnitSphere n := by
      simp only [UnitSphere, Metric.mem_sphere, dist_zero_right, u, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hz_pos)),
        inv_mul_cancel₀ (ne_of_gt hz_pos)]
    rcases hC_cov u hu_sph with ⟨x, hxC, hux⟩
    refine Set.mem_iUnion₂.mpr ⟨x, hxC, ?_⟩
    rw [Metric.mem_closedBall]
    have hzu : dist z u < η := by
      rw [dist_eq_norm]
      have hrew : z - u = (1 - ‖z‖⁻¹) • z := by
        simp [u, sub_smul]
      rw [hrew, norm_smul, Real.norm_eq_abs]
      have hle1 : ‖z‖⁻¹ ≥ 1 := one_le_inv₀ hz_pos |>.mpr hz_le
      have habs : |1 - ‖z‖⁻¹| = ‖z‖⁻¹ - 1 := by
        rw [abs_of_nonpos (by linarith)]; ring
      rw [habs, sub_mul, inv_mul_cancel₀ (ne_of_gt hz_pos), one_mul]
      linarith
    exact le_of_lt (lt_of_le_of_lt (dist_triangle z u x) (by linarith))
  -- Volume comparison: (1 - (1 - η)^n) ≤ C.card * (2η)^n.
  have hvol_ineq : 1 - (1 - η) ^ n ≤ (C.card : ℝ) * (2 * η) ^ n := by
    have hB_pos := (volume_unitL2Ball_pos_and_ne_top n).1
    have hB_fin := (volume_unitL2Ball_pos_and_ne_top n).2
    let V := MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    have hsub_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - η) ⊆
        Metric.closedBall 0 1 := Metric.closedBall_subset_closedBall (by linarith)
    have hmeas_shell :
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \
          Metric.closedBall 0 (1 - η)) =
        ENNReal.ofReal (1 - (1 - η) ^ n) * V := by
      rw [MeasureTheory.measure_sdiff hsub_ball measurableSet_closedBall.nullMeasurableSet
        (ne_of_lt (isCompact_closedBall _ _).measure_lt_top),
        volume_closedBall_eq_rpow_mul n 0 (1 - η) (by linarith)]
      change V - ENNReal.ofReal ((1 - η) ^ n) * V = ENNReal.ofReal (1 - (1 - η) ^ n) * V
      have h1 : V = ENNReal.ofReal 1 * V := by simp
      conv_lhs => arg 1; rw [h1]
      rw [← ENNReal.sub_mul (fun _ _ => hB_fin),
        ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) n)]
    have hmeas_cov :
        MeasureTheory.volume (⋃ x ∈ C, Metric.closedBall x (2 * η)) ≤
          ENNReal.ofReal ((C.card : ℝ) * (2 * η) ^ n) * V := by
      calc MeasureTheory.volume (⋃ x ∈ C, Metric.closedBall x (2 * η))
          ≤ ∑ x ∈ C, MeasureTheory.volume (Metric.closedBall x (2 * η)) :=
            MeasureTheory.measure_biUnion_finset_le _ _
        _ = ∑ _x ∈ C, ENNReal.ofReal ((2 * η) ^ n) * V := by
            refine Finset.sum_congr rfl fun x _ =>
              volume_closedBall_eq_rpow_mul n x (2 * η) (by linarith)
        _ = (C.card : ENNReal) * (ENNReal.ofReal ((2 * η) ^ n) * V) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((C.card : ℝ) * (2 * η) ^ n) * V := by
            rw [← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hmono := (MeasureTheory.measure_mono hshell_sub).trans hmeas_cov
    rw [hmeas_shell] at hmono
    have hle_ofReal : ENNReal.ofReal (1 - (1 - η) ^ n) ≤
        ENNReal.ofReal ((C.card : ℝ) * (2 * η) ^ n) := by
      by_contra hlt
      push Not at hlt
      have hstrict : ENNReal.ofReal ((C.card : ℝ) * (2 * η) ^ n) * V <
          ENNReal.ofReal (1 - (1 - η) ^ n) * V := by
        rw [mul_comm _ V, mul_comm _ V]
        exact ENNReal.mul_lt_mul_right (ne_of_gt hB_pos) hB_fin hlt
      exact not_lt_of_ge hmono hstrict
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_ofReal
  -- Lower bound: C.card ≥ 2^(-(3n - 2)) * δ^(-(n - 1)/2).
  have hpow_le : (1 - η) ^ n ≤ 1 - η := by
    have hle1 : 1 - η ≤ 1 := by linarith
    have hnn : 0 ≤ 1 - η := by linarith
    calc (1 - η) ^ n = (1 - η) * (1 - η) ^ (n - 1) := by
          cases n with
          | zero => omega
          | succ m => simp [pow_succ']
      _ ≤ (1 - η) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hnn hle1) hnn
      _ = 1 - η := mul_one _
  have hη_le : η ≤ (C.card : ℝ) * (2 * η) ^ n := by linarith
  have hC_lower : (2 : ℝ) ^ (((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2)) ≤
      (C.card : ℝ) := by
    have h1 : η / (2 * η) ^ n ≤ (C.card : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr hη_le
    have hrew : (2 : ℝ) ^ (((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2)) =
        η / (2 * η) ^ n := by
      have hpos2 : (0 : ℝ) < 2 := by norm_num
      have hinvδ : 0 < 1 / δ := by positivity
      rw [Real.rpow_sub hpos2, mul_comm (((n : ℝ) - 1) / 2), Real.rpow_mul (le_of_lt hpos2),
        Real.rpow_logb hpos2 (by norm_num) hinvδ]
      -- Simplify η / (2 * η)^n = 2^(-n) * η^(-(n-1)) = 2^(-(3n-2)) * δ^(-(n-1)/2).
      have hη_pow : (2 * η) ^ n = (2 : ℝ) ^ n * η ^ n := mul_pow 2 η n
      have hη_split : η ^ n = η * η ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ']
      rw [hη_pow, hη_split]
      have hη_ne : η ≠ 0 := ne_of_gt hη_pos
      have hdiv_cancel : η / ((2 : ℝ) ^ n * (η * η ^ (n - 1))) =
          1 / ((2 : ℝ) ^ n * η ^ (n - 1)) := by
        field_simp
      rw [hdiv_cancel]
      have hη_rpow : η ^ (n - 1) = (4 : ℝ) ^ (n - 1) * (Real.sqrt δ) ^ (n - 1) :=
        mul_pow 4 (Real.sqrt δ) (n - 1)
      rw [hη_rpow]
      have hsqrt_rpow : (Real.sqrt δ) ^ (n - 1) = δ ^ (((n : ℝ) - 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (δ ^ (1 / 2 : ℝ)) (n - 1),
          ← Real.rpow_mul (le_of_lt hδ0)]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      have hinv_rpow : (1 / δ) ^ (((n : ℝ) - 1) / 2) = 1 / δ ^ (((n : ℝ) - 1) / 2) := by
        rw [Real.div_rpow (by norm_num) (le_of_lt hδ0), Real.one_rpow]
      have h2_3n : (2 : ℝ) ^ (3 * (n : ℝ) - 2) = (2 : ℝ) ^ n * (4 : ℝ) ^ (n - 1) := by
        have h4 : (4 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (2 * (n - 1)) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        rw [h4, ← pow_add, ← Real.rpow_natCast (2 : ℝ)]
        congr 1
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
        ring
      rw [hinv_rpow, hsqrt_rpow, ← mul_assoc, ← h2_3n]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (3 * (n : ℝ) - 2) := Real.rpow_pos_of_pos hpos2 _
      have hδpos : (0 : ℝ) < δ ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hδ0 _
      field_simp
    rwa [hrew]
  -- Case split on whether C.card ≥ 2.
  by_cases hC2 : 2 ≤ C.card
  · let e := C.equivFin.symm
    let x : Fin C.card → EuclideanSpace ℝ (Fin n) := fun i => (e i).1
    have hmid : ∀ i j : Fin C.card, i < j →
        ENNReal.ofReal (2 * δ) < Metric.infEDist ((1 / 2 : ℝ) • (x i + x j)) (UnitSphere n) := by
      intro i j hij
      apply infEDist_sphere_gt_of_norm_lt (by linarith)
      have hne : (e i).1 ≠ (e j).1 := by
        intro heq
        exact ne_of_lt hij (e.injective (Subtype.ext heq))
      have hdist : η ≤ ‖x i - x j‖ := by
        simpa [dist_eq_norm, x] using hC_sep (e i).1 (e i).2 (e j).1 (e j).2 hne
      have hni : ‖x i‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere] using hC_sph (e i).1 (e i).2
      have hnj : ‖x j‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere] using hC_sph (e j).1 (e j).2
      -- Parallelogram law: ‖x i + x j‖² + ‖x i - x j‖² = 2 (‖x i‖² + ‖x j‖²) = 4.
      have hpara : ‖x i + x j‖ ^ 2 + ‖x i - x j‖ ^ 2 = 4 := by
        rw [norm_add_sq_real, norm_sub_sq_real, hni, hnj]; ring
      have hηsq : 16 * δ ≤ ‖x i - x j‖ ^ 2 := by
        have h1 : η ^ 2 ≤ ‖x i - x j‖ ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hη_pos) hdist 2
        have h2 : η ^ 2 = 16 * δ := by
          dsimp [η]; rw [mul_pow, Real.sq_sqrt (le_of_lt hδ0)]; ring
        linarith
      have hsq : ‖(1 / 2 : ℝ) • (x i + x j)‖ ^ 2 ≤ 1 - 4 * δ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
        linarith
      have hlt_sq : ‖(1 / 2 : ℝ) • (x i + x j)‖ ^ 2 < (1 - 2 * δ) ^ 2 := by nlinarith
      nlinarith [norm_nonneg ((1 / 2 : ℝ) • (x i + x j))]
    have hpar := lem_approx_parity_midpoint δ (le_of_lt hδ0) (UnitSphere n) S k C.card hC2
      x (fun i => hC_sph (e i).1 (e i).2) hmid hS hH
    have hlog : ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2) ≤
        Real.logb 2 (C.card : ℝ) := by
      calc ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2)
          = Real.logb 2 ((2 : ℝ) ^ (((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) -
              (3 * (n : ℝ) - 2))) := by
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
        _ ≤ Real.logb 2 (C.card : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hC_lower
    exact le_trans hlog hpar.2
  · -- If C.card ≤ 1, the RHS bound is ≤ 0 ≤ k.
    have hC_le1 : (C.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : C.card ≤ 1)
    have hpow_le1 :
        (2 : ℝ) ^ (((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2)) ≤ 1 :=
      le_trans hC_lower hC_le1
    have hle0 : ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2) ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hgt
      linarith
    exact le_trans hle0 (Nat.cast_nonneg k)

/-- Full Theorem 3.1(b). -/
theorem thm_four_way_mip_b (n : ℕ) (hn : 2 ≤ n) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 16)
    (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hS : InMipConvexWith k S) (hH : HausdorffLe S (UnitSphere n) δ) :
    max ((1 - binaryEntropy (4 * δ)) * (n : ℝ))
        (((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) - (3 * (n : ℝ) - 2)) ≤ (k : ℝ) :=
  max_le (step_binary_gilbert_varshamov n hn δ hδ0 hδ1 k S hS hH)
    (step_annular_volume_packing n hn δ hδ0 hδ1 k S hS hH)

/-! ### Part 5: Tightness Upper Bound (Tangent-Disk Union) & Sphere Non-Representability -/

/-- Uniform `+ O(n)` tightness upper bound for Theorem 3.1(b):
for every `n ≥ 2` and `δ ∈ (0, 1/4]`, the union of `F = O_n(δ^{-(n-1)/2})` tangent disks
around a maximal `√δ`-net of `S^{n-1}` lies in `MIP-CONVEX_{B=∞}` with
`k ≤ ((n - 1)/2) log₂(1/δ) + 5 n` binary integer variables and Hausdorff distance `≤ δ`. -/
theorem thm_four_way_mip_b_tightness :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      ∃ (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))),
        InMipConvexWith k S ∧
        HausdorffLe S (UnitSphere n) δ ∧
        (k : ℝ) ≤ ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) + c * (n : ℝ) := by
  refine ⟨5, by norm_num, ?_⟩
  intro n hn δ hδ0 hδ1
  let η : ℝ := Real.sqrt δ
  have hη_pos : 0 < η := Real.sqrt_pos.mpr hδ0
  have hη_le : η ≤ 1 / 2 := by
    have h12 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h12]
    exact Real.sqrt_le_sqrt hδ1
  rcases exists_maximal_separated_sphere n η hη_pos with ⟨P, hP_sph, hP_sep, hP_cov⟩
  -- P is nonempty since S^{n-1} is nonempty.
  have hP_ne : P.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he0 : e0 ∈ UnitSphere n := by
      simp [UnitSphere, e0]
    rcases hP_cov e0 he0 with ⟨u, huP, _⟩
    exact ⟨u, huP⟩
  -- Upper bound P.card via disjoint closed balls of radius η/3 inside the shell.
  let r : ℝ := η / 3
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hdisj : (P : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
      (fun u => Metric.closedBall u r) := by
    intro u hu v hv huv
    change Disjoint (Metric.closedBall u r) (Metric.closedBall v r)
    rw [Set.disjoint_left]
    intro z hzu hzv
    have h1 : dist z u ≤ r := Metric.mem_closedBall.mp hzu
    have h2 : dist z v ≤ r := Metric.mem_closedBall.mp hzv
    have htri : dist u v ≤ dist u z + dist z v := dist_triangle _ _ _
    rw [dist_comm u z] at htri
    have hsep := hP_sep u hu v hv huv
    dsimp [r] at h1 h2
    linarith
  have hsub_shell :
      (⋃ u ∈ P, Metric.closedBall u r) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + r) \
          Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 - r) := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨u, huP, hzu⟩
    have hu1 : ‖u‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere] using hP_sph u huP
    have hd : ‖z - u‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hzu
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right]
      have : ‖z‖ ≤ ‖z - u‖ + ‖u‖ := by simpa [sub_add_cancel] using norm_add_le (z - u) u
      linarith
    · simp only [Metric.mem_ball, dist_zero_right, not_lt]
      have : ‖u‖ ≤ ‖u - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (u - z) z
      rw [norm_sub_rev] at this
      linarith
  have hP_vol : (P.card : ℝ) * r ^ n ≤ (1 + r) ^ n - (1 - 2 * r) ^ n := by
    have hB_pos := (volume_unitL2Ball_pos_and_ne_top n).1
    have hB_fin := (volume_unitL2Ball_pos_and_ne_top n).2
    let V := MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
    have hLHS : MeasureTheory.volume (⋃ u ∈ P, Metric.closedBall u r) =
        ENNReal.ofReal ((P.card : ℝ) * r ^ n) * V := by
      rw [MeasureTheory.measure_biUnion_finset hdisj (fun _ _ => measurableSet_closedBall)]
      calc ∑ u ∈ P, MeasureTheory.volume (Metric.closedBall u r)
          = ∑ _u ∈ P, ENNReal.ofReal (r ^ n) * V :=
            Finset.sum_congr rfl fun u _ => volume_closedBall_eq_rpow_mul n u r hr_pos
        _ = (P.card : ENNReal) * (ENNReal.ofReal (r ^ n) * V) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((P.card : ℝ) * r ^ n) * V := by
            rw [← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hsub_inner : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 - 2 * r) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 - r) :=
      Metric.closedBall_subset_ball (by linarith)
    have hdiff_sub :
        (⋃ u ∈ P, Metric.closedBall u r) ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + r) \
            Metric.closedBall 0 (1 - 2 * r) :=
      hsub_shell.trans (Set.sdiff_subset_sdiff_right hsub_inner)
    have h1_2r_pos : 0 < 1 - 2 * r := by dsimp [r]; linarith
    have hmeas_shell :
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 + r) \
          Metric.closedBall 0 (1 - 2 * r)) =
        ENNReal.ofReal ((1 + r) ^ n - (1 - 2 * r) ^ n) * V := by
      rw [MeasureTheory.measure_sdiff (Metric.closedBall_subset_closedBall (by linarith))
        measurableSet_closedBall.nullMeasurableSet
        (ne_of_lt (isCompact_closedBall _ _).measure_lt_top),
        volume_closedBall_eq_rpow_mul n 0 (1 + r) (by linarith),
        volume_closedBall_eq_rpow_mul n 0 (1 - 2 * r) h1_2r_pos]
      change ENNReal.ofReal ((1 + r) ^ n) * V - ENNReal.ofReal ((1 - 2 * r) ^ n) * V = _
      rw [← ENNReal.sub_mul (fun _ _ => hB_fin),
        ← ENNReal.ofReal_sub ((1 + r) ^ n) (pow_nonneg (le_of_lt h1_2r_pos) n)]
    have hmono := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hdiff_sub
    rw [hLHS, hmeas_shell] at hmono
    have hle_ofReal : ENNReal.ofReal ((P.card : ℝ) * r ^ n) ≤
        ENNReal.ofReal ((1 + r) ^ n - (1 - 2 * r) ^ n) := by
      by_contra hlt
      push Not at hlt
      have hstrict : ENNReal.ofReal ((1 + r) ^ n - (1 - 2 * r) ^ n) * V <
          ENNReal.ofReal ((P.card : ℝ) * r ^ n) * V := by
        rw [mul_comm _ V, mul_comm _ V]
        exact ENNReal.mul_lt_mul_right (ne_of_gt hB_pos) hB_fin hlt
      exact not_lt_of_ge hmono hstrict
    have hrhs_nn : 0 ≤ (1 + r) ^ n - (1 - 2 * r) ^ n := by
      have : (1 - 2 * r) ^ n ≤ (1 + r) ^ n :=
        pow_le_pow_left₀ (le_of_lt h1_2r_pos) (by linarith) n
      linarith
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle_ofReal
  -- Elementary bound: (1 + r)^n - (1 - 2r)^n ≤ 3 r * n * 2^(n - 1).
  have hdiff_bound : (1 + r) ^ n - (1 - 2 * r) ^ n ≤ 3 * r * (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
    have h1_2r_nn : 0 ≤ 1 - 2 * r := by dsimp [r]; linarith
    have h1r_le2 : 1 + r ≤ 2 := by dsimp [r]; linarith
    have hgeom : (1 + r) ^ n - (1 - 2 * r) ^ n =
        ((1 + r) - (1 - 2 * r)) * ∑ j ∈ Finset.range n, (1 + r) ^ j * (1 - 2 * r) ^ (n - 1 - j) :=
      (geom_sum₂_mul (1 + r) (1 - 2 * r) n).symm.trans (mul_comm _ _)
    rw [hgeom]
    have hterm : ∀ j ∈ Finset.range n,
        (1 + r) ^ j * (1 - 2 * r) ^ (n - 1 - j) ≤ (2 : ℝ) ^ (n - 1) := by
      intro j hj
      have hj_le : j ≤ n - 1 := by
        have := Finset.mem_range.mp hj; omega
      calc (1 + r) ^ j * (1 - 2 * r) ^ (n - 1 - j)
          ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ (n - 1 - j) :=
            mul_le_mul (pow_le_pow_left₀ (by linarith) h1r_le2 j)
              (pow_le_pow_left₀ h1_2r_nn (by linarith) _)
              (pow_nonneg h1_2r_nn _) (pow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (j + (n - 1 - j)) := (pow_add 2 j (n - 1 - j)).symm
        _ = (2 : ℝ) ^ (n - 1) := by rw [Nat.add_sub_cancel' hj_le]
    have hsum_le : ∑ j ∈ Finset.range n, (1 + r) ^ j * (1 - 2 * r) ^ (n - 1 - j) ≤
        (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
      calc ∑ j ∈ Finset.range n, (1 + r) ^ j * (1 - 2 * r) ^ (n - 1 - j)
          ≤ ∑ _j ∈ Finset.range n, (2 : ℝ) ^ (n - 1) := Finset.sum_le_sum hterm
        _ = (n : ℝ) * (2 : ℝ) ^ (n - 1) := by simp
    have h3r : (1 + r) - (1 - 2 * r) = 3 * r := by ring
    rw [h3r]
    calc 3 * r * ∑ j ∈ Finset.range n, (1 + r) ^ j * (1 - 2 * r) ^ (n - 1 - j)
        ≤ 3 * r * ((n : ℝ) * (2 : ℝ) ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by linarith)
      _ = 3 * r * (n : ℝ) * (2 : ℝ) ^ (n - 1) := by ring
  -- Deduce P.card ≤ 2^(4n) * (1/δ)^((n-1)/2).
  have hP_card_le : (P.card : ℝ) ≤ (2 : ℝ) ^ (4 * n) * (1 / δ) ^ (((n : ℝ) - 1) / 2) := by
    have hcomb := le_trans hP_vol hdiff_bound
    have hr_split : r ^ n = r * r ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ']
    rw [hr_split] at hcomb
    have hr_n1_pos : 0 < r ^ (n - 1) := pow_pos hr_pos _
    have hcancel : (P.card : ℝ) * r ^ (n - 1) ≤ 3 * (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
      nlinarith
    have hdiv : (P.card : ℝ) ≤ 3 * (n : ℝ) * (2 : ℝ) ^ (n - 1) / r ^ (n - 1) :=
      (le_div_iff₀ hr_n1_pos).mpr hcancel
    have hr_pow : r ^ (n - 1) = η ^ (n - 1) / (3 : ℝ) ^ (n - 1) := by
      dsimp [r]; rw [div_pow]
    have hη_pow : (1 / η) ^ (n - 1) = (1 / δ) ^ (((n : ℝ) - 1) / 2) := by
      dsimp [η]
      rw [Real.sqrt_eq_rpow, one_div, ← Real.inv_rpow (le_of_lt hδ0),
        ← Real.rpow_natCast (δ⁻¹ ^ (1 / 2 : ℝ)) (n - 1), ← Real.rpow_mul (inv_nonneg.mpr (le_of_lt hδ0))]
      congr 1
      · rw [one_div]
      · rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
    have hrhs_eq : 3 * (n : ℝ) * (2 : ℝ) ^ (n - 1) / r ^ (n - 1) =
        (n : ℝ) * (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ n * (1 / δ) ^ (((n : ℝ) - 1) / 2) := by
      rw [← hη_pow, hr_pow, one_div, inv_pow]
      have h3n : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ']
      rw [h3n]
      have hη_ne : η ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hη_pos)
      have h3_ne : (3 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp
    rw [hrhs_eq] at hdiv
    have hcoeff_le : (n : ℝ) * (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ n ≤ (2 : ℝ) ^ (4 * n) := by
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
      have h2_le : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
      have h3_le : (3 : ℝ) ^ n ≤ (4 : ℝ) ^ n :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) n
      have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      calc (n : ℝ) * (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ n
          ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n * (4 : ℝ) ^ n := by
            refine mul_le_mul (mul_le_mul hn_le h2_le (by positivity) (by positivity))
              h3_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (4 * n) := by
            rw [h4_eq, ← pow_add, ← pow_add]; congr 1; omega
    exact le_trans hdiv (mul_le_mul_of_nonneg_right hcoeff_le
      (Real.rpow_nonneg (by positivity) _))
  -- Choose k = ⌈log₂(P.card)⌉ so P.card ≤ 2^k.
  let k : ℕ := Nat.ceil (Real.logb 2 (P.card : ℝ))
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_ne.card_pos
  have hP_le_2k : P.card ≤ 2 ^ k := by
    have hlog_le : Real.logb 2 (P.card : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have h1 : (P.card : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      calc (P.card : ℝ)
          = (2 : ℝ) ^ Real.logb 2 (P.card : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hP_pos).symm
        _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hk_bound : (k : ℝ) ≤ ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) + 5 * (n : ℝ) := by
    have hlog_nn : 0 ≤ Real.logb 2 (P.card : ℝ) := by
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast hP_ne.card_pos
    have hceil_lt : (k : ℝ) < Real.logb 2 (P.card : ℝ) + 1 := Nat.ceil_lt_add_one hlog_nn
    have hlog_le : Real.logb 2 (P.card : ℝ) ≤
        ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) + 4 * (n : ℝ) := by
      calc Real.logb 2 (P.card : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (4 * n) * (1 / δ) ^ (((n : ℝ) - 1) / 2)) :=
            Real.logb_le_logb_of_le (by norm_num) hP_pos hP_card_le
        _ = Real.logb 2 ((2 : ℝ) ^ (4 * n)) +
              Real.logb 2 ((1 / δ) ^ (((n : ℝ) - 1) / 2)) :=
            Real.logb_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
        _ = 4 * (n : ℝ) + ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
              Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
            push_cast; ring
        _ = ((n : ℝ) - 1) / 2 * Real.logb 2 (1 / δ) + 4 * (n : ℝ) := by ring
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  -- Construct S = ⋃_{u ∈ P} D_u where D_u = {x : ⟪u, x⟫ = 1 ∧ ‖x - u‖ ≤ √(2δ)}.
  let D : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun u => { x | inner ℝ u x = 1 ∧ ‖x - u‖ ≤ Real.sqrt (2 * δ) }
  have hD_conv : ∀ u, Convex ℝ (D u) := by
    intro u x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · rw [inner_add_right, inner_smul_right, inner_smul_right, hx.1, hy.1]; linarith
    · have hsub : a • x + b • y - u = a • (x - u) + b • (y - u) := by
        have hu : u = (a + b) • u := by rw [hab, one_smul]
        conv_lhs => rw [hu]
        rw [add_smul]; abel_nf; module
      rw [hsub]
      calc ‖a • (x - u) + b • (y - u)‖
          ≤ ‖a • (x - u)‖ + ‖b • (y - u)‖ := norm_add_le _ _
        _ = a * ‖x - u‖ + b * ‖y - u‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * Real.sqrt (2 * δ) + b * Real.sqrt (2 * δ) :=
            add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = Real.sqrt (2 * δ) := by rw [← add_mul, hab, one_mul]
  let S : Set (EuclideanSpace ℝ (Fin n)) := ⋃ u ∈ P, D u
  -- Embed P injectively into Fin k → Bool (hence {0, 1}^k ⊂ Fin k → ℤ).
  have hcard_le : Fintype.card P ≤ Fintype.card (Fin k → Bool) := by
    simpa [Fintype.card_coe] using hP_le_2k
  rcases Function.Embedding.nonempty_of_card_le hcard_le with ⟨emb⟩
  let vInt : P → (Fin k → ℤ) := fun u j => if emb u j then 1 else 0
  let vReal : P → (Fin k → ℝ) := fun u => intToReal (vInt u)
  -- Define Q = convexHull ℝ (⋃ u : P, D u.1 ×ˢ {vReal u}).
  let Q : Set (EuclideanSpace ℝ (Fin n) × (Fin k → ℝ)) :=
    convexHull ℝ (⋃ u : P, D u.1 ×ˢ {vReal u})
  have hS_mip : InMipConvexWith k S := by
    refine ⟨Q, convex_convexHull ℝ _, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, S, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨u, huP, hxD⟩
      refine ⟨vInt ⟨u, huP⟩, ?_⟩
      apply subset_convexHull ℝ
      refine Set.mem_iUnion.mpr ⟨⟨u, huP⟩, ⟨hxD, rfl⟩⟩
    · rintro ⟨y, hyQ⟩
      -- Express (x, intToReal y) as a finite convex combination of generators.
      dsimp only [Q] at hyQ
      rw [convexHull_eq] at hyQ
      rcases hyQ with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hcomb⟩
      -- Filter to strictly positive weights t_pos = {i ∈ t | 0 < w i}.
      let tpos := t.filter (fun i => 0 < w i)
      have htpos_sum : ∑ i ∈ tpos, w i = 1 := by
        rw [← hw_sum]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hnot
        simp only [Finset.mem_filter, hi, true_and, not_lt] at hnot
        exact le_antisymm hnot (hw_nn i hi)
      have htpos_ne : tpos.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at htpos_sum
        norm_num at htpos_sum
      -- Extract the generator u_i : P for each i ∈ t.
      have hgen : ∀ i ∈ t, ∃ u : P, (z i).1 ∈ D u.1 ∧ (z i).2 = vReal u := by
        intro i hi
        rcases Set.mem_iUnion.mp (hz_mem i hi) with ⟨u, hzu⟩
        exact ⟨u, hzu.1, hzu.2⟩
      choose u_of hu_D hu_v using hgen
      -- Show all i ∈ tpos share the SAME u₀ : P!
      rcases htpos_ne with ⟨i₀, hi₀⟩
      have hi₀_t : i₀ ∈ t := (Finset.mem_filter.mp hi₀).1
      let u₀ : P := u_of i₀ hi₀_t
      have hall_eq : ∀ i (hi : i ∈ tpos), u_of i (Finset.mem_filter.mp hi).1 = u₀ := by
        intro i hi
        apply emb.injective
        ext j
        -- Show y j ∈ {0, 1} and all active i agree with y j at coordinate j.
        have hy_ge0 : (0 : ℝ) ≤ (y j : ℝ) := by
          have h2 := congr_arg (fun p => p.2 j) hcomb
          simp only [Finset.centerMass, hw_sum, inv_one, one_smul, Prod.snd_sum,
            Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal] at h2
          rw [← h2]
          refine Finset.sum_nonneg fun a ha => mul_nonneg (hw_nn a ha) ?_
          rw [hu_v a ha]; simp only [vReal, intToReal, vInt]; split_ifs <;> norm_num
        have hy_le1 : (y j : ℝ) ≤ 1 := by
          have h2 := congr_arg (fun p => p.2 j) hcomb
          simp only [Finset.centerMass, hw_sum, inv_one, one_smul, Prod.snd_sum,
            Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal] at h2
          rw [← h2, ← hw_sum]
          refine Finset.sum_le_sum fun a ha => ?_
          rw [hu_v a ha]; simp only [vReal, intToReal, vInt]
          have hwa := hw_nn a ha
          split_ifs
          · simp
          · simp; linarith
        have hy_int : y j = 0 ∨ y j = 1 := by
          have h0 : (0 : ℤ) ≤ y j := by exact_mod_cast hy_ge0
          have h1 : y j ≤ 1 := by exact_mod_cast hy_le1
          omega
        have hsum_j : (y j : ℝ) = ∑ a ∈ t, w a * (z a).2 j := by
          have h2 := congr_arg (fun p => p.2 j) hcomb
          simpa only [Finset.centerMass, hw_sum, inv_one, one_smul, Prod.snd_sum,
            Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intToReal] using h2.symm
        rcases hy_int with hy0 | hy1
        · have h0 : ∑ a ∈ t, w a * (z a).2 j = 0 := by rw [← hsum_j, hy0]; norm_num
          have hnn : ∀ a ∈ t, 0 ≤ w a * (z a).2 j := fun a ha => by
            refine mul_nonneg (hw_nn a ha) ?_
            rw [hu_v a ha]; simp only [vReal, intToReal, vInt]; split_ifs <;> norm_num
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0
          have hi_0 := hall0 i (Finset.mem_filter.mp hi).1
          have hi₀_0 := hall0 i₀ hi₀_t
          have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
          have hwi₀ : 0 < w i₀ := (Finset.mem_filter.mp hi₀).2
          have hzi : (z i).2 j = 0 := (mul_eq_zero.mp hi_0).resolve_left (ne_of_gt hwi)
          have hzi₀ : (z i₀).2 j = 0 := (mul_eq_zero.mp hi₀_0).resolve_left (ne_of_gt hwi₀)
          rw [hu_v i (Finset.mem_filter.mp hi).1] at hzi
          rw [hu_v i₀ hi₀_t] at hzi₀
          simp only [vReal, intToReal, vInt] at hzi hzi₀
          have hb1 : emb (u_of i (Finset.mem_filter.mp hi).1) j = false := by
            cases h : emb (u_of i (Finset.mem_filter.mp hi).1) j <;> simp_all
          have hb2 : emb u₀ j = false := by
            dsimp only [u₀]
            cases h : emb (u_of i₀ hi₀_t) j <;> simp_all
          rw [hb1, hb2]
        · have h1 : ∑ a ∈ t, w a * (1 - (z a).2 j) = 0 := by
            have hrew : ∑ a ∈ t, w a * (1 - (z a).2 j) =
                (∑ a ∈ t, w a) - ∑ a ∈ t, w a * (z a).2 j := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => by ring
            rw [hrew, hw_sum, ← hsum_j, hy1]; norm_num
          have hnn : ∀ a ∈ t, 0 ≤ w a * (1 - (z a).2 j) := fun a ha => by
            refine mul_nonneg (hw_nn a ha) ?_
            rw [hu_v a ha]; simp only [vReal, intToReal, vInt]; split_ifs <;> norm_num
          have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h1
          have hi_0 := hall0 i (Finset.mem_filter.mp hi).1
          have hi₀_0 := hall0 i₀ hi₀_t
          have hwi : 0 < w i := (Finset.mem_filter.mp hi).2
          have hwi₀ : 0 < w i₀ := (Finset.mem_filter.mp hi₀).2
          have hzi : 1 - (z i).2 j = 0 := (mul_eq_zero.mp hi_0).resolve_left (ne_of_gt hwi)
          have hzi₀ : 1 - (z i₀).2 j = 0 := (mul_eq_zero.mp hi₀_0).resolve_left (ne_of_gt hwi₀)
          rw [hu_v i (Finset.mem_filter.mp hi).1] at hzi
          rw [hu_v i₀ hi₀_t] at hzi₀
          simp only [vReal, intToReal, vInt] at hzi hzi₀
          have hb1 : emb (u_of i (Finset.mem_filter.mp hi).1) j = true := by
            cases h : emb (u_of i (Finset.mem_filter.mp hi).1) j <;> simp_all
          have hb2 : emb u₀ j = true := by
            dsimp only [u₀]
            cases h : emb (u_of i₀ hi₀_t) j <;> simp_all
          rw [hb1, hb2]
      -- Hence x is a convex combination of points in D u₀.1, so x ∈ D u₀.1 ⊆ S.
      refine ⟨u₀.1, u₀.2, ?_⟩
      have hx_eq : x = tpos.centerMass w (fun i => (z i).1) := by
        have h1 := congr_arg Prod.fst hcomb
        simp only [Finset.centerMass, hw_sum, inv_one, one_smul, Prod.fst_sum,
          Prod.smul_fst, htpos_sum] at h1 ⊢
        rw [← h1]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hnot
        simp only [Finset.mem_filter, hi, true_and, not_lt] at hnot
        have hw0 : w i = 0 := le_antisymm hnot (hw_nn i hi)
        simp [hw0]
      rw [hx_eq]
      refine (hD_conv u₀.1).centerMass_mem ?_ (by rw [htpos_sum]; norm_num) ?_
      · intro i hi; exact le_of_lt (Finset.mem_filter.mp hi).2
      · intro i hi
        have hD := hu_D i (Finset.mem_filter.mp hi).1
        have heq := hall_eq i hi
        rwa [heq] at hD
  -- Check HausdorffLe S (UnitSphere n) δ.
  have hS_haus : HausdorffLe S (UnitSphere n) δ := by
    unfold HausdorffLe
    apply Metric.hausdorffEDist_le_of_infEDist
    · -- Every x ∈ S lies within δ of UnitSphere n.
      intro x hxS
      rcases Set.mem_iUnion₂.mp hxS with ⟨u, huP, hxD⟩
      have hu1 : ‖u‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere] using hP_sph u huP
      have horth : inner ℝ u (x - u) = 0 := by
        rw [inner_sub_right, hxD.1, real_inner_self_eq_norm_sq, hu1]; norm_num
      have hx_sq : ‖x‖ ^ 2 = 1 + ‖x - u‖ ^ 2 := by
        have hrew : x = u + (x - u) := by abel
        conv_lhs => rw [hrew]
        rw [norm_add_sq_real, hu1, horth]; ring
      have hdiff_sq : ‖x - u‖ ^ 2 ≤ 2 * δ := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hxD.2 2
        rwa [Real.sq_sqrt (by linarith)] at h1
      have hx_ge1 : 1 ≤ ‖x‖ := by nlinarith only [hx_sq, norm_nonneg (x - u), norm_nonneg x]
      have hx_le : ‖x‖ ≤ 1 + δ := by nlinarith only [hx_sq, hdiff_sq, hδ0, norm_nonneg x]
      let x' : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
      have hx'_sph : x' ∈ UnitSphere n := by
        simp only [UnitSphere, Metric.mem_sphere, dist_zero_right, x', norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith only [hx_ge1] : 0 ≤ ‖x‖)),
          inv_mul_cancel₀ (by linarith only [hx_ge1] : ‖x‖ ≠ 0)]
      have hdist : dist x x' ≤ δ := by
        rw [dist_eq_norm]
        have hrew : x - x' = (1 - ‖x‖⁻¹) • x := by simp [x', sub_smul]
        rw [hrew, norm_smul, Real.norm_of_nonneg (by
          have hinv : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx_ge1
          linarith only [hinv])]
        rw [sub_mul, one_mul, inv_mul_cancel₀ (by linarith only [hx_ge1] : ‖x‖ ≠ 0)]
        linarith only [hx_le]
      calc Metric.infEDist x (UnitSphere n)
          ≤ edist x x' := Metric.infEDist_le_edist_of_mem hx'_sph
        _ = ENNReal.ofReal (dist x x') := edist_dist x x'
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hdist
    · -- Every w ∈ UnitSphere n lies within δ of S.
      intro w hw
      have hw1 : ‖w‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere] using hw
      rcases hP_cov w hw with ⟨u, huP, hwu⟩
      have hu1 : ‖u‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere] using hP_sph u huP
      have hwu_sq : ‖w - u‖ ^ 2 < δ := by
        have h1 : ‖w - u‖ < η := by simpa [dist_eq_norm] using hwu
        have h2 : ‖w - u‖ ^ 2 < η ^ 2 := by nlinarith only [h1, norm_nonneg (w - u)]
        rwa [show η ^ 2 = δ from Real.sq_sqrt (le_of_lt hδ0)] at h2
      have hinner_gt : 1 - δ / 2 < inner ℝ u w := by
        have hsub : ‖w - u‖ ^ 2 = 2 - 2 * inner ℝ u w := by
          rw [norm_sub_sq_real, hw1, hu1, real_inner_comm]; ring
        linarith only [hwu_sq, hsub]
      have hinner_pos : 0 < inner ℝ u w := by linarith only [hinner_gt, hδ1]
      let x : EuclideanSpace ℝ (Fin n) := (inner ℝ u w)⁻¹ • w
      have hx_in_D : x ∈ D u := by
        refine ⟨?_, ?_⟩
        · simp only [x, inner_smul_right, inv_mul_cancel₀ (ne_of_gt hinner_pos)]
        · have hx_norm : ‖x‖ = (inner ℝ u w)⁻¹ := by
            simp only [x, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hinner_pos)),
              hw1, mul_one]
          have horth : inner ℝ u (x - u) = 0 := by
            rw [inner_sub_right, show inner ℝ u x = 1 by
              simp [x, inner_smul_right, inv_mul_cancel₀ (ne_of_gt hinner_pos)],
              real_inner_self_eq_norm_sq, hu1]; norm_num
          have hx_sq : ‖x - u‖ ^ 2 = ‖x‖ ^ 2 - 1 := by
            have hrew : x = u + (x - u) := by abel
            have h1 : ‖x‖ ^ 2 = 1 + ‖x - u‖ ^ 2 := by
              conv_lhs => rw [hrew]
              rw [norm_add_sq_real, hu1, horth]; ring
            linarith only [h1]
          have hsq_le : ‖x - u‖ ^ 2 ≤ 2 * δ := by
            rw [hx_sq, hx_norm, inv_pow]
            have hden_ge : (1 - δ / 2) ^ 2 ≤ (inner ℝ u w) ^ 2 := by nlinarith only [hinner_gt, hδ0, hδ1]
            have hpos_sq : 0 < (1 - δ / 2) ^ 2 := by nlinarith only [hδ0, hδ1]
            have h1 : ((inner ℝ u w) ^ 2)⁻¹ ≤ ((1 - δ / 2) ^ 2)⁻¹ :=
              inv_anti₀ hpos_sq hden_ge
            have hpoly : (1 + 2 * δ) * (1 - δ / 2) ^ 2 - 1 = δ * (1 - 7 / 4 * δ + δ ^ 2 / 2) := by
              ring
            have h2 : 1 ≤ (1 + 2 * δ) * (1 - δ / 2) ^ 2 := by
              have hfac : 0 ≤ 1 - 7 / 4 * δ + δ ^ 2 / 2 := by nlinarith only [hδ0, hδ1]
              nlinarith only [hpoly, hfac, hδ0]
            have h3 : ((1 - δ / 2) ^ 2)⁻¹ ≤ 1 + 2 * δ := by
              rw [inv_le_iff_one_le_mul₀ hpos_sq]
              linarith only [h2]
            linarith only [h1, h3]
          exact Real.le_sqrt_of_sq_le hsq_le
      have hx_in_S : x ∈ S := Set.mem_iUnion₂.mpr ⟨u, huP, hx_in_D⟩
      have hdist : dist w x ≤ δ := by
        rw [dist_eq_norm]
        have hrew : w - x = (1 - (inner ℝ u w)⁻¹) • w := by simp [x, sub_smul]
        have hinner_le1 : inner ℝ u w ≤ 1 := by
          have hcs := abs_real_inner_le_norm u w
          rw [hu1, hw1, mul_one] at hcs
          exact (abs_le.mp hcs).2
        have hinv_ge1 : 1 ≤ (inner ℝ u w)⁻¹ := (one_le_inv₀ hinner_pos).mpr hinner_le1
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hinv_ge1]), hw1, mul_one]
        have hsub : -((1 : ℝ) - (inner ℝ u w)⁻¹) = (1 - inner ℝ u w) / inner ℝ u w := by
          field_simp [ne_of_gt hinner_pos]; ring
        rw [hsub, div_le_iff₀ hinner_pos]
        nlinarith only [hinner_gt, hδ0, hδ1]
      calc Metric.infEDist w S
          ≤ edist w x := Metric.infEDist_le_edist_of_mem hx_in_S
        _ = ENNReal.ofReal (dist w x) := edist_dist w x
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hdist
  exact ⟨k, S, hS_mip, hS_haus, hk_bound⟩

/-- Exact sphere is not in `MIP-CONVEX_{B=∞}` for `n ≥ 2`. -/
theorem cor_sphere_not_mip_convex (n : ℕ) (hn : 2 ≤ n) :
    ¬ InMipConvex (UnitSphere n) := by
  rintro ⟨k, hk⟩
  -- Choose δ ∈ (0, 1/16) small enough that ((n-1)/2) log₂(1/δ) - (3n - 2) > k.
  let E : ℝ := (2 * ((k : ℝ) + 3 * (n : ℝ) - 2)) / ((n : ℝ) - 1) + 5
  let δ : ℝ := (2 : ℝ) ^ (-E)
  have hE_ge5 : 5 ≤ E := by
    dsimp [E]
    have hnum : 0 ≤ 2 * ((k : ℝ) + 3 * (n : ℝ) - 2) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith [div_nonneg hnum (le_of_lt hden)]
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by norm_num) _
  have hδ1 : δ < 1 / 16 := by
    have h1 : δ ≤ (2 : ℝ) ^ (-5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-5 : ℝ) = 1 / 32 := by
      rw [Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num]
      norm_num
    calc δ ≤ (2 : ℝ) ^ (-5 : ℝ) := h1
      _ = 1 / 32 := h2
      _ < 1 / 16 := by norm_num
  have hH : HausdorffLe (UnitSphere n) (UnitSphere n) δ := by
    unfold HausdorffLe
    rw [Metric.hausdorffEDist_self]
    exact bot_le
  have hbound := step_annular_volume_packing n hn δ hδ0 hδ1 k (UnitSphere n) hk hH
  have hlog : Real.logb 2 (1 / δ) = E := by
    have h1 : 1 / δ = (2 : ℝ) ^ E := by
      dsimp [δ]
      rw [one_div, Real.rpow_neg (by norm_num), inv_inv]
    rw [h1, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [hlog] at hbound
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have heval : ((n : ℝ) - 1) / 2 * E - (3 * (n : ℝ) - 2) =
      (k : ℝ) + 5 * ((n : ℝ) - 1) / 2 := by
    dsimp [E]
    field_simp [ne_of_gt hn1]
    ring
  linarith

end ConicMIP.Proofs
