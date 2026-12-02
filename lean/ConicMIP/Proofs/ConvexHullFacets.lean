-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ConicMIP.Defs.DirectMipLP
public import ConicMIP.Defs.Geometry

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Section 5 Remark: Unboundedly Many Facets for Outer Convex Hulls at Fixed `f`

Proves `rem_conv_miplp_unbounded_facets`: with fixed inequality count `f = 8`
(and `k = 2` integer variables, `s_cont = 0`), the integer hull
`conv(⋃_y Q_y)` of the golden-ratio lattice triangle
`{(u, v) ∈ ℤ² : 1 ≤ u ≤ F_{2M+4}, φ u ≤ v ≤ 2 F_{2M+4}}`
is a compact convex body with strictly more than `M` facets (the `M + 1` consecutive
Fibonacci convergent segments `[P_j, P_{j+1}]`, by Cassini's identity).
-/

noncomputable section

namespace ConicMIP.Proofs

open ConicMIP

private def phi : ℝ := (1 + Real.sqrt 5) / 2

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma phi_pos : 0 < phi := by
  unfold phi
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

private lemma phi_lt_two : phi < 2 := by
  unfold phi
  have h : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Binet-style discrepancy: `F_{n+1} - φ F_n = (-1/φ)^n`. -/
private lemma fib_phi_diff (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) - phi * (Nat.fib n : ℝ) = (-(1 / phi)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two, Nat.cast_add, pow_succ]
    have h1 : 1 - phi = -(1 / phi) := by
      have hp : phi ≠ 0 := ne_of_gt phi_pos
      field_simp [hp]
      linarith [phi_sq]
    calc (Nat.fib n : ℝ) + (Nat.fib (n + 1) : ℝ) - phi * (Nat.fib (n + 1) : ℝ)
        = (1 - phi) * (Nat.fib (n + 1) : ℝ) + (Nat.fib n : ℝ) := by ring
      _ = (-(1 / phi)) * ((Nat.fib (n + 1) : ℝ) - phi * (Nat.fib n : ℝ)) := by
          rw [h1]; field_simp [ne_of_gt phi_pos]; ring
      _ = (-(1 / phi)) ^ n * (-(1 / phi)) := by rw [ih]; ring

/-- Cassini's identity in `ℤ`: `F_{n+1}² - F_{n+2} F_n = (-1)^n`. -/
private lemma fib_cassini (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hfib : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
      exact_mod_cast Nat.fib_add_two
    have hfib2 : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two
    rw [hfib]
    rw [pow_succ (-1 : ℤ) n]
    have hmul : (Nat.fib (n + 2) : ℤ) * ((Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ)) =
        (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) := by
      congr 1; linarith
    have hid : (Nat.fib (n + 2) : ℤ) ^ 2 -
        ((Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ)) * (Nat.fib (n + 1) : ℤ) =
        (Nat.fib (n + 2) : ℤ) * ((Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ)) -
        (Nat.fib (n + 1) : ℤ) ^ 2 := by ring
    rw [hid, hmul]
    linarith

private lemma fib_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Nat.fib n := by
  cases n with
  | zero => omega
  | succ k => exact Nat.fib_pos.mpr (Nat.succ_pos k)

private lemma fib_even_above (j : ℕ) :
    phi * (Nat.fib (2 * j + 2) : ℝ) < (Nat.fib (2 * j + 3) : ℝ) := by
  have h := fib_phi_diff (2 * j + 2)
  have hpos : (0 : ℝ) < (-(1 / phi)) ^ (2 * j + 2) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul, neg_sq]
    exact pow_pos (sq_pos_of_pos (one_div_pos.mpr phi_pos)) (j + 1)
  linarith

private lemma fib_odd_below (j : ℕ) :
    (Nat.fib (2 * j + 4) : ℝ) < phi * (Nat.fib (2 * j + 3) : ℝ) := by
  have h := fib_phi_diff (2 * j + 3)
  have hneg : (-(1 / phi)) ^ (2 * j + 3) < 0 := by
    rw [pow_succ, show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul, neg_sq]
    have h1 : 0 < ((1 / phi) ^ 2) ^ (j + 1) := pow_pos (sq_pos_of_pos (one_div_pos.mpr phi_pos)) _
    have h2 : -(1 / phi) < 0 := neg_neg_of_pos (one_div_pos.mpr phi_pos)
    nlinarith
  linarith

private lemma fib_slope_strictMono :
    StrictMono (fun j : ℕ => (Nat.fib (2 * j + 4) : ℝ) / (Nat.fib (2 * j + 3) : ℝ)) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have hd1 : (0 : ℝ) < Nat.fib (2 * j + 3) := Nat.cast_pos.mpr (fib_pos_of_pos (by omega))
  have hd2 : (0 : ℝ) < Nat.fib (2 * (j + 1) + 3) := Nat.cast_pos.mpr (fib_pos_of_pos (by omega))
  rw [div_lt_div_iff₀ hd1 hd2]
  have hcas : (Nat.fib (2 * j + 4) : ℤ) ^ 2 -
      (Nat.fib (2 * j + 5) : ℤ) * (Nat.fib (2 * j + 3) : ℤ) = -1 := by
    have h := fib_cassini (2 * j + 3)
    have hodd : (-1 : ℤ) ^ (2 * j + 3) = -1 := by
      rw [pow_succ, show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]; norm_num
    simpa [hodd] using h
  have hfib6 : (Nat.fib (2 * (j + 1) + 4) : ℤ) =
      (Nat.fib (2 * j + 4) : ℤ) + (Nat.fib (2 * j + 5) : ℤ) := by
    have : 2 * (j + 1) + 4 = (2 * j + 4) + 2 := by omega
    rw [this]; exact_mod_cast Nat.fib_add_two
  have hfib5 : (Nat.fib (2 * (j + 1) + 3) : ℤ) = (Nat.fib (2 * j + 5) : ℤ) := by
    congr 1
  have hpos_int : (Nat.fib (2 * j + 4) : ℤ) * (Nat.fib (2 * (j + 1) + 3) : ℤ) <
      (Nat.fib (2 * (j + 1) + 4) : ℤ) * (Nat.fib (2 * j + 3) : ℤ) := by
    rw [hfib5, hfib6]
    have hfib5_add : (Nat.fib (2 * j + 5) : ℤ) = (Nat.fib (2 * j + 3) : ℤ) + (Nat.fib (2 * j + 4) : ℤ) := by
      have := Nat.fib_add_two (n := 2 * j + 3)
      exact_mod_cast this
    have hLHS : (Nat.fib (2 * j + 4) : ℤ) * (Nat.fib (2 * j + 5) : ℤ) =
        (Nat.fib (2 * j + 4) : ℤ) * (Nat.fib (2 * j + 3) : ℤ) + (Nat.fib (2 * j + 4) : ℤ) ^ 2 := by
      rw [hfib5_add]; ring
    have hRHS : ((Nat.fib (2 * j + 4) : ℤ) + (Nat.fib (2 * j + 5) : ℤ)) * (Nat.fib (2 * j + 3) : ℤ) =
        (Nat.fib (2 * j + 4) : ℤ) * (Nat.fib (2 * j + 3) : ℤ) +
        (Nat.fib (2 * j + 5) : ℤ) * (Nat.fib (2 * j + 3) : ℤ) := by ring
    linarith
  exact_mod_cast hpos_int

/-- Two facets of a compact body with nonempty interior that are equal as sets have equal outer unit normals. -/
lemma facet_normal_unique {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hComp : IsCompact K) (hInt : (interior K).Nonempty)
    {ν₁ ν₂ : EuclideanSpace ℝ (Fin 2)} (hν₁ : ‖ν₁‖ = 1) (hν₂ : ‖ν₂‖ = 1)
    (hF : exposedFace K ν₁ = exposedFace K ν₂)
    (hball : ∃ x₀ ∈ exposedFace K ν₁, ∃ r > 0, ∀ d : EuclideanSpace ℝ (Fin 2),
      inner ℝ ν₁ d = 0 → ‖d‖ < r → x₀ + d ∈ exposedFace K ν₁) :
    ν₁ = ν₂ := by
  rcases hball with ⟨x₀, hx₀, r, hr, hrad⟩
  have hx₀₂ : x₀ ∈ exposedFace K ν₂ := hF ▸ hx₀
  have horth : ∀ d : EuclideanSpace ℝ (Fin 2), inner ℝ ν₁ d = 0 → inner ℝ ν₂ d = 0 := by
    intro d hd
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
      let t : ℝ := r / (2 * ‖d‖)
      have ht : 0 < t := div_pos hr (by positivity)
      have htd_norm : ‖t • d‖ < r := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
        have : r / (2 * ‖d‖) * ‖d‖ = r / 2 := by field_simp [ne_of_gt hdn]
        linarith
      have htd_orth : inner ℝ ν₁ (t • d) = 0 := by rw [inner_smul_right, hd, mul_zero]
      have hmem₂ : x₀ + t • d ∈ exposedFace K ν₂ := hF ▸ hrad (t • d) htd_orth htd_norm
      have h1 : inner ℝ ν₂ (x₀ + t • d) = supportFun K ν₂ := hmem₂.2
      have h2 : inner ℝ ν₂ x₀ = supportFun K ν₂ := hx₀₂.2
      rw [inner_add_right, inner_smul_right, h2] at h1
      have : t * inner ℝ ν₂ d = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt ht)
  let c : ℝ := inner ℝ ν₁ ν₂
  let d : EuclideanSpace ℝ (Fin 2) := ν₂ - c • ν₁
  have hd : inner ℝ ν₁ d = 0 := by
    simp only [d, c, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν₁, one_pow,
      mul_one, sub_self]
  have hd2 := horth d hd
  simp only [d, c, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν₂, one_pow] at hd2
  have hcomm : inner ℝ ν₂ ν₁ = inner ℝ ν₁ ν₂ := real_inner_comm ν₁ ν₂
  have hc_sq : c ^ 2 = 1 := by
    simp only [c]; rw [hcomm] at hd2; nlinarith
  have hdiff_sq : ‖ν₂ - c • ν₁‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hν₁, hν₂, real_inner_smul_right, hcomm]
    change 1 ^ 2 - 2 * (c * c) + (|c| * 1) ^ 2 = 0
    nlinarith [sq_abs c, hc_sq]
  have hν₂_eq : ν₂ = c • ν₁ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  have hc_pm : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linarith
    · right; linarith
  rcases hc_pm with hc1 | hcm1
  · rw [hc1, one_smul] at hν₂_eq; exact hν₂_eq.symm
  · rw [hcm1] at hν₂_eq
    exfalso
    rcases hInt with ⟨z, hz⟩
    rcases Metric.isOpen_iff.mp isOpen_interior z hz with ⟨ρ, hρ, hB⟩
    have hmem_plus : z + (ρ / 2) • ν₁ ∈ K := interior_subset (hB (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (le_of_lt (half_pos hρ)), hν₁, mul_one]; linarith))
    have hmem_minus : z + (-(ρ / 2)) • ν₁ ∈ K := interior_subset (hB (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (half_pos hρ), hν₁, mul_one]; linarith))
    have hbdd1 : BddAbove ((fun x => inner ℝ ν₁ x) '' K) :=
      (hComp.image (continuous_const.inner continuous_id)).bddAbove
    have hbdd2 : BddAbove ((fun x => inner ℝ ν₂ x) '' K) :=
      (hComp.image (continuous_const.inner continuous_id)).bddAbove
    have hle1 : inner ℝ ν₁ (z + (ρ / 2) • ν₁) ≤ inner ℝ ν₁ x₀ := by
      rw [hx₀.2]; exact le_csSup hbdd1 ⟨_, hmem_plus, rfl⟩
    have hle2 : inner ℝ ν₂ (z + (-(ρ / 2)) • ν₁) ≤ inner ℝ ν₂ x₀ := by
      rw [hx₀₂.2]; exact le_csSup hbdd2 ⟨_, hmem_minus, rfl⟩
    rw [hν₂_eq, neg_one_smul, inner_neg_left, inner_neg_left] at hle2
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hν₁, one_pow, mul_one] at hle1 hle2
    linarith

/-- Concrete `f = 8, k = 2, s_cont = 0` system whose direct set is the finite lattice set
`{(u, v) ∈ ℤ² : 1 ≤ u ≤ U, φ u ≤ v ≤ 2 U}`. -/
private def fibHullRepr (U : ℕ) : DirectMipLPRepr 2 8 2 0 where
  A := Matrix.of
    ![ ![1, 0], ![-1, 0], ![0, 1], ![0, -1],
       ![-1, 0], ![1, 0], ![phi, -1], ![0, 1] ]
  C := Matrix.of
    ![ ![-1, 0], ![1, 0], ![0, -1], ![0, 1],
       ![0, 0], ![0, 0], ![0, 0], ![0, 0] ]
  E := Matrix.of fun _ j => j.elim0
  b := ![0, 0, 0, 0, -1, (U : ℝ), 0, 2 * (U : ℝ)]

private lemma mem_fibHullRepr_set (U : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ (fibHullRepr U).set ↔
      ∃ (u v : ℤ), x 0 = (u : ℝ) ∧ x 1 = (v : ℝ) ∧
        (1 : ℝ) ≤ x 0 ∧ x 0 ≤ (U : ℝ) ∧ phi * x 0 ≤ x 1 ∧ x 1 ≤ 2 * (U : ℝ) := by
  simp only [DirectMipLPRepr.set, DirectMipLPRepr.fiber, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨_, hy⟩⟩
    have h0 := hy 0; have h1 := hy 1; have h2 := hy 2; have h3 := hy 3
    have h4 := hy 4; have h5 := hy 5; have h6 := hy 6; have h7 := hy 7
    simp [fibHullRepr, Fin.sum_univ_two] at h0 h1 h2 h3 h4 h5 h6 h7
    refine ⟨y 0, y 1, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨u, v, hx0, hx1, h1, h2, h3, h4⟩
    refine ⟨![u, v], Fin.elim0, fun i => ?_⟩
    fin_cases i <;> simp [fibHullRepr, Fin.sum_univ_two] <;> linarith

private lemma fibHull_interior_nonempty {U : ℕ} (hU : 3 ≤ U) :
    (interior (convexHull ℝ (fibHullRepr U).set)).Nonempty := by
  let K := convexHull ℝ (fibHullRepr U).set
  have hconv : Convex ℝ K := convex_convexHull ℝ _
  have hU_r : (3 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
  have hp1 : WithLp.toLp 2 ![(1 : ℝ), 2] ∈ K := subset_convexHull ℝ _ <|
    (mem_fibHullRepr_set U _).mpr ⟨1, 2, by simp, by simp, by simp,
      by simp; linarith, by simp; linarith [phi_lt_two], by simp; linarith⟩
  have hp2 : WithLp.toLp 2 ![(1 : ℝ), 2 * (U : ℝ)] ∈ K := subset_convexHull ℝ _ <|
    (mem_fibHullRepr_set U _).mpr ⟨1, 2 * (U : ℤ), by simp, by simp, by simp,
      by simp; linarith, by simp; nlinarith [phi_lt_two], by simp⟩
  have hp3 : WithLp.toLp 2 ![(U : ℝ), 2 * (U : ℝ)] ∈ K := subset_convexHull ℝ _ <|
    (mem_fibHullRepr_set U _).mpr ⟨(U : ℤ), 2 * (U : ℤ), by simp, by simp,
      by simp; linarith, by simp, by simp; nlinarith [phi_lt_two], by simp⟩
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 5]
  refine ⟨p₀, mem_interior.mpr ⟨Metric.ball p₀ (1 / 4), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx
  have hball : ‖x - p₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have h0 : |x 0 - 3 / 2| < 1 / 4 := by
    have := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p₀) 0) hball
    simpa [p₀] using this
  have h1 : |x 1 - 5| < 1 / 4 := by
    have := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p₀) 1) hball
    simpa [p₀] using this
  have hx0_lo : 5 / 4 < x 0 := by linarith [(abs_lt.mp h0).1]
  have hx0_hi : x 0 < 7 / 4 := by linarith [(abs_lt.mp h0).2]
  have hx1_lo : 19 / 4 < x 1 := by linarith [(abs_lt.mp h1).1]
  have hx1_hi : x 1 < 21 / 4 := by linarith [(abs_lt.mp h1).2]
  have hU1 : (0 : ℝ) < (U : ℝ) - 1 := by linarith
  let c₃ : ℝ := (x 0 - 1) / ((U : ℝ) - 1)
  let c₁ : ℝ := (2 * (U : ℝ) - x 1) / (2 * (U : ℝ) - 2)
  let c₂ : ℝ := 1 - c₁ - c₃
  have hc₃_nn : 0 ≤ c₃ := div_nonneg (by linarith) (le_of_lt hU1)
  have hc₁_nn : 0 ≤ c₁ := div_nonneg (by linarith) (by linarith)
  have hc₂_nn : 0 ≤ c₂ := by
    simp only [c₂, c₁, c₃]
    have h2U : (0 : ℝ) < 2 * (U : ℝ) - 2 := by linarith
    have hsum : (2 * (U : ℝ) - x 1) / (2 * (U : ℝ) - 2) + (x 0 - 1) / ((U : ℝ) - 1) =
        (2 * (U : ℝ) - x 1 + 2 * (x 0 - 1)) / (2 * (U : ℝ) - 2) := by
      field_simp [ne_of_gt hU1, ne_of_gt h2U]
    rw [sub_sub, hsum, sub_nonneg, div_le_one h2U]; linarith
  have hcomb : x = c₁ • WithLp.toLp 2 ![(1 : ℝ), 2] +
      c₂ • WithLp.toLp 2 ![(1 : ℝ), 2 * (U : ℝ)] +
      c₃ • WithLp.toLp 2 ![(U : ℝ), 2 * (U : ℝ)] := by
    ext i; fin_cases i
    · change x 0 = c₁ * 1 + c₂ * 1 + c₃ * (U : ℝ)
      simp only [c₂, c₁, c₃]
      have h2U : 2 * (U : ℝ) - 2 ≠ 0 := by linarith
      field_simp [ne_of_gt hU1, h2U]; ring
    · change x 1 = c₁ * 2 + c₂ * (2 * (U : ℝ)) + c₃ * (2 * (U : ℝ))
      simp only [c₂, c₁, c₃]
      have h2U : 2 * (U : ℝ) - 2 ≠ 0 := by linarith
      field_simp [ne_of_gt hU1, h2U]; ring
  rw [hcomb]
  have h12 : c₁ + c₂ = 1 - c₃ := by simp only [c₂]; ring
  have h1c₃_pos : 0 < 1 - c₃ := by
    have : c₃ < 1 := (div_lt_one hU1).mpr (by linarith); linarith
  have hmid : (c₁ / (1 - c₃)) • WithLp.toLp 2 ![(1 : ℝ), 2] +
      (c₂ / (1 - c₃)) • WithLp.toLp 2 ![(1 : ℝ), 2 * (U : ℝ)] ∈ K :=
    hconv hp1 hp2 (div_nonneg hc₁_nn (le_of_lt h1c₃_pos))
      (div_nonneg hc₂_nn (le_of_lt h1c₃_pos))
      (by rw [← add_div, h12, div_self (ne_of_gt h1c₃_pos)])
  have htot := hconv hmid hp3 (le_of_lt h1c₃_pos) hc₃_nn (by ring)
  have heq : (1 - c₃) • ((c₁ / (1 - c₃)) • WithLp.toLp 2 ![(1 : ℝ), 2] +
      (c₂ / (1 - c₃)) • WithLp.toLp 2 ![(1 : ℝ), 2 * (U : ℝ)]) +
      c₃ • WithLp.toLp 2 ![(U : ℝ), 2 * (U : ℝ)] =
      c₁ • WithLp.toLp 2 ![(1 : ℝ), 2] +
      c₂ • WithLp.toLp 2 ![(1 : ℝ), 2 * (U : ℝ)] +
      c₃ • WithLp.toLp 2 ![(U : ℝ), 2 * (U : ℝ)] := by
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt h1c₃_pos),
      mul_div_cancel₀ _ (ne_of_gt h1c₃_pos)]
  rwa [heq] at htot

theorem rem_conv_miplp_unbounded_facets_proved :
    ∃ f : ℕ, 1 ≤ f ∧ ∀ M : ℕ,
      ∃ (k s_cont : ℕ) (R : DirectMipLPRepr 2 f k s_cont),
        R.set.Finite ∧
        CompactConvexBody (convexHull ℝ R.set) ∧
        (∃ ν : Fin (M + 1) → EuclideanSpace ℝ (Fin 2),
          Function.Injective ν ∧ (∀ j, ‖ν j‖ = 1) ∧
          ∀ j, IsFacet (convexHull ℝ R.set) (exposedFace (convexHull ℝ R.set) (ν j))) ∧
        ¬ IsPolytopeWithAtMostFacets (convexHull ℝ R.set) M := by
  refine ⟨8, by norm_num, fun M => ?_⟩
  let U : ℕ := Nat.fib (2 * M + 4)
  have hU_ge3 : 3 ≤ U := by
    have h4 : Nat.fib 4 = 3 := by decide
    have hle : Nat.fib 4 ≤ Nat.fib (2 * M + 4) := Nat.fib_mono (by omega)
    omega
  let R := fibHullRepr U
  let K : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ R.set
  have hInt : (interior K).Nonempty := fibHull_interior_nonempty hU_ge3
  have hfin : R.set.Finite := by
    let B : Finset (ℤ × ℤ) :=
      Finset.Icc (1 : ℤ) (U : ℤ) ×ˢ Finset.Icc (0 : ℤ) (2 * (U : ℤ))
    refine (B.finite_toSet.image (fun p : ℤ × ℤ =>
      WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)])).subset ?_
    intro x hx
    rw [mem_fibHullRepr_set] at hx
    rcases hx with ⟨u, v, hx0, hx1, h1, h2, h3, h4⟩
    refine ⟨(u, v), ?_, ?_⟩
    · simp only [Finset.mem_coe, B, Finset.mem_product, Finset.mem_Icc]
      have hu1 : (1 : ℤ) ≤ u := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (u : ℝ))
      have hu2 : u ≤ (U : ℤ) := by exact_mod_cast (by linarith : (u : ℝ) ≤ (U : ℝ))
      have hv1 : (0 : ℤ) ≤ v := by
        have : (0 : ℝ) ≤ (v : ℝ) := by nlinarith [phi_pos]
        exact_mod_cast this
      have hv2 : v ≤ 2 * (U : ℤ) := by
        have : (v : ℝ) ≤ ((2 * (U : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    · ext i; fin_cases i <;> simp [hx0, hx1]
  have hComp : IsCompact K := hfin.isCompact_convexHull ℝ
  have hBody : CompactConvexBody K := ⟨hComp, convex_convexHull ℝ R.set, hInt⟩
  let normJ (j : Fin (M + 1)) : ℝ :=
    Real.sqrt ((Nat.fib (2 * j.val + 4) : ℝ) ^ 2 + (Nat.fib (2 * j.val + 3) : ℝ) ^ 2)
  have hnormJ_pos : ∀ j : Fin (M + 1), 0 < normJ j := fun j =>
    Real.sqrt_pos.mpr (by
      have h3 : (0 : ℝ) < Nat.fib (2 * j.val + 3) := Nat.cast_pos.mpr (fib_pos_of_pos (by omega))
      positivity)
  let ν : Fin (M + 1) → EuclideanSpace ℝ (Fin 2) := fun j =>
    WithLp.toLp 2 ![(Nat.fib (2 * j.val + 4) : ℝ) / normJ j,
                    -(Nat.fib (2 * j.val + 3) : ℝ) / normJ j]
  have hν_unit : ∀ j : Fin (M + 1), ‖ν j‖ = 1 := by
    intro j
    rw [EuclideanSpace.norm_eq]
    simp only [ν, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hpos := hnormJ_pos j
    have hsq : normJ j ^ 2 = (Nat.fib (2 * j.val + 4) : ℝ) ^ 2 + (Nat.fib (2 * j.val + 3) : ℝ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [div_pow, div_pow, neg_sq, ← add_div, ← hsq, div_self (ne_of_gt (sq_pos_of_pos hpos)),
      Real.sqrt_one]
  have hν_inj : Function.Injective ν := by
    intro j₁ j₂ heq
    have h0 : (ν j₁) 0 = (ν j₂) 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) heq
    have h1 : (ν j₁) 1 = (ν j₂) 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) heq
    simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hd1 : (Nat.fib (2 * j₁.val + 3) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (fib_pos_of_pos (by omega)))
    have hd2 : (Nat.fib (2 * j₂.val + 3) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (fib_pos_of_pos (by omega)))
    have hn1 : normJ j₁ ≠ 0 := ne_of_gt (hnormJ_pos j₁)
    have hn2 : normJ j₂ ≠ 0 := ne_of_gt (hnormJ_pos j₂)
    have hratio : (Nat.fib (2 * j₁.val + 4) : ℝ) / (Nat.fib (2 * j₁.val + 3) : ℝ) =
        (Nat.fib (2 * j₂.val + 4) : ℝ) / (Nat.fib (2 * j₂.val + 3) : ℝ) := by
      have hdiv : ((Nat.fib (2 * j₁.val + 4) : ℝ) / normJ j₁) /
          (-(Nat.fib (2 * j₁.val + 3) : ℝ) / normJ j₁) =
          ((Nat.fib (2 * j₂.val + 4) : ℝ) / normJ j₂) /
          (-(Nat.fib (2 * j₂.val + 3) : ℝ) / normJ j₂) := by rw [h0, h1]
      field_simp [hd1, hd2, hn1, hn2] at hdiv ⊢
      linarith
    exact Fin.ext (fib_slope_strictMono.injective hratio)
  have hIsFacet : ∀ j : Fin (M + 1), IsFacet K (exposedFace K (ν j)) := by
    intro j
    let Pj : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(Nat.fib (2 * j.val + 2) : ℝ), (Nat.fib (2 * j.val + 3) : ℝ)]
    let Pj1 : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![(Nat.fib (2 * j.val + 4) : ℝ), (Nat.fib (2 * j.val + 5) : ℝ)]
    have hfib_le_2U : ∀ t : ℕ, t ≤ 2 * M + 5 → Nat.fib t ≤ 2 * U := by
      intro t ht
      have hle1 : Nat.fib t ≤ Nat.fib (2 * M + 5) := Nat.fib_mono ht
      have h5 : Nat.fib (2 * M + 5) = Nat.fib (2 * M + 3) + Nat.fib (2 * M + 4) := by
        have := Nat.fib_add_two (n := 2 * M + 3)
        simpa [show 2 * M + 3 + 2 = 2 * M + 5 by omega,
          show 2 * M + 3 + 1 = 2 * M + 4 by omega] using this
      have h34 : Nat.fib (2 * M + 3) ≤ Nat.fib (2 * M + 4) := Nat.fib_mono (by omega)
      omega
    have hPj_mem : Pj ∈ K := subset_convexHull ℝ R.set <|
      (mem_fibHullRepr_set U Pj).mpr ⟨Nat.fib (2 * j.val + 2), Nat.fib (2 * j.val + 3),
        by simp [Pj], by simp [Pj],
        by simp only [Pj, Matrix.cons_val_zero]; exact_mod_cast fib_pos_of_pos (show 1 ≤ 2 * j.val + 2 by omega),
        by simp only [Pj, Matrix.cons_val_zero]; exact_mod_cast Nat.fib_mono (show 2 * j.val + 2 ≤ 2 * M + 4 by omega),
        by simpa [Pj] using le_of_lt (fib_even_above j.val),
        by simp [Pj]; exact_mod_cast hfib_le_2U (2 * j.val + 3) (by omega)⟩
    have hPj1_mem : Pj1 ∈ K := subset_convexHull ℝ R.set <|
      (mem_fibHullRepr_set U Pj1).mpr ⟨Nat.fib (2 * j.val + 4), Nat.fib (2 * j.val + 5),
        by simp [Pj1], by simp [Pj1],
        by simp only [Pj1, Matrix.cons_val_zero]; exact_mod_cast fib_pos_of_pos (show 1 ≤ 2 * j.val + 4 by omega),
        by simp only [Pj1, Matrix.cons_val_zero]; exact_mod_cast Nat.fib_mono (show 2 * j.val + 4 ≤ 2 * M + 4 by omega),
        by simpa [Pj1, show 2 * (j.val + 1) + 2 = 2 * j.val + 4 by omega,
             show 2 * (j.val + 1) + 3 = 2 * j.val + 5 by omega] using le_of_lt (fib_even_above (j.val + 1)),
        by simp [Pj1]; exact_mod_cast hfib_le_2U (2 * j.val + 5) (by omega)⟩
    have hle_R : ∀ x ∈ R.set, inner ℝ (ν j) x ≤ -1 / normJ j := by
      intro x hx
      rw [mem_fibHullRepr_set] at hx
      rcases hx with ⟨u, v, hx0, hx1, h1, _, h3, _⟩
      have hpos_L : (0 : ℝ) < (Nat.fib (2 * j.val + 3) : ℝ) * (v : ℝ) -
          (Nat.fib (2 * j.val + 4) : ℝ) * (u : ℝ) := by
        have hslope := fib_odd_below j.val
        have hu1 : (1 : ℝ) ≤ (u : ℝ) := by linarith
        have hv_ge : phi * (u : ℝ) ≤ (v : ℝ) := by rw [← hx0, ← hx1]; exact h3
        have hf3 : (0 : ℝ) < Nat.fib (2 * j.val + 3) := Nat.cast_pos.mpr (fib_pos_of_pos (by omega))
        have h1' : (Nat.fib (2 * j.val + 3) : ℝ) * (phi * (u : ℝ)) ≤
            (Nat.fib (2 * j.val + 3) : ℝ) * (v : ℝ) :=
          mul_le_mul_of_nonneg_left hv_ge (le_of_lt hf3)
        have h2' : (Nat.fib (2 * j.val + 4) : ℝ) * (u : ℝ) <
            (phi * (Nat.fib (2 * j.val + 3) : ℝ)) * (u : ℝ) :=
          mul_lt_mul_of_pos_right hslope (by linarith)
        linarith
      have hint_L : (1 : ℤ) ≤ (Nat.fib (2 * j.val + 3) : ℤ) * v - (Nat.fib (2 * j.val + 4) : ℤ) * u := by
        have hlt : (0 : ℤ) < (Nat.fib (2 * j.val + 3) : ℤ) * v - (Nat.fib (2 * j.val + 4) : ℤ) * u := by
          exact_mod_cast hpos_L
        omega
      have hreal_L : (1 : ℝ) ≤ (Nat.fib (2 * j.val + 3) : ℝ) * x 1 - (Nat.fib (2 * j.val + 4) : ℝ) * x 0 := by
        rw [hx0, hx1]; exact_mod_cast hint_L
      have hinner : inner ℝ (ν j) x =
          -((Nat.fib (2 * j.val + 3) : ℝ) * x 1 - (Nat.fib (2 * j.val + 4) : ℝ) * x 0) / normJ j := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        ring
      rw [hinner]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (hnormJ_pos j))
    have hle_K : ∀ x ∈ K, inner ℝ (ν j) x ≤ -1 / normJ j := by
      have hsub : K ⊆ { x | inner ℝ (ν j) x ≤ -1 / normJ j } := by
        refine convexHull_min hle_R ?_
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at hx hy ⊢
        have h1 := mul_le_mul_of_nonneg_left hx ha
        have h2 := mul_le_mul_of_nonneg_left hy hb
        have h3 : a * (-1 / normJ j) + b * (-1 / normJ j) = -1 / normJ j := by
          rw [← add_mul, hab, one_mul]
        linarith
      exact fun x hx => hsub hx
    have hcas1 : (Nat.fib (2 * j.val + 3) : ℝ) ^ 2 -
        (Nat.fib (2 * j.val + 4) : ℝ) * (Nat.fib (2 * j.val + 2) : ℝ) = 1 := by
      have h := fib_cassini (2 * j.val + 2)
      have heven : (-1 : ℤ) ^ (2 * j.val + 2) = 1 := by
        rw [show 2 * j.val + 2 = 2 * (j.val + 1) by omega, pow_mul]; norm_num
      rw [heven] at h; exact_mod_cast h
    have hcas2 : (Nat.fib (2 * j.val + 3) : ℝ) * (Nat.fib (2 * j.val + 5) : ℝ) -
        (Nat.fib (2 * j.val + 4) : ℝ) ^ 2 = 1 := by
      have h := fib_cassini (2 * j.val + 3)
      have hodd : (-1 : ℤ) ^ (2 * j.val + 3) = -1 := by
        rw [pow_succ, show 2 * j.val + 2 = 2 * (j.val + 1) by omega, pow_mul]; norm_num
      rw [hodd] at h
      have h' : (Nat.fib (2 * j.val + 4) : ℝ) ^ 2 -
          (Nat.fib (2 * j.val + 5) : ℝ) * (Nat.fib (2 * j.val + 3) : ℝ) = -1 := by exact_mod_cast h
      linarith
    have hPj_val : inner ℝ (ν j) Pj = -1 / normJ j := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [ν, Pj, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      have : (Nat.fib (2 * j.val + 2) : ℝ) * ((Nat.fib (2 * j.val + 4) : ℝ) / normJ j) +
          (Nat.fib (2 * j.val + 3) : ℝ) * (-(Nat.fib (2 * j.val + 3) : ℝ) / normJ j) =
          -((Nat.fib (2 * j.val + 3) : ℝ) ^ 2 -
            (Nat.fib (2 * j.val + 4) : ℝ) * (Nat.fib (2 * j.val + 2) : ℝ)) / normJ j := by ring
      rw [this, hcas1]
    have hPj1_val : inner ℝ (ν j) Pj1 = -1 / normJ j := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [ν, Pj1, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      have : (Nat.fib (2 * j.val + 4) : ℝ) * ((Nat.fib (2 * j.val + 4) : ℝ) / normJ j) +
          (Nat.fib (2 * j.val + 5) : ℝ) * (-(Nat.fib (2 * j.val + 3) : ℝ) / normJ j) =
          -((Nat.fib (2 * j.val + 3) : ℝ) * (Nat.fib (2 * j.val + 5) : ℝ) -
            (Nat.fib (2 * j.val + 4) : ℝ) ^ 2) / normJ j := by ring
      rw [this, hcas2]
    have hsup : supportFun K (ν j) = -1 / normJ j := by
      refine le_antisymm ?_ ?_
      · exact csSup_le ⟨_, ⟨Pj, hPj_mem, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hle_K x hx)
      · rw [← hPj_val]
        exact le_csSup ⟨-1 / normJ j, by rintro _ ⟨x, hx, rfl⟩; exact hle_K x hx⟩ ⟨Pj, hPj_mem, rfl⟩
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • Pj + (1 / 2 : ℝ) • Pj1
    let dir : EuclideanSpace ℝ (Fin 2) := Pj1 - Pj
    have hdir_eq : dir 0 = (Nat.fib (2 * j.val + 3) : ℝ) ∧ dir 1 = (Nat.fib (2 * j.val + 4) : ℝ) := by
      have hf4 : (Nat.fib (2 * j.val + 4) : ℝ) = (Nat.fib (2 * j.val + 2) : ℝ) + (Nat.fib (2 * j.val + 3) : ℝ) := by
        exact_mod_cast Nat.fib_add_two
      have hf5 : (Nat.fib (2 * j.val + 5) : ℝ) = (Nat.fib (2 * j.val + 3) : ℝ) + (Nat.fib (2 * j.val + 4) : ℝ) := by
        exact_mod_cast Nat.fib_add_two
      exact ⟨by simp [dir, Pj1, Pj]; linarith, by simp [dir, Pj1, Pj]; linarith⟩
    have hdir_norm : ‖dir‖ = normJ j := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, hdir_eq.1, hdir_eq.2, Real.norm_eq_abs, sq_abs, normJ]
      congr 1; ring
    have hx₀_face : x₀ ∈ exposedFace K (ν j) := by
      refine ⟨(convex_convexHull ℝ R.set) hPj_mem hPj1_mem (by norm_num) (by norm_num) (by norm_num), ?_⟩
      rw [hsup, inner_add_right, inner_smul_right, inner_smul_right, hPj_val, hPj1_val]; ring
    refine ⟨ν j, hν_unit j, rfl, x₀, hx₀_face, normJ j / 2, half_pos (hnormJ_pos j), fun d hd hdn => ?_⟩
    have hdot : (Nat.fib (2 * j.val + 4) : ℝ) * d 0 - (Nat.fib (2 * j.val + 3) : ℝ) * d 1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hd
      simp only [ν, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at hd
      have hn := ne_of_gt (hnormJ_pos j)
      have h1 : (d 0 * ((Nat.fib (2 * j.val + 4) : ℝ) / normJ j) +
          d 1 * (-(Nat.fib (2 * j.val + 3) : ℝ) / normJ j)) * normJ j = 0 := by
        rw [hd, zero_mul]
      field_simp [hn] at h1
      linarith
    let t : ℝ := d 0 / (Nat.fib (2 * j.val + 3) : ℝ)
    have hf3_pos : (0 : ℝ) < Nat.fib (2 * j.val + 3) := Nat.cast_pos.mpr (fib_pos_of_pos (by omega))
    have hd_eq : d = t • dir := by
      ext k
      fin_cases k
      · change d 0 = t * dir 0
        rw [hdir_eq.1]
        exact (div_mul_cancel₀ _ (ne_of_gt hf3_pos)).symm
      · change d 1 = t * dir 1
        rw [hdir_eq.2]
        simp only [t]
        field_simp [ne_of_gt hf3_pos]
        linarith
    have ht_abs : |t| < 1 / 2 := by
      have hn : ‖d‖ = |t| * normJ j := by
        rw [hd_eq, norm_smul, Real.norm_eq_abs, hdir_norm]
      have hpos := hnormJ_pos j
      nlinarith
    have hmemK : x₀ + d ∈ K := by
      have hrew : x₀ + d = (1 / 2 - t) • Pj + (1 / 2 + t) • Pj1 := by
        rw [hd_eq]; simp only [x₀, dir]; module
      rw [hrew]
      exact (convex_convexHull ℝ R.set) hPj_mem hPj1_mem
        (by linarith [(abs_lt.mp ht_abs).2]) (by linarith [(abs_lt.mp ht_abs).1]) (by ring)
    refine ⟨hmemK, ?_⟩
    rw [inner_add_right, hd, add_zero, hx₀_face.2]
  refine ⟨2, 0, R, hfin, hBody, ⟨ν, hν_inj, hν_unit, hIsFacet⟩, ?_⟩
  intro hPoly
  rcases hPoly with ⟨_, N, hN_card, hN_unit, _, hN_facets⟩
  have hν_in_N : ∀ j : Fin (M + 1), ν j ∈ N := by
    intro j
    rcases hN_facets (exposedFace K (ν j)) (hIsFacet j) with ⟨ν', hν'N, hF_eq⟩
    rcases hIsFacet j with ⟨ν₁, hν₁_u, hF₁, hball₁⟩
    have hball₁' : ∃ x₀ ∈ exposedFace K ν₁, ∃ r > 0, ∀ d : EuclideanSpace ℝ (Fin 2),
        inner ℝ ν₁ d = 0 → ‖d‖ < r → x₀ + d ∈ exposedFace K ν₁ := by
      rw [← hF₁]; exact hball₁
    have hν₁_eq : ν₁ = ν j :=
      facet_normal_unique hComp hInt hν₁_u (hν_unit j) hF₁.symm hball₁'
    have hν₁_eq' : ν₁ = ν' :=
      facet_normal_unique hComp hInt hν₁_u (hN_unit ν' hν'N) (hF₁.symm.trans hF_eq) hball₁'
    rw [← hν₁_eq, hν₁_eq']
    exact hν'N
  have hcard : M + 1 ≤ N.card := by
    calc M + 1 = (Finset.univ : Finset (Fin (M + 1))).card := by simp
      _ = (Finset.univ.image ν).card := (Finset.card_image_of_injective _ hν_inj).symm
      _ ≤ N.card := Finset.card_le_card (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hν_in_N j)
  omega

end ConicMIP.Proofs
