-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ConicMIP.Defs.Cones
public import ConicMIP.Defs.Geometry
public import ConicMIP.Defs.DirectMipLP

set_option backward.proofsInPublic true
@[expose] public section

/-!
# Hierarchy Inclusions, Witness Membership, and `D₂ ∉ MIP-LP_{B=∞}`

Proves Section 2 inclusions, all four-way MIP inclusions (`ℝ₊ = L₁`, arrow-matrix
embedding `L_d ↪ 𝕊₊^d`), compactness/convexity/membership of `D₂`, `S₃`, `K_exp`,
and the elementary polyhedral extreme-point separation `D₂ ∉ MIP-LP_{B=∞}`.
-/

noncomputable section

namespace ConicMIP.Proofs

open ConicMIP

/-! ## Section 2: Projections of Convex Sets and Continuous/MIP Inclusions -/

theorem proj_convex_preserves_convex_proved {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k s_cont : ℕ) (S : Set E)
    (h : ∃ Q : Set (E × (Fin k → ℝ) × (Fin s_cont → ℝ)), Convex ℝ Q ∧
      S = { x : E | ∃ (y : Fin k → ℤ) (z : Fin s_cont → ℝ), (x, intToReal y, z) ∈ Q }) :
    InMipConvexWith k S := by
  rcases h with ⟨Q, hQ, rfl⟩
  let π : E × (Fin k → ℝ) × (Fin s_cont → ℝ) →ₗ[ℝ] E × (Fin k → ℝ) :=
    { toFun := fun p => (p.1, p.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨π '' Q, hQ.linear_image π, ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists]
  constructor
  · rintro ⟨y, z, hmem⟩
    exact ⟨y, x, intToReal y, z, hmem, rfl⟩
  · rintro ⟨y, x', y', z, hmem, heq⟩
    have hx : x' = x := congrArg Prod.fst heq
    have hy : y' = intToReal y := congrArg Prod.snd heq
    subst hx; subst hy
    exact ⟨y, z, hmem⟩

/-- Linear embedding `ℝ₊^m → L₁^m`. -/
def nonnegToLorentzLinear (m : ℕ) :
    (Fin m → ℝ) →ₗ[ℝ] (∀ _ : Fin m, ℝ × (Fin 0 → ℝ)) where
  toFun v i := (v i, Fin.elim0)
  map_add' _ _ := by
    funext i; refine Prod.ext rfl (funext fun j => Fin.elim0 j)
  map_smul' _ _ := by
    funext i; refine Prod.ext rfl (funext fun j => Fin.elim0 j)

lemma mem_nonnegOrthant_iff_lorentz (m : ℕ) (v : Fin m → ℝ) :
    v ∈ NonnegOrthant m ↔ nonnegToLorentzLinear m v ∈ LorentzConeProd (fun _ : Fin m => 0) := by
  simp [NonnegOrthant, LorentzConeProd, LorentzCone, nonnegToLorentzLinear]

/-- Arrow-matrix entry function. -/
def arrowEntry {m : ℕ} (p : ℝ × (Fin m → ℝ)) (i j : Fin (m + 1)) : ℝ :=
  Fin.cases (Fin.cases p.1 (fun j' => p.2 j') j)
    (fun i' => Fin.cases (p.2 i') (fun j' => if i' = j' then p.1 else 0) j) i

/-- Arrow-matrix linear embedding `ℝ × ℝ^m → Matrix (Fin (m+1)) (Fin (m+1)) ℝ`. -/
def arrowMatrixLinear (m : ℕ) :
    (ℝ × (Fin m → ℝ)) →ₗ[ℝ] Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ where
  toFun p := Matrix.of (arrowEntry p)
  map_add' p q := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [arrowEntry]
    split_ifs <;> ring
  map_smul' c p := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [arrowEntry]

lemma arrowMatrix_isHermitian (m : ℕ) (p : ℝ × (Fin m → ℝ)) :
    (arrowMatrixLinear m p).IsHermitian := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.conjTranspose_apply, arrowMatrixLinear, arrowEntry, eq_comm]

lemma arrowMatrix_quadForm (m : ℕ) (p : ℝ × (Fin m → ℝ)) (v : Fin (m + 1) → ℝ) :
    dotProduct (star v) ((arrowMatrixLinear m p).mulVec v) =
      p.1 * (v 0) ^ 2 + 2 * v 0 * (∑ j : Fin m, p.2 j * v j.succ) +
      p.1 * (∑ j : Fin m, (v j.succ) ^ 2) := by
  have h00 : arrowMatrixLinear m p 0 0 = p.1 := rfl
  have h0s : ∀ j : Fin m, arrowMatrixLinear m p 0 j.succ = p.2 j := fun _ => rfl
  have hs0 : ∀ i : Fin m, arrowMatrixLinear m p i.succ 0 = p.2 i := fun _ => rfl
  have hss : ∀ i j : Fin m, arrowMatrixLinear m p i.succ j.succ = if i = j then p.1 else 0 :=
    fun _ _ => rfl
  simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_succ, h00, h0s, hs0, hss]
  have h1 : ∑ i : Fin m, v i.succ * (p.2 i * v 0 + ∑ j : Fin m, (if i = j then p.1 else 0) * v j.succ) =
      v 0 * (∑ i : Fin m, p.2 i * v i.succ) + p.1 * (∑ i : Fin m, (v i.succ) ^ 2) := by
    have hsplit : ∀ i : Fin m,
        v i.succ * (p.2 i * v 0 + ∑ j : Fin m, (if i = j then p.1 else 0) * v j.succ) =
          v 0 * (p.2 i * v i.succ) + p.1 * (v i.succ) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h1]
  have h2 : v 0 * (p.1 * v 0 + ∑ j : Fin m, p.2 j * v j.succ) =
      p.1 * (v 0) ^ 2 + v 0 * (∑ j : Fin m, p.2 j * v j.succ) := by ring
  rw [h2]; ring

lemma arrowMatrix_posSemidef_iff (m : ℕ) (p : ℝ × (Fin m → ℝ)) :
    (arrowMatrixLinear m p).PosSemidef ↔ p ∈ LorentzCone m := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hq⟩
    have hp0 : 0 ≤ p.1 := by
      have h := hq (Pi.single 0 1)
      rw [arrowMatrix_quadForm] at h
      simp at h
      exact h
    by_cases hpz : p.1 = 0
    · have hu0 : ∀ j : Fin m, p.2 j = 0 := by
        intro j
        let u : Fin m → ℝ := Pi.single j (-(p.2 j))
        have h := hq (Fin.cons (1 : ℝ) u)
        rw [arrowMatrix_quadForm] at h
        have hv0 : (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) 0 = 1 := rfl
        have hvj : ∀ i : Fin m, (Fin.cons (1 : ℝ) u : Fin (m + 1) → ℝ) i.succ = u i := fun _ => rfl
        simp only [hv0, hvj, u, hpz, zero_mul, zero_add, add_zero, one_mul, mul_one] at h
        rw [Finset.sum_eq_single j] at h
        · simp only [Pi.single_eq_same] at h
          nlinarith [sq_nonneg (p.2 j)]
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp [LorentzCone, hpz, hu0]
    · have hppos : 0 < p.1 := lt_of_le_of_ne hp0 (Ne.symm hpz)
      let v : Fin (m + 1) → ℝ := Fin.cons p.1 (fun j => -(p.2 j))
      have h := hq v
      rw [arrowMatrix_quadForm] at h
      have hv0 : v 0 = p.1 := Fin.cons_zero _ _
      have hvs : ∀ j : Fin m, v j.succ = -(p.2 j) := fun j => Fin.cons_succ _ _ j
      simp only [hv0, hvs] at h
      have hsimp : p.1 * p.1 ^ 2 + 2 * p.1 * (∑ j : Fin m, p.2 j * -p.2 j) +
          p.1 * (∑ j : Fin m, (-p.2 j) ^ 2) =
          p.1 * (p.1 ^ 2 - ∑ j : Fin m, (p.2 j) ^ 2) := by
        have hs1 : ∑ j : Fin m, p.2 j * -p.2 j = -(∑ j : Fin m, (p.2 j) ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hs2 : ∑ j : Fin m, (-p.2 j) ^ 2 = ∑ j : Fin m, (p.2 j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [hs1, hs2]; ring
      rw [hsimp] at h
      have hsq : ∑ j : Fin m, (p.2 j) ^ 2 ≤ p.1 ^ 2 := by nlinarith
      exact (Real.sqrt_le_iff).mpr ⟨hp0, hsq⟩
  · intro hp
    refine ⟨arrowMatrix_isHermitian m p, ?_⟩
    have hp' : Real.sqrt (∑ i : Fin m, (p.2 i) ^ 2) ≤ p.1 := hp
    have hp0 : 0 ≤ p.1 := le_trans (Real.sqrt_nonneg _) hp'
    have hsq : ∑ j : Fin m, (p.2 j) ^ 2 ≤ p.1 ^ 2 := by
      have := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg (p.2 j))
      nlinarith [Real.sqrt_nonneg (∑ j : Fin m, (p.2 j) ^ 2)]
    intro v
    rw [arrowMatrix_quadForm]
    by_cases hpz : p.1 = 0
    · have hu0 : ∀ j : Fin m, p.2 j = 0 := by
        intro j
        have hle : (p.2 j) ^ 2 ≤ ∑ i : Fin m, (p.2 i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (p.2 i)) (Finset.mem_univ j)
        nlinarith [sq_nonneg (p.2 j)]
      simp [hpz, hu0]
    · have hppos : 0 < p.1 := lt_of_le_of_ne hp0 (Ne.symm hpz)
      have hid : p.1 * (p.1 * v 0 ^ 2 + 2 * v 0 * (∑ j : Fin m, p.2 j * v j.succ) +
            p.1 * (∑ j : Fin m, (v j.succ) ^ 2)) =
          (p.1 ^ 2 - ∑ j : Fin m, (p.2 j) ^ 2) * v 0 ^ 2 +
            ∑ j : Fin m, (v 0 * p.2 j + p.1 * v j.succ) ^ 2 := by
        have hexp : ∑ j : Fin m, (v 0 * p.2 j + p.1 * v j.succ) ^ 2 =
            v 0 ^ 2 * (∑ j : Fin m, (p.2 j) ^ 2) +
            2 * p.1 * v 0 * (∑ j : Fin m, p.2 j * v j.succ) +
            p.1 ^ 2 * (∑ j : Fin m, (v j.succ) ^ 2) := by
          have hterm : ∀ j : Fin m,
              (v 0 * p.2 j + p.1 * v j.succ) ^ 2 =
                v 0 ^ 2 * (p.2 j) ^ 2 + 2 * p.1 * v 0 * (p.2 j * v j.succ) +
                p.1 ^ 2 * (v j.succ) ^ 2 := fun j => by ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp]; ring
      have hnn : 0 ≤ (p.1 ^ 2 - ∑ j : Fin m, (p.2 j) ^ 2) * v 0 ^ 2 +
          ∑ j : Fin m, (v 0 * p.2 j + p.1 * v j.succ) ^ 2 :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _))
          (Finset.sum_nonneg fun j _ => sq_nonneg _)
      nlinarith

/-- Block-diagonal entry on sigma indices `Σ r : Fin R, Fin (m r + 1)`. -/
def blockArrowSigma {R : ℕ} (m : Fin R → ℕ) (x : ∀ r : Fin R, ℝ × (Fin (m r) → ℝ))
    (a b : Σ r : Fin R, Fin (m r + 1)) : ℝ :=
  if h : a.1 = b.1 then arrowEntry (x a.1) a.2 (h ▸ b.2) else 0

lemma blockArrowSigma_symm {R : ℕ} (m : Fin R → ℕ) (x : ∀ r : Fin R, ℝ × (Fin (m r) → ℝ))
    (a b : Σ r : Fin R, Fin (m r + 1)) :
    blockArrowSigma m x a b = blockArrowSigma m x b a := by
  rcases a with ⟨r₁, i₁⟩
  rcases b with ⟨r₂, i₂⟩
  unfold blockArrowSigma
  by_cases h : r₁ = r₂
  · subst h
    simp only [↓reduceDIte]
    have hH := arrowMatrix_isHermitian (m r₁) (x r₁)
    have := congrFun (congrFun hH i₂) i₁
    simpa [Matrix.conjTranspose_apply, arrowMatrixLinear] using this
  · have h' : r₂ ≠ r₁ := Ne.symm h
    simp [h, h']

lemma blockArrowSigma_same {R : ℕ} (m : Fin R → ℕ) (x : ∀ r : Fin R, ℝ × (Fin (m r) → ℝ))
    (r : Fin R) (a b : Fin (m r + 1)) :
    blockArrowSigma m x ⟨r, a⟩ ⟨r, b⟩ = arrowMatrixLinear (m r) (x r) a b := by
  simp [blockArrowSigma, arrowMatrixLinear]

lemma blockArrowSigma_ne {R : ℕ} (m : Fin R → ℕ) (x : ∀ r : Fin R, ℝ × (Fin (m r) → ℝ))
    {r₁ r₂ : Fin R} (h : r₁ ≠ r₂) (a : Fin (m r₁ + 1)) (b : Fin (m r₂ + 1)) :
    blockArrowSigma m x ⟨r₁, a⟩ ⟨r₂, b⟩ = 0 := by
  simp [blockArrowSigma, h]

lemma blockArrowSigma_add {R : ℕ} (m : Fin R → ℕ)
    (x y : ∀ r : Fin R, ℝ × (Fin (m r) → ℝ))
    (a b : Σ r : Fin R, Fin (m r + 1)) :
    blockArrowSigma m (x + y) a b = blockArrowSigma m x a b + blockArrowSigma m y a b := by
  rcases a with ⟨r₁, a₁⟩
  rcases b with ⟨r₂, a₂⟩
  by_cases h : r₁ = r₂
  · subst h
    simp only [blockArrowSigma_same, Pi.add_apply, map_add, Matrix.add_apply]
  · simp [blockArrowSigma_ne _ _ h]

lemma blockArrowSigma_smul {R : ℕ} (m : Fin R → ℕ)
    (c : ℝ) (x : ∀ r : Fin R, ℝ × (Fin (m r) → ℝ))
    (a b : Σ r : Fin R, Fin (m r + 1)) :
    blockArrowSigma m (c • x) a b = c * blockArrowSigma m x a b := by
  rcases a with ⟨r₁, a₁⟩
  rcases b with ⟨r₂, a₂⟩
  by_cases h : r₁ = r₂
  · subst h
    simp only [blockArrowSigma_same, Pi.smul_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  · simp [blockArrowSigma_ne _ _ h]

/-- Block-diagonal embedding of `∏_r L_{m_r + 1}` into `𝕊₊^s`. -/
def blockArrowMatrixLinear {R : ℕ} (m : Fin R → ℕ) :
    (∀ r : Fin R, ℝ × (Fin (m r) → ℝ)) →ₗ[ℝ]
      Matrix (Fin (Fintype.card (Σ r : Fin R, Fin (m r + 1))))
             (Fin (Fintype.card (Σ r : Fin R, Fin (m r + 1)))) ℝ :=
  let e := (Fintype.equivFin (Σ r : Fin R, Fin (m r + 1))).symm
  { toFun := fun x => Matrix.of fun i j => blockArrowSigma m x (e i) (e j)
    map_add' := fun x y => by
      ext i j; exact blockArrowSigma_add m x y (e i) (e j)
    map_smul' := fun c x => by
      ext i j; exact blockArrowSigma_smul m c x (e i) (e j) }

lemma blockArrowMatrix_posSemidef_iff {R : ℕ} (m : Fin R → ℕ)
    (x : ∀ r : Fin R, ℝ × (Fin (m r) → ℝ)) :
    x ∈ LorentzConeProd m ↔ blockArrowMatrixLinear m x ∈ PSDCone _ := by
  let e := (Fintype.equivFin (Σ r : Fin R, Fin (m r + 1))).symm
  have hHerm : (blockArrowMatrixLinear m x).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, blockArrowMatrixLinear, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.of_apply, star_trivial]
    exact blockArrowSigma_symm m x (e j) (e i)
  have hQuad : ∀ v : Fin (Fintype.card (Σ r : Fin R, Fin (m r + 1))) → ℝ,
      dotProduct (star v) ((blockArrowMatrixLinear m x).mulVec v) =
        ∑ r : Fin R, dotProduct (star (fun a => v (e.symm ⟨r, a⟩)))
          ((arrowMatrixLinear (m r) (x r)).mulVec (fun a => v (e.symm ⟨r, a⟩))) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    rw [← Equiv.sum_comp e.symm]
    simp_rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hEntry : blockArrowMatrixLinear m x (e.symm ⟨r, a⟩) (e.symm ⟨r, b⟩) =
          arrowMatrixLinear (m r) (x r) a b := by
        simp only [blockArrowMatrixLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        change blockArrowSigma m x (e (e.symm ⟨r, a⟩)) (e (e.symm ⟨r, b⟩)) = _
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, blockArrowSigma_same]
      rw [hEntry]
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun b _ => ?_
      have hEntry : blockArrowMatrixLinear m x (e.symm ⟨r, a⟩) (e.symm ⟨r', b⟩) = 0 := by
        simp only [blockArrowMatrixLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        change blockArrowSigma m x (e (e.symm ⟨r, a⟩)) (e (e.symm ⟨r', b⟩)) = 0
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact blockArrowSigma_ne m x (Ne.symm hr') a b
      rw [hEntry, zero_mul]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp only [PSDCone, Set.mem_setOf_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hx
    refine ⟨hHerm, fun v => ?_⟩
    rw [hQuad v]
    refine Finset.sum_nonneg fun r _ => ?_
    have hr := (arrowMatrix_posSemidef_iff (m r) (x r)).mpr (hx r)
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hr).2 _
  · rintro ⟨_, hq⟩ r
    rw [← arrowMatrix_posSemidef_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨arrowMatrix_isHermitian (m r) (x r), fun u => ?_⟩
    let v : Fin (Fintype.card (Σ r : Fin R, Fin (m r + 1))) → ℝ := fun i =>
      if h : (e i).1 = r then u (h ▸ (e i).2) else 0
    have hv_eq : ∀ a : Fin (m r + 1), v (e.symm ⟨r, a⟩) = u a := by
      intro a
      dsimp only [v]
      have he : e (e.symm ⟨r, a⟩) = ⟨r, a⟩ := Equiv.apply_symm_apply e ⟨r, a⟩
      rw [he]
      simp
    have hv_ne : ∀ r' : Fin R, r' ≠ r → ∀ a : Fin (m r' + 1), v (e.symm ⟨r', a⟩) = 0 := by
      intro r' hr' a
      dsimp only [v]
      have he : e (e.symm ⟨r', a⟩) = ⟨r', a⟩ := Equiv.apply_symm_apply e ⟨r', a⟩
      rw [he]
      simp [hr']
    have h := hq v
    rw [hQuad v] at h
    rw [Finset.sum_eq_single r] at h
    · have hfn : (fun a => v (e.symm ⟨r, a⟩)) = u := funext hv_eq
      rwa [hfn] at h
    · intro r' _ hr'
      have hfn : (fun a => v (e.symm ⟨r', a⟩)) = 0 := funext (hv_ne r' hr')
      simp [hfn]
    · intro hr; exact absurd (Finset.mem_univ r) hr

lemma inContCone_of_linear_embed {E V W : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {KV : Set V} {KW : Set W} {S : Set E}
    (L : V →ₗ[ℝ] W) (hL : ∀ v, v ∈ KV ↔ L v ∈ KW)
    (h : InContCone KV S) : InContCone KW S := by
  rcases h with ⟨s_cont, A, rfl⟩
  refine ⟨s_cont, L.toAffineMap.comp A, ?_⟩
  ext x; simp [hL]

lemma inMipCone_of_linear_embed {E V W : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {KV : Set V} {KW : Set W} {S : Set E}
    (L : V →ₗ[ℝ] W) (hL : ∀ v, v ∈ KV ↔ L v ∈ KW)
    (h : InMipCone KV S) : InMipCone KW S := by
  rcases h with ⟨k, s_cont, A, rfl⟩
  refine ⟨k, s_cont, L.toAffineMap.comp A, ?_⟩
  ext x; simp [hL]

lemma inContCone_to_inMipCone {E V : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    {K : Set V} {S : Set E} (h : InContCone K S) : InMipCone K S := by
  rcases h with ⟨s_cont, A, rfl⟩
  let dropY : E × (Fin 0 → ℝ) × (Fin s_cont → ℝ) →ₗ[ℝ] E × (Fin s_cont → ℝ) :=
    { toFun := fun p => (p.1, p.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨0, s_cont, A.comp dropY.toAffineMap, ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, AffineMap.comp_apply, LinearMap.coe_toAffineMap]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨Fin.elim0, z, hz⟩
  · rintro ⟨_, z, hz⟩; exact ⟨z, hz⟩

lemma psd_smul_add {s : ℕ} {A B : Matrix (Fin s) (Fin s) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a • A + b • B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA hB ⊢
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    have hAi := congrFun (congrFun hA.1 i) j
    have hBi := congrFun (congrFun hB.1 i) j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, star_trivial] at hAi hBi ⊢
    rw [hAi, hBi]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hA.2 v)) (mul_nonneg hb (hB.2 v))

lemma psdCone_convex (s : ℕ) : Convex ℝ (PSDCone s) :=
  fun _ hA _ hB _ _ ha hb _ => psd_smul_add hA hB ha hb

lemma inContPSD_to_inContConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (h : InContPSD S) : InContConvex S := by
  rcases h with ⟨s, s_cont, A, rfl⟩
  have hpre : Convex ℝ (A ⁻¹' PSDCone s) := (psdCone_convex s).affine_preimage A
  have himg := hpre.linear_image (LinearMap.fst ℝ E (Fin s_cont → ℝ))
  have heq : LinearMap.fst ℝ E (Fin s_cont → ℝ) '' (A ⁻¹' PSDCone s) =
      { x : E | ∃ z : Fin s_cont → ℝ, A (x, z) ∈ PSDCone s } := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_setOf_eq, Prod.exists,
      LinearMap.fst_apply]
    constructor
    · rintro ⟨x', z, hz, rfl⟩; exact ⟨z, hz⟩
    · rintro ⟨z, hz⟩; exact ⟨x, z, hz, rfl⟩
  rwa [heq] at himg

lemma inMipPSD_to_inMipConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (h : InMipPSD S) : InMipConvex S := by
  rcases h with ⟨s, k, s_cont, A, rfl⟩
  refine ⟨k, proj_convex_preserves_convex_proved k s_cont _ ?_⟩
  exact ⟨A ⁻¹' PSDCone s, (psdCone_convex s).affine_preimage A, rfl⟩

theorem cont_hierarchy_inclusions_proved {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    (InContLP S → InContSOCP S) ∧
    (InContSOCP S → InContPSD S) ∧
    (InContPSD S → InContConvex S) ∧
    (InContLP S → InMipLP S) ∧
    (InContSOCP S → InMipSOCP S) ∧
    (InContPSD S → InMipPSD S) ∧
    (InContConvex S → InMipConvex S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨m, h⟩
    exact ⟨m, fun _ => 0, inContCone_of_linear_embed (nonnegToLorentzLinear m)
      (mem_nonnegOrthant_iff_lorentz m) h⟩
  · rintro ⟨R, m, h⟩
    exact ⟨Fintype.card (Σ r : Fin R, Fin (m r + 1)),
      inContCone_of_linear_embed (blockArrowMatrixLinear m) (blockArrowMatrix_posSemidef_iff m) h⟩
  · exact inContPSD_to_inContConvex
  · rintro ⟨m, h⟩; exact ⟨m, inContCone_to_inMipCone h⟩
  · rintro ⟨R, m, h⟩; exact ⟨R, m, inContCone_to_inMipCone h⟩
  · rintro ⟨s, h⟩; exact ⟨s, inContCone_to_inMipCone h⟩
  · intro hS
    refine ⟨0, S ×ˢ Set.univ, hS.prod convex_univ, ?_⟩
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
    exact ⟨fun hx => ⟨Fin.elim0, hx⟩, fun ⟨_, hx⟩ => hx⟩

theorem mip_hierarchy_inclusions_proved {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set E) :
    (InMipLP S → InMipSOCP S) ∧
    (InMipSOCP S → InMipPSD S) ∧
    (InMipPSD S → InMipConvex S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨m, h⟩
    exact ⟨m, fun _ => 0, inMipCone_of_linear_embed (nonnegToLorentzLinear m)
      (mem_nonnegOrthant_iff_lorentz m) h⟩
  · rintro ⟨R, m, h⟩
    exact ⟨Fintype.card (Σ r : Fin R, Fin (m r + 1)),
      inMipCone_of_linear_embed (blockArrowMatrixLinear m) (blockArrowMatrix_posSemidef_iff m) h⟩
  · exact inMipPSD_to_inMipConvex

/-! ## Witness 1: Unit Disk `D₂` -/

lemma unitDisk_eq_closedBall : UnitDisk = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext p
  simp only [UnitDisk, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  constructor
  · intro h; exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  · intro h
    have hnn : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
    have hsq := Real.sq_sqrt hnn
    nlinarith [Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)]

theorem witness_disk_in_socp_and_compact_convex_proved :
    CompactConvexBody UnitDisk ∧ InContSOCP UnitDisk ∧ InMipSOCP UnitDisk := by
  have hbody : CompactConvexBody UnitDisk := by
    rw [unitDisk_eq_closedBall]
    refine ⟨isCompact_closedBall 0 1, convex_closedBall 0 1, ?_⟩
    exact ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩
  have hsocp : InContSOCP UnitDisk := by
    let A : AffineMap ℝ (EuclideanSpace ℝ (Fin 2) × (Fin 0 → ℝ))
        (∀ _ : Fin 1, ℝ × (Fin 2 → ℝ)) :=
      { toFun := fun p _ => (1, ![p.1 0, p.1 1])
        linear :=
          { toFun := fun p _ => (0, ![p.1 0, p.1 1])
            map_add' := fun a b => by
              funext _; refine Prod.ext (by simp) (funext fun i => ?_); fin_cases i <;> simp
            map_smul' := fun c a => by
              funext _; refine Prod.ext (by simp) (funext fun i => ?_); fin_cases i <;> simp }
        map_vadd' := fun p v => by
          funext _
          refine Prod.ext (by simp) (funext fun i => ?_)
          fin_cases i <;> simp }
    refine ⟨1, fun _ => 2, 0, A, ?_⟩
    ext p
    simp only [UnitDisk, Set.mem_setOf_eq, LorentzConeProd, LorentzCone, A, AffineMap.coe_mk,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.forall_fin_one]
    constructor
    · intro h; exact ⟨Fin.elim0, (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩⟩
    · rintro ⟨_, h⟩
      have hnn : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
      have hsq := Real.sq_sqrt hnn
      nlinarith [Real.sqrt_nonneg (p 0 ^ 2 + p 1 ^ 2)]
  exact ⟨hbody, hsocp, (cont_hierarchy_inclusions_proved UnitDisk).2.2.2.2.1 hsocp⟩

/-- Any projection of a finite-inequality lifted polyhedron has finitely many extreme points
(active-set injectivity on lifted representatives). -/
lemma projected_polyhedron_extremePoints_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m s : ℕ} (A : AffineMap ℝ (E × (Fin s → ℝ)) (Fin m → ℝ)) :
    ({ x : E | ∃ z : Fin s → ℝ, A (x, z) ∈ NonnegOrthant m }.extremePoints ℝ).Finite := by
  let S : Set E := { x | ∃ z : Fin s → ℝ, A (x, z) ∈ NonnegOrthant m }
  have hchoice : ∀ x : S.extremePoints ℝ, ∃ z : Fin s → ℝ, A (x.1, z) ∈ NonnegOrthant m :=
    fun x => x.2.1
  choose lift hlift using hchoice
  let act : S.extremePoints ℝ → Finset (Fin m) :=
    fun x => Finset.univ.filter (fun i => A (x.1, lift x) i = 0)
  have hinj : Function.Injective act := by
    intro x y hxy
    by_contra hne
    have hneq : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    let dE : E := y.1 - x.1
    let dZ : Fin s → ℝ := lift y - lift x
    let linDiff : Fin m → ℝ := A.linear (dE, dZ)
    have hval : ∀ t : ℝ, A (x.1 + t • dE, lift x + t • dZ) =
        A (x.1, lift x) + t • linDiff := by
      intro t
      have h1 : (x.1 + t • dE, lift x + t • dZ) = (t • (dE, dZ)) +ᵥ (x.1, lift x) := by
        ext <;> simp [vadd_eq_add, add_comm]
      rw [h1, AffineMap.map_vadd, vadd_eq_add, map_smul, add_comm]
    have hdiff : linDiff = A (y.1, lift y) - A (x.1, lift x) := by
      have h1 := hval 1
      have h2 : (x.1 + (1 : ℝ) • dE, lift x + (1 : ℝ) • dZ) = (y.1, lift y) := by
        ext <;> simp [dE, dZ]
      rw [h2, one_smul] at h1
      ext i
      have := congrFun h1 i
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
    have ht_ex : ∃ t : ℝ, 0 < t ∧
        ∀ i : Fin m, 0 ≤ A (x.1, lift x) i + t * linDiff i ∧
                     0 ≤ A (x.1, lift x) i - t * linDiff i := by
      let B : ℝ := 1 + ∑ i : Fin m, |linDiff i|
      have hBpos : 0 < B := by
        have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (linDiff i))
        linarith
      let posIdx := Finset.univ.filter (fun i : Fin m => 0 < A (x.1, lift x) i)
      by_cases hneP : posIdx.Nonempty
      · let minVal := posIdx.inf' hneP (fun i => A (x.1, lift x) i)
        have hminPos : 0 < minVal := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          exact (Finset.mem_filter.mp hi).2
        refine ⟨minVal / B, div_pos hminPos hBpos, fun i => ?_⟩
        by_cases hi : A (x.1, lift x) i = 0
        · have hi_act : i ∈ act x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          rw [hxy] at hi_act
          have hiy : A (y.1, lift y) i = 0 := (Finset.mem_filter.mp hi_act).2
          have hlin0 : linDiff i = 0 := by rw [hdiff]; simp [hi, hiy]
          simp [hi, hlin0]
        · have hpos : 0 < A (x.1, lift x) i :=
            lt_of_le_of_ne (hlift x i) (Ne.symm hi)
          have hmem : i ∈ posIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          have hle_min : minVal ≤ A (x.1, lift x) i := Finset.inf'_le _ hmem
          have hle_B : |linDiff i| ≤ B := by
            have h1 : |linDiff i| ≤ ∑ j : Fin m, |linDiff j| :=
              Finset.single_le_sum (fun j _ => abs_nonneg (linDiff j)) (Finset.mem_univ i)
            linarith
          have hbound : minVal / B * |linDiff i| ≤ A (x.1, lift x) i := by
            calc minVal / B * |linDiff i|
                ≤ minVal / B * B := by gcongr
              _ = minVal := div_mul_cancel₀ minVal (ne_of_gt hBpos)
              _ ≤ A (x.1, lift x) i := hle_min
          have h1 : -(minVal / B * |linDiff i|) ≤ minVal / B * linDiff i := by
            have := neg_abs_le (linDiff i)
            have ht0 : 0 ≤ minVal / B := le_of_lt (div_pos hminPos hBpos)
            nlinarith
          have h2 : minVal / B * linDiff i ≤ minVal / B * |linDiff i| := by
            have := le_abs_self (linDiff i)
            have ht0 : 0 ≤ minVal / B := le_of_lt (div_pos hminPos hBpos)
            nlinarith
          constructor <;> linarith
      · refine ⟨1, zero_lt_one, fun i => ?_⟩
        have hi : A (x.1, lift x) i = 0 := by
          by_contra hne0
          have hpos : 0 < A (x.1, lift x) i := lt_of_le_of_ne (hlift x i) (Ne.symm hne0)
          exact hneP ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
        have hi_act : i ∈ act x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        rw [hxy] at hi_act
        have hiy : A (y.1, lift y) i = 0 := (Finset.mem_filter.mp hi_act).2
        have hlin0 : linDiff i = 0 := by rw [hdiff]; simp [hi, hiy]
        simp [hi, hlin0]
    rcases ht_ex with ⟨t, htpos, htb⟩
    have hplus : x.1 + t • dE ∈ S := by
      refine ⟨lift x + t • dZ, fun i => ?_⟩
      rw [hval t]
      simpa using (htb i).1
    have hminus : x.1 - t • dE ∈ S := by
      refine ⟨lift x + (-t) • dZ, fun i => ?_⟩
      have hsub : x.1 - t • dE = x.1 + (-t) • dE := by rw [neg_smul, sub_eq_add_neg]
      rw [hsub, hval (-t)]
      have := (htb i).2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hseg : x.1 ∈ openSegment ℝ (x.1 + t • dE) (x.1 - t • dE) := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      rw [smul_add, smul_sub]
      module
    have heq : x.1 + t • dE = x.1 := x.2.2 hplus hminus hseg
    have htd : t • dE = 0 := by
      have := congrArg (fun u => u - x.1) heq
      simpa using this
    have hd0 : dE = 0 := (smul_eq_zero.mp htd).resolve_left (ne_of_gt htpos)
    exact hneq (sub_eq_zero.mp hd0).symm
  have hfinSub : Finite (S.extremePoints ℝ) := Finite.of_injective act hinj
  exact Set.toFinite _

theorem step_polyhedron_extreme_points_finite_proved :
    (∀ {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin n))),
      IsPolyhedron P → (P.extremePoints ℝ).Finite) ∧
    (∀ S : Set (EuclideanSpace ℝ (Fin 2)), S ⊆ UnitDisk →
      S ∩ UnitSphere 2 ⊆ S.extremePoints ℝ) := by
  constructor
  · rintro n P ⟨m, a, c, hP⟩
    subst hP
    let A : AffineMap ℝ (EuclideanSpace ℝ (Fin n) × (Fin 0 → ℝ)) (Fin m → ℝ) :=
      { toFun := fun p i => c i - inner ℝ (a i) p.1
        linear :=
          { toFun := fun p i => -(inner ℝ (a i) p.1)
            map_add' := fun u v => by ext i; simp [inner_add_right]; ring
            map_smul' := fun r u => by ext i; simp [inner_smul_right] }
        map_vadd' := fun p v => by
          ext i; simp [vadd_eq_add, inner_add_right]; ring }
    have hEq : { x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, inner ℝ (a i) x ≤ c i } =
        { x | ∃ z : Fin 0 → ℝ, A (x, z) ∈ NonnegOrthant m } := by
      ext x
      simp only [Set.mem_setOf_eq, NonnegOrthant, A, AffineMap.coe_mk, exists_const, sub_nonneg]
    rw [hEq]
    exact projected_polyhedron_extremePoints_finite A
  · intro S hSD u ⟨huS, huSph⟩
    refine ⟨huS, ?_⟩
    intro y hy z hz hseg
    rcases hseg with ⟨a, b, ha, hb, hab, huv⟩
    have hy1 : ‖y‖ ≤ 1 := by
      have := hSD hy; rw [unitDisk_eq_closedBall, Metric.mem_closedBall, dist_zero_right] at this
      exact this
    have hz1 : ‖z‖ ≤ 1 := by
      have := hSD hz; rw [unitDisk_eq_closedBall, Metric.mem_closedBall, dist_zero_right] at this
      exact this
    have hu1 : ‖u‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere, dist_zero_right] using huSph
    have hid : ‖a • y + b • z‖ ^ 2 + a * b * ‖y - z‖ ^ 2 = a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (le_of_lt ha), Real.norm_of_nonneg (le_of_lt hb),
        inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      have haa : a * a = a * (1 - b) := by nlinarith
      have hbb : b * b = b * (1 - a) := by nlinarith
      nlinarith
    rw [huv, hu1, one_pow] at hid
    have hy_sq : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hab_pos : 0 < a * b := mul_pos ha hb
    have hdiff0 : ‖y - z‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖y - z‖]
    have hnorm0 : ‖y - z‖ = 0 := by nlinarith [norm_nonneg (y - z), sq_nonneg ‖y - z‖]
    have hyz : y = z := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    subst hyz
    rw [← add_smul, hab, one_smul] at huv
    exact huv

theorem witness_disk_not_in_mip_lp_proved : ¬ InMipLP UnitDisk := by
  rintro ⟨m, k, s_cont, A, hDisk⟩
  have hfib_fin : ∀ y : Fin k → ℤ,
      ({ x : EuclideanSpace ℝ (Fin 2) |
          ∃ z : Fin s_cont → ℝ, A (x, intToReal y, z) ∈ NonnegOrthant m } ∩
        UnitSphere 2).Finite := by
    intro y
    let S_y : Set (EuclideanSpace ℝ (Fin 2)) :=
      { x | ∃ z : Fin s_cont → ℝ, A (x, intToReal y, z) ∈ NonnegOrthant m }
    have hsub : S_y ⊆ UnitDisk := by
      intro x ⟨z, hz⟩
      rw [hDisk]
      exact ⟨y, z, hz⟩
    have hExtSub : S_y ∩ UnitSphere 2 ⊆ S_y.extremePoints ℝ :=
      step_polyhedron_extreme_points_finite_proved.2 S_y hsub
    let Ay : AffineMap ℝ (EuclideanSpace ℝ (Fin 2) × (Fin s_cont → ℝ)) (Fin m → ℝ) :=
      { toFun := fun p => A (p.1, intToReal y, p.2)
        linear :=
          { toFun := fun p => A.linear (p.1, 0, p.2)
            map_add' := fun u v => by
              have h := A.linear.map_add (u.1, (0 : Fin k → ℝ), u.2) (v.1, 0, v.2)
              simpa using h
            map_smul' := fun c u => by
              have h := A.linear.map_smul c (u.1, (0 : Fin k → ℝ), u.2)
              simpa using h }
        map_vadd' := fun p v => by
          have h := A.map_vadd (p.1, intToReal y, p.2) (v.1, (0 : Fin k → ℝ), v.2)
          simpa [vadd_eq_add] using h }
    exact (projected_polyhedron_extremePoints_finite Ay).subset hExtSub
  have hcov : UnitSphere 2 ⊆
      ⋃ y : Fin k → ℤ,
        ({ x : EuclideanSpace ℝ (Fin 2) |
            ∃ z : Fin s_cont → ℝ, A (x, intToReal y, z) ∈ NonnegOrthant m } ∩
          UnitSphere 2) := by
    intro u hu
    have huD : u ∈ UnitDisk := by
      rw [unitDisk_eq_closedBall, Metric.mem_closedBall, dist_zero_right]
      have : ‖u‖ = 1 := by simpa [UnitSphere, Metric.mem_sphere, dist_zero_right] using hu
      linarith
    rw [hDisk] at huD
    rcases huD with ⟨y, z, hz⟩
    exact Set.mem_iUnion.mpr ⟨y, ⟨z, hz⟩, hu⟩
  have hcnt : (UnitSphere 2).Countable :=
    (Set.countable_iUnion fun y => (hfib_fin y).countable).mono hcov
  -- Inject ℝ into UnitSphere 2 via t ↦ (cos (arctan t + π/2), sin (arctan t + π/2))
  let f : ℝ → UnitSphere 2 := fun t =>
    ⟨WithLp.toLp 2 ![Real.cos (Real.arctan t + Real.pi / 2),
                      Real.sin (Real.arctan t + Real.pi / 2)], by
      simp only [UnitSphere, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq,
        Fin.sum_univ_two, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]⟩
  have hfinj : Function.Injective f := by
    intro t₁ t₂ h
    have hcos : Real.cos (Real.arctan t₁ + Real.pi / 2) =
        Real.cos (Real.arctan t₂ + Real.pi / 2) := by
      have := congrArg (fun p : UnitSphere 2 => p.1 0) h
      simpa [f] using this
    have h1 : Real.arctan t₁ + Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan t₁],
       by linarith [Real.arctan_lt_pi_div_two t₁]⟩
    have h2 : Real.arctan t₂ + Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan t₂],
       by linarith [Real.arctan_lt_pi_div_two t₂]⟩
    have harc := Real.injOn_cos h1 h2 hcos
    exact Real.arctan_injective (by linarith)
  have hSubCnt : Countable (UnitSphere 2) := hcnt.to_subtype
  have hRealCnt : Countable ℝ := Function.Injective.countable hfinj
  -- ℝ is uncountable by Baire category (every singleton has empty interior)
  have hEmpty : interior (Set.univ : Set ℝ) = ∅ := by
    have huniv : (Set.univ : Set ℝ) = ⋃ x : ℝ, ({x} : Set ℝ) := by ext y; simp
    rw [huniv]
    exact interior_iUnion_of_isClosed (fun x => isClosed_singleton) (fun x => by
      rw [IsNowhereDense, closure_singleton, Set.eq_empty_iff_forall_notMem]
      intro y hy
      rcases Metric.isOpen_iff.mp isOpen_interior y hy with ⟨ε, hε, hball⟩
      have hmem : y + ε / 2 ∈ ({x} : Set ℝ) :=
        interior_subset (hball (by
          rw [Metric.mem_ball, Real.dist_eq]
          simp [abs_of_pos (half_pos hε)]; linarith))
      have hyx : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
      rw [Set.mem_singleton_iff] at hmem
      linarith)
  rw [interior_univ] at hEmpty
  exact Set.univ_nonempty.ne_empty hEmpty

/-! ## Witness 2: Density-Matrix Spectrahedron `S₃` -/

lemma psd_diag_nonneg_and_offdiag_le {s : ℕ} {X : Matrix (Fin s) (Fin s) ℝ}
    (hX : X.PosSemidef) :
    (∀ i, 0 ≤ X i i) ∧ (∀ i j, (X i j) ^ 2 ≤ X i i * X j j) := by
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hX).2
  have hsym := hX.isHermitian
  have hdiag : ∀ i, 0 ≤ X i i := by
    intro i
    have h := hq (Pi.single i 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  refine ⟨hdiag, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; nlinarith
  · have h2 : ∀ a b : ℝ, 0 ≤ X i i * a ^ 2 + 2 * X i j * a * b + X j j * b ^ 2 := by
      intro a b
      let v : Fin s → ℝ := a • Pi.single i 1 + b • Pi.single j 1
      have h := hq v
      have hXji : X j i = X i j := by
        have := congrFun (congrFun hsym i) j
        simpa [Matrix.conjTranspose_apply] using this
      have hexp : dotProduct (star v) (X.mulVec v) =
          X i i * a ^ 2 + 2 * X i j * a * b + X j j * b ^ 2 := by
        simp only [v, star_trivial, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.single_apply]
        have hmul : ∀ k : Fin s,
            (∑ l : Fin s, X k l * (a * (if l = i then 1 else 0) + b * (if l = j then 1 else 0))) =
              X k i * a + X k j * b := by
          intro k
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [hlj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro l _ hli; simp [hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp_rw [hmul, add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
        · simp [hXji]; ring
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hki; simp [hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    by_cases hii : X i i = 0
    · have hzero : X i j = 0 := by
        by_contra hne
        have hbad := h2 (-(X j j + 1) / (2 * X i j)) 1
        rw [hii, zero_mul, zero_add] at hbad
        have hsimp : 2 * X i j * (-(X j j + 1) / (2 * X i j)) * 1 = -(X j j + 1) := by
          field_simp [hne]
        linarith
      simp [hii, hzero]
    · have hpos : 0 < X i i := lt_of_le_of_ne (hdiag i) (Ne.symm hii)
      have hdisc := h2 (-(X i j)) (X i i)
      nlinarith

lemma sym3Trace1Map_continuous : Continuous sym3Trace1Map := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [sym3Trace1Map, sym3Trace1Linear, AffineMap.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    fun_prop

lemma sym3Trace1Map_image_R5 :
    sym3Trace1Map '' DensityMatrixS3_R5 = DensityMatrixS3 := by
  ext X
  simp only [Set.mem_image, DensityMatrixS3_R5, DensityMatrixS3, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hx, ?_⟩
    simp [sym3Trace1Map, sym3Trace1Linear, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    ring
  · rintro ⟨hpsd, htr⟩
    let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![X 0 0, X 1 1, X 0 1, X 0 2, X 1 2]
    have hsym := hpsd.isHermitian
    have h10 : X 1 0 = X 0 1 := by
      have := congrFun (congrFun hsym 0) 1; simpa [Matrix.conjTranspose_apply] using this
    have h20 : X 2 0 = X 0 2 := by
      have := congrFun (congrFun hsym 0) 2; simpa [Matrix.conjTranspose_apply] using this
    have h21 : X 2 1 = X 1 2 := by
      have := congrFun (congrFun hsym 1) 2; simpa [Matrix.conjTranspose_apply] using this
    have htr' : X 0 0 + X 1 1 + X 2 2 = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr
    have hEq : sym3Trace1Map x = X := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sym3Trace1Map, sym3Trace1Linear, x, h10, h20, h21]
      linarith
    exact ⟨x, hEq.symm ▸ hpsd, hEq⟩

theorem witness_S3_in_psd_and_compact_convex_proved :
    (IsCompact DensityMatrixS3 ∧ Convex ℝ DensityMatrixS3 ∧
      InContPSD DensityMatrixS3 ∧ InMipPSD DensityMatrixS3) ∧
    (CompactConvexBody DensityMatrixS3_R5 ∧
      InContPSD DensityMatrixS3_R5 ∧ InMipPSD DensityMatrixS3_R5) := by
  -- First prove DensityMatrixS3_R5 is compact, convex, nonempty interior, and in PSD
  have hR5_psd : InContPSD DensityMatrixS3_R5 := by
    refine ⟨3, 0, sym3Trace1Map.comp (LinearMap.fst ℝ _ _).toAffineMap, ?_⟩
    ext x; simp [DensityMatrixS3_R5, PSDCone]
  have hR5_convex : Convex ℝ DensityMatrixS3_R5 :=
    (psdCone_convex 3).affine_preimage sym3Trace1Map
  have hR5_closed : IsClosed DensityMatrixS3_R5 := by
    have heq : DensityMatrixS3_R5 =
        ⋂ v : Fin 3 → ℝ, { x | 0 ≤ dotProduct (star v) ((sym3Trace1Map x).mulVec v) } := by
      ext x
      simp only [DensityMatrixS3_R5, Set.mem_setOf_eq, Set.mem_iInter,
        Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · intro h; exact h.2
      · intro hq
        refine ⟨?_, hq⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.conjTranspose_apply, sym3Trace1Map, sym3Trace1Linear]
    rw [heq]
    refine isClosed_iInter fun v => isClosed_le continuous_const ?_
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three]
    have hcont := sym3Trace1Map_continuous
    have hentry : ∀ i j : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 5) =>
        sym3Trace1Map x i j := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp hcont)
    fun_prop
  have hR5_bdd : Bornology.IsBounded DensityMatrixS3_R5 := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt 5, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have ⟨hdiag, hoff⟩ := psd_diag_nonneg_and_offdiag_le hx
    have hx0 : 0 ≤ x 0 := by simpa [sym3Trace1Map, sym3Trace1Linear] using hdiag 0
    have hx1 : 0 ≤ x 1 := by simpa [sym3Trace1Map, sym3Trace1Linear] using hdiag 1
    have hx2 : 0 ≤ 1 - x 0 - x 1 := by
      have := hdiag 2
      simp [sym3Trace1Map, sym3Trace1Linear] at this
      linarith
    have hx01 : x 0 ^ 2 ≤ 1 := by nlinarith
    have hx11 : x 1 ^ 2 ≤ 1 := by nlinarith
    have hx21 : x 2 ^ 2 ≤ 1 := by
      have := hoff 0 1; simp [sym3Trace1Map, sym3Trace1Linear] at this; nlinarith
    have hx31 : x 3 ^ 2 ≤ 1 := by
      have := hoff 0 2; simp [sym3Trace1Map, sym3Trace1Linear] at this; nlinarith
    have hx41 : x 4 ^ 2 ≤ 1 := by
      have := hoff 1 2; simp [sym3Trace1Map, sym3Trace1Linear] at this; nlinarith
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]
    linarith
  have hR5_compact : IsCompact DensityMatrixS3_R5 :=
    Metric.isCompact_of_isClosed_isBounded hR5_closed hR5_bdd
  have hR5_int : (interior DensityMatrixS3_R5).Nonempty := by
    let x₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1 / 3, 1 / 3, 0, 0, 0]
    refine ⟨x₀, mem_interior.mpr ⟨Metric.ball x₀ (1 / 12), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro x hx
    have hdist : ∀ i : Fin 5, |x i - x₀ i| < 1 / 12 := by
      intro i
      have h1 : |x i - x₀ i| ≤ ‖x - x₀‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - x₀) i
      exact lt_of_le_of_lt h1 (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    have h0 : |x 0 - 1 / 3| < 1 / 12 := by simpa [x₀] using hdist 0
    have h1 : |x 1 - 1 / 3| < 1 / 12 := by simpa [x₀] using hdist 1
    have h2 : |x 2| < 1 / 12 := by simpa [x₀] using hdist 2
    have h3 : |x 3| < 1 / 12 := by simpa [x₀] using hdist 3
    have h4 : |x 4| < 1 / 12 := by simpa [x₀] using hdist 4
    rw [DensityMatrixS3_R5, Set.mem_setOf_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.conjTranspose_apply, sym3Trace1Map, sym3Trace1Linear]
    · simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_three,
        sym3Trace1Map, sym3Trace1Linear, AffineMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      have hx0lo : 1 / 4 < x 0 := by linarith [(abs_lt.mp h0).1]
      have hx1lo : 1 / 4 < x 1 := by linarith [(abs_lt.mp h1).1]
      have hx0hi : x 0 < 5 / 12 := by linarith [(abs_lt.mp h0).2]
      have hx1hi : x 1 < 5 / 12 := by linarith [(abs_lt.mp h1).2]
      have hx2b : -(1 / 12 : ℝ) < x 2 ∧ x 2 < 1 / 12 := abs_lt.mp h2
      have hx3b : -(1 / 12 : ℝ) < x 3 ∧ x 3 < 1 / 12 := abs_lt.mp h3
      have hx4b : -(1 / 12 : ℝ) < x 4 ∧ x 4 < 1 / 12 := abs_lt.mp h4
      nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 0 + v 1),
        sq_nonneg (v 0 - v 2), sq_nonneg (v 0 + v 2),
        sq_nonneg (v 1 - v 2), sq_nonneg (v 1 + v 2),
        sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  -- DensityMatrixS3 is compact via continuous image of DensityMatrixS3_R5
  have hS3_compact : IsCompact DensityMatrixS3 := by
    rw [← sym3Trace1Map_image_R5]
    exact hR5_compact.image sym3Trace1Map_continuous
  have hS3_convex : Convex ℝ DensityMatrixS3 := by
    intro X ⟨hXp, hXt⟩ Y ⟨hYp, hYt⟩ a b ha hb hab
    refine ⟨psd_smul_add hXp hYp ha hb, ?_⟩
    simp [Matrix.trace_add, Matrix.trace_smul, hXt, hYt, hab]
  have hS3_psd : InContPSD DensityMatrixS3 := by
    let block5 : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 5) (Fin 5) ℝ :=
      { toFun := fun X => Matrix.of fun i j =>
          if hi : i.val < 3 then
            if hj : j.val < 3 then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
          else if i = 3 ∧ j = 3 then Matrix.trace X
          else if i = 4 ∧ j = 4 then -(Matrix.trace X)
          else 0
        map_add' := fun X Y => by
          ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Matrix.trace_add]
          split_ifs <;> ring
        map_smul' := fun c X => by
          ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.trace_smul,
            smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring }
    let shift5 : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of fun i j =>
        if i = 3 ∧ j = 3 then (-1 : ℝ)
        else if i = 4 ∧ j = 4 then 1
        else 0
    let A : AffineMap ℝ (Matrix (Fin 3) (Fin 3) ℝ × (Fin 0 → ℝ)) (Matrix (Fin 5) (Fin 5) ℝ) :=
      { toFun := fun p => block5 p.1 + shift5
        linear := block5.comp (LinearMap.fst ℝ _ _)
        map_vadd' := fun p v => by
          simp only [vadd_eq_add, Prod.fst_add, LinearMap.comp_apply, LinearMap.fst_apply, map_add]
          abel }
    refine ⟨5, 0, A, ?_⟩
    ext X
    simp only [DensityMatrixS3, Set.mem_setOf_eq, PSDCone, A, AffineMap.coe_mk, exists_const]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hq5 : ∀ v : Fin 5 → ℝ,
        dotProduct (star v) ((block5 X + shift5).mulVec v) =
          dotProduct (star (fun i : Fin 3 => v ⟨i.val, by omega⟩))
            (X.mulVec (fun i : Fin 3 => v ⟨i.val, by omega⟩)) +
          (Matrix.trace X - 1) * (v 3) ^ 2 + (1 - Matrix.trace X) * (v 4) ^ 2 := by
      intro v
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_five, Fin.sum_univ_three,
        block5, shift5, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.of_apply]
      norm_num
      ring
    constructor
    · rintro ⟨⟨hH, hq⟩, htr⟩
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.add_apply, block5, shift5,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, star_trivial]
        by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
        · simp only [hi, hj, ↓reduceDIte]
          have hne3i : i ≠ 3 := by intro h; subst h; omega
          have hne4i : i ≠ 4 := by intro h; subst h; omega
          have hne3j : j ≠ 3 := by intro h; subst h; omega
          have hne4j : j ≠ 4 := by intro h; subst h; omega
          simp only [hne3i, hne4i, hne3j, hne4j, false_and, and_false, ↓reduceIte, add_zero]
          have := congrFun (congrFun hH ⟨i.val, hi⟩) ⟨j.val, hj⟩
          simpa [Matrix.conjTranspose_apply] using this
        · fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
        · fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
        · fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
      · rw [hq5, htr]; simp only [sub_self, zero_mul, add_zero]; exact hq _
    · rintro ⟨hH5, hq5p⟩
      have htr_ge : 1 ≤ Matrix.trace X := by
        have := hq5p (Pi.single 3 1)
        rw [hq5] at this
        have h3 : (Pi.single 3 (1 : ℝ) : Fin 5 → ℝ) 3 = 1 := Pi.single_eq_same 3 1
        have h4 : (Pi.single 3 (1 : ℝ) : Fin 5 → ℝ) 4 = 0 := Pi.single_eq_of_ne (by decide) 1
        have h012 : ∀ i : Fin 3, (Pi.single 3 (1 : ℝ) : Fin 5 → ℝ) ⟨i.val, by omega⟩ = 0 := by
          intro i; fin_cases i <;> exact Pi.single_eq_of_ne (by decide) 1
        simp only [h3, h4, h012, dotProduct, Matrix.mulVec, star_trivial, zero_mul,
          Finset.sum_const_zero, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
          zero_add, add_zero] at this
        linarith
      have htr_le : Matrix.trace X ≤ 1 := by
        have := hq5p (Pi.single 4 1)
        rw [hq5] at this
        have h4 : (Pi.single 4 (1 : ℝ) : Fin 5 → ℝ) 4 = 1 := Pi.single_eq_same 4 1
        have h3 : (Pi.single 4 (1 : ℝ) : Fin 5 → ℝ) 3 = 0 := Pi.single_eq_of_ne (by decide) 1
        have h012 : ∀ i : Fin 3, (Pi.single 4 (1 : ℝ) : Fin 5 → ℝ) ⟨i.val, by omega⟩ = 0 := by
          intro i; fin_cases i <;> exact Pi.single_eq_of_ne (by decide) 1
        simp only [h3, h4, h012, dotProduct, Matrix.mulVec, star_trivial, zero_mul,
          Finset.sum_const_zero, one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
          zero_add, add_zero] at this
        linarith
      have htr : Matrix.trace X = 1 := le_antisymm htr_le htr_ge
      refine ⟨⟨?_, fun u => ?_⟩, htr⟩
      · ext i j
        have := congrFun (congrFun hH5 ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
        simp only [Matrix.conjTranspose_apply, Matrix.add_apply, block5, shift5,
          LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, star_trivial] at this ⊢
        fin_cases i <;> fin_cases j <;> simpa using this
      · let v : Fin 5 → ℝ := fun k => if hk : k.val < 3 then u ⟨k.val, hk⟩ else 0
        have := hq5p v
        rw [hq5, htr] at this
        simpa [v] using this
  exact ⟨⟨hS3_compact, hS3_convex, hS3_psd,
      (cont_hierarchy_inclusions_proved DensityMatrixS3).2.2.2.2.2.1 hS3_psd⟩,
    ⟨⟨hR5_compact, hR5_convex, hR5_int⟩,
      hR5_psd, (cont_hierarchy_inclusions_proved DensityMatrixS3_R5).2.2.2.2.2.1 hR5_psd⟩⟩

/-! ## Witness 3: Truncated Exponential Epigraph `K_exp` -/

theorem witness_Kexp_in_convex_and_compact_convex_proved :
    CompactConvexBody TruncatedExpEpigraph ∧
    InContConvex TruncatedExpEpigraph ∧
    InMipConvex TruncatedExpEpigraph := by
  have hconv : Convex ℝ TruncatedExpEpigraph := by
    intro p ⟨hp0, hp1, hq0, hq1, hexp_p⟩ q ⟨hp0', hp1', hq0', hq1', hexp_q⟩ a b ha hb hab
    simp only [TruncatedExpEpigraph, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    have hce := convexOn_exp.2 (Set.mem_univ (p 0)) (Set.mem_univ (q 0)) ha hb hab
    simp only [smul_eq_mul] at hce
    linarith [mul_le_mul_of_nonneg_left hexp_p ha, mul_le_mul_of_nonneg_left hexp_q hb]
  have hclosed : IsClosed TruncatedExpEpigraph := by
    have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 0 := PiLp.continuous_apply 2 _ 0
    have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 2) => p 1 := PiLp.continuous_apply 2 _ 1
    have heq : TruncatedExpEpigraph =
        { p | 0 ≤ p 0 } ∩ { p | p 0 ≤ 1 } ∩ { p | 0 ≤ p 1 } ∩
        { p | p 1 ≤ Real.exp 1 } ∩ { p | Real.exp (p 0) ≤ p 1 } := by
      ext p; simp [TruncatedExpEpigraph, and_assoc]
    rw [heq]
    exact (((isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)).inter
      (isClosed_le continuous_const h1)).inter (isClosed_le h1 continuous_const) |>.inter
      (isClosed_le (Real.continuous_exp.comp h0) h1)
  have hbdd : Bornology.IsBounded TruncatedExpEpigraph := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (1 + (Real.exp 1) ^ 2), fun p ⟨hp0, hp1, hq0, hq1, _⟩ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [Real.exp_pos 1]
  have hint : (interior TruncatedExpEpigraph).Nonempty := by
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 2]
    refine ⟨p₀, mem_interior.mpr ⟨Metric.ball p₀ (1 / 10), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro p hp
    have hball : ‖p - p₀‖ < 1 / 10 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have h0 : |p 0 - 1 / 2| < 1 / 10 := by
      have := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) 0) hball
      simpa [p₀] using this
    have h1 : |p 1 - 2| < 1 / 10 := by
      have := lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) 1) hball
      simpa [p₀] using this
    have hp0_lo : 2 / 5 < p 0 := by linarith [(abs_lt.mp h0).1]
    have hp0_hi : p 0 < 3 / 5 := by linarith [(abs_lt.mp h0).2]
    have hp1_lo : 19 / 10 < p 1 := by linarith [(abs_lt.mp h1).1]
    have hp1_hi : p 1 < 21 / 10 := by linarith [(abs_lt.mp h1).2]
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he2 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hexp_bound : Real.exp (p 0) ≤ p 1 := by
      have hmono : Real.exp (p 0) ≤ Real.exp (3 / 5 : ℝ) := Real.exp_le_exp.mpr (le_of_lt hp0_hi)
      have hpow5 : (Real.exp (3 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hlt : (Real.exp (3 / 5 : ℝ)) ^ 5 < (19 / 10 : ℝ) ^ 5 := by
        rw [hpow5]; nlinarith [sq_nonneg (Real.exp 1)]
      have hle : Real.exp (3 / 5 : ℝ) < 19 / 10 := by
        by_contra hge
        have hge' : (19 / 10 : ℝ) ≤ Real.exp (3 / 5 : ℝ) := le_of_not_gt hge
        have : (19 / 10 : ℝ) ^ 5 ≤ (Real.exp (3 / 5 : ℝ)) ^ 5 := by gcongr
        linarith
      linarith
    exact ⟨by linarith, by linarith, by linarith, by linarith, hexp_bound⟩
  exact ⟨⟨Metric.isCompact_of_isClosed_isBounded hclosed hbdd, hconv, hint⟩, hconv,
    (cont_hierarchy_inclusions_proved TruncatedExpEpigraph).2.2.2.2.2.2 hconv⟩

end ConicMIP.Proofs
