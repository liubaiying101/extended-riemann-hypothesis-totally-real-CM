module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStarMat
import Lib.HilbertGalois.Carayol.CarayolLevelCoverExplicit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Blocker B (Part 6c-ii): Exact `proIwahori(w₁)` Level Realization

Using `carayolSimil_mat_star_rel` at `w₁, star w₁` plus a split sibling pair `w₂, star w₂ ∈ W_congr`
over the same rational prime (`w₂.below ℚ = w₁.below ℚ`), constructs `(α_lev, s, a)` whose
`carayolExtraLevelStab` equals `K₀ ∩ proIwahori(w₁)` **exactly**.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma v_eq_one_of_sub_one_lt_one {K : Type*} [Field K] [NumberField K]
    {v : New.FinPlace K} {x : New.LocField v} (hx : Valued.v (x - 1) < 1) : Valued.v x = 1 := by
  have hle : Valued.v x ≤ 1 := by
    rw [show x = 1 + (x - 1) by ring]
    exact Valued.v.map_add_le (by rw [map_one]) hx.le
  refine le_antisymm hle (not_lt.mp fun hlt ↦ ?_)
  have h1 : Valued.v (1 : New.LocField v) < 1 := by
    rw [show (1 : New.LocField v) = x - (x - 1) by ring]
    exact Valued.v.map_sub_lt hlt hx
  rw [map_one] at h1
  exact lt_irrefl _ h1

private lemma v_locMap_lt_one_iff' {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] (f : K →+* L) {u : New.FinPlace K} {w : New.FinPlace L}
    (hw : w.comap f = u) {x : New.LocField u} :
    Valued.v (New.locMap f hw x) < 1 ↔ Valued.v x < 1 := by
  obtain ⟨e, he, h_pow⟩ := New.exists_v_locMap_eq_pow f hw
  rw [h_pow x]
  refine ⟨fun h ↦ by_contra fun hge ↦ h.not_ge (one_le_pow₀ (not_lt.mp hge)),
    fun h ↦ pow_lt_one₀ zero_le h he⟩

private lemma valuation_sub_one_of_gamma1_pair {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    {k : carayolSimilAdelic D d} {ε : (New.Ô ℚ)ˣ}
    (hk_eq : k.val.val * carayolStarAdelic k.val.val =
      carayolCMInclAdelic D (cmCompositum F d) (New.finAdeleIncl ℚ (cmCompositum F d) (ε.val : New.𝔸f ℚ)))
    (hε_lt : Valued.v (New.evalAt w₁ (New.finAdeleIncl ℚ (cmCompositum F d) (ε.val : New.𝔸f ℚ)) - 1) < 1) :
    let φ₁' : D.atFinPlace ((star w₁).below F) ≃ₐ[New.LocField ((star w₁).below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField ((star w₁).below F)) :=
      star_place_below_eq w₁ ▸ φ₁
    (CarayolIsGamma1At φ₁ k ∧ CarayolIsGamma1At φ₁' k) ↔
      carayolLocalMatAt w₁ φ₁ k ∈ New.proIwahori := by
  intro φ₁'
  let E := cmCompositum F d
  let σ : New.LocField (star w₁) →+* New.LocField w₁ := New.conjLoc (star_star w₁)
  let M : Matrix (Fin 2) (Fin 2) (New.LocField w₁) := (carayolLocalMatAt w₁ φ₁ k).val
  let M' : Matrix (Fin 2) (Fin 2) (New.LocField (star w₁)) :=
    carayolSplitMatIso (F := F) (D := D) d (star w₁) φ₁' (carayolEvalAtE D E (star w₁) k.val.val)
  let N : Matrix (Fin 2) (Fin 2) (New.LocField w₁) := M'.map σ
  let ε_w₁ : New.LocField w₁ := New.evalAt w₁ (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))
  have hrel : M.det • N = ε_w₁ • M := carayolSimil_mat_star_rel d w₁ φ₁ hk_eq
  have hσ_v (x : New.LocField (star w₁)) : Valued.v (σ x) = Valued.v x := New.v_conjLoc (star_star w₁) x
  have hε_v1 : Valued.v ε_w₁ = 1 := v_eq_one_of_sub_one_lt_one hε_lt
  constructor
  · rintro ⟨⟨hM_int, hM10, hM11⟩, ⟨_, _, hM'11⟩⟩
    have hM_le (i j) : Valued.v (M i j) ≤ 1 := New.mem_LocInt.mp (hM_int i j)
    have hN11 : Valued.v (N 1 1 - 1) < 1 := by
      have : N 1 1 - 1 = σ (M' 1 1 - 1) := by simp [N, map_sub, map_one]
      rw [this, hσ_v]; exact hM'11
    have hdet_le : Valued.v M.det ≤ 1 := by
      rw [Matrix.det_fin_two]
      exact Valued.v.map_sub_le (by rw [map_mul]; exact mul_le_one' (hM_le 0 0) (hM_le 1 1))
        (by rw [map_mul]; exact mul_le_one' (hM_le 0 1) (hM_le 1 0))
    have h11_eq : M.det * N 1 1 = ε_w₁ * M 1 1 := congrFun (congrFun hrel 1) 1
    have hM00 : Valued.v (M 0 0 - 1) < 1 := by
      have hdecomp : M 0 0 - 1 =
          (-(M 0 0 * (M 1 1 - 1)) + M 0 1 * M 1 0) +
          (-(M.det * (N 1 1 - 1))) +
          ((ε_w₁ - 1) * M 1 1 + (M 1 1 - 1)) := by
        have hd : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
        linear_combination h11_eq - hd
      rw [hdecomp]
      refine Valued.v.map_add_lt (Valued.v.map_add_lt ?_ ?_) ?_
      · refine Valued.v.map_add_lt ?_ ?_
        · rw [Valuation.map_neg, map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hM11 (hM_le 0 0)
        · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hM10 (hM_le 0 1)
      · rw [Valuation.map_neg, map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hN11 hdet_le
      · refine Valued.v.map_add_lt ?_ hM11
        rw [map_mul]; exact mul_lt_one_of_lt_of_le hε_lt (hM_le 1 1)
    refine New.mem_proIwahori.mpr ⟨hM_le, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij; exact hM10
    · fin_cases i <;> [exact hM00; exact hM11]
  · intro hpro
    have hm := New.mem_proIwahori.mp hpro
    have hM_le (i j) : Valued.v (M i j) ≤ 1 := hm.1 i j
    have hM10 : Valued.v (M 1 0) < 1 := hm.2.1 1 0 (by decide)
    have hM00 : Valued.v (M 0 0 - 1) < 1 := hm.2.2 0
    have hM11 : Valued.v (M 1 1 - 1) < 1 := hm.2.2 1
    have hdet_sub1 : Valued.v (M.det - 1) < 1 := by
      have hd : M.det - 1 = (M 0 0 - 1) * M 1 1 + (M 1 1 - 1) - M 0 1 * M 1 0 := by
        rw [Matrix.det_fin_two]; ring
      rw [hd]
      refine Valued.v.map_sub_lt (Valued.v.map_add_lt ?_ hM11) ?_
      · rw [map_mul]; exact mul_lt_one_of_lt_of_le hM00 (hM_le 1 1)
      · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hM10 (hM_le 0 1)
    have hdet_v1 : Valued.v M.det = 1 := v_eq_one_of_sub_one_lt_one hdet_sub1
    have hdet_ne : M.det ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hdet_v1; exact zero_ne_one hdet_v1
    have hN_eq (i j : Fin 2) : N i j = M.det⁻¹ * (ε_w₁ * M i j) := by
      have h := congrFun (congrFun hrel i) j
      dsimp only [Matrix.smul_apply, smul_eq_mul] at h
      rw [← h, ← mul_assoc, inv_mul_cancel₀ hdet_ne, one_mul]
    refine ⟨⟨fun i j ↦ New.mem_LocInt.mpr (hM_le i j), hM10, hM11⟩, ⟨fun i j ↦ ?_, ?_, ?_⟩⟩
    · rw [New.mem_LocInt, ← hσ_v, show σ (M' i j) = N i j from rfl, hN_eq, map_mul, map_inv₀,
        map_mul, hdet_v1, hε_v1, inv_one, one_mul, one_mul]
      exact hM_le i j
    · rw [← hσ_v, show σ (M' 1 0) = N 1 0 from rfl, hN_eq, map_mul, map_inv₀, map_mul,
        hdet_v1, hε_v1, inv_one, one_mul, one_mul]
      exact hM10
    · rw [← hσ_v, map_sub, map_one, show σ (M' 1 1) = N 1 1 from rfl, hN_eq]
      have hdecomp : M.det⁻¹ * (ε_w₁ * M 1 1) - 1 =
          M.det⁻¹ * ((ε_w₁ - 1) * M 1 1 + (M 1 1 - 1) - (M.det - 1)) := by
        field_simp [hdet_ne]; ring
      rw [hdecomp, map_mul, map_inv₀, hdet_v1, inv_one, one_mul]
      refine Valued.v.map_sub_lt (Valued.v.map_add_lt ?_ hM11) hdet_sub1
      rw [map_mul]; exact mul_lt_one_of_lt_of_le hε_lt (hM_le 1 1)

/-- **Exact `proIwahori(w₁)` level realization via Blocker B**: given `W_congr` containing a split
sibling pair `w₂, star w₂` above `w₁.below ℚ`, constructs `(α_lev, s, a)` supported on
`W_congr ∪ {w₁, star w₁}` whose `carayolExtraLevelStab` equals `K₀ ∩ proIwahori(w₁)` **exactly**. -/
theorem exists_carayol_extraLevel_proIwahori {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ)
    (W_congr : Finset (New.FinPlace (cmCompositum F d)))
    (m : New.FinPlace (cmCompositum F d) → ℕ)
    (hm_pos : ∀ w ∈ W_congr, 0 < m w)
    (hW_not_neg : ∀ w ∈ W_congr, w ∉ carayolSplitNegHalf (F := F) d Q b)
    (w₁ : New.FinPlace (cmCompositum F d))
    (hw₁_not_W : w₁ ∉ W_congr) (_hsw₁_not_W : star w₁ ∉ W_congr)
    (hw₁_not_neg : w₁ ∉ carayolSplitNegHalf (F := F) d Q b)
    (hsw₁_not_neg : star w₁ ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hφ₁_max : ∀ x : carayolLocalAlg D (cmCompositum F d) w₁,
      x ∈ localCarayolOrder 𝒪 d w₁ ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ x i j ∈ New.LocInt w₁)
    (hφ₁'_max : ∀ x : carayolLocalAlg D (cmCompositum F d) (star w₁),
      x ∈ localCarayolOrder 𝒪 d (star w₁) ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d (star w₁) (star_place_below_eq w₁ ▸ φ₁) x i j ∈
          New.LocInt (star w₁))
    (w₂ : New.FinPlace (cmCompositum F d)) (hw₂_W : w₂ ∈ W_congr) (hsw₂_W : star w₂ ∈ W_congr)
    (hw₂_below : w₂.below ℚ = w₁.below ℚ)
    (φ₂ : D.atFinPlace (w₂.below F) ≃ₐ[New.LocField (w₂.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₂.below F)))
    (hφ₂_max : ∀ x : carayolLocalAlg D (cmCompositum F d) w₂,
      x ∈ localCarayolOrder 𝒪 d w₂ ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w₂ φ₂ x i j ∈ New.LocInt w₂)
    (hφ₂'_max : ∀ x : carayolLocalAlg D (cmCompositum F d) (star w₂),
      x ∈ localCarayolOrder 𝒪 d (star w₂) ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d (star w₂) (star_place_below_eq w₂ ▸ φ₂) x i j ∈
          New.LocInt (star w₂)) :
    ∃ (α_lev : 𝓞 (cmCompositum F d)) (s : ℕ)
      (a : Fin s → carayolAdelicAlg D (cmCompositum F d)),
      α_lev ≠ 0 ∧
      (∀ w : New.FinPlace (cmCompositum F d), α_lev ∈ w.asIdeal ↔ w ∈ W_congr ∨ w = w₁ ∨ w = star w₁) ∧
      (∀ j : Fin s,
        carayolCMInclAdelic D (cmCompositum F d)
          (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (α_lev : cmCompositum F d)) *
          a j ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) ∧
      ∀ (N₁ m_b : ℕ) (k : carayolSimilAdelic D d),
        k ∈ carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a ↔
          (k ∈ carayolLevelStab 𝒪 d α Q b N₁ m_b ∧
            (∀ w ∈ W_congr, ∃ y ∈ localCarayolOrder 𝒪 d w,
              carayolEvalAtE D (cmCompositum F d) w k.val.val - 1 =
                ((New.uniformizer w).val ^ (m w)) • y) ∧
            carayolLocalMatAt w₁ φ₁ k ∈ New.proIwahori) := by
  let E := cmCompositum F d
  let φ₁' := star_place_below_eq w₁ ▸ φ₁
  obtain ⟨α₁, s₁, a₁, hα₁_ne, hα₁_mem, ha₁_tor, ha₁_mp, ha₁_mpr⟩ :=
    exists_carayol_extraLevel_at_places 𝒪 d α Q b W_congr m hm_pos hW_not_neg w₁ hw₁_not_W
      hw₁_not_neg φ₁ hφ₁_max
  obtain ⟨α₂, s₂, a₂, hα₂_ne, hα₂_mem, ha₂_tor, ha₂_mp, ha₂_mpr⟩ :=
    exists_carayol_extraLevel_at_places 𝒪 d α Q b ∅ m (fun _ h ↦ absurd h (Finset.notMem_empty _))
      (fun _ h ↦ absurd h (Finset.notMem_empty _)) (star w₁) (Finset.notMem_empty _)
      hsw₁_not_neg φ₁' hφ₁'_max
  let α_lev : 𝓞 E := α₁ * α₂
  let a : Fin (s₁ + s₂) → carayolAdelicAlg D E := Fin.append a₁ a₂
  have hα_ne : α_lev ≠ 0 := mul_ne_zero hα₁_ne hα₂_ne
  have hα_mem (w : New.FinPlace E) : α_lev ∈ w.asIdeal ↔ w ∈ W_congr ∨ w = w₁ ∨ w = star w₁ := by
    rw [w.isPrime.mul_mem_iff_mem_or_mem, hα₁_mem, hα₂_mem]; simp [or_assoc]
  have ha_tor (j : Fin (s₁ + s₂)) :
      carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) * a j ∈
        carayolSelfDualAdelicLat 𝒪 d α Q b := by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp only [a, Fin.append_left]
      have hmul : carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) * a₁ i =
          carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α₂ : E)) *
            (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α₁ : E)) * a₁ i) := by
        rw [← mul_assoc, ← map_mul, ← map_mul]; congr 2; push_cast [α_lev]; ring
      rw [hmul]; exact carayolSelfDualAdelicLat_cmMul 𝒪 d α Q b α₂ (ha₁_tor i)
    · simp only [a, Fin.append_right]
      have hmul : carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) * a₂ i =
          carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α₁ : E)) *
            (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α₂ : E)) * a₂ i) := by
        rw [← mul_assoc, ← map_mul, ← map_mul]; congr 2
      rw [hmul]; exact carayolSelfDualAdelicLat_cmMul 𝒪 d α Q b α₁ (ha₂_tor i)
  refine ⟨α_lev, s₁ + s₂, a, hα_ne, hα_mem, ha_tor, fun N₁ m_b k ↦ ?_⟩
  have hstab_iff : k ∈ carayolExtraLevelStab 𝒪 d α Q b N₁ m_b (s₁ + s₂) a ↔
      k ∈ carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s₁ a₁ ∧
      k ∈ carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s₂ a₂ := by
    refine ⟨fun hk ↦ ⟨⟨hk.1, fun i ↦ by simpa [a] using hk.2 (Fin.castAdd s₂ i)⟩,
      ⟨hk.1, fun i ↦ by simpa [a] using hk.2 (Fin.natAdd s₁ i)⟩⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.1, fun j ↦ Fin.addCases (fun i ↦ by simpa [a] using h1.2 i)
        (fun i ↦ by simpa [a] using h2.2 i) j⟩⟩
  have heps_of_W (hk_base : k ∈ carayolLevelStab 𝒪 d α Q b N₁ m_b)
      (hk_W : ∀ w ∈ W_congr, ∃ y ∈ localCarayolOrder 𝒪 d w,
        carayolEvalAtE D E w k.val.val - 1 = ((New.uniformizer w).val ^ (m w)) • y) :
      ∃ ε : (New.Ô ℚ)ˣ,
        k.val.val * carayolStarAdelic k.val.val =
          carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) ∧
        Valued.v (New.evalAt w₁ (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) - 1) < 1 := by
    obtain ⟨ε, hε_eq⟩ : ∃ ε : (New.Ô ℚ)ˣ,
        k.val.val * carayolStarAdelic k.val.val =
          carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) := by
      obtain ⟨c, ε, hc_pos, hrel⟩ := k.property
      have hc1 : c = 1 :=
        (rat_pos_mul_unit_Ô_inj hc_pos (carayolSimilScaleVal_pos k)
          (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re
            (hrel.symm.trans k.property.choose_spec.choose_spec.2)))).trans hk_base.1
      rw [hc1, map_one, one_mul] at hrel
      exact ⟨ε, hrel⟩
    refine ⟨ε, hε_eq, ?_⟩
    obtain ⟨y₂, hy₂, hky₂⟩ := hk_W w₂ hw₂_W
    obtain ⟨y₂', hy₂', hky₂'⟩ := hk_W (star w₂) hsw₂_W
    let M₂ := carayolSplitMatIso (F := F) (D := D) d w₂ φ₂ (carayolEvalAtE D E w₂ k.val.val)
    let N₂ := (carayolSplitMatIso (F := F) (D := D) d (star w₂) (star_place_below_eq w₂ ▸ φ₂)
      (carayolEvalAtE D E (star w₂) k.val.val)).map (New.conjLoc (star_star w₂))
    let ε_w₂ : New.LocField w₂ := New.evalAt w₂ (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))
    have hM₂_sub (i j) : Valued.v ((M₂ - 1) i j) < 1 := by
      have h1 : M₂ - 1 = ((New.uniformizer w₂).val ^ m w₂) •
          carayolSplitMatIso (F := F) (D := D) d w₂ φ₂ y₂ := by
        rw [← map_one (carayolSplitMatIso (F := F) (D := D) d w₂ φ₂), ← map_sub, hky₂, map_smul]
      rw [h1, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, New.v_uniformizer]
      have hy_le : Valued.v (carayolSplitMatIso (F := F) (D := D) d w₂ φ₂ y₂ i j) ≤ 1 :=
        New.mem_LocInt.mp ((hφ₂_max y₂).mp hy₂ i j)
      have hpow_lt : (WithZero.exp (-1 : ℤ)) ^ m w₂ < 1 := by
        rw [← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one, ← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by have := hm_pos w₂ hw₂_W; omega)
      exact mul_lt_one_of_lt_of_le hpow_lt hy_le
    have hN₂_sub (i j) : Valued.v ((N₂ - 1) i j) < 1 := by
      have h1 : carayolSplitMatIso (F := F) (D := D) d (star w₂) (star_place_below_eq w₂ ▸ φ₂)
            (carayolEvalAtE D E (star w₂) k.val.val) - 1 =
          ((New.uniformizer (star w₂)).val ^ m (star w₂)) •
            carayolSplitMatIso (F := F) (D := D) d (star w₂) (star_place_below_eq w₂ ▸ φ₂) y₂' := by
        rw [← map_one (carayolSplitMatIso (F := F) (D := D) d (star w₂) _), ← map_sub, hky₂', map_smul]
      have h2 : (N₂ - 1) i j = New.conjLoc (star_star w₂)
          ((carayolSplitMatIso (F := F) (D := D) d (star w₂) (star_place_below_eq w₂ ▸ φ₂)
            (carayolEvalAtE D E (star w₂) k.val.val) - 1) i j) := by
        fin_cases i <;> fin_cases j <;> simp [N₂, map_sub, map_one]
      rw [h2, New.v_conjLoc, h1, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, New.v_uniformizer]
      have hy_le : Valued.v (carayolSplitMatIso (F := F) (D := D) d (star w₂) _ y₂' i j) ≤ 1 :=
        New.mem_LocInt.mp ((hφ₂'_max y₂').mp hy₂' i j)
      have hpow_lt : (WithZero.exp (-1 : ℤ)) ^ m (star w₂) < 1 := by
        rw [← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one, ← WithZero.exp_zero]
        exact WithZero.exp_lt_exp.mpr (by have := hm_pos (star w₂) hsw₂_W; omega)
      exact mul_lt_one_of_lt_of_le hpow_lt hy_le
    have hrel₂ : M₂.det • N₂ = ε_w₂ • M₂ := carayolSimil_mat_star_rel d w₂ φ₂ hε_eq
    have hM₂_le (i j) : Valued.v (M₂ i j) ≤ 1 := by
      rw [show M₂ i j = (M₂ - 1) i j + (1 : Matrix (Fin 2) (Fin 2) _) i j by simp]
      exact Valued.v.map_add_le (hM₂_sub i j).le (by fin_cases i <;> fin_cases j <;> simp)
    have hdet₂_sub : Valued.v (M₂.det - 1) < 1 := by
      have hd : M₂.det - 1 = ((M₂ - 1) 0 0) * M₂ 1 1 + (M₂ - 1) 1 1 - M₂ 0 1 * (M₂ - 1) 1 0 := by
        rw [Matrix.det_fin_two]; simp; ring
      rw [hd]
      refine Valued.v.map_sub_lt (Valued.v.map_add_lt ?_ (hM₂_sub 1 1)) ?_
      · rw [map_mul]; exact mul_lt_one_of_lt_of_le (hM₂_sub 0 0) (hM₂_le 1 1)
      · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le (hM₂_sub 1 0) (hM₂_le 0 1)
    have hε_w₂ : Valued.v (ε_w₂ - 1) < 1 := by
      have h00 := congrFun (congrFun hrel₂ 0) 0
      dsimp only [Matrix.smul_apply, smul_eq_mul] at h00
      have hM₂_00_v1 : Valued.v (M₂ 0 0) = 1 :=
        v_eq_one_of_sub_one_lt_one (by simpa using hM₂_sub 0 0)
      have hN₂_00_le : Valued.v (N₂ 0 0) ≤ 1 := by
        rw [show N₂ 0 0 = (N₂ - 1) 0 0 + 1 by simp]
        exact Valued.v.map_add_le (hN₂_sub 0 0).le (by simp)
      have hmul_lt : Valued.v ((ε_w₂ - 1) * M₂ 0 0) < 1 := by
        have hd : (ε_w₂ - 1) * M₂ 0 0 =
            (M₂.det - 1) * N₂ 0 0 + (N₂ - 1) 0 0 - (M₂ - 1) 0 0 := by
          have hN0 : (N₂ - 1) 0 0 = N₂ 0 0 - 1 := by simp
          have hM0 : (M₂ - 1) 0 0 = M₂ 0 0 - 1 := by simp
          rw [hN0, hM0]; linear_combination -h00
        rw [hd]
        refine Valued.v.map_sub_lt (Valued.v.map_add_lt ?_ (hN₂_sub 0 0)) (hM₂_sub 0 0)
        rw [map_mul]; exact mul_lt_one_of_lt_of_le hdet₂_sub hN₂_00_le
      rwa [map_mul, hM₂_00_v1, mul_one] at hmul_lt
    have hε_Q : Valued.v ((ε.val : New.𝔸f ℚ) (w₁.below ℚ) - 1) < 1 := by
      have h2 : ε_w₂ - 1 = New.locMap (algebraMap ℚ E) rfl ((ε.val : New.𝔸f ℚ) (w₂.below ℚ) - 1) := by
        rw [map_sub, map_one]; exact congrArg (· - 1) (New.adeleMap_apply (algebraMap ℚ E) rfl _)
      rw [h2] at hε_w₂
      have hlt2 := (v_locMap_lt_one_iff' (algebraMap ℚ E) rfl).mp hε_w₂
      have hcast : ∀ (u₁ u₂ : New.FinPlace ℚ), u₁ = u₂ →
          Valued.v ((ε.val : New.𝔸f ℚ) u₁ - 1) < 1 → Valued.v ((ε.val : New.𝔸f ℚ) u₂ - 1) < 1 := by
        rintro _ _ rfl h; exact h
      exact hcast _ _ hw₂_below hlt2
    have h1 : New.evalAt w₁ (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) - 1 =
        New.locMap (algebraMap ℚ E) rfl ((ε.val : New.𝔸f ℚ) (w₁.below ℚ) - 1) := by
      rw [map_sub, map_one]; exact congrArg (· - 1) (New.adeleMap_apply (algebraMap ℚ E) rfl _)
    rw [h1]
    exact (v_locMap_lt_one_iff' (algebraMap ℚ E) rfl).mpr hε_Q
  rw [hstab_iff]
  constructor
  · rintro ⟨hk1, hk2⟩
    obtain ⟨hk_W, hG1⟩ := ha₁_mp N₁ m_b k hk1
    obtain ⟨_, hG1'⟩ := ha₂_mp N₁ m_b k hk2
    obtain ⟨ε, hε_eq, hε_lt⟩ := heps_of_W hk1.1 hk_W
    exact ⟨hk1.1, hk_W, (valuation_sub_one_of_gamma1_pair d w₁ φ₁ hε_eq hε_lt).mp ⟨hG1, hG1'⟩⟩
  · rintro ⟨hk_base, hk_W, hpro⟩
    obtain ⟨ε, hε_eq, hε_lt⟩ := heps_of_W hk_base hk_W
    obtain ⟨hG1, hG1'⟩ := (valuation_sub_one_of_gamma1_pair d w₁ φ₁ hε_eq hε_lt).mpr hpro
    exact ⟨ha₁_mpr N₁ m_b k hk_base hk_W hG1,
      ha₂_mpr N₁ m_b k hk_base (fun _ h ↦ absurd h (Finset.notMem_empty _)) hG1'⟩

end Lib.HilbertGalois.Carayol
