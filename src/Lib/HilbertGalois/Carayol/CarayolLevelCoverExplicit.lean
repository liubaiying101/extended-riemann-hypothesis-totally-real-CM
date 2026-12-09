module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.Adelic.Adeles.IdeleModulus
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# Blocker B (Part 6b): Arbitrary Congruence & `Γ₁(w₁)` Level Realization

1. `CarayolIsGamma1At`: local `Γ₁(w₁)` congruence condition (`M ∈ M₂(LocInt w₁)`, `c ≡ 0`,
   `d ≡ 1 mod ϖ_{w₁}`).
2. `exists_carayol_extraLevel_at_places`: constructs explicit `(α_lev, s, a)` realizing arbitrary
   local congruence level `m w` at every `w ∈ W_congr` and exact `Γ₁(w₁)` at an auxiliary split
   place `w₁ ∉ W_congr`, with `α_lev` supported strictly on `W_congr ∪ {w₁}`!
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Local `Γ₁(w₁)` congruence condition for `φ : D_{v₁} ≃ₐ M₂(LocField v₁)` via
`carayolSplitMatIso`: integral entries, `c ≡ 0 mod ϖ`, and `d ≡ 1 mod ϖ`. -/
def CarayolIsGamma1At {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w₁ : New.FinPlace (cmCompositum F d)}
    (φ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (k : carayolSimilAdelic D d) : Prop :=
  let M : Matrix (Fin 2) (Fin 2) (New.LocField w₁) :=
    carayolSplitMatIso (F := F) (D := D) d w₁ φ
      (carayolEvalAtE D (cmCompositum F d) w₁ k.val.val)
  (∀ i j, M i j ∈ New.LocInt w₁) ∧
    (Valued.v (M 1 0) < 1) ∧
    (Valued.v (M 1 1 - 1) < 1)

/-- Explicit construction of `(α_lev, a)` realizing arbitrary local congruence level `m w` at every
`w ∈ W_congr` AND exact `Γ₁(w₁)` at an auxiliary split place `w₁ ∉ W_congr` (where `ℳ_{w₁}` is
maximal `M₂(LocInt w₁)`), with `α_lev` supported strictly on `W_congr ∪ {w₁}`! -/
theorem exists_carayol_extraLevel_at_places {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ)
    (W_congr : Finset (New.FinPlace (cmCompositum F d)))
    (m : New.FinPlace (cmCompositum F d) → ℕ)
    (hm_pos : ∀ w ∈ W_congr, 0 < m w)
    (hW_not_neg : ∀ w ∈ W_congr, w ∉ carayolSplitNegHalf (F := F) d Q b)
    (w₁ : New.FinPlace (cmCompositum F d)) (hw₁_not_W : w₁ ∉ W_congr)
    (hw₁_not_neg : w₁ ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (hφ₁_max : ∀ x : carayolLocalAlg D (cmCompositum F d) w₁,
      x ∈ localCarayolOrder 𝒪 d w₁ ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w₁ φ₁ x i j ∈ New.LocInt w₁) :
    ∃ (α_lev : 𝓞 (cmCompositum F d)) (s : ℕ)
      (a : Fin s → carayolAdelicAlg D (cmCompositum F d)),
      α_lev ≠ 0 ∧
      (∀ w : New.FinPlace (cmCompositum F d), α_lev ∈ w.asIdeal ↔ w ∈ W_congr ∨ w = w₁) ∧
      (∀ j : Fin s,
        carayolCMInclAdelic D (cmCompositum F d)
          (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (α_lev : cmCompositum F d)) *
          a j ∈ carayolSelfDualAdelicLat 𝒪 d α Q b) ∧
      (∀ (N₁ m_b : ℕ) (k : carayolSimilAdelic D d),
        k ∈ carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a →
        (∀ w ∈ W_congr, ∃ y ∈ localCarayolOrder 𝒪 d w,
          carayolEvalAtE D (cmCompositum F d) w k.val.val - 1 =
            ((New.uniformizer w).val ^ (m w)) • y) ∧
        CarayolIsGamma1At φ₁ k) ∧
      (∀ (N₁ m_b : ℕ) (k : carayolSimilAdelic D d),
        k ∈ carayolLevelStab 𝒪 d α Q b N₁ m_b →
        (∀ w ∈ W_congr, ∃ y ∈ localCarayolOrder 𝒪 d w,
          carayolEvalAtE D (cmCompositum F d) w k.val.val - 1 =
            ((New.uniformizer w).val ^ (m w)) • y) →
        CarayolIsGamma1At φ₁ k →
        k ∈ carayolExtraLevelStab 𝒪 d α Q b N₁ m_b s a) := by
  let E := cmCompositum F d
  let I_lev : Ideal (𝓞 E) := (∏ w ∈ W_congr, w.asIdeal ^ m w) * w₁.asIdeal
  obtain ⟨n, hn_ne, α_lev, hα_span⟩ := New.exists_ideal_pow_eq_span_singleton I_lev
  have hI_ne_bot : I_lev ≠ ⊥ := by
    refine mul_ne_zero ?_ w₁.ne_bot
    exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ w.ne_bot
  have hα_ne : α_lev ≠ 0 := fun h0 ↦
    pow_ne_zero n hI_ne_bot (by rw [hα_span, h0]; exact Ideal.span_singleton_eq_bot.mpr rfl)
  have hα_mem (w : New.FinPlace E) : α_lev ∈ w.asIdeal ↔ w ∈ W_congr ∨ w = w₁ := by
    rw [← Ideal.span_singleton_le_iff_mem, ← hα_span, w.isPrime.pow_le_iff hn_ne,
      w.isPrime.mul_le, w.isPrime.prod_le]
    constructor
    · rintro (⟨u, hu, hpow⟩ | h1)
      · left
        have hle := w.isPrime.le_of_pow_le hpow
        exact (u.ext (u.isMaximal.eq_of_le w.isPrime.ne_top hle)) ▸ hu
      · right; exact (w₁.ext (w₁.isMaximal.eq_of_le w.isPrime.ne_top h1)).symm
    · rintro (hw | rfl)
      · left; exact ⟨w, hw, Ideal.pow_le_self (hm_pos w hw).ne'⟩
      · right; exact le_rfl
  have hα_div_W (w : New.FinPlace E) (hw : w ∈ W_congr) :
      algebraMap E (New.LocField w) (α_lev : E) *
        ((New.uniformizer w).val ^ m w)⁻¹ ∈ New.LocInt w := by
    have hdvd : w.asIdeal ^ m w ∣ Ideal.span {α_lev} := by
      rw [← hα_span]
      exact dvd_trans
        (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun u ↦ u.asIdeal ^ m u) hw) _)
        (dvd_pow_self I_lev hn_ne)
    have hmem_pow : α_lev ∈ w.asIdeal ^ m w :=
      Ideal.le_of_dvd hdvd (Ideal.subset_span (Set.mem_singleton α_lev))
    have hval_le : Valued.v (algebraMap E (New.LocField w) (α_lev : E)) ≤
        WithZero.exp (-(m w : ℤ)) := by
      rw [New.v_algebraMap_eq_intValuation]
      exact (w.intValuation_le_pow_iff_mem α_lev (m w)).mpr hmem_pow
    rw [New.mem_LocInt, map_mul, map_inv₀, map_pow, New.v_uniformizer, ← WithZero.exp_nsmul,
      smul_neg, nsmul_eq_mul, mul_one, WithZero.inv_exp, neg_neg]
    calc Valued.v (algebraMap E (New.LocField w) (α_lev : E)) * WithZero.exp (m w : ℤ)
        ≤ WithZero.exp (-(m w : ℤ)) * WithZero.exp (m w : ℤ) := by gcongr
      _ = 1 := by rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
  have hα_div_w1 : algebraMap E (New.LocField w₁) (α_lev : E) *
      (New.uniformizer w₁).val⁻¹ ∈ New.LocInt w₁ := by
    have hmem : α_lev ∈ w₁.asIdeal := (hα_mem w₁).mpr (Or.inr rfl)
    have hval_lt : Valued.v (algebraMap E (New.LocField w₁) (α_lev : E)) < 1 := by
      rw [New.v_algebraMap_eq_intValuation]
      exact (w₁.intValuation_lt_one_iff_mem α_lev).mpr hmem
    rw [New.mem_LocInt, mul_comm]
    exact New.v_uniformizer_inv_mul_le_one_iff.mpr hval_lt
  let eW : Fin W_congr.card ≃ W_congr := W_congr.equivFin.symm
  let E1_mat : Matrix (Fin 2) (Fin 2) (New.LocField w₁) :=
    !![0, (New.uniformizer w₁).val⁻¹; 0, 0]
  let a_w1 : carayolAdelicAlg D E :=
    carayolSingleAdd D d w₁ ((carayolSplitMatIso (F := F) (D := D) d w₁ φ₁).symm E1_mat)
  let a_W (i : Fin W_congr.card) : carayolAdelicAlg D E :=
    let w := (eW i).1
    carayolSingleAdd D d w ((((New.uniformizer w).val ^ m w)⁻¹) • (1 : carayolLocalAlg D E w))
  let a : Fin (W_congr.card + 1) → carayolAdelicAlg D E := Fin.snoc a_W a_w1
  have hLocal_eq (w : New.FinPlace E) (hnot : w ∉ carayolSplitNegHalf (F := F) d Q b) :
      carayolSelfDualLocal 𝒪 d α Q b w = (localCarayolOrder 𝒪 d w).toAddSubgroup := by
    simp [carayolSelfDualLocal, hnot]
  refine ⟨α_lev, W_congr.card + 1, a, hα_ne, hα_mem, fun j w ↦ ?_, ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [a, Fin.snoc_last, map_mul]
      by_cases hw : w = w₁
      · rcases hw.symm with rfl
        rw [hLocal_eq w₁ hw₁_not_neg, carayolEvalAtE_singleAdd_same]
        change _ ∈ localCarayolOrder 𝒪 d w₁
        rw [hφ₁_max]
        have hcm : carayolEvalAtE D E w₁
              (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E))) =
            algebraMap (New.LocField w₁) (carayolLocalAlg D E w₁)
              (algebraMap E (New.LocField w₁) (α_lev : E)) :=
          QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
        rw [hcm, map_mul, AlgEquiv.commutes, AlgEquiv.apply_symm_apply]
        intro p q; fin_cases p <;> fin_cases q <;>
          simp [E1_mat, Matrix.algebraMap_eq_diagonal, hα_div_w1, zero_mem]
      · rw [carayolEvalAtE_singleAdd_ne hw, mul_zero]; exact zero_mem _
    · simp only [a, Fin.snoc_castSucc, map_mul]
      let u := (eW i).1
      by_cases hw : w = u
      · rcases hw with rfl
        rw [hLocal_eq u (hW_not_neg u (eW i).2), carayolEvalAtE_singleAdd_same]
        change _ ∈ localCarayolOrder 𝒪 d u
        have hcm : carayolEvalAtE D E u
              (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E))) =
            algebraMap (New.LocField u) (carayolLocalAlg D E u)
              (algebraMap E (New.LocField u) (α_lev : E)) :=
          QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
        rw [hcm, mul_smul_comm, mul_one,
          Algebra.algebraMap_eq_smul_one (R := New.LocField u) (A := carayolLocalAlg D E u),
          smul_smul, mul_comm]
        let c_int : New.LocInt u := ⟨_, hα_div_W u (eW i).2⟩
        have hEq : (algebraMap E (New.LocField u) (α_lev : E) *
              ((New.uniformizer u).val ^ m u)⁻¹) • (1 : carayolLocalAlg D E u) =
            algebraMap (New.LocField u) (carayolLocalAlg D E u)
              (algebraMap (New.LocInt u) (New.LocField u) c_int) := by
          rw [Algebra.algebraMap_eq_smul_one (R := New.LocField u) (A := carayolLocalAlg D E u)]
          rfl
        change (algebraMap E (New.LocField u) (α_lev : E) *
          ((New.uniformizer u).val ^ m u)⁻¹) • (1 : carayolLocalAlg D E u) ∈ localCarayolOrder 𝒪 d u
        rw [hEq]; exact Subring.subset_closure (Or.inl ⟨c_int, rfl⟩)
      · rw [carayolEvalAtE_singleAdd_ne hw, mul_zero]; exact zero_mem _
  · intro N₁ m_b k hk
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · let i := eW.symm ⟨w, hw⟩
      have hi : (eW i).1 = w := congrArg Subtype.val (eW.apply_symm_apply ⟨w, hw⟩)
      have h_aW : a_W i =
          carayolSingleAdd D d w (((New.uniformizer w).val ^ m w)⁻¹ • (1 : carayolLocalAlg D E w)) := by
        dsimp only [a_W]; generalize (eW i).1 = u at hi ⊢; rcases hi with rfl; rfl
      have hki := hk.2 (Fin.castSucc i) w
      simp only [a, Fin.snoc_castSucc, map_sub, map_mul, h_aW,
        carayolEvalAtE_singleAdd_same, hLocal_eq w (hW_not_neg w hw)] at hki
      refine ⟨_, hki, ?_⟩
      have hπ_ne : (New.uniformizer w).val ^ m w ≠ 0 := pow_ne_zero _ (New.uniformizer w).ne_zero
      rw [smul_sub, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hπ_ne, one_smul,
        smul_smul, mul_inv_cancel₀ hπ_ne, one_smul]
    · have hk1 := hk.2 (Fin.last _) w₁
      simp only [a, Fin.snoc_last, map_sub, map_mul, a_w1, carayolEvalAtE_singleAdd_same,
        hLocal_eq w₁ hw₁_not_neg] at hk1
      change _ ∈ localCarayolOrder 𝒪 d w₁ at hk1
      rw [hφ₁_max, map_sub, map_mul, AlgEquiv.apply_symm_apply] at hk1
      have hM_int : ∀ i j, carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
          (carayolEvalAtE D E w₁ k.val.val) i j ∈ New.LocInt w₁ := by
        have hk_ord : carayolEvalAtE D E w₁ k.val.val ∈ localCarayolOrder 𝒪 d w₁ := by
          have h1 := (hk.1.2.1 (carayolSingleAdd D d w₁ 1) (fun v ↦ by
            by_cases hv : v = w₁
            · rcases hv.symm with rfl; rw [hLocal_eq w₁ hw₁_not_neg, carayolEvalAtE_singleAdd_same]
              exact (localCarayolOrder 𝒪 d w₁).one_mem
            · rw [carayolEvalAtE_singleAdd_ne hv]; exact zero_mem _)).1 w₁
          rw [map_mul, carayolEvalAtE_singleAdd_same, one_mul, hLocal_eq w₁ hw₁_not_neg] at h1
          exact h1
        exact (hφ₁_max _).mp hk_ord
      have h10 := hk1 0 0; have h11 := hk1 0 1
      simp only [E1_mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add,
        sub_zero] at h10 h11
      refine ⟨hM_int, New.v_uniformizer_inv_mul_le_one_iff.mp (New.mem_LocInt.mp h10), ?_⟩
      have h11' : (New.uniformizer w₁).val⁻¹ *
          (carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
            (carayolEvalAtE D E w₁ k.val.val) 1 1 - 1) ∈ New.LocInt w₁ := by
        simpa [mul_sub, mul_one] using h11
      exact New.v_uniformizer_inv_mul_le_one_iff.mp (New.mem_LocInt.mp h11')
  · intro N₁ m_b k hk_base hk_W hk_g1
    refine ⟨hk_base, fun j w ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [a, Fin.snoc_last, map_sub, map_mul]
      by_cases hw : w = w₁
      · rcases hw.symm with rfl
        rw [hLocal_eq w₁ hw₁_not_neg, carayolEvalAtE_singleAdd_same]
        change _ ∈ localCarayolOrder 𝒪 d w₁
        rw [hφ₁_max, map_sub, map_mul, AlgEquiv.apply_symm_apply]
        intro p q
        fin_cases p <;> fin_cases q
        · change (E1_mat * carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
              (carayolEvalAtE D E w₁ k.val.val) - E1_mat) 0 0 ∈ New.LocInt w₁
          simp only [E1_mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add,
            sub_zero]
          exact New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr hk_g1.2.1)
        · change (E1_mat * carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
              (carayolEvalAtE D E w₁ k.val.val) - E1_mat) 0 1 ∈ New.LocInt w₁
          simp only [E1_mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
          rw [show (New.uniformizer w₁).val⁻¹ *
                carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
                  (carayolEvalAtE D E w₁ k.val.val) 1 1 - (New.uniformizer w₁).val⁻¹ =
              (New.uniformizer w₁).val⁻¹ *
                (carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
                  (carayolEvalAtE D E w₁ k.val.val) 1 1 - 1) by ring]
          exact New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr hk_g1.2.2)
        · change (E1_mat * carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
              (carayolEvalAtE D E w₁ k.val.val) - E1_mat) 1 0 ∈ New.LocInt w₁
          simp only [E1_mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero,
            sub_zero]
          exact zero_mem _
        · change (E1_mat * carayolSplitMatIso (F := F) (D := D) d w₁ φ₁
              (carayolEvalAtE D E w₁ k.val.val) - E1_mat) 1 1 ∈ New.LocInt w₁
          simp only [E1_mat, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero,
            sub_zero]
          exact zero_mem _
      · rw [carayolEvalAtE_singleAdd_ne hw, zero_mul, sub_zero]; exact zero_mem _
    · simp only [a, Fin.snoc_castSucc, map_sub, map_mul]
      let u := (eW i).1
      by_cases hw : w = u
      · rcases hw with rfl
        rw [hLocal_eq u (hW_not_neg u (eW i).2), carayolEvalAtE_singleAdd_same]
        obtain ⟨y, hy, hky⟩ := hk_W u (eW i).2
        have hπ_ne : (New.uniformizer u).val ^ m u ≠ 0 := pow_ne_zero _ (New.uniformizer u).ne_zero
        have hEq : (((New.uniformizer u).val ^ m u)⁻¹ • (1 : carayolLocalAlg D E u)) *
            carayolEvalAtE D E u k.val.val -
            (((New.uniformizer u).val ^ m u)⁻¹ • 1) = y := by
          rw [smul_mul_assoc, one_mul, ← smul_sub, hky, smul_smul, inv_mul_cancel₀ hπ_ne, one_smul]
        rw [hEq]; exact hy
      · rw [carayolEvalAtE_singleAdd_ne hw, zero_mul, sub_zero]; exact zero_mem _

end Lib.HilbertGalois.Carayol
