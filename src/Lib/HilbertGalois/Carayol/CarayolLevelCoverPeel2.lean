module

public import Lib.ClassField.HeckeL.EulerProduct
public import Lib.ClassField.Local.ArtinMap
public import Lib.HilbertGalois.Carayol.CarayolCMRealizationAux5
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeel
import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeelAux
import Lib.HilbertGalois.Carayol.CarayolLevelCoverPeelUnit
import TauCeti.RingTheory.Valuation.Basic

/-!
# Carayol Level Cover Peeling (Part 2): `carayolCongrLevelStab ≤ carayolNeatK0`

Proves `carayolCongrLevelStab_le_neatK0` by peeling:
1. Split places in `insert w₁ W_pos` (`peel_at_split_finset`),
2. Central units on `carayolSplitNegHalf d Q b` (`exists_carayolSplitCentralUnit_mem_neatK0`),
3. Landing inside `carayolCongruenceSimil 𝒪 d (p_neat * M_base) ≤ carayolNeatK0`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped NumberField Matrix Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MainPeelTheorem

/-- **3-Peel Inclusion**: `carayolCongrLevelStab ≤ carayolNeatK0`, without imposing congruence at
`w₁`, `W_pos` (above `T_approx`), or `carayolSplitNegHalf d Q b`. -/
theorem carayolCongrLevelStab_le_neatK0 {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {K : Subgroup D.QuatAdelic} (hK_le : K ≤ D.adelicOrderUnits 𝒪)
    {τ₀ : InfinitePlace F} {wt : QuatWeight F} {f_D : IndefQuatFn D τ₀ wt}
    (hfK : ∀ u ∈ K, ∀ z g, f_D z (g * u) = f_D z g) (hf_ne : f_D ≠ 0)
    {ω_D : New.AlgHeckeChar F}
    (hω : ∀ (c : (New.𝔸f F)ˣ) z g, f_D z (g * carayolQuatScalarUnit D c) = (ω_D.val.1 c : ℂ) • f_D z g)
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (χ_base : New.AlgHeckeChar (cmCompositum F d))
    (w₁ : New.FinPlace (cmCompositum F d)) (p_neat : ℕ) (hp_prime : p_neat.Prime)
    {α : (carayolAlg D (cmCompositum F d))ˣ}
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) {b : ℕ → ℤ}
    (hb : ∀ q ∈ Q, ((q : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d)))) ∧
      IsCoprime (carayolHalfInt F d - (b q : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b q : 𝓞 (cmCompositum F d))))
    (hp_Q : ∀ q ∈ Q, p_neat ≠ q)
    (hχ_neg : ∀ w ∈ carayolSplitNegHalf (F := F) d Q b, New.CharUnramifiedAt χ_base.val.1 w)
    {N₁ m_b M_base : ℕ} (hM_base : 0 < M_base)
    (hcongr_le : carayolCongruenceSimil 𝒪 d (p_neat * M_base) ≤
      carayolNeatK0 𝒪 K ω_D.val.1 χ_base.val.1 w₁ p_neat)
    {p₁ : ℕ} (hp₁ : p₁.Prime) (hp₁_w1 : (p₁ : 𝓞 F) ∈ (w₁.below F).asIdeal)
    (W_peel : Finset (New.FinPlace (cmCompositum F d)))
    (hw₁_peel : w₁ ∈ W_peel)
    (hW_peel_not_neg : ∀ w ∈ W_peel, w ∉ carayolSplitNegHalf (F := F) d Q b)
    (_hW_peel_other_neg : ∀ w ∈ W_peel, w ≠ w₁ → star w ∈ carayolSplitNegHalf (F := F) d Q b)
    (hW_peel : ∀ w ∈ W_peel, star w ≠ w ∧ star w ∉ W_peel ∧
      (p_neat : 𝓞 (cmCompositum F d)) ∉ w.asIdeal ∧ (p_neat : 𝓞 (cmCompositum F d)) ∉ (star w).asIdeal ∧
      New.CharUnramifiedAt χ_base.val.1 (star w) ∧ star w ≠ w₁ ∧
      ∃ φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)), IsMaximalCompactAt D K (w.below F) φ_v)
    (w₂ : New.FinPlace (cmCompositum F d)) (hw₂_below : w₂.below ℚ = w₁.below ℚ)
    (φ₂ : D.atFinPlace (w₂.below F) ≃ₐ[New.LocField (w₂.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₂.below F)))
    (hmax₂ : IsMaximalCompactAt D K (w₂.below F) φ₂)
    (W_congr : Finset (New.FinPlace (cmCompositum F d)))
    (m : New.FinPlace (cmCompositum F d) → ℕ)
    (hW_not_neg : ∀ w ∈ W_congr, w ∉ carayolSplitNegHalf (F := F) d Q b)
    (hW_disj : ∀ w ∈ W_congr, w ∉ W_peel ∧ star w ∉ W_peel)
    (hw₂_W : w₂ ∈ W_congr) (hsw₂_W : star w₂ ∈ W_congr)
    (hW_cover : ∀ w : New.FinPlace (cmCompositum F d),
      ((p_neat * M_base * p₁ : ℕ) : 𝓞 (cmCompositum F d)) ∈ w.asIdeal →
      w ∉ W_peel → w ≠ star w₁ → w ∉ carayolSplitNegHalf (F := F) d Q b → w ∈ W_congr)
    (hm_ge : ∀ w ∈ W_congr,
      ((New.uniformizer w).val ^ (m w)) / ((p_neat * M_base * p₁ : ℕ) : New.LocField w) ∈ New.LocInt w) :
    carayolCongrLevelStab 𝒪 d α Q b N₁ m_b W_congr m hW_not_neg ≤
      carayolNeatK0 𝒪 K ω_D.val.1 χ_base.val.1 w₁ p_neat := by
  let E := cmCompositum F d
  let M_congr : ℕ := p_neat * M_base * p₁
  let M₀ : ℕ := p_neat * M_base
  have hM₀_pos : 0 < M₀ := Nat.mul_pos hp_prime.pos hM_base
  have hM_pos : 0 < M_congr := Nat.mul_pos hM₀_pos hp₁.pos
  intro k hk
  obtain ⟨hk_ord, hki_ord⟩ := carayolLevelStab_mem_adelicCarayolOrder hQ (fun q hq ↦ (hb q hq).2) hk.1
  obtain ⟨k_p, hkp_mem, hkp_on, hkp_off⟩ :=
    peel_at_split_finset hK_le hfK hf_ne hω χ_base.val.1 w₁ p_neat W_peel hW_peel hk_ord hki_ord
  let k_rem := k_p⁻¹ * k
  have hk_rem_sc : carayolSimilScaleVal k_rem = 1 := by
    rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_inv, hkp_mem.1, hk.1.1, inv_one, one_mul]
  have hk_rem_ord : k_rem.val.val ∈ adelicCarayolOrder 𝒪 d :=
    (adelicCarayolOrder 𝒪 d).mul_mem hkp_mem.2.2.1 hk_ord
  have hk_remi_ord : (k_rem⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := by
    have h1 : (k_rem⁻¹ : carayolSimilAdelic D d).val.val = (k⁻¹ : _).val.val * k_p.val.val := by
      simp [k_rem, _root_.mul_inv_rev]
    rw [h1]; exact (adelicCarayolOrder 𝒪 d).mul_mem hki_ord hkp_mem.2.1
  obtain ⟨ε, hε_eq⟩ : ∃ ε : (New.Ô ℚ)ˣ,
      k_rem.val.val * carayolStarAdelic k_rem.val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) := by
    obtain ⟨c, ε, hc_pos, hrel⟩ := k_rem.property
    have hc1 : c = 1 :=
      (rat_pos_mul_unit_Ô_inj hc_pos (carayolSimilScaleVal_pos k_rem)
        (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re
          (hrel.symm.trans k_rem.property.choose_spec.choose_spec.2)))).trans hk_rem_sc
    rw [hc1, map_one, one_mul] at hrel; exact ⟨ε, hrel⟩
  have hW_congr_M (w : New.FinPlace E) (hw : w ∈ W_congr) :
      ∃ y ∈ localCarayolOrder 𝒪 d w,
        carayolEvalAtE D E w k_rem.val.val - 1 = (M_congr : New.LocField w) • y := by
    obtain ⟨y, hy, hky⟩ := hk.2 w hw
    have heq := hkp_off w (hW_disj w hw).1 (hW_disj w hw).2
    let c_int : New.LocInt w := ⟨_, hm_ge w hw⟩
    have hc_ord : algebraMap (New.LocField w) (carayolLocalAlg D E w) c_int.val ∈ localCarayolOrder 𝒪 d w :=
      Subring.subset_closure (Or.inl ⟨c_int, rfl⟩)
    refine ⟨algebraMap (New.LocField w) (carayolLocalAlg D E w) c_int.val * y,
      (localCarayolOrder 𝒪 d w).mul_mem hc_ord hy, ?_⟩
    rw [heq, hky, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
    congr 1; exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM_pos.ne')).symm
  have hM_w2 : Valued.v (M_congr : New.LocField w₂) < 1 := by
    have hp₁_w2 : (p₁ : 𝓞 E) ∈ w₂.asIdeal := by
      have h1 : (p₁ : 𝓞 ℚ) ∈ (w₁.below ℚ).asIdeal := Ideal.mem_comap.mpr (by simpa using hp₁_w1)
      rw [← hw₂_below] at h1; simpa using Ideal.mem_comap.mp h1
    have hv_p1 : Valued.v (p₁ : New.LocField w₂) < 1 := by
      rw [show (p₁ : New.LocField w₂) = algebraMap E (New.LocField w₂) ((p₁ : 𝓞 E) : E) by simp,
        New.v_algebraMap_eq_intValuation]
      exact (w₂.intValuation_lt_one_iff_mem _).mpr hp₁_w2
    rw [show (M_congr : New.LocField w₂) = (p₁ : New.LocField w₂) * (M₀ : New.LocField w₂) by
      simp [M_congr, M₀, mul_comm], map_mul]
    exact mul_lt_one_of_lt_of_le hv_p1 (Valuation.map_natCast_le_one _ _)
  have hε_sw1 := eps_congr_of_sibling hK_le hw₂_below φ₂ hmax₂ hM_pos hM_w2 hε_eq
    (hW_congr_M w₂ hw₂_W) (hW_congr_M (star w₂) hsw₂_W)
  obtain ⟨u_Q, huQ_mem, huQ_neg, huQ_pos⟩ := exists_carayolSplitCentralUnit_mem_neatK0
    (K := K) (ω_D := ω_D.val.1) (χ_base := χ_base.val.1) (w₁ := w₁) (p_neat := p_neat)
    hQ hb hp_Q hp_prime (hW_peel_not_neg w₁ hw₁_peel) hχ_neg ε
  let k_fin := u_Q⁻¹ * k_rem
  have hk_fin_sc : carayolSimilScaleVal k_fin = 1 := by
    rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_inv, huQ_mem.1, hk_rem_sc, inv_one, one_mul]
  have hk_fin_ord : k_fin.val.val ∈ adelicCarayolOrder 𝒪 d :=
    (adelicCarayolOrder 𝒪 d).mul_mem huQ_mem.2.2.1 hk_rem_ord
  have hk_fini_ord : (k_fin⁻¹ : carayolSimilAdelic D d).val.val ∈ adelicCarayolOrder 𝒪 d := by
    have h1 : (k_fin⁻¹ : carayolSimilAdelic D d).val.val = (k_rem⁻¹ : _).val.val * u_Q.val.val := by
      simp [k_fin, _root_.mul_inv_rev]
    rw [h1]; exact (adelicCarayolOrder 𝒪 d).mul_mem hk_remi_ord huQ_mem.2.1
  have h_congr_M₀_of_M (w : New.FinPlace E)
      (hM : ∃ y ∈ localCarayolOrder 𝒪 d w,
        carayolEvalAtE D E w k_rem.val.val - 1 = (M_congr : New.LocField w) • y) :
      ∃ y ∈ localCarayolOrder 𝒪 d w,
        carayolEvalAtE D E w k_rem.val.val - 1 = (M₀ : New.LocField w) • y := by
    obtain ⟨y, hy, hky⟩ := hM
    refine ⟨p₁ • y, (localCarayolOrder 𝒪 d w).nsmul_mem hy p₁, ?_⟩
    rw [hky, ← Nat.cast_smul_eq_nsmul (New.LocField w), smul_smul]; simp [M_congr, M₀]
  have h_unit_congr (w : New.FinPlace E) (hnot : (M₀ : 𝓞 E) ∉ w.asIdeal) (z : carayolLocalAlg D E w)
      (hz : z ∈ localCarayolOrder 𝒪 d w) :
      ∃ y ∈ localCarayolOrder 𝒪 d w, z - 1 = (M₀ : New.LocField w) • y := by
    have hv1 : Valued.v (M₀ : New.LocField w) = 1 := by
      simpa using New.v_algebraMap_eq_one hnot
    have hinv_int : (M₀ : New.LocField w)⁻¹ ∈ New.LocInt w :=
      New.mem_LocInt.mpr (by rw [map_inv₀, hv1, inv_one])
    have hinv_ord : algebraMap (New.LocField w) (carayolLocalAlg D E w) (M₀ : New.LocField w)⁻¹ ∈
        localCarayolOrder 𝒪 d w := Subring.subset_closure (Or.inl ⟨⟨_, hinv_int⟩, rfl⟩)
    refine ⟨algebraMap (New.LocField w) (carayolLocalAlg D E w) (M₀ : New.LocField w)⁻¹ * (z - 1),
      (localCarayolOrder 𝒪 d w).mul_mem hinv_ord
        ((localCarayolOrder 𝒪 d w).sub_mem hz (localCarayolOrder 𝒪 d w).one_mem), ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM₀_pos.ne'), one_smul]
  have h_pos_rem (w : New.FinPlace E) (hnot_neg : w ∉ carayolSplitNegHalf (F := F) d Q b) :
      ∃ y ∈ localCarayolOrder 𝒪 d w,
        carayolEvalAtE D E w k_rem.val.val - 1 = (M₀ : New.LocField w) • y := by
    by_cases h1 : w ∈ W_peel
    · exact ⟨0, (localCarayolOrder 𝒪 d w).zero_mem, by rw [hkp_on w h1, sub_self, smul_zero]⟩
    · by_cases h2 : w = star w₁
      · subst h2
        have hst1 : carayolEvalAtE D E (star w₁) (carayolStarAdelic k_rem.val.val) = 1 := by
          have hst_at (z : New.𝔸f E) : (star z) (star w₁) = New.conjLoc (rfl : star w₁ = star w₁) (z w₁) :=
            (New.star_eq_adeleMap z).symm ▸ New.adeleMap_apply (starRingEnd E) (star_eq_iff_star_eq.mp rfl) z
          have hev1 : carayolEvalAtE D E w₁ k_rem.val.val = 1 := hkp_on w₁ hw₁_peel
          have hre : k_rem.val.val.re w₁ = 1 := congrArg QuaternionAlgebra.re hev1
          have hi : k_rem.val.val.imI w₁ = 0 := congrArg QuaternionAlgebra.imI hev1
          have hj : k_rem.val.val.imJ w₁ = 0 := congrArg QuaternionAlgebra.imJ hev1
          have hk' : k_rem.val.val.imK w₁ = 0 := congrArg QuaternionAlgebra.imK hev1
          refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
          · change (star k_rem.val.val.re) (star w₁) = 1; rw [hst_at, hre]; exact map_one _
          · change -(star k_rem.val.val.imI) (star w₁) = 0; rw [hst_at, hi, map_zero, neg_zero]
          · change -(star k_rem.val.val.imJ) (star w₁) = 0; rw [hst_at, hj, map_zero, neg_zero]
          · change -(star k_rem.val.val.imK) (star w₁) = 0; rw [hst_at, hk', map_zero, neg_zero]
        have hk_sw1 : carayolEvalAtE D E (star w₁) k_rem.val.val =
            carayolEvalAtE D E (star w₁) (carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ))) := by
          have h := congrArg (carayolEvalAtE D E (star w₁)) hε_eq
          rwa [map_mul, hst1, mul_one] at h
        let c_int : New.LocInt (star w₁) := ⟨_, hε_sw1⟩
        refine h_congr_M₀_of_M (star w₁) ⟨algebraMap (New.LocField (star w₁)) (carayolLocalAlg D E (star w₁)) c_int.val,
          Subring.subset_closure (Or.inl ⟨c_int, rfl⟩), ?_⟩
        rw [hk_sw1]
        refine QuaternionAlgebra.ext ?_
          (by simp [carayolCMInclAdelic, carayolEvalAtE, quatMap, Algebra.algebraMap_eq_smul_one]; rfl)
          (by simp [carayolCMInclAdelic, carayolEvalAtE, quatMap, Algebra.algebraMap_eq_smul_one]; rfl)
          (by simp [carayolCMInclAdelic, carayolEvalAtE, quatMap, Algebra.algebraMap_eq_smul_one]; rfl)
        change New.evalAt (star w₁) (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) - 1 =
          (M_congr : New.LocField (star w₁)) * ((New.evalAt (star w₁) (New.finAdeleIncl ℚ E (ε.val : New.𝔸f ℚ)) - 1) / M_congr)
        exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM_pos.ne')).symm
      · by_cases hM : (M₀ : 𝓞 E) ∈ w.asIdeal
        · have hM' : (M_congr : 𝓞 E) ∈ w.asIdeal := by
            rw [show (M_congr : 𝓞 E) = (M₀ : 𝓞 E) * (p₁ : 𝓞 E) by simp [M_congr, M₀]]
            exact w.asIdeal.mul_mem_right _ hM
          exact h_congr_M₀_of_M w (hW_congr_M w (hW_cover w hM' h1 h2 hnot_neg))
        · exact h_unit_congr w hM _ (hk_rem_ord w)
  have hk_fin_loc (w : New.FinPlace E) :
      ∃ y ∈ localCarayolOrder 𝒪 d w,
        carayolEvalAtE D E w k_fin.val.val - 1 = (M₀ : New.LocField w) • y := by
    by_cases hneg : w ∈ carayolSplitNegHalf (F := F) d Q b
    · obtain ⟨u, rfl⟩ : ∃ u : New.FinPlace E, w = star u := ⟨star w, (star_star w).symm⟩
      have hsw : u ∉ carayolSplitNegHalf (F := F) d Q b := by
        simpa [star_star] using notMem_splitNegHalf_star_of_mem hQ (fun q hq ↦ (hb q hq).2) hneg
      obtain ⟨y, hy, hky⟩ := h_pos_rem u hsw
      have hst_eval (z : carayolAdelicAlg D E) :
          carayolEvalAtE D E (star u) (carayolStarAdelic z) =
            localConjStar u (carayolEvalAtE D E u z) := by
        have hst_at (a : New.𝔸f E) : (star a) (star u) = New.conjLoc (rfl : star u = star u) (a u) :=
          (New.star_eq_adeleMap a).symm ▸ New.adeleMap_apply (starRingEnd E) (star_eq_iff_star_eq.mp rfl) a
        exact QuaternionAlgebra.ext (hst_at z.re) (congrArg Neg.neg (hst_at z.imI))
          (congrArg Neg.neg (hst_at z.imJ)) (congrArg Neg.neg (hst_at z.imK))
      have hmul_fin : carayolEvalAtE D E (star u) k_fin.val.val *
          carayolEvalAtE D E (star u) (carayolStarAdelic k_rem.val.val) = 1 := by
        have hu_inv : carayolEvalAtE D E (star u) (u_Q⁻¹ : carayolSimilAdelic D d).val.val *
            carayolEvalAtE D E (star u) u_Q.val.val = 1 := by
          rw [← map_mul]; change carayolEvalAtE D E (star u) ((u_Q⁻¹ * u_Q : carayolSimilAdelic D d).val.val) = 1
          rw [inv_mul_cancel]; exact map_one _
        change carayolEvalAtE D E (star u) ((u_Q⁻¹ : carayolSimilAdelic D d).val.val * k_rem.val.val) * _ = 1
        rw [map_mul, mul_assoc, ← map_mul, hε_eq, ← huQ_neg (star u) hneg, hu_inv]
      have hst_krem : carayolEvalAtE D E (star u) (carayolStarAdelic k_rem.val.val) =
          1 + (M₀ : New.LocField (star u)) • localConjStar u y := by
        rw [hst_eval]
        have h1 : carayolEvalAtE D E u k_rem.val.val = 1 + (M₀ : New.LocField u) • y := by
          rw [← hky]; abel
        rw [h1]
        have hlc_one : localConjStar u (1 : carayolLocalAlg D E u) = 1 :=
          QuaternionAlgebra.ext (map_one _) (by change -(New.conjLoc _ 0) = 0; simp)
            (by change -(New.conjLoc _ 0) = 0; simp) (by change -(New.conjLoc _ 0) = 0; simp)
        rw [map_add, hlc_one, Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]
      have hy_st : localConjStar u y ∈ localCarayolOrder 𝒪 d (star u) :=
        localConjStar_mem_localCarayolOrder 𝒪 d u hy
      refine ⟨-(carayolEvalAtE D E (star u) k_fin.val.val * localConjStar u y),
        (localCarayolOrder 𝒪 d (star u)).neg_mem ((localCarayolOrder 𝒪 d (star u)).mul_mem (hk_fin_ord (star u)) hy_st), ?_⟩
      rw [hst_krem, mul_add, mul_one, mul_smul_comm] at hmul_fin
      rw [smul_neg, ← hmul_fin]; abel
    · obtain ⟨y, hy, hky⟩ := h_pos_rem w hneg
      have hu_inv : carayolEvalAtE D E w (u_Q⁻¹ : carayolSimilAdelic D d).val.val = 1 := by
        have hm := congrArg (carayolEvalAtE D E w)
          (show (u_Q⁻¹ : carayolSimilAdelic D d).val.val * u_Q.val.val = 1 from
            congrArg (fun x : carayolSimilAdelic D d ↦ x.val.val) (inv_mul_cancel u_Q))
        rw [map_mul, map_one, huQ_pos w hneg, mul_one] at hm; exact hm
      refine ⟨y, hy, ?_⟩
      change carayolEvalAtE D E w ((u_Q⁻¹ : carayolSimilAdelic D d).val.val * k_rem.val.val) - 1 = _
      rw [map_mul, hu_inv, one_mul, hky]
  have hk_fin_congr : k_fin ∈ carayolCongruenceSimil 𝒪 d M₀ := by
    have hM₀_ne : (M₀ : E) ≠ 0 := Nat.cast_ne_zero.mpr hM₀_pos.ne'
    let invM : carayolAdelicAlg D E := carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (M₀ : E)⁻¹)
    let y : carayolAdelicAlg D E := invM * (k_fin.val.val - 1)
    have hinv_ev (w : New.FinPlace E) : carayolEvalAtE D E w invM =
        algebraMap (New.LocField w) (carayolLocalAlg D E w) (M₀ : New.LocField w)⁻¹ :=
      QuaternionAlgebra.ext (by
          change algebraMap E (New.LocField w) (M₀ : E)⁻¹ =
            (algebraMap (New.LocField w) (carayolLocalAlg D E w) (M₀ : New.LocField w)⁻¹).re
          simp [Algebra.algebraMap_eq_smul_one])
        (by simp [invM, carayolCMInclAdelic, carayolEvalAtE, quatMap, Algebra.algebraMap_eq_smul_one]; rfl)
        (by simp [invM, carayolCMInclAdelic, carayolEvalAtE, quatMap, Algebra.algebraMap_eq_smul_one]; rfl)
        (by simp [invM, carayolCMInclAdelic, carayolEvalAtE, quatMap, Algebra.algebraMap_eq_smul_one]; rfl)
    have hy_ord : y ∈ adelicCarayolOrder 𝒪 d := fun w ↦ by
      obtain ⟨yw, hyw, hkw⟩ := hk_fin_loc w
      have hyeq : carayolEvalAtE D E w y = yw := by
        change carayolEvalAtE D E w (invM * (k_fin.val.val - 1)) = yw
        rw [map_mul, map_sub, map_one, hkw, hinv_ev w, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
          one_mul, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM₀_pos.ne'), one_smul]
      rwa [hyeq]
    have hy_eq : k_fin.val.val = 1 + (M₀ : ℤ) • y := carayolAdelicAlg_ext fun w ↦ by
      rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul (New.LocField w), Int.cast_natCast]
      change _ = 1 + (M₀ : New.LocField w) • carayolEvalAtE D E w (invM * (k_fin.val.val - 1))
      rw [map_mul, hinv_ev w, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM₀_pos.ne'), one_smul, map_sub, map_one]; abel
    let y' : carayolAdelicAlg D E := -((k_fin⁻¹ : carayolSimilAdelic D d).val.val * y)
    have hy'_ord : y' ∈ adelicCarayolOrder 𝒪 d :=
      (adelicCarayolOrder 𝒪 d).neg_mem ((adelicCarayolOrder 𝒪 d).mul_mem hk_fini_ord hy_ord)
    have hy'_eq : (k_fin.val⁻¹ : carayolAdelicUnits D E).val = 1 + (M₀ : ℤ) • y' := by
      change (k_fin⁻¹ : carayolSimilAdelic D d).val.val = 1 + (M₀ : ℤ) • y'
      have h1 : (k_fin⁻¹ : carayolSimilAdelic D d).val.val * k_fin.val.val = 1 :=
        congrArg (fun x : carayolSimilAdelic D d ↦ x.val.val) (inv_mul_cancel k_fin)
      rw [hy_eq, mul_add, mul_one, mul_smul_comm] at h1
      rw [show (M₀ : ℤ) • y' = -((M₀ : ℤ) • ((k_fin⁻¹ : carayolSimilAdelic D d).val.val * y)) from smul_neg _ _]
      rw [← h1]; abel
    exact ⟨hk_fin_sc, ⟨y, hy_ord, hy_eq⟩, ⟨y', hy'_ord, hy'_eq⟩⟩
  have hk_eq : k = k_p * (u_Q * k_fin) := by dsimp [k_fin, k_rem]; group
  rw [hk_eq]
  exact (carayolNeatK0 𝒪 K ω_D.val.1 χ_base.val.1 w₁ p_neat).mul_mem hkp_mem
    ((carayolNeatK0 𝒪 K ω_D.val.1 χ_base.val.1 w₁ p_neat).mul_mem huQ_mem (hcongr_le hk_fin_congr))

end MainPeelTheorem

end Lib.HilbertGalois.Carayol
