module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDatumAux
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceAux
public import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceStepAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeTraceMatchAux

/-!
# Modular Subgoal Lemmas for `gPrime_trace_match_step`

Splits the elliptic support finiteness (`gPrime_step_S_J_mem`), elliptic orbit coverage
(`gPrime_step_elliptic_cover`), and orbital scale cancellation (`gPrime_step_weight_cancel`) out of
`gPrime_trace_match_step` with abstract `(I_pk, a_pk, h_pk)` parameters for fast elaboration.
-/

@[expose] public section

noncomputable section

open Complex NumberField DoubleCoset Valued UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma heq_gPrimeConjOrbitInv {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    {c c' : G'CurveComponents D d K'} (hjc : c' = c)
    {o : G'ConjOrbit D K' (Quotient.out c)} {o' : G'ConjOrbit D K' (Quotient.out c')}
    (hjo : HEq o' (gPrimeConjOrbitInv D K' (Quotient.out c)
      (gPrimeConjOrbitInv D K' (Quotient.out c) o))) : HEq o' o := by
  cases hjc; exact hjo.trans (heq_of_eq (gPrimeConjOrbitInv_involutive D K' _ o))

open Classical in
lemma gPrime_step_S_J_mem {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    {ι_step : Type} (stepRaw stepPos : Finset ι_step × (ι_step → ℂ) × (ι_step → carayolSimilAdelic D d))
    (hpos_eq : stepPos.1 = stepRaw.1 ∧ stepPos.2.2 = stepRaw.2.2 ∧
      ∀ i ∈ stepRaw.1, stepPos.2.1 i = if stepRaw.2.1 i ≠ 0 then 1 else 0)
    (e_exp : ℤ) (m' : ℕ) (S_J : Finset (gPrimeEllipticJ D τ₀ hsplit d K'))
    (hS_J_iff : ∀ j : gPrimeEllipticJ D τ₀ hsplit d K', j ∈ S_J ↔
      gPrimeHeckeWeight D K' (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2
        (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) ≠ 0) :
    let stepSc := (stepRaw.1, gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp, stepRaw.2.2)
    let pk := powKernelG' stepSc.1 stepSc.2.1 stepSc.2.2 (m' + 1)
    ∀ j : gPrimeEllipticJ D τ₀ hsplit d K',
      gPrimeHeckeWeight D K' pk.1 pk.2.1 pk.2.2
        (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) ≠ 0 → j ∈ S_J := by
  intro stepSc pk j hj
  rw [hS_J_iff j]
  obtain ⟨h1_eq, h2_eq, h3_eq⟩ := hpos_eq
  let pkRaw := powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 (m' + 1)
  let pkPos := powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)
  have hpk_fst := powKernelG'_fst_snd2_congr stepSc.1 stepRaw.1 stepSc.2.1 stepRaw.2.1
    stepSc.2.2 stepRaw.2.2 rfl rfl (m' + 1)
  have hpkPos_eq := powKernelG'_fst_snd2_congr stepPos.1 stepRaw.1 stepPos.2.1 stepRaw.2.1
    stepPos.2.2 stepRaw.2.2 h1_eq h2_eq (m' + 1)
  have hpos_01 : ∀ q ∈ pkPos.1, pkPos.2.1 q = 0 ∨ pkPos.2.1 q = 1 :=
    powKernelG'_pos_zero_or_one stepPos.1 stepPos.2.1 stepPos.2.2
      (fun i hi ↦ by rw [h3_eq i (h1_eq ▸ hi)]; split_ifs <;> simp) (m' + 1)
  obtain ⟨p, hp, hpa, hpmem⟩ : ∃ p ∈ pkRaw.1, pk.2.1 p ≠ 0 ∧
      (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) * pkRaw.2.2 p ∈ K' := by
    by_contra hnone; apply hj; apply Finset.sum_eq_zero; intro p hp
    split_ifs with hmem
    · by_cases h0 : pk.2.1 p = 0
      · simp [h0]
      · have hp_raw : p ∈ pkRaw.1 := by rw [← hpk_fst.1]; exact hp
        have hmem_raw : (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) *
            pkRaw.2.2 p ∈ K' := by rw [← hpk_fst.2]; exact hmem
        exact False.elim (hnone ⟨p, hp_raw, h0, hmem_raw⟩)
    · rfl
  have hp_pos : p ∈ pkPos.1 := by rw [hpkPos_eq.1]; exact hp
  have hmem_pos : (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) *
      pkPos.2.2 p ∈ K' := by rw [hpkPos_eq.2]; exact hpmem
  have hpos_1_raw : (powKernelG' stepRaw.1 stepPos.2.1 stepRaw.2.2 (m' + 1)).2.1 p = 1 :=
    powKernelG'_pos_of_ne_zero stepRaw.1 stepRaw.2.1 stepPos.2.1 stepRaw.2.2
      (fun i hi hne ↦ by rw [h3_eq i hi]; exact ite_eq_left_iff.mpr fun h ↦ absurd hne h) (m' + 1) p hp
      (fun h0 ↦ hpa (by
        change (powKernelG' stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp) stepRaw.2.2
          (m' + 1)).2.1 p = 0
        rw [gPrimeScaledCoeff_pow stepRaw.1 stepRaw.2.1 stepRaw.2.2 e_exp (m' + 1) p,
          gPrimeScaledCoeff, h0, zero_mul]))
  have hpos_1 : pkPos.2.1 p = 1 := by
    change (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1 p = 1
    rw [h1_eq, h2_eq]; exact hpos_1_raw
  exact gPrimeHeckeWeight_pos_support_of_exists K' pkPos.1 pkPos.2.1 pkPos.2.1 pkPos.2.2
    hpos_01 (fun q hq hq0 ↦ (hpos_01 q hq).resolve_left hq0) _
    ⟨p, hp_pos, by rw [hpos_1]; exact one_ne_zero, hmem_pos⟩

open Classical in
lemma gPrime_step_elliptic_cover {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hsplit : D.IsSplitAtInfPlace τ₀} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)} (isDual : Bool)
    {ι_pk ι_pos ι_step : Type} (I_pk : Finset ι_pk) (a_pk : ι_pk → ℂ)
    (h_pk : ι_pk → carayolSimilAdelic D d)
    (I_Tpos : Finset ι_pos) (a_Tpos : ι_pos → ℂ) (h_Tpos : ι_pos → carayolSimilAdelic D d)
    (stepPos : Finset ι_step × (ι_step → ℂ) × (ι_step → carayolSimilAdelic D d)) (m' : ℕ)
    (hRight_pos : ∀ u ∈ K', ∀ x,
      gPrimeHeckeWeight D K' (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2 (x * u) =
      gPrimeHeckeWeight D K' (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2 x)
    (hm_pos : ∀ x,
      gPrimeHeckeWeight D K' (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2 x =
        gPrimeHeckeWeight D K' I_Tpos a_Tpos h_Tpos (if isDual then x⁻¹ else x))
    (h_pos_sup : ∀ x, (∃ q ∈ I_pk, a_pk q ≠ 0 ∧ x * h_pk q ∈ K') →
      gPrimeHeckeWeight D K' I_Tpos a_Tpos h_Tpos x ≠ 0)
    (S_J : Finset (gPrimeEllipticJ D τ₀ hsplit d K'))
    (hS_J_mem : ∀ j : gPrimeEllipticJ D τ₀ hsplit d K',
      gPrimeHeckeWeight D K' (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
        (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2
        (j.1.1.out⁻¹ * carayolSimilRatPosToAdelic j.1.2.out * j.1.1.out) ≠ 0 → j ∈ S_J)
    {J : Type*} {J₀ : Finset J} (comp : J → G'CurveComponents D d K')
    (orb : ∀ j : J, G'ConjOrbit D K' (Quotient.out (comp j)))
    (hcov_raw : ∀ j_raw ∈ S_J, ∃ j ∈ J₀, comp j = j_raw.1.1 ∧
      HEq (orb j) (if isDual then gPrimeConjOrbitInv D K' j_raw.1.1.out j_raw.1.2 else j_raw.1.2))
    (hpar_van : ∀ (c : G'CurveComponents D d K') (γ : carayolSimilRatPos D d) (d₀ : D.plusGroup τ₀)
      (e_γ : (cmCompositum F d)ˣ),
      γ.1.val = e_γ.val • quatMap (algebraMap F (cmCompositum F d)) d₀.1.val →
      (D.toGL2Real τ₀ hsplit d₀.1).val.discr = 0 →
      ∀ q ∈ I_pk, c.out⁻¹ * carayolSimilRatPosToAdelic γ * c.out * h_pk q ∉ K') :
    ∀ (c : G'CurveComponents D d K') (o : G'ConjOrbit D K' (Quotient.out c)),
      (∃ z₀ : UpperHalfPlane, carayolSimilActUHP τ₀ hsplit o.out z₀ = z₀) →
      (∃ q ∈ I_pk, a_pk q ≠ 0 ∧ c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out * h_pk q ∈ K') →
      ∃ j ∈ J₀, comp j = c ∧ HEq (orb j) o := by
  rintro c o ⟨z₀, hz₀⟩ ⟨q, hq, hqa, hqmem⟩
  rcases carayol_gPrime_similActUHP_fixed_classify hz₀ with hdiscr | ho_ell
  · let h90 := carayolSimilRatPos_hilbert90 (τ₀ := τ₀) o.out.2
    exact False.elim (hpar_van c o.out ⟨h90.choose, h90.choose_spec.choose_spec.1⟩
      h90.choose_spec.choose h90.choose_spec.choose_spec.2 hdiscr q hq hqmem)
  · let o_raw := if isDual then gPrimeConjOrbitInv D K' c.out o else o
    have ho_raw_ell : IsEllipticGPrimeConjOrbit τ₀ hsplit K' c.out o_raw := by
      cases isDual <;> [exact ho_ell; exact isEllipticGPrimeConjOrbit_inv ho_ell]
    have hTpos_ne0 := h_pos_sup (c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out) ⟨q, hq, hqa, hqmem⟩
    have hmem_SJ : (⟨⟨c, o_raw⟩, ho_raw_ell⟩ : gPrimeEllipticJ D τ₀ hsplit d K') ∈ S_J := by
      refine hS_J_mem ⟨⟨c, o_raw⟩, ho_raw_ell⟩ ?_
      cases isDual
      · have h0 := hm_pos (c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out)
        simp only [Bool.false_eq_true, ↓reduceIte] at h0
        dsimp only [o_raw]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [h0]; exact hTpos_ne0
      · have hconj := gPrimeHeckeWeight_conj_orbit K'
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).1
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.1
          (powKernelG' stepPos.1 stepPos.2.1 stepPos.2.2 (m' + 1)).2.2 hRight_pos c.out
          (show Quotient.mk (MulAction.orbitRel (G'ConjAct D K' c.out) (carayolSimilRatPos D d)) o_raw.out =
              Quotient.mk (MulAction.orbitRel (G'ConjAct D K' c.out) (carayolSimilRatPos D d)) o.out⁻¹ by
            rw [Quotient.out_eq]
            dsimp only [o_raw]; simp only [↓reduceIte]
            conv_lhs => rw [← Quotient.out_eq o]
            rfl)
        have hinv_x : (c.out⁻¹ * carayolSimilRatPosToAdelic o.out⁻¹ * c.out)⁻¹ =
            c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out := by
          simp only [map_inv, mul_inv_rev, inv_inv, mul_assoc]
        dsimp only at hconj ⊢
        rw [hconj, hm_pos, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hinv_x]; exact hTpos_ne0
    obtain ⟨j, hj0, hjc, hjo⟩ := hcov_raw _ hmem_SJ
    refine ⟨j, hj0, hjc, ?_⟩
    cases isDual
    · exact hjo
    · simp only [↓reduceIte, o_raw] at hjo
      exact heq_gPrimeConjOrbitInv hjc hjo

open Classical in
lemma gPrime_step_weight_cancel {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    (hNeat' : CarayolGPrimeNeatLevel D 𝒪 d K') (isDual : Bool) (M_det : ℤ) (m' : ℕ)
    {ι_pk ι_T ι_step : Type} (I_pk : Finset ι_pk) (a_pk : ι_pk → ℂ) (h_pk : ι_pk → carayolSimilAdelic D d)
    (I_T : Finset ι_T) (a_T : ι_T → ℂ) (h_T : ι_T → carayolSimilAdelic D d)
    (stepRaw : Finset ι_step × (ι_step → ℂ) × (ι_step → carayolSimilAdelic D d))
    (h_factor : ∀ x, gPrimeHeckeWeight D K' I_pk a_pk h_pk x = gPrimeHeckeWeight D K' I_T a_T h_T x)
    (hm_raw : ∀ x,
      gPrimeHeckeWeight D K' (powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 (m' + 1)).1
          (powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 (m' + 1)).2.1
          (powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 (m' + 1)).2.2 x =
        gPrimeHeckeWeight D K' I_T a_T h_T (if isDual then x⁻¹ else x))
    (C_geom c_lhs : ℂ) (c : G'CurveComponents D d K') (o : G'ConjOrbit D K' (Quotient.out c))
    (hc_eq : c_lhs = C_geom * gPrimeHeckeWeight D K'
        (powKernelG' stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2
          (if isDual then M_det else -M_det)) stepRaw.2.2 (m' + 1)).1
        (powKernelG' stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2
          (if isDual then M_det else -M_det)) stepRaw.2.2 (m' + 1)).2.1
        (powKernelG' stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2
          (if isDual then M_det else -M_det)) stepRaw.2.2 (m' + 1)).2.2
        (c.out⁻¹ * carayolSimilRatPosToAdelic (if isDual then o.out⁻¹ else o.out) * c.out) *
      ((carayolSimilScaleVal (carayolSimilRatPosToAdelic o.out) : ℚ) : ℂ) ^ (-M_det)) :
    c_lhs = C_geom * gPrimeHeckeWeight D K' I_pk a_pk h_pk
      (c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out) := by
  let e_exp : ℤ := if isDual then M_det else -M_det
  let pkRaw := powKernelG' stepRaw.1 stepRaw.2.1 stepRaw.2.2 (m' + 1)
  let pk := powKernelG' stepRaw.1 (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp) stepRaw.2.2 (m' + 1)
  have hpk12 := powKernelG'_fst_snd2_congr stepRaw.1 stepRaw.1
    (gPrimeScaledCoeff stepRaw.2.1 stepRaw.2.2 e_exp) stepRaw.2.1 stepRaw.2.2 stepRaw.2.2 rfl rfl (m' + 1)
  have hsc_pow : pk.2.1 = gPrimeScaledCoeff pkRaw.2.1 pkRaw.2.2 e_exp :=
    funext (gPrimeScaledCoeff_pow stepRaw.1 stepRaw.2.1 stepRaw.2.2 e_exp (m' + 1))
  let x_orb := c.out⁻¹ * carayolSimilRatPosToAdelic o.out * c.out
  let x_eval := c.out⁻¹ * carayolSimilRatPosToAdelic (if isDual then o.out⁻¹ else o.out) * c.out
  have hw_sc : gPrimeHeckeWeight D K' pk.1 pk.2.1 pk.2.2 x_eval =
      ((carayolSimilScaleVal x_eval : ℚ) : ℂ) ^ (-e_exp) *
        gPrimeHeckeWeight D K' pkRaw.1 pkRaw.2.1 pkRaw.2.2 x_eval := by
    rw [hpk12.1, hpk12.2, hsc_pow]
    exact gPrimeHeckeWeight_scale_pow_eq 𝒪 hNeat' pkRaw.1 pkRaw.2.1 pkRaw.2.2 e_exp x_eval
  have hsc_cancel : ((carayolSimilScaleVal x_eval : ℚ) : ℂ) ^ (-e_exp) *
      ((carayolSimilScaleVal (carayolSimilRatPosToAdelic o.out) : ℚ) : ℂ) ^ (-M_det) = 1 := by
    have hx_sc : carayolSimilScaleVal x_eval =
        carayolSimilScaleVal (carayolSimilRatPosToAdelic (if isDual then o.out⁻¹ else o.out)) := by
      dsimp only [x_eval]
      rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul, carayolSimilScaleVal_inv,
        mul_right_comm, inv_mul_cancel₀ (Rat.cast_ne_zero.mpr (carayolSimilScaleVal_pos _).ne'), one_mul]
    rw [hx_sc]
    have hpos_sc : ((carayolSimilScaleVal (carayolSimilRatPosToAdelic o.out) : ℚ) : ℂ) ≠ 0 :=
      (Rat.cast_ne_zero (α := ℂ)).mpr (carayolSimilScaleVal_pos _).ne'
    cases isDual
    · simp only [Bool.false_eq_true, ↓reduceIte, e_exp, neg_neg]
      rw [← zpow_add₀ hpos_sc, add_neg_cancel, zpow_zero]
    · simp only [↓reduceIte, e_exp, map_inv, carayolSimilScaleVal_inv, Rat.cast_inv, inv_zpow, zpow_neg, inv_inv]
      exact mul_inv_cancel₀ (zpow_ne_zero _ hpos_sc)
  have hw_unsc : gPrimeHeckeWeight D K' pkRaw.1 pkRaw.2.1 pkRaw.2.2 x_eval =
      gPrimeHeckeWeight D K' I_pk a_pk h_pk x_orb := by
    have heq_t := hm_raw x_eval
    have hinv_eq : (if isDual then x_eval⁻¹ else x_eval) = x_orb := by
      cases isDual <;> dsimp only [x_eval, x_orb]
      · rfl
      · simp only [↓reduceIte, map_inv, mul_inv_rev, inv_inv, mul_assoc]
    rw [hinv_eq] at heq_t
    exact heq_t.trans (h_factor x_orb).symm
  rw [hc_eq, hw_sc, hw_unsc]
  calc C_geom * (((carayolSimilScaleVal x_eval : ℚ) : ℂ) ^ (-e_exp) *
        gPrimeHeckeWeight D K' I_pk a_pk h_pk x_orb) *
      ((carayolSimilScaleVal (carayolSimilRatPosToAdelic o.out) : ℚ) : ℂ) ^ (-M_det)
      = C_geom * gPrimeHeckeWeight D K' I_pk a_pk h_pk x_orb *
          (((carayolSimilScaleVal x_eval : ℚ) : ℂ) ^ (-e_exp) *
            ((carayolSimilScaleVal (carayolSimilRatPosToAdelic o.out) : ℚ) : ℂ) ^ (-M_det)) := by ring
    _ = C_geom * gPrimeHeckeWeight D K' I_pk a_pk h_pk x_orb := by rw [hsc_cancel, mul_one]

lemma wordSumKernelG'_rightBalanced {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    {σ : Type} {I₀ : σ → Type} (I : ∀ s, Finset (I₀ s)) (a : ∀ s, I₀ s → ℂ)
    (h : ∀ s, I₀ s → carayolSimilAdelic D d)
    (hb₀ : ∀ s, IsHeckeRightBalancedG' K' (I s) (a s) (h s)) :
    ∀ L : List σ, IsHeckeRightBalancedG' K' (wordSumKernelG' I a h L).1
      (wordSumKernelG' I a h L).2.1 (wordSumKernelG' I a h L).2.2
  | [] => fun u hu ↦ ⟨1, fun _ _ ↦ ⟨Finset.mem_singleton_self _, rfl, u, hu, by simp [wordSumKernelG']⟩⟩
  | s :: L => isHeckeRightBalancedG'_comp (hb₀ s) (wordSumKernelG'_rightBalanced I a h hb₀ L)

lemma powKernelRG'_rightBalanced {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    {ι : Type} (I : Finset ι) (a : ι → ℂ) (h : ι → carayolSimilAdelic D d)
    (hb : IsHeckeRightBalancedG' K' I a h) :
    ∀ m : ℕ, IsHeckeRightBalancedG' K' (powKernelRG' I a h m).1
      (powKernelRG' I a h m).2.1 (powKernelRG' I a h m).2.2
  | 0 => fun u hu ↦ ⟨1, fun _ _ ↦ ⟨Finset.mem_singleton_self _, rfl, u, hu, by simp [powKernelRG']⟩⟩
  | m + 1 => isHeckeRightBalancedG'_comp (powKernelRG'_rightBalanced I a h hb m) hb

private lemma gPrime_step_words_balanced {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {v₁ : New.FinPlace F} {K' : Subgroup (carayolSimilAdelic D d)}
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K v₁ d χ₀ a_T a_S) (c_s : σ → carayolSimilAdelic D d)
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (hb0_false : ∀ s, IsHeckeRightBalancedG' K' (gPrimeSplitGenFinset gen s)
      (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem false gen c_s s))
    (instL : ∀ L : List σ, Fintype (WordIdxG' (SplitGenIdxG' gen) L))
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) :
    IsHeckeRightBalancedG' K' (S_words.sigma fun L ↦ @Finset.univ _ (instL L))
      (fun p ↦ c_w_op p.1)
      (fun p ↦ (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen c_s) p.1).2.2 p.2) := by
  have h_w1 (L : List σ) : IsHeckeRightBalancedG' K' (@Finset.univ _ (instL L))
      (fun _ : WordIdxG' (SplitGenIdxG' gen) L ↦ (1 : ℂ))
      (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ 1)
        (gPrimeSplitGenElem false gen c_s) L).2.2 := by
    rw [show (@Finset.univ _ (instL L)) =
        (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem false gen c_s) L).1 from
      (Finset.eq_univ_iff_forall.mpr (wordSumKernelG'_mem gen _ _ L)).symm,
      show (fun _ : WordIdxG' (SplitGenIdxG' gen) L ↦ (1 : ℂ)) =
        (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem false gen c_s) L).2.1 from
      (funext (wordSumKernelG'_snd_one_eq_one _ _ L)).symm]
    exact wordSumKernelG'_rightBalanced _ _ _ hb0_false L
  simpa only [mul_one] using isHeckeRightBalancedG'_sigma S_words c_w_op _ _ _ fun L _ ↦ h_w1 L

private lemma isHeckeRightBalancedG'_congr_a {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    {ι : Type*} {I : Finset ι} {a₁ a₂ : ι → ℂ} {h : ι → carayolSimilAdelic D d}
    (ha : a₁ = a₂) (hb : IsHeckeRightBalancedG' K I a₁ h) : IsHeckeRightBalancedG' K I a₂ h :=
  ha ▸ hb

private lemma gPrime_stepT_balanced {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (hb0_false : ∀ s, IsHeckeRightBalancedG' K' (gPrimeSplitGenFinset gen s)
      (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem false gen c_s s))
    (hUt_hb_false : IsHeckeRightBalancedG' K' Finset.univ
      (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) *
        (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false)))
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) :
    IsHeckeRightBalancedG' K' (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op).1
      (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op).2.1
      (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op).2.2 := by
  dsimp only [gPrimeStepKernelTop, gPrimeWordsKernel]
  exact isHeckeRightBalancedG'_comp hUt_hb_false
    (isHeckeRightBalancedG'_sigma S_words c_w_op
      (fun L ↦ (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen c_s) L).1)
      (fun L ↦ (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen c_s) L).2.1)
      (fun L ↦ (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
        (gPrimeSplitGenElem false gen c_s) L).2.2)
      fun L _ ↦ wordSumKernelG'_rightBalanced _ _ _ hb0_false L)

private lemma gPrime_step_I_b_balanced {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (hb0_false : ∀ s, IsHeckeRightBalancedG' K' (gPrimeSplitGenFinset gen s)
      (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem false gen c_s s))
    (hUt_hb_false : IsHeckeRightBalancedG' K' Finset.univ
      (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) *
        (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false)))
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m' : ℕ) :
    IsHeckeRightBalancedG' K' (gPrimeBaseFinset w₁ φ₁ K' gen c_s S_words c_w_op m')
      (gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w_op m')
      (gPrimeBaseH w₁ φ₁ K' gen c_s S_words c_w_op m') := by
  obtain ⟨hI, ha, hh⟩ := gPrimeBase_eq w₁ φ₁ K' gen c_s S_words c_w_op m'
  rw [hI, ha, hh]
  have hb_stepT := gPrime_stepT_balanced w₁ φ₁ K' gen c_s hb0_false hUt_hb_false S_words c_w_op
  have hb_pow := powKernelRG'_rightBalanced _ _ _ hb_stepT m'
  exact isHeckeRightBalancedG'_congr_a
    (a₁ := fun p ↦ (powKernelRG' (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op).1
      (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op).2.1
      (gPrimeStepKernelTop gen c_s w₁ φ₁ K' S_words c_w_op).2.2 m').2.1 p.1 * 1)
    (funext fun _ ↦ mul_one _) (isHeckeRightBalancedG'_comp hb_pow hUt_hb_false)

lemma gPrime_step_I_pk_balanced {D : QuatAlg F} {K : Subgroup D.QuatAdelic}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w₁ : New.FinPlace (cmCompositum F d))
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (K' : Subgroup (carayolSimilAdelic D d))
    {χ₀ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ} {a_T a_S : New.FinPlace F → ℂ} {σ : Type}
    (gen : σ → CarayolSplitHeckeGen D K (w₁.below F) d χ₀ a_T a_S)
    (c_s : σ → carayolSimilAdelic D d)
    [Fintype (DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false))]
    [∀ s, Fintype (CarayolDim1Subspace ((gen s).w.below F))]
    (hb0_false : ∀ s, IsHeckeRightBalancedG' K' (gPrimeSplitGenFinset gen s)
      (fun _ ↦ (1 : ℂ)) (gPrimeSplitGenElem false gen c_s s))
    (hUt_hb_false : IsHeckeRightBalancedG' K' Finset.univ
      (fun _ : DecompQuotient K' K' (carayolSimilUtElem w₁ φ₁ false) ↦ (1 : ℂ))
      (fun v ↦ (v.out : carayolSimilAdelic D d) *
        (carayolUtShift D (w₁.below F) d * carayolSimilUtElem w₁ φ₁ false)))
    (instL : ∀ L : List σ, Fintype (WordIdxG' (SplitGenIdxG' gen) L))
    (S_words : Finset (List σ)) (c_w_op : List σ → ℂ) (m' : ℕ) :
    IsHeckeRightBalancedG' K'
      (gPrimeBaseFinset w₁ φ₁ K' gen c_s S_words c_w_op m' ×ˢ
        (S_words.sigma fun L ↦ @Finset.univ _ (instL L)))
      (fun q ↦ gPrimeBaseA w₁ φ₁ K' gen c_s S_words c_w_op m' q.1 * c_w_op q.2.1)
      (fun q ↦ gPrimeBaseH w₁ φ₁ K' gen c_s S_words c_w_op m' q.1 *
        (wordSumKernelG' (gPrimeSplitGenFinset gen) (fun _ _ ↦ (1 : ℂ))
          (gPrimeSplitGenElem false gen c_s) q.2.1).2.2 q.2.2) :=
  isHeckeRightBalancedG'_comp
    (gPrime_step_I_b_balanced w₁ φ₁ K' gen c_s hb0_false hUt_hb_false S_words c_w_op m')
    (gPrime_step_words_balanced gen c_s hb0_false instL S_words c_w_op)

lemma gPrime_step_right_stable {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K' : Subgroup (carayolSimilAdelic D d)}
    {ι : Type*} {I : Finset ι} {a : ι → ℂ} {h : ι → carayolSimilAdelic D d}
    (hb : IsHeckeRightBalancedG' K' I a h) :
    ∀ u ∈ K', ∀ q ∈ I, a q ≠ 0 → ∃ q' ∈ I, a q' ≠ 0 ∧ (h q')⁻¹ * u * h q ∈ K' := by
  intro u hu q hq hqa
  obtain ⟨π, hπ⟩ := hb u hu
  obtain ⟨hq', ha_eq, k', hk', heq⟩ := hπ q hq
  exact ⟨π q, hq', ha_eq.symm ▸ hqa, by rw [mul_assoc, heq, ← mul_assoc, inv_mul_cancel, one_mul]; exact hk'⟩

end Lib.HilbertGalois.Carayol
