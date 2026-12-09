module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSubfield
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# `Δ^{-w}` Integrality and `mfWeight12DivDelta : LOneK N m hmN` (`g = 1`)

Constructs:
1. `inv_discriminant_qExpansion_mem_subring` and `zpow_inv_discriminant_qExpansion_mem_subring`.
2. `mfWeight12DivDelta hmN w g hg_q : LOneK N m hmN` for weight-`12 * w` `Γ₁(N)`-forms `g`
   whose `qExpansion 1` lies in `ℚ(ζ_m)`, with `laurentQExpansion` under `SL(2, ℤ)` translates.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open scoped IntermediateField Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section DiscriminantRatio

private lemma coeff_ofPowerSeries_neg_local {R : Type*} [CommRing R] (P : PowerSeries R) (s : ℕ) :
    (HahnSeries.ofPowerSeries ℤ R P).coeff (Int.negSucc s) = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨k, hk⟩
  change (k : ℤ) = Int.negSucc s at hk
  rw [Int.negSucc_eq] at hk
  omega

private lemma coeff_ofPowerSeries_of_lt_zero {R : Type*} [CommRing R] (P : PowerSeries R)
    {z : ℤ} (hz : z < 0) : (HahnSeries.ofPowerSeries ℤ R P).coeff z = 0 := by
  cases z with
  | ofNat n => exact absurd hz (Int.not_lt.mpr (Int.natCast_nonneg n))
  | negSucc s => exact coeff_ofPowerSeries_neg_local P s

private lemma inv_of_powerSeries_shift (N : ℕ) [NeZero N] (R : Subring ℂ)
    (D : PowerSeries ℂ) (hD_lt : ∀ i < N, D.coeff i = 0) (hDN : D.coeff N = 1)
    (hDR : ∀ i, D.coeff i ∈ R) (k : ℤ) :
    (D : LaurentSeries ℂ)⁻¹.coeff k ∈ R := by
  let P : PowerSeries ℂ := PowerSeries.mk fun i ↦ D.coeff (i + N)
  have hP0 : P.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, zero_add, hDN]
  have hPu : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (hP0 ▸ isUnit_one)
  let Q : PowerSeries ℂ := (hPu.unit⁻¹ : (PowerSeries ℂ)ˣ).1
  have hPQ : P * Q = 1 := hPu.mul_val_inv
  have hQP : Q * P = 1 := mul_comm P Q ▸ hPQ
  have hQ_mem (n : ℕ) : Q.coeff n ∈ R := by
    refine PowerSeries.coeff_mem_of_coeff_mul_mem (m := 0) (R := R) (F := Q) (D := P)
      (fun i hi ↦ by omega) ?_ (fun i ↦ ?_) (fun n ↦ ?_) n
    · rw [PowerSeries.coeff_mk, zero_add, hDN]
    · rw [PowerSeries.coeff_mk]; exact hDR (i + N)
    · rw [hQP]; by_cases hn : n = 0
      · subst hn; simp [R.one_mem]
      · simp [PowerSeries.coeff_one, hn, R.zero_mem]
  have hD_eq : (D : LaurentSeries ℂ) = HahnSeries.single (N : ℤ) 1 * (P : LaurentSeries ℂ) := by
    ext n
    cases n with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.coeff_single_mul]
      by_cases hm : N ≤ m
      · rw [← Int.natCast_sub hm, HahnSeries.ofPowerSeries_apply_coeff,
          PowerSeries.coeff_mk, one_mul, Nat.sub_add_cancel hm]
      · rw [coeff_ofPowerSeries_of_lt_zero P (by omega),
          hD_lt m (by omega), mul_zero]
    | negSucc m =>
      rw [coeff_ofPowerSeries_neg_local D m, HahnSeries.coeff_single_mul,
        coeff_ofPowerSeries_of_lt_zero P (by rw [Int.negSucc_eq]; omega), mul_zero]
  have hD_inv : (D : LaurentSeries ℂ)⁻¹ = HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ) := by
    have hs1 : (HahnSeries.single (N : ℤ) (1 : ℂ) : LaurentSeries ℂ) *
        HahnSeries.single (-(N : ℤ)) 1 = 1 := by
      ext k
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [HahnSeries.coeff_one, hk]
    have hPQ_L : (P : LaurentSeries ℂ) * (Q : LaurentSeries ℂ) = 1 := by
      rw [← map_mul, hPQ, map_one]
    have hmul : (D : LaurentSeries ℂ) * (HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ)) = 1 := by
      calc (D : LaurentSeries ℂ) * (HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ))
          = (HahnSeries.single (N : ℤ) 1 * HahnSeries.single (-(N : ℤ)) 1) *
              ((P : LaurentSeries ℂ) * (Q : LaurentSeries ℂ)) := by
            rw [hD_eq, mul_mul_mul_comm]
        _ = 1 := by rw [hs1, hPQ_L, mul_one]
    have hD_ne0 : (D : LaurentSeries ℂ) ≠ 0 := by
      intro h0
      have hN1 := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (N : ℤ)) h0
      rw [show (N : ℤ) = ((N : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, hDN,
        HahnSeries.coeff_zero] at hN1
      exact one_ne_zero hN1
    calc (D : LaurentSeries ℂ)⁻¹
        = (D : LaurentSeries ℂ)⁻¹ * 1 := (mul_one _).symm
      _ = (D : LaurentSeries ℂ)⁻¹ *
            ((D : LaurentSeries ℂ) * (HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ))) := by
          rw [hmul]
      _ = ((D : LaurentSeries ℂ)⁻¹ * (D : LaurentSeries ℂ)) *
            (HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ)) := (mul_assoc _ _ _).symm
      _ = HahnSeries.single (-(N : ℤ)) 1 * (Q : LaurentSeries ℂ) := by
          rw [inv_mul_cancel₀ hD_ne0, one_mul]
  rw [hD_inv, HahnSeries.coeff_single_mul, one_mul]
  rcases lt_or_ge (k - -(N : ℤ)) 0 with hlt | hge
  · rw [coeff_ofPowerSeries_of_lt_zero Q hlt]; exact R.zero_mem
  · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le hge
    rw [ht, HahnSeries.ofPowerSeries_apply_coeff]
    exact hQ_mem t

theorem inv_discriminant_qExpansion_mem_subring (N : ℕ) [NeZero N] (R : Subring ℂ) (k : ℤ) :
    (qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ)⁻¹.coeff k ∈ R :=
  inv_of_powerSeries_shift N R (qExpansion N _root_.ModularForm.discriminant)
    (fun _ hi ↦ qExpansion_natCast_discriminant_coeff_of_lt hi)
    qExpansion_natCast_discriminant_coeff_self
    (fun i ↦ qExpansion_natCast_discriminant_coeff_mem i) k

theorem zpow_inv_discriminant_qExpansion_mem_subring (N : ℕ) [NeZero N] (R : Subring ℂ)
    (m : ℕ) (k : ℤ) :
    ((qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) ^ (- (m : ℤ))).coeff k ∈ R := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  induction m generalizing k with
  | zero =>
    rw [pow_zero]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [HahnSeries.coeff_one, ite_eq_right hk]; exact R.zero_mem
  | succ m ih =>
    rw [pow_succ, HahnSeries.coeff_mul]
    exact R.sum_mem fun x _ ↦ R.mul_mem (ih x.1) (inv_discriminant_qExpansion_mem_subring N R x.2)

theorem mfWeight12DivDeltaFun {N : ℕ} [NeZero N] (w : ℕ)
    (g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ)) :
    IsWeakForm (CongruenceSubgroup.Gamma N) 0
      ((g : ℍ → ℂ) * fun τ ↦ (_root_.ModularForm.discriminant τ) ^ (- (w : ℤ))) := by
  have hg : IsWeakForm (CongruenceSubgroup.Gamma N) (12 * (w : ℤ)) (g : ℍ → ℂ) := by
    simp; exact (ModularFormClass.isWeakForm g).mono (Gamma_le_Gamma1 N)
  have hD : IsWeakForm (CongruenceSubgroup.Gamma N) (12 * (- (w : ℤ)))
      (fun τ ↦ _root_.ModularForm.discriminant τ ^ (- (w : ℤ))) :=
    (isWeakForm_discriminant_zpow (- (w : ℤ))).mono le_top
  have h0 : 12 * (w : ℤ) + 12 * (- (w : ℤ)) = 0 := by ring
  exact h0 ▸ hg.mul hD

private lemma meromorphicFunction_ext_ofQuotient {N : ℕ}
    {F G : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G :=
  DFunLike.coe_injective <| F.continuous.ext_on Subgroup.CompactifiedQuotient.dense_range_ofQuotient
    G.continuous (by
      rintro _ ⟨p, rfl⟩
      induction p using Quotient.inductionOn with | h τ => exact h τ)

theorem mfWeight12DivDelta_slash_meromorphic {N : ℕ} [NeZero N] (w : ℕ)
    (g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ))
    (γ : SL(2, ℤ)) (τ : ℍ) :
    unop (modularFunctionAction N γ) (mfWeight12DivDeltaFun w g).meromorphicFunction
      (ofQuotient (Quotient.mk _ τ)) =
      (((g : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] γ) τ *
        (_root_.ModularForm.discriminant τ) ^ (- (w : ℤ))) := by
  rw [modularFunctionAction_apply_ofQuotient, IsWeakForm.meromorphicFunction_ofQuotient_mk]
  have hDslash : (fun τ ↦ _root_.ModularForm.discriminant τ ^ (- (w : ℤ))) ∣[(12 * (- (w : ℤ)) : ℤ)] γ =
      fun τ ↦ _root_.ModularForm.discriminant τ ^ (- (w : ℤ)) :=
    (isWeakForm_discriminant_zpow (- (w : ℤ))).slash_eq γ (Subgroup.mem_top γ)
  have hmul := congrFun (_root_.ModularForm.mul_slash_SL2 ((12 * w : ℕ) : ℤ) (12 * (- (w : ℤ))) γ
    (g : ℍ → ℂ) (fun τ ↦ _root_.ModularForm.discriminant τ ^ (- (w : ℤ)))) τ
  have h0 : ((12 * w : ℕ) : ℤ) + 12 * (- (w : ℤ)) = 0 := by push_cast; ring
  rw [h0, hDslash] at hmul
  have h1 : (((g : ℍ → ℂ) * fun τ ↦ _root_.ModularForm.discriminant τ ^ (- (w : ℤ))) ∣[(0 : ℤ)] γ) τ =
      ((g : ℍ → ℂ) (γ • τ) * (_root_.ModularForm.discriminant (γ • τ)) ^ (- (w : ℤ))) := by
    rw [TauCeti.ModularForm.SL_slash_zero]; rfl
  have hval : ((g : ℍ → ℂ) (γ • τ) * (_root_.ModularForm.discriminant (γ • τ)) ^ (- (w : ℤ))) =
      ((g : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] γ) τ * (_root_.ModularForm.discriminant τ) ^ (- (w : ℤ)) :=
    h1.symm.trans hmul
  exact congrArg (OnePoint.some : ℂ → OnePoint ℂ) hval

theorem laurentQExpansion_mfWeight12DivDelta_slash {N : ℕ} [NeZero N] (w : ℕ)
    (g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ)) (γ : SL(2, ℤ)) :
    laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionAction N γ) (mfWeight12DivDeltaFun w g).meromorphicFunction) =
      (UpperHalfPlane.qExpansion N (_root_.ModularForm.translate g (mapGL ℝ γ)) : LaurentSeries ℂ) *
        (UpperHalfPlane.qExpansion N _root_.ModularForm.discriminant : LaurentSeries ℂ) ^ (- (w : ℤ)) := by
  have hg_tr : ((_root_.ModularForm.translate g (mapGL ℝ γ) : ℍ → ℂ)) =
      (g : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] γ :=
    _root_.ModularForm.SL_slash g γ
  have hfun : (fun τ ↦ (unop (modularFunctionAction N γ)
      (mfWeight12DivDeltaFun w g).meromorphicFunction).finitePart (ofQuotient (Quotient.mk _ τ))) =
      ((_root_.ModularForm.translate g (mapGL ℝ γ) : ℍ → ℂ) *
        fun τ ↦ _root_.ModularForm.discriminant τ ^ (- (w : ℤ))) := by
    ext τ
    rw [MeromorphicFunction.finitePart_of_eq_coe (mfWeight12DivDelta_slash_meromorphic w g γ τ), hg_tr]
    rfl
  rw [laurentQExpansion_cuspDatumInftyGamma, hfun]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hper_g := natCast_mem_strictPeriods_conjAct_of_Gamma_le
    (Subgroup.map_mono (Gamma_le_Gamma1 N)) γ
  have hana_g : AnalyticAt ℂ (cuspFunction N (_root_.ModularForm.translate g (mapGL ℝ γ) : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero _ hN hper_g
  have hper_D : (N : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]; exact ⟨N, by simp⟩
  have hana_D : AnalyticAt ℂ (cuspFunction N _root_.ModularForm.discriminant) 0 := by
    simpa only [CuspForm.coe_discriminant] using
      ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant hN hper_D
  have hpow_eq : (fun τ : ℍ ↦ _root_.ModularForm.discriminant τ ^ (- (w : ℤ))) =
      (((_root_.ModularForm.discriminant : ℍ → ℂ) ^ w)⁻¹) := by
    ext τ; simp [zpow_neg, zpow_natCast]
  rw [hpow_eq]
  have hm_Dw : _root_.MeromorphicAt (cuspFunction N ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ w)) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hana_D.meromorphicAt w
  have hm_Dinv : _root_.MeromorphicAt
      (cuspFunction N (((_root_.ModularForm.discriminant : ℍ → ℂ) ^ w)⁻¹)) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_inv hm_Dw
  rw [UpperHalfPlane.laurentQExpansion_mul hana_g.meromorphicAt hm_Dinv,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hana_g,
    UpperHalfPlane.laurentQExpansion_inv hm_Dw,
    UpperHalfPlane.laurentQExpansion_pow hana_D.meromorphicAt w,
    UpperHalfPlane.laurentQExpansion_of_analyticAt hana_D,
    zpow_neg, zpow_natCast]

theorem mfWeight12DivDeltaFun_slash_eq_of_mem_Gamma1 {N : ℕ} [NeZero N] (w : ℕ)
    (g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 N) :
    unop (modularFunctionAction N γ) (mfWeight12DivDeltaFun w g).meromorphicFunction =
      (mfWeight12DivDeltaFun w g).meromorphicFunction := by
  apply meromorphicFunction_ext_ofQuotient
  intro τ
  rw [mfWeight12DivDelta_slash_meromorphic, IsWeakForm.meromorphicFunction_ofQuotient_mk]
  have hgγ : (g : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] γ = g := by
    rw [_root_.ModularForm.SL_slash]; exact g.slash_action_eq' (mapGL ℝ γ) ⟨γ, hγ, rfl⟩
  rw [hgγ]; rfl

theorem mfWeight12DivDeltaFun_mem_lOneK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ))
    (hg_q : ∀ n : ℕ, (qExpansion 1 g).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    ∃ x : LOneK N m hmN, (x.1 : MeromorphicFunction _) = (mfWeight12DivDeltaFun w g).meromorphicFunction := by
  let Km := Subfield.closure {z : ℂ | z ^ m = 1}
  have hKm_le : Km ≤ Subfield.closure {z : ℂ | z ^ N = 1} := Subfield.closure_mono fun z hz ↦ by
    obtain ⟨t, rfl⟩ := hmN
    change z ^ (m * t) = 1
    rw [pow_mul, hz, one_pow]
  have hqN : UpperHalfPlane.qExpansion N g = PowerSeries.expand N (NeZero.ne N) (qExpansion 1 g) := by
    simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
      (SlashInvariantFormClass.periodic_comp_ofComplex g (one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_strictPeriods_Gamma1_map N))
  have hmem_Km : (mfWeight12DivDeltaFun w g).meromorphicFunction ∈
      coeffSubfield (cuspDatumInftyGamma N) Km := by
    rw [mem_coeffSubfield]
    intro k
    have hexp := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff k)
      (laurentQExpansion_mfWeight12DivDelta_slash w g 1)
    have hid : unop (modularFunctionAction N 1) (mfWeight12DivDeltaFun w g).meromorphicFunction =
        (mfWeight12DivDeltaFun w g).meromorphicFunction := by simp
    have htr1 : (_root_.ModularForm.translate g (mapGL ℝ (1 : SL(2, ℤ))) : ℍ → ℂ) = g := by
      change ((g : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] mapGL ℝ (1 : SL(2, ℤ))) = g
      rw [map_one, SlashAction.slash_one]
    rw [hid, htr1] at hexp
    rw [hexp, HahnSeries.coeff_mul]
    refine Km.sum_mem fun p _ ↦ Km.mul_mem ?_
      (zpow_inv_discriminant_qExpansion_mem_subring N Km.toSubring w p.2)
    cases p.1 with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff,
        show (UpperHalfPlane.qExpansion N (g : ℍ → ℂ)).coeff n =
          (UpperHalfPlane.qExpansion N g).coeff n from rfl,
        hqN, PowerSeries.coeff_expand]
      split_ifs
      · exact hg_q (n / N)
      · exact Km.zero_mem
    | negSucc n =>
      rw [coeff_ofPowerSeries_neg_local]
      exact Km.zero_mem
  let F : modularFunctionField N :=
    ⟨_, by rw [modularFunctionField_def]; exact coeffSubfield_mono _ hKm_le hmem_Km⟩
  have hF_inv : F ∈ LOneK N m hmN := by
    intro γ hγ
    have hmul := Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL γ
    rw [← hmul, map_mul, unop_mul, RingAut.mul_apply]
    have hsl_fix : unop (modularFunctionFieldGLAction N
        (Matrix.SpecialLinearGroup.toGL (R := ZMod N) γ.slFactor)) F = F := by
      rw [modularFunctionFieldGLAction_toGL]
      obtain ⟨gSL, hgSL⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective γ.slFactor
      have hgSL_mem : gSL ∈ Gamma1 N := by
        have hsl10 : γ.slFactor 1 0 = 0 := by
          have h := congrArg (fun M : GL (Fin 2) (ZMod N) ↦ M 1 0) hmul
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.SpecialLinearGroup.coe_GL_coe_matrix, diagGL_coe] at h
          simpa using h.trans hγ.1
        have hsl00 : γ.slFactor 0 0 = 1 := by
          have h := congrArg (fun M : GL (Fin 2) (ZMod N) ↦ M 0 0) hmul
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.SpecialLinearGroup.coe_GL_coe_matrix, diagGL_coe] at h
          simpa using h.trans hγ.2.1
        have hdet1 := γ.slFactor.det_coe
        rw [Matrix.det_fin_two, hsl10, hsl00, mul_zero, sub_zero, one_mul] at hdet1
        rw [Gamma1_mem]
        exact ⟨by change (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) gSL) 0 0 = 1
                  rw [hgSL]; exact hsl00,
               by change (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) gSL) 1 1 = 1
                  rw [hgSL]; exact hdet1,
               by change (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) gSL) 1 0 = 0
                  rw [hgSL]; exact hsl10⟩
      apply Subtype.ext
      rw [coe_unop_modularFunctionFieldActionZMod_apply, ← hgSL, modularFunctionActionZMod_map]
      exact mfWeight12DivDeltaFun_slash_eq_of_mem_Gamma1 w g hgSL_mem
    rw [hsl_fix, unop_modularFunctionFieldGLAction_diagGL]
    obtain ⟨σ, hσ⟩ := (Matrix.GeneralLinearGroup.det γ).exists_ringEquiv_apply_stdAddChar_one
    apply Subtype.ext
    apply (laurentQExpansion_injective (cuspDatumInftyGamma N))
    rw [laurentQExpansion_modularFunctionFieldDiagAction (σ := (σ : ℂ →+* ℂ)) hσ]
    ext k
    rw [HahnSeries.coeff_mapRingHom]
    have hk := (mem_coeffSubfield _).mp hmem_Km k
    let eqF : Subfield ℂ := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)
    have hle : Km ≤ eqF := Subfield.closure_le.mpr fun z hz ↦ by
      have hzN : z ^ N = 1 := by
        obtain ⟨t, rfl⟩ := hmN
        rw [pow_mul, show z ^ m = 1 from hz, one_pow]
      have hcyc := (Matrix.GeneralLinearGroup.det γ).coe_cyclotomicConjugate (σ := (σ : ℂ →+* ℂ))
        hσ ⟨z, Subfield.subset_closure hzN⟩
      exact hcyc.symm.trans (cyclotomicConjugate_eq_self_of_dvd hmN hγ.2.2 hz)
    exact hle hk
  exact ⟨⟨F, hF_inv⟩, rfl⟩

/-- `(g / Δ^w)` as an element of `LOneK N m hmN`, for `g` of weight `12 * w` with
`q`-expansion in `ℚ(ζ_m)`. -/
def mfWeight12DivDelta {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ))
    (hg_q : ∀ n : ℕ, (qExpansion 1 g).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    LOneK N m hmN :=
  (mfWeight12DivDeltaFun_mem_lOneK hmN w g hg_q).choose

@[simp]
theorem coe_mfWeight12DivDelta {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (g : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ))
    (hg_q : ∀ n : ℕ, (qExpansion 1 g).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    ((mfWeight12DivDelta hmN w g hg_q).1 :
      MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      (mfWeight12DivDeltaFun w g).meromorphicFunction :=
  (mfWeight12DivDeltaFun_mem_lOneK hmN w g hg_q).choose_spec

end DiscriminantRatio

end Lib.HilbertModularForms.Silliman.DegreeOne
