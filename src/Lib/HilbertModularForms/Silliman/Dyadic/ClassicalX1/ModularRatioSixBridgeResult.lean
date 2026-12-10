module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateCuspMaps
public import Lib.HilbertModularForms.Silliman.Dyadic.DiagLevelCusp
public import Mathlib.NumberTheory.ModularForms.QExpansion
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixBridge
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixInt
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixQDescent
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixQResult
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Full `modularRatioSix_bridge` Result

Assembles `modularRatioSix_bridge`, proving the exact `modularRatio_bridge` field of
`ClassicalX1Datum` using `f⁶ / E₆^g`, `exists_descent_of_laurentQExpansion_range`,
`isIntegral_jSubInv_modularRatioSix`, `exists_clear_denom_integral_of_map`, `infCuspEval`,
and `gamCuspEval`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Filter HahnSeries IsLocalRing ModularForm PowerSeries
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
  TauCeti.RiemannSurface.MeromorphicFunction UpperHalfPlane
  Lib.HilbertModularForms.Silliman.Dyadic
open scoped MatrixGroups Topology

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section BridgeResult

private lemma powerSeries_expand_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {m : ℕ} (hm : m ≠ 0) (p : PowerSeries R) :
    (PowerSeries.expand m hm p).map φ = PowerSeries.expand m hm (p.map φ) := by
  ext k
  rw [PowerSeries.coeff_map]
  by_cases hk : m ∣ k
  · obtain ⟨j, rfl⟩ := hk
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]
  · rw [PowerSeries.coeff_expand_of_not_dvd m hm _ hk,
      PowerSeries.coeff_expand_of_not_dvd m hm _ hk, map_zero]

private lemma phi_powerSeries_eq (O : Type) [CommRing O] [IsDomain O]
    (ιK : FractionRing O →+* ℂ) {m : ℕ} (hm : m ≠ 0) (p : PowerSeries O) :
    (hahnMapRingHom ιK) ((expandLaurentK₀ m hm) ((powOToLaurentK₀ O)
        (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) p))) =
      ((PowerSeries.expand m hm (p.map (ιK.comp (algebraMap O (FractionRing O)))) :
        PowerSeries ℂ) : LaurentSeries ℂ) := by
  rw [powOToLaurentK₀_algebraMap, expandLaurentK₀_powerSeries, hahnMapRingHom_powerSeries,
    powerSeries_expand_map]
  congr 2

private lemma qExpansion_nat_eq_expand {N : ℕ} [NeZero N] {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) :
    qExpansion (N : ℝ) (⇑f : ℍ → ℂ) =
      PowerSeries.expand N (NeZero.ne N) (qExpansion 1 (⇑f : ℍ → ℂ)) := by
  have h1 : (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff]
    refine Subgroup.mem_map.mpr ⟨ModularGroup.T, ?_, ?_⟩
    · rw [Gamma1_mem]; simp [ModularGroup.T]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [ModularGroup.T, Matrix.GeneralLinearGroup.upperRightHom]
  have heq := TauCeti.qExpansion_nat_mul (g := (⇑f : ℍ → ℂ)) one_ne_zero (NeZero.pos N)
    (SlashInvariantFormClass.periodic_comp_ofComplex f h1)
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos h1)
  rwa [mul_one] at heq

theorem modularRatioSix_bridge
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [Module.Finite ℤ_[2] O] [CharZero O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (ιK : FractionRing O →+* ℂ)
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')]
    {ϖ : O} (hϖ : Irreducible ϖ)
    [DecidableEq (FractionRing (PowerSeries O))]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M')) (h0_inf : IsUnit (1 - ζ))
    (hι_ζ : ιK (algebraMap O (FractionRing O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / ↑(2 ^ b * M')))
    (g : ℕ) (_hg : 0 < g) (f : ModularForm (Gamma1 (2 ^ b * M')) (g : ℤ))
    (hqf : ∃ q_f : PowerSeries O,
      q_f - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧
      qExpansion 1 (⇑f : ℍ → ℂ) = q_f.map (ιK.comp (algebraMap O (FractionRing O))))
    (htend : Tendsto (fun τ : ℍ ↦ ((⇑f : ℍ → ℂ) ∣[(g : ℤ)]
      Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b)) τ)
      UpperHalfPlane.atImInfty (𝓝 0)) :
    let hM'4 : 4 ≤ M' := by omega
    let A₀ := A₀Of O hM'4 hM'
    let L := LOf O hb hM'4
    let _ : Algebra A₀ L := (a₀ToLOf O hb hM'4 hM').toAlgebra
    let h0 : IsUnit (1 - PowerSeries.X ^ 0 * PowerSeries.C ζ) := by
      simpa only [pow_zero, one_mul, map_sub, map_one] using h0_inf.map PowerSeries.C
    let h0_gam : IsUnit (1 - PowerSeries.X ^ 1 * PowerSeries.C ζ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, pow_one,
        PowerSeries.constantCoeff_X, zero_mul, sub_zero]
      exact isUnit_one
    let inf := infCuspEval O hb hM'5 hM' hϖ hζ h0
    let gam := gamCuspEval O hb hM'5 hM' hϖ hζ h0_gam
    ∃ (h_alg : L) (m : ℕ) (b_alg : integralClosure A₀ L) (q_h : PowerSeries O),
      algebraMap A₀ L (algebraMap O A₀ ϖ) ^ m * h_alg =
        algebraMap (integralClosure A₀ L) L b_alg ∧
      inf.q_int b_alg = PowerSeries.C ϖ ^ m * q_h ∧
      q_h - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧
      PowerSeries.constantCoeff (gam.q_int b_alg) = 0 := by
  let N := 2 ^ b * M'
  let : NeZero N := dyadicMul_neZero b M'
  have hN4 : 4 ≤ N :=
    Nat.le_trans (by omega : 4 ≤ M') (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing (FractionRing O) N) := isIntegral_yOne_fracBase O hN4
  have hM'4 : 4 ≤ M' := by omega
  let K₀ := FractionRing O
  let L := LOf O hb hM'4
  let A₀ := A₀Of O hM'4 hM'
  let _ : Algebra A₀ L := (a₀ToLOf O hb hM'4 hM').toAlgebra
  let h0 : IsUnit (1 - PowerSeries.X ^ 0 * PowerSeries.C ζ) := by
    simpa only [pow_zero, one_mul, map_sub, map_one] using h0_inf.map PowerSeries.C
  let h0_gam : IsUnit (1 - PowerSeries.X ^ 1 * PowerSeries.C ζ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_mul, pow_one,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero]
    exact isUnit_one
  let inf := infCuspEval O hb hM'5 hM' hϖ hζ h0
  let gam := gamCuspEval O hb hM'5 hM' hϖ hζ h0_gam
  let ιO : O →+* ℂ := ιK.comp (algebraMap O K₀)
  obtain ⟨q_f, hq_f_cong, hq_f_eq⟩ := hqf
  obtain ⟨q_E6, hq_E6_cong, hq_E6_unit, hq_E6_eq⟩ := qExpansion_E6_O O ιK hϖ
  let u_E6 : (PowerSeries O)ˣ := (hq_E6_unit.pow g).unit
  let q_h : PowerSeries O := q_f ^ 6 * (u_E6⁻¹ : (PowerSeries O)ˣ)
  have hqh1 : q_h - 1 ∈ Ideal.span {PowerSeries.C ϖ} := by
    let I : Ideal (PowerSeries O) := Ideal.span {PowerSeries.C ϖ}
    let π := Ideal.Quotient.mk I
    have hπf : π q_f = 1 :=
      sub_eq_zero.mp (by rw [← map_one π, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hq_f_cong)
    have hπE : π q_E6 = 1 :=
      sub_eq_zero.mp (by rw [← map_one π, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hq_E6_cong)
    have hπu : π (u_E6 : PowerSeries O) = 1 := by
      have hu_eq : (u_E6 : PowerSeries O) = q_E6 ^ g := rfl
      rw [hu_eq, map_pow, hπE, one_pow]
    have hπinv : π ((u_E6⁻¹ : (PowerSeries O)ˣ) : PowerSeries O) = 1 := by
      have hmul : π ((u_E6 : PowerSeries O) * (u_E6⁻¹ : (PowerSeries O)ˣ)) = 1 := by
        rw [Units.mul_inv, map_one]
      rw [map_mul, hπu, one_mul] at hmul
      exact hmul
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    dsimp only [q_h]
    rw [map_mul, map_pow, hπf, hπinv, one_pow, one_mul, sub_self]
  let Φ : PowerSeries O →+* LaurentSeries ℂ :=
    (hahnMapRingHom ιK).comp ((expandLaurentK₀ N (NeZero.ne N)).comp
      ((powOToLaurentK₀ O).comp (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)))))
  have hexp_inj : Function.Injective (expandLaurentK₀ (K₀ := K₀) N (NeZero.ne N)) :=
    RingHom.injective _
  have hpow_inj : Function.Injective (powOToLaurentK₀ O) := RingHom.injective _
  have hΦ_inj : Function.Injective Φ :=
    (hahnMapRingHom_injective ιK.injective).comp
      (hexp_inj.comp (hpow_inj.comp (IsFractionRing.injective (PowerSeries O) _)))
  let q_h_K : LaurentSeries K₀ :=
    expandLaurentK₀ N (NeZero.ne N) (powOToLaurentK₀ O (algebraMap (PowerSeries O) _ q_h))
  have hΦ_qh : Φ q_h =
      laurentQExpansion (cuspDatumInftyGamma N) (modularRatioSix N f).1 := by
    change (hahnMapRingHom ιK) q_h_K = _
    rw [laurentQExpansion_infty_modularRatioSix N hN4 f]
    have hE6_exp : qExpansion (N : ℝ) (⇑E₆ : ℍ → ℂ) =
        PowerSeries.expand N (NeZero.ne N) (q_E6.map ιO) := by
      have h1 : qExpansion (N * (1 : ℝ)) (⇑E₆ : ℍ → ℂ) =
          PowerSeries.expand N (NeZero.ne N) (qExpansion 1 (⇑E₆ : ℍ → ℂ)) :=
        TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
          (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
          (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL)
      rw [mul_one] at h1
      rw [h1, hq_E6_eq]
    have hf_exp : qExpansion (N : ℝ) (⇑f : ℍ → ℂ) =
        PowerSeries.expand N (NeZero.ne N) (q_f.map ιO) := by
      rw [qExpansion_nat_eq_expand f, hq_f_eq]
    have hΦ_E6 : Φ (u_E6 : PowerSeries O) = (qExpansion (N : ℝ) (⇑E₆ : ℍ → ℂ) : LaurentSeries ℂ) ^ g := by
      change (hahnMapRingHom ιK) ((expandLaurentK₀ N (NeZero.ne N)) ((powOToLaurentK₀ O)
        (algebraMap (PowerSeries O) _ (q_E6 ^ g)))) = _
      rw [phi_powerSeries_eq O ιK (NeZero.ne N) (q_E6 ^ g), map_pow, map_pow, ← hE6_exp,
        PowerSeries.coe_pow]
    have hΦ_f6 : Φ (q_f ^ 6) = (qExpansion (N : ℝ) (⇑f : ℍ → ℂ) : LaurentSeries ℂ) ^ 6 := by
      change (hahnMapRingHom ιK) ((expandLaurentK₀ N (NeZero.ne N)) ((powOToLaurentK₀ O)
        (algebraMap (PowerSeries O) _ (q_f ^ 6)))) = _
      rw [phi_powerSeries_eq O ιK (NeZero.ne N) (q_f ^ 6), map_pow, map_pow, ← hf_exp,
        PowerSeries.coe_pow]
    have hmul : Φ q_h * (qExpansion (N : ℝ) (⇑E₆ : ℍ → ℂ) : LaurentSeries ℂ) ^ g =
        (qExpansion (N : ℝ) (⇑f : ℍ → ℂ) : LaurentSeries ℂ) ^ 6 := by
      rw [← hΦ_E6, ← map_mul, show q_h * (u_E6 : PowerSeries O) = q_f ^ 6 from by
        dsimp only [q_h]; rw [mul_assoc, Units.inv_mul, mul_one], hΦ_f6]
    exact eq_div_of_mul_eq (pow_ne_zero g (qExpansion_E6_ne_zero N)) hmul
  obtain ⟨h_alg, hh_map⟩ := exists_descent_of_laurentQExpansion_range O ιK hb hM'5 hM' hϖ hζ
    h0_inf hι_ζ rfl hN4 (modularRatioSix N f) q_h_K hΦ_qh.symm
  have hint := isIntegral_jSubInv_modularRatioSix N hN4 f
  rw [← hh_map] at hint
  obtain ⟨m, b_alg, hmh⟩ := exists_clear_denom_integral_of_map O ιK hb hM'5 hM' hϖ hζ
    h0_inf hι_ζ rfl hN4 h_alg hint
  have hLO : ∀ r : O, a₀ToLOf O hb hM'4 hM' (algebraMap O A₀ r) =
      lOfBaseHom O hb hM'4 (algebraMap O K₀ r) := fun r ↦ by
    dsimp only [a₀ToLOf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have h2 : algebraMap A₀ (xOneField O M') (algebraMap O A₀ r) =
        algebraMap (yOneBaseRing O M') (xOneField O M') (baseToYOneRingHom O M' r) := rfl
    rw [h2, baseChangeFracIso_algebraMap, baseChangeYOneRingHom_comp_base,
      fracForgetDyadicRingHom_algebraMap, yOneForgetDyadicRingHom_comp_base]
    rfl
  have hb_eq : algebraMap (integralClosure A₀ L) L b_alg =
      (lOfBaseHom O hb hM'4 (algebraMap O K₀ ϖ ^ m)) * h_alg := by
    rw [← hmh]
    congr 1
    change a₀ToLOf O hb hM'4 hM' (algebraMap O A₀ ϖ) ^ m = _
    rw [← map_pow (a₀ToLOf O hb hM'4 hM'), ← map_pow (algebraMap O A₀), hLO, map_pow]
  refine ⟨h_alg, m, b_alg, q_h, hmh, ?_, hqh1, ?_⟩
  · apply hΦ_inj
    have hq_ϖ_L : inf.q_L (lOfBaseHom O hb hM'4 (algebraMap O K₀ ϖ)) =
        algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (PowerSeries.C ϖ) := by
      rw [← hLO ϖ]
      have h1 := inf.hq_compat (algebraMap A₀ (integralClosure A₀ L) (algebraMap O A₀ ϖ))
      rw [inf.hq_ϖ] at h1
      exact h1.symm
    have hqinf_L : algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (inf.q_int b_alg) =
        inf.q_L (algebraMap (integralClosure A₀ L) L b_alg) := inf.hq_compat b_alg
    change (hahnMapRingHom ιK) ((expandLaurentK₀ N (NeZero.ne N)) ((powOToLaurentK₀ O)
      (algebraMap (PowerSeries O) _ (inf.q_int b_alg)))) = _
    have hinf_eq := cuspInf_laurentQExpansion_eq O ιK hb hM'5 hM' hϖ hζ h0_inf hι_ζ rfl hN4 h_alg
    dsimp only at hinf_eq
    rw [← hahnMapRingHom_powOToLaurentK₀, ← hahnMapRingHom_expandLaurentK₀] at hinf_eq
    have hinf_eq' : (hahnMapRingHom ιK) ((expandLaurentK₀ N (NeZero.ne N)) ((powOToLaurentK₀ O)
        (inf.q_L h_alg))) = laurentQExpansion (cuspDatumInftyGamma N) (modularRatioSix N f).1 := by
      rw [hinf_eq, ← hh_map]
      rfl
    rw [hqinf_L, hb_eq, map_mul, map_pow (lOfBaseHom O hb hM'4), map_pow inf.q_L, hq_ϖ_L,
      map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hinf_eq', ← hΦ_qh]
    have h1 : (hahnMapRingHom ιK) ((expandLaurentK₀ N (NeZero.ne N)) ((powOToLaurentK₀ O)
        (algebraMap (PowerSeries O) _ (PowerSeries.C ϖ)))) = Φ (PowerSeries.C ϖ) := rfl
    rw [h1, ← map_pow Φ (PowerSeries.C ϖ) m, ← map_mul Φ (PowerSeries.C ϖ ^ m) q_h]
  · let Φ_gam : PowerSeries O →+* LaurentSeries ℂ :=
      (hahnMapRingHom ιK).comp ((expandLaurentK₀ (2 ^ b) (pow_ne_zero b two_ne_zero)).comp
        ((powOToLaurentK₀ O).comp (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)))))
    have hΦ_gam_const : ∀ p : PowerSeries O,
        (Φ_gam p).coeff 0 = ιO (PowerSeries.constantCoeff p) := fun p ↦ by
      dsimp only [Φ_gam, RingHom.comp_apply]
      rw [phi_powerSeries_eq, PowerSeries.coeff_coe]
      simp only [lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
      rw [show (0 : ℕ) = 2 ^ b * 0 from (mul_zero (2 ^ b)).symm,
        PowerSeries.coeff_expand_mul, PowerSeries.coeff_map,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hconst_slash : (qExpansion (N : ℝ) (⇑f ∣[(g : ℤ)]
        Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b))).coeff 0 = 0 := by
      have hconj := conj_T_mem_Gamma1 N (gammaLowerTwoPow b)
      have hper := periodic_slash_of_conj_T_mem f (gammaLowerTwoPow b) ⟨N, NeZero.pos N⟩ hconj
      have han := analyticAt_cuspFunction_slash f (gammaLowerTwoPow b) ⟨N, NeZero.pos N⟩ hconj
      rw [UpperHalfPlane.qExpansion_coeff_zero (Nat.cast_pos.mpr (NeZero.pos N)) han hper]
      exact htend.limUnder_eq
    have hgam_laur_0 : (laurentQExpansion (cuspDatumGamma N (gammaLowerTwoPow b))
        (modularRatioSix N f).1).coeff 0 = 0 := by
      rw [laurentQExpansion_cusp_modularRatioSix N hN4 f (gammaLowerTwoPow b)]
      have hS2 : PowerSeries.constantCoeff ((qExpansion (N : ℝ) (⇑E₆ : ℍ → ℂ)) ^ g) ≠ 0 := by
        rw [map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          qExpansion_E6_coeff_zero (NeZero.ne N), one_pow]
        exact one_ne_zero
      have hS2_u : IsUnit ((qExpansion (N : ℝ) (⇑E₆ : ℍ → ℂ)) ^ g) :=
        PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hS2)
      rw [← PowerSeries.coe_pow, ← PowerSeries.coe_pow]
      have hS2_coe : (((qExpansion (N : ℝ) (⇑E₆ : ℍ → ℂ) ^ g : PowerSeries ℂ) : LaurentSeries ℂ)).coeff 0 ≠ 0 := by
        rw [PowerSeries.coeff_coe]
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hS2
      have hdiv : ((qExpansion (N : ℝ) (⇑f ∣[(g : ℤ)]
            Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b)) ^ 6 : PowerSeries ℂ) :
            LaurentSeries ℂ) /
          ((qExpansion (N : ℝ) (⇑E₆ : ℍ → ℂ) ^ g : PowerSeries ℂ) : LaurentSeries ℂ) =
          (((qExpansion (N : ℝ) (⇑f ∣[(g : ℤ)]
            Matrix.SpecialLinearGroup.mapGL ℝ (gammaLowerTwoPow b)) ^ 6 *
            ((hS2_u.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) : PowerSeries ℂ) :
            LaurentSeries ℂ) := by
        refine div_eq_of_eq_mul (fun h0 ↦ hS2_coe (congrArg (fun t : LaurentSeries ℂ ↦ t.coeff 0) h0)) ?_
        have hinv : ((hS2_u.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
            (qExpansion (N : ℝ) (⇑E₆ : ℍ → ℂ) ^ g) = 1 := by
          calc ((hS2_u.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
                (qExpansion (N : ℝ) (⇑E₆ : ℍ → ℂ) ^ g)
              = ((hS2_u.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) *
                  (hS2_u.unit : PowerSeries ℂ) :=
                congrArg (((hS2_u.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * ·)
                  hS2_u.unit_spec.symm
            _ = 1 := Units.inv_mul _
        rw [← PowerSeries.coe_mul, mul_assoc, hinv, mul_one]
      rw [hdiv, PowerSeries.coeff_coe]
      simp only [lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst_slash, zero_pow (by norm_num),
        zero_mul]
    have hq_ϖ_gam : gam.q_L (lOfBaseHom O hb hM'4 (algebraMap O K₀ ϖ)) =
        algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (PowerSeries.C ϖ) := by
      rw [← hLO ϖ]
      have h1 := gam.hq_compat (algebraMap A₀ (integralClosure A₀ L) (algebraMap O A₀ ϖ))
      rw [gam.hq_ϖ] at h1
      exact h1.symm
    have hΦ_bgam : Φ_gam (gam.q_int b_alg) =
        algebraMap ℂ (LaurentSeries ℂ) (ιO ϖ ^ m) *
          laurentQExpansion (cuspDatumGamma N (gammaLowerTwoPow b)) (modularRatioSix N f).1 := by
      change (hahnMapRingHom ιK) ((expandLaurentK₀ (2 ^ b) (pow_ne_zero b two_ne_zero))
        ((powOToLaurentK₀ O) (algebraMap (PowerSeries O) _ (gam.q_int b_alg)))) = _
      have hb_eq' : (b_alg : L) = (lOfBaseHom O hb hM'4 (algebraMap O K₀ ϖ ^ m)) * h_alg := hb_eq
      have hgam_eq := cuspGam_laurentQExpansion_eq O ιK hb hM'5 hM' hϖ hζ hι_ζ rfl hN4 h_alg
      dsimp only at hgam_eq
      rw [← hahnMapRingHom_powOToLaurentK₀, ← hahnMapRingHom_expandLaurentK₀] at hgam_eq
      have hgam_eq' : (hahnMapRingHom ιK) ((expandLaurentK₀ (2 ^ b) (pow_ne_zero b two_ne_zero))
          ((powOToLaurentK₀ O) (gam.q_L h_alg))) =
          laurentQExpansion (cuspDatumGamma N (gammaLowerTwoPow b)) (modularRatioSix N f).1 := by
        rw [hgam_eq, ← hh_map]
        rfl
      rw [gam.hq_compat b_alg, hb_eq', map_mul, map_pow (lOfBaseHom O hb hM'4), map_pow gam.q_L,
        hq_ϖ_gam, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hgam_eq']
      congr 1
      rw [phi_powerSeries_eq, PowerSeries.map_C, PowerSeries.expand_C,
        map_pow (algebraMap ℂ (LaurentSeries ℂ)) (ιO ϖ) m]
      rfl
    have hcoeff_0 : ιO (PowerSeries.constantCoeff (gam.q_int b_alg)) = 0 := by
      rw [← hΦ_gam_const, hΦ_bgam, laurent_algebraMap_mul_coeff, hgam_laur_0, mul_zero]
    exact (ιK.injective.comp (IsFractionRing.injective O K₀))
      (hcoeff_0.trans (map_zero ιO).symm)

end BridgeResult

end Lib.HilbertModularForms.Geometry.Classical.X1
