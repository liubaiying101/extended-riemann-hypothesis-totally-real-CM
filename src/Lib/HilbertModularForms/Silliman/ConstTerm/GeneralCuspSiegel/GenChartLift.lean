module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenChartCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitK1AbLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioModFrac
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TwistedQExpRange
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FiberInv
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChartQExpInj
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGenAux
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# General-`g_q` `OrbitK1GenIdx` Lifts and Weight-4 Form (`GenChartLift`)

1. `gen_orbitK1Gen_exists_b_num_den`: every `idx : OrbitK1GenIdx` (`.ab`, `.abInv`, `.tors`) lifts
   to a cleared quotient `b_num / b_den` in `ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)`.
2. `gen_exists_pos_weight_theta_form`: general-`g_q` nonzero convergent weight-`4` modular form.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsLocalRing NumberField
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge New New.PointFn
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section Lifts

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Specialization of `gen_chartQExpℂ_mem_subfield` to `modFracSubfield`. -/
theorem gen_chartQExpℂ_mem_modFracSubfield
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (C : GenOrbitChartCompat U 𝔫 o D)
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 (orbitBaseClass 𝔫 o) C.td.qd.ch C.cp M_core c_star)
    (φ : FractionRing U.S.OUnr →+* ℂ) (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO)
    (b : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
      letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
      ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) :
    letI : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
    algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQExpℂ D φ b).1.1 ∈
      modFracSubfield P D.M_hi M_core c_star :=
  gen_chartQExpℂ_mem_subfield U 𝔫 o D C mf φ hφ (modFracSubfield P D.M_hi M_core c_star)
    (constHom_mem_modFracSubfield P D.M_hi M_core c_star)
    (fun idx ↦ ⟨mf.weightMult idx, formalQSeriesOfLe C.hM_le ℂ (mf.numS idx),
      formalQSeriesOfLe C.hM_le ℂ (mf.denS idx), mf.numFn idx, mf.denFn idx,
      fun h0 ↦ mf.hdenS_ne idx (formalQSeriesOfLe_inj C.hM_le ℂ (h0.trans (map_zero _).symm)),
      mf.hden_ne idx,
      OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hnum_conv idx),
      OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hden_conv idx),
      mf.hnum_mod idx, mf.hden_mod idx, rfl⟩) b

private lemma div_mem_fracLift_range {B Q : Type} [CommRing B] [IsDomain B]
    [CommRing Q] [IsDomain Q] (qB : B →+* Q) (hqB : Function.Injective qB) (a b : B) :
    algebraMap Q (FractionRing Q) (qB a) / algebraMap Q (FractionRing Q) (qB b) ∈
      (IsFractionRing.lift (A := B) (K := FractionRing B)
        (g := (algebraMap Q (FractionRing Q)).comp qB)
        ((IsFractionRing.injective Q (FractionRing Q)).comp hqB)).range :=
  ⟨algebraMap B (FractionRing B) a / algebraMap B (FractionRing B) b, by
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]; rfl⟩

private lemma exists_cleared_of_mem_fracLift_range {B Q : Type} [CommRing B] [IsDomain B]
    [CommRing Q] [IsDomain Q] (qB : B →+* Q) (hqB : Function.Injective qB)
    {num den : Q} (hden : den ≠ 0)
    (hmem : algebraMap Q (FractionRing Q) num / algebraMap Q (FractionRing Q) den ∈
      (IsFractionRing.lift (A := B) (K := FractionRing B)
        (g := (algebraMap Q (FractionRing Q)).comp qB)
        ((IsFractionRing.injective Q (FractionRing Q)).comp hqB)).range) :
    ∃ b_num b_den : B, b_den ≠ 0 ∧ qB b_num * den = qB b_den * num := by
  obtain ⟨q, hq⟩ := hmem
  obtain ⟨b_num, b_den, hb_den_mem, hbd⟩ := IsFractionRing.div_surjective (A := B) q
  have hb_den_ne : b_den ≠ 0 := nonZeroDivisors.ne_zero hb_den_mem
  refine ⟨b_num, b_den, hb_den_ne, ?_⟩
  rw [← hbd, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap] at hq
  have hd1 : algebraMap Q (FractionRing Q) (qB b_den) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Q _)).mpr ((map_ne_zero_iff qB hqB).mpr hb_den_ne)
  have hd2 : algebraMap Q (FractionRing Q) den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Q _)).mpr hden
  change algebraMap Q (FractionRing Q) (qB b_num) / algebraMap Q (FractionRing Q) (qB b_den) = _ at hq
  rw [div_eq_div_iff hd1 hd2] at hq
  exact IsFractionRing.injective Q (FractionRing Q) (by rw [map_mul, map_mul, hq, mul_comm])

/-- Every `OrbitK1GenIdx` generator ratio `mf.numS idx / mf.denS idx` (`.ab`, `.abInv`, `.tors`)
lifts to a cleared quotient `b_num / b_den` in `ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)`. -/
theorem gen_orbitK1Gen_exists_b_num_den
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (C : GenOrbitChartCompat U 𝔫 o D)
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 (orbitBaseClass 𝔫 o) C.td.qd.ch C.cp M_core c_star)
    (φ : FractionRing U.S.OUnr →+* ℂ) (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO)
    (idx : OrbitK1GenIdx U.G 𝔫 (orbitBaseClass 𝔫 o)) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    ∃ b_num b_den : ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W),
      b_den ≠ 0 ∧
      (chartQExpℂ D φ b_num).1.1 * formalQSeriesOfLe C.hM_le ℂ (mf.denS idx) =
        (chartQExpℂ D φ b_den).1.1 * formalQSeriesOfLe C.hM_le ℂ (mf.numS idx) := by
  classical
  let c₀ := orbitBaseClass 𝔫 o
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : NeZero C.cp.D := ⟨C.cp.hD_pos.ne'⟩
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  let _ := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ := isIntegral_yOrbμ U.G 𝔫 c₀
  let _ := isIntegral_yOrbUnr U 𝔫 o
  have _ := isDominant_yOrbToBaseμ U.G 𝔫 c₀
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  let _ : Algebra (orbitBaseScheme U.G 𝔫 c₀).functionField (OrbitTwistedField U.G 𝔫 c₀) :=
    (kZToTwistedField U.G 𝔫 c₀).toAlgebra
  let _ : Algebra (orbitBaseScheme U.G 𝔫 c₀).functionField (yOrbμ U.G 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (yOrbToBaseμ U.G 𝔫 c₀)).hom.toAlgebra
  let _ : IsDomain (FormalQSeries F C.cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big (CyclotomicField C.cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let B := ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)
  let Q_hi := FormalQSeries F D.M_hi ℂ
  let qB : B →+* Q_hi := chartQSeriesHomℂ D φ
  have hqB_inj : Function.Injective qB := fun _ _ h ↦
    chartQExpℂ_injective D φ D.genericChartHom_injective (Subtype.ext (Subtype.ext h))
  have _ : IsDomain B := Function.Injective.isDomain qB hqB_inj
  let fB : FractionRing B →+* FractionRing Q_hi :=
    IsFractionRing.lift (A := B) (g := (algebraMap Q_hi (FractionRing Q_hi)).comp qB)
      ((IsFractionRing.injective Q_hi (FractionRing Q_hi)).comp hqB_inj)
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let _ : Algebra Γ(yOrbUnr U 𝔫 o, D.W) (yOrbUnr U 𝔫 o).functionField :=
    ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom.toAlgebra
  have _ : IsFractionRing Γ(yOrbUnr U 𝔫 o, D.W) (yOrbUnr U 𝔫 o).functionField :=
    functionField_isFractionRing_of_isAffineOpen (yOrbUnr U 𝔫 o) D.W D.hW
  let _ : Nonempty C.td.qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point C.td.qd.ch.τ₀).left specCPt,
      C.td.qd.ch.hW_K1_pt trivial⟩⟩
  let ιℂ := bigCycToComplex U.G 𝔫 C.cp.D C.cp.hD_div
  have hιOD : Function.Injective (oGlobToBigCyc U.G 𝔫 C.cp.D C.cp.hD_div) :=
    (kGlobToBigCyc U.G 𝔫 C.cp.D C.cp.hD_div).injective.comp (IsFractionRing.injective U.G.OGlob U.G.KGlob)
  have htw_in_range (x : OrbitTwistedField U.G 𝔫 c₀) :
      formalQSeriesFracOfLe C.hM_le ℂ
        (mapFracFormalQSeries C.cp.M_big ιℂ.injective
          (mapFracFormalQSeriesRing C.cp.M_big hιOD (C.td.qExpO x))) ∈ fB.range := by
    let z_unr : (yOrbUnr U 𝔫 o).functionField :=
      (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
        ((yOrbμFunctionFieldEquiv U.G 𝔫 c₀).symm x)
    obtain ⟨s_num, s_den, -, hsd⟩ :=
      IsFractionRing.div_surjective (A := Γ(yOrbUnr U 𝔫 o, D.W)) z_unr
    have hdiv_mem := div_mem_fracLift_range qB hqB_inj (chartToB D φ s_num) (chartToB D φ s_den)
    refine Eq.mp (congrArg (· ∈ fB.range) ?_) hdiv_mem
    change algebraMap Q_hi _ (chartQExpℂ D φ (chartToB D φ s_num)).1.1 /
        algebraMap Q_hi _ (chartQExpℂ D φ (chartToB D φ s_den)).1.1 = _
    rw [chartToB_qExp_eq_yOrbUnrQExpO U 𝔫 o D C φ s_num,
      chartToB_qExp_eq_yOrbUnrQExpO U 𝔫 o D C φ s_den,
      ← map_div₀ (formalQSeriesFracOfLe C.hM_le ℂ),
      ← map_div₀ (mapFracFormalQSeriesRing C.cp.M_big (complexOUnrHom_injective U φ)),
      ← map_div₀ (yOrbUnrQExpO U 𝔫 o C.td)]
    congr 1
    have hsd' : ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom s_num /
        ((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom s_den = z_unr := hsd
    rw [hsd']
    have hz : yOrbUnrQExpO U 𝔫 o C.td z_unr =
        mapFracFormalQSeriesRing C.cp.M_big U.S.toUnr_injective (C.td.qExpO x) := by
      dsimp only [z_unr]; rw [yOrbUnrQExpO_toGlobal U 𝔫 o C.td]
      exact congrArg (fun y ↦ mapFracFormalQSeriesRing C.cp.M_big U.S.toUnr_injective (C.td.qExpO y))
        ((yOrbμFunctionFieldEquiv U.G 𝔫 c₀).apply_symm_apply x)
    rw [hz]
    exact RingHom.congr_fun (mapFrac_oGlob_to_complex_eq U 𝔫 C.cp φ hφ) (C.td.qExpO x)
  have hconst_in_range (c : ℂ) :
      algebraMap Q_hi (FractionRing Q_hi) (FormalQSeries.constHom c) ∈ fB.range := by
    refine ⟨algebraMap B (FractionRing B) (algebraMap ℂ B c), ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    change algebraMap Q_hi _ (chartQExpℂ D φ (algebraMap ℂ B c)).1.1 = _
    rw [chartQExpℂ_algebraMap]; rfl
  let g_idx := (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField C.td.qd.ch.W_K1
    (C.td.qd.ch.π_K1 (MvPolynomial.X idx))
  obtain ⟨n, x, c, hspan⟩ := exists_qExpO_span_of_k1 C.td g_idx
  have hmem : algebraMap Q_hi (FractionRing Q_hi) (formalQSeriesOfLe C.hM_le ℂ (mf.numS idx)) /
      algebraMap Q_hi (FractionRing Q_hi) (formalQSeriesOfLe C.hM_le ℂ (mf.denS idx)) ∈ fB.range := by
    have heq : formalQSeriesFracOfLe C.hM_le ℂ
        (mapFracFormalQSeries C.cp.M_big ιℂ.injective (C.td.qd.qExp g_idx)) =
        algebraMap Q_hi _ (formalQSeriesOfLe C.hM_le ℂ (mf.numS idx)) /
          algebraMap Q_hi _ (formalQSeriesOfLe C.hM_le ℂ (mf.denS idx)) := by
      rw [qExp_gen_eq_modFormFrac U 𝔫 c₀ C.hg_pos C.td.qd mf idx, map_div₀,
        formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]
    rw [← heq, hspan, map_sum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [map_mul, map_mul, mapFracFormalQSeries_algebraMap, OrbitQExp.mapFormalQSeries_constHom,
      formalQSeriesFracOfLe_algebraMap, formalQSeriesOfLe_constHom]
    exact mul_mem (htw_in_range (x i)) (hconst_in_range _)
  exact exists_cleared_of_mem_fracLift_range qB hqB_inj
    (fun h0 ↦ mf.hdenS_ne idx (formalQSeriesOfLe_inj C.hM_le ℂ (h0.trans (map_zero _).symm))) hmem

omit [NumberField.IsTotallyReal F] in
private lemma finite_quot_natSpan' (M : ℕ) (hM : 0 < M) :
    Finite (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) :=
  Nat.finite_of_card_ne_zero (by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact Ideal.absNorm_eq_zero_iff.not.mpr
      (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hM.ne')))

/-- General-`g_q` nonzero convergent weight-`4` modular form on `cp.M_big` for
`GammaPrincipal P M_core c_star`. -/
lemma gen_exists_pos_weight_theta_form (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_star : NarrowClassGroup F) {g_q : GL (Fin 2) F}
    (cp : OrbitCuspParams U.G 𝔫 c₀ g_q) (ch : OrbitK1ChartData U.G 𝔫 c₀)
    (M_core : (Ideal (𝓞 F))⁰)
    (hcore : ∀ δ ∈ GammaPrincipal P M_core c_star,
      ∀ k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫,
        (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)) * δ *
          (E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q))⁻¹ ∈
          rmThetaCongSubgroup (P.t (orbitClass 𝔫 c₀ k.2)) (U.G.e (orbitClass 𝔫 c₀ k.2)) 1
            (rmThetaRatioMod U 𝔫 (orbitClass 𝔫 c₀ k.2))) :
    ∃ (E_S : FormalQSeries F cp.M_big ℂ) (E_Fn : HilbertHalfSpace F → ℂ),
      E_S ≠ 0 ∧ E_Fn ≠ 0 ∧ IsConvergentQSeries E_S E_Fn ∧
      ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * 1 : ℕ) : ℤ) E_Fn := by
  classical
  let j₀ : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫 := (1, 1)
  let c_j := orbitClass 𝔫 c₀ j₀.2
  let _ : Fintype (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)}) :=
    @Fintype.ofFinite _ (finite_quot_natSpan' cp.M₀ cp.hM0)
  let _ : Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)}) :=
    @Fintype.ofFinite _ (finite_quot_natSpan' cp.M_W cp.hMW)
  let _ : Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W) :=
    @Fintype.ofFinite _ (finite_dualOne_quot F cp.hMW)
  let ω₀ : OrbitΩ U.G c_j := 0
  let s₀ : OrbitT U.G c_j := (ch.uab j₀).s₀ ω₀
  let E_S : FormalQSeries F cp.M_big ℂ := (levSeriesℂ U 𝔫 c₀ cp j₀ ω₀ s₀) ^ 8
  let E_Fn : HilbertHalfSpace F → ℂ := fun τ ↦ (levFnℂ U 𝔫 c₀ cp j₀ ω₀ s₀ τ) ^ 8
  have hconv : IsConvergentQSeries E_S E_Fn :=
    isConvergentQSeries_pow (isConvergentQSeries_bruhatLevelThetaQSeries (cp.hγ'_pu j₀).1
      (cp.hγ'_00 j₀) (P.t c_j) (U.G.he c_j) odd_one (U.G.hr c_j) cp.hM0 cp.hMW _ _ s₀
      (cp.hMs j₀) (cp.hm_le j₀) (cp.hlev_hb j₀ ω₀ s₀)
      (by simpa only [Nat.cast_one, one_mul] using cp.hc1 j₀ 1)
      (fun r₀ ↦ by simpa only [Nat.cast_one, one_mul] using cp.hlev_hc_cross j₀ 1 ω₀ s₀ r₀)
      (cp.hlev_ha j₀ ω₀ s₀)) 8
  have han : AnalyticOnNhd ℂ (fun z ↦ E_Fn (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (halfSpaceSet F) := fun _ hz ↦
    (analyticAt_bruhatLevelThetaFn (cp.hγ'_pu j₀).1 (cp.hγ'_00 j₀) (P.t c_j)
      (U.G.he c_j) _ _ _ s₀ hz).pow 8
  have hmod : ClassicalModularForm (GammaPrincipal P M_core c_star) ((4 * 1 : ℕ) : ℤ) E_Fn :=
    classicalModularForm_of_gammaPrincipal_hol hg P ((4 * 1 : ℕ) : ℤ) M_core c_star han fun δ hδ ↦ by
      ext τ; simp only [slash, E_Fn, Nat.mul_one, Nat.cast_ofNat]
      obtain ⟨lam, -, hlam8, hlev, -⟩ := uniform_theta_smul U 𝔫 c₀ cp j₀ hδ.1 (hcore δ hδ j₀) τ
      rw [hlev ω₀ s₀, mul_pow, ← mul_assoc, hlam8, one_mul]
  let τ_g : HilbertHalfSpace F := g_q⁻¹ • ch.τ₀
  have hgtg : g_q • τ_g = ch.τ₀ := by
    dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  have hone : (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
  have h1 : LandsIn (((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point (g_q • τ_g)).left ≫
      (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom) ch.W_K1 := by
    rw [hone, Category.comp_id, hgtg]; exact ch.hW_K1_pt
  let γ' (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) := E12 (cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q)
  have hprod_ne := (orbitK1Gen_eval_core U.G 𝔫 c₀ ch one_ne_zero 1 τ_g h1 γ'
    (fun k ↦ (cp.hγ'_pu k).1) cp.hγ'_00 (fun k ↦ by
      simpa only [γ', gl2_mul_smul] using e12Shift_fiber_invariance U.G 𝔫 (orbitClass 𝔫 c₀ k.2)
        (cp.hm_shift k) ((orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ_g)) (.ab j₀ (ch.uab j₀).s₀)).1
  have hω₀_ne : levFnℂ U 𝔫 c₀ cp j₀ ω₀ s₀ τ_g ≠ 0 := by
    simp only [one_mul, γ'] at hprod_ne
    exact Finset.prod_ne_zero_iff.mp hprod_ne ω₀ (Finset.mem_univ ω₀)
  have hE_τg : E_Fn τ_g ≠ 0 := pow_ne_zero 8 hω₀_ne
  have hES_ne : E_S ≠ 0 := fun h0 ↦ by
    have hs := (hconv τ_g).2; rw [h0] at hs
    exact hE_τg (hs.unique <|
      (show (fun ν : PosSupport cp.M_big ↦ (0 : FormalQSeries F cp.M_big ℂ).coeff ν * eF ν.1 τ_g) =
        fun _ ↦ 0 from funext fun _ ↦ zero_mul _) ▸ hasSum_zero)
  exact ⟨E_S, E_Fn, hES_ne, fun h0 ↦ hE_τg (congrFun h0 τ_g), hconv, hmod⟩

end Lifts

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
