module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.CanonCuspChartComp
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChartQExpInj
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioChartLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioFormsB
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGen
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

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
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section AbGen

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma germ_ab_scale_invariant (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g_q : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 c₀ g_q}
    (td : OrbitK1QExpData U.G 𝔫 c₀ cp)
    (j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫)
    (fg : OrbitΩ U.G (orbitClass 𝔫 c₀ j.2) → OrbitT U.G (orbitClass 𝔫 c₀ j.2))
    (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    letI := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : Algebra U.G.KGlob (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField :=
      kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫)
    letI : Nonempty td.ch.W_K1 :=
      ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.ch.τ₀).left specCPt, td.ch.hW_K1_pt trivial⟩⟩
    orbitK1ScaleAut U.G 𝔫 c₀ a
        ((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.ch.W_K1
          (td.ch.π_K1 (MvPolynomial.X (.ab j fg)))) =
      (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.ch.W_K1
        (td.ch.π_K1 (MvPolynomial.X (.ab j fg))) := by
  let _ := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : Algebra U.G.KGlob (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫)
  let Y_K1 := orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let pt₀ := ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.ch.τ₀).left
  let ev : Y_K1.functionField ⟶ CommRingCat.of ℂ := genericPtFieldMap pt₀ td.ch.hτ₀_gen
  let sec := td.ch.π_K1 (MvPolynomial.X (.ab j fg))
  let α := (orbitK1ScaleAct U.G 𝔫 c₀ a).asIso.hom
  let _ : Nonempty td.ch.W_K1 := ⟨⟨pt₀ specCPt, td.ch.hW_K1_pt trivial⟩⟩
  have hpt_pre : LandsIn pt₀ (α ⁻¹ᵁ td.ch.W_K1) := fun _ _ ↦ td.ch.hW_K1_pt_scale a trivial
  let _ : Nonempty (α ⁻¹ᵁ td.ch.W_K1 : Y_K1.Opens) := ⟨⟨pt₀ specCPt, hpt_pre trivial⟩⟩
  have hL : ev ((orbitK1ScaleAut U.G 𝔫 c₀ a) (Y_K1.germToFunctionField td.ch.W_K1 sec)) =
      orbitAbRatio U.G (orbitClass 𝔫 c₀ j.2) (td.ch.uab j).s₀
        (orbitElem U.G 𝔫 c₀ j.1 j.2 • td.ch.τ₀) fg := by
    have hcmp := ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap α td.ch.W_K1) sec
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcmp
    change ev ((dominantFunctionFieldMap α).hom
      (((orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.ch.W_K1).hom sec)) = _
    rw [hcmp, ← ofSection_eq_genericPtFieldMap td.ch.hτ₀_gen hpt_pre (α.app td.ch.W_K1 sec)]
    have happ : PointFn.ofSection (α.app td.ch.W_K1 sec) (.of ℂ) pt₀ =
        PointFn.ofSection sec (.of ℂ) (pt₀ ≫ α) := by
      have h_le := (PointFn.ofSection_appLE α le_rfl sec (td.ch.hW_K1_pt_scale a)).symm
      rwa [← Scheme.Hom.app_eq_appLE] at h_le
    rw [happ, td.ch.hπ_K1_eval_scale a td.ch.τ₀ (td.ch.hW_K1_pt_scale a) (MvPolynomial.X (.ab j fg)),
      MvPolynomial.eval₂_X]
    rfl
  have hR : ev (Y_K1.germToFunctionField td.ch.W_K1 sec) =
      orbitAbRatio U.G (orbitClass 𝔫 c₀ j.2) (td.ch.uab j).s₀
        (orbitElem U.G 𝔫 c₀ j.1 j.2 • td.ch.τ₀) fg := by
    rw [← ofSection_eq_genericPtFieldMap td.ch.hτ₀_gen td.ch.hW_K1_pt sec]
    have hone : (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
    have h1 := td.ch.hπ_K1_eval_scale 1 td.ch.τ₀ (by
      rw [hone, Category.comp_id]; exact td.ch.hW_K1_pt) (MvPolynomial.X (.ab j fg))
    rw [hone, Category.comp_id] at h1
    dsimp only [sec]; rw [h1, MvPolynomial.eval₂_X]; rfl
  exact ev.hom.injective (hL.trans hR.symm)

private lemma abGen_b_num_den_of_qExp_eq_aux
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    {toBase : Y ⟶ Spec (.of O')} (D : FormalCuspChartData (F := F) O' toBase)
    (φ : FractionRing O' →+* ℂ)
    {M_big : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi)
    (qExpO : Y.functionField →+* FractionRing (FormalQSeries F M_big O'))
    (hφ_spec :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F D.M_hi O') := isDomain_formalQSeries
      letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
      ∀ a : Γ(Y, D.W),
        algebraMap (FormalQSeries F D.M_hi O') (FractionRing (FormalQSeries F D.M_hi O')) (D.φ a).1.1 =
          formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField D.W).hom a)))
    (z_unr : Y.functionField) (numS denS : FormalQSeries F M_big ℂ) (hdenS_ne : denS ≠ 0)
    (hcomp_z :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_big ℂ) := isDomain_formalQSeries
      mapFracFormalQSeriesRing M_big (f := complexBaseHom O' φ)
          (fun _ _ hxy ↦ IsFractionRing.injective O' (FractionRing O') (φ.injective hxy)) (qExpO z_unr) =
        algebraMap (FormalQSeries F M_big ℂ) _ numS /
          algebraMap (FormalQSeries F M_big ℂ) _ denS) :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    ∃ b_num b_den : ℂ ⊗[O'] Γ(Y, D.W),
      b_den ≠ 0 ∧
      (chartQExpℂ D φ b_num).1.1 * formalQSeriesOfLe hM_le ℂ denS =
        (chartQExpℂ D φ b_den).1.1 * formalQSeriesOfLe hM_le ℂ numS := by
  let _ : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  let φO := complexBaseHom O' φ
  have hφO_inj : Function.Injective φO :=
    fun x y hxy ↦ IsFractionRing.injective O' (FractionRing O') (φ.injective hxy)
  let _ : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi O') := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let _ : Algebra Γ(Y, D.W) Y.functionField := (Y.germToFunctionField D.W).hom.toAlgebra
  have _ : IsFractionRing Γ(Y, D.W) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y D.W D.hW
  obtain ⟨s_num, s_den, hs_den_mem, hsd⟩ := IsFractionRing.div_surjective (A := Γ(Y, D.W)) z_unr
  have hs_den_ne : s_den ≠ 0 := nonZeroDivisors.ne_zero hs_den_mem
  let b_num := chartToB D φ s_num
  let b_den := chartToB D φ s_den
  have hb_den_ne : b_den ≠ 0 := fun h0 ↦ hs_den_ne <| by
    have h1 := congrArg (chartQExpℂ D φ) h0
    rw [map_zero, chartQExpℂ_compat] at h1
    have h2 : formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ (D.genericChartHom s_den) = 0 := h1
    have h3 : (D.φ s_den).1.1 = 0 := FormalQSeries.ext (funext fun ν ↦ hφO_inj
      ((congrArg (fun q : FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ ↦ q.1.1.coeff ν) h2).trans
        (map_zero _).symm))
    have h4 : algebraMap (FormalQSeries F D.M_hi O')
        (FractionRing (FormalQSeries F D.M_hi O')) (D.φ s_den).1.1 = 0 := by
      have h3' : (D.φ s_den).1.1 = (0 : FormalQSeries F D.M_hi O') := h3
      rw [h3', map_zero]
    rw [hφ_spec s_den] at h4
    have h5 : (Y.germToFunctionField D.W).hom s_den = 0 :=
      qExpO.injective ((formalQSeriesFracOfLe hM_le O').injective
        (h4.trans (by rw [map_zero, map_zero])))
    exact Y.germToFunctionField_injective D.W (h5.trans (map_zero _).symm)
  refine ⟨b_num, b_den, hb_den_ne, ?_⟩
  let Q_hi := FormalQSeries F D.M_hi ℂ
  let FQ_hi := FractionRing Q_hi
  have hq_unr (a : Γ(Y, D.W)) :
      algebraMap Q_hi FQ_hi (chartQExpℂ D φ (chartToB D φ a)).1.1 =
        formalQSeriesFracOfLe hM_le ℂ
          (mapFracFormalQSeriesRing M_big hφO_inj (qExpO ((Y.germToFunctionField D.W).hom a))) := by
    have h1 : (chartQExpℂ D φ (chartToB D φ a)).1.1 = TateCuspData.mapFormalQSeries φO (D.φ a).1.1 := by
      rw [chartQExpℂ_compat]; ext ν; rfl
    have h2 := congrArg (mapFracFormalQSeriesRing D.M_hi hφO_inj) (hφ_spec a)
    exact (congrArg _ h1).trans (((mapFracFormalQSeriesRing_algebraMap D.M_hi hφO_inj _).symm.trans h2).trans
      (formalQSeriesFracOfLe_comm_mapFrac hM_le hφO_inj _))
  have hfrac_eq : algebraMap Q_hi FQ_hi (chartQExpℂ D φ b_num).1.1 /
        algebraMap Q_hi FQ_hi (chartQExpℂ D φ b_den).1.1 =
      algebraMap Q_hi FQ_hi (formalQSeriesOfLe hM_le ℂ numS) /
        algebraMap Q_hi FQ_hi (formalQSeriesOfLe hM_le ℂ denS) := by
    rw [hq_unr s_num, hq_unr s_den, ← map_div₀ (formalQSeriesFracOfLe hM_le ℂ),
      ← map_div₀ (mapFracFormalQSeriesRing M_big hφO_inj), ← map_div₀ qExpO]
    have hz_eq : (Y.germToFunctionField D.W).hom s_num / (Y.germToFunctionField D.W).hom s_den = z_unr := by
      change algebraMap _ _ s_num / algebraMap _ _ s_den = z_unr; exact hsd
    rw [hz_eq, hcomp_z, map_div₀, formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]
  have hb_den_qne : (chartQExpℂ D φ b_den).1.1 ≠ 0 := fun h0 ↦ hb_den_ne (by
    apply chartQExpℂ_injective D φ D.genericChartHom_injective
    rw [map_zero]; exact Subtype.ext (Subtype.ext h0))
  have hden1 : algebraMap Q_hi FQ_hi (chartQExpℂ D φ b_den).1.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Q_hi FQ_hi)).mpr hb_den_qne
  have hden2 : algebraMap Q_hi FQ_hi (formalQSeriesOfLe hM_le ℂ denS) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Q_hi FQ_hi)).mpr fun h0 ↦
      hdenS_ne (formalQSeriesOfLe_inj hM_le ℂ (h0.trans (map_zero _).symm))
  rw [div_eq_div_iff hden1 hden2] at hfrac_eq
  exact IsFractionRing.injective Q_hi FQ_hi (by
    rw [map_mul, map_mul]; exact hfrac_eq.trans (mul_comm _ _))

theorem abGen_exists_b_num_den (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    {M_core : (Ideal (𝓞 F))⁰}
    (mf : OrbitK1ModFormData U 𝔫 (orbitBaseClass 𝔫 o)
      (yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr).qd.ch (yOrbUnrStdCuspParams U 𝔫 o j)
      M_core (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
    (φ : FractionRing U.S.OUnr →+* ℂ) (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO)
    (fg : OrbitΩ U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) →
      OrbitT U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
    letI : Algebra U.S.OUnr ℂ := (complexOUnrHom U φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    let hM_le : ((yOrbUnrStdCuspParams U 𝔫 o j).M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi :=
      (yOrbUnrChartRefine U 𝔫 o j).hM₁_le
    ∃ b_num b_den : ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W),
      b_den ≠ 0 ∧
      (chartQExpℂ D φ b_num).1.1 * formalQSeriesOfLe hM_le ℂ (mf.denS (.ab j fg)) =
        (chartQExpℂ D φ b_den).1.1 * formalQSeriesOfLe hM_le ℂ (mf.numS (.ab j fg)) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let c₀ := orbitBaseClass 𝔫 o
  let ref := yOrbUnrChartRefine U 𝔫 o j; let cp := yOrbUnrStdCuspParams U 𝔫 o j
  let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
  let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
  let φO := complexOUnrHom U φ; have hφO_inj := complexOUnrHom_injective U φ
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let ιℂ := bigCycToComplex U.G 𝔫 cp.D cp.hD_div
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ := isIntegral_orbitBaseScheme U.G 𝔫 c₀
  let _ := isIntegral_orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)
  let _ := isIntegral_yOrbμ U.G 𝔫 c₀; let _ := isIntegral_yOrbUnr U 𝔫 o
  have _ := isDominant_yOrbToBaseμ U.G 𝔫 c₀
  have _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  let _ := kGlobAlgOrbitK1 U.G 𝔫 c₀ (muLine P 𝔫); let _ := kGlobAlgOrbitEcyc U.G 𝔫
  let _ : Algebra (orbitBaseScheme U.G 𝔫 c₀).functionField (OrbitTwistedField U.G 𝔫 c₀) :=
    (kZToTwistedField U.G 𝔫 c₀).toAlgebra
  let _ : Algebra (orbitBaseScheme U.G 𝔫 c₀).functionField (yOrbμ U.G 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (yOrbToBaseμ U.G 𝔫 c₀)).hom.toAlgebra
  let _ : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let _ : Nonempty td.qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point td.qd.ch.τ₀).left specCPt, td.qd.ch.hW_K1_pt trivial⟩⟩
  let g_ab := (orbitK1Scheme U.G 𝔫 c₀ (muLine P 𝔫)).germToFunctionField td.qd.ch.W_K1
    (td.qd.ch.π_K1 (MvPolynomial.X (.ab j fg)))
  let z_comp : OrbitCompositumRing U.G 𝔫 c₀ := g_ab ⊗ₜ[U.G.KGlob] (1 : OrbitEcyc U.G 𝔫)
  have hinv_tw : ∀ σ : OrbitEcyc U.G 𝔫 ≃ₐ[U.G.KGlob] OrbitEcyc U.G 𝔫,
      orbitDiagGalAct U.G 𝔫 c₀ σ z_comp = z_comp := fun σ ↦ by
    change Algebra.TensorProduct.congr (orbitK1ScaleAut U.G 𝔫 c₀ (orbitCycChar U.G 𝔫 σ)) σ
        (g_ab ⊗ₜ[U.G.KGlob] (1 : OrbitEcyc U.G 𝔫)) = _
    rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    change orbitK1ScaleAut U.G 𝔫 c₀ (orbitCycChar U.G 𝔫 σ) g_ab ⊗ₜ[U.G.KGlob] 1 = _
    dsimp only [g_ab]
    rw [germ_ab_scale_invariant U 𝔫 c₀ td.qd j fg (orbitCycChar U.G 𝔫 σ)]
  let z_tw : OrbitTwistedField U.G 𝔫 c₀ := ⟨⟨z_comp, hinv_tw⟩⟩
  let z_unr : (yOrbUnr U 𝔫 o).functionField :=
    (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
      ((yOrbμFunctionFieldEquiv U.G 𝔫 c₀).symm z_tw)
  have hcomp_z : mapFracFormalQSeriesRing cp.M_big hφO_inj (yOrbUnrQExpO U 𝔫 o td z_unr) =
      algebraMap (FormalQSeries F cp.M_big ℂ) _ (mf.numS (.ab j fg)) /
        algebraMap (FormalQSeries F cp.M_big ℂ) _ (mf.denS (.ab j fg)) := by
    have h1 : yOrbUnrQExpO U 𝔫 o td z_unr =
        mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective (td.qExpO z_tw) :=
      (yOrbUnrQExpO_toGlobal U 𝔫 o td _).trans
        (congrArg (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective)
          (congrArg td.qExpO ((yOrbμFunctionFieldEquiv U.G 𝔫 c₀).apply_symm_apply z_tw)))
    rw [h1]
    have hcomp_ring : (mapFracFormalQSeriesRing (F := F) cp.M_big hφO_inj).comp
          (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective) =
        (mapFracFormalQSeries cp.M_big ιℂ.injective).comp
          (mapFracFormalQSeriesRing cp.M_big (show Function.Injective (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div) from
            (kGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective U.G.OGlob U.G.KGlob))) := by
      refine IsFractionRing.ringHom_ext (A := FormalQSeries F cp.M_big U.G.OGlob) fun s ↦ ?_
      simp only [RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeries_algebraMap]
      congr 1; apply FormalQSeries.ext; funext ν
      change φO (U.S.toUnr (s.coeff ν)) = ιℂ (oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div (s.coeff ν))
      dsimp only [ιℂ]
      exact (RingHom.congr_fun hφ (s.coeff ν)).trans
        (RingHom.congr_fun (bigCycToComplex_comp_oGlobToBigCyc U.G 𝔫 cp.D cp.hD_div).symm (s.coeff ν))
    have h2 := RingHom.congr_fun hcomp_ring (td.qExpO z_tw)
    dsimp only [RingHom.comp_apply] at h2
    rw [h2, yOrbUnrStdTwistedQExp_comp_spec U 𝔫 o j hpr z_tw]
    change mapFracFormalQSeries cp.M_big ιℂ.injective (orbitCompQExpPub td.qd z_comp) = _
    rw [orbitCompQExpPub_tmul, map_mul, map_one (orbitEcycToBigCyc U.G 𝔫 cp.D cp.hD_div),
      (FormalQSeries.constHom (F := F) (M := cp.M_big) (R := CyclotomicField cp.D ℚ)).map_one,
      (algebraMap (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) _).map_one,
      map_one, mul_one]
    dsimp only [g_ab]
    exact qExp_gen_eq_modFormFrac U 𝔫 c₀
      (inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ j.1 j.2)) td.qd mf (.ab j fg)
  exact abGen_b_num_den_of_qExp_eq_aux D φ ref.hM₁_le (yOrbUnrQExpO U 𝔫 o td)
    (canonCuspChart_yOrbUnr_comp_φ_spec U hg 𝔫 o j hpr) z_unr
    (mf.numS (.ab j fg)) (mf.denS (.ab j fg)) (mf.hdenS_ne (.ab j fg)) hcomp_z

end AbGen

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
