module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticInstantiations
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameKoecherHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# Cleared-Denominator Complex Evaluation on `yOrbUnr` (`OrbitCompEval`)

Defines `yOrbUnrComplexPt U 𝔫 o φO hφO τ : Spec (.of ℂ) ⟶ yOrbUnr U 𝔫 o` and proves
`yOrbUnr_open_cleared_denom`: for any `g ∈ GL2Plus F`, `td : OrbitTwistedQExpData`, `φO` extending
`U.G.ιO`, nonempty affine open `U_Z ⊆ orbitBaseScheme`, and section `f ∈ Γ(yOrbUnr U 𝔫 o, W)` on a
nonempty open `W`, `mapFrac φO (yOrbUnrQExpO td (germ f)) = N / D` with `D ≠ 0` and convergent
`q`-series `N, D` satisfying `fD τ * ofSection f (yOrbUnrComplexPt (g • τ)) = fN τ` whenever
`g • τ` lands in `W_K1`, `U_Z`, and `W`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits NumberField
  NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section OrbitEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Complex point `Spec ℂ ⟶ yOrbUnr U 𝔫 o` lifting `yOrbComplexPt` along `φO`. -/
def yOrbUnrComplexPt (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ yOrbUnr U 𝔫 o :=
  pullback.lift (yOrbComplexPt U.G 𝔫 (orbitBaseClass 𝔫 o) τ) (Spec.map (CommRingCat.ofHom φO))
    (by
      rw [yOrbComplexPt_base]
      change Spec.map (CommRingCat.ofHom U.G.ιO) =
        Spec.map (CommRingCat.ofHom φO) ≫ Spec.map (CommRingCat.ofHom U.S.toUnr)
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφO])

lemma yOrbUnrComplexPt_toGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (τ : HilbertHalfSpace F) :
    yOrbUnrComplexPt U 𝔫 o φO hφO τ ≫ yOrbUnrToGlobal U 𝔫 o =
      yOrbComplexPt U.G 𝔫 (orbitBaseClass 𝔫 o) τ :=
  pullback.lift_fst _ _ _

lemma yOrbUnrComplexPt_base (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (τ : HilbertHalfSpace F) :
    yOrbUnrComplexPt U 𝔫 o φO hφO τ ≫ yOrbUnrBase U 𝔫 o = Spec.map (CommRingCat.ofHom φO) :=
  pullback.lift_snd _ _ _

lemma yOrbμFunctionFieldEquiv_eq_yOrbFuncFieldToL (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    letI : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
    ∀ x : (yOrbμ M 𝔫 c₀).functionField,
      yOrbμFunctionFieldEquiv M 𝔫 c₀ x = (yOrbFuncFieldToL M 𝔫 c₀).hom x := by
  let _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  let _ : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  have _ : IsAffineHom (yOrbSrcμ M 𝔫 c₀) := isAffineHom_yOrbSrcμ M 𝔫 c₀
  have hhom : normFunctionFieldHom (orbitBaseScheme M 𝔫 c₀) (OrbitTwistedField M 𝔫 c₀) =
      yOrbFuncFieldToL M 𝔫 c₀ := by
    apply Spec.map_injective
    apply (cancel_mono ((yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀)))).mp
    exact (specMap_normFunctionFieldHom_comp_fromSpecStalk
      (orbitBaseScheme M 𝔫 c₀) (OrbitTwistedField M 𝔫 c₀)).trans
      (specMap_yOrbFuncFieldToL M 𝔫 c₀).symm
  intro x
  exact ConcreteCategory.congr_hom hhom x

lemma orbitCompQExp_cleared_denom (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g : GL (Fin 2) F}
    {cp : OrbitCuspParams M 𝔫 c₀ g} (qd : OrbitK1QExpData M 𝔫 c₀ cp)
    (x : OrbitCompositumRing M 𝔫 c₀) :
    letI : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
    letI : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    let ιℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
    ∃ (d : Γ(orbitK1μ M 𝔫 c₀, qd.ch.W_K1)) (_hd : d ≠ 0)
      (N D : FormalQSeries F cp.M_big ℂ) (_hD : D ≠ 0) (fN fD : HilbertHalfSpace F → ℂ),
      IsConvergentQSeries N fN ∧ IsConvergentQSeries D fD ∧
      mapFracFormalQSeriesRing cp.M_big ιℂ.injective (orbitCompQExp qd x) =
        algebraMap _ _ N / algebraMap _ _ D ∧
      ∀ (τ : HilbertHalfSpace F) (hτW : LandsIn (orbitK1Pt M 𝔫 c₀ (g • τ)) qd.ch.W_K1)
        (_hd_ne : PointFn.ofSection d (.of ℂ) (orbitK1Pt M 𝔫 c₀ (g • τ)) ≠ 0),
        letI : IsDomain M.OGlob := M.isDomain_OGlob
        letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
        letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ qd.ch.W_K1 (g • τ) hτW) :=
          orbitK1LocKGlobAlg M 𝔫 c₀ qd.ch.W_K1 (g • τ) hτW
        letI : Nonempty qd.ch.W_K1 := ⟨⟨orbitK1Pt M 𝔫 c₀ qd.ch.τ₀ (closedPoint ℂ), qd.ch.hW_K1_pt trivial⟩⟩
        ∃ xA : OrbitK1LocRing M 𝔫 c₀ qd.ch.W_K1 (g • τ) hτW ⊗[M.KGlob] OrbitEcyc M 𝔫,
          orbitK1LocTensorIncl M 𝔫 c₀ qd.ch.W_K1 qd.ch.hW_K1_aff (g • τ) hτW xA = x ∧
          fD τ * orbitK1LocTensorEval M 𝔫 c₀ qd.ch.W_K1 (g • τ) hτW xA = fN τ := by
  let _ : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let _ : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let _ : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  let _ : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let W := qd.ch.W_K1
  let _ : Nonempty W := ⟨⟨orbitK1Pt M 𝔫 c₀ qd.ch.τ₀ (closedPoint ℂ), qd.ch.hW_K1_pt trivial⟩⟩
  have _ : IsFractionRing Γ(orbitK1μ M 𝔫 c₀, W) (orbitK1μ M 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ W qd.ch.hW_K1_aff
  let ιℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
  have hneK (q : FormalQSeries F cp.M_big ℂ) (hq : q ≠ 0) :
      algebraMap (FormalQSeries F cp.M_big ℂ) (FractionRing (FormalQSeries F cp.M_big ℂ)) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
  induction x using TensorProduct.inductionOn with
  | tmul a e₀ =>
    obtain ⟨⟨c_s, d_s⟩, hd_s⟩ := IsLocalization.surj (nonZeroDivisors Γ(orbitK1μ M 𝔫 c₀, W)) a
    have hd_ne0 : d_s.1 ≠ 0 := nonZeroDivisors.ne_zero d_s.2
    have hd_germ_ne : ((orbitK1μ M 𝔫 c₀).germToFunctionField W).hom d_s.1 ≠ 0 :=
      (IsLocalization.map_units _ d_s).ne_zero
    have ha_div : a = ((orbitK1μ M 𝔫 c₀).germToFunctionField W).hom c_s /
        ((orbitK1μ M 𝔫 c₀).germToFunctionField W).hom d_s.1 :=
      eq_div_of_mul_eq hd_germ_ne hd_s
    obtain ⟨Nc, Dc, hDc, -, -, hqc, fNc, fDc, hcNc, hcDc, hevc⟩ := qd.hqExp_eval_W c_s
    obtain ⟨Nd, Dd, hDd, -, -, hqd, fNd, fDd, hcNd, hcDd, hevd⟩ := qd.hqExp_eval_W d_s.1
    have hNd : Nd ≠ 0 := fun h0 ↦ hd_germ_ne (qd.qExp.injective (by
      rw [hqd, h0, map_zero, zero_div, map_zero]))
    let NcC := TateCuspData.mapFormalQSeries ιℂ Nc
    let DcC := TateCuspData.mapFormalQSeries ιℂ Dc
    let NdC := TateCuspData.mapFormalQSeries ιℂ Nd
    let DdC := TateCuspData.mapFormalQSeries ιℂ Dd
    have hDcC : DcC ≠ 0 := (map_ne_zero_iff _ (mapFormalQSeries_injective ιℂ.injective)).mpr hDc
    have hNdC : NdC ≠ 0 := (map_ne_zero_iff _ (mapFormalQSeries_injective ιℂ.injective)).mpr hNd
    have hDdC : DdC ≠ 0 := (map_ne_zero_iff _ (mapFormalQSeries_injective ιℂ.injective)).mpr hDd
    let ec : ℂ := orbitEcycToComplex M 𝔫 e₀
    have hec : ιℂ (orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div e₀) = ec :=
      RingHom.congr_fun (bigCycToComplex_comp_orbitEcycToBigCyc M 𝔫 cp.D cp.hD_div) e₀
    refine ⟨d_s.1, hd_ne0, NcC * DdC * FormalQSeries.constHom ec, DcC * NdC,
      mul_ne_zero hDcC hNdC, fun τ ↦ fNc τ * fDd τ * ec, fun τ ↦ fDc τ * fNd τ,
      hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hcNc hcDd) (isConvergentQSeries_constHom ec),
      hasSum_formalQSeries_mul hcDc hcNd, ?_, fun τ hτW hd_ne ↦ ?_⟩
    · rw [orbitCompQExp_tmul, map_mul, ha_div, map_div₀, map_div₀, hqc, hqd, map_div₀, map_div₀,
        mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap,
        mapFracFormalQSeriesRing_algebraMap, mapFracFormalQSeriesRing_algebraMap,
        mapFracFormalQSeriesRing_algebraMap, mapFormalQSeries_constHom_eq, hec,
        map_mul, map_mul, map_mul]
      have hdiv_id : ∀ {K : Type} [Field K] {nc dc nd dd c : K},
          dc ≠ 0 → nd ≠ 0 → dd ≠ 0 → (nc / dc) / (nd / dd) * c = (nc * dd * c) / (dc * nd) := by
        intro K _ nc dc nd dd c hdc hnd hdd; field_simp
      exact hdiv_id (hneK _ hDcC) (hneK _ hNdC) (hneK _ hDdC)
    · let _ : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ W (g • τ) hτW) :=
        orbitK1LocKGlobAlg M 𝔫 c₀ W (g • τ) hτW
      let d_sub : orbitK1NonzeroSubmonoid M 𝔫 c₀ W (g • τ) hτW := ⟨d_s.1, hd_ne⟩
      refine ⟨IsLocalization.mk' (OrbitK1LocRing M 𝔫 c₀ W (g • τ) hτW) c_s d_sub ⊗ₜ[M.KGlob] e₀,
        ?_, ?_⟩
      · rw [orbitK1LocTensorIncl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; congr 1
        refine mul_right_cancel₀ hd_germ_ne ?_
        conv_lhs =>
          rw [← orbitK1LocToFuncField_algebraMap M 𝔫 c₀ W qd.ch.hW_K1_aff (g • τ) hτW d_s.1,
            ← map_mul, IsLocalization.mk'_spec, orbitK1LocToFuncField_algebraMap]
        exact hd_s.symm
      · rw [orbitK1LocTensorEval, Algebra.TensorProduct.lift_tmul]
        have hmk : orbitK1LocEval M 𝔫 c₀ W (g • τ) hτW
            (IsLocalization.mk' (OrbitK1LocRing M 𝔫 c₀ W (g • τ) hτW) c_s d_sub) *
            PointFn.ofSection d_s.1 (.of ℂ) (orbitK1Pt M 𝔫 c₀ (g • τ)) =
            PointFn.ofSection c_s (.of ℂ) (orbitK1Pt M 𝔫 c₀ (g • τ)) := by
          rw [← orbitK1LocEval_algebraMap M 𝔫 c₀ W (g • τ) hτW d_s.1, ← map_mul,
            IsLocalization.mk'_spec, orbitK1LocEval_algebraMap]
        change (fDc τ * fNd τ) * (orbitK1LocEval M 𝔫 c₀ W (g • τ) hτW _ * ec) = fNc τ * fDd τ * ec
        rw [(hevc τ hτW).2, (hevd τ hτW).2]
        linear_combination fDc τ * fDd τ * ec * hmk
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁, N₁, D₁, hD₁, fN₁, fD₁, hcN₁, hcD₁, hq₁, hev₁⟩ := ih₁
    obtain ⟨d₂, hd₂, N₂, D₂, hD₂, fN₂, fD₂, hcN₂, hcD₂, hq₂, hev₂⟩ := ih₂
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, N₁ * D₂ + N₂ * D₁, D₁ * D₂, mul_ne_zero hD₁ hD₂,
      fun τ ↦ fN₁ τ * fD₂ τ + fN₂ τ * fD₁ τ, fun τ ↦ fD₁ τ * fD₂ τ,
      (hasSum_formalQSeries_mul hcN₁ hcD₂).add (hasSum_formalQSeries_mul hcN₂ hcD₁),
      hasSum_formalQSeries_mul hcD₁ hcD₂, ?_, fun τ hτW hd_ne ↦ ?_⟩
    · rw [RingHom.map_add, RingHom.map_add, hq₁, hq₂,
        div_add_div _ _ (hneK _ hD₁) (hneK _ hD₂),
        ← map_mul, ← map_mul, ← map_add, ← map_mul, mul_comm D₁ N₂]
    · have hmul : PointFn.ofSection (d₁ * d₂) (.of ℂ) (orbitK1Pt M 𝔫 c₀ (g • τ)) =
          PointFn.ofSection d₁ (.of ℂ) (orbitK1Pt M 𝔫 c₀ (g • τ)) *
            PointFn.ofSection d₂ (.of ℂ) (orbitK1Pt M 𝔫 c₀ (g • τ)) := by
        rw [ofSection_eq hτW, map_mul, ← ofSection_eq hτW, ← ofSection_eq hτW]
      rw [hmul] at hd_ne
      obtain ⟨xA₁, hi₁, hv₁⟩ := hev₁ τ hτW (left_ne_zero_of_mul hd_ne)
      obtain ⟨xA₂, hi₂, hv₂⟩ := hev₂ τ hτW (right_ne_zero_of_mul hd_ne)
      refine ⟨xA₁ + xA₂, by rw [map_add, hi₁, hi₂], ?_⟩
      rw [map_add, mul_add]
      linear_combination fD₂ τ * hv₁ + fD₁ τ * hv₂

lemma mapFrac_congr {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {f₁ f₂ : R →+* S}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (h : f₁ = f₂)
    (x : letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
         FractionRing (FormalQSeries F M R)) :
    letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M S) := isDomain_formalQSeries
    mapFracFormalQSeriesRing M hf₁ x = mapFracFormalQSeriesRing M hf₂ x := by
  subst h; rfl

lemma continuousOn_comp_mobius {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {q : FormalQSeries F M ℂ} {fq : HilbertHalfSpace F → ℂ} (hc : IsConvergentQSeries q fq)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    ContinuousOn (fun z : InfinitePlace F → ℂ ↦
      fq (γ • fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) := by
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hdiff := (differentiableOn_of_isConvergentQSeries hc).continuousOn
  have hmob : ContinuousOn mob (halfSpaceSet F) := fun z hz ↦
    (analyticAt_gl2Plus_mobius hγ hz).continuousAt.continuousWithinAt
  have hmaps : Set.MapsTo mob (halfSpaceSet F) (halfSpaceSet F) := fun z _ w ↦
    ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
  refine (hdiff.comp hmob hmaps).congr fun z _ ↦ ?_
  dsimp only [Function.comp_def]
  congr 1; funext w
  exact (UpperHalfPlane.ofComplex_apply_of_im_pos
    ((γ • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos).symm

/-- Cleared-denominator evaluation predicate on a section `a` of `yOrbUnr U 𝔫 o` over a nonempty
open `W`. -/
def YOrbUnrClearedDenomPred (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) {g : GL (Fin 2) F} {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (U_Z : (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)).Opens)
    (W : (yOrbUnr U 𝔫 o).Opens) [Nonempty W] (a : Γ(yOrbUnr U 𝔫 o, W)) : Prop :=
  letI := isIntegral_yOrbUnr U 𝔫 o
  letI : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
  letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  ∃ N D : FormalQSeries F cp.M_big ℂ, D ≠ 0 ∧
    mapFracFormalQSeriesRing cp.M_big (oUnr_hom_injective U φO)
      (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W).hom a)) =
      algebraMap _ _ N / algebraMap _ _ D ∧
    ∃ fN fD : HilbertHalfSpace F → ℂ,
      IsConvergentQSeries N fN ∧ IsConvergentQSeries D fD ∧
      ∀ τ : HilbertHalfSpace F,
        LandsIn (orbitK1Pt U.G 𝔫 (orbitBaseClass 𝔫 o) (g • τ)) td.qd.ch.W_K1 →
        LandsIn (orbitBasePt U.G 𝔫 (orbitBaseClass 𝔫 o) (g • τ)) U_Z →
        LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) W →
        fD τ * PointFn.ofSection a (.of ℂ) (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ)) = fN τ


end OrbitEval

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
