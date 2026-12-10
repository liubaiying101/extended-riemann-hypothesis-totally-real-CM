module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.C0CanonChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartPointFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinSurj
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinUnrQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CanonTameC0Compat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.NormUnrFFExt
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinFibreUnr
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0QExpC0
import Mathlib.Tactic.HaveI

/-!
# Function-Field `q`-Expansion Compatibility Between `Z0JNormUnr` and `C0NormUnr` (`Z0C0FFCompat`)

`z0UnrQExpO_comp_c0`: the integral `O_unr`-valued `q`-expansion `z0UnrQExpO U 𝔫 q ch` on
`Z0JNormUnr U 𝔫 ch` agrees, after pulling back along `z0NormUnrToC0NormUnr U 𝔫 ch` and embedding
into a common upper lattice `M_hi`, with `chartFuncFieldQExp (c0CanonChart U hg ch.c_q)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0C0FFCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **(T6)** Function-field `q`-expansion compatibility between `z0UnrQExpO` on `Z0JNormUnr` and
`chartFuncFieldQExp (c0CanonChart U hg ch.c_q)` on `C0NormUnr`. -/
theorem z0UnrQExpO_comp_c0 (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q)
    (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
    letI : IrreducibleSpace (Z0JNormUnr U 𝔫 ch) :=
      @irreducibleSpace_of_isIntegral _ (isIntegral_Z0JNormUnr U 𝔫 ch)
    letI : AlgebraicGeometry.IsIntegral (C0NormUnr U ch.c_q) := isIntegral_C0NormUnr U ch.c_q
    letI : IrreducibleSpace (C0NormUnr U ch.c_q) :=
      @irreducibleSpace_of_isIntegral _ (isIntegral_C0NormUnr U ch.c_q)
    letI : IsLocallyNoetherian (C0NormUnr U ch.c_q) := isLocallyNoetherian_C0NormUnr U ch.c_q
    letI : IsDominant (z0NormUnrToC0NormUnr U 𝔫 ch) := isDominant_z0NormUnrToC0NormUnr U 𝔫 ch
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_hi U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (c0CanonChart U hg ch.c_q).T := isDomain_formalRingQ0Lat
    ∀ (hM₀ : ((c0CanonChart U hg ch.c_q).M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
      (hMa : (z0AmbLat ch : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
      (w : (C0NormUnr U ch.c_q).functionField),
      formalQSeriesFracOfLe hMa U.S.OUnr
          (z0UnrQExpO U 𝔫 q ch ((dominantFunctionFieldMap (z0NormUnrToC0NormUnr U 𝔫 ch)).hom w)) =
        chartFracMap (chartToFQS (c0CanonChart U hg ch.c_q) M_hi hM₀)
          (chartToFQS_injective (c0CanonChart U hg ch.c_q) M_hi hM₀)
          (chartFuncFieldQExp (c0CanonChart U hg ch.c_q) w) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : AlgebraicGeometry.IsIntegral (U.G.C0_aug ch.c_q).scheme.left := isIntegral_C0aug U.G ch.c_q
  let _ : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
    isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  let _ : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
  let _ : IrreducibleSpace (Z0JNormUnr U 𝔫 ch) :=
    @irreducibleSpace_of_isIntegral _ (isIntegral_Z0JNormUnr U 𝔫 ch)
  let _ : AlgebraicGeometry.IsIntegral (C0NormUnr U ch.c_q) := isIntegral_C0NormUnr U ch.c_q
  let _ : IrreducibleSpace (C0NormUnr U ch.c_q) :=
    @irreducibleSpace_of_isIntegral _ (isIntegral_C0NormUnr U ch.c_q)
  let _ : AlgebraicGeometry.IsIntegral (Y_tame_unr U ch.c_q) := isIntegral_Y_tame_unr U ch.c_q
  let _ : IrreducibleSpace (Y_tame_unr U ch.c_q) :=
    @irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U ch.c_q)
  let _ : AlgebraicGeometry.IsIntegral (U.G.Y ch.c_q) := isIntegral_Y_glob U.G ch.c_q
  have _ : IsLocallyNoetherian (C0NormUnr U ch.c_q) := isLocallyNoetherian_C0NormUnr U ch.c_q
  have _ : IsLocallyNoetherian (Y_tame_unr U ch.c_q) := isLocallyNoetherian_Y_tame_unr U ch.c_q
  have _ : IsDominant (z0NormUnrToC0NormUnr U 𝔫 ch) := isDominant_z0NormUnrToC0NormUnr U 𝔫 ch
  have _ : IsDominant (tameUnrToC0NormUnr U ch.c_q) :=
    ⟨(surjective_tameUnrToC0NormUnr U ch.c_q).denseRange⟩
  have _ : IsDominant (prY_tame_unr U ch.c_q) := isDominant_prY_tame_unr U ch.c_q
  have _ : IsDominant (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left :=
    isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have _ : IsDominant (rmMinCompactAugToNull (U.G.X ch.c_q) (U.G.C_aug ch.c_q)) :=
    (rmAugMinCompactData (U.G.X ch.c_q) (U.G.C_aug ch.c_q)).isDominant_toLo
  have _ : IsDominant (z0NormToC0Norm U 𝔫 ch) := isDominant_z0NormToC0Norm U 𝔫 ch
  have _ : IsDominant (tameToC0Norm U.G ch.c_q) := ⟨(surjective_tameToC0Norm U.G ch.c_q).denseRange⟩
  have _ : IsDominant (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom) :=
    isDominant_pullbackFst_gUnr U _
  have _ : IsDominant (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) :=
    isDominant_pullbackFst_gUnr U _
  have _ : IsDominant (pullback.fst (U.G.sY ch.c_q) (gUnr U)) :=
    isDominant_prY_tame_unr U ch.c_q
  have _ : IsDominant (selfNormTo (U.G.C0_aug ch.c_q).scheme.left) := inferInstance
  have _ : IsDominant (selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left) := inferInstance
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (c0CanonChart U hg ch.c_q).T := isDomain_formalRingQ0Lat
  let _ : IsDomain (RMLevelTorsionQ0LatRing (P.t ch.c_q) (U.G.he ch.c_q) odd_one
      (U.G.hr ch.c_q) (U.G.i ch.c_q) U.S.OUnr) := isDomain_formalRingQ0Lat
  intro hM₀ hMa
  have hgenV₂ : genericPoint (U.G.C0_aug ch.c_q).scheme.left ∈
      (rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0) :=
    let _ : Nonempty ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0)) :=
      v2_nonempty_rmAugC0Bundle U.G ch.c_q
    TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _
  refine RingHom.congr_fun <| normUnr_functionField_ext U (U.G.C0_aug ch.c_q).scheme.hom
    (V := (rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0))
    (show IsAffineOpen ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0)) from
      (mkZ0QExpSetup U 𝔫 q ch).hV₂_aff)
    hgenV₂
    ((formalQSeriesFracOfLe hMa U.S.OUnr).comp
      ((z0UnrQExpO U 𝔫 q ch).comp (dominantFunctionFieldMap (z0NormUnrToC0NormUnr U 𝔫 ch)).hom))
    ((chartFracMap (chartToFQS (c0CanonChart U hg ch.c_q) M_hi hM₀)
        (chartToFQS_injective (c0CanonChart U hg ch.c_q) M_hi hM₀)).comp
      (chartFuncFieldQExp (c0CanonChart U hg ch.c_q)))
    (fun t ↦ ?_) (fun r ↦ ?_)
  · have hcongr : ∀ {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
        [AlgebraicGeometry.IsIntegral Y] {f g : X ⟶ Y} [IsDominant f] [IsDominant g], f = g →
        dominantFunctionFieldMap f = dominantFunctionFieldMap g := by rintro _ _ _ _ f _ _ _ rfl; rfl
    have hpbL : z0NormUnrToC0NormUnr U 𝔫 ch ≫ normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom =
        normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom ≫ z0NormToC0Norm U 𝔫 ch :=
      (isPullback_z0NormUnrToC0NormUnr U 𝔫 ch).w.symm
    have hsnL : z0NormToC0Norm U 𝔫 ch ≫ selfNormTo (U.G.C0_aug ch.c_q).scheme.left =
        selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left ≫
          (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left := by
      rw [z0NormToC0Norm, selfNormMap_selfNormTo]
    have hpbR : tameUnrToC0NormUnr U ch.c_q ≫ normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom =
        prY_tame_unr U ch.c_q ≫ tameToC0Norm U.G ch.c_q :=
      (isPullback_tameUnrToC0NormUnr U ch.c_q).w.symm
    have hsnR : tameToC0Norm U.G ch.c_q ≫ selfNormTo (U.G.C0_aug ch.c_q).scheme.left =
        rmMinCompactAugToNull (U.G.X ch.c_q) (U.G.C_aug ch.c_q) :=
      tameToC0Norm_selfNormTo U.G ch.c_q
    have hdomL₁ : ∀ x,
        (dominantFunctionFieldMap (z0NormUnrToC0NormUnr U 𝔫 ch)).hom
          ((dominantFunctionFieldMap (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom)).hom x) =
        (dominantFunctionFieldMap (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)).hom
          ((dominantFunctionFieldMap (z0NormToC0Norm U 𝔫 ch)).hom x) := fun x ↦ by
      have h := hcongr hpbL
      rw [dominantFunctionFieldMap_comp, dominantFunctionFieldMap_comp] at h
      simpa only [CommRingCat.comp_apply] using ConcreteCategory.congr_hom h x
    have hdomL₂ : ∀ y,
        (dominantFunctionFieldMap (z0NormToC0Norm U 𝔫 ch)).hom
          ((dominantFunctionFieldMap (selfNormTo (U.G.C0_aug ch.c_q).scheme.left)).hom y) =
        (dominantFunctionFieldMap (selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left)).hom
          ((dominantFunctionFieldMap (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left).hom y) := fun y ↦ by
      have h := hcongr hsnL
      rw [dominantFunctionFieldMap_comp, dominantFunctionFieldMap_comp] at h
      simpa only [CommRingCat.comp_apply] using ConcreteCategory.congr_hom h y
    have hdomR₁ : ∀ x,
        (dominantFunctionFieldMap (tameUnrToC0NormUnr U ch.c_q)).hom
          ((dominantFunctionFieldMap (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom)).hom x) =
        (dominantFunctionFieldMap (prY_tame_unr U ch.c_q)).hom
          ((dominantFunctionFieldMap (tameToC0Norm U.G ch.c_q)).hom x) := fun x ↦ by
      have h := hcongr hpbR
      rw [dominantFunctionFieldMap_comp, dominantFunctionFieldMap_comp] at h
      simpa only [CommRingCat.comp_apply] using ConcreteCategory.congr_hom h x
    have hdomR₂ : ∀ y,
        (dominantFunctionFieldMap (tameToC0Norm U.G ch.c_q)).hom
          ((dominantFunctionFieldMap (selfNormTo (U.G.C0_aug ch.c_q).scheme.left)).hom y) =
        (dominantFunctionFieldMap (rmMinCompactAugToNull (U.G.X ch.c_q) (U.G.C_aug ch.c_q))).hom y :=
      fun y ↦ by
      have h := hcongr hsnR
      rw [dominantFunctionFieldMap_comp] at h
      simpa only [CommRingCat.comp_apply] using ConcreteCategory.congr_hom h y
    have _ : Nonempty ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0)) :=
      v2_nonempty_rmAugC0Bundle U.G ch.c_q
    have _ : Nonempty (mkZ0QExpSetup U 𝔫 q ch).V₂ := (mkZ0QExpSetup U 𝔫 q ch).hV₂_ne
    have hz0 := z0Join_qExpO_joinToC0 U 𝔫 q ch t
    change z0Join_qExpO U 𝔫 q ch ((dominantFunctionFieldMap (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left).hom
        (((U.G.C0_aug ch.c_q).scheme.left.germToFunctionField
          ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0))).hom t)) =
      algebraMap (FormalQSeries F (z0AmbLat ch) U.G.OGlob) _
        (formalQSeriesOfLe (z0_hM₂ ch) U.G.OGlob
          (rmAugNullChartToFormalRingQ0 U.G.hιO (mkZ0QExpSetup U 𝔫 q ch).ζ_T
            (mkZ0QExpSetup U 𝔫 q ch).hζ_T (U.G.C0_aug ch.c_q) t).1) at hz0
    dsimp only [RingHom.comp_apply]
    rw [hdomL₁, hdomL₂, z0UnrQExpO_toZ0, hz0,
      mapFracFormalQSeriesRing_algebraMap, formalQSeriesFracOfLe_algebraMap]
    have hchartR :
        chartFuncFieldQExp (c0CanonChart U hg ch.c_q)
          ((dominantFunctionFieldMap (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom)).hom
            ((dominantFunctionFieldMap (selfNormTo (U.G.C0_aug ch.c_q).scheme.left)).hom
              (((U.G.C0_aug ch.c_q).scheme.left.germToFunctionField
                ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0))).hom t))) =
        chartFuncFieldQExp (canonYTameUnrChart U hg ch.c_q)
          ((dominantFunctionFieldMap (tameUnrToC0NormUnr U ch.c_q)).hom
            ((dominantFunctionFieldMap (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom)).hom
              ((dominantFunctionFieldMap (selfNormTo (U.G.C0_aug ch.c_q).scheme.left)).hom
                (((U.G.C0_aug ch.c_q).scheme.left.germToFunctionField
                  ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0))).hom t)))) :=
      chartFuncFieldQExp_c0ChartOf U ch.c_q (canonYTameUnrChart U hg ch.c_q)
        (ringKrullDim_stalk_le_canonYTameUnrChart U hg ch.c_q) _
    rw [hchartR, hdomR₁, hdomR₂]
    let xT : (c0CanonChart U hg ch.c_q).T :=
      rmAugToTorsionQ0Lat (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q) (U.G.i ch.c_q)
        U.S.OUnr
        (formalRingQ0Map (rmAugQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q))
          (rmAugCuspUnitSubgroup (P.t ch.c_q) (U.G.e ch.c_q) 1 (U.G.r ch.c_q))
          (rmAugCuspUnitSubgroup_le_totPos (P.t ch.c_q) (U.G.e ch.c_q) 1 (U.G.r ch.c_q)) U.S.toUnr
          (rmAugNullChartToFormalRingQ0 U.G.hιO (mkZ0QExpSetup U 𝔫 q ch).ζ_T
            (mkZ0QExpSetup U 𝔫 q ch).hζ_T (U.G.C0_aug ch.c_q) t))
    have ht_q :
        chartFuncFieldQExp (canonYTameUnrChart U hg ch.c_q)
          ((dominantFunctionFieldMap (prY_tame_unr U ch.c_q)).hom
            ((dominantFunctionFieldMap (rmMinCompactAugToNull (U.G.X ch.c_q) (U.G.C_aug ch.c_q))).hom
              (((U.G.C0_aug ch.c_q).scheme.left.germToFunctionField
                ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0))).hom t))) =
          algebraMap (c0CanonChart U hg ch.c_q).T
            (FractionRing (c0CanonChart U hg ch.c_q).T) xT :=
      canonYTameUnrChart_qExp_C0 U hg ch.c_q (mkZ0QExpSetup U 𝔫 q ch).ζ_T
        (mkZ0QExpSetup U 𝔫 q ch).hζ_T t
    rw [ht_q, chartFracMap_algebraMap]
    congr 1; apply FormalQSeries.ext; funext ν
    change (formalQSeriesOfLe hMa U.S.OUnr
        (TateCuspData.mapFormalQSeries U.S.toUnr
          (formalQSeriesOfLe (z0_hM₂ ch) U.G.OGlob
            (rmAugNullChartToFormalRingQ0 U.G.hιO (mkZ0QExpSetup U 𝔫 q ch).ζ_T
              (mkZ0QExpSetup U 𝔫 q ch).hζ_T (U.G.C0_aug ch.c_q) t).1))).coeff ν =
      (formalQSeriesOfLe hM₀ U.S.OUnr
        ((formalQSeriesOfLe (rmAugQLattice_le_rmLevelTorsionQLattice (P.t ch.c_q)
              (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q) (U.G.i ch.c_q)) U.S.OUnr
            (TateCuspData.mapFormalQSeries U.S.toUnr
              (rmAugNullChartToFormalRingQ0 U.G.hιO (mkZ0QExpSetup U 𝔫 q ch).ζ_T
                (mkZ0QExpSetup U 𝔫 q ch).hζ_T (U.G.C0_aug ch.c_q) t).1)))).coeff ν
    dsimp only [formalQSeriesOfLe, TateCuspData.mapFormalQSeries,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases hmemL : ν.1 ∈ (z0AmbLat ch : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left hmemL]
      by_cases hmemAug : ν.1 ∈ (rmAugQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q) :
          FractionalIdeal (𝓞 F)⁰ F)
      · rw [dite_eq_left hmemAug]
        have hmemT : ν.1 ∈ (rmLevelTorsionQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one
            (U.G.hr ch.c_q) (U.G.i ch.c_q) : FractionalIdeal (𝓞 F)⁰ F) :=
          rmAugQLattice_le_rmLevelTorsionQLattice _ _ _ _ _ hmemAug
        have hmemHi : ν.1 ∈ ((c0CanonChart U hg ch.c_q).M_hi : FractionalIdeal (𝓞 F)⁰ F) := hmemT
        rw [dite_eq_left hmemHi, dite_eq_left hmemAug]
      · rw [dite_eq_right hmemAug]
        by_cases hmemHi : ν.1 ∈ ((c0CanonChart U hg ch.c_q).M_hi : FractionalIdeal (𝓞 F)⁰ F)
        · rw [dite_eq_left hmemHi, dite_eq_right hmemAug, map_zero]
        · rw [dite_eq_right hmemHi, map_zero]
    · rw [dite_eq_right hmemL]
      have hnotAug : ν.1 ∉ (rmAugQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q) :
          FractionalIdeal (𝓞 F)⁰ F) := fun h ↦ hmemL (z0_hM₂ ch h)
      by_cases hmemHi : ν.1 ∈ ((c0CanonChart U hg ch.c_q).M_hi : FractionalIdeal (𝓞 F)⁰ F)
      · rw [dite_eq_left hmemHi, dite_eq_right hnotAug]
      · rw [dite_eq_right hmemHi]
  · have hdom_const : (dominantFunctionFieldMap (z0NormUnrToC0NormUnr U 𝔫 ch)).hom
          (toStalkO (C0NormUnrBase U ch.c_q) (genericPoint (C0NormUnr U ch.c_q)) r) =
        toStalkO (Z0JNormUnrBase U 𝔫 ch) (genericPoint (Z0JNormUnr U 𝔫 ch)) r := by
      let _ : Nonempty (Z0JNormUnr U 𝔫 ch) := inferInstance
      rw [← germ_toOpenO_eq_toStalkO (C0NormUnrBase U ch.c_q) ⊤ trivial r,
        ← germ_toOpenO_eq_toStalkO (Z0JNormUnrBase U 𝔫 ch) ⊤ trivial r]
      have h1 := ConcreteCategory.congr_hom
        (germToFunctionField_comp_dominantFunctionFieldMap (z0NormUnrToC0NormUnr U 𝔫 ch) ⊤)
        (toOpenO (C0NormUnrBase U ch.c_q) ⊤ r)
      have h2 : (z0NormUnrToC0NormUnr U 𝔫 ch).app ⊤ (toOpenO (C0NormUnrBase U ch.c_q) ⊤ r) =
          toOpenO (Z0JNormUnrBase U 𝔫 ch) ⊤ r :=
        openBaseRingHom_comp_app (z0NormUnrToC0NormUnr U 𝔫 ch) (Z0JNormUnrBase U 𝔫 ch)
          (C0NormUnrBase U ch.c_q) (z0NormUnrToC0NormUnr_base U 𝔫 ch) ⊤ r
      exact h1.trans (by rw [ConcreteCategory.comp_apply, h2]; rfl)
    have hR_const : chartFuncFieldQExp (c0CanonChart U hg ch.c_q)
          (toStalkO (C0NormUnrBase U ch.c_q) (genericPoint (C0NormUnr U ch.c_q)) r) =
        algebraMap (c0CanonChart U hg ch.c_q).T _ (FormalRingQ0Lat.constHom U.S.OUnr r) := by
      let D := c0CanonChart U hg ch.c_q
      let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
      rw [← germ_toOpenO_eq_toStalkO (C0NormUnrBase U ch.c_q) D.W
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem D.W) r,
        chartFuncFieldQExp_germ D]
      exact congrArg (algebraMap D.T _) (D.hφ_base r)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, hdom_const,
      z0UnrQExpO_const, formalQSeriesFracOfLe_algebraMap, formalQSeriesOfLe_constHom,
      hR_const, chartFracMap_algebraMap]
    exact congrArg (algebraMap (FormalQSeries F M_hi U.S.OUnr) _)
      (formalQSeriesOfLe_constHom hM₀ U.S.OUnr r).symm

end Z0C0FFCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
