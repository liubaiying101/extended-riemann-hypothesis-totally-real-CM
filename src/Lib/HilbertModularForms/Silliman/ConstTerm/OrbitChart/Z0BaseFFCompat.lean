module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BaseUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinSurj
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinUnrQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.NormUnrFFExt
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinFibreUnr
import Mathlib.Tactic.HaveI

/-!
# Compatibility of `z0UnrQExpO` with `baseUnrQExpO'` (`Z0BaseFFCompat`)

Proves `z0UnrQExpO_comp_base`: restricting `z0UnrQExpO U 𝔫 q ch` along
`dominantFunctionFieldMap (z0NormUnrToBaseNormUnr U 𝔫 ch)` agrees with
`formalQSeriesFracOfLe (z0_hM₁ ch) U.S.OUnr ∘ baseUnrQExpO' U 𝔫 ch.c₀ ch.td_q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing Limits NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0BaseFFCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `z0UnrQExpO` restricts along `z0NormUnrToBaseNormUnr` to `baseUnrQExpO'` (up to the
fractional-ideal lattice inclusion `z0_hM₁ ch`). -/
theorem z0UnrQExpO_comp_base (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    letI := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 ch.c₀ ch.td_q
    letI := isIntegral_Z0JNormUnr U 𝔫 ch
    letI : IsDominant (z0NormUnrToBaseNormUnr U 𝔫 ch) :=
      isDominant_z0NormUnrToBaseNormUnr U 𝔫 ch
    letI : IsDomain (FormalQSeries F ch.cp_q.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
    ∀ w : (normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)).functionField,
      z0UnrQExpO U 𝔫 q ch ((dominantFunctionFieldMap (z0NormUnrToBaseNormUnr U 𝔫 ch)).hom w) =
        formalQSeriesFracOfLe (z0_hM₁ ch) U.S.OUnr (baseUnrQExpO' U 𝔫 ch.c₀ ch.td_q w) := by
  let X_b := orbitBaseScheme U.G 𝔫 ch.c₀
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  let stp := mkZ0QExpSetup U 𝔫 q ch
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_normUnr_orbitBase_of_qExp U 𝔫 ch.c₀ ch.td_q
  have := isIntegral_Z0JNormUnr U 𝔫 ch
  have : IsDominant (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left :=
    isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : IsDominant (z0NormUnrToBaseNormUnr U 𝔫 ch) :=
    isDominant_z0NormUnrToBaseNormUnr U 𝔫 ch
  have : IsDominant (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀)) :=
    isDominant_pullbackFst_gUnr U (selfNormTo X_b ≫ orbitBaseBase U.G 𝔫 ch.c₀)
  have : IsDominant (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) :=
    isDominant_pullbackFst_gUnr U (selfNormTo Z0 ≫ (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)
  have : IsDomain (FormalQSeries F ch.cp_q.M_big U.G.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F ch.cp_q.M_big U.S.OUnr) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
  have : Nonempty stp.V₁ := ⟨⟨genericPoint X_b, stp.hgenV₁⟩⟩
  let f₁ : (normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)).functionField →+*
      FractionRing (FormalQSeries F (z0AmbLat ch) U.S.OUnr) :=
    (z0UnrQExpO U 𝔫 q ch).comp (dominantFunctionFieldMap (z0NormUnrToBaseNormUnr U 𝔫 ch)).hom
  let f₂ : (normUnr U (orbitBaseBase U.G 𝔫 ch.c₀)).functionField →+*
      FractionRing (FormalQSeries F (z0AmbLat ch) U.S.OUnr) :=
    (formalQSeriesFracOfLe (z0_hM₁ ch) U.S.OUnr).comp (baseUnrQExpO' U 𝔫 ch.c₀ ch.td_q)
  have hsq : (z0NormUnrToBaseNormUnr U 𝔫 ch ≫ normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀)) ≫
        selfNormTo X_b =
      (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom ≫ selfNormTo Z0) ≫
        (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left := by
    rw [← (isPullback_z0NormUnrToBaseNormUnr U 𝔫 ch).w, Category.assoc, Category.assoc,
      z0NormToBaseNorm, selfNormMap_selfNormTo]
  have hdom_eq :
      dominantFunctionFieldMap (selfNormTo X_b) ≫
        dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀)) ≫
          dominantFunctionFieldMap (z0NormUnrToBaseNormUnr U 𝔫 ch) =
      dominantFunctionFieldMap (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left ≫
        dominantFunctionFieldMap (selfNormTo Z0) ≫
          dominantFunctionFieldMap (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) := by
    have : IsDominant ((z0NormUnrToBaseNormUnr U 𝔫 ch ≫
        normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀)) ≫ selfNormTo X_b) := inferInstance
    rw [← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
      ← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
      dominantFunctionFieldMap_congr' hsq]
  have h₁ : ∀ t : Γ(X_b, stp.V₁),
      f₁ ((dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀))).hom
          ((dominantFunctionFieldMap (selfNormTo X_b)).hom
            ((X_b.germToFunctionField stp.V₁).hom t))) =
        f₂ ((dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀))).hom
          ((dominantFunctionFieldMap (selfNormTo X_b)).hom
            ((X_b.germToFunctionField stp.V₁).hom t))) := by
    intro t
    let z := (X_b.germToFunctionField stp.V₁).hom t
    have hff : (dominantFunctionFieldMap (z0NormUnrToBaseNormUnr U 𝔫 ch)).hom
          ((dominantFunctionFieldMap (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀))).hom
            ((dominantFunctionFieldMap (selfNormTo X_b)).hom z)) =
        (dominantFunctionFieldMap (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)).hom
          ((dominantFunctionFieldMap (selfNormTo Z0)).hom
            ((dominantFunctionFieldMap (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left).hom z)) :=
      ConcreteCategory.congr_hom hdom_eq z
    change z0UnrQExpO U 𝔫 q ch _ =
      formalQSeriesFracOfLe (z0_hM₁ ch) U.S.OUnr (baseUnrQExpO' U 𝔫 ch.c₀ ch.td_q _)
    rw [hff, z0UnrQExpO_toZ0, z0Join_qExpO_joinToBase, baseUnrQExpO'_toBase]
    exact formalQSeriesFracOfLe_comm_mapFrac (z0_hM₁ ch) U.S.toUnr_injective
      (ch.td_q.qExpO (kZToTwistedField U.G 𝔫 ch.c₀ z))
  have h₂ : ∀ r : U.S.OUnr,
      f₁ (toStalkO (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀))
          (genericPoint (normUnr U (orbitBaseBase U.G 𝔫 ch.c₀))) r) =
        f₂ (toStalkO (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀))
          (genericPoint (normUnr U (orbitBaseBase U.G 𝔫 ch.c₀))) r) := by
    intro r
    have hst : (dominantFunctionFieldMap (z0NormUnrToBaseNormUnr U 𝔫 ch)).hom
          (toStalkO (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀))
            (genericPoint (normUnr U (orbitBaseBase U.G 𝔫 ch.c₀))) r) =
        toStalkO (normUnrBase U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)
          (genericPoint (Z0JNormUnr U 𝔫 ch)) r := by
      have h := ConcreteCategory.congr_hom
        (germToFunctionField_comp_dominantFunctionFieldMap (z0NormUnrToBaseNormUnr U 𝔫 ch) ⊤)
        (toGlobalO (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀)) r)
      refine h.trans ?_
      change ((Z0JNormUnr U 𝔫 ch).germToFunctionField (z0NormUnrToBaseNormUnr U 𝔫 ch ⁻¹ᵁ ⊤)).hom
          ((z0NormUnrToBaseNormUnr U 𝔫 ch).app ⊤
            (toGlobalO (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀)) r)) =
        ((Z0JNormUnr U 𝔫 ch).germToFunctionField ⊤).hom
          (toGlobalO (normUnrBase U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) r)
      have happ : (z0NormUnrToBaseNormUnr U 𝔫 ch).app ⊤
            (toGlobalO (normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀)) r) =
          toGlobalO (normUnrBase U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) r := by
        change (z0NormUnrToBaseNormUnr U 𝔫 ch).appTop
            ((normUnrBase U (orbitBaseBase U.G 𝔫 ch.c₀)).appTop
              ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv r)) =
          (Z0JNormUnrBase U 𝔫 ch).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv r)
        rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
          z0NormUnrToBaseNormUnr_base]
      rw [happ]; rfl
    change z0UnrQExpO U 𝔫 q ch ((dominantFunctionFieldMap (z0NormUnrToBaseNormUnr U 𝔫 ch)).hom _) =
      formalQSeriesFracOfLe (z0_hM₁ ch) U.S.OUnr (baseUnrQExpO' U 𝔫 ch.c₀ ch.td_q _)
    rw [hst, z0UnrQExpO_const, baseUnrQExpO'_const, formalQSeriesFracOfLe_algebraMap,
      formalQSeriesOfLe_constHom]
  exact RingHom.congr_fun
    (normUnr_functionField_ext U (orbitBaseBase U.G 𝔫 ch.c₀) stp.hV₁_aff stp.hgenV₁
      f₁ f₂ h₁ h₂)

end Z0BaseFFCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
