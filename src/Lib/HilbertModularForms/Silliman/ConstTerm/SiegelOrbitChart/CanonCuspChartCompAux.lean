module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexQExpRep
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitCompQExp
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
import Mathlib.Tactic.HaveI

/-!
# Auxiliary Free-Variable Lemmas for `CanonCuspChartComp` (`CanonCuspChartCompAux`)

Free-variable helpers for `yOrbUnrChartSection_comp_exists`, `yOrbUnrChartSectionHom_comp`,
`qExpK_yOrbUnr_comp`, and `canonCuspChart_yOrbUnr_comp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section CanonCuspChartCompAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma chartSection_exists_aux
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O']
    {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (toZ : Y ⟶ Z) [IsFinite toZ]
    {W_Z : Z.Opens} (hW_Z : IsAffineOpen W_Z)
    [Nonempty (toZ ⁻¹ᵁ W_Z)]
    {M_big M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {L' : Submodule ℤ F}
    (hL_eq : ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ = L')
    {U' : Subgroup (𝓞 F)ˣ}
    (hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L')
    (qExpO : Y.functionField →+* FractionRing (FormalQSeries F M_big O'))
    (ψ_Z : Γ(Z, W_Z) →+* FormalQSeries F M_hi O')
    (hcomp_eq :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
      ∀ b : Γ(Z, W_Z),
        algebraMap (FormalQSeries F M_hi O') (FractionRing (FormalQSeries F M_hi O')) (ψ_Z b) =
          formalQSeriesFracOfLe hM_le O'
            (qExpO ((Y.germToFunctionField (toZ ⁻¹ᵁ W_Z)).hom (toZ.app W_Z b))))
    (hunit :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
      ∀ (v : U') (a : Γ(Y, toZ ⁻¹ᵁ W_Z)),
        smulUnitFrac (R := O') M_hi v.1 (hU' v.2)
            (formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField (toZ ⁻¹ᵁ W_Z)).hom a))) =
          formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField (toZ ⁻¹ᵁ W_Z)).hom a)))
    (a : Γ(Y, toZ ⁻¹ᵁ W_Z)) :
    letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
    ∃ t : FormalRingQ0Lat L' M_hi (le_of_eq hL_eq.symm) U' hU' hUL' O',
      algebraMap (FormalQSeries F M_hi O') (FractionRing (FormalQSeries F M_hi O')) t.1.1 =
        formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField (toZ ⁻¹ᵁ W_Z)).hom a)) := by
  let _ : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
  have _ : IsIntegrallyClosed (FormalQSeries F M_hi O') := isIntegrallyClosed_formalQSeries_of_dvr
  let W_Y := toZ ⁻¹ᵁ W_Z
  let Φ : Y.functionField →+* FractionRing (FormalQSeries F M_hi O') :=
    (formalQSeriesFracOfLe hM_le O').comp qExpO
  let _ : Algebra Γ(Z, W_Z) Γ(Y, W_Y) := (toZ.app W_Z).hom.toAlgebra
  obtain ⟨P_pol, hP_monic, hP_eval⟩ := (toZ.finite_app W_Z hW_Z).to_isIntegral a
  have hint_z : IsIntegral (FormalQSeries F M_hi O')
      (Φ ((Y.germToFunctionField W_Y).hom a)) := by
    refine ⟨P_pol.map ψ_Z, hP_monic.map ψ_Z, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp_ring : (algebraMap (FormalQSeries F M_hi O') _).comp ψ_Z =
        (Φ.comp (Y.germToFunctionField W_Y).hom).comp (toZ.app W_Z).hom :=
      RingHom.ext hcomp_eq
    rw [hcomp_ring]
    change Polynomial.eval₂ _ ((Φ.comp (Y.germToFunctionField W_Y).hom) a) P_pol = 0
    rw [← Polynomial.hom_eval₂]
    exact (congrArg (Φ.comp (Y.germToFunctionField W_Y).hom) hP_eval).trans (map_zero _)
  obtain ⟨f, hf⟩ := (isIntegrallyClosed_iff (FractionRing (FormalQSeries F M_hi O'))).mp
    inferInstance hint_z
  have hf_unit (v : U') : FormalQSeries.smulUnit v.1 (hU' v.2) f = f := by
    apply IsFractionRing.injective (FormalQSeries F M_hi O')
      (FractionRing (FormalQSeries F M_hi O'))
    rw [← smulUnitFrac_algebraMap M_hi v.1 (hU' v.2) f, hf]
    exact hunit v a
  subst hL_eq
  exact ⟨⟨⟨f, hf_unit⟩, fun ν hν ↦ absurd ν.2.1 hν⟩, hf⟩

def chartSectionHom_aux
    {O' : Type} [CommRing O'] [IsDomain O']
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (W_Y : Y.Opens) [Nonempty W_Y]
    {M_big M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {L' : Submodule ℤ F}
    {hL' : L' ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ}
    {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (qExpO : Y.functionField →+* FractionRing (FormalQSeries F M_big O'))
    (hex :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
      ∀ a : Γ(Y, W_Y), ∃ t : FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O',
        algebraMap (FormalQSeries F M_hi O') (FractionRing (FormalQSeries F M_hi O')) t.1.1 =
          formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField W_Y).hom a))) :
    Γ(Y, W_Y) →+* FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O' :=
  let _ : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
  let ιT : FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O' →+* FractionRing (FormalQSeries F M_hi O') :=
    (algebraMap (FormalQSeries F M_hi O') _).comp
      ((FormalRingQ0 _ _ _ O').subtype.comp (FormalRingQ0Lat _ _ _ _ _ _ O').subtype)
  have hinj_T : Function.Injective ιT :=
    (IsFractionRing.injective (FormalQSeries F M_hi O') _).comp
      (Subtype.val_injective.comp Subtype.val_injective)
  let Φ : Γ(Y, W_Y) →+* FractionRing (FormalQSeries F M_hi O') :=
    ((formalQSeriesFracOfLe hM_le O').comp qExpO).comp (Y.germToFunctionField W_Y).hom
  have hspec (a : Γ(Y, W_Y)) : ιT (hex a).choose = Φ a := (hex a).choose_spec
  { toFun := fun a ↦ (hex a).choose
    map_one' := hinj_T (by rw [hspec, Φ.map_one, ιT.map_one])
    map_mul' := fun x y ↦ hinj_T (by rw [hspec, Φ.map_mul, ιT.map_mul, hspec, hspec])
    map_zero' := hinj_T (by rw [hspec, Φ.map_zero, ιT.map_zero])
    map_add' := fun x y ↦ hinj_T (by rw [hspec, Φ.map_add, ιT.map_add, hspec, hspec]) }

lemma chartSectionHom_spec_aux
    {O' : Type} [CommRing O'] [IsDomain O']
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (W_Y : Y.Opens) [Nonempty W_Y]
    {M_big M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {L' : Submodule ℤ F}
    {hL' : L' ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ}
    {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (qExpO : Y.functionField →+* FractionRing (FormalQSeries F M_big O'))
    (hex :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
      ∀ a : Γ(Y, W_Y), ∃ t : FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O',
        algebraMap (FormalQSeries F M_hi O') (FractionRing (FormalQSeries F M_hi O')) t.1.1 =
          formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField W_Y).hom a))) :
    letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
    ∀ a : Γ(Y, W_Y),
      algebraMap (FormalQSeries F M_hi O') (FractionRing (FormalQSeries F M_hi O'))
        (chartSectionHom_aux W_Y hM_le qExpO hex a).1.1 =
        formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField W_Y).hom a)) :=
  fun a ↦ (hex a).choose_spec

def qExpK_aux
    {O' : Type} [CommRing O'] [IsDomain O']
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (W_Y : Y.Opens) (hW_Y : IsAffineOpen W_Y) [Nonempty W_Y]
    {M_big M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {L' : Submodule ℤ F}
    {hL' : L' ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ}
    {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (qExpO : Y.functionField →+* FractionRing (FormalQSeries F M_big O'))
    (secHom : Γ(Y, W_Y) →+* FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O')
    (hspec :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
      ∀ a : Γ(Y, W_Y),
        algebraMap (FormalQSeries F M_hi O') (FractionRing (FormalQSeries F M_hi O')) (secHom a).1.1 =
          formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField W_Y).hom a))) :
    letI : IsDomain (FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O') := isDomain_formalRingQ0Lat
    Y.functionField →+* FractionRing (FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O') :=
  let _ : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi O') := isDomain_formalQSeries
  let _ : IsDomain (FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O') := isDomain_formalRingQ0Lat
  let _ : Algebra Γ(Y, W_Y) Y.functionField := (Y.germToFunctionField W_Y).hom.toAlgebra
  have _ : IsFractionRing Γ(Y, W_Y) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y W_Y hW_Y
  have hsec_inj : Function.Injective secHom := fun x y hxy ↦ by
    have h1 := congrArg (fun t : FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O' ↦
      algebraMap (FormalQSeries F M_hi O') (FractionRing (FormalQSeries F M_hi O')) t.1.1) hxy
    rw [hspec, hspec] at h1
    exact Y.germToFunctionField_injective W_Y
      (qExpO.injective ((formalQSeriesFracOfLe hM_le O').injective h1))
  let g : Γ(Y, W_Y) →+* FractionRing (FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O') :=
    (algebraMap (FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O') _).comp secHom
  IsFractionRing.lift (A := Γ(Y, W_Y)) (g := g)
    ((IsFractionRing.injective (FormalRingQ0Lat L' M_hi hL' U' hU' hUL' O') _).comp hsec_inj)

lemma exists_canonCuspChart_tail_aux
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O']
    {Y Z : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')} {toBase_Z : Z ⟶ Spec (.of O')}
    [IsLocallyNoetherian Z] (D_Z : FormalCuspChartData (F := F) O' toBase_Z)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (hnorm_Y : IsNormalScheme Y) (hgring_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsFinite toZ] (htoZ_over : toZ ≫ toBase_Z = toBase)
    (hW_ne : Nonempty (toZ ⁻¹ᵁ D_Z.W))
    {M_big M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi')
    (hM₀_le : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi')
    {L' : Submodule ℤ F}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (ι_T : D_Z.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O')
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ o : O', ι_T (FormalRingQ0Lat.constHom O' o) = FormalRingQ0Lat.constHom O' o)
    (hι_val : ∀ x : D_Z.T, (ι_T x).1.1 = formalQSeriesOfLe hM₀_le O' x.1.1)
    (qExpO : Y.functionField →+* FractionRing (FormalQSeries F M_big O'))
    (secHom : Γ(Y, toZ ⁻¹ᵁ D_Z.W) →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O')
    (hsec_spec :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi' O') := isDomain_formalQSeries
      ∀ a : Γ(Y, toZ ⁻¹ᵁ D_Z.W),
        algebraMap (FormalQSeries F M_hi' O') (FractionRing (FormalQSeries F M_hi' O')) (secHom a).1.1 =
          formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom a)))
    (hq_comp_Z :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi' O') := isDomain_formalQSeries
      ∀ b : Γ(Z, D_Z.W),
        formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom (toZ.app D_Z.W b))) =
          algebraMap (FormalQSeries F M_hi' O') (FractionRing (FormalQSeries F M_hi' O'))
            (formalQSeriesOfLe hM₀_le O' (D_Z.φ b).1.1)) :
    ∃ (c : Y) (ψ : Y.presheaf.stalk c →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O')
      (hc : c ∈ toZ ⁻¹ᵁ D_Z.W) (hloc : IsLocalHom ψ),
      Function.Injective secHom ∧
      (∀ o : O', secHom (openBaseRingHom toBase (toZ ⁻¹ᵁ D_Z.W) o) = FormalRingQ0Lat.constHom O' o) ∧
      Function.Injective ψ ∧
      (∀ a : Γ(Y, toZ ⁻¹ᵁ D_Z.W), ψ (Y.presheaf.germ (toZ ⁻¹ᵁ D_Z.W) c hc a) = secHom a) ∧
      (∀ o : O', ψ (Y.presheaf.germ ⊤ c trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O')).inv o))) =
        FormalRingQ0Lat.constHom O' o) ∧
      (letI : IsLocalHom ψ := hloc; (formalRingQ0LatAdicLiftHom ψ).IsIntegral ∧
        Function.Injective (formalRingQ0LatAdicLiftHom ψ)) := by
  let _ : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_hi' O') := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D_Z.M_hi O') := isDomain_formalQSeries
  let _ : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O') := isDomain_formalRingQ0Lat
  let _ : IsIntegrallyClosed (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O') :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let W_Y := toZ ⁻¹ᵁ D_Z.W
  have hW_Y : IsAffineOpen W_Y := D_Z.hW.preimage toZ
  let _ : Algebra Γ(Y, W_Y) Y.functionField := (Y.germToFunctionField W_Y).hom.toAlgebra
  have _ : IsFractionRing Γ(Y, W_Y) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y W_Y hW_Y
  have hsec_inj : Function.Injective secHom := fun x y hxy ↦ by
    have h1 := congrArg (fun t : FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O' ↦
      algebraMap (FormalQSeries F M_hi' O') (FractionRing (FormalQSeries F M_hi' O')) t.1.1) hxy
    rw [hsec_spec, hsec_spec] at h1
    exact Y.germToFunctionField_injective W_Y
      (qExpO.injective ((formalQSeriesFracOfLe hM_le O').injective h1))
  let g : Γ(Y, W_Y) →+* FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O') :=
    (algebraMap (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O') _).comp secHom
  have hg : Function.Injective g :=
    (IsFractionRing.injective (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O') _).comp hsec_inj
  let qExpK : Y.functionField →+* FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O') :=
    IsFractionRing.lift (A := Γ(Y, W_Y)) hg
  have hqExpK_sec (a : Γ(Y, W_Y)) :
      qExpK ((Y.germToFunctionField W_Y).hom a) =
        algebraMap (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O') _ (secHom a) :=
    IsFractionRing.lift_algebraMap (A := Γ(Y, W_Y)) hg a
  have hqExpK_Z (b : Γ(Z, D_Z.W)) :
      qExpK (Y.germToFunctionField W_Y (toZ.app D_Z.W b)) =
        algebraMap (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O') _ (ι_T (D_Z.φ b)) := by
    rw [show Y.germToFunctionField W_Y (toZ.app D_Z.W b) =
        (Y.germToFunctionField W_Y).hom ((toZ.app D_Z.W) b) from rfl, hqExpK_sec]
    congr 1; apply Subtype.ext; apply Subtype.ext
    apply IsFractionRing.injective (FormalQSeries F M_hi' O')
      (FractionRing (FormalQSeries F M_hi' O'))
    rw [hsec_spec, hq_comp_Z b, hι_val]
  let D := D_Z.ofFiniteCover hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne ι_T hι_inj hι_int
    hι_const qExpK hqExpK_Z
  have hφ_eq (a : Γ(Y, W_Y)) : D.φ a = secHom a := by
    have h1 := finiteCoverSectionHom_spec toZ D_Z.hW hW_ne (ι_T.comp D_Z.φ) qExpK hqExpK_Z a
    exact IsFractionRing.injective (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O') _
      (h1.trans (hqExpK_sec a))
  have hφ_ext : D.φ = secHom := RingHom.ext hφ_eq
  refine ⟨D.c, D.ψ, D.hc_mem, D.instLocal, hφ_ext ▸ D.hφ_inj, fun o ↦ ?_, D.hψ_inj,
    fun a ↦ ?_, D.hϖ_compat, D.hint, D.hinj⟩
  · rw [← hφ_eq]; exact D.hφ_base o
  · rw [← hφ_eq]; exact D.hψ_germ a

def buildCanonCuspChart_aux
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O']
    {Y Z : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')} {toBase_Z : Z ⟶ Spec (.of O')}
    [IsLocallyNoetherian Z] (D_Z : FormalCuspChartData (F := F) O' toBase_Z)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (hnorm_Y : IsNormalScheme Y) (hgring_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsFinite toZ] (htoZ_over : toZ ≫ toBase_Z = toBase)
    (hW : IsAffineOpen (toZ ⁻¹ᵁ D_Z.W)) [hW_ne : Nonempty (toZ ⁻¹ᵁ D_Z.W)]
    {M_big M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi')
    (hM₀_le : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi')
    (L' : Submodule ℤ F)
    (hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U' : Subgroup (𝓞 F)ˣ) (hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L')
    (ι_T : D_Z.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O')
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ o : O', ι_T (FormalRingQ0Lat.constHom O' o) = FormalRingQ0Lat.constHom O' o)
    (hι_val : ∀ x : D_Z.T, (ι_T x).1.1 = formalQSeriesOfLe hM₀_le O' x.1.1)
    (qExpO : Y.functionField →+* FractionRing (FormalQSeries F M_big O'))
    (secHom : Γ(Y, toZ ⁻¹ᵁ D_Z.W) →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O')
    (hsec_spec :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi' O') := isDomain_formalQSeries
      ∀ a : Γ(Y, toZ ⁻¹ᵁ D_Z.W),
        algebraMap (FormalQSeries F M_hi' O') (FractionRing (FormalQSeries F M_hi' O')) (secHom a).1.1 =
          formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom a)))
    (hq_comp_Z :
      letI : IsDomain (FormalQSeries F M_big O') := isDomain_formalQSeries
      letI : IsDomain (FormalQSeries F M_hi' O') := isDomain_formalQSeries
      ∀ b : Γ(Z, D_Z.W),
        formalQSeriesFracOfLe hM_le O' (qExpO ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom (toZ.app D_Z.W b))) =
          algebraMap (FormalQSeries F M_hi' O') (FractionRing (FormalQSeries F M_hi' O'))
            (formalQSeriesOfLe hM₀_le O' (D_Z.φ b).1.1)) :
    FormalCuspChartData (F := F) O' toBase :=
  { L := L'
    M_hi := M_hi'
    hL := hL'
    U := U'
    hU := hU'
    hUL := hUL'
    W := toZ ⁻¹ᵁ D_Z.W
    hW := hW
    φ := secHom
    hφ_inj := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose_spec.choose_spec.choose_spec.1
    hφ_base := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose_spec.choose_spec.choose_spec.2.1
    c := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose
    hc_mem := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose_spec.choose
    ψ := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose
    instLocal := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose_spec.choose_spec.choose
    hψ_inj := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
    hψ_germ := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
    hϖ_compat := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
    hint := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
    hinj := (exists_canonCuspChart_tail_aux D_Z hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne
      hM_le hM₀_le ι_T hι_inj hι_int hι_const hι_val qExpO secHom hsec_spec hq_comp_Z).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2 }

end CanonCuspChartCompAux

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
