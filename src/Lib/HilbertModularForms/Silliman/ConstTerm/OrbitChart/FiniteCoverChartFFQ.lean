module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteCoverQExpK
import Mathlib.Tactic.HaveI

/-!
# Function-Field `q`-Expansions of Finite-Cover Charts (`FiniteCoverChartFFQ`)

1. `chartFuncFieldQExp_ofFiniteCover`: `chartFuncFieldQExp (D_Z.ofFiniteCover ... qExpK _) = qExpK`.
2. `fcQExpK_compat`: `fcQExpK` satisfies the `ofFiniteCover` compatibility for
   `ι_T := formalRingQ0LatOfLeUnitLe`.
3. `surjective_dominantFunctionFieldMap_of_isOpenImmersion` and `openFFEquiv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section OpenFF

/-- The function-field map of an open immersion of integral schemes is surjective. -/
theorem surjective_dominantFunctionFieldMap_of_isOpenImmersion {U Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral Y] (ι : U ⟶ Y)
    [IsOpenImmersion ι] [IsDominant ι] :
    Function.Surjective (dominantFunctionFieldMap ι).hom := fun y ↦ by
  obtain ⟨W, hW, s, hs⟩ := TopCat.Presheaf.exists_germ_eq U.presheaf
    (y : U.presheaf.stalk (genericPoint U))
  subst hs
  let t : Γ(Y, ι ''ᵁ W) := (ι.appIso W).inv s
  have hηY : genericPoint Y ∈ ι ''ᵁ W := by
    rw [← genericPoint_eq_of_isOpenImmersion ι]; exact ⟨_, hW, rfl⟩
  refine ⟨Y.presheaf.germ (ι ''ᵁ W) (genericPoint Y) hηY t, ?_⟩
  have : Nonempty (ι ''ᵁ W) := ⟨⟨_, hηY⟩⟩
  have h := ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap ι (ι ''ᵁ W)) t
  simp only [CommRingCat.comp_apply] at h
  change (dominantFunctionFieldMap ι).hom ((Y.germToFunctionField (ι ''ᵁ W)).hom t) = _
  rw [h]
  change U.presheaf.germ (ι ⁻¹ᵁ (ι ''ᵁ W)) (genericPoint U) _ (ι.app (ι ''ᵁ W) t) = _
  rw [Scheme.Hom.appIso_inv_app_apply]
  exact U.presheaf.germ_res_apply _ (genericPoint U) _ s

/-- `K(U) ≃+* K(Y)` for an open immersion of integral schemes (inverse of `ι^*`). -/
def openFFEquiv {U Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral U]
    [AlgebraicGeometry.IsIntegral Y] (ι : U ⟶ Y) [IsOpenImmersion ι] [IsDominant ι] :
    U.functionField ≃+* Y.functionField :=
  (RingEquiv.ofBijective (dominantFunctionFieldMap ι).hom
    ⟨(dominantFunctionFieldMap ι).hom.injective,
      surjective_dominantFunctionFieldMap_of_isOpenImmersion ι⟩).symm

theorem openFFEquiv_dominantFunctionFieldMap {U Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral U]
    [AlgebraicGeometry.IsIntegral Y] (ι : U ⟶ Y) [IsOpenImmersion ι] [IsDominant ι]
    (z : Y.functionField) : openFFEquiv ι ((dominantFunctionFieldMap ι).hom z) = z :=
  (RingEquiv.ofBijective (dominantFunctionFieldMap ι).hom
    ⟨(dominantFunctionFieldMap ι).hom.injective,
      surjective_dominantFunctionFieldMap_of_isOpenImmersion ι⟩).symm_apply_apply z

theorem dominantFunctionFieldMap_openFFEquiv {U Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral U]
    [AlgebraicGeometry.IsIntegral Y] (ι : U ⟶ Y) [IsOpenImmersion ι] [IsDominant ι]
    (z : U.functionField) : (dominantFunctionFieldMap ι).hom (openFFEquiv ι z) = z :=
  (RingEquiv.ofBijective (dominantFunctionFieldMap ι).hom
    ⟨(dominantFunctionFieldMap ι).hom.injective,
      surjective_dominantFunctionFieldMap_of_isOpenImmersion ι⟩).apply_symm_apply z

end OpenFF

section FiniteCoverFFQ

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- The function-field `q`-expansion of an `ofFiniteCover` chart is its input `qExpK`. -/
theorem chartFuncFieldQExp_ofFiniteCover {Y Z : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    {toBase_Z : Z ⟶ Spec (.of O)} [IsLocallyNoetherian Z]
    (D_Z : FormalCuspChartData (F := F) O toBase_Z)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian Y]
    (hnorm_Y : IsNormalScheme Y) (hgring_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsFinite toZ] (htoZ_over : toZ ≫ toBase_Z = toBase)
    (hW_ne : Nonempty (toZ ⁻¹ᵁ D_Z.W))
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    (ι_T : D_Z.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O)
    (hι_inj : Function.Injective ι_T) (hι_int : ι_T.IsIntegral)
    (hι_const : ∀ o : O, ι_T (FormalRingQ0Lat.constHom O o) = FormalRingQ0Lat.constHom O o)
    (qExpK : letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
      Y.functionField →+* FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O))
    (hqExpK : letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
      ∀ b : Γ(Z, D_Z.W),
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b)) =
        algebraMap _ _ (ι_T (D_Z.φ b))) :
    letI : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
    ∀ z : Y.functionField,
      chartFuncFieldQExp (D_Z.ofFiniteCover hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne ι_T hι_inj
        hι_int hι_const qExpK hqExpK) z = qExpK z := by
  let _ : IsDomain (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) := isDomain_formalRingQ0Lat
  have _ : IsIntegrallyClosed (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let D := D_Z.ofFiniteCover hdim_Z hnorm_Y hgring_Y toZ htoZ_over hW_ne ι_T hι_inj hι_int hι_const
    qExpK hqExpK
  let _ : IsDomain D.T := isDomain_formalRingQ0Lat
  let _ : Nonempty D.W := hW_ne
  let _ : Algebra Γ(Y, D.W) Y.functionField := (Y.germToFunctionField D.W).hom.toAlgebra
  have _ : IsFractionRing Γ(Y, D.W) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y D.W D.hW
  have h : chartFuncFieldQExp D = qExpK :=
    IsFractionRing.ringHom_ext (A := Γ(Y, D.W)) fun a ↦ by
      change chartFuncFieldQExp D ((Y.germToFunctionField D.W).hom a) =
        qExpK ((Y.germToFunctionField D.W).hom a)
      rw [chartFuncFieldQExp_germ D a]
      exact finiteCoverSectionHom_spec toZ D_Z.hW hW_ne (ι_T.comp D_Z.φ) qExpK hqExpK a
  exact fun z ↦ RingHom.congr_fun h z

variable {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (toZ : Y ⟶ Z) [IsFinite toZ]
  {toBase_Z : Z ⟶ Spec (.of O)} (D_Z : FormalCuspChartData (F := F) O toBase_Z)
  [Nonempty (toZ ⁻¹ᵁ D_Z.W)]
  (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (hM₀ : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M)
  (U' : Subgroup (𝓞 F)ˣ) (hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F))
  (Q : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    Y.functionField →+* FractionRing (FormalQSeries F M O))
  (hQ_unit : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U') (z : Y.functionField), smulUnitFrac M v (hU' hv) (Q z) = Q z)
  (hQ_compat : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ b : Γ(Z, D_Z.W), Q ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom (toZ.app D_Z.W b)) =
      algebraMap (FormalQSeries F M O) _ (formalQSeriesOfLe hM₀ O (D_Z.φ b).1.1))

/-- `fcQExpK` satisfies the `ofFiniteCover` compatibility for `formalRingQ0LatOfLeUnitLe`. -/
theorem fcQExpK_compat (hL_le : D_Z.L ≤ fullLat M) (hU_le : U' ≤ D_Z.U) :
    letI : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
    ∀ b : Γ(Z, D_Z.W),
      fcQExpK toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat
          ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom (toZ.app D_Z.W b)) =
        algebraMap _ _ (formalRingQ0LatOfLeUnitLe hL_le hM₀ hU_le (hL₀ := D_Z.hL) (hL₁ := le_rfl)
          (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := fullLat_smul M U') O (D_Z.φ b)) := by
  let _ : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  intro b
  rw [fcQExpK_germ]
  congr 1
  apply fullLatToFQS_injective M U' hU'
  apply IsFractionRing.injective (FormalQSeries F M O) (FractionRing (FormalQSeries F M O))
  change algebraMap _ _ (fcSectionHom toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat
    (toZ.app D_Z.W b)).1.1 = algebraMap _ _ (formalQSeriesOfLe hM₀ O (D_Z.φ b).1.1)
  rw [fcSectionHom_spec, hQ_compat]

end FiniteCoverFFQ

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
