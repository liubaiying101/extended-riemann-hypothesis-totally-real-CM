module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpFrac
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChart
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Lifting Unit-Invariant `q`-Expansions Along Finite Covers of Charts (`FiniteCoverQExpK`)

Generic version of `yOrbUnrChartSection_exists` / `qExpK_yOrbUnr` (`QExp/YOrbUnrCuspChart.lean`):
for a finite `toZ : Y ⟶ Z`, a chart `D_Z` on `Z`, and an injective unit-invariant `q`-expansion
`Q : K(Y) →+* Frac(FormalQSeries F M O)` compatible with `D_Z.φ`, the values of `Q` on sections over
`toZ ⁻¹ᵁ D_Z.W` lie in the full-support lattice ring `FullLatT M U'`, giving
`fcQExpK : K(Y) →+* Frac(FullLatT M U')` with the compatibility required by
`FormalCuspChartData.ofFiniteCover`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section FiniteCoverQExpK

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Full-support `ℤ`-lattice `M` (as a submodule). -/
abbrev fullLat (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule ℤ F :=
  ((M : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma fullLat_smul (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U' : Subgroup (𝓞 F)ˣ) :
    ∀ u ∈ U', ∀ ν ∈ fullLat M, ((u : (𝓞 F)ˣ) : F) * ν ∈ fullLat M := fun u _ ν hν ↦ by
  simpa [Algebra.smul_def] using
    Submodule.smul_mem ((M : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (u : 𝓞 F) hν

/-- Full-support lattice ring with unit group `U'` over `O`. -/
abbrev FullLatT (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U' : Subgroup (𝓞 F)ˣ)
    (hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)) (O : Type) [CommRing O] : Type :=
  FormalRingQ0Lat (fullLat M) M le_rfl U' hU' (fullLat_smul M U') O

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]
  {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (toZ : Y ⟶ Z) [IsFinite toZ]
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

include hQ_unit hQ_compat in
theorem fcSection_exists :
    letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ a : Γ(Y, toZ ⁻¹ᵁ D_Z.W), ∃ t : FullLatT M U' hU' O,
      algebraMap (FormalQSeries F M O) _ t.1.1 = Q ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom a) := by
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  have _ : IsIntegrallyClosed (FormalQSeries F M O) := isIntegrallyClosed_formalQSeries_of_dvr
  intro a
  let W_Y := toZ ⁻¹ᵁ D_Z.W
  let Φ : Γ(Y, W_Y) →+* FractionRing (FormalQSeries F M O) := Q.comp (Y.germToFunctionField W_Y).hom
  let _ : Algebra Γ(Z, D_Z.W) Γ(Y, W_Y) := (toZ.app D_Z.W).hom.toAlgebra
  obtain ⟨P_pol, hP_monic, hP_eval⟩ := (toZ.finite_app D_Z.W D_Z.hW).to_isIntegral a
  let ψ_Z : Γ(Z, D_Z.W) →+* FormalQSeries F M O :=
    (formalQSeriesOfLe hM₀ O).comp (((FormalRingQ0 _ _ _ O).subtype.comp
      (FormalRingQ0Lat _ _ _ _ _ _ O).subtype).comp D_Z.φ)
  have hint_z : IsIntegral (FormalQSeries F M O) (Φ a) := by
    refine ⟨P_pol.map ψ_Z, hP_monic.map ψ_Z, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp_eq : (algebraMap (FormalQSeries F M O) _).comp ψ_Z = Φ.comp (toZ.app D_Z.W).hom :=
      RingHom.ext fun b ↦ (hQ_compat b).symm
    rw [hcomp_eq]
    change Polynomial.eval₂ _ (Φ a) P_pol = 0
    rw [← Polynomial.hom_eval₂]
    exact (congrArg Φ hP_eval).trans (map_zero _)
  obtain ⟨f, hf⟩ := (isIntegrallyClosed_iff (FractionRing (FormalQSeries F M O))).mp inferInstance hint_z
  have hf_unit (v : U') : FormalQSeries.smulUnit v.1 (hU' v.2) f = f := by
    apply IsFractionRing.injective (FormalQSeries F M O) (FractionRing (FormalQSeries F M O))
    rw [← smulUnitFrac_algebraMap M v.1 (hU' v.2) f, hf]
    exact hQ_unit v.1 v.2 _
  exact ⟨⟨⟨f, hf_unit⟩, fun ν hν ↦ absurd ν.2.1 hν⟩, hf⟩

/-- Section-level hom `Γ(Y, toZ ⁻¹ᵁ D_Z.W) →+* FullLatT M U'`. -/
def fcSectionHom : Γ(Y, toZ ⁻¹ᵁ D_Z.W) →+* FullLatT M U' hU' O :=
  letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let ιT : FullLatT M U' hU' O →+* FractionRing (FormalQSeries F M O) :=
    (algebraMap (FormalQSeries F M O) _).comp
      ((FormalRingQ0 _ _ _ O).subtype.comp (FormalRingQ0Lat _ _ _ _ _ _ O).subtype)
  have hinj_T : Function.Injective ιT :=
    (IsFractionRing.injective (FormalQSeries F M O) (FractionRing (FormalQSeries F M O))).comp
      (Subtype.val_injective.comp Subtype.val_injective)
  let Φ : Γ(Y, toZ ⁻¹ᵁ D_Z.W) →+* FractionRing (FormalQSeries F M O) :=
    Q.comp (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom
  have hspec (a : Γ(Y, toZ ⁻¹ᵁ D_Z.W)) :
      ιT (fcSection_exists toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat a).choose = Φ a :=
    (fcSection_exists toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat a).choose_spec
  { toFun := fun a ↦ (fcSection_exists toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat a).choose
    map_one' := hinj_T (by rw [hspec, Φ.map_one, ιT.map_one])
    map_mul' := fun x y ↦ hinj_T (by rw [hspec, Φ.map_mul, ιT.map_mul, hspec, hspec])
    map_zero' := hinj_T (by rw [hspec, Φ.map_zero, ιT.map_zero])
    map_add' := fun x y ↦ hinj_T (by rw [hspec, Φ.map_add, ιT.map_add, hspec, hspec]) }

theorem fcSectionHom_spec :
    letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ a : Γ(Y, toZ ⁻¹ᵁ D_Z.W),
      algebraMap (FormalQSeries F M O) _ (fcSectionHom toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat a).1.1 =
        Q ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom a) :=
  fun a ↦ (fcSection_exists toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat a).choose_spec

/-- Function-field lift `K(Y) →+* Frac(FullLatT M U')`. -/
def fcQExpK :
    letI : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
    Y.functionField →+* FractionRing (FullLatT M U' hU' O) :=
  letI : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
  letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  letI : Algebra Γ(Y, toZ ⁻¹ᵁ D_Z.W) Y.functionField :=
    (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom.toAlgebra
  haveI : IsFractionRing Γ(Y, toZ ⁻¹ᵁ D_Z.W) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y _ (D_Z.hW.preimage toZ)
  have hsec_inj : Function.Injective (fcSectionHom toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat) :=
    fun x y hxy ↦ by
      have h1 := congrArg (fun t : FullLatT M U' hU' O ↦
        algebraMap (FormalQSeries F M O) (FractionRing (FormalQSeries F M O)) t.1.1) hxy
      simp only [fcSectionHom_spec] at h1
      exact Y.germToFunctionField_injective _ (Q.injective h1)
  IsFractionRing.lift (A := Γ(Y, toZ ⁻¹ᵁ D_Z.W))
    (g := (algebraMap (FullLatT M U' hU' O) _).comp (fcSectionHom toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat))
    ((IsFractionRing.injective (FullLatT M U' hU' O) _).comp hsec_inj)

theorem fcQExpK_germ :
    letI : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
    ∀ a : Γ(Y, toZ ⁻¹ᵁ D_Z.W),
      fcQExpK toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom a) =
        algebraMap _ _ (fcSectionHom toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat a) := by
  let _ : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
  let _ : Algebra Γ(Y, toZ ⁻¹ᵁ D_Z.W) Y.functionField :=
    (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom.toAlgebra
  have _ : IsFractionRing Γ(Y, toZ ⁻¹ᵁ D_Z.W) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y _ (D_Z.hW.preimage toZ)
  intro a
  dsimp only [fcQExpK]
  exact IsFractionRing.lift_algebraMap (A := Γ(Y, toZ ⁻¹ᵁ D_Z.W)) _ a

/-- Underlying-series embedding `FullLatT M U' →+* FormalQSeries F M O`. -/
def fullLatToFQS : FullLatT M U' hU' O →+* FormalQSeries F M O :=
  (FormalRingQ0 _ _ _ O).subtype.comp (FormalRingQ0Lat _ _ _ _ _ _ O).subtype

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] in
lemma fullLatToFQS_injective : Function.Injective (fullLatToFQS M U' hU' (O := O)) :=
  Subtype.val_injective.comp Subtype.val_injective

/-- `fcQExpK` composed with the induced map of fraction fields recovers `Q`. -/
theorem fcQExpK_spec :
    letI : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
    letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ z : Y.functionField,
      chartFracMap (fullLatToFQS M U' hU') (fullLatToFQS_injective M U' hU')
          (fcQExpK toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat z) = Q z := by
  let _ : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let _ : Algebra Γ(Y, toZ ⁻¹ᵁ D_Z.W) Y.functionField :=
    (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom.toAlgebra
  have _ : IsFractionRing Γ(Y, toZ ⁻¹ᵁ D_Z.W) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y _ (D_Z.hW.preimage toZ)
  have h : (chartFracMap (fullLatToFQS M U' hU') (fullLatToFQS_injective M U' hU')).comp
      (fcQExpK toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat) = Q :=
    IsFractionRing.ringHom_ext (A := Γ(Y, toZ ⁻¹ᵁ D_Z.W)) fun a ↦ by
      change chartFracMap (fullLatToFQS M U' hU') (fullLatToFQS_injective M U' hU')
          (fcQExpK toZ D_Z M hM₀ U' hU' Q hQ_unit hQ_compat
          ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom a)) =
        Q ((Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W)).hom a)
      rw [fcQExpK_germ, chartFracMap_algebraMap, ← fcSectionHom_spec toZ D_Z M hM₀ U' hU' Q hQ_unit
        hQ_compat a]
      rfl
  exact fun z ↦ RingHom.congr_fun h z

end FiniteCoverQExpK

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
