module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.ChartBasicOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.DescentHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteStalkQuot
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.StalkDimGoingDown
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalChartQExpHelpers
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.HaveI

/-!
# Chart Descent Along Proper Morphisms With a Finite Cusp Fibre (`ProperDescent`)

`FormalCuspChartData.descendProper`: descends a chart `D_Y` along a proper dominant
`π : Y ⟶ X` (`X` integral, normal, locally Noetherian with G-ring stalks) whose fibre over
`π D_Y.c` is finite. By Zariski's Main Theorem `π` is finite over an open `V ∋ π D_Y.c`; restrict
`D_Y` into `π ⁻¹ᵁ V`, descend with `descendId`, and push forward along `V.ι`.
Exports `descendProper_c` and `chartFuncFieldQExp_descendProper`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section ProperDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- The inclusion of a nonempty open of an irreducible scheme is dominant. -/
theorem isDominant_opens_ι {X : Scheme.{0}} [IrreducibleSpace X] (V : X.Opens) [h : Nonempty V] :
    IsDominant V.ι := by
  refine ⟨?_⟩
  change Dense (Set.range V.ι)
  rw [Scheme.Opens.range_ι]
  exact V.isOpen.dense ⟨h.some.1, h.some.2⟩

/-- Restriction of a dominant morphism of integral schemes to the preimage of an open is dominant. -/
theorem isDominant_morphismRestrict {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (π : Y ⟶ X) [IsDominant π] (V : X.Opens)
    [Nonempty (π ⁻¹ᵁ V)] [AlgebraicGeometry.IsIntegral (π ⁻¹ᵁ V).toScheme] [Nonempty V]
    [AlgebraicGeometry.IsIntegral V.toScheme] : IsDominant (π ∣_ V) := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono
    (Set.singleton_subset_iff.mpr ⟨genericPoint (π ⁻¹ᵁ V).toScheme, ?_⟩))
    (genericPoint_spec V.toScheme))⟩
  apply V.ι.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply,
    genericPoint_eq_of_isOpenImmersion (π ⁻¹ᵁ V).ι, genericPoint_eq_of_isOpenImmersion V.ι,
    π.genericPoint_eq_of_isDominant]

/-- Descent of a chart along a proper dominant morphism with a finite fibre over the cusp. -/
def FormalCuspChartData.descendProper {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hdim_Y : ringKrullDim (Y.presheaf.stalk D_Y.c) ≤ ringKrullDim D_Y.T)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsProper π] [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (hfin : (π ⁻¹' {π D_Y.c}).Finite) : FormalCuspChartData (F := F) O toXBase := by
  let wZ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton π (π D_Y.c) hfin
  let V : X.Opens := wZ.choose
  have hcV : π D_Y.c ∈ V := wZ.choose_spec.1
  haveI : IsFinite (π ∣_ V) := wZ.choose_spec.2
  let U_Y : Y.Opens := π ⁻¹ᵁ V
  have hcU : D_Y.c ∈ U_Y := hcV
  let hs_ex := D_Y.hW.exists_basicOpen_le ⟨D_Y.c, hcU⟩ D_Y.hc_mem
  let D_s := D_Y.restrictBasicOpen hs_ex.choose hs_ex.choose_spec.2
  let D_U := D_s.restrictToOpen U_Y hs_ex.choose_spec.1
  haveI : Nonempty U_Y := ⟨⟨D_Y.c, hcU⟩⟩
  haveI : Nonempty V := ⟨⟨π D_Y.c, hcV⟩⟩
  haveI : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  haveI : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  haveI : IsNormalScheme X := hnorm_X
  haveI hnormV : IsNormalScheme V.toScheme := IsNormalScheme.of_isOpenImmersion V.ι
  haveI : IsDominant (π ∣_ V) := isDominant_morphismRestrict π V
  have hGR_V : ∀ x : V.toScheme, IsGRing (V.toScheme.presheaf.stalk x) := fun x ↦
    have := hGR_X (V.ι x)
    IsGRing.of_ringEquiv (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
  have hπV_over : (π ∣_ V) ≫ (V.ι ≫ toXBase) = U_Y.ι ≫ toYBase := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hπ_over]
  let hW := exists_isAffineOpen_mem_and_subset (U := (⊤ : V.toScheme.Opens))
    (TopologicalSpace.Opens.mem_top ((π ∣_ V) D_U.c))
  have hdim_X : ringKrullDim (V.toScheme.presheaf.stalk ((π ∣_ V) D_U.c)) ≤ ringKrullDim D_U.T := by
    refine (ringKrullDim_stalk_le_of_isFinite_of_isDominant (π ∣_ V) D_U.c).trans ?_
    have heq := ringKrullDim_eq_of_ringEquiv (asIso (U_Y.ι.stalkMap D_U.c)).commRingCatIsoToRingEquiv
    exact heq.symm.le.trans hdim_Y
  let D_V := FormalCuspChartData.descendId D_U hnormV hGR_V (π ∣_ V) hπV_over hW.choose
    hW.choose_spec.1 hW.choose_spec.2.1
    (moduleFinite_stalk_quotient_of_isFinite (π ∣_ V) D_U.c hW.choose_spec.1 hW.choose_spec.2.1
      (isMaximal_primeIdealOf_image_cusp D_U (π ∣_ V) hπV_over hW.choose_spec.1
        hW.choose_spec.2.1)) hdim_X
  exact chartOfOpenImmersion D_V V.ι rfl

theorem FormalCuspChartData.descendProper_c {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hdim_Y : ringKrullDim (Y.presheaf.stalk D_Y.c) ≤ ringKrullDim D_Y.T)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsProper π] [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (hfin : (π ⁻¹' {π D_Y.c}).Finite) :
    (FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin).c = π D_Y.c := by
  let V : X.Opens :=
    (exists_isFinite_morphismRestrict_of_finite_preimage_singleton π (π D_Y.c) hfin).choose
  have hcU : D_Y.c ∈ π ⁻¹ᵁ V :=
    (exists_isFinite_morphismRestrict_of_finite_preimage_singleton π (π D_Y.c) hfin).choose_spec.1
  change V.ι ((π ∣_ V) ⟨D_Y.c, hcU⟩) = π D_Y.c
  exact congrArg (fun f : (π ⁻¹ᵁ V).toScheme ⟶ X ↦ f ⟨D_Y.c, hcU⟩) (morphismRestrict_ι π V)

/-- `descendProper` transports `chartFuncFieldQExp` along `π`. -/
theorem chartFuncFieldQExp_descendProper {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hdim_Y : ringKrullDim (Y.presheaf.stalk D_Y.c) ≤ ringKrullDim D_Y.T)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsProper π] [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (hfin : (π ⁻¹' {π D_Y.c}).Finite) :
    letI : IsDomain D_Y.T := isDomain_formalRingQ0Lat
    ∀ z : X.functionField,
      chartFuncFieldQExp (FormalCuspChartData.descendProper D_Y hdim_Y hnorm_X hGR_X π hπ_over hfin) z =
        chartFuncFieldQExp D_Y ((dominantFunctionFieldMap π).hom z) := by
  let _ : IsDomain D_Y.T := isDomain_formalRingQ0Lat
  let wZ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton π (π D_Y.c) hfin
  let V : X.Opens := wZ.choose
  have hcV : π D_Y.c ∈ V := wZ.choose_spec.1
  have : IsFinite (π ∣_ V) := wZ.choose_spec.2
  let U_Y : Y.Opens := π ⁻¹ᵁ V
  have hcU : D_Y.c ∈ U_Y := hcV
  let hs_ex := D_Y.hW.exists_basicOpen_le ⟨D_Y.c, hcU⟩ D_Y.hc_mem
  let D_s := D_Y.restrictBasicOpen hs_ex.choose hs_ex.choose_spec.2
  let D_U := D_s.restrictToOpen U_Y hs_ex.choose_spec.1
  have : Nonempty U_Y := ⟨⟨D_Y.c, hcU⟩⟩
  have : Nonempty V := ⟨⟨π D_Y.c, hcV⟩⟩
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  have : IsNormalScheme X := hnorm_X
  have hnormV : IsNormalScheme V.toScheme := IsNormalScheme.of_isOpenImmersion V.ι
  have : IsDominant (π ∣_ V) := isDominant_morphismRestrict π V
  have : IsDominant V.ι := isDominant_opens_ι V
  have : IsDominant U_Y.ι := isDominant_opens_ι U_Y
  have hGR_V : ∀ x : V.toScheme, IsGRing (V.toScheme.presheaf.stalk x) := fun x ↦
    have := hGR_X (V.ι x)
    IsGRing.of_ringEquiv (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv
  have hπV_over : (π ∣_ V) ≫ (V.ι ≫ toXBase) = U_Y.ι ≫ toYBase := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hπ_over]
  let hW := exists_isAffineOpen_mem_and_subset (U := (⊤ : V.toScheme.Opens))
    (TopologicalSpace.Opens.mem_top ((π ∣_ V) D_U.c))
  have hdim_X : ringKrullDim (V.toScheme.presheaf.stalk ((π ∣_ V) D_U.c)) ≤ ringKrullDim D_U.T := by
    refine (ringKrullDim_stalk_le_of_isFinite_of_isDominant (π ∣_ V) D_U.c).trans ?_
    have heq := ringKrullDim_eq_of_ringEquiv (asIso (U_Y.ι.stalkMap D_U.c)).commRingCatIsoToRingEquiv
    exact heq.symm.le.trans hdim_Y
  let hfinq := moduleFinite_stalk_quotient_of_isFinite (π ∣_ V) D_U.c hW.choose_spec.1
    hW.choose_spec.2.1 (isMaximal_primeIdealOf_image_cusp D_U (π ∣_ V) hπV_over hW.choose_spec.1
      hW.choose_spec.2.1)
  let D_V := FormalCuspChartData.descendId D_U hnormV hGR_V (π ∣_ V) hπV_over hW.choose
    hW.choose_spec.1 hW.choose_spec.2.1 hfinq hdim_X
  intro z
  change chartFuncFieldQExp (chartOfOpenImmersion D_V V.ι rfl) z = _
  rw [chartFuncFieldQExp_chartOfOpenImmersion D_V V.ι rfl z,
    chartFuncFieldQExp_descendId D_U hnormV hGR_V (π ∣_ V) hπV_over hW.choose hW.choose_spec.1
      hW.choose_spec.2.1 hfinq hdim_X,
    ← chartFuncFieldQExp_restrictBasicOpen D_Y hs_ex.choose hs_ex.choose_spec.2,
    chartFuncFieldQExp_restrictToOpen D_s U_Y hs_ex.choose_spec.1]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← dominantFunctionFieldMap_comp,
    ← dominantFunctionFieldMap_comp]
  congr 3
  exact morphismRestrict_ι π V

end ProperDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
