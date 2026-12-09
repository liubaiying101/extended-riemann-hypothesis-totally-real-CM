module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartDescent
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Mathlib.Tactic.HaveI

/-!
# Descent Helpers (`DescentHelpers`)

1. `stalkMap_injective_of_isDominant`: stalk maps of dominant morphisms of integral schemes are
   injective.
2. `FormalCuspChartData.descendId`: `FormalCuspChartData.descend` with `ι = id` and
   `ψ_X := D_Y.ψ ∘ π^♯`.
3. `isMaximal_primeIdealOf_image_cusp`: the image `π c_Y` of the cusp of a chart is a closed point
   of every affine open containing it (its prime is the kernel of a surjective evaluation to `O`
   followed by `𝔪_O`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section DescentHelpers

/-- Stalk maps of a dominant morphism of integral schemes are injective. -/
theorem stalkMap_injective_of_isDominant {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y) [IsDominant f] (x : X) :
    Function.Injective (f.stalkMap x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens))
    (TopologicalSpace.Opens.mem_top (f x))
  refine hU.stalkMap_injective f x hxU fun g hg ↦ ?_
  have : Nonempty (f ⁻¹ᵁ U) := ⟨⟨x, hxU⟩⟩
  rw [Scheme.Hom.germ_stalkMap_apply] at hg
  have h1 : f.app U g = 0 :=
    germ_injective_of_isIntegral X x (show x ∈ f ⁻¹ᵁ U from hxU) (by rw [hg, map_zero])
  rw [Scheme.Hom.app_eq_appLE] at h1
  have h2 : g = 0 :=
    Scheme.Hom.appLE_injective_of_isDominant f U (f ⁻¹ᵁ U) le_rfl (by rw [map_zero]; exact h1)
  rw [h2, map_zero]

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O]

/-- `FormalCuspChartData.descend` with `ι = id` (same target ring `T`). -/
def FormalCuspChartData.descendId {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (W_X : X.Opens) (hW_X : IsAffineOpen W_X) (hcW : π D_Y.c ∈ W_X)
    (hfinq : letI : Algebra (X.presheaf.stalk (π D_Y.c)) (Y.presheaf.stalk D_Y.c) :=
        (π.stalkMap D_Y.c).hom.toAlgebra
      Module.Finite (X.presheaf.stalk (π D_Y.c))
        (Y.presheaf.stalk D_Y.c ⧸
          (maximalIdeal (X.presheaf.stalk (π D_Y.c))).map (π.stalkMap D_Y.c).hom))
    (hdim_X : ringKrullDim (X.presheaf.stalk (π D_Y.c)) ≤ ringKrullDim D_Y.T) :
    FormalCuspChartData (F := F) O toXBase :=
  FormalCuspChartData.descend D_Y hnorm_X hGR_X π hπ_over W_X hW_X hcW (RingHom.id _)
    Function.injective_id
    (fun _ ↦ rfl) (D_Y.ψ.comp (π.stalkMap D_Y.c).hom)
    (D_Y.hψ_inj.comp (stalkMap_injective_of_isDominant π D_Y.c)) rfl hfinq hdim_X

theorem FormalCuspChartData.descendId_c {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    {toXBase : X ⟶ Spec (.of O)} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase)
    (hnorm_X : IsNormalScheme X) (hGR_X : ∀ x : X, IsGRing (X.presheaf.stalk x))
    (π : Y ⟶ X) [IsDominant π] (hπ_over : π ≫ toXBase = toYBase)
    (W_X : X.Opens) (hW_X : IsAffineOpen W_X) (hcW : π D_Y.c ∈ W_X) (hfinq) (hdim_X) :
    (FormalCuspChartData.descendId D_Y hnorm_X hGR_X π hπ_over W_X hW_X hcW hfinq hdim_X).c =
      π D_Y.c := rfl

/-- Evaluation `Γ(X, W) →+* O` at the image of the cusp of a chart `D_Y` along `π`. -/
def imageCuspEval {X Y : Scheme.{0}} {toYBase : Y ⟶ Spec (.of O)}
    (D_Y : FormalCuspChartData (F := F) O toYBase) (π : Y ⟶ X) (W : X.Opens)
    (hcW : π D_Y.c ∈ W) : Γ(X, W) →+* O :=
  (FormalRingQ0Lat.constCoeffHom O).comp
    (D_Y.ψ.comp ((π.stalkMap D_Y.c).hom.comp (X.presheaf.germ W (π D_Y.c) hcW).hom))

theorem imageCuspEval_base {X Y : Scheme.{0}} {toXBase : X ⟶ Spec (.of O)}
    {toYBase : Y ⟶ Spec (.of O)} (D_Y : FormalCuspChartData (F := F) O toYBase) (π : Y ⟶ X)
    (hπ_over : π ≫ toXBase = toYBase) (W : X.Opens) (hcW : π D_Y.c ∈ W) (o : O) :
    imageCuspEval D_Y π W hcW (openBaseRingHom toXBase W o) = o := by
  have h := descend_hϖ D_Y π hπ_over (RingHom.id _) Function.injective_id (fun _ ↦ rfl)
    (D_Y.ψ.comp (π.stalkMap D_Y.c).hom) rfl o
  change FormalRingQ0Lat.constCoeffHom O (D_Y.ψ (π.stalkMap D_Y.c
    (X.presheaf.germ W (π D_Y.c) hcW (openBaseRingHom toXBase W o)))) = o
  rw [germ_openBaseRingHom toXBase hcW o]
  change FormalRingQ0Lat.constCoeffHom O ((D_Y.ψ.comp (π.stalkMap D_Y.c).hom) _) = o
  rw [h]
  change (if PosSupport.zero D_Y.M_hi = PosSupport.zero D_Y.M_hi then o else 0) = o
  simp

/-- The image `π c_Y` of a chart cusp is a closed point of any affine open containing it. -/
theorem isMaximal_primeIdealOf_image_cusp {X Y : Scheme.{0}} {toXBase : X ⟶ Spec (.of O)}
    {toYBase : Y ⟶ Spec (.of O)} (D_Y : FormalCuspChartData (F := F) O toYBase) (π : Y ⟶ X)
    (hπ_over : π ≫ toXBase = toYBase) {W : X.Opens} (hW : IsAffineOpen W) (hcW : π D_Y.c ∈ W) :
    (hW.primeIdealOf ⟨π D_Y.c, hcW⟩).asIdeal.IsMaximal := by
  let _ : IsLocalRing D_Y.T := isLocalRing_formalRingQ0Lat
  have hsurj : Function.Surjective (imageCuspEval D_Y π W hcW) := fun o ↦
    ⟨openBaseRingHom toXBase W o, imageCuspEval_base D_Y π hπ_over W hcW o⟩
  have heq : (hW.primeIdealOf ⟨π D_Y.c, hcW⟩).asIdeal =
      (maximalIdeal O).comap (imageCuspEval D_Y π W hcW) := by
    refine Ideal.ext fun a ↦ ?_
    rw [mem_primeIdealOf_iff_not_isUnit_germ hW hcW a, Ideal.mem_comap, mem_maximalIdeal,
      mem_nonunits_iff]
    have h1 : IsUnit (X.presheaf.germ W (π D_Y.c) hcW a) ↔
        IsUnit (D_Y.ψ (π.stalkMap D_Y.c (X.presheaf.germ W (π D_Y.c) hcW a))) :=
      ⟨fun h ↦ (h.map (π.stalkMap D_Y.c).hom).map D_Y.ψ, fun h ↦
        isUnit_of_map_unit (π.stalkMap D_Y.c).hom _ (isUnit_of_map_unit D_Y.ψ _ h)⟩
    rw [h1, isUnit_iff_constCoeff_formalRingQ0Lat]
    rfl
  rw [heq]
  exact Ideal.comap_isMaximal_of_surjective _ hsurj

end DescentHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
