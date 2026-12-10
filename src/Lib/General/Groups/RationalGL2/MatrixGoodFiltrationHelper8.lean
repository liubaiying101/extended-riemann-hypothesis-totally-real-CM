module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.MatrixGoodFiltrationHelper7
import Lib.General.Groups.RationalGL2.GL2DualityIsos
import Lib.General.Groups.RationalGL2.GoodFiltrationAny

/-!
# Helper part 8 for `MatrixGoodFiltration`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixGoodFiltrationHelper

universe u

/-- Good `ℤ`-modules are closed under tensor products (`BS2` L648). -/
theorem isGoodIntModule_tensorGL2 {V W : GL2Mod ℤ}
    (hV : IsGoodIntModule V) (hW : IsGoodIntModule W) :
    IsGoodIntModule (tensorGL2 ℤ V W) := by
  rcases hV with ⟨hFlatV, ι₁, hdec₁, W₁, incl₁, hinj₁, hint₁, hgood₁⟩
  rcases hW with ⟨hFlatW, ι₂, hdec₂, W₂, incl₂, hinj₂, hint₂, hgood₂⟩
  have : Module.Flat ℤ V := hFlatV
  have : Module.Flat ℤ W := hFlatW
  let _ := hdec₁
  let _ := hdec₂
  let ι := ι₁ × ι₂
  let W' : ι → GL2Mod ℤ := fun p ↦ tensorGL2 ℤ (W₁ p.1) (W₂ p.2)
  let incl' : ∀ p : ι, W' p ⟶ tensorGL2 ℤ V W := fun p ↦ tensorMapGL2 ℤ (incl₁ p.1) (incl₂ p.2)
  let eVW : V ⊗[ℤ] W ≃ₗ[ℤ] tensorGL2 ℤ V W :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hFlatVW : Module.Flat ℤ (tensorGL2 ℤ V W) :=
    have : Module.Flat ℤ (V ⊗[ℤ] W) := Module.Flat.instTensorProduct
    Module.Flat.of_linearEquiv eVW.symm
  have hinj' (p : ι) : Function.Injective (toGL2LinearMap ℤ (incl' p)) := by
    have : Module.Flat ℤ (W₁ p.1) := (hgood₁ p.1).1
    have hcomp : toGL2LinearMap ℤ (incl' p) =
        ((toGL2LinearMap ℤ (incl₁ p.1)).rTensor W).comp
          ((toGL2LinearMap ℤ (incl₂ p.2)).lTensor (W₁ p.1)) :=
      TensorProduct.ext (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ rfl)
    rw [hcomp]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ (hinj₁ p.1)).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ (hinj₂ p.2))
  have hgood' (p : ι) : IsGoodFiniteIntModule (W' p) := by
    have : Module.Flat ℤ (W₁ p.1) := (hgood₁ p.1).1
    have : Module.Flat ℤ (W₂ p.2) := (hgood₂ p.2).1
    have : Module.Finite ℤ (W₁ p.1) := (hgood₁ p.1).2.1
    have : Module.Finite ℤ (W₂ p.2) := (hgood₂ p.2).2.1
    have : Module.Flat ℤ (W₁ p.1 ⊗[ℤ] W₂ p.2) := Module.Flat.instTensorProduct
    have : Module.Finite ℤ (W₁ p.1 ⊗[ℤ] W₂ p.2) := Module.Finite.tensorProduct ℤ (W₁ p.1) (W₂ p.2)
    let eWp : W₁ p.1 ⊗[ℤ] W₂ p.2 ≃ₗ[ℤ] W' p :=
      { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    refine ⟨Module.Flat.of_linearEquiv eWp.symm, Module.Finite.equiv eWp, fun k _ _ ↦ ?_⟩
    exact hasGoodFiltration_of_iso (gl2BaseChangeTensorIso (S := k) (W₁ p.1) (W₂ p.2))
      (hasGoodFiltration_tensor_any k ((hgood₁ p.1).2.2 k) ((hgood₂ p.2).2.2 k))
  exact ⟨hFlatVW, ι, inferInstance, W', incl', hinj', tensorGL2_isInternal hint₁ hint₂, hgood'⟩

end MatrixGoodFiltrationHelper

end RationalGL2
