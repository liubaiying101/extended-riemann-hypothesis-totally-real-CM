module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFrame
import Mathlib.Tactic.Lemma

/-!
# Pullback of Local Frames of a Line Bundle (Link 7b)

For `f : Y ⟶ X`, a sheaf of modules `M` on `X` and local trivializations `t i` of `M` on a family
of opens `U`:

* `PolFrames.pullbackTriv f t`: the pulled-back trivializations of `f^* M` on `f⁻¹ U`;
* `PolFrames.cocycle_ofTriv_pullbackTriv`: the transition cocycle of the pulled-back frames is the
  pullback of the transition cocycle;
* `UnitCocycle.comap_pullback`: pullback commutes with refinement.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

lemma UnitCocycle.comap_pullback {X Y : Scheme.{u}} {ι κ : Type u} {U : ι → X.Opens}
    {W : κ → X.Opens} (G : UnitCocycle U) (f : Y ⟶ X) (τ : κ → ι) (hle : ∀ k, W k ≤ U (τ k)) :
    (G.comap τ hle).pullback f =
      (G.pullback f).comap τ (fun k ↦ f.preimage_mono (hle k)) := by
  refine UnitCocycle.ext' fun V k l hk hl ↦ ?_
  exact ((G.pullback_g f (W k ⊓ W l) (τ k) (τ l) (inf_le_left.trans (hle k))
    (inf_le_right.trans (hle l)) V (le_inf hk hl)).symm)

namespace PolFrames

variable {X Y : Scheme.{u}} {M : X.Modules} {ι : Type u} {U : ι → X.Opens}

/-- Pulled-back local trivializations of `f^* M` on the inverse-image family. -/
def pullbackTriv (f : Y ⟶ X)
    (t : ∀ i, SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι) (i : ι) :
    SheafOfModules.unit (f ⁻¹ᵁ U i).toScheme.ringCatSheaf ≅
      ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U i).ι :=
  pullbackUnitIso f M (le_refl (f ⁻¹ᵁ U i)) (t i)

lemma sec_ofTriv_pullbackTriv (f : Y ⟶ X)
    (t : ∀ i, SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι) (i : ι)
    (W : X.Opens) (h : W ≤ U i) (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ W) :
    (ofTriv (pullbackTriv f t)).sec i V (hV.trans (f.preimage_mono h)) =
      f.pullbackSectionsLE M W V hV ((ofTriv t).sec i W h) := by
  have h1 : (ofTriv (pullbackTriv f t)).s i =
      f.pullbackSectionsLE M (U i) (f ⁻¹ᵁ U i) le_rfl ((ofTriv t).s i) :=
    (pullbackSectionsLE_frameSection f M (le_refl (f ⁻¹ᵁ U i)) (t i)).symm
  dsimp only [sec]
  rw [h1, Scheme.Hom.presheaf_map_pullbackSectionsLE,
    Scheme.Hom.pullbackSectionsLE_map f M (U i) V _ (homOfLE h) hV]

/-- The transition cocycle of the pulled-back frames is the pullback of the transition cocycle. -/
lemma cocycle_ofTriv_pullbackTriv (f : Y ⟶ X)
    (t : ∀ i, SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι) :
    (ofTriv (pullbackTriv f t)).cocycle = (ofTriv t).cocycle.pullback f := by
  refine UnitCocycle.ext' fun V i j hi hj ↦
    ((ofTriv (pullbackTriv f t)).unit_unique V i j hi hj _ ?_).symm
  have hV : V ≤ f ⁻¹ᵁ (U i ⊓ U j) := le_inf hi hj
  rw [sec_ofTriv_pullbackTriv f t i (U i ⊓ U j) inf_le_left V hV,
    sec_ofTriv_pullbackTriv f t j (U i ⊓ U j) inf_le_right V hV,
    ← (ofTriv t).unit_smul (U i ⊓ U j) i j inf_le_left inf_le_right, map_smulₛₗ]
  rfl

end PolFrames

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
