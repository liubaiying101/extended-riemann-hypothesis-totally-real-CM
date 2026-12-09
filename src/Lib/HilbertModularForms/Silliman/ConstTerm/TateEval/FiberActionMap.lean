module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberAutRing
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.HodgeSectionAction
import Mathlib.Tactic.Ext

/-!
# Fiberwise Action Maps on Completed Stalks of `ℳ_{Y'}`

For an affine open `V ⊆ Y_base`, `W := π ⁻¹ᵁ V`, `g : L.G` and `z, w ∈ W` with `σ_{g⁻¹} w = z`:
1. `fiberActMap H k hV g hz hw h : Ô(ℳ_{Y'})_z →+ Ô(ℳ_{Y'})_w`, defined on
   `Ô_{Y',z} ⊗_{Γ(W)} Γ(ℳ_{Y'}, W)` as `stalkAutAdic ⊗ (g • -)`.
2. `fiberActMap_smul_of`: value on `r • of (germ s)`.
3. `hodgeℳSplit_act`: the completed-stalk fiber splitting intertwines the `g`-action on
   `Ô(H.ℳ_O (2r+1))_y` with `fiberActMap` (locality of the induced fiber action).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite TauCeti TauCeti.InvariantQuotient
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section FiberActionMap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

theorem isNoetherianRing_stalk_Y' (Q : S7QuotientProjModel L) (z : L.Y') :
    IsNoetherianRing (L.Y'.presheaf.stalk z) := by
  have : IsLocallyNoetherian L.Y' := isLocallyNoetherian_Y' Q
  obtain ⟨V, hzV, hV⟩ := exists_isAffineOpen_mem L.Y' z
  have : IsNoetherianRing Γ(L.Y', V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let _ : Algebra Γ(L.Y', V) (L.Y'.presheaf.stalk z) :=
    L.Y'.presheaf.algebra_section_stalk ⟨z, hzV⟩
  have : IsLocalization (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl (L.Y'.presheaf.stalk z) :=
    hV.isLocalization_stalk ⟨z, hzV⟩
  exact IsLocalization.isNoetherianRing (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl _ inferInstance

theorem hodgeℳY_qcoh_finite (H : S7HodgeSheafOData L Q) (k : ℕ) :
    (hodgeℳY H k).IsQuasicoherent ∧ (hodgeℳY H k).IsFiniteType := by
  have : IsLocallyNoetherian L.Y' := isLocallyNoetherian_Y' Q
  have := H.hNormalY'
  exact isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal H.U'
    H.hU'_dense H.hU'_codim (TauCeti.tensorPow H.ω k)

/-- `Ô(ℳ_{Y'})_z ≃ Ô_{Y',z} ⊗_{Γ(W)} Γ(ℳ_{Y'}, W)` for `z ∈ W := π ⁻¹ᵁ V`. -/
def hodgeℳYTensor (H : S7HodgeSheafOData L Q) (k : ℕ) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) (z : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) ((hodgeℳY H k).presheaf.stalk z.1) ≃ₗ[
        AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)]
      TensorProduct Γ(L.Y', projection L.σY' Q.hσ ⁻¹ᵁ V)
        (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1))
        Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V) :=
  have := (hodgeℳY_qcoh_finite H k).1
  have := (hodgeℳY_qcoh_finite H k).2
  have := isNoetherianRing_stalk_Y' Q z.1
  adicStalkEquivTensor (hodgeℳY H k) (isAffineOpen_preimage_proj Q hV) z

theorem hodgeℳYTensor_symm_tmul (H : S7HodgeSheafOData L Q) (k : ℕ)
    {V : (quotient L.σY').Opens} (hV : IsAffineOpen V) (z : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V))
    (r : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1))
    (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    (hodgeℳYTensor H k hV z).symm (r ⊗ₜ s) =
      r • AdicCompletion.of _ _ ((hodgeℳY H k).presheaf.germ _ z.1 z.2 s) := by
  have := (hodgeℳY_qcoh_finite H k).1
  have := (hodgeℳY_qcoh_finite H k).2
  have := isNoetherianRing_stalk_Y' Q z.1
  exact (adicStalkEquivTensor_symm_tmul (hodgeℳY H k) (isAffineOpen_preimage_proj Q hV)
    z r s).trans (by rw [Scheme.Modules.germₗ_apply])

/-- Bilinear kernel `(r, s) ↦ stalkAutAdic r ⊗ (g • s)` of `fiberActMap`. -/
def fiberActBil (H : S7HodgeSheafOData L Q) (k : ℕ) (V : (quotient L.σY').Opens) (g : L.G)
    {z w : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V)} (h : (L.σY' g⁻¹).asIso.hom w.1 = z.1) :
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1) →+
      Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V) →+
        TensorProduct Γ(L.Y', projection L.σY' Q.hσ ⁻¹ᵁ V)
          (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk w.1)) (L.Y'.presheaf.stalk w.1))
          Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V) :=
  AddMonoidHom.mk' (fun r ↦ AddMonoidHom.mk'
      (fun s ↦ stalkAutAdic (L.σY' g⁻¹).asIso.hom h r ⊗ₜ hodgeActY H k g V s)
      (fun s₁ s₂ ↦ by rw [map_add, TensorProduct.tmul_add]))
    (fun r₁ r₂ ↦ by ext s; simp only [AddMonoidHom.mk'_apply, map_add, TensorProduct.add_tmul,
      AddMonoidHom.add_apply])

theorem fiberActBil_smul (H : S7HodgeSheafOData L Q) (k : ℕ) (V : (quotient L.σY').Opens)
    (g : L.G) {z w : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V)}
    (h : (L.σY' g⁻¹).asIso.hom w.1 = z.1) (b : Γ(L.Y', projection L.σY' Q.hσ ⁻¹ᵁ V))
    (r : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1))
    (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    fiberActBil H k V g h (b • r) s = fiberActBil H k V g h r (b • s) := by
  let f := (L.σY' g⁻¹).asIso.hom
  let W := projection L.σY' Q.hσ ⁻¹ᵁ V
  let bσ : Γ(L.Y', W) := L.Y'.presheaf.map (eqToHom (preimage_projection_aut (Q := Q) g V)).op (f.app W b)
  change stalkAutAdic f h (b • r) ⊗ₜ hodgeActY H k g V s =
    stalkAutAdic f h r ⊗ₜ hodgeActY H k g V (b • s)
  rw [hodgeActY_smul, ← TensorProduct.smul_tmul]
  congr 1
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  change stalkAutAdic f h (AdicCompletion.of _ _ (L.Y'.presheaf.germ W z.1 z.2 b)) =
    AdicCompletion.of _ _ (L.Y'.presheaf.germ W w.1 w.2 bσ)
  rw [stalkAutAdic_germ]
  congr 1
  exact (L.Y'.presheaf.germ_res_apply (eqToHom (preimage_projection_aut (Q := Q) g V)) w.1 w.2
    (f.app W b)).symm

/-- **Fiberwise action map** `Ô(ℳ_{Y'})_z →+ Ô(ℳ_{Y'})_w` induced by `g` with `σ_{g⁻¹} w = z`. -/
def fiberActMap (H : S7HodgeSheafOData L Q) (k : ℕ) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) (g : L.G) (z w : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V))
    (h : (L.σY' g⁻¹).asIso.hom w.1 = z.1) :
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) ((hodgeℳY H k).presheaf.stalk z.1) →+
      AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk w.1)) ((hodgeℳY H k).presheaf.stalk w.1) :=
  (hodgeℳYTensor H k hV w).symm.toAddMonoidHom.comp
    ((TensorProduct.liftAddHom (fiberActBil H k V g h) (fiberActBil_smul H k V g h)).comp
      (hodgeℳYTensor H k hV z).toAddMonoidHom)

theorem fiberActMap_symm_tmul (H : S7HodgeSheafOData L Q) (k : ℕ) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) (g : L.G) (z w : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V))
    (h : (L.σY' g⁻¹).asIso.hom w.1 = z.1)
    (r : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1))
    (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    fiberActMap H k hV g z w h ((hodgeℳYTensor H k hV z).symm (r ⊗ₜ s)) =
      (hodgeℳYTensor H k hV w).symm (stalkAutAdic (L.σY' g⁻¹).asIso.hom h r ⊗ₜ
        hodgeActY H k g V s) := by
  change (hodgeℳYTensor H k hV w).symm (TensorProduct.liftAddHom (fiberActBil H k V g h)
    (fiberActBil_smul H k V g h) ((hodgeℳYTensor H k hV z) ((hodgeℳYTensor H k hV z).symm
      (r ⊗ₜ s)))) = _
  rw [LinearEquiv.apply_symm_apply, TensorProduct.liftAddHom_tmul]
  rfl

theorem fiberActMap_smul_of (H : S7HodgeSheafOData L Q) (k : ℕ) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) (g : L.G) (z w : ↥(projection L.σY' Q.hσ ⁻¹ᵁ V))
    (h : (L.σY' g⁻¹).asIso.hom w.1 = z.1)
    (r : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1))
    (s : Γ(hodgeℳY H k, projection L.σY' Q.hσ ⁻¹ᵁ V)) :
    fiberActMap H k hV g z w h
        (r • AdicCompletion.of _ _ ((hodgeℳY H k).presheaf.germ _ z.1 z.2 s)) =
      stalkAutAdic (L.σY' g⁻¹).asIso.hom h r • AdicCompletion.of _ _
        ((hodgeℳY H k).presheaf.germ _ w.1 w.2 (hodgeActY H k g V s)) := by
  rw [← hodgeℳYTensor_symm_tmul H k hV z, fiberActMap_symm_tmul, hodgeℳYTensor_symm_tmul]

theorem isNoetherianRing_stalk_quotient (Q : S7QuotientProjModel L) (y : quotient L.σY') :
    IsNoetherianRing ((quotient L.σY').presheaf.stalk y) := by
  have : IsLocallyNoetherian (quotient L.σY') := isLocallyNoetherian_quotient Q
  obtain ⟨V, hyV, hV⟩ := exists_isAffineOpen_mem (quotient L.σY') y
  have : IsNoetherianRing Γ(quotient L.σY', V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let _ : Algebra Γ(quotient L.σY', V) ((quotient L.σY').presheaf.stalk y) :=
    (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  have : IsLocalization (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl
      ((quotient L.σY').presheaf.stalk y) := hV.isLocalization_stalk ⟨y, hyV⟩
  exact IsLocalization.isNoetherianRing (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl _ inferInstance

theorem hodgeℳSplit_smul (H : S7HodgeSheafOData L Q) (r : Fin H.m) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V)
    (a : AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((quotient L.σY').presheaf.stalk y))
    (x : AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)) (w : ProjFiber L Q y) :
    hodgeℳStalkSplitEquiv H r hV hyV (a • x) w =
      adicFiberMap (projection L.σY' Q.hσ) w.2 a • hodgeℳStalkSplitEquiv H r hV hyV x w := by
  rw [LinearEquiv.map_smul]
  rfl

/-- **Locality of the fiber action:** the completed-stalk fiber splitting intertwines the
`g`-action on `Ô(H.ℳ_O (2r+1))_y` with `fiberActMap` from `z` to `w` whenever `σ_{g⁻¹} w = z`. -/
theorem hodgeℳSplit_act (H : S7HodgeSheafOData L Q) (r : Fin H.m) {V : (quotient L.σY').Opens}
    (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V) (g : L.G)
    (x : AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)) (z w : ProjFiber L Q y)
    (h : (L.σY' g⁻¹).asIso.hom w.1 = z.1) :
    hodgeℳStalkSplitEquiv H r hV hyV
        (AdicCompletion.map _ ((H.ρℳ_O (2 * r.1 + 1) g).asHom.stalkₗ y) x) w =
      fiberActMap H (2 * r.1 + 1) hV g ⟨z.1, projFiber_mem_preimage hyV z⟩
        ⟨w.1, projFiber_mem_preimage hyV w⟩ h (hodgeℳStalkSplitEquiv H r hV hyV x z) := by
  have := (H.isQuasicoherent_and_isFiniteType_ℳ_O (2 * r.1 + 1)).1
  have := (H.isQuasicoherent_and_isFiniteType_ℳ_O (2 * r.1 + 1)).2
  have := isNoetherianRing_stalk_quotient Q y
  have := isNoetherianRing_stalk_Y' Q w.1
  let e1 := adicStalkEquivTensor (H.ℳ_O (2 * r.1 + 1)) hV ⟨y, hyV⟩
  obtain ⟨t, rfl⟩ := e1.symm.surjective x
  induction t using TensorProduct.inductionOn with
  | tmul a s =>
    rw [adicStalkEquivTensor_symm_tmul, Scheme.Modules.germₗ_apply, LinearMap.map_smul,
      AdicCompletion.map_of, Scheme.Modules.Hom.stalkₗ_germ, hodgeℳSplit_smul,
      hodgeℳSplit_smul, hodgeℳStalkSplitEquiv_of_germ, hodgeℳStalkSplitEquiv_of_germ]
    erw [fiberActMap_smul_of H (2 * r.1 + 1) hV g ⟨z.1, projFiber_mem_preimage hyV z⟩
      ⟨w.1, projFiber_mem_preimage hyV w⟩ h _ s]
    rw [stalkAutAdic_comp_adicFiberMap (projection L.σY' Q.hσ)
      (L.σY' g⁻¹).asIso.hom (asIso_hom_projection Q.hσ g⁻¹) h z.2 w.2]
    rfl
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]

end FiberActionMap

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
