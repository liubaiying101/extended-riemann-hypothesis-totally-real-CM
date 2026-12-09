module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberActionMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberOrbits
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.InducedInvariants
import Mathlib.Tactic.HaveI

/-!
# Induced `H₁`-Action on Completed Fibers

For an affine `V ∋ y` in `quotient L.σY'`, transports the `L.H₁`-action on
`Ô(H.ℳ_O (2r+1))_y` through `hodgeℳStalkSplitEquiv` to `∀ z : ProjFiber L Q y, Ô(ℳ_{Y'})_z`:
1. `fiberRho`, with `fiberRho_one`, `fiberRho_mul` and locality `fiberRho_loc`
   (from `hodgeℳSplit_act`).
2. `hodgeℰInvSubEquiv : Ô(H.ℰ_O r)_y ≃+ invSub (fiberRho …)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Opposite TauCeti TauCeti.InvariantQuotient
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section FiberInduced

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

theorem fiber_smul_inv_eq {y : quotient L.σY'} (h : L.H₁) {z w : ProjFiber L Q y}
    (hzw : (fiberH₁Action (Q := Q) y).smul h z = w) :
    (L.σY' h.1⁻¹).asIso.hom w.1 = z.1 := by
  rw [← hzw]
  change (L.σY' h.1⁻¹).asIso.hom ((L.σY' h.1).asIso.hom z.1) = z.1
  rw [← Scheme.Hom.comp_apply, aut_mul_asIso_hom, inv_mul_cancel, map_one]
  rfl

/-- The `g`-action on `Ô(H.ℳ_O (2r+1))_y`. -/
abbrev hodgeℳAct (H : S7HodgeSheafOData L Q) (r : Fin H.m) (y : quotient L.σY') :=
  adicCompletionAction (maximalIdeal ((quotient L.σY').presheaf.stalk y))
    (stalkAction y (H.ρℳ_O (2 * r.1 + 1)))

variable (H : S7HodgeSheafOData L Q) (r : Fin H.m) {V : (quotient L.σY').Opens}
  (hV : IsAffineOpen V) {y : quotient L.σY'} (hyV : y ∈ V)

/-- Transported `L.H₁`-action on `∀ z : ProjFiber L Q y, Ô(ℳ_{Y'})_z`. -/
def fiberRho (h : L.H₁) :
    (∀ z : ProjFiber L Q y, AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk z.1)) →+
    (∀ z : ProjFiber L Q y, AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk z.1)) :=
  letI : ∀ z : ProjFiber L Q y, Module
      (AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
        ((quotient L.σY').presheaf.stalk y))
      (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
        ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk z.1)) := fun z ↦
    Module.compHom _ (adicMapOfComap (maximalIdeal ((quotient L.σY').presheaf.stalk y))
      (maximalIdeal (L.Y'.presheaf.stalk z.1))
      (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫
        (projection L.σY' Q.hσ).stalkMap z.1).hom (stalkMap_maximalIdeal_le Q z))
  { toFun := fun f ↦ hodgeℳStalkSplitEquiv H r hV hyV
      (hodgeℳAct H r y h.1 ((hodgeℳStalkSplitEquiv H r hV hyV).symm f))
    map_zero' := by simp only [map_zero]
    map_add' := fun a b ↦ by simp only [map_add] }

theorem fiberRho_apply (h : L.H₁) (f : ∀ z : ProjFiber L Q y,
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk z.1)) :
    fiberRho H r hV hyV h f = hodgeℳStalkSplitEquiv H r hV hyV
      (hodgeℳAct H r y h.1 ((hodgeℳStalkSplitEquiv H r hV hyV).symm f)) :=
  rfl

theorem fiberRho_one (f : ∀ z : ProjFiber L Q y,
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk z.1)) :
    fiberRho H r hV hyV 1 f = f := by
  rw [fiberRho_apply, OneMemClass.coe_one, map_one, Module.End.one_eq_id, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply]

theorem fiberRho_mul (g h : L.H₁) (f : ∀ z : ProjFiber L Q y,
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk z.1)) :
    fiberRho H r hV hyV (g * h) f = fiberRho H r hV hyV g (fiberRho H r hV hyV h f) := by
  rw [fiberRho_apply, fiberRho_apply, fiberRho_apply, Subgroup.coe_mul, map_mul,
    Module.End.mul_eq_comp, LinearMap.comp_apply, LinearEquiv.symm_apply_apply]

/-- `fiberRho h f` at `w = h • z` is `fiberActMap` applied to `f z`. -/
theorem fiberRho_eq_fiberActMap (h : L.H₁) (f : ∀ z : ProjFiber L Q y,
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk z.1)) (z w : ProjFiber L Q y)
    (hzw : (L.σY' h.1⁻¹).asIso.hom w.1 = z.1) :
    fiberRho H r hV hyV h f w = fiberActMap H (2 * r.1 + 1) hV h.1
      ⟨z.1, projFiber_mem_preimage hyV z⟩ ⟨w.1, projFiber_mem_preimage hyV w⟩ hzw (f z) := by
  rw [fiberRho_apply]
  have := hodgeℳSplit_act H r hV hyV h.1 ((hodgeℳStalkSplitEquiv H r hV hyV).symm f) z w hzw
  rw [LinearEquiv.apply_symm_apply] at this
  exact this

theorem fiberRho_loc (h : L.H₁) (f f' : ∀ z : ProjFiber L Q y,
    AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
      ((hodgeℳY H (2 * r.1 + 1)).presheaf.stalk z.1)) (z w : ProjFiber L Q y)
    (hzw : (fiberH₁Action (Q := Q) y).smul h z = w) (hf : f z = f' z) :
    fiberRho H r hV hyV h f w = fiberRho H r hV hyV h f' w := by
  rw [fiberRho_eq_fiberActMap H r hV hyV h f z w (fiber_smul_inv_eq h hzw),
    fiberRho_eq_fiberActMap H r hV hyV h f' z w (fiber_smul_inv_eq h hzw), hf]

theorem stalkAction_comp_subtype (h : L.H₁) :
    stalkAction y ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype) h =
      stalkAction y (H.ρℳ_O (2 * r.1 + 1)) h.1 :=
  rfl

theorem hodgeℳAct_subtype (h : L.H₁)
    (x : AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)) :
    adicCompletionAction (maximalIdeal ((quotient L.σY').presheaf.stalk y))
        (stalkAction y ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype)) h x =
      hodgeℳAct H r y h.1 x := by
  change AdicCompletion.map _ (stalkAction y ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype) h) x =
    AdicCompletion.map _ (stalkAction y (H.ρℳ_O (2 * r.1 + 1)) h.1) x
  rw [stalkAction_comp_subtype]

theorem mem_invSub_iff_split (x : AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
      ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)) :
    hodgeℳStalkSplitEquiv H r hV hyV x ∈ invSub (fiberRho H r hV hyV) ↔
      x ∈ isotypicSubmodule L.H₁ (1 : L.H₁ →* (AdicCompletion
        (maximalIdeal ((quotient L.σY').presheaf.stalk y)) ((quotient L.σY').presheaf.stalk y))ˣ)
        (adicCompletionAction (maximalIdeal ((quotient L.σY').presheaf.stalk y))
          (stalkAction y ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype))) := by
  rw [mem_isotypicSubmodule_iff]
  refine ⟨fun hx h ↦ ?_, fun hx h ↦ ?_⟩
  · have := hx h
    rw [fiberRho_apply, LinearEquiv.symm_apply_apply] at this
    rw [MonoidHom.one_apply, Units.val_one, one_smul, hodgeℳAct_subtype]
    exact (hodgeℳStalkSplitEquiv H r hV hyV).injective this
  · rw [fiberRho_apply, LinearEquiv.symm_apply_apply]
    have := hx h
    rw [MonoidHom.one_apply, Units.val_one, one_smul, hodgeℳAct_subtype] at this
    exact congrArg (hodgeℳStalkSplitEquiv H r hV hyV) this

/-- `Ô(H.ℰ_O r)_y ≃+ invSub (fiberRho …)` via `hodgeℰStalkInvariantsEquiv` and the splitting. -/
def hodgeℰInvSubEquiv :
    AdicCompletion (maximalIdeal ((quotient L.σY').presheaf.stalk y))
        ((H.ℰ_O r).presheaf.stalk y) ≃+ invSub (fiberRho H r hV hyV) where
  toFun x := ⟨hodgeℳStalkSplitEquiv H r hV hyV ((hodgeℰStalkInvariantsEquiv H r hV hyV).1 x),
    (mem_invSub_iff_split H r hV hyV _).2 ((hodgeℰStalkInvariantsEquiv H r hV hyV).1 x).2⟩
  invFun f := (hodgeℰStalkInvariantsEquiv H r hV hyV).1.symm
    ⟨(hodgeℳStalkSplitEquiv H r hV hyV).symm f.1, (mem_invSub_iff_split H r hV hyV _).1 (by
      rw [LinearEquiv.apply_symm_apply]; exact f.2)⟩
  left_inv x := by
    simp only [LinearEquiv.symm_apply_apply, Subtype.coe_eta, LinearEquiv.symm_apply_apply]
  right_inv f := by
    apply Subtype.ext
    simp only [LinearEquiv.apply_symm_apply]
  map_add' a b := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add, AddMemClass.mk_add_mk]

theorem hodgeℰInvSubEquiv_apply (x : AdicCompletion
    (maximalIdeal ((quotient L.σY').presheaf.stalk y)) ((H.ℰ_O r).presheaf.stalk y)) :
    (hodgeℰInvSubEquiv H r hV hyV x).1 = hodgeℳStalkSplitEquiv H r hV hyV
      (AdicCompletion.map _ ((H.ℰ_O_incl r).stalkₗ y) x) := by
  change hodgeℳStalkSplitEquiv H r hV hyV ((hodgeℰStalkInvariantsEquiv H r hV hyV).1 x : _) = _
  rw [(hodgeℰStalkInvariantsEquiv H r hV hyV).2.1 x]

end FiberInduced

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
