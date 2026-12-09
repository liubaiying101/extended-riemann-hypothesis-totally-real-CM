module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedPointEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.RingFiberLoc

/-!
# Completed-Stalk Automorphism Maps

For a scheme automorphism `f : Y ⟶ Y` with `f w = z`:
1. `stalkAutAdic f h : Ô_{Y,z} ≃+* Ô_{Y,w}` (`formalCuspRingEquivOfAut` with identity charts), with
   `formalCuspRingEquivOfAut_eq` expressing every chart transport through it.
2. `stalkAutAdic_of`, `stalkAutAdic_germ`: values on `AdicCompletion.of` and on germs.
3. `stalkAutAdic_comp_adicFiberMap`: compatibility with completed fiber maps `Ô_{X,y} → Ô_{Y,z}`
   along any `π : Y ⟶ X` with `f ≫ π = π`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section FiberAutRing

variable {Y : Scheme.{0}}

/-- Completed-stalk ring isomorphism `Ô_{Y,z} ≃+* Ô_{Y,w}` induced by an automorphism `f` with
`f w = z`. -/
def stalkAutAdic (f : Y ⟶ Y) [IsIso f] {z w : Y} (h : f w = z) :
    AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+*
      AdicCompletion (maximalIdeal (Y.presheaf.stalk w)) (Y.presheaf.stalk w) :=
  formalCuspRingEquivOfAut f h (RingEquiv.refl _) (RingEquiv.refl _)

theorem formalCuspRingEquivOfAut_eq (f : Y ⟶ Y) [IsIso f] {z₁ z₂ : Y} (hz : f z₁ = z₂)
    {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂]
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₁)) (Y.presheaf.stalk z₁) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂) ≃+* T₂)
    (t : T₂) :
    formalCuspRingEquivOfAut f hz e₁ e₂ t = e₁ (stalkAutAdic f hz (e₂.symm t)) :=
  rfl

private theorem formalCuspRingEquivOfAut_of' (f : Y ⟶ Y) [IsIso f]
    {z₁ z₂ : Y} (hz : f z₁ = z₂) {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂]
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₁)) (Y.presheaf.stalk z₁) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂) ≃+* T₂)
    (r : Y.presheaf.stalk z₂) :
    formalCuspRingEquivOfAut f hz e₁ e₂ (e₂ (AdicCompletion.of (maximalIdeal _) _ r)) =
      e₁ (AdicCompletion.of (maximalIdeal _) _
        ((eqToHom (congrArg Y.presheaf.stalk hz.symm) ≫ f.stalkMap z₁).hom r)) := by
  dsimp only [formalCuspRingEquivOfAut, RingEquiv.trans_apply]
  rw [e₂.symm_apply_apply]
  congr 1

theorem stalkAutAdic_of (f : Y ⟶ Y) [IsIso f] {z w : Y} (h : f w = z) (r : Y.presheaf.stalk z) :
    stalkAutAdic f h (AdicCompletion.of (maximalIdeal _) _ r) =
      AdicCompletion.of (maximalIdeal _) _
        ((eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap w).hom r) :=
  formalCuspRingEquivOfAut_of' f h (RingEquiv.refl _) (RingEquiv.refl _) r

theorem stalkAutAdic_germ (f : Y ⟶ Y) [IsIso f] {W : Y.Opens} {z w : Y} (h : f w = z)
    (hzW : z ∈ W) (b : Γ(Y, W)) :
    stalkAutAdic f h (AdicCompletion.of (maximalIdeal _) _ (Y.presheaf.germ W z hzW b)) =
      AdicCompletion.of (maximalIdeal _) _
        (Y.presheaf.germ (f ⁻¹ᵁ W) w (show f w ∈ W from h ▸ hzW) (f.app W b)) := by
  rw [stalkAutAdic_of]
  congr 1
  change f.stalkMap w ((eqToHom (congrArg Y.presheaf.stalk h.symm)) (Y.presheaf.germ W z hzW b)) = _
  rw [stalk_eqToHom_germ h.symm hzW b, Scheme.Hom.germ_stalkMap_apply]

private theorem stalkMap_comp_eqToHom_apply {X : Scheme.{0}} (f : Y ⟶ Y) (π₁ π₂ : Y ⟶ X)
    (h₁₂ : f ≫ π₁ = π₂) {y : X} {z w : Y} (h : f w = z) (hz : π₁ z = y) (hw : π₂ w = y)
    (r : X.presheaf.stalk y) :
    (eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap w).hom
        ((eqToHom (congrArg X.presheaf.stalk hz.symm) ≫ π₁.stalkMap z).hom r) =
      (eqToHom (congrArg X.presheaf.stalk hw.symm) ≫ π₂.stalkMap w).hom r := by
  subst h₁₂ h hw
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, Scheme.Hom.stalkMap_comp]
  rfl

theorem maximalIdeal_le_comap_stalkMap {X : Scheme.{0}} (π : Y ⟶ X) {y : X} {z : Y}
    (hz : π z = y) :
    maximalIdeal (X.presheaf.stalk y) ≤
      (maximalIdeal (Y.presheaf.stalk z)).comap
        (eqToHom (congrArg X.presheaf.stalk hz.symm) ≫ π.stalkMap z).hom := fun a ha ↦ by
  subst hz
  change π.stalkMap z a ∈ maximalIdeal (Y.presheaf.stalk z)
  rw [mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu ↦ (mem_maximalIdeal a).mp ha (isUnit_of_map_unit (π.stalkMap z).hom a hu)

instance isLocalHom_eqToHom_stalkMap {X : Scheme.{0}} (π : Y ⟶ X) {y : X} {z : Y}
    (hz : π z = y) : IsLocalHom (eqToHom (congrArg X.presheaf.stalk hz.symm) ≫ π.stalkMap z).hom := by
  subst hz
  rw [eqToHom_refl, Category.id_comp]
  infer_instance

/-- Completed fiber map `Ô_{X,y} →+* Ô_{Y,z}` along `π` with `π z = y`. -/
def adicFiberMap {X : Scheme.{0}} (π : Y ⟶ X) {y : X} {z : Y} (hz : π z = y) :
    AdicCompletion (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y) →+*
      AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) :=
  adicMapOfComap _ _ (eqToHom (congrArg X.presheaf.stalk hz.symm) ≫ π.stalkMap z).hom
    (maximalIdeal_le_comap_stalkMap π hz)

theorem adicFiberMap_of {X : Scheme.{0}} (π : Y ⟶ X) {y : X} {z : Y} (hz : π z = y)
    (r : X.presheaf.stalk y) :
    adicFiberMap π hz (AdicCompletion.of _ _ r) =
      AdicCompletion.of _ _ ((eqToHom (congrArg X.presheaf.stalk hz.symm) ≫ π.stalkMap z).hom r) :=
  adicMapOfComap_of _ _ _ _ r

theorem adicFiberMap_comp_algebraMap {X : Scheme.{0}} (π : Y ⟶ X) {y : X} {z : Y} (hz : π z = y) :
    (adicFiberMap π hz).comp (algebraMap (X.presheaf.stalk y) _) =
      (algebraMap (Y.presheaf.stalk z) _).comp
        (eqToHom (congrArg X.presheaf.stalk hz.symm) ≫ π.stalkMap z).hom :=
  RingHom.ext fun r ↦ adicFiberMap_of π hz r

/-- `stalkAutAdic f h ∘ adicFiberMap π hz = adicFiberMap π hw` whenever `f ≫ π = π`. -/
theorem stalkAutAdic_comp_adicFiberMap {X : Scheme.{0}} (π : Y ⟶ X) (f : Y ⟶ Y) [IsIso f]
    (hfπ : f ≫ π = π) {y : X} {z w : Y} (h : f w = z) (hz : π z = y) (hw : π w = y)
    [IsNoetherianRing (X.presheaf.stalk y)] [IsNoetherianRing (Y.presheaf.stalk w)]
    (a : AdicCompletion (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y)) :
    stalkAutAdic f h (adicFiberMap π hz a) = adicFiberMap π hw a := by
  let ψ : X.presheaf.stalk y →+* Y.presheaf.stalk w :=
    (eqToHom (congrArg X.presheaf.stalk hw.symm) ≫ π.stalkMap w).hom
  have hψ : ∀ r, (eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap w).hom
      ((eqToHom (congrArg X.presheaf.stalk hz.symm) ≫ π.stalkMap z).hom r) = ψ r :=
    stalkMap_comp_eqToHom_apply f π π hfπ h hz hw
  let φ₁ := (stalkAutAdic f h).toRingHom.comp (adicFiberMap π hz)
  let φ₂ := adicFiberMap π hw
  have h₁ : φ₁.comp (algebraMap (X.presheaf.stalk y) _) =
      (algebraMap (Y.presheaf.stalk w) _).comp ψ := RingHom.ext fun r ↦ by
    change stalkAutAdic f h (adicFiberMap π hz (AdicCompletion.of _ _ r)) = _
    rw [adicFiberMap_of, stalkAutAdic_of, hψ]
    rfl
  have h₂ : φ₂.comp (algebraMap (X.presheaf.stalk y) _) =
      (algebraMap (Y.presheaf.stalk w) _).comp ψ := adicFiberMap_comp_algebraMap π hw
  have : IsLocalHom (φ₁.comp (algebraMap (X.presheaf.stalk y) _)) := by rw [h₁]; infer_instance
  have : IsLocalHom (φ₂.comp (algebraMap (X.presheaf.stalk y) _)) := by rw [h₂]; infer_instance
  have heq : φ₁ = φ₂ := adicCompletion_localRingHom_ext φ₁ φ₂ fun r ↦ by
    have e₁ := RingHom.congr_fun h₁ r
    have e₂ := RingHom.congr_fun h₂ r
    exact e₁.trans e₂.symm
  exact RingHom.congr_fun heq a

end FiberAutRing

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
