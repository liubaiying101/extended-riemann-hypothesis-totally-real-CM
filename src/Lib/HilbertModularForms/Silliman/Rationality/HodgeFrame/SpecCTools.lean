module

public import Lib.General.Geometry.LineBundles
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Complex Spec Section Helpers (`SpecCTools`)

Small helper API for `Spec (.of ℂ)` structure-sheaf sections, empty-open subsingletons,
`LandsIn` preimage characterizations, and `fromUnitSpecℂ : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤) →ₗ[ℂ] ℂ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open New New.PointFn

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

/-- Canonical injection of `ℂ` into sections of `Spec (.of ℂ)` over any open `V`. -/
def toSpecℂ (V : (Spec (.of ℂ)).Opens) : ℂ →+* Γ(Spec (.of ℂ), V) :=
  ((Spec (.of ℂ)).presheaf.map (homOfLE le_top).op).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom

/-- Same canonical injection viewed in sections of `𝟙_ (Spec (.of ℂ)).Modules`. -/
abbrev toUnitSpecℂ (V : (Spec (.of ℂ)).Opens) (c : ℂ) : Γ(𝟙_ (Spec (.of ℂ)).Modules, V) :=
  toSpecℂ V c

lemma toUnitSpecℂ_add (V : (Spec (.of ℂ)).Opens) (a b : ℂ) :
    toUnitSpecℂ V (a + b) = toUnitSpecℂ V a + toUnitSpecℂ V b :=
  (toSpecℂ V).map_add a b

lemma toUnitSpecℂ_smul_top (V : (Spec (.of ℂ)).Opens) (c x : ℂ) :
    ((Spec (.of ℂ)).presheaf.map V.leTop.op).hom (toSpecℂ ⊤ c) • toUnitSpecℂ V x =
      toUnitSpecℂ V (c * x) := by
  have hmap : ((Spec (.of ℂ)).presheaf.map V.leTop.op).hom (toSpecℂ ⊤ c) =
      toSpecℂ V c := by
    change ((Spec (.of ℂ)).presheaf.map V.leTop.op).hom
        (((Spec (.of ℂ)).presheaf.map (𝟙 (op ⊤))).hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c)) = _
    rw [(Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]; rfl
  rw [hmap]
  exact ((toSpecℂ V).map_mul c x).symm

/-- Inverse identification `Γ(Spec (.of ℂ), ⊤) →+* ℂ` via `Scheme.ΓSpecIso`. -/
def fromSpecℂTop : Γ(Spec (.of ℂ), ⊤) →+* ℂ :=
  (Scheme.ΓSpecIso (.of ℂ)).hom.hom

lemma fromSpecℂTop_toSpecℂ (c : ℂ) : fromSpecℂTop (toSpecℂ ⊤ c) = c := by
  change (Scheme.ΓSpecIso (.of ℂ)).hom.hom
    (((Spec (.of ℂ)).presheaf.map (𝟙 (op ⊤))).hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c)) = c
  rw [(Spec (.of ℂ)).presheaf.map_id (op ⊤), CommRingCat.id_apply]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of ℂ)) c

lemma toSpecℂ_bot_subsingleton {V : (Spec (.of ℂ)).Opens} (hV : ¬ Nonempty V) :
    Subsingleton Γ(Spec (.of ℂ), V) := by
  have hbot : V = ⊥ := eq_bot_iff.mpr fun x hx ↦ False.elim (hV ⟨⟨x, hx⟩⟩)
  subst hbot
  have hterm : Limits.IsTerminal ((Spec (.of ℂ)).presheaf.obj (op ⊥)) :=
    (Spec (.of ℂ)).sheaf.isTerminalOfEmpty
  let φ : CommRingCat.of PUnit.{1} ⟶ (Spec (.of ℂ)).presheaf.obj (op ⊥) :=
    hterm.from (CommRingCat.of PUnit.{1})
  have hp : (0 : PUnit.{1}) = (1 : PUnit.{1}) := rfl
  exact subsingleton_of_zero_eq_one ((map_zero φ.hom).symm.trans ((congrArg φ.hom hp).trans
    (map_one φ.hom)))

lemma landsIn_iff_preimage_eq_top {X : Scheme.{0}} (e : Spec (.of ℂ) ⟶ X) (W : X.Opens) :
    New.LandsIn e W ↔ e ⁻¹ᵁ W = ⊤ :=
  ⟨fun hW ↦ top_unique fun x _ ↦ hW (Set.mem_univ x),
   fun htop x _ ↦ by change x ∈ e ⁻¹ᵁ W; rw [htop]; trivial⟩

lemma preimage_isEmpty_of_not_landsIn {X : Scheme.{0}} (e : Spec (.of ℂ) ⟶ X) (W : X.Opens)
    (hW : ¬ New.LandsIn e W) : ¬ Nonempty (e ⁻¹ᵁ W) := by
  intro ⟨⟨x, hx⟩⟩
  exact hW fun y _ ↦ (Subsingleton.elim y x) ▸ hx

lemma toSpecℂ_ofSection {X : Scheme.{0}} (e : Spec (.of ℂ) ⟶ X) {W : X.Opens}
    (hW : New.LandsIn e W) (a : Γ(X, W)) :
    toSpecℂ (e ⁻¹ᵁ W) (ofSection a (.of ℂ) e) = (e.app W).hom a := by
  have h_le : ⊤ ≤ e ⁻¹ᵁ W := ((landsIn_iff_preimage_eq_top e W).mp hW).ge
  have hof : ofSection a (.of ℂ) e =
      (Scheme.ΓSpecIso (.of ℂ)).hom.hom ((e.appLE W ⊤ h_le).hom a) := by
    rw [ofSection_eq hW]; rfl
  rw [hof, toSpecℂ, RingHom.comp_apply, Iso.hom_inv_id_apply]
  change ((Spec (.of ℂ)).presheaf.map (homOfLE le_top).op).hom
    (((Spec (.of ℂ)).presheaf.map (homOfLE h_le).op).hom ((e.app W).hom a)) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp,
    Subsingleton.elim (homOfLE (le_refl (e ⁻¹ᵁ W))) (𝟙 _), op_id,
    (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]

lemma baseRingToGlobalSections_specC (c : ℂ) :
    Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c = toSpecℂ ⊤ c := by
  have h1 := ConcreteCategory.congr_hom
    (Scheme.baseRingToStructurePresheaf_app_top ℂ (Spec (.of ℂ))) c
  rw [Scheme.baseRingToStructurePresheaf_Spec_app_apply] at h1
  exact h1.symm

/-- `ℂ`-linear evaluation of global sections of `𝟙_ (Spec (.of ℂ)).Modules` into `ℂ`. -/
def fromUnitSpecℂ : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤) →ₗ[ℂ] ℂ where
  toFun x := fromSpecℂTop (Scheme.Modules.structureSheafSectionsBaseLinearEquiv ℂ (Spec (.of ℂ)) x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' c x := by
    let _ : Algebra ℂ Γ(Spec (.of ℂ), ⊤) :=
      (((Spec (.of ℂ)).baseRingToStructurePresheaf ℂ).app (op ⊤)).hom.toAlgebra
    rw [RingHom.id_apply, LinearEquiv.map_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    have h1 : (((Spec (.of ℂ)).baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c = toSpecℂ ⊤ c := by
      rw [Scheme.baseRingToStructurePresheaf_Spec_app_apply]; rfl
    rw [h1, map_mul, fromSpecℂTop_toSpecℂ]
    rfl

lemma fromUnitSpecℂ_apply (x : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) :
    fromUnitSpecℂ x = fromSpecℂTop (Scheme.Modules.structureSheafSectionsBaseLinearEquiv ℂ (Spec (.of ℂ)) x) :=
  rfl

lemma fromUnitSpecℂ_toSpecℂ_smul (c : ℂ) (x : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) :
    fromUnitSpecℂ ((toSpecℂ ⊤ c : Γ(Spec (.of ℂ), ⊤)) • x) = c * fromUnitSpecℂ x := by
  rw [← baseRingToGlobalSections_specC c, ← Scheme.Modules.base_smul_globalSections]
  exact fromUnitSpecℂ.map_smul c x

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
