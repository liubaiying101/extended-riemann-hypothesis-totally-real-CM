module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.ThetaNullTriv
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgePowEval
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Canonical Power Basis Sections on `Spec (.of ℂ)` (`CanPowSections`)

Helper lemmas for `1 : Γ((𝟙_ (InvertibleSheaf (Spec (.of ℂ)))).obj, ⊤)`, uniqueness of
multiples of `thetaNullCanPowSection`, `ℂ`-linearity of module hom applications, and
pullback of `a • x` along complex points.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped Classical

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

/-- Canonical global section `1` of the monoidal unit invertible sheaf on `Spec (.of ℂ)`. -/
def unitOneℂ : Γ((𝟙_ (InvertibleSheaf (Spec (.of ℂ)))).obj, ⊤) :=
  (1 : Γ(Spec (.of ℂ), ⊤))

lemma fromUnitSpecℂ_unitOneℂ :
    fromUnitSpecℂ (unitOneℂ : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) = 1 := by
  rw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
  change fromSpecℂTop (1 : Γ(Spec (.of ℂ), ⊤)) = 1
  exact map_one _

lemma tensorPowUnitIso_hom_sectionTensorPow_one (k : ℕ) :
    ((TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).hom.hom.app ⊤)
        (sectionTensorPow (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) k unitOneℂ) =
      unitOneℂ := by
  induction k with
  | zero =>
    rw [TauCeti.tensorPowUnitIso_zero, sectionTensorPow_zero]
    change Scheme.Modules.Hom.app (𝟙 (𝟙_ (Spec (.of ℂ)).Modules)) ⊤ unitOneℂ = unitOneℂ
    rw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  | succ k ih =>
    rw [TauCeti.tensorPowUnitIso_succ_hom, ObjectProperty.FullSubcategory.comp_hom,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    change ((TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).hom.hom.app ⊤)
        (((λ_ (TauCeti.tensorPow (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) k).obj).hom.app ⊤)
          (Scheme.Modules.tmulRight (𝟙_ (Spec (.of ℂ)).Modules)
            (sectionTensorPow (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) k unitOneℂ) unitOneℂ)) =
      unitOneℂ
    erw [Scheme.Modules.leftUnitor_hom_app_tmulRight]
    change ((TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).hom.hom.app ⊤)
        ((1 : Γ(Spec (.of ℂ), ⊤)) •
          sectionTensorPow (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) k unitOneℂ) = unitOneℂ
    rw [one_smul, ih]

lemma invertIso_app_cancel {Y : Scheme.{0}} {M₁ M₂ : InvertibleSheaf Y}
    (e : M₁ ≅ M₂) (W : Y.Opens) (x : Γ(M₁.obj, W)) :
    e.inv.hom.app W (e.hom.hom.app W x) = x := by
  have hcomp : e.hom.hom ≫ e.inv.hom = 𝟙 M₁.obj := congrArg (·.hom) e.hom_inv_id
  have happ := congrArg (fun φ : M₁.obj ⟶ M₁.obj ↦ φ.app W x) hcomp
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using happ

lemma invertIso_app_cancel' {Y : Scheme.{0}} {M₁ M₂ : InvertibleSheaf Y}
    (e : M₁ ≅ M₂) (W : Y.Opens) (x : Γ(M₂.obj, W)) :
    e.hom.hom.app W (e.inv.hom.app W x) = x :=
  invertIso_app_cancel e.symm W x

lemma tensorPowUnitIso_inv_one (k : ℕ) :
    ((TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).inv.hom.app ⊤) unitOneℂ =
      sectionTensorPow (𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) k unitOneℂ := by
  have h := congrArg
    ((TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).inv.hom.app ⊤)
    (tensorPowUnitIso_hom_sectionTensorPow_one k).symm
  exact h.trans (invertIso_app_cancel _ ⊤ _)

lemma thetaNullCanPowSection_eq_iso {S : Scheme.{0}} {T : Type}
    (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ)
    (k : ℕ) :
    let L₀ := (InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)
    let iso : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅
        (InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L₀ k) :=
      (TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).symm ≪≫
        TauCeti.tensorPowMapIso (thetaNullFiberIso π q hθ) k ≪≫
        (monoidalTensorPowIso (InvertibleSheaf.pullback q) L₀ k).symm
    thetaNullCanPowSection π q hθ k = iso.hom.hom.app ⊤ unitOneℂ := by
  intro L₀ iso
  change thetaNullCanPowSection π q hθ k =
    ((monoidalTensorPowIso (InvertibleSheaf.pullback q) L₀ k).inv.hom.app ⊤)
      ((TauCeti.tensorPowMapIso (thetaNullFiberIso π q hθ) k).hom.hom.app ⊤
        (((TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).inv.hom.app ⊤)
          unitOneℂ))
  rw [tensorPowUnitIso_inv_one, tensorPowMapIso_hom_app_sectionTensorPow]
  dsimp only [thetaNullCanPowSection]
  congr 2
  dsimp only [thetaNullFiberIso, ObjectProperty.isoMk]
  erw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app]
  have hsec : (((((InvertibleSheaf.pullback q).obj L₀).obj.sectionsEquivTop).symm
      (thetaNullFiberBasis π q hθ)).eval (op ⊤)) = thetaNullFiberBasis π q hθ :=
    ((((InvertibleSheaf.pullback q).obj L₀).obj.sectionsEquivTop_apply _).symm).trans
      ((((InvertibleSheaf.pullback q).obj L₀).obj.sectionsEquivTop.apply_symm_apply _))
  change _ = (1 : Γ(Spec (.of ℂ), ⊤)) •
    (((((InvertibleSheaf.pullback q).obj L₀).obj.sectionsEquivTop).symm
      (thetaNullFiberBasis π q hθ)).eval (op ⊤))
  rw [hsec]
  erw [one_smul]

lemma thetaNullCanPowSection_ne_zero {S : Scheme.{0}} {T : Type}
    (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ)
    (k : ℕ) :
    thetaNullCanPowSection π q hθ k ≠ 0 := by
  let L₀ := (InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)
  let iso : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅
      (InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L₀ k) :=
    (TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).symm ≪≫
      TauCeti.tensorPowMapIso (thetaNullFiberIso π q hθ) k ≪≫
      (monoidalTensorPowIso (InvertibleSheaf.pullback q) L₀ k).symm
  rw [thetaNullCanPowSection_eq_iso π q hθ k]
  intro h0
  have h1 := congrArg (iso.inv.hom.app ⊤) h0
  rw [invertIso_app_cancel iso ⊤ unitOneℂ, map_zero] at h1
  have h1' : (1 : Γ(Spec (.of ℂ), ⊤)) = 0 := h1
  exact one_ne_zero h1'

lemma exists_unique_smul_thetaNullCanPowSection {S : Scheme.{0}} {T : Type}
    (π : S ⟶ ProjSpace T) (q : Spec (.of ℂ) ⟶ S)
    {θ : T → ℂ} (hθ : ((ProjSpace.hyperplaneBundle T).pull π).IsHomogeneousCoords q θ)
    (k : ℕ)
    (y : Γ(((InvertibleSheaf.pullback q).obj
      (TauCeti.tensorPow ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)) k)).obj, ⊤)) :
    letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj
      (TauCeti.tensorPow ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)) k)).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    ∃! c : ℂ, y = c • thetaNullCanPowSection π q hθ k := by
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback q).obj
    (TauCeti.tensorPow ((InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)) k)).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let L₀ := (InvertibleSheaf.pullback π).obj (projSpaceTwistingSheafOne T)
  let iso : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅
      (InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L₀ k) :=
    (TauCeti.tensorPowUnitIso (C := InvertibleSheaf (Spec (.of ℂ))) k).symm ≪≫
      TauCeti.tensorPowMapIso (thetaNullFiberIso π q hθ) k ≪≫
      (monoidalTensorPowIso (InvertibleSheaf.pullback q) L₀ k).symm
  let c : ℂ := fromUnitSpecℂ (iso.inv.hom.app ⊤ y)
  have hc_main : y = c • thetaNullCanPowSection π q hθ k := by
    let _ : Module ℂ Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    have h_to_inv : toUnitSpecℂ ⊤ c = iso.inv.hom.app ⊤ y := by
      dsimp only [c]
      rw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
      change ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
        ((Scheme.ΓSpecIso (.of ℂ)).inv.hom ((Scheme.ΓSpecIso (.of ℂ)).hom.hom (iso.inv.hom.app ⊤ y))) =
        iso.inv.hom.app ⊤ y
      rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id,
        (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]
      exact (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id_apply _
    have h_to_smul : toUnitSpecℂ ⊤ c =
        Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c • unitOneℂ := by
      change toSpecℂ ⊤ c = Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c *
        (1 : Γ(Spec (.of ℂ), ⊤))
      rw [mul_one, baseRingToGlobalSections_specC]
    have hc_eq : iso.inv.hom.app ⊤ y =
        Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c • unitOneℂ :=
      h_to_inv.symm.trans h_to_smul
    have h3 := congrArg (iso.hom.hom.app ⊤) hc_eq
    rw [invertIso_app_cancel' iso ⊤ y] at h3
    have h4 : (iso.hom.hom.app ⊤)
        (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c • unitOneℂ) =
        c • thetaNullCanPowSection π q hθ k := by
      rw [iso.hom.hom.app_smul, ← Scheme.Modules.base_smul_globalSections,
        ← thetaNullCanPowSection_eq_iso]
    exact h3.trans h4
  refine ⟨c, hc_main, fun c' hc' ↦ ?_⟩
  have h_sub : (c - c') • thetaNullCanPowSection π q hθ k = 0 := by
    rw [sub_smul, sub_eq_zero, ← hc']; exact hc_main.symm
  rcases smul_eq_zero.mp h_sub with hcc | hnz
  · exact (sub_eq_zero.mp hcc).symm
  · exact absurd hnz (thetaNullCanPowSection_ne_zero π q hθ k)

lemma hom_app_smul_specC {M₁ M₂ : (Spec (.of ℂ)).Modules} (f : M₁ ⟶ M₂) (c : ℂ) (x : Γ(M₁, ⊤)) :
    letI : Module ℂ Γ(M₁, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) M₁
    letI : Module ℂ Γ(M₂, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) M₂
    f.app ⊤ (c • x) = c • f.app ⊤ x := by
  let _ : Module ℂ Γ(M₁, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) M₁
  let _ : Module ℂ Γ(M₂, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) M₂
  rw [Scheme.Modules.base_smul_globalSections ℂ (Spec (.of ℂ)) M₁ c x, f.app_smul,
    ← Scheme.Modules.base_smul_globalSections]

lemma pullbackSectionsLE_smul_ofSection {S : Scheme.{0}} (M : S.Modules)
    {W : S.Opens} (q : Spec (.of ℂ) ⟶ S) (hWq : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ W)
    (a : Γ(S, W)) (x : Γ(M, W)) :
    letI : Module ℂ Γ((Scheme.Modules.pullback q).obj M, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    q.pullbackSectionsLE M W ⊤ hWq (a • x) =
      ofSection a (.of ℂ) q • q.pullbackSectionsLE M W ⊤ hWq x := by
  let _ : Module ℂ Γ((Scheme.Modules.pullback q).obj M, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  have hland : New.LandsIn q W := (landsIn_iff_preimage_eq_top q W).mpr (top_le_iff.mp hWq)
  have hspec : (q.appLE W ⊤ hWq).hom a =
      Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) (ofSection a (.of ℂ) q) := by
    have h1 := toSpecℂ_ofSection q hland a
    have h2 := congrArg (fun y ↦ ((Spec (.of ℂ)).presheaf.map (homOfLE hWq).op).hom y) h1
    change ((Spec (.of ℂ)).presheaf.map (homOfLE hWq).op).hom
        (((Spec (.of ℂ)).presheaf.map (homOfLE le_top).op).hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom _)) =
      (q.appLE W ⊤ hWq).hom a at h2
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp,
      Subsingleton.elim (homOfLE (le_trans hWq le_top)) (homOfLE le_top)] at h2
    exact h2.symm.trans (baseRingToGlobalSections_specC (ofSection a (.of ℂ) q)).symm
  rw [(q.pullbackSectionsLE M W ⊤ hWq).map_smulₛₗ a x]
  change (q.appLE W ⊤ hWq).hom a • q.pullbackSectionsLE M W ⊤ hWq x = _
  rw [hspec, ← Scheme.Modules.base_smul_globalSections]

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
