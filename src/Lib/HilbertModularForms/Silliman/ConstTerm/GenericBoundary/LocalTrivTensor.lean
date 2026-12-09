module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspSkyscraperProd
public import Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary.PullbackTrivAlong
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSectionsPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectionFormulaTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FactorHomGerm
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.Modules.Localization
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Local Trivialization Formula for `bdryEvalO_gen` (`BdryLocalEval`)

Abstract sheaf-theoretic lemmas comparing `bdryEvalO_gen` at a cusp `c` against evaluation of a
locally trivialized section `localTrivSection V' ℒ ℰ eV' q s : Γ(ℰ, V')` on a trivializing open
`V' ⊇ range (sec c)`:
1. `exists_basicOpen_trivialization`: every point `x` in an affine open `V` has a basic open
   `Y.basicOpen a ≤ V` on which `ℒ` is trivial.
2. `pullbackTensorPowTrivialIso_eq_pullbackPowUnitIso`: identifies `pullbackTensorPowTrivialIso`
   with `pullbackPowUnitIso`.
3. `trivTensorMor`, `trivTensorMor_pullbackTrivAlong`, `trivTensorMor_change_triv_app_top`, and
   `localTrivSection`.
4. `bdryEvalO_gen_eval_out_eq_local`: evaluates `(bdryEvalO_gen ... q s).1 c.1.out` as
   `u_bdry ^ q * factorEval V' (localTrivSection V' ℒ ℰ eV' q s)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.HasseOdd
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section LocalTrivHelpers

/-- Every point `x` in an affine open `V` lies in a basic open `Y.basicOpen a ≤ V` on which `ℒ`
admits an `InvertibleSheaf` trivialization. -/
theorem exists_basicOpen_trivialization {Y : Scheme.{0}} (ℒ : InvertibleSheaf Y)
    {V : Y.Opens} (hV : IsAffineOpen V) {x : Y} (hxV : x ∈ V) :
    ∃ a : Γ(Y, V), x ∈ Y.basicOpen a ∧
      Nonempty ((InvertibleSheaf.pullback (Y.basicOpen a).ι).obj ℒ ≅
        InvertibleSheaf.trivial (Y.basicOpen a).toScheme) := by
  obtain ⟨W, eW, hxW⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj x
  obtain ⟨a, haW, hxa⟩ := hV.exists_basicOpen_le (V := W) ⟨x, hxW⟩ hxV
  let eW_inv : (InvertibleSheaf.pullback W.ι).obj ℒ ≅ InvertibleSheaf.trivial W.toScheme :=
    ObjectProperty.isoMk _
      (eqToIso (InvertibleSheaf.pullback_obj_obj W.ι ℒ) ≪≫
        ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app ℒ.obj).symm ≪≫
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict eW).symm ≪≫
        (InvertibleSheaf.trivialObjIsoUnit W.toScheme).symm)
  exact ⟨a, hxa, ⟨pullbackTrivAlong (Y.homOfLE haW) W.ι (Y.basicOpen a).ι (Y.homOfLE_ι haW) eW_inv⟩⟩

/-- `pullbackTensorPowTrivialIso` and `pullbackPowUnitIso` coincide for all `q : ℕ`. -/
theorem pullbackTensorPowTrivialIso_eq_pullbackPowUnitIso {Z Y : Scheme.{0}} (i : Z ⟶ Y)
    (ℒ : InvertibleSheaf Y) (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z)
    (q : ℕ) :
    (pullbackTensorPowTrivialIso i ℒ e0 q).hom = (pullbackPowUnitIso i e0 q).hom := by
  induction q with
  | zero =>
    rw [pullbackPowUnitIso_zero_hom]
    have h0 : (pullback i).map
        (eqToHom ((InvertibleSheaf.tensorPow_obj ℒ 0).trans (TauCeti.tensorPow_zero ℒ.obj))) = 𝟙 _ :=
      (pullback i).map_id _
    rw [h0, Category.id_comp]
    simp only [pullbackTensorPowTrivialIso, pullbackTensorPowIso,
      InvertibleSheaf.tensorPowTrivialIso_def, TauCeti.tensorPowMapIso_hom,
      TauCeti.tensorPowMap_zero, TauCeti.tensorPowUnitIso_zero, Iso.trans_hom,
      Functor.mapIso_hom, ObjectProperty.ι_map, Iso.refl_hom, eqToIso.hom,
      Category.assoc, Category.id_comp, Iso.symm_hom, Iso.inv_hom_id]
    rfl
  | succ q ih =>
    rw [pullbackPowUnitIso_succ_hom, ← ih]
    have hs : (pullback i).map
        (eqToHom ((InvertibleSheaf.tensorPow_obj ℒ (q + 1)).trans
          ((TauCeti.tensorPow_succ ℒ.obj q).trans
            (congrArg (ℒ.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj ℒ q).symm)))) = 𝟙 _ :=
      (pullback i).map_id _
    rw [hs, Category.id_comp]
    have h_inv_succ : (TauCeti.tensorPowMapIso e0 (q + 1)).hom ≫
        ((InvertibleSheaf.tensorPowTrivialIso Z (q + 1)).hom ≫
          (InvertibleSheaf.trivialIsoTensorUnit Z).hom) =
        ((e0.hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z).hom) ⊗ₘ
          ((TauCeti.tensorPowMapIso e0 q).hom ≫
            ((InvertibleSheaf.tensorPowTrivialIso Z q).hom ≫
              (InvertibleSheaf.trivialIsoTensorUnit Z).hom))) ≫
          (λ_ (𝟙_ (InvertibleSheaf Z))).hom := by
      simp only [InvertibleSheaf.tensorPowTrivialIso_def, TauCeti.tensorPowMapIso_hom,
        TauCeti.tensorPowMap_succ, TauCeti.tensorPowUnitIso_succ, Iso.trans_hom, Iso.symm_hom,
        Category.assoc]
      rw [tensorHom_comp_tensorHom_assoc, ← leftUnitor_naturality, ← Category.assoc,
        ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      simp only [Category.assoc]
    have h_mod := congrArg (SheafOfModules.isInvertible Z).ι.map h_inv_succ
    simp only [pullbackTensorPowTrivialIso, pullbackTensorPowIso, Iso.trans_hom, asIso_hom,
      eqToIso.hom, Functor.mapIso_hom, Category.assoc]
    erw [tensorIso_hom]
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← (SheafOfModules.isInvertible Z).ι.map_comp,
      ← (SheafOfModules.isInvertible Z).ι.map_comp, h_mod,
      (SheafOfModules.isInvertible Z).ι.map_comp]
    change _ ≫ _ ≫ ((_ ⊗ₘ _) ≫ _) = _
    erw [tensorHom_comp_tensorHom_assoc]
    rfl

private lemma unitEndScalar_tensor {Z : Scheme.{0}}
    (φ ψ : (𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules) :
    unitEndScalar ((λ_ (𝟙_ Z.Modules)).inv ≫ (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ Z.Modules)).hom) =
      unitEndScalar φ * unitEndScalar ψ := by
  have heq : (λ_ (𝟙_ Z.Modules)).inv ≫ (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ Z.Modules)).hom = φ ≫ ψ := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality,
      unitors_inv_equal, unitors_equal, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  rw [heq, unitEndScalar_comp]

/-- Scalar ratio of `pullbackPowUnitIso` for two trivializations `e₁, e₂` of `f^* ℒ`. -/
theorem unitEndScalar_pullbackPowUnitIso_ratio {Z Y : Scheme.{0}} (f : Z ⟶ Y)
    {ℒ : InvertibleSheaf Y}
    (e₁ e₂ : (InvertibleSheaf.pullback f).obj ℒ ≅ InvertibleSheaf.trivial Z) (q : ℕ) :
    unitEndScalar ((pullbackPowUnitIso f e₁ q).inv ≫ (pullbackPowUnitIso f e₂ q).hom) =
      (trivAutUnit (e₁.symm ≪≫ e₂) : Γ(Z, ⊤)) ^ q := by
  induction q with
  | zero =>
    rw [pow_zero]
    have h0 : (pullbackPowUnitIso f e₁ 0).hom = (pullbackPowUnitIso f e₂ 0).hom := by
      rw [pullbackPowUnitIso_zero_hom, pullbackPowUnitIso_zero_hom]
    rw [← h0, Iso.inv_hom_id, unitEndScalar_id]
  | succ q ih =>
    rw [pow_succ', ← ih]
    let α₁ : (pullback f).obj ℒ.obj ≅ 𝟙_ Z.Modules :=
      eqToIso (InvertibleSheaf.pullback_obj_obj f ℒ).symm ≪≫
        (SheafOfModules.isInvertible Z).ι.mapIso (e₁ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)
    let α₂ : (pullback f).obj ℒ.obj ≅ 𝟙_ Z.Modules :=
      eqToIso (InvertibleSheaf.pullback_obj_obj f ℒ).symm ≪≫
        (SheafOfModules.isInvertible Z).ι.mapIso (e₂ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)
    have hα : α₁.inv ≫ α₂.hom = (trivIsoToUnitIso (e₁.symm ≪≫ e₂)).hom := by
      dsimp only [α₁, α₂, trivIsoToUnitIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
        Functor.mapIso_hom, Functor.mapIso_inv, eqToIso.hom, eqToIso.inv,
        ObjectProperty.ι_map, ObjectProperty.FullSubcategory.comp_hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hstep : (pullbackPowUnitIso f e₁ (q + 1)).inv ≫ (pullbackPowUnitIso f e₂ (q + 1)).hom =
        (λ_ (𝟙_ Z.Modules)).inv ≫
          ((α₁.inv ≫ α₂.hom) ⊗ₘ
            ((pullbackPowUnitIso f e₁ q).inv ≫ (pullbackPowUnitIso f e₂ q).hom)) ≫
          (λ_ (𝟙_ Z.Modules)).hom := by
      rw [← cancel_epi (pullbackPowUnitIso f e₁ (q + 1)).hom, Iso.hom_inv_id_assoc,
        pullbackPowUnitIso_succ_hom f e₁ q, pullbackPowUnitIso_succ_hom f e₂ q]
      change _ = (_ ≫ _ ≫ (α₁.hom ⊗ₘ (pullbackPowUnitIso f e₁ q).hom) ≫
        (λ_ (𝟙_ Z.Modules)).hom) ≫ _
      simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom_assoc,
        Iso.hom_inv_id_assoc]
      rfl
    rw [hstep, unitEndScalar_tensor, hα]
    rfl

/-- Trivializes the `ℒ^{⊗ q}` factor after pulling back `ℒ^{⊗ q} ⊗ ℰ` along `f : Z ⟶ Y`. -/
def trivTensorMor {Z Y : Scheme.{0}} (f : Z ⟶ Y) (ℒ : InvertibleSheaf Y) (ℰ : Y.Modules)
    (e : (InvertibleSheaf.pullback f).obj ℒ ≅ InvertibleSheaf.trivial Z) (q : ℕ) :
    (pullback f).obj ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ) ⟶ (pullback f).obj ℰ :=
  Functor.OplaxMonoidal.δ (pullback f) (TauCeti.tensorPow ℒ q).obj ℰ ≫
    ((pullbackPowUnitIso f e q).hom ⊗ₘ 𝟙 ((pullback f).obj ℰ)) ≫
    (λ_ ((pullback f).obj ℰ)).hom

/-- Changing trivialization from `e₁` to `e₂` scales `(trivTensorMor ... q).app ⊤` by
`(trivAutUnit (e₁.symm ≪≫ e₂)) ^ q`. -/
theorem trivTensorMor_change_triv_app_top {Z Y : Scheme.{0}} (f : Z ⟶ Y) (ℒ : InvertibleSheaf Y)
    (ℰ : Y.Modules) (e₁ e₂ : (InvertibleSheaf.pullback f).obj ℒ ≅ InvertibleSheaf.trivial Z)
    (q : ℕ) (x : Γ((pullback f).obj ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ), ⊤)) :
    (trivTensorMor f ℒ ℰ e₂ q).app ⊤ x =
      ((trivAutUnit (e₁.symm ≪≫ e₂) : Γ(Z, ⊤)) ^ q) • (trivTensorMor f ℒ ℰ e₁ q).app ⊤ x := by
  let φ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules :=
    (pullbackPowUnitIso f e₁ q).inv ≫ (pullbackPowUnitIso f e₂ q).hom
  let N := (pullback f).obj ℰ
  have hmor : trivTensorMor f ℒ ℰ e₂ q =
      trivTensorMor f ℒ ℰ e₁ q ≫ (λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom := by
    dsimp only [trivTensorMor, N, φ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc, Category.id_comp]
  have happ := congrArg (fun g : (pullback f).obj ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ) ⟶ N ↦
    g.app ⊤ x) hmor
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at happ
  refine happ.trans ?_
  rw [leftUnitor_whiskerRight_app_top φ N, unitEndScalar_pullbackPowUnitIso_ratio f e₁ e₂ q]

/-- Compatibility of `trivTensorMor` with `pullbackTrivAlong` for `p ≫ ι = ι'`. -/
theorem trivTensorMor_pullbackTrivAlong {Z Z' Y : Scheme.{0}} (p : Z' ⟶ Z) (ι : Z ⟶ Y)
    (ι' : Z' ⟶ Y) (hp : p ≫ ι = ι') (ℒ : InvertibleSheaf Y) (ℰ : Y.Modules)
    (e : (InvertibleSheaf.pullback ι).obj ℒ ≅ InvertibleSheaf.trivial Z) (q : ℕ) :
    trivTensorMor ι' ℒ ℰ (pullbackTrivAlong p ι ι' hp e) q =
      (pullbackCongr hp.symm).hom.app ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ) ≫
        (pullbackComp p ι).inv.app ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ) ≫
        (pullback p).map (trivTensorMor ι ℒ ℰ e q) ≫
        (pullbackComp p ι).hom.app ℰ ≫
        (pullbackCongr hp).hom.app ℰ := by
  subst hp
  have hr1 : (pullbackCongr (rfl : p ≫ ι = p ≫ ι)).hom.app
      ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ) = 𝟙 _ := by simp [pullbackCongr]
  have hr2 : (pullbackCongr (rfl : p ≫ ι = p ≫ ι)).hom.app ℰ = 𝟙 _ := by simp [pullbackCongr]
  rw [hr1, Category.id_comp, hr2, Category.comp_id]
  dsimp only [trivTensorMor]
  rw [pullbackPowUnitIso_pullbackTrivAlong p ι (p ≫ ι) rfl e q]
  have hr3 : (pullbackCongr (rfl : p ≫ ι = p ≫ ι)).hom.app (TauCeti.tensorPow ℒ q).obj = 𝟙 _ := by
    simp [pullbackCongr]
  rw [hr3, Category.id_comp, pullback_comp_δ p ι (TauCeti.tensorPow ℒ q).obj ℰ]
  simp only [Functor.map_comp, Category.assoc]
  congr 2
  rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc, Category.comp_id]
  let β := (pullbackPowUnitIso ι e q).hom
  let M := (pullback ι).obj ℰ
  have hsplit : ((pullback p).map β ≫ (pullbackObjUnitIso p).hom ⊗ₘ (pullbackComp p ι).hom.app ℰ) =
      ((pullback p).map β ⊗ₘ (pullback p).map (𝟙 M)) ≫
        ((pullbackObjUnitIso p).hom ⊗ₘ 𝟙 _) ≫
        (𝟙 _ ⊗ₘ (pullbackComp p ι).hom.app ℰ) := by
    rw [(pullback p).map_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.id_comp, Category.comp_id]
  rw [hsplit]
  simp only [Category.assoc]
  rw [Functor.OplaxMonoidal.δ_natural_assoc, id_tensorHom, leftUnitor_naturality]
  have hlu_eq : Functor.OplaxMonoidal.δ (pullback p) (𝟙_ Z.Modules) M ≫
        ((pullbackObjUnitIso p).hom ⊗ₘ 𝟙 ((pullback p).obj M)) ≫
        (λ_ ((pullback p).obj M)).hom =
      (pullback p).map (λ_ M).hom := by
    rw [tensorHom_id, ← pullback_η p, ← cancel_epi ((pullback p).map (λ_ M).inv)]
    have hlu := (Functor.OplaxMonoidal.left_unitality (pullback p) M).symm
    simp only [← Category.assoc] at hlu ⊢
    rw [hlu, Iso.inv_hom_id, ← Functor.map_comp, Iso.inv_hom_id, (pullback p).map_id]
  rw [reassoc_of% hlu_eq]

/-- Section of `ℰ` over an open `V'` obtained by trivializing `ℒ^{⊗ q}` via `eV'`. -/
def localTrivSection {Y : Scheme.{0}} (V' : Y.Opens) (ℒ : InvertibleSheaf Y) (ℰ : Y.Modules)
    (eV' : (InvertibleSheaf.pullback V'.ι).obj ℒ ≅ InvertibleSheaf.trivial V'.toScheme) (q : ℕ)
    (s : Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ, ⊤)) : Γ(ℰ, V') :=
  (Equiv.ofBijective _ (ℰ.bijective_pullbackSectionsLE_ι V' ⊤ rfl)).symm
    ((trivTensorMor V'.ι ℒ ℰ eV' q).app ⊤ (V'.ι.pullbackSections _ ⊤ s))

theorem pullbackSectionsLE_localTrivSection {Y : Scheme.{0}} (V' : Y.Opens)
    (ℒ : InvertibleSheaf Y) (ℰ : Y.Modules)
    (eV' : (InvertibleSheaf.pullback V'.ι).obj ℒ ≅ InvertibleSheaf.trivial V'.toScheme) (q : ℕ)
    (s : Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ, ⊤)) :
    V'.ι.pullbackSectionsLE ℰ V' ⊤ (by simp) (localTrivSection V' ℒ ℰ eV' q s) =
      (trivTensorMor V'.ι ℒ ℰ eV' q).app ⊤ (V'.ι.pullbackSections _ ⊤ s) :=
  (Equiv.ofBijective _ (ℰ.bijective_pullbackSectionsLE_ι V' ⊤ rfl)).apply_symm_apply _

/-- For any morphism `g : Z ⟶ Y` factoring through `V'.ι` (`gV' ≫ V'.ι = g`), applying
`trivTensorMor g ℒ ℰ (pullbackTrivAlong gV' V'.ι g hg eV') q` to `g.pullbackSections _ ⊤ s` equals
`g.pullbackSectionsLE ℰ V' ⊤ _ (localTrivSection V' ℒ ℰ eV' q s)`. -/
theorem trivTensorMor_pullbackSections_eq_local {Z Y : Scheme.{0}} (V' : Y.Opens)
    (gV' : Z ⟶ V'.toScheme) (g : Z ⟶ Y) (hg : gV' ≫ V'.ι = g)
    (ℒ : InvertibleSheaf Y) (ℰ : Y.Modules)
    (eV' : (InvertibleSheaf.pullback V'.ι).obj ℒ ≅ InvertibleSheaf.trivial V'.toScheme) (q : ℕ)
    (s : Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ, ⊤)) :
    (trivTensorMor g ℒ ℰ (pullbackTrivAlong gV' V'.ι g hg eV') q).app ⊤
        (g.pullbackSections _ ⊤ s) =
      g.pullbackSectionsLE ℰ V' ⊤
        (by rw [← hg, Scheme.Hom.comp_preimage]; intro z _; exact (gV' z).2)
        (localTrivSection V' ℒ ℰ eV' q s) := by
  let ℳ := (TauCeti.tensorPow ℒ q).obj ⊗ ℰ
  have hV' : (⊤ : V'.toScheme.Opens) ≤ V'.ι ⁻¹ᵁ V' := by simp
  have hgV' : (⊤ : Z.Opens) ≤ gV' ⁻¹ᵁ ⊤ := gV'.preimage_top.ge
  rw [trivTensorMor_pullbackTrivAlong gV' V'.ι g hg ℒ ℰ eV' q,
    ← g.pullbackSectionsLE_top ℳ s]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [g.pullbackSectionsLE_congr ℳ ⊤ ⊤ g.preimage_top.ge hg.symm s,
    V'.ι.pullbackSectionsLE_comp ℳ ⊤ gV' ⊤ V'.ι.preimage_top.ge hgV' s,
    gV'.pullbackSectionsLE_naturality _ ⊤ ⊤ hgV' (trivTensorMor V'.ι ℒ ℰ eV' q),
    V'.ι.pullbackSectionsLE_top ℳ s,
    ← pullbackSectionsLE_localTrivSection V' ℒ ℰ eV' q s,
    V'.ι.pullbackSectionsLE_comp_hom ℰ V' gV' ⊤ hV' hgV',
    (gV' ≫ V'.ι).pullbackSectionsLE_congr ℰ V' ⊤ _ hg]

/-- Evaluating the adjunction transpose of `f : ℰ ⟶ g_* N` on `g.pullbackSectionsLE ℰ V' ⊤ hV' t`
restricts `f.app V' t` to `⊤`. -/
theorem adj_symm_app_pullbackSectionsLE {Z Y : Scheme.{0}} (g : Z ⟶ Y) {ℰ : Y.Modules}
    {N : Z.Modules} (f : ℰ ⟶ (pushforward g).obj N) (V' : Y.Opens) (W : Z.Opens)
    (hW : W ≤ g ⁻¹ᵁ V') (t : Γ(ℰ, V')) :
    (((pullbackPushforwardAdjunction g).homEquiv ℰ N).symm f).app W
        (g.pullbackSectionsLE ℰ V' W hW t) =
      N.presheaf.map (homOfLE hW).op (f.app V' t) := by
  let α := ((pullbackPushforwardAdjunction g).homEquiv ℰ N).symm f
  have hnat := PresheafOfModules.naturality_apply α.val (homOfLE hW).op (g.pullbackSections ℰ V' t)
  have htop : α.app (g ⁻¹ᵁ V') (g.pullbackSections ℰ V' t) = f.app V' t := by
    have h := pullbackPushforwardAdjunction_homEquiv_app_apply g α V' t
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  rw [g.pullbackSectionsLE_apply]
  exact hnat.trans (congrArg (N.presheaf.map (homOfLE hW).op) htop)

/-- Key `tensorPowPushforwardIso` global-section evaluation via `trivTensorMor`. -/
theorem tensorPowPushforwardIso_app_top_eq {Z Y : Scheme.{0}} (i : Z ⟶ Y) (ℒ : InvertibleSheaf Y)
    {ℰ : Y.Modules} {N : Z.Modules} (φ : ℰ ⟶ (pushforward i).obj N)
    (e0 : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z) (q : ℕ)
    (s : Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ, ⊤)) :
    (((tensorLeft (TauCeti.tensorPow ℒ q).obj).map φ ≫
        (tensorPowPushforwardIso i ℒ e0 q).hom.app N).app ⊤ s : Γ(N, ⊤)) =
      (((pullbackPushforwardAdjunction i).homEquiv ℰ N).symm φ).app ⊤
        ((trivTensorMor i ℒ ℰ e0 q).app ⊤ (i.pullbackSections _ ⊤ s)) := by
  let adj := pullbackPushforwardAdjunction i
  let f := (tensorLeft (TauCeti.tensorPow ℒ q).obj).map φ ≫
    (tensorPowPushforwardIso i ℒ e0 q).hom.app N
  have hadj : adj.homEquiv _ _ (trivTensorMor i ℒ ℰ e0 q ≫ (adj.homEquiv ℰ N).symm φ) = f := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    dsimp only [f, adj]
    have htp := tensorPowPushforwardIso_adjunct i ℒ e0 q N
    dsimp only [Functor.comp_obj] at htp
    rw [Adjunction.homEquiv_naturality_left_symm, htp,
      pullbackTensorPowTrivialIso_eq_pullbackPowUnitIso i ℒ e0 q]
    have htl : (tensorLeft (TauCeti.tensorPow ℒ q).obj).map φ = 𝟙 _ ⊗ₘ φ :=
      (id_tensorHom _ _).symm
    rw [htl, ← Functor.OplaxMonoidal.δ_natural_assoc, (pullback i).map_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, Adjunction.homEquiv_counit]
    dsimp only [trivTensorMor]
    simp only [Category.assoc]
    congr 1
    rw [← leftUnitor_naturality, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.id_comp]
  have h := pullbackPushforwardAdjunction_homEquiv_app_apply i
    (trivTensorMor i ℒ ℰ e0 q ≫ (adj.homEquiv ℰ N).symm φ) ⊤ s
  rw [hadj] at h
  exact h.trans (by simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]; rfl)

end LocalTrivHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
