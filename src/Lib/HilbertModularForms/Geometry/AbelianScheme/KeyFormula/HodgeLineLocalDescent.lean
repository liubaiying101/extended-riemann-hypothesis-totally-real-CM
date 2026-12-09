module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundlePullbackCoh
import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent1
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Uniqueness of fpqc Descent from Coherent Families on Affine Points

Generic uniqueness statements for quasi-coherent sheaves on a scheme `Y : Scheme.{0}`, phrased in
`Descent.qcohPseudofunctor`:

1. `nonempty_iso_of_affinePoint_isos`: a family of isomorphisms `u^* M₁ ≅ u^* M₂` indexed by all
   affine points `u : Spec R ⟶ Y`, compatible with `pullHom`, descends to `M₁ ≅ M₂`.
2. `nonempty_iso_of_coherent_families`: if `M₁` and `M₂` both come with coherent families of
   isomorphisms `u^* Mᵢ ≅ N u` to a common target family `N` with transition isomorphisms `t`
   (the shape of the data in `exists_globalHodgeLine_with_data`), then `M₁ ≅ M₂`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

local macro "𝐅" : term => `(Descent.qcohPseudofunctor.{0})

private lemma affinePoint_comm_expanded {Y : Scheme.{0}}
    (M₁ M₂ : 𝐅.obj ⟨Opposite.op Y⟩)
    (σ : ∀ {R : CommRingCat.{0}} (u : Spec R ⟶ Y),
      (𝐅.map u.op.toLoc).toFunctor.obj M₁ ⟶ (𝐅.map u.op.toLoc).toFunctor.obj M₂)
    (hσ : ∀ {R R' : CommRingCat.{0}} (u : Spec R ⟶ Y) (v : Spec R' ⟶ Spec R) (x : Spec R' ⟶ Y)
        (hx : v ≫ u = x),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (σ u) v x x hx hx = σ x)
    ⦃Z : Scheme.{0}⦄ (q : Z ⟶ Y) {R₁ R₂ : CommRingCat.{0}} (c₁ : Spec R₁ ⟶ Y) (c₂ : Spec R₂ ⟶ Y)
    (g₁ : Z ⟶ Spec R₁) (g₂ : Z ⟶ Spec R₂) (hg₁ : g₁ ≫ c₁ = q) (hg₂ : g₂ ≫ c₂ = q)
    (hp₁ : c₁.op.toLoc ≫ g₁.op.toLoc = q.op.toLoc)
    (hp₂ : c₂.op.toLoc ≫ g₂.op.toLoc = q.op.toLoc) :
    (𝐅.map g₁.op.toLoc).toFunctor.map (σ c₁) ≫
      ((𝐅.mapComp' c₁.op.toLoc g₁.op.toLoc q.op.toLoc hp₁).inv.toNatTrans.app M₂ ≫
        (𝐅.mapComp' c₂.op.toLoc g₂.op.toLoc q.op.toLoc hp₂).hom.toNatTrans.app M₂) =
      ((𝐅.mapComp' c₁.op.toLoc g₁.op.toLoc q.op.toLoc hp₁).inv.toNatTrans.app M₁ ≫
        (𝐅.mapComp' c₂.op.toLoc g₂.op.toLoc q.op.toLoc hp₂).hom.toNatTrans.app M₁) ≫
      (𝐅.map g₂.op.toLoc).toFunctor.map (σ c₂) := by
  refine affCoverF_pullHom_ext fun {R} r ↦ ?_
  let v₁ := r ≫ g₁; let v₂ := r ≫ g₂; let w := r ≫ q
  have hv₁ : v₁ ≫ c₁ = w := by simp [v₁, w, hg₁]
  have hv₂ : v₂ ≫ c₂ = w := by simp [v₂, w, hg₂]
  rw [Pseudofunctor.pullHom_comp _ _ r v₁ v₁ v₂ rfl rfl rfl,
    Pseudofunctor.pullHom_comp _ _ r v₁ v₂ v₂ rfl rfl rfl,
    Pseudofunctor.pullHom_map, Pseudofunctor.pullHom_map,
    ofObj_hom_pullHom M₂ c₁ c₂ q g₁ g₂ hg₁ hg₂ r v₁ v₂ w rfl rfl rfl,
    ofObj_hom_pullHom M₁ c₁ c₂ q g₁ g₂ hg₁ hg₂ r v₁ v₂ w rfl rfl rfl]
  have h1 := congrArg ((𝐅.mapComp' c₁.op.toLoc v₁.op.toLoc w.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₁])).inv.toNatTrans.app M₁ ≫ ·)
    (hσ c₁ v₁ w hv₁)
  have h2 := congrArg (· ≫ (𝐅.mapComp' c₂.op.toLoc v₂.op.toLoc w.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂])).hom.toNatTrans.app M₂)
    (hσ c₂ v₂ w hv₂)
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at h1 h2
  simp only [Cat.Hom.inv_hom_id_toNatTrans_app_assoc] at h1
  simp only [Category.assoc] at h2
  rw [show (𝐅.map v₂.op.toLoc).toFunctor.map (σ c₂) ≫
      (𝐅.mapComp' c₂.op.toLoc v₂.op.toLoc w.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂])).inv.toNatTrans.app M₂ ≫
      (𝐅.mapComp' c₂.op.toLoc v₂.op.toLoc w.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂])).hom.toNatTrans.app M₂ =
      (𝐅.map v₂.op.toLoc).toFunctor.map (σ c₂) by
    rw [Cat.Hom.inv_hom_id_toNatTrans_app]; exact Category.comp_id _] at h2
  rw [← Category.assoc, h1, Category.assoc, ← h2]
  exact (Category.assoc _ _ _).symm

/-- A `pullHom`-compatible family of morphisms `u^* M₁ ⟶ u^* M₂` on affine points commutes with
the canonical descent data of `M₁` and `M₂` relative to the affine cover `affCoverF Y`. -/
lemma affinePoint_descent_comm {Y : Scheme.{0}}
    (M₁ M₂ : 𝐅.obj ⟨Opposite.op Y⟩)
    (σ : ∀ {R : CommRingCat.{0}} (u : Spec R ⟶ Y),
      (𝐅.map u.op.toLoc).toFunctor.obj M₁ ⟶ (𝐅.map u.op.toLoc).toFunctor.obj M₂)
    (hσ : ∀ {R R' : CommRingCat.{0}} (u : Spec R ⟶ Y) (v : Spec R' ⟶ Spec R) (x : Spec R' ⟶ Y)
        (hx : v ≫ u = x),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (σ u) v x x hx hx = σ x)
    ⦃Z : Scheme.{0}⦄ (q : Z ⟶ Y) ⦃i₁ i₂ : Y.affineCover.I₀⦄
    (g₁ : Z ⟶ Spec (affCoverX Y i₁)) (g₂ : Z ⟶ Spec (affCoverX Y i₂))
    (hg₁ : g₁ ≫ affCoverF Y i₁ = q) (hg₂ : g₂ ≫ affCoverF Y i₂ = q) :
    (𝐅.map g₁.op.toLoc).toFunctor.map (σ (affCoverF Y i₁)) ≫
        (Pseudofunctor.DescentData.ofObj (F := 𝐅) (f := affCoverF Y) M₂).hom q g₁ g₂ hg₁ hg₂ =
      (Pseudofunctor.DescentData.ofObj (F := 𝐅) (f := affCoverF Y) M₁).hom q g₁ g₂ hg₁ hg₂ ≫
        (𝐅.map g₂.op.toLoc).toFunctor.map (σ (affCoverF Y i₂)) :=
  affinePoint_comm_expanded M₁ M₂ σ hσ q (affCoverF Y i₁) (affCoverF Y i₂) g₁ g₂ hg₁ hg₂
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg₁])
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg₂])

/-- A `pullHom`-compatible family of isomorphisms `u^* M₁ ≅ u^* M₂` on all affine points
`u : Spec R ⟶ Y` descends to an isomorphism `M₁ ≅ M₂` of quasi-coherent sheaves on `Y`. -/
theorem nonempty_iso_of_affinePoint_isos {Y : Scheme.{0}}
    (M₁ M₂ : 𝐅.obj ⟨Opposite.op Y⟩)
    (σ : ∀ {R : CommRingCat.{0}} (u : Spec R ⟶ Y),
      (𝐅.map u.op.toLoc).toFunctor.obj M₁ ≅ (𝐅.map u.op.toLoc).toFunctor.obj M₂)
    (hσ : ∀ {R R' : CommRingCat.{0}} (u : Spec R ⟶ Y) (v : Spec R' ⟶ Spec R) (x : Spec R' ⟶ Y)
        (hx : v ≫ u = x),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (σ u).hom v x x hx hx = (σ x).hom) :
    Nonempty (M₁ ≅ M₂) :=
  ⟨(𝐅.fullyFaithfulToDescentData (affCoverF Y) (affCoverF_mem_fpqc Y)).preimageIso
    (Pseudofunctor.DescentData.isoMk (D₁ := Pseudofunctor.DescentData.ofObj M₁)
      (D₂ := Pseudofunctor.DescentData.ofObj M₂) (fun j ↦ σ (affCoverF Y j))
      (fun _ q _ _ g₁ g₂ hg₁ hg₂ ↦
        affinePoint_descent_comm M₁ M₂ (fun u ↦ (σ u).hom) hσ q g₁ g₂ hg₁ hg₂))⟩

/-- **Uniqueness of descent from coherent families.** If `M₁`, `M₂` on `Y` both carry families of
isomorphisms `eᵢ u : u^* Mᵢ ≅ N u` over all affine points `u : Spec R ⟶ Y`, coherent with respect
to the same transition isomorphisms `t : v^* (N u) ≅ N (v ≫ u)`, then `M₁ ≅ M₂`. -/
theorem nonempty_iso_of_coherent_families {Y : Scheme.{0}}
    (M₁ M₂ : 𝐅.obj ⟨Opposite.op Y⟩)
    (N : ∀ {R : CommRingCat.{0}} (_ : Spec R ⟶ Y), 𝐅.obj ⟨Opposite.op (Spec R)⟩)
    (t : ∀ {R R' : CommRingCat.{0}} (u : Spec R ⟶ Y) (x : Spec R' ⟶ Y) (v : Spec R' ⟶ Spec R)
      (_ : v ≫ u = x), (𝐅.map v.op.toLoc).toFunctor.obj (N u) ≅ N x)
    (e₁ : ∀ {R : CommRingCat.{0}} (u : Spec R ⟶ Y), (𝐅.map u.op.toLoc).toFunctor.obj M₁ ≅ N u)
    (h₁ : ∀ {R R' : CommRingCat.{0}} (u : Spec R ⟶ Y) (x : Spec R' ⟶ Y) (v : Spec R' ⟶ Spec R)
      (hx : v ≫ u = x),
      (𝐅.map v.op.toLoc).toFunctor.map (e₁ u).hom ≫ (t u x v hx).hom =
        (𝐅.mapComp' u.op.toLoc v.op.toLoc x.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hx])).inv.toNatTrans.app M₁ ≫ (e₁ x).hom)
    (e₂ : ∀ {R : CommRingCat.{0}} (u : Spec R ⟶ Y), (𝐅.map u.op.toLoc).toFunctor.obj M₂ ≅ N u)
    (h₂ : ∀ {R R' : CommRingCat.{0}} (u : Spec R ⟶ Y) (x : Spec R' ⟶ Y) (v : Spec R' ⟶ Spec R)
      (hx : v ≫ u = x),
      (𝐅.map v.op.toLoc).toFunctor.map (e₂ u).hom ≫ (t u x v hx).hom =
        (𝐅.mapComp' u.op.toLoc v.op.toLoc x.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hx])).inv.toNatTrans.app M₂ ≫ (e₂ x).hom) :
    Nonempty (M₁ ≅ M₂) := by
  refine nonempty_iso_of_affinePoint_isos M₁ M₂ (fun u ↦ e₁ u ≪≫ (e₂ u).symm)
    fun {R R'} u v x hx ↦ ?_
  have a1 : (𝐅.mapComp' u.op.toLoc v.op.toLoc x.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hx])).hom.toNatTrans.app M₁ ≫
      (𝐅.map v.op.toLoc).toFunctor.map (e₁ u).hom = (e₁ x).hom ≫ (t u x v hx).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, h₁ u x v hx, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]
  have a2 : (𝐅.map v.op.toLoc).toFunctor.map (e₂ u).inv ≫
      (𝐅.mapComp' u.op.toLoc v.op.toLoc x.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hx])).inv.toNatTrans.app M₂ =
      (t u x v hx).hom ≫ (e₂ x).inv := by
    rw [← cancel_epi ((𝐅.map v.op.toLoc).toFunctor.map (e₂ u).hom), ← Functor.map_comp_assoc,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% h₂ u x v hx,
      Iso.hom_inv_id, Category.comp_id]
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Iso.trans_hom, Iso.symm_hom]
  rw [Functor.map_comp, Category.assoc, reassoc_of% a1, a2, Iso.inv_hom_id_assoc]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
