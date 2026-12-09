module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalCompare
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalDescent

/-!
# Base Change of the Global Hodge Line Bundle

`globalHodgeLine_baseChange`: for an abelian scheme `A` over `S` of relative dimension `g` and an
arbitrary morphism `f : S' ⟶ S`, the pullback `f^* (globalHodgeLine S A g)` is isomorphic to
`globalHodgeLine S' (A.baseChange f) g`.

The proof is uniqueness of fpqc descent: both sheaves carry coherent families of isomorphisms to
the Hodge lines of `(A.baseChange f).baseChange u` over all affine points `u : Spec R ⟶ S'`
(`nonempty_iso_pullback_of_hodge_data`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

local macro "𝐅" : term => `(Descent.qcohPseudofunctor.{0})

variable {S S' : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
  [SmoothOfRelativeDimension g A.toOver.hom] (f : S' ⟶ S)
  [SmoothOfRelativeDimension g (A.baseChange f).toOver.hom]

/-- **Uniqueness of the Hodge descent under base change.** If `E` on `S` and `E'` on `S'` carry
coherent families of isomorphisms to the Hodge lines of `A`, resp. `A.baseChange f`, over all affine
points (the shape of the data of `exists_globalHodgeLine_with_data`), then `f^* E ≅ E'`. -/
theorem nonempty_iso_pullback_of_hodge_data
    (E : 𝐅.obj ⟨Opposite.op S⟩) (E' : 𝐅.obj ⟨Opposite.op S'⟩)
    (e : ∀ {R : CommRingCat.{0}} (p : Spec R ⟶ S),
      (𝐅.map p.op.toLoc).toFunctor.obj E ≅ qcohHodgeObj A g p)
    (he : ∀ {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
      (φ : Spec R₂ ⟶ Spec R₁) (hφ : φ ≫ p₁ = p₂),
      (𝐅.map φ.op.toLoc).toFunctor.map (e p₁).hom ≫ (qcohHodgePullIso A g p₁ p₂ φ hφ).hom =
        (𝐅.mapComp' p₁.op.toLoc φ.op.toLoc p₂.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hφ])).inv.toNatTrans.app E ≫ (e p₂).hom)
    (e' : ∀ {R : CommRingCat.{0}} (p : Spec R ⟶ S'),
      (𝐅.map p.op.toLoc).toFunctor.obj E' ≅ qcohHodgeObj (A.baseChange f) g p)
    (he' : ∀ {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S') (p₂ : Spec R₂ ⟶ S')
      (φ : Spec R₂ ⟶ Spec R₁) (hφ : φ ≫ p₁ = p₂),
      (𝐅.map φ.op.toLoc).toFunctor.map (e' p₁).hom ≫
          (qcohHodgePullIso (A.baseChange f) g p₁ p₂ φ hφ).hom =
        (𝐅.mapComp' p₁.op.toLoc φ.op.toLoc p₂.op.toLoc
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hφ])).inv.toNatTrans.app E' ≫
          (e' p₂).hom) :
    Nonempty ((𝐅.map f.op.toLoc).toFunctor.obj E ≅ E') := by
  refine nonempty_iso_of_coherent_families ((𝐅.map f.op.toLoc).toFunctor.obj E) E'
    (fun u ↦ qcohHodgeObj (A.baseChange f) g u)
    (fun u x v hx ↦ qcohHodgePullIso (A.baseChange f) g u x v hx)
    (fun u ↦ (mapCompIso f u (u ≫ f) rfl E).symm ≪≫ e (u ≫ f) ≪≫
      qcohHodgeBaseChangeIso A g f u)
    (fun {R R'} u x v hx ↦ ?_) (fun u ↦ e' u) (fun u x v hx ↦ he' u x v hx)
  have hxf : v ≫ u ≫ f = x ≫ f := by rw [← hx, Category.assoc]
  have hpull := congrArg ((𝐅.mapComp' u.op.toLoc v.op.toLoc x.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hx])).inv.toNatTrans.app
        ((𝐅.map f.op.toLoc).toFunctor.obj E) ≫ ·)
    (mapComp'_pull_inv f u v (u ≫ f) x (x ≫ f) rfl hx hxf E)
  simp only [Cat.Hom.inv_hom_id_toNatTrans_app_assoc] at hpull
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  rw [mapCompIso_inv, mapCompIso_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [qcohHodgeBaseChangeIso_natural A g f u x v hx, reassoc_of% (he (u ≫ f) (x ≫ f) v hxf),
    hpull]
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]

/-- **Base change of the global Hodge line bundle** along an arbitrary morphism `f : S' ⟶ S`. -/
theorem globalHodgeLine_baseChange :
    Nonempty (((InvertibleSheaf.pullback f).obj (globalHodgeLine S A g)).obj ≅
      (globalHodgeLine S' (A.baseChange f) g).obj) := by
  obtain ⟨e, he⟩ := (exists_globalHodgeLine_with_data S A g).choose_spec
  obtain ⟨e', he'⟩ := (exists_globalHodgeLine_with_data S' (A.baseChange f) g).choose_spec
  let E : 𝐅.obj ⟨Opposite.op S⟩ :=
    (InvertibleSheaf.toQuasicoherent S).obj (globalHodgeLine S A g)
  let E' : 𝐅.obj ⟨Opposite.op S'⟩ :=
    (InvertibleSheaf.toQuasicoherent S').obj (globalHodgeLine S' (A.baseChange f) g)
  obtain ⟨κ⟩ := nonempty_iso_pullback_of_hodge_data A g f E E' e he e' he'
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj f (globalHodgeLine S A g)) ≪≫
    eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj f.op.toLoc E).symm ≪≫
    (SheafOfModules.isQuasicoherent S'.ringCatSheaf).ι.mapIso κ⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
