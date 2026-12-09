module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundlePullbackCoh
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# fpqc Descent Datum and Global Hodge Line Bundle `globalHodgeLine`

Constructs `hodgeDescentDatum` over any `S : Scheme.{0}`, descends it to `globalHodgeLine`,
proves `globalHodgeLine_pullback_spec`, and defines `globalHodgeLinePow` / `globalHodgeLinePowMul`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine
/-- Index type of all affine morphisms `Spec R ⟶ S` used as the fpqc cover for global descent. -/
abbrev AffPair (S : Scheme.{0}) : Type 1 := Σ (R : CommRingCat.{0}), (Spec R ⟶ S)
def qcohHodgeSpanIso {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ R : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (u : Spec R ⟶ Y) :
    (Descent.qcohPseudofunctor.map (u ≫ f₁).op.toLoc).toFunctor.obj (qcohHodgeObj A g p₁) ≅
      (Descent.qcohPseudofunctor.map (u ≫ f₂).op.toLoc).toFunctor.obj (qcohHodgeObj A g p₂) :=
  qcohHodgePullIso A g p₁ (u ≫ q) (u ≫ f₁) (by simp [hf₁]) ≪≫
    (qcohHodgePullIso A g p₂ (u ≫ q) (u ≫ f₂) (by simp [hf₂])).symm
def specGlueIso {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ R : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (u : Spec R ⟶ Y) :
    (Descent.qcohPseudofunctor.map u.op.toLoc).toFunctor.obj
        ((Descent.qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₁)) ≅
      (Descent.qcohPseudofunctor.map u.op.toLoc).toFunctor.obj
        ((Descent.qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₂)) :=
  (mapCompIso f₁ u (u ≫ f₁) rfl (qcohHodgeObj A g p₁)).symm ≪≫
    qcohHodgeSpanIso A g q f₁ f₂ hf₁ hf₂ u ≪≫ mapCompIso f₂ u (u ≫ f₂) rfl (qcohHodgeObj A g p₂)
lemma qcohHodgePullIso_span_pullHom {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R₁ R₂ R R' : CommRingCat.{0}}
    {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S} (q : Spec R ⟶ S)
    (v₁ : Spec R ⟶ Spec R₁) (v₂ : Spec R ⟶ Spec R₂) (hv₁ : v₁ ≫ p₁ = q) (hv₂ : v₂ ≫ p₂ = q)
    (u : Spec R' ⟶ Spec R) (uv₁ : Spec R' ⟶ Spec R₁) (uv₂ : Spec R' ⟶ Spec R₂)
    (uq : Spec R' ⟶ S) (huv₁ : u ≫ v₁ = uv₁) (huv₂ : u ≫ v₂ = uv₂) (huq : u ≫ q = uq) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        ((qcohHodgePullIso A g p₁ q v₁ hv₁).hom ≫ (qcohHodgePullIso A g p₂ q v₂ hv₂).inv)
        u uv₁ uv₂ huv₁ huv₂ =
      (qcohHodgePullIso A g p₁ uq uv₁ (by rw [← huv₁, Category.assoc, hv₁, huq])).hom ≫
        (qcohHodgePullIso A g p₂ uq uv₂ (by rw [← huv₂, Category.assoc, hv₂, huq])).inv := by
  subst huv₁ huv₂ huq; dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]; rw [Functor.map_comp]
  have h1 : (Descent.qcohPseudofunctor.mapComp' v₁.op.toLoc u.op.toLoc (u ≫ v₁).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).hom.toNatTrans.app (qcohHodgeObj A g p₁) ≫
      (Descent.qcohPseudofunctor.map u.op.toLoc).toFunctor.map (qcohHodgePullIso A g p₁ q v₁ hv₁).hom =
      (qcohHodgePullIso A g p₁ (u ≫ q) (u ≫ v₁) (by simp [hv₁])).hom ≫
        (qcohHodgePullIso A g q (u ≫ q) u rfl).inv := by
    rw [Iso.eq_comp_inv]
    simpa only [Category.assoc] using (qcohHodgePullIso_comp A g p₁ q (u ≫ q) v₁ u hv₁ rfl).symm
  have h2 := qcohHodgePullIso_comp_inv A g p₂ q (u ≫ q) v₂ u hv₂ rfl
  simp only [Category.assoc]; rw [reassoc_of% h1, ← h2, Iso.inv_hom_id_assoc]
lemma qcohHodgeSpanIso_pullHom {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ R R' : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (u : Spec R ⟶ Y) (v : Spec R' ⟶ Spec R) (vu : Spec R' ⟶ Y) (hvu : v ≫ u = vu) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (qcohHodgeSpanIso A g q f₁ f₂ hf₁ hf₂ u).hom
        v (vu ≫ f₁) (vu ≫ f₂) (by rw [← Category.assoc, hvu]) (by rw [← Category.assoc, hvu]) =
      (qcohHodgeSpanIso A g q f₁ f₂ hf₁ hf₂ vu).hom :=
  qcohHodgePullIso_span_pullHom A g (u ≫ q) (u ≫ f₁) (u ≫ f₂) (by simp [hf₁]) (by simp [hf₂])
    v (vu ≫ f₁) (vu ≫ f₂) (vu ≫ q)
    (by rw [← Category.assoc, hvu]) (by rw [← Category.assoc, hvu]) (by rw [← Category.assoc, hvu])
private lemma specGlueIso_pullHom {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ R R' : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (u : Spec R ⟶ Y) (v : Spec R' ⟶ Spec R) (x : Spec R' ⟶ Y) (hx : v ≫ u = x) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (specGlueIso A g q f₁ f₂ hf₁ hf₂ u).hom
        v x x hx hx = (specGlueIso A g q f₁ f₂ hf₁ hf₂ x).hom := by
  subst hx
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, specGlueIso, Iso.trans_hom, Iso.symm_hom]
  rw [mapCompIso_inv, mapCompIso_hom, mapCompIso_inv, mapCompIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (mapComp'_pull_inv f₁ u v (u ≫ f₁) (v ≫ u) ((v ≫ u) ≫ f₁) rfl rfl
      (Category.assoc v u f₁).symm (qcohHodgeObj A g p₁)),
    mapComp'_pull_hom f₂ u v (u ≫ f₂) (v ≫ u) ((v ≫ u) ≫ f₂) rfl rfl
      (Category.assoc v u f₂).symm (qcohHodgeObj A g p₂)]
  have hspan := qcohHodgeSpanIso_pullHom A g q f₁ f₂ hf₁ hf₂ u v (v ≫ u) rfl
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at hspan; rw [reassoc_of% hspan]
private lemma ofObj_hom_pullHom_gen {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S X₁ X₂ Y Y' : C}
    (M : F.obj ⟨Opposite.op S⟩) (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (q : Y ⟶ S)
    (f₁ : Y ⟶ X₁) (f₂ : Y ⟶ X₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (r : Y' ⟶ Y) (v₁ : Y' ⟶ X₁) (v₂ : Y' ⟶ X₂) (w : Y' ⟶ S)
    (hv₁ : r ≫ f₁ = v₁) (hv₂ : r ≫ f₂ = v₂) (hw : r ≫ q = w)
    (hp₁ : p₁.op.toLoc ≫ f₁.op.toLoc = q.op.toLoc)
    (hp₂ : p₂.op.toLoc ≫ f₂.op.toLoc = q.op.toLoc)
    (hp₁' : p₁.op.toLoc ≫ v₁.op.toLoc = w.op.toLoc)
    (hp₂' : p₂.op.toLoc ≫ v₂.op.toLoc = w.op.toLoc) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        ((F.mapComp' p₁.op.toLoc f₁.op.toLoc q.op.toLoc hp₁).inv.toNatTrans.app M ≫
          (F.mapComp' p₂.op.toLoc f₂.op.toLoc q.op.toLoc hp₂).hom.toNatTrans.app M)
        r v₁ v₂ hv₁ hv₂ =
      (F.mapComp' p₁.op.toLoc v₁.op.toLoc w.op.toLoc hp₁').inv.toNatTrans.app M ≫
        (F.mapComp' p₂.op.toLoc v₂.op.toLoc w.op.toLoc hp₂').hom.toNatTrans.app M := by
  have hinv : ∀ {X : C} (p : X ⟶ S) (f : Y ⟶ X) (v : Y' ⟶ X) (hf : f ≫ p = q) (hv : r ≫ f = v)
      (hp : p.op.toLoc ≫ f.op.toLoc = q.op.toLoc) (hp' : p.op.toLoc ≫ v.op.toLoc = w.op.toLoc),
      (F.mapComp' f.op.toLoc r.op.toLoc v.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv])).hom.toNatTrans.app ((F.map p.op.toLoc).toFunctor.obj M) ≫
        (F.map r.op.toLoc).toFunctor.map ((F.mapComp' p.op.toLoc f.op.toLoc q.op.toLoc hp).inv.toNatTrans.app M) =
        (F.mapComp' p.op.toLoc v.op.toLoc w.op.toLoc hp').inv.toNatTrans.app M ≫
          (F.mapComp' q.op.toLoc r.op.toLoc w.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hw])).hom.toNatTrans.app M :=
    fun p f v hf hv hp hp' ↦ by
      simpa only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc] using congrArg
        ((F.mapComp' p.op.toLoc v.op.toLoc w.op.toLoc hp').inv.toNatTrans.app M ≫ ·)
        (F.mapComp'₀₂₃_hom_app p.op.toLoc f.op.toLoc r.op.toLoc q.op.toLoc v.op.toLoc w.op.toLoc
          hp (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv])
          (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hw]) M).symm
  have hhom : (F.map r.op.toLoc).toFunctor.map ((F.mapComp' p₂.op.toLoc f₂.op.toLoc q.op.toLoc hp₂).hom.toNatTrans.app M) ≫
      (F.mapComp' f₂.op.toLoc r.op.toLoc v₂.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂])).inv.toNatTrans.app ((F.map p₂.op.toLoc).toFunctor.obj M) =
      (F.mapComp' q.op.toLoc r.op.toLoc w.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hw])).inv.toNatTrans.app M ≫
        (F.mapComp' p₂.op.toLoc v₂.op.toLoc w.op.toLoc hp₂').hom.toNatTrans.app M :=
    congrArg Iso.inv <| Iso.ext
      (α := (Cat.Hom.toNatIso (F.mapComp' f₂.op.toLoc r.op.toLoc v₂.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂]))).app ((F.map p₂.op.toLoc).toFunctor.obj M) ≪≫
        ((F.map r.op.toLoc).toFunctor.mapIso ((Cat.Hom.toNatIso (F.mapComp' p₂.op.toLoc f₂.op.toLoc q.op.toLoc hp₂)).app M)).symm)
      (β := ((Cat.Hom.toNatIso (F.mapComp' p₂.op.toLoc v₂.op.toLoc w.op.toLoc hp₂')).app M).symm ≪≫
        (Cat.Hom.toNatIso (F.mapComp' q.op.toLoc r.op.toLoc w.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hw]))).app M)
      (hinv p₂ f₂ v₂ hf₂ hv₂ hp₂ hp₂')
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, hinv p₁ f₁ v₁ hf₁ hv₁ hp₁ hp₁',
    Category.assoc, hhom, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc]

lemma ofObj_hom_pullHom {S Y' Y : Scheme.{0}}
    (M : Descent.qcohPseudofunctor.obj ⟨Opposite.op S⟩)
    {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
    (q : Y ⟶ S) (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (r : Y' ⟶ Y) (v₁ : Y' ⟶ Spec R₁) (v₂ : Y' ⟶ Spec R₂) (w : Y' ⟶ S)
    (hv₁ : r ≫ f₁ = v₁) (hv₂ : r ≫ f₂ = v₂) (hw : r ≫ q = w) :
    @Pseudofunctor.LocallyDiscreteOpToCat.pullHom _ _ Descent.qcohPseudofunctor.{0}
        (Spec R₁) (Spec R₂) ((Descent.qcohPseudofunctor.map p₁.op.toLoc).toFunctor.obj M)
        ((Descent.qcohPseudofunctor.map p₂.op.toLoc).toFunctor.obj M) Y f₁ f₂
        ((Descent.qcohPseudofunctor.mapComp' p₁.op.toLoc f₁.op.toLoc q.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₁])).inv.toNatTrans.app M ≫
          (Descent.qcohPseudofunctor.mapComp' p₂.op.toLoc f₂.op.toLoc q.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hf₂])).hom.toNatTrans.app M)
        Y' r v₁ v₂ hv₁ hv₂ =
      (Descent.qcohPseudofunctor.mapComp' p₁.op.toLoc v₁.op.toLoc w.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← hv₁, Category.assoc, hf₁, hw])).inv.toNatTrans.app M ≫
        (Descent.qcohPseudofunctor.mapComp' p₂.op.toLoc v₂.op.toLoc w.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← hv₂, Category.assoc, hf₂, hw])).hom.toNatTrans.app M :=
  ofObj_hom_pullHom_gen Descent.qcohPseudofunctor.{0} M
    p₁ p₂ q f₁ f₂ hf₁ hf₂ r v₁ v₂ w hv₁ hv₂ hw _ _ _ _



private lemma descent_comm_expanded_gen {Y : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1})
    {ι : Type} {R_fn : ι → CommRingCat.{0}} (c : ∀ i, Spec (R_fn i) ⟶ Y)
    (M₁ M₂ : F.obj ⟨Opposite.op Y⟩)
    (σ : ∀ {R : CommRingCat.{0}} (u : Spec R ⟶ Y),
      (F.map u.op.toLoc).toFunctor.obj M₁ ⟶ (F.map u.op.toLoc).toFunctor.obj M₂)
    (hσ : ∀ {R R' : CommRingCat.{0}} (u : Spec R ⟶ Y) (v : Spec R' ⟶ Spec R) (x : Spec R' ⟶ Y)
        (hx : v ≫ u = x),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (σ u) v x x hx hx = σ x)
    (hext : ∀ {Z : Scheme.{0}} {S₁ S₂ : Scheme.{0}}
        {N₁ : F.obj ⟨Opposite.op S₁⟩} {N₂ : F.obj ⟨Opposite.op S₂⟩}
        {g₁ : Z ⟶ S₁} {g₂ : Z ⟶ S₂}
        {φ ψ : (F.map g₁.op.toLoc).toFunctor.obj N₁ ⟶ (F.map g₂.op.toLoc).toFunctor.obj N₂},
      (∀ {R : CommRingCat.{0}} (r : Spec R ⟶ Z),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ r (r ≫ g₁) (r ≫ g₂) rfl rfl =
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom ψ r (r ≫ g₁) (r ≫ g₂) rfl rfl) → φ = ψ)
    ⦃Z : Scheme.{0}⦄ (q : Z ⟶ Y) ⦃i₁ i₂ : ι⦄ (g₁ : Z ⟶ Spec (R_fn i₁)) (g₂ : Z ⟶ Spec (R_fn i₂))
    (hg₁ : g₁ ≫ c i₁ = q) (hg₂ : g₂ ≫ c i₂ = q)
    (hp₁ : (c i₁).op.toLoc ≫ g₁.op.toLoc = q.op.toLoc)
    (hp₂ : (c i₂).op.toLoc ≫ g₂.op.toLoc = q.op.toLoc) :
    (F.map g₁.op.toLoc).toFunctor.map (σ (c i₁)) ≫
      ((F.mapComp' (c i₁).op.toLoc g₁.op.toLoc q.op.toLoc hp₁).inv.toNatTrans.app M₂ ≫
        (F.mapComp' (c i₂).op.toLoc g₂.op.toLoc q.op.toLoc hp₂).hom.toNatTrans.app M₂) =
      ((F.mapComp' (c i₁).op.toLoc g₁.op.toLoc q.op.toLoc hp₁).inv.toNatTrans.app M₁ ≫
        (F.mapComp' (c i₂).op.toLoc g₂.op.toLoc q.op.toLoc hp₂).hom.toNatTrans.app M₁) ≫
      (F.map g₂.op.toLoc).toFunctor.map (σ (c i₂)) := by
  refine hext fun {R} r ↦ ?_
  let v₁ := r ≫ g₁; let v₂ := r ≫ g₂; let w := r ≫ q
  have hv₁ : v₁ ≫ c i₁ = w := by simp [v₁, w, hg₁]
  have hv₂ : v₂ ≫ c i₂ = w := by simp [v₂, w, hg₂]
  rw [Pseudofunctor.pullHom_comp _ _ r v₁ v₁ v₂ rfl rfl rfl,
    Pseudofunctor.pullHom_comp _ _ r v₁ v₂ v₂ rfl rfl rfl,
    Pseudofunctor.pullHom_map, Pseudofunctor.pullHom_map,
    ofObj_hom_pullHom_gen F M₂ (c i₁) (c i₂) q g₁ g₂ hg₁ hg₂ r v₁ v₂ w rfl rfl rfl hp₁ hp₂
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₁])
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂]),
    ofObj_hom_pullHom_gen F M₁ (c i₁) (c i₂) q g₁ g₂ hg₁ hg₂ r v₁ v₂ w rfl rfl rfl hp₁ hp₂
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₁])
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂])]
  have h1 := congrArg ((F.mapComp' (c i₁).op.toLoc v₁.op.toLoc w.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₁])).inv.toNatTrans.app M₁ ≫ ·)
    (hσ (c i₁) v₁ w hv₁)
  have h2 := congrArg (· ≫ (F.mapComp' (c i₂).op.toLoc v₂.op.toLoc w.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂])).hom.toNatTrans.app M₂)
    (hσ (c i₂) v₂ w hv₂)
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at h1 h2
  simp only [Cat.Hom.inv_hom_id_toNatTrans_app_assoc] at h1
  simp only [Category.assoc] at h2
  rw [show (F.map v₂.op.toLoc).toFunctor.map (σ (c i₂)) ≫
      (F.mapComp' (c i₂).op.toLoc v₂.op.toLoc w.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂])).inv.toNatTrans.app M₂ ≫
      (F.mapComp' (c i₂).op.toLoc v₂.op.toLoc w.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hv₂])).hom.toNatTrans.app M₂ =
      (F.map v₂.op.toLoc).toFunctor.map (σ (c i₂)) by
    rw [Cat.Hom.inv_hom_id_toNatTrans_app]; exact Category.comp_id _] at h2
  rw [← Category.assoc, h1, Category.assoc, ← h2]
  exact (Category.assoc _ _ _).symm

lemma specGlueIso_descent_comm {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (i j : Y.affineCover.I₀) :
    let F := Descent.qcohPseudofunctor.{0}; let c := affCoverF Y
    let π₁ := pullback.fst (c i) (c j); let π₂ := pullback.snd (c i) (c j)
    let M₁ := (F.map f₁.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₁)
    let M₂ := (F.map f₂.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₂)
    (F.map π₁.op.toLoc).toFunctor.map (specGlueIso A g q f₁ f₂ hf₁ hf₂ (c i)).hom ≫
      ((F.mapComp' (c i).op.toLoc π₁.op.toLoc (π₁ ≫ c i).op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app M₂ ≫
        (F.mapComp' (c j).op.toLoc π₂.op.toLoc (π₁ ≫ c i).op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← pullback.condition])).hom.toNatTrans.app M₂) =
      ((F.mapComp' (c i).op.toLoc π₁.op.toLoc (π₁ ≫ c i).op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp])).inv.toNatTrans.app M₁ ≫
        (F.mapComp' (c j).op.toLoc π₂.op.toLoc (π₁ ≫ c i).op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, ← pullback.condition])).hom.toNatTrans.app M₁) ≫
      (F.map π₂.op.toLoc).toFunctor.map (specGlueIso A g q f₁ f₂ hf₁ hf₂ (c j)).hom := by
  exact descent_comm_expanded_gen Descent.qcohPseudofunctor.{0} (affCoverF Y)
    ((Descent.qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₁))
    ((Descent.qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₂))
    (fun u ↦ (specGlueIso A g q f₁ f₂ hf₁ hf₂ u).hom)
    (fun u v x hx ↦ specGlueIso_pullHom A g q f₁ f₂ hf₁ hf₂ u v x hx)
    (fun h ↦ affCoverF_pullHom_ext h)
    (pullback.fst (affCoverF Y i) (affCoverF Y j) ≫ affCoverF Y i)
    (pullback.fst (affCoverF Y i) (affCoverF Y j))
    (pullback.snd (affCoverF Y i) (affCoverF Y j))
    rfl pullback.condition.symm _ _


private lemma descent_comm_spec_gen {Y : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1})
    {ι : Type} {R_fn : ι → CommRingCat.{0}} (c : ∀ i, Spec (R_fn i) ⟶ Y)
    (M₁ M₂ : F.obj ⟨Opposite.op Y⟩)
    (σ : ∀ {R : CommRingCat.{0}} (u : Spec R ⟶ Y),
      (F.map u.op.toLoc).toFunctor.obj M₁ ⟶ (F.map u.op.toLoc).toFunctor.obj M₂)
    (hσ : ∀ {R R' : CommRingCat.{0}} (u : Spec R ⟶ Y) (v : Spec R' ⟶ Spec R) (x : Spec R' ⟶ Y)
        (hx : v ≫ u = x),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (σ u) v x x hx hx = σ x)
    (hext : ∀ {Z : Scheme.{0}} {S₁ S₂ : Scheme.{0}}
        {N₁ : F.obj ⟨Opposite.op S₁⟩} {N₂ : F.obj ⟨Opposite.op S₂⟩}
        {g₁ : Z ⟶ S₁} {g₂ : Z ⟶ S₂}
        {φ ψ : (F.map g₁.op.toLoc).toFunctor.obj N₁ ⟶ (F.map g₂.op.toLoc).toFunctor.obj N₂},
      (∀ {R : CommRingCat.{0}} (r : Spec R ⟶ Z),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom φ r (r ≫ g₁) (r ≫ g₂) rfl rfl =
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom ψ r (r ≫ g₁) (r ≫ g₂) rfl rfl) → φ = ψ)
    ⦃Z : Scheme.{0}⦄ (q : Z ⟶ Y) ⦃i₁ i₂ : ι⦄ (g₁ : Z ⟶ Spec (R_fn i₁)) (g₂ : Z ⟶ Spec (R_fn i₂))
    (hg₁ : g₁ ≫ c i₁ = q) (hg₂ : g₂ ≫ c i₂ = q) :
    (F.map g₁.op.toLoc).toFunctor.map (σ (c i₁)) ≫
        (Pseudofunctor.DescentData.ofObj (F := F) (f := c) M₂).hom q g₁ g₂ hg₁ hg₂ =
      (Pseudofunctor.DescentData.ofObj (F := F) (f := c) M₁).hom q g₁ g₂ hg₁ hg₂ ≫
        (F.map g₂.op.toLoc).toFunctor.map (σ (c i₂)) :=
  descent_comm_expanded_gen F c M₁ M₂ σ hσ hext q g₁ g₂ hg₁ hg₂
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg₁])
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg₂])


def mkHomGen {Y : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1})
    {ι : Type} {X : ι → Scheme.{0}} (c : ∀ i, X i ⟶ Y)
    (M₁ M₂ : F.obj ⟨Opposite.op Y⟩)
    (φ : ∀ j, (F.map (c j).op.toLoc).toFunctor.obj M₁ ⟶ (F.map (c j).op.toLoc).toFunctor.obj M₂)
    (hcomm : ∀ ⦃Z : Scheme.{0}⦄ (q : Z ⟶ Y) ⦃i₁ i₂ : ι⦄ (g₁ : Z ⟶ X i₁) (g₂ : Z ⟶ X i₂)
      (hg₁ : g₁ ≫ c i₁ = q) (hg₂ : g₂ ≫ c i₂ = q),
      (F.map g₁.op.toLoc).toFunctor.map (φ i₁) ≫
        (Pseudofunctor.DescentData.ofObj (F := F) (f := c) M₂).hom q g₁ g₂ hg₁ hg₂ =
      (Pseudofunctor.DescentData.ofObj (F := F) (f := c) M₁).hom q g₁ g₂ hg₁ hg₂ ≫
        (F.map g₂.op.toLoc).toFunctor.map (φ i₂)) :
    Pseudofunctor.DescentData.ofObj (F := F) (f := c) M₁ ⟶
      Pseudofunctor.DescentData.ofObj (F := F) (f := c) M₂ :=
  { hom := φ
    comm := hcomm }

lemma gluedHomData_comm {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    ⦃Z : Scheme.{0}⦄ (qz : Z ⟶ Y) ⦃i₁ i₂ : Y.affineCover.I₀⦄
    (g₁ : Z ⟶ Spec (affCoverX Y i₁)) (g₂ : Z ⟶ Spec (affCoverX Y i₂))
    (hg₁ : g₁ ≫ affCoverF Y i₁ = qz) (hg₂ : g₂ ≫ affCoverF Y i₂ = qz) :
    (Descent.qcohPseudofunctor.map g₁.op.toLoc).toFunctor.map
        (specGlueIso A g q f₁ f₂ hf₁ hf₂ (affCoverF Y i₁)).hom ≫
      (Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor.{0}) (f := affCoverF Y)
          ((Descent.qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₂))).hom
          qz g₁ g₂ hg₁ hg₂ =
      (Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor.{0}) (f := affCoverF Y)
          ((Descent.qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₁))).hom
          qz g₁ g₂ hg₁ hg₂ ≫
        (Descent.qcohPseudofunctor.map g₂.op.toLoc).toFunctor.map
          (specGlueIso A g q f₁ f₂ hf₁ hf₂ (affCoverF Y i₂)).hom :=
  descent_comm_spec_gen Descent.qcohPseudofunctor.{0} (affCoverF Y) _ _
    (fun u ↦ (specGlueIso A g q f₁ f₂ hf₁ hf₂ u).hom)
    (fun u v x hx ↦ specGlueIso_pullHom A g q f₁ f₂ hf₁ hf₂ u v x hx)
    (fun h ↦ affCoverF_pullHom_ext h) qz g₁ g₂ hg₁ hg₂

def gluedHomData {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q) :
    Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor.{0}) (f := affCoverF Y)
        ((Descent.qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₁)) ⟶
      Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor.{0}) (f := affCoverF Y)
        ((Descent.qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₂)) :=
  mkHomGen Descent.qcohPseudofunctor.{0} (affCoverF Y) _ _
    (fun j ↦ (specGlueIso A g q f₁ f₂ hf₁ hf₂ (affCoverF Y j)).hom)
    (gluedHomData_comm A g q f₁ f₂ hf₁ hf₂)


end Lib.HilbertModularForms.Geometry.Engine
