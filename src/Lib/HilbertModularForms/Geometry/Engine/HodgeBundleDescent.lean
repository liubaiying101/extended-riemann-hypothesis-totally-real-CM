module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent1
public import Lib.HilbertModularForms.Geometry.Engine.SchemeHodgeGlobal
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.DescentData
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

def gluedHom {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q) :
    (Descent.qcohPseudofunctor.map f₁.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₁) ⟶
      (Descent.qcohPseudofunctor.map f₂.op.toLoc).toFunctor.obj (qcohHodgeObj A g p₂) :=
  (Descent.qcohPseudofunctor.fullyFaithfulToDescentData (affCoverF Y)
    (affCoverF_mem_fpqc Y)).preimage (gluedHomData A g q f₁ f₂ hf₁ hf₂)

private lemma affCoverF_gluedHom {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (j : Y.affineCover.I₀) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (gluedHom A g q f₁ f₂ hf₁ hf₂) (affCoverF Y j)
        (affCoverF Y j ≫ f₁) (affCoverF Y j ≫ f₂) rfl rfl =
      (qcohHodgeSpanIso A g q f₁ f₂ hf₁ hf₂ (affCoverF Y j)).hom := by
  have h := congrArg (fun d ↦ d.hom j)
    ((Descent.qcohPseudofunctor.fullyFaithfulToDescentData (affCoverF Y)
      (affCoverF_mem_fpqc Y)).map_preimage (gluedHomData A g q f₁ f₂ hf₁ hf₂))
  change (Descent.qcohPseudofunctor.map (affCoverF Y j).op.toLoc).toFunctor.map
      (gluedHom A g q f₁ f₂ hf₁ hf₂) = (specGlueIso A g q f₁ f₂ hf₁ hf₂ (affCoverF Y j)).hom at h
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [h]; dsimp only [specGlueIso, Iso.trans_hom, Iso.symm_hom]; rw [mapCompIso_inv, mapCompIso_hom]
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app_assoc,
    Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]

private lemma spec_pullHom_gluedHom {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ R : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (u : Spec R ⟶ Y) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (gluedHom A g q f₁ f₂ hf₁ hf₂) u
        (u ≫ f₁) (u ≫ f₂) rfl rfl = (qcohHodgeSpanIso A g q f₁ f₂ hf₁ hf₂ u).hom := by
  have hpb : Sieve.ofArrows (fun j ↦ pullback u (affCoverF Y j))
      (fun j ↦ pullback.fst u (affCoverF Y j)) ∈ Scheme.fpqcTopology (Spec R) := by
    refine Scheme.fpqcTopology.superset_covering ?_
      (Scheme.fpqcTopology.pullback_stable u (affCoverF_mem_fpqc Y))
    intro Z a ha; obtain ⟨W, b, c, hc, hbc⟩ := ha; cases hc with
    | mk j => exact ⟨pullback u (affCoverF Y j), pullback.lift a b (by simp [hbc]),
        pullback.fst u (affCoverF Y j), Presieve.ofArrows.mk j, by simp⟩
  refine Pseudofunctor.IsPrestack.pullHom_ext hpb fun Z g' hg' ↦ ?_
  obtain ⟨W, a, b, hb, rfl⟩ := hg'; cases hb with
  | mk j =>
    refine affCoverF_pullHom_ext fun r ↦ ?_
    let ga := r ≫ a ≫ pullback.fst u (affCoverF Y j)
    let gb := r ≫ a ≫ pullback.snd u (affCoverF Y j)
    have hgab : ga ≫ u = gb ≫ affCoverF Y j := by simp [ga, gb, pullback.condition]
    rw [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom,
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom,
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom]
    have hR : ∀ (uf₁ : Spec _ ⟶ Spec R₁) (uf₂ : Spec _ ⟶ Spec R₂)
        (h1 : ga ≫ (u ≫ f₁) = uf₁) (h2 : ga ≫ (u ≫ f₂) = uf₂)
        (h1' : (ga ≫ u) ≫ f₁ = uf₁) (h2' : (ga ≫ u) ≫ f₂ = uf₂),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (qcohHodgeSpanIso A g q f₁ f₂ hf₁ hf₂ u).hom
            ga uf₁ uf₂ h1 h2 =
          (qcohHodgePullIso A g p₁ ((ga ≫ u) ≫ q) uf₁ (by rw [← h1', Category.assoc, hf₁])).hom ≫
            (qcohHodgePullIso A g p₂ ((ga ≫ u) ≫ q) uf₂
              (by rw [← h2', Category.assoc, hf₂])).inv := by
      rintro _ _ _ _ rfl rfl
      exact qcohHodgeSpanIso_pullHom A g q f₁ f₂ hf₁ hf₂ u ga (ga ≫ u) rfl
    have hL : ∀ (uf₁ : Spec _ ⟶ Spec R₁) (uf₂ : Spec _ ⟶ Spec R₂)
        (h1 : (ga ≫ u) ≫ f₁ = uf₁) (h2 : (ga ≫ u) ≫ f₂ = uf₂),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (gluedHom A g q f₁ f₂ hf₁ hf₂)
            (ga ≫ u) uf₁ uf₂ h1 h2 =
          (qcohHodgePullIso A g p₁ ((ga ≫ u) ≫ q) uf₁ (by rw [← h1, Category.assoc, hf₁])).hom ≫
            (qcohHodgePullIso A g p₂ ((ga ≫ u) ≫ q) uf₂
              (by rw [← h2, Category.assoc, hf₂])).inv := by
      rintro _ _ rfl rfl
      have hL1 : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (gluedHom A g q f₁ f₂ hf₁ hf₂)
            (ga ≫ u) ((ga ≫ u) ≫ f₁) ((ga ≫ u) ≫ f₂) rfl rfl =
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (gluedHom A g q f₁ f₂ hf₁ hf₂)
              (affCoverF Y j) (affCoverF Y j ≫ f₁) (affCoverF Y j ≫ f₂) rfl rfl)
            gb ((ga ≫ u) ≫ f₁) ((ga ≫ u) ≫ f₂) (by rw [← Category.assoc, hgab])
            (by rw [← Category.assoc, hgab]) := by
        rw [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom]; congr 1
      rw [hL1, affCoverF_gluedHom,
        qcohHodgeSpanIso_pullHom A g q f₁ f₂ hf₁ hf₂ (affCoverF Y j) gb (ga ≫ u) hgab.symm]
      rfl
    exact (hL _ _ (by simp [ga]) (by simp [ga])).trans
      (hR _ _ _ _ (by simp [ga]) (by simp [ga])).symm


lemma gluedHom_pullHom {S Y' Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (k : Y' ⟶ Y) (q : Y ⟶ S) (q' : Y' ⟶ S)
    (hq : k ≫ q = q') {R₁ R₂ : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q)
    (kf₁ : Y' ⟶ Spec R₁) (kf₂ : Y' ⟶ Spec R₂) (hkf₁ : k ≫ f₁ = kf₁) (hkf₂ : k ≫ f₂ = kf₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (gluedHom A g q f₁ f₂ hf₁ hf₂) k kf₁ kf₂ hkf₁ hkf₂ =
      gluedHom A g q' kf₁ kf₂ (by rw [← hkf₁, Category.assoc, hf₁, hq])
        (by rw [← hkf₂, Category.assoc, hf₂, hq]) := by
  subst hkf₁ hkf₂ hq
  refine affCoverF_pullHom_ext fun {R} u ↦ ?_
  rw [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom,
    spec_pullHom_gluedHom A g (k ≫ q) (k ≫ f₁) (k ≫ f₂) _ _ u]
  have h : ∀ (uf₁ : Spec R ⟶ Spec R₁) (uf₂ : Spec R ⟶ Spec R₂) (uq : Spec R ⟶ S)
      (h1 : (u ≫ k) ≫ f₁ = uf₁) (h2 : (u ≫ k) ≫ f₂ = uf₂) (hq' : (u ≫ k) ≫ q = uq),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (gluedHom A g q f₁ f₂ hf₁ hf₂) (u ≫ k) uf₁ uf₂ h1 h2 =
        (qcohHodgePullIso A g p₁ uq uf₁ (by rw [← h1, Category.assoc, hf₁, hq'])).hom ≫
          (qcohHodgePullIso A g p₂ uq uf₂ (by rw [← h2, Category.assoc, hf₂, hq'])).inv := by
    rintro _ _ _ rfl rfl rfl; exact spec_pullHom_gluedHom A g q f₁ f₂ hf₁ hf₂ (u ≫ k)
  exact h _ _ _ (Category.assoc u k f₁) (Category.assoc u k f₂) (Category.assoc u k q)

lemma gluedHom_self {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R : CommRingCat.{0}} {p : Spec R ⟶ S} (f : Y ⟶ Spec R) (hf : f ≫ p = q) :
    gluedHom A g q f f hf hf = 𝟙 _ := by
  refine affCoverF_pullHom_ext fun u ↦ ?_
  rw [spec_pullHom_gluedHom, Pseudofunctor.pullHom_id_self]
  dsimp only [qcohHodgeSpanIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Iso.hom_inv_id]

lemma gluedHom_comp {S Y : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (q : Y ⟶ S)
    {R₁ R₂ R₃ : CommRingCat.{0}} {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S} {p₃ : Spec R₃ ⟶ S}
    (f₁ : Y ⟶ Spec R₁) (f₂ : Y ⟶ Spec R₂) (f₃ : Y ⟶ Spec R₃)
    (hf₁ : f₁ ≫ p₁ = q) (hf₂ : f₂ ≫ p₂ = q) (hf₃ : f₃ ≫ p₃ = q) :
    gluedHom A g q f₁ f₂ hf₁ hf₂ ≫ gluedHom A g q f₂ f₃ hf₂ hf₃ = gluedHom A g q f₁ f₃ hf₁ hf₃ := by
  refine affCoverF_pullHom_ext fun u ↦ ?_
  rw [Pseudofunctor.pullHom_comp _ _ u (u ≫ f₁) (u ≫ f₂) (u ≫ f₃) rfl rfl rfl,
    spec_pullHom_gluedHom, spec_pullHom_gluedHom, spec_pullHom_gluedHom]
  dsimp only [qcohHodgeSpanIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

def hodgeDescentDatum (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    Descent.qcohPseudofunctor.DescentData (fun i : AffPair S ↦ i.2) where
  obj i := qcohHodgeObj A g i.2
  hom _ q _ _ f₁ f₂ hf₁ hf₂ := gluedHom A g q f₁ f₂ hf₁ hf₂
  pullHom_hom _ _ k q q' hq _ _ f₁ f₂ hf₁ hf₂ kf₁ kf₂ hkf₁ hkf₂ :=
    gluedHom_pullHom A g k q q' hq f₁ f₂ hf₁ hf₂ kf₁ kf₂ hkf₁ hkf₂
  hom_self _ q _ f hf := gluedHom_self A g q f hf
  hom_comp _ q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃ := gluedHom_comp A g q f₁ f₂ f₃ hf₁ hf₂ hf₃

lemma hodgeSpecCover_mem_fpqc (S : Scheme.{0}) :
    Sieve.ofArrows (fun i : AffPair S ↦ Spec i.1) (fun i ↦ i.2) ∈ Scheme.fpqcTopology S := by
  refine Scheme.fpqcTopology.superset_covering ?_ (affCoverF_mem_fpqc S)
  intro Z g hg; obtain ⟨W, a, b, hb, rfl⟩ := hg; cases hb with
  | mk j => exact ⟨Spec (affCoverX S j), a, affCoverF S j,
      Presieve.ofArrows.mk (⟨affCoverX S j, affCoverF S j⟩ : AffPair S), rfl⟩

lemma gluedHom_spec {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R R₁ R₂ : CommRingCat.{0}} (q : Spec R ⟶ S)
    {p₁ : Spec R₁ ⟶ S} {p₂ : Spec R₂ ⟶ S}
    (v₁ : Spec R ⟶ Spec R₁) (v₂ : Spec R ⟶ Spec R₂) (hv₁ : v₁ ≫ p₁ = q) (hv₂ : v₂ ≫ p₂ = q) :
    gluedHom A g q v₁ v₂ hv₁ hv₂ =
      (qcohHodgePullIso A g p₁ q v₁ hv₁).hom ≫ (qcohHodgePullIso A g p₂ q v₂ hv₂).inv := by
  refine affCoverF_pullHom_ext (M₁ := qcohHodgeObj A g p₁) (M₂ := qcohHodgeObj A g p₂) fun u ↦ ?_
  rw [spec_pullHom_gluedHom]
  exact (qcohHodgePullIso_span_pullHom A g q v₁ v₂ hv₁ hv₂ u (u ≫ v₁) (u ≫ v₂) (u ≫ q) rfl rfl rfl).symm



private lemma finish_descent_comm {C : Type*} [Category C]
    (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat) {S X₁ X₂ : C}
    (E : F.obj ⟨Opposite.op S⟩)
    (p₁ : X₁ ⟶ S) (p₂ : X₂ ⟶ S) (φ : X₂ ⟶ X₁)
    {M₁ : F.obj ⟨Opposite.op X₁⟩} {M₂ : F.obj ⟨Opposite.op X₂⟩}
    (f₁ : (F.map p₁.op.toLoc).toFunctor.obj E ⟶ M₁)
    (f₂ : (F.map p₂.op.toLoc).toFunctor.obj E ⟶ M₂)
    (m : (F.map φ.op.toLoc).toFunctor.obj M₁ ⟶ M₂)
    (hp₁ hp₁' : p₁.op.toLoc ≫ φ.op.toLoc = p₂.op.toLoc)
    (hp₂ : p₂.op.toLoc ≫ (𝟙 X₂).op.toLoc = p₂.op.toLoc)
    (h : (F.map φ.op.toLoc).toFunctor.map f₁ ≫ m ≫
        (F.mapId ⟨Opposite.op X₂⟩).inv.toNatTrans.app M₂ =
      ((F.mapComp' p₁.op.toLoc φ.op.toLoc p₂.op.toLoc hp₁).inv.toNatTrans.app E ≫
        (F.mapComp' p₂.op.toLoc (𝟙 X₂).op.toLoc p₂.op.toLoc hp₂).hom.toNatTrans.app E) ≫
        (F.map (𝟙 X₂).op.toLoc).toFunctor.map f₂) :
    (F.map φ.op.toLoc).toFunctor.map f₁ ≫ m =
      (F.mapComp' p₁.op.toLoc φ.op.toLoc p₂.op.toLoc hp₁').inv.toNatTrans.app E ≫ f₂ := by
  obtain rfl : hp₁ = hp₁' := rfl
  have hcid : (F.mapComp' p₂.op.toLoc (𝟙 X₂).op.toLoc p₂.op.toLoc hp₂).hom.toNatTrans.app E =
      (F.mapId ⟨Opposite.op X₂⟩).inv.toNatTrans.app ((F.map p₂.op.toLoc).toFunctor.obj E) := by
    simpa [Functor.comp_obj] using F.mapComp'_comp_id_hom_app p₂.op.toLoc E
  have hidE : (F.mapId ⟨Opposite.op X₂⟩).inv.toNatTrans.app ((F.map p₂.op.toLoc).toFunctor.obj E) ≫
      (F.map (𝟙 X₂).op.toLoc).toFunctor.map f₂ =
      f₂ ≫ (F.mapId ⟨Opposite.op X₂⟩).inv.toNatTrans.app M₂ := by
    simpa [Cat.Hom.toNatIso_inv, Functor.id_map] using
      ((Cat.Hom.toNatIso (F.mapId ⟨Opposite.op X₂⟩)).inv.naturality f₂).symm
  have h1 := h.trans (Category.assoc _ _ _)
  rw [hcid] at h1
  have h1' :
      (F.map φ.op.toLoc).toFunctor.map f₁ ≫ m ≫
        (F.mapId ⟨Opposite.op X₂⟩).inv.toNatTrans.app M₂ =
      (F.mapComp' p₁.op.toLoc φ.op.toLoc p₂.op.toLoc hp₁).inv.toNatTrans.app E ≫
        f₂ ≫ (F.mapId ⟨Opposite.op X₂⟩).inv.toNatTrans.app M₂ := by
    erw [hidE] at h1; exact h1
  have h2 := congrArg (· ≫ (F.mapId ⟨Opposite.op X₂⟩).hom.toNatTrans.app M₂) h1'
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app] at h2
  erw [Category.comp_id, Category.comp_id] at h2
  exact h2



/-- Existence of a global invertible sheaf on `S` with coherent pullbacks to `hodgeLine`. -/
theorem exists_globalHodgeLine_with_data (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    ∃ L : InvertibleSheaf S,
      ∃ e : ∀ {R : CommRingCat.{0}} (p : Spec R ⟶ S),
          (Descent.qcohPseudofunctor.map p.op.toLoc).toFunctor.obj
              ((InvertibleSheaf.toQuasicoherent S).obj L) ≅ qcohHodgeObj A g p,
        ∀ {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (p₂ : Spec R₂ ⟶ S)
          (φ : Spec R₂ ⟶ Spec R₁) (hφ : φ ≫ p₁ = p₂),
          (Descent.qcohPseudofunctor.map φ.op.toLoc).toFunctor.map (e p₁).hom ≫
            (qcohHodgePullIso A g p₁ p₂ φ hφ).hom =
          (Descent.qcohPseudofunctor.mapComp' p₁.op.toLoc φ.op.toLoc p₂.op.toLoc
            (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hφ])).inv.toNatTrans.app
              ((InvertibleSheaf.toQuasicoherent S).obj L) ≫ (e p₂).hom := by
  obtain ⟨L, ⟨e₀⟩⟩ := Descent.exists_invertibleSheaf_nonempty_iso_of_mem_fpqcTopology
    (fun i : AffPair S ↦ i.2) (hodgeSpecCover_mem_fpqc S) (hodgeDescentDatum S A g) fun i ↦ by
      have := smooth_baseChange A g i.2; exact (hodgeLine i.1 (A.baseChange i.2) g).property
  let F := Descent.qcohPseudofunctor.{0}
  refine ⟨L, fun p ↦ Pseudofunctor.DescentData.isoApp e₀ ⟨_, p⟩, fun {R₁ R₂} p₁ p₂ φ hφ ↦ ?_⟩
  have hcomm := e₀.hom.comm p₂ (i₁ := ⟨R₁, p₁⟩) (i₂ := ⟨R₂, p₂⟩)
    φ (𝟙 (Spec R₂)) hφ (Category.id_comp p₂)
  dsimp only [hodgeDescentDatum] at hcomm
  rw (config := { transparency := .default }) [Pseudofunctor.DescentData.toDescentData_obj_hom,
    Pseudofunctor.compIso_inv, Pseudofunctor.compIso_hom] at hcomm
  dsimp only at hcomm
  have hqinv : (qcohHodgePullIso A g p₂ p₂ (𝟙 (Spec R₂)) (Category.id_comp p₂)).inv =
      (F.mapId ⟨Opposite.op (Spec R₂)⟩).inv.toNatTrans.app (qcohHodgeObj A g p₂) :=
    congrArg Iso.inv (Iso.ext
      (α := qcohHodgePullIso A g p₂ p₂ (𝟙 (Spec R₂)) (Category.id_comp p₂))
      (β := (Cat.Hom.toNatIso (F.mapId ⟨Opposite.op (Spec R₂)⟩)).app (qcohHodgeObj A g p₂))
      (qcohHodgePullIso_id A g p₂))
  rw (config := { transparency := .default })
    [gluedHom_spec A g p₂ φ (𝟙 (Spec R₂)) hφ (Category.id_comp p₂), hqinv] at hcomm
  rw [Pseudofunctor.DescentData.isoApp_hom, Pseudofunctor.DescentData.isoApp_hom]
  exact finish_descent_comm Descent.qcohPseudofunctor.{0} _ p₁ p₂ φ
    (e₀.hom.hom ⟨R₁, p₁⟩) (e₀.hom.hom ⟨R₂, p₂⟩) (qcohHodgePullIso A g p₁ p₂ φ hφ).hom
    _ _ _ hcomm

/-- The global Hodge determinant invertible sheaf `det(e^* Ω¹_{A/S})` on an arbitrary scheme `S`. -/
def globalHodgeLine (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] : InvertibleSheaf S :=
  (exists_globalHodgeLine_with_data S A g).choose

/-- Pulling back `globalHodgeLine S A g` along `f : Spec (.of R) ⟶ S` yields `hodgeLine`. -/
theorem globalHodgeLine_pullback_spec (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (R : Type) [CommRing R] (f : Spec (.of R) ⟶ S) :
    have : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
      inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom f))
    Nonempty (((InvertibleSheaf.pullback f).obj (globalHodgeLine S A g)).obj ≅
      (hodgeLine R (A.baseChange f) g).obj) := by
  have := smooth_baseChange A g f
  obtain ⟨e, _⟩ := (exists_globalHodgeLine_with_data S A g).choose_spec
  let E : Descent.qcohPseudofunctor.obj ⟨Opposite.op S⟩ :=
    (InvertibleSheaf.toQuasicoherent S).obj (globalHodgeLine S A g)
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj f (globalHodgeLine S A g)) ≪≫
    eqToIso (Descent.qcohPseudofunctor_map_toFunctor_obj_obj f.op.toLoc E).symm ≪≫
    (SheafOfModules.isQuasicoherent (Spec (.of R)).ringCatSheaf).ι.mapIso (e f)⟩

/-- The `k`-th tensor power of `globalHodgeLine`. -/
def globalHodgeLinePow (S : Scheme.{0}) (A : AbelianScheme S) (g k : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] : InvertibleSheaf S :=
  TauCeti.tensorPow (globalHodgeLine S A g) k

/-- Bilinear section multiplication for global Hodge line bundle powers. -/
def globalHodgeLinePowMul (S : Scheme.{0}) (A : AbelianScheme S) (g k₁ k₂ : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    Γ((globalHodgeLinePow S A g k₁).obj, ⊤) →ₗ[Γ(S, ⊤)]
      Γ((globalHodgeLinePow S A g k₂).obj, ⊤) →ₗ[Γ(S, ⊤)]
      Γ((globalHodgeLinePow S A g (k₁ + k₂)).obj, ⊤) :=
  invertibleTensorPowMul (globalHodgeLine S A g) k₁ k₂

end Lib.HilbertModularForms.Geometry.Engine
