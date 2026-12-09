module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoPull
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.GlobalHodgePullback
import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleHodgeIsoPullCoh
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Affine-to-Global Descent Gluing for Étale Hodge-Line Isomorphisms

Provides `localGlobalHodgeEtaleIso`, `invertible_hom_ext_spec`, `glueInvertibleHom`, and
`glueInvertibleHom_pullback_spec` for gluing compatible affine-local `InvertibleSheaf`
morphisms over an arbitrary base scheme `S : Scheme.{0}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section LocalAndDescentHelpers

/-- Affine-local Hodge-line isomorphism over `Spec (.of R)` induced by `φ : A ⟶ B`. -/
def localGlobalHodgeEtaleIso (S : Scheme.{0}) {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : A ⟶ B) [Etale (AbelianScheme.toOverHom φ).left]
    (R : Type) [CommRing R] (p : Spec (.of R) ⟶ S) :
    (InvertibleSheaf.pullback p).obj (globalHodgeLine S B g) ≅
      (InvertibleSheaf.pullback p).obj (globalHodgeLine S A g) :=
  letI := smooth_baseChange A g p
  letI := smooth_baseChange B g p
  let φ_p : A.baseChange p ⟶ B.baseChange p := (AbelianScheme.baseChangeFunctor p).map φ
  letI : Etale (AbelianScheme.toOverHom φ_p).left := etale_baseChangeFunctor_map φ p
  globalHodgeLinePullbackIso S B g R p ≪≫
    hodgeLineEtaleIso R g φ_p ≪≫
    (globalHodgeLinePullbackIso S A g R p).symm

/-- Compatibility of `localGlobalHodgeEtaleIso` with affine pullback `u : Spec R₂ ⟶ Spec R₁`. -/
lemma localGlobalHodgeEtaleIso_pull_comm (S : Scheme.{0}) {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : A ⟶ B) [Etale (AbelianScheme.toOverHom φ).left]
    {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (p₁ : Spec (.of R₁) ⟶ S) (u : Spec (.of R₂) ⟶ Spec (.of R₁)) :
    (InvertibleSheaf.pullback u).map (localGlobalHodgeEtaleIso S g φ R₁ p₁).hom =
      (InvertibleSheaf.pullbackComp u p₁).hom.app (globalHodgeLine S B g) ≫
        (localGlobalHodgeEtaleIso S g φ R₂ (u ≫ p₁)).hom ≫
        (InvertibleSheaf.pullbackComp u p₁).inv.app (globalHodgeLine S A g) := by
  have := smooth_baseChange A g p₁; have := smooth_baseChange B g p₁
  have := smooth_baseChange A g (u ≫ p₁); have := smooth_baseChange B g (u ≫ p₁)
  have hPB_B := congrArg (· ≫ (hodgeLinePullbackIso B g p₁ (u ≫ p₁) u rfl).inv)
    (globalHodgeLinePullbackIso_comp S B g p₁ u)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hPB_B
  have hPB_B' : (InvertibleSheaf.pullback u).map (globalHodgeLinePullbackIso S B g R₁ p₁).hom =
      (InvertibleSheaf.pullbackComp u p₁).hom.app (globalHodgeLine S B g) ≫
        (globalHodgeLinePullbackIso S B g R₂ (u ≫ p₁)).hom ≫
        (hodgeLinePullbackIso B g p₁ (u ≫ p₁) u rfl).inv := by
    rw [← cancel_epi ((InvertibleSheaf.pullbackComp u p₁).inv.app (globalHodgeLine S B g)),
      ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    exact hPB_B.symm
  have hPB_A : (InvertibleSheaf.pullback u).map (globalHodgeLinePullbackIso S A g R₁ p₁).inv =
      (hodgeLinePullbackIso A g p₁ (u ≫ p₁) u rfl).hom ≫
        (globalHodgeLinePullbackIso S A g R₂ (u ≫ p₁)).inv ≫
        (InvertibleSheaf.pullbackComp u p₁).inv.app (globalHodgeLine S A g) := by
    rw [← cancel_epi ((InvertibleSheaf.pullback u).map (globalHodgeLinePullbackIso S A g R₁ p₁).hom),
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      ← cancel_mono ((InvertibleSheaf.pullbackComp u p₁).hom.app (globalHodgeLine S A g))]
    simp only [Category.id_comp, Category.assoc]
    have hcomp := globalHodgeLinePullbackIso_comp S A g p₁ u
    rw [← cancel_epi ((InvertibleSheaf.pullbackComp u p₁).inv.app (globalHodgeLine S A g))]
    simp only [← Category.assoc] at hcomp ⊢
    rw [← hcomp]; simp
  let φ₁ : A.baseChange p₁ ⟶ B.baseChange p₁ := (AbelianScheme.baseChangeFunctor p₁).map φ
  let φ₂ : A.baseChange (u ≫ p₁) ⟶ B.baseChange (u ≫ p₁) :=
    (AbelianScheme.baseChangeFunctor (u ≫ p₁)).map φ
  have : Etale (AbelianScheme.toOverHom φ₁).left := etale_baseChangeFunctor_map φ p₁
  have : Etale (AbelianScheme.toOverHom φ₂).left := etale_baseChangeFunctor_map φ (u ≫ p₁)
  have hEt := hodgeLineEtaleIso_pull_comm g φ p₁ (u ≫ p₁) u rfl
  have hEt' : (hodgeLinePullbackIso B g p₁ (u ≫ p₁) u rfl).inv ≫
      (InvertibleSheaf.pullback u).map (hodgeLineEtaleIso R₁ g φ₁).hom ≫
      (hodgeLinePullbackIso A g p₁ (u ≫ p₁) u rfl).hom =
      (hodgeLineEtaleIso R₂ g φ₂).hom := by
    have h0 := congrArg ((hodgeLinePullbackIso B g p₁ (u ≫ p₁) u rfl).inv ≫ ·) hEt
    simp only [Iso.inv_hom_id_assoc] at h0
    exact h0
  simp only [localGlobalHodgeEtaleIso, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc]
  rw [hPB_B', hPB_A]
  simp only [Category.assoc]
  slice_lhs 3 5 => exact hEt'
  rfl

lemma localGlobalHodgeEtaleIso_inv_pull_comm (S : Scheme.{0}) {A B : AbelianScheme S} (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (φ : A ⟶ B) [Etale (AbelianScheme.toOverHom φ).left]
    {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (p₁ : Spec (.of R₁) ⟶ S) (u : Spec (.of R₂) ⟶ Spec (.of R₁)) :
    (InvertibleSheaf.pullback u).map (localGlobalHodgeEtaleIso S g φ R₁ p₁).inv =
      (InvertibleSheaf.pullbackComp u p₁).hom.app (globalHodgeLine S A g) ≫
        (localGlobalHodgeEtaleIso S g φ R₂ (u ≫ p₁)).inv ≫
        (InvertibleSheaf.pullbackComp u p₁).inv.app (globalHodgeLine S B g) := by
  rw [← cancel_epi ((InvertibleSheaf.pullback u).map (localGlobalHodgeEtaleIso S g φ R₁ p₁).hom),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    localGlobalHodgeEtaleIso_pull_comm]
  simp only [Category.assoc]
  slice_rhs 3 4 => rw [Iso.inv_hom_id_app]
  simp only [Category.id_comp]
  slice_rhs 2 3 => rw [Iso.hom_inv_id]
  simp only [Category.id_comp]
  rw [Iso.hom_inv_id_app]
  rfl

abbrev qcohObj {S : Scheme.{0}} (L : InvertibleSheaf S) :
    Descent.qcohPseudofunctor.obj ⟨op S⟩ :=
  (InvertibleSheaf.toQuasicoherent S).obj L

/-- Transport a morphism of pulled-back `InvertibleSheaf`s to `Descent.qcohPseudofunctor`. -/
def localQcohHom {S T : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S} (p : T ⟶ S)
    (α : (InvertibleSheaf.pullback p).obj L₁ ⟶ (InvertibleSheaf.pullback p).obj L₂) :
    (Descent.qcohPseudofunctor.map p.op.toLoc).toFunctor.obj (qcohObj L₁) ⟶
      (Descent.qcohPseudofunctor.map p.op.toLoc).toFunctor.obj (qcohObj L₂) :=
  ObjectProperty.homMk
    (eqToHom (InvertibleSheaf.pullback_obj_obj p L₁).symm ≫ α.hom ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj p L₂))

lemma localQcohHom_hom {S T : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S} (p : T ⟶ S)
    (α : (InvertibleSheaf.pullback p).obj L₁ ⟶ (InvertibleSheaf.pullback p).obj L₂) :
    (localQcohHom p α).hom = eqToHom (InvertibleSheaf.pullback_obj_obj p L₁).symm ≫ α.hom ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj p L₂) := rfl

lemma localQcohHom_map {S T : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S} (p : T ⟶ S)
    (φ : L₁ ⟶ L₂) :
    (Descent.qcohPseudofunctor.map p.op.toLoc).toFunctor.map
        ((InvertibleSheaf.toQuasicoherent S).map φ : qcohObj L₁ ⟶ qcohObj L₂) =
      localQcohHom p ((InvertibleSheaf.pullback p).map φ) := by
  apply ObjectProperty.hom_ext
  have hm : ((Descent.qcohPseudofunctor.map p.op.toLoc).toFunctor.map
      ((InvertibleSheaf.toQuasicoherent S).map φ : qcohObj L₁ ⟶ qcohObj L₂)).hom =
      (Scheme.Modules.pullback p).map φ.hom := rfl
  rw [hm, localQcohHom_hom, InvertibleSheaf.pullback_map]
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
  rfl

lemma localQcohHom_pullHom {S Y Y' : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S}
    {p : Y ⟶ S} (u : Y' ⟶ Y) (q : Y' ⟶ S) (hq : u ≫ p = q)
    {α : (InvertibleSheaf.pullback p).obj L₁ ⟶ (InvertibleSheaf.pullback p).obj L₂}
    {β : (InvertibleSheaf.pullback q).obj L₁ ⟶ (InvertibleSheaf.pullback q).obj L₂}
    (hαβ : (InvertibleSheaf.pullback u).map α =
      (InvertibleSheaf.pullbackComp u p).hom.app L₁ ≫
        eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj L₁) hq) ≫
        β ≫ eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj L₂) hq.symm) ≫
        (InvertibleSheaf.pullbackComp u p).inv.app L₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := Descent.qcohPseudofunctor) (localQcohHom p α) u q q hq hq =
      localQcohHom q β := by
  subst hq
  apply ObjectProperty.hom_ext
  have hαβ' := congrArg (·.hom) hαβ
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_hom_app_hom,
    InvertibleSheaf.pullbackComp_inv_app_hom, eqToHom_refl, Category.id_comp, Category.assoc] at hαβ'
  have hmap : ((Descent.qcohPseudofunctor.map u.op.toLoc).toFunctor.map (localQcohHom p α)).hom =
      (Scheme.Modules.pullback u).map (localQcohHom p α).hom := rfl
  change ((Descent.qcohPseudofunctor.mapComp' p.op.toLoc u.op.toLoc (u ≫ p).op.toLoc _).hom.toNatTrans.app
      (qcohObj L₁)).hom ≫
    ((Descent.qcohPseudofunctor.map u.op.toLoc).toFunctor.map (localQcohHom p α)).hom ≫
    ((Descent.qcohPseudofunctor.mapComp' p.op.toLoc u.op.toLoc (u ≫ p).op.toLoc _).inv.toNatTrans.app
      (qcohObj L₂)).hom =
    (localQcohHom (u ≫ p) β).hom
  have hMod : (Scheme.Modules.pullbackComp u p).inv.app L₁.obj ≫
      (Scheme.Modules.pullback u).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj p L₁).symm ≫ α.hom ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj p L₂)) ≫
      (Scheme.Modules.pullbackComp u p).hom.app L₂.obj =
      eqToHom (InvertibleSheaf.pullback_obj_obj (u ≫ p) L₁).symm ≫ β.hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (u ≫ p) L₂) := by
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    have hα : (Scheme.Modules.pullback u).map α.hom =
        eqToHom (InvertibleSheaf.pullback_obj_obj u ((InvertibleSheaf.pullback p).obj L₁)).symm ≫
          ((InvertibleSheaf.pullback u).map α).hom ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj u ((InvertibleSheaf.pullback p).obj L₂)) := by
      rw [InvertibleSheaf.pullback_map]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    rw [hα, hαβ']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
    rw [← Category.assoc ((Scheme.Modules.pullbackComp u p).inv.app L₁.obj),
      Iso.inv_hom_id_app, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
  rw [Descent.qcohPseudofunctor_mapComp'_hom_toNatTrans_app_hom p u (u ≫ p) rfl (qcohObj L₁),
    Descent.qcohPseudofunctor_mapComp'_inv_toNatTrans_app_hom p u (u ≫ p) rfl (qcohObj L₂), hmap,
    localQcohHom_hom, localQcohHom_hom]
  have hRefl₁ : (Scheme.Modules.pullbackCongr (rfl : u ≫ p = u ≫ p)).inv.app (qcohObj L₁).obj =
      𝟙 _ := by simp [Scheme.Modules.pullbackCongr]; rfl
  have hRefl₂ : (Scheme.Modules.pullbackCongr (rfl : u ≫ p = u ≫ p)).hom.app (qcohObj L₂).obj =
      𝟙 _ := by simp [Scheme.Modules.pullbackCongr]; rfl
  rw [hRefl₁, Category.id_comp, hRefl₂, Category.comp_id]
  exact hMod

/-- Extensionality for morphisms of invertible sheaves on `S` via affine pullbacks. -/
lemma invertible_hom_ext_spec {S : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S} {f g : L₁ ⟶ L₂}
    (h : ∀ (R : Type) [CommRing R] (p : Spec (.of R) ⟶ S),
      (InvertibleSheaf.pullback p).map f = (InvertibleSheaf.pullback p).map g) :
    f = g := by
  apply ObjectProperty.hom_ext
  have hq : (InvertibleSheaf.toQuasicoherent S).map f =
      (InvertibleSheaf.toQuasicoherent S).map g := by
    refine (Descent.qcohPseudofunctor.fullyFaithfulToDescentData
      (affCoverF S) (affCoverF_mem_fpqc S)).map_injective ?_
    ext j
    change (Descent.qcohPseudofunctor.map (affCoverF S j).op.toLoc).toFunctor.map
        ((InvertibleSheaf.toQuasicoherent S).map f) =
      (Descent.qcohPseudofunctor.map (affCoverF S j).op.toLoc).toFunctor.map
        ((InvertibleSheaf.toQuasicoherent S).map g)
    rw [localQcohHom_map, localQcohHom_map]
    have hj : (InvertibleSheaf.pullback (affCoverF S j)).map f =
        (InvertibleSheaf.pullback (affCoverF S j)).map g := h (affCoverX S j) (affCoverF S j)
    rw [hj]
  exact congrArg (·.hom) hq

def refineIdx {S : Scheme.{0}} {R : CommRingCat.{0}} (p : Spec R ⟶ S) : Type 1 :=
  Σ R' : CommRingCat.{0}, { u : Spec R' ⟶ Spec R //
    ∃ j : S.affineCover.I₀, ∃ v : Spec R' ⟶ Spec (affCoverX S j), u ≫ p = v ≫ affCoverF S j }

lemma refineIdx_mem_fpqc {S : Scheme.{0}} {R : CommRingCat.{0}} (p : Spec R ⟶ S) :
    Sieve.ofArrows (fun i : refineIdx p ↦ Spec i.1) (fun i ↦ i.2.1) ∈
      Scheme.fpqcTopology (Spec R) := by
  refine Scheme.fpqcTopology.transitive
    (Scheme.fpqcTopology.pullback_stable p (affCoverF_mem_fpqc S)) _ ?_
  intro Y f hf
  rw [Sieve.pullback_apply] at hf
  rcases hf with ⟨Z, g, w, ⟨j⟩, hfac⟩
  apply Scheme.fpqcTopology.superset_covering _ (affCoverF_mem_fpqc _)
  intro W u hu
  rcases hu with ⟨Y', a, b, ⟨k⟩, rfl⟩
  rw [Sieve.pullback_apply]
  let idx : refineIdx p := ⟨affCoverX _ k, ⟨affCoverF _ k ≫ f, j, affCoverF _ k ≫ g, by
    calc affCoverF _ k ≫ f ≫ p = affCoverF _ k ≫ (g ≫ affCoverF S j) := by rw [hfac]
      _ = (affCoverF _ k ≫ g) ≫ affCoverF S j := (Category.assoc _ _ _).symm⟩⟩
  exact ⟨Spec (affCoverX _ k), a, affCoverF _ k ≫ f, ⟨idx⟩, (Category.assoc _ _ _).symm⟩

private lemma pullback_family_compat {S : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S}
    (α : ∀ (R : CommRingCat.{0}) (p : Spec R ⟶ S),
      (InvertibleSheaf.pullback p).obj L₁ ⟶ (InvertibleSheaf.pullback p).obj L₂)
    (hpull : ∀ {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (u : Spec R₂ ⟶ Spec R₁),
      (InvertibleSheaf.pullback u).map (α R₁ p₁) =
        (InvertibleSheaf.pullbackComp u p₁).hom.app L₁ ≫ α R₂ (u ≫ p₁) ≫
          (InvertibleSheaf.pullbackComp u p₁).inv.app L₂)
    {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (u : Spec R₂ ⟶ Spec R₁)
    {q : Spec R₂ ⟶ S} (hq : u ≫ p₁ = q) :
    (InvertibleSheaf.pullback u).map (α R₁ p₁) =
      (InvertibleSheaf.pullbackComp u p₁).hom.app L₁ ≫
        eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj L₁) hq) ≫
        α R₂ q ≫ eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj L₂) hq.symm) ≫
        (InvertibleSheaf.pullbackComp u p₁).inv.app L₂ := by
  subst hq; simpa [Category.assoc] using hpull p₁ u

/-- Auxiliary descent-datum morphism constructed from a pullback-compatible family. -/
def glueDescentHom {S : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S}
    (α : ∀ (R : CommRingCat.{0}) (p : Spec R ⟶ S),
      (InvertibleSheaf.pullback p).obj L₁ ⟶ (InvertibleSheaf.pullback p).obj L₂)
    (hpull : ∀ {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (u : Spec R₂ ⟶ Spec R₁),
      (InvertibleSheaf.pullback u).map (α R₁ p₁) =
        (InvertibleSheaf.pullbackComp u p₁).hom.app L₁ ≫ α R₂ (u ≫ p₁) ≫
          (InvertibleSheaf.pullbackComp u p₁).inv.app L₂) :
    Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor) (f := affCoverF S) (qcohObj L₁) ⟶
      Pseudofunctor.DescentData.ofObj (F := Descent.qcohPseudofunctor) (f := affCoverF S) (qcohObj L₂) :=
  let F := Descent.qcohPseudofunctor
  let M₁ := qcohObj L₁
  let M₂ := qcohObj L₂
  mkHomGen F (affCoverF S) M₁ M₂
    (fun j ↦ localQcohHom (affCoverF S j) (α (affCoverX S j) (affCoverF S j)))
    (fun Z q i₁ i₂ g₁ g₂ hg₁ hg₂ ↦ by
      have h1' : (affCoverF S i₁).op.toLoc ≫ g₁.op.toLoc = q.op.toLoc := by
        rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg₁]
      have h2' : (affCoverF S i₂).op.toLoc ≫ g₂.op.toLoc = q.op.toLoc := by
        rw [← Quiver.Hom.comp_toLoc, ← op_comp, hg₂]
      let iComp₁ := F.mapComp' (affCoverF S i₁).op.toLoc g₁.op.toLoc q.op.toLoc h1'
      let iComp₂ := F.mapComp' (affCoverF S i₂).op.toLoc g₂.op.toLoc q.op.toLoc h2'
      have : IsIso (iComp₁.hom.toNatTrans.app M₁) := ⟨⟨iComp₁.inv.toNatTrans.app M₁,
        congrArg (·.toNatTrans.app M₁) iComp₁.hom_inv_id, congrArg (·.toNatTrans.app M₁) iComp₁.inv_hom_id⟩⟩
      have : IsIso (iComp₂.inv.toNatTrans.app M₂) := ⟨⟨iComp₂.hom.toNatTrans.app M₂,
        congrArg (·.toNatTrans.app M₂) iComp₂.inv_hom_id, congrArg (·.toNatTrans.app M₂) iComp₂.hom_inv_id⟩⟩
      apply (cancel_epi (iComp₁.hom.toNatTrans.app M₁)).1
      apply (cancel_mono (iComp₂.inv.toNatTrans.app M₂)).1
      have heq : Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (F := F) (localQcohHom (affCoverF S i₁) (α _ (affCoverF S i₁))) g₁ q q hg₁ hg₁ =
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            (F := F) (localQcohHom (affCoverF S i₂) (α _ (affCoverF S i₂))) g₂ q q hg₂ hg₂ := by
        apply affCoverF_pullHom_ext
        intro R u
        rw [Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom (F := F)
            (localQcohHom (affCoverF S i₁) (α _ (affCoverF S i₁))) g₁ q q u (u ≫ q) (u ≫ q),
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom (F := F)
            (localQcohHom (affCoverF S i₂) (α _ (affCoverF S i₂))) g₂ q q u (u ≫ q) (u ≫ q)]
        have hu₁ : (u ≫ g₁) ≫ affCoverF S i₁ = u ≫ q := by rw [Category.assoc, hg₁]
        have hu₂ : (u ≫ g₂) ≫ affCoverF S i₂ = u ≫ q := by rw [Category.assoc, hg₂]
        rw [localQcohHom_pullHom (u ≫ g₁) (u ≫ q) hu₁
            (pullback_family_compat α hpull (affCoverF S i₁) (u ≫ g₁) hu₁),
          localQcohHom_pullHom (u ≫ g₂) (u ≫ q) hu₂
            (pullback_family_compat α hpull (affCoverF S i₂) (u ≫ g₂) hu₂)]
      have hic₁ : iComp₁.hom.toNatTrans.app M₁ ≫ iComp₁.inv.toNatTrans.app M₁ = 𝟙 _ :=
        congrArg (·.toNatTrans.app M₁) iComp₁.hom_inv_id
      have hic₂ : iComp₂.hom.toNatTrans.app M₂ ≫ iComp₂.inv.toNatTrans.app M₂ = 𝟙 _ :=
        congrArg (·.toNatTrans.app M₂) iComp₂.hom_inv_id
      dsimp only [iComp₁, iComp₂] at hic₁ hic₂
      dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
        Pseudofunctor.DescentData.ofObj] at heq ⊢
      simp only [Category.assoc] at heq ⊢
      slice_lhs 4 5 => rw [hic₂]
      slice_rhs 1 2 => rw [hic₁]
      simp only [Category.id_comp, Category.comp_id]
      exact heq)

/-- Glue a compatible family of affine-local morphisms of invertible sheaves on `S`. -/
def glueInvertibleHom {S : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S}
    (α : ∀ (R : CommRingCat.{0}) (p : Spec R ⟶ S),
      (InvertibleSheaf.pullback p).obj L₁ ⟶ (InvertibleSheaf.pullback p).obj L₂)
    (hpull : ∀ {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (u : Spec R₂ ⟶ Spec R₁),
      (InvertibleSheaf.pullback u).map (α R₁ p₁) =
        (InvertibleSheaf.pullbackComp u p₁).hom.app L₁ ≫ α R₂ (u ≫ p₁) ≫
          (InvertibleSheaf.pullbackComp u p₁).inv.app L₂) : L₁ ⟶ L₂ :=
  let ff := Descent.qcohPseudofunctor.fullyFaithfulToDescentData (affCoverF S) (affCoverF_mem_fpqc S)
  ObjectProperty.homMk (ff.preimage (glueDescentHom α hpull)).hom

lemma glueInvertibleHom_pullback_spec {S : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S}
    (α : ∀ (R : CommRingCat.{0}) (p : Spec R ⟶ S),
      (InvertibleSheaf.pullback p).obj L₁ ⟶ (InvertibleSheaf.pullback p).obj L₂)
    (hpull : ∀ {R₁ R₂ : CommRingCat.{0}} (p₁ : Spec R₁ ⟶ S) (u : Spec R₂ ⟶ Spec R₁),
      (InvertibleSheaf.pullback u).map (α R₁ p₁) =
        (InvertibleSheaf.pullbackComp u p₁).hom.app L₁ ≫ α R₂ (u ≫ p₁) ≫
          (InvertibleSheaf.pullbackComp u p₁).inv.app L₂)
    (R : CommRingCat.{0}) (p : Spec R ⟶ S) :
    (InvertibleSheaf.pullback p).map (glueInvertibleHom α hpull) = α R p := by
  let F := Descent.qcohPseudofunctor
  let M₁ := qcohObj L₁
  let M₂ := qcohObj L₂
  let ff := F.fullyFaithfulToDescentData (affCoverF S) (affCoverF_mem_fpqc S)
  let f : M₁ ⟶ M₂ := (InvertibleSheaf.toQuasicoherent S).map (glueInvertibleHom α hpull)
  have hf_aff (j : S.affineCover.I₀) :
      (F.map (affCoverF S j).op.toLoc).toFunctor.map f =
        localQcohHom (affCoverF S j) (α (affCoverX S j) (affCoverF S j)) :=
    congrArg (·.hom j) (ff.map_preimage (glueDescentHom α hpull))
  have hfpqc : (F.map p.op.toLoc).toFunctor.map f = localQcohHom p (α R p) := by
    refine (F.fullyFaithfulToDescentData (fun i : refineIdx p ↦ i.2.1)
      (refineIdx_mem_fpqc p)).map_injective ?_
    ext i
    rcases i with ⟨R', ⟨u, j, v, huv⟩⟩
    let cP := F.mapComp' p.op.toLoc u.op.toLoc (u ≫ p).op.toLoc (by
      rw [← Quiver.Hom.comp_toLoc, ← op_comp])
    let e₁ := cP.hom.toNatTrans.app M₁
    let e₂ := cP.inv.toNatTrans.app M₂
    have : IsIso e₁ := ⟨⟨cP.inv.toNatTrans.app M₁,
      congrArg (·.toNatTrans.app M₁) cP.hom_inv_id, congrArg (·.toNatTrans.app M₁) cP.inv_hom_id⟩⟩
    have : IsIso e₂ := ⟨⟨cP.hom.toNatTrans.app M₂,
      congrArg (·.toNatTrans.app M₂) cP.inv_hom_id, congrArg (·.toNatTrans.app M₂) cP.hom_inv_id⟩⟩
    have hp_aff : Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := F) ((F.map (affCoverF S j).op.toLoc).toFunctor.map f) v (u ≫ p) (u ≫ p) huv.symm huv.symm =
        localQcohHom (u ≫ p) (α R' (u ≫ p)) := by
      rw [hf_aff j]
      exact localQcohHom_pullHom v (u ≫ p) huv.symm
        (pullback_family_compat α hpull (affCoverF S j) v huv.symm)
    rw [Pseudofunctor.pullHom_map (F := F) f (affCoverF S j) v (u ≫ p) huv.symm] at hp_aff
    have heq : Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := F) ((F.map p.op.toLoc).toFunctor.map f) u (u ≫ p) (u ≫ p) rfl rfl =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := F) (localQcohHom p (α R p)) u (u ≫ p) (u ≫ p) rfl rfl := by
      rw [Pseudofunctor.pullHom_map (F := F) f p u (u ≫ p) rfl, hp_aff,
        localQcohHom_pullHom u (u ≫ p) rfl (by simpa using hpull p u)]
    dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom] at heq
    exact (cancel_epi e₁).1 ((cancel_mono e₂).1 heq)
  dsimp only [f] at hfpqc
  rw [localQcohHom_map] at hfpqc
  apply ObjectProperty.hom_ext
  have hhom := congrArg (·.hom) hfpqc
  rw [localQcohHom_hom, localQcohHom_hom] at hhom
  have hcancel : ∀ {A₁ A₂ B₁ B₂ : (Spec R).Modules} (hA : A₁ = A₂) (hB : B₁ = B₂)
      {x y : A₂ ⟶ B₁}, eqToHom hA ≫ x ≫ eqToHom hB = eqToHom hA ≫ y ≫ eqToHom hB → x = y := by
    intro _ _ _ _ hA hB x y hxy; subst hA; subst hB; simpa using hxy
  exact hcancel _ _ hhom

end LocalAndDescentHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
