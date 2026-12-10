module

public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import Mathlib.Tactic.Lemma

/-! # Exposed Projection Formula & Composition Coherence (`g = 1`) -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed TauCeti
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section PushforwardTensorLeftCoherence

universe u

def pfTensorLeftIso {X Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    Scheme.Modules.pushforward f ⋙ tensorLeft E.obj ≅
      tensorLeft ((FiniteLocallyFreeSheaf.pullback f).obj E).obj ⋙ Scheme.Modules.pushforward f :=
  letI := exactPairingObjDual E
  letI := exactPairingObjDual ((FiniteLocallyFreeSheaf.pullback f).obj E)
  haveI : (dual E).obj.IsQuasicoherent := ((toQuasicoherent Y).obj (dual E)).property
  let d : (Scheme.Modules.pullback f).obj (dual E).obj ≅
      (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)).obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (dual E)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (pullbackDualIso f E)
  let e : tensorLeft (dual E).obj ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback f ⋙ tensorLeft (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)).obj :=
    (Functor.Monoidal.commTensorLeft (Scheme.Modules.pullback f) (dual E).obj).symm ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.pullback f) ((curriedTensor X.Modules).mapIso d)
  ((tensorLeftAdjunction E.obj (dual E).obj).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f)).rightAdjointUniq
    (((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (tensorLeftAdjunction ((FiniteLocallyFreeSheaf.pullback f).obj E).obj
        (dual ((FiniteLocallyFreeSheaf.pullback f).obj E)).obj)).ofNatIsoLeft e.symm)

private lemma exactPairing_obj_dual_ev {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X) :
    letI := exactPairingObjDual E
    ε_ E.obj (dual E).obj = (β_ (dual E).obj E.obj).hom ≫ (ihom.ev E.obj).app (𝟙_ X.Modules) := by
  let := exactPairingDualObj E
  change (β_ (dual E).obj E.obj).hom ≫ ε_ (dual E).obj E.obj = _
  rw [exactPairingOfIsIsoDualTensorIhom_evaluation]

private lemma eqToHom_ev {X : Scheme.{u}} {M₁ M₂ : X.Modules} (h : M₁ = M₂) (Y : X.Modules) :
    (eqToHom h ⊗ₘ eqToHom (congrArg (fun M ↦ (ihom M).obj Y) h)) ≫ (ihom.ev M₂).app Y =
      (ihom.ev M₁).app Y := by
  subst h; rw [eqToHom_refl, eqToHom_refl, tensorHom_id, id_whiskerRight, Category.id_comp]

private lemma map_eqToHom_ihom {X : Scheme.{u}} {A B U V : X.Modules} (p : A = B) (z : U ⟶ V) :
    (ihom A).map z ≫ eqToHom (congrArg (fun M ↦ (ihom M).obj V) p) =
      eqToHom (congrArg (fun M ↦ (ihom M).obj U) p) ≫ (ihom B).map z := by
  subst p; simp

private lemma pullback_ev_dual {X Y : Scheme.{u}} (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    letI := exactPairingObjDual E
    letI := exactPairingObjDual ((FiniteLocallyFreeSheaf.pullback f).obj E)
    let E' := (FiniteLocallyFreeSheaf.pullback f).obj E
    let d : (Scheme.Modules.pullback f).obj (dual E).obj ≅ (dual E').obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (dual E)).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (pullbackDualIso f E)
    let eE : (Scheme.Modules.pullback f).obj E.obj ≅ E'.obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (dual E).obj E.obj ≫
        (d.hom ⊗ₘ eE.hom) ≫ ε_ E'.obj (dual E').obj =
      (Scheme.Modules.pullback f).map (ε_ E.obj (dual E).obj) ≫
        Functor.OplaxMonoidal.η (Scheme.Modules.pullback f) := by
  dsimp only
  have : (dual E).obj.IsQuasicoherent := ((toQuasicoherent Y).obj (dual E)).property
  let F := Scheme.Modules.pullback f
  let E' := (FiniteLocallyFreeSheaf.pullback f).obj E
  let M₁ := F.obj E.obj
  have hM : M₁ = E'.obj := (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm
  let d : F.obj (dual E).obj ≅ (dual E').obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (dual E)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (pullbackDualIso f E)
  let eE : F.obj E.obj ≅ E'.obj := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm
  rw [exactPairing_obj_dual_ev E', exactPairing_obj_dual_ev E, Functor.map_comp, Category.assoc]
  change Functor.OplaxMonoidal.δ F (dual E).obj E.obj ≫
      (d.hom ⊗ₘ eE.hom) ≫ (β_ (dual E').obj E'.obj).hom ≫ (ihom.ev E'.obj).app (𝟙_ X.Modules) = _
  rw [← Category.assoc (d.hom ⊗ₘ eE.hom), BraidedCategory.braiding_naturality, Category.assoc,
    ← Category.assoc (Functor.OplaxMonoidal.δ F (dual E).obj E.obj),
    ← Scheme.Modules.pullback_map_braiding_hom_comp_δ f (dual E).obj E.obj]
  simp only [Category.assoc]
  congr 1
  have hd_eq : (eE.hom ⊗ₘ d.hom) =
      (𝟙 M₁ ⊗ₘ (((F.ihomComparison E.obj).app (𝟙_ Y.Modules)) ≫
        (ihom M₁).map (Functor.OplaxMonoidal.η F))) ≫
      (eqToHom hM ⊗ₘ eqToHom (congrArg (fun M ↦ (ihom M).obj (𝟙_ X.Modules)) hM)) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp]
    congr 1
    dsimp only [d, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, ObjectProperty.ι_map]
    rw [pullbackDualIso_hom_hom, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      ← Scheme.Modules.pullback_η, Category.assoc]
  rw [hd_eq]
  have hev_eq := eqToHom_ev hM (𝟙_ X.Modules)
  change Functor.OplaxMonoidal.δ F E.obj (dual E).obj ≫
      ((𝟙 M₁ ⊗ₘ ((F.ihomComparison E.obj).app (𝟙_ Y.Modules) ≫
        (ihom M₁).map (Functor.OplaxMonoidal.η F))) ≫
      (eqToHom hM ⊗ₘ eqToHom (congrArg (fun M ↦ (ihom M).obj (𝟙_ X.Modules)) hM))) ≫
      (ihom.ev E'.obj).app (𝟙_ X.Modules) = _
  rw [Category.assoc, hev_eq, tensorHom_def_assoc, id_whiskerRight, Category.id_comp]
  have hev := Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev F E.obj
  rw [← Category.assoc] at hev
  have hcancel := congrArg (Functor.OplaxMonoidal.δ F E.obj (dual E).obj ≫ ·) hev
  rw [Category.assoc (Functor.LaxMonoidal.μ F E.obj (dual E).obj) _ (Functor.OplaxMonoidal.η F),
    Functor.Monoidal.δ_μ_assoc] at hcancel
  exact hcancel

theorem pfTensorLeftIso_hom_app_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) (N : X.Modules) :
    (pfTensorLeftIso f E).hom.app N =
      (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) E.obj
            ((Scheme.Modules.pushforward f).obj N) ≫
          ((eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm).hom ⊗ₘ
            (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N)) := by
  let := exactPairingObjDual E
  let := exactPairingObjDual ((FiniteLocallyFreeSheaf.pullback f).obj E)
  have : (dual E).obj.IsQuasicoherent := ((toQuasicoherent Y).obj (dual E)).property
  let E' := (FiniteLocallyFreeSheaf.pullback f).obj E
  let d : (Scheme.Modules.pullback f).obj (dual E).obj ≅ (dual E').obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f (dual E)).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (pullbackDualIso f E)
  let e : tensorLeft (dual E).obj ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback f ⋙ tensorLeft (dual E').obj :=
    (Functor.Monoidal.commTensorLeft (Scheme.Modules.pullback f) (dual E).obj).symm ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.pullback f) ((curriedTensor X.Modules).mapIso d)
  let adj1 := (tensorLeftAdjunction E.obj (dual E).obj).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)
  let adj2 := ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (tensorLeftAdjunction E'.obj (dual E').obj)).ofNatIsoLeft e.symm
  let eE : (Scheme.Modules.pullback f).obj E.obj ≅ E'.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm
  let rhs : E.obj ⊗ (Scheme.Modules.pushforward f).obj N ⟶
      (Scheme.Modules.pushforward f).obj (E'.obj ⊗ N) :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) E.obj
          ((Scheme.Modules.pushforward f).obj N) ≫
        (eE.hom ⊗ₘ (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N))
  apply (adj2.homEquiv (E.obj ⊗ (Scheme.Modules.pushforward f).obj N) N).symm.injective
  have huniq : (adj2.homEquiv (E.obj ⊗ (Scheme.Modules.pushforward f).obj N) N).symm
      ((pfTensorLeftIso f E).hom.app N) = adj1.counit.app N :=
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app adj1 adj2 N
  have hadj : ∀ (A : Y.Modules) (u : A ⟶ (Scheme.Modules.pushforward f).obj (E'.obj ⊗ N)),
      (adj2.homEquiv A N).symm u = e.hom.app A ≫
        ((tensorLeftAdjunction E'.obj (dual E').obj).homEquiv _ N).symm
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv A (E'.obj ⊗ N)).symm u) := by
    intro A u; dsimp only [adj2]
    rw [Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Iso.symm_inv, Adjunction.comp_homEquiv]; rfl
  rw [huniq]
  have hrhs_eq := hadj (E.obj ⊗ (Scheme.Modules.pushforward f).obj N) rhs
  change _ = (adj2.homEquiv (E.obj ⊗ (Scheme.Modules.pushforward f).obj N) N).symm rhs
  rw [hrhs_eq]
  symm
  dsimp only [rhs, Functor.id_obj]
  rw [Equiv.symm_apply_apply]
  have he_app : e.hom.app (E.obj ⊗ (Scheme.Modules.pushforward f).obj N) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (dual E).obj
          (E.obj ⊗ (Scheme.Modules.pushforward f).obj N) ≫
        d.hom ▷ (Scheme.Modules.pullback f).obj (E.obj ⊗ (Scheme.Modules.pushforward f).obj N) := by
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.mapIso_hom]
    simp [Functor.Monoidal.commTensorLeft]
  have htl : ∀ {X₀ : X.Modules} (g : X₀ ⟶ E'.obj ⊗ N),
      ((tensorLeftAdjunction E'.obj (dual E').obj).homEquiv X₀ N).symm g =
        (dual E').obj ◁ g ≫ (α_ (dual E').obj E'.obj N).inv ≫
          ε_ E'.obj (dual E').obj ▷ N ≫ (λ_ N).hom := fun {X₀} g ↦ by
    rw [Adjunction.homEquiv_counit]
    simp [tensorLeftAdjunction, CategoryTheory.tensorLeftHomEquiv]
  rw [he_app, htl]
  have h1 : adj1.counit.app N =
      (Scheme.Modules.pullback f).map ((α_ (dual E).obj E.obj
          ((Scheme.Modules.pushforward f).obj N)).inv ≫
        ε_ E.obj (dual E).obj ▷ (Scheme.Modules.pushforward f).obj N ≫
        (λ_ ((Scheme.Modules.pushforward f).obj N)).hom) ≫
      (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N := by
    dsimp only [adj1]; rw [Adjunction.comp_counit_app]; congr 2
    simp [tensorLeftAdjunction, CategoryTheory.tensorLeftHomEquiv]
  rw [h1]
  have h2 : d.hom ▷ (Scheme.Modules.pullback f).obj (E.obj ⊗ (Scheme.Modules.pushforward f).obj N) ≫
      (dual E').obj ◁ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) E.obj
          ((Scheme.Modules.pushforward f).obj N) ≫
        (eE.hom ⊗ₘ (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N)) =
      ((Scheme.Modules.pullback f).obj (dual E).obj ◁
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) E.obj
            ((Scheme.Modules.pushforward f).obj N)) ≫
        (d.hom ⊗ₘ (eE.hom ⊗ₘ (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N)) := by
    rw [MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc]
    congr 1
  have h3 : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (dual E).obj
          (E.obj ⊗ (Scheme.Modules.pushforward f).obj N) ≫
        ((Scheme.Modules.pullback f).obj (dual E).obj ◁
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) E.obj
            ((Scheme.Modules.pushforward f).obj N)) =
      (Scheme.Modules.pullback f).map
          (α_ (dual E).obj E.obj ((Scheme.Modules.pushforward f).obj N)).inv ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f)
          ((dual E).obj ⊗ E.obj) ((Scheme.Modules.pushforward f).obj N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (dual E).obj E.obj ▷ _ ≫
        (α_ _ _ _).hom :=
    Functor.OplaxMonoidal.δ_comp_whiskerLeft_δ _ _ _ _
  rw [Category.assoc (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (dual E).obj _),
    ← Category.assoc (d.hom ▷ _) ((dual E').obj ◁ _), h2,
    Category.assoc ((Scheme.Modules.pullback f).obj (dual E).obj ◁ _),
    ← Category.assoc (Functor.OplaxMonoidal.δ _ _ _) (_ ◁ _), h3]
  simp only [Category.assoc, Functor.map_comp]
  congr 1
  have hassoc : (α_ ((Scheme.Modules.pullback f).obj (dual E).obj)
          ((Scheme.Modules.pullback f).obj E.obj)
          ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward f).obj N))).hom ≫
        (d.hom ⊗ₘ (eE.hom ⊗ₘ (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N)) ≫
        (α_ (dual E').obj E'.obj N).inv =
      ((d.hom ⊗ₘ eE.hom) ⊗ₘ (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N) := by
    rw [← Category.assoc, ← associator_naturality]
    dsimp only [Functor.id_obj]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc (d.hom ⊗ₘ _), ← Category.assoc (α_ _ _ _).hom, hassoc]
  have hev := pullback_ev_dual f E
  dsimp only [d, eE] at hev ⊢
  have hw := whisker_exchange_assoc (ε_ E'.obj E'.dual.obj)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N) (λ_ N).hom
  dsimp only [Functor.id_obj, Functor.comp_obj] at hw
  rw [tensorHom_def_assoc (d.hom ⊗ₘ eE.hom), hw]
  dsimp only [E', Functor.id_obj, Functor.comp_obj] at hev ⊢
  rw [← comp_whiskerRight_assoc (d.hom ⊗ₘ eE.hom) (ε_ E'.obj E'.dual.obj),
    ← comp_whiskerRight_assoc (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) (dual E).obj E.obj)]
  dsimp only [d, eE, E', Functor.id_obj, Functor.comp_obj] at hev ⊢
  rw [hev, comp_whiskerRight_assoc, Functor.OplaxMonoidal.δ_natural_left_assoc]
  have hunit := Functor.OplaxMonoidal.δ_comp_η_tensorHom_comp_leftUnitor_hom
    (F := Scheme.Modules.pullback f) ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N)
  dsimp only [Functor.id_obj] at hunit
  rw [← tensorHom_def_assoc, hunit]

lemma pfTensorLeftIso_eq_of_eq {X Y : Scheme.{u}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
    (E : FiniteLocallyFreeSheaf Y) (N : X.Modules) :
    (pfTensorLeftIso f₁ E).hom.app N ≫ (Scheme.Modules.pushforwardCongr h).hom.app _ =
      (E.obj ◁ (Scheme.Modules.pushforwardCongr h).hom.app N) ≫
        (pfTensorLeftIso f₂ E).hom.app N ≫
        (Scheme.Modules.pushforward f₂).map
          ((eqToHom (congrArg (fun g ↦ ((FiniteLocallyFreeSheaf.pullback g).obj E).obj) h.symm)) ▷ N) := by
  subst h
  have hcongr : Scheme.Modules.pushforwardCongr (rfl : f₁ = f₁) = Iso.refl _ := by
    ext M U : 4; simp
  rw [hcongr]; simp

private lemma pullback_map_eqToHom {X Y : Scheme.{u}} (f : X ⟶ Y) {A B : Y.Modules} (p : A = B) :
    (Scheme.Modules.pullback f).map (eqToHom p) =
      eqToHom (congrArg (Scheme.Modules.pullback f).obj p) := by
  subst p; simp

lemma pfTensorLeftIso_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FiniteLocallyFreeSheaf Z) (M : X.Modules) :
    (pfTensorLeftIso (f ≫ g) E).hom.app M =
      (E.obj ◁ (Scheme.Modules.pushforwardComp f g).inv.app M) ≫
        (pfTensorLeftIso g E).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
        (Scheme.Modules.pushforward g).map
          ((pfTensorLeftIso f ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom.app M) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app _ ≫
        (Scheme.Modules.pushforward (f ≫ g)).map
          ((((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
            ((FiniteLocallyFreeSheaf.pullbackComp f g).app E)).hom) ▷ M) := by
  let E_g := (FiniteLocallyFreeSheaf.pullback g).obj E
  let E_fg := (FiniteLocallyFreeSheaf.pullback (f ≫ g)).obj E
  let E_fg' := (FiniteLocallyFreeSheaf.pullback f).obj E_g
  let e_fg : (Scheme.Modules.pullback (f ≫ g)).obj E.obj ≅ E_fg.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g) E).symm
  let e_g : (Scheme.Modules.pullback g).obj E.obj ≅ E_g.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj g E).symm
  let e_f : (Scheme.Modules.pullback f).obj E_g.obj ≅ E_fg'.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E_g).symm
  let κ : E_fg'.obj ⟶ E_fg.obj :=
    ((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso ((FiniteLocallyFreeSheaf.pullbackComp f g).app E)).hom
  have hκ : κ = e_f.inv ≫ (Scheme.Modules.pullback f).map e_g.inv ≫
      (Scheme.Modules.pullbackComp f g).hom.app E.obj ≫ e_fg.hom := by
    dsimp only [κ, e_f, e_g, e_fg, Functor.mapIso_hom, ObjectProperty.ι_map, eqToIso.inv]
    change ((FiniteLocallyFreeSheaf.pullbackComp f g).hom.app E).hom = _
    rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom, pullback_map_eqToHom, eqToHom_trans_assoc]; rfl
  let adjFG := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  let adjG := Scheme.Modules.pullbackPushforwardAdjunction g
  let adjF := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adjFG.homEquiv (E.obj ⊗ (Scheme.Modules.pushforward (f ≫ g)).obj M) (E_fg.obj ⊗ M)).symm.injective
  rw [pfTensorLeftIso_hom_app_eq (f ≫ g) E M]
  change (adjFG.homEquiv (E.obj ⊗ (Scheme.Modules.pushforward (f ≫ g)).obj M) (E_fg.obj ⊗ M)).symm
      ((adjFG.homEquiv (E.obj ⊗ (Scheme.Modules.pushforward (f ≫ g)).obj M) (E_fg.obj ⊗ M)) _) = _
  rw [Equiv.symm_apply_apply]
  let u₁ : E.obj ⊗ (Scheme.Modules.pushforward (f ≫ g)).obj M ⟶
      (Scheme.Modules.pushforward (f ≫ g)).obj (E_fg'.obj ⊗ M) :=
    E.obj ◁ (Scheme.Modules.pushforwardComp f g).inv.app M ≫
      (pfTensorLeftIso g E).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
      (Scheme.Modules.pushforward g).map ((pfTensorLeftIso f E_g).hom.app M) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (E_fg'.obj ⊗ M)
  rw [show E.obj ◁ (Scheme.Modules.pushforwardComp f g).inv.app M ≫
      (pfTensorLeftIso g E).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
      (Scheme.Modules.pushforward g).map ((pfTensorLeftIso f ((FiniteLocallyFreeSheaf.pullback g).obj E)).hom.app M) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app ((tensorLeft ((FiniteLocallyFreeSheaf.pullback f).obj
        ((FiniteLocallyFreeSheaf.pullback g).obj E)).obj).obj M) ≫
      (Scheme.Modules.pushforward (f ≫ g)).map ((((Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        ((FiniteLocallyFreeSheaf.pullbackComp f g).app E)).hom) ▷ M) =
      u₁ ≫ (Scheme.Modules.pushforward (f ≫ g)).map (κ ▷ M) from rfl,
    adjFG.homEquiv_naturality_right_symm]
  have hconj_symm : ∀ {A : Z.Modules} {B : X.Modules}
      (u : A ⟶ (Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g).obj B),
      (adjFG.homEquiv A B).symm (u ≫ (Scheme.Modules.pushforwardComp f g).hom.app B) =
        (Scheme.Modules.pullbackComp f g).inv.app A ≫ ((adjG.comp adjF).homEquiv A B).symm u := by
    intro A B u; apply (adjFG.homEquiv A B).injective
    have hconj := Adjunction.homEquiv_conjugateEquiv (adjG.comp adjF) adjFG
      (Scheme.Modules.pullbackComp f g).inv (c := A) (d := B) (((adjG.comp adjF).homEquiv A B).symm u)
    rw [Equiv.apply_symm_apply, Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hconj
    rw [Equiv.apply_symm_apply, ← hconj]
  dsimp only [u₁]
  rw [show E.obj ◁ (Scheme.Modules.pushforwardComp f g).inv.app M ≫
      (pfTensorLeftIso g E).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
      (Scheme.Modules.pushforward g).map ((pfTensorLeftIso f E_g).hom.app M) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (E_fg'.obj ⊗ M) =
      (E.obj ◁ (Scheme.Modules.pushforwardComp f g).inv.app M ≫
        (pfTensorLeftIso g E).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
        (Scheme.Modules.pushforward g).map ((pfTensorLeftIso f E_g).hom.app M)) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (E_fg'.obj ⊗ M) by simp only [Category.assoc], hconj_symm,
    Category.assoc ((Scheme.Modules.pullbackComp f g).inv.app _), Adjunction.comp_homEquiv]
  change _ = (Scheme.Modules.pullbackComp f g).inv.app _ ≫
      ((adjF.homEquiv _ _).symm ((adjG.homEquiv _ _).symm
        ((E.obj ◁ (Scheme.Modules.pushforwardComp f g).inv.app M) ≫
          (pfTensorLeftIso g E).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
          (Scheme.Modules.pushforward g).map ((pfTensorLeftIso f E_g).hom.app M))) ≫ (κ ▷ M))
  rw [show E.obj ◁ (Scheme.Modules.pushforwardComp f g).inv.app M ≫
      (pfTensorLeftIso g E).hom.app ((Scheme.Modules.pushforward f).obj M) ≫
      (Scheme.Modules.pushforward g).map ((pfTensorLeftIso f E_g).hom.app M) =
      (E.obj ◁ (Scheme.Modules.pushforwardComp f g).inv.app M ≫
        (pfTensorLeftIso g E).hom.app ((Scheme.Modules.pushforward f).obj M)) ≫
      (Scheme.Modules.pushforward g).map ((pfTensorLeftIso f E_g).hom.app M) by simp only [Category.assoc],
    adjG.homEquiv_naturality_right_symm, adjG.homEquiv_naturality_left_symm, pfTensorLeftIso_hom_app_eq g E _]
  dsimp only [adjG, Functor.comp_obj, tensorLeft, curriedTensor_obj_obj, Functor.id_obj]
  rw [Equiv.symm_apply_apply, adjF.homEquiv_naturality_left_symm,
    pfTensorLeftIso_hom_app_eq f E_g M]
  dsimp only [adjF, tensorLeft, curriedTensor_obj_obj, Functor.id_obj]
  rw [Equiv.symm_apply_apply, Functor.map_comp, Category.assoc, Scheme.Modules.pullback_comp_δ]
  have hcounit : ((adjG.comp adjF).homEquiv ((Scheme.Modules.pushforward (f ≫ g)).obj M) M).symm
        ((Scheme.Modules.pushforwardComp f g).inv.app M) =
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pushforward (f ≫ g)).obj M) ≫
        adjFG.counit.app M := by
    have h0 := hconj_symm ((Scheme.Modules.pushforwardComp f g).inv.app M)
    rw [Iso.inv_hom_id_app] at h0
    change (adjFG.homEquiv _ M).symm (𝟙 _) = _ at h0
    rw [← cancel_epi ((Scheme.Modules.pullbackComp f g).inv.app _), ← h0]
    simp [Adjunction.homEquiv_counit]
  have hcounit' : (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullback g).map ((Scheme.Modules.pushforwardComp f g).inv.app M) ≫
          adjG.counit.app ((Scheme.Modules.pushforward f).obj M)) ≫
        adjF.counit.app M =
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pushforward (f ≫ g)).obj M) ≫
        adjFG.counit.app M := by
    rw [← hcounit]
    apply ((adjG.comp adjF).homEquiv ((Scheme.Modules.pushforward (f ≫ g)).obj M) M).injective
    rw [Equiv.apply_symm_apply, Adjunction.comp_homEquiv]; dsimp only [Equiv.trans_apply, Functor.id_obj]
    rw [adjF.homEquiv_naturality_left, adjF.homEquiv_unit, adjF.right_triangle_components,
      Category.comp_id, adjG.homEquiv_naturality_left, adjG.homEquiv_unit]
    dsimp only [Functor.comp_obj]
    rw [adjG.right_triangle_components, Category.comp_id]
  have hmid : (Scheme.Modules.pullback g).map (E.obj ◁ (Scheme.Modules.pushforwardComp f g).inv.app M) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E.obj
          ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj M)) ≫
        (e_g.hom ⊗ₘ adjG.counit.app ((Scheme.Modules.pushforward f).obj M)) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) E.obj ((Scheme.Modules.pushforward (f ≫ g)).obj M) ≫
        (e_g.hom ⊗ₘ ((Scheme.Modules.pullback g).map ((Scheme.Modules.pushforwardComp f g).inv.app M) ≫
          adjG.counit.app ((Scheme.Modules.pushforward f).obj M))) := by
    have hδr := Functor.OplaxMonoidal.δ_natural_right (Scheme.Modules.pullback g) E.obj
      ((Scheme.Modules.pushforwardComp f g).inv.app M)
    dsimp only [Functor.comp_obj] at hδr
    rw [← Category.assoc ((Scheme.Modules.pullback g).map _), ← hδr, Category.assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hδ := Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback f) e_g.hom
    ((Scheme.Modules.pullback g).map ((Scheme.Modules.pushforwardComp f g).inv.app M) ≫
      adjG.counit.app ((Scheme.Modules.pushforward f).obj M))
  symm; dsimp only [E_g, e_g, e_f, e_fg, adjG, adjF, adjFG, Functor.id_obj] at hmid hcounit' hκ hδ ⊢
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hmid, Functor.map_comp, Category.assoc,
    ← Category.assoc ((Scheme.Modules.pullback f).map ((eqToIso _).hom ⊗ₘ _)), ← hδ, Category.assoc,
    ← Category.assoc (_ ⊗ₘ _), tensorHom_comp_tensorHom,
    ← tensorHom_id κ M, tensorHom_comp_tensorHom, Category.comp_id, hκ]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    hcounit', ← tensorHom_comp_tensorHom]

end PushforwardTensorLeftCoherence

end Lib.HilbertModularForms.Silliman.DegreeOne
