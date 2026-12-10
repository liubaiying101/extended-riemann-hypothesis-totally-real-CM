module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.PullbackFiberTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleGlobEval
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelSignCocycle

/-!
# Complex Cusp-Stabilizer Fiber Evaluation on `levelCoverTrue`

1. `liftTriv₁` and `pullback_linω_triv₁_eq`: pulls back a weight-1 fiber scalar law along any
   `G`-equivariant `p : U₁ ⟶ U₂`.
2. `evalViaTriv₁_cusp_stab_act`: weight-`k` complex evaluation identity for `linSectionsAct` on
   `mkS7HodgeSheafODataTrue` with scalar `borelSign (k : ℤ) ℂ b`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section PullbackToUnr

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma pb_lin_compat_aux
    (pb : ∀ {X Y : Scheme.{0}}, (X ⟶ Y) → Y.Modules ⥤ X.Modules)
    (pbComp : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z), pb g ⋙ pb f ≅ pb (f ≫ g))
    (ha_hom : ∀ {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (M : W.Modules),
      (pbComp f g).inv.app ((pb h).obj M) ≫ (pb f).map ((pbComp g h).hom.app M) =
        (pbComp (f ≫ g) h).hom.app M ≫
          eqToHom (congrArg (fun k ↦ (pb k).obj M) (Category.assoc f g h)) ≫
          (pbComp f (g ≫ h)).inv.app M)
    (ha_inv : ∀ {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (M : W.Modules),
      (pbComp f (g ≫ h)).inv.app M ≫ (pb f).map ((pbComp g h).inv.app M) =
        eqToHom (congrArg (fun k ↦ (pb k).obj M) (Category.assoc f g h).symm) ≫
          (pbComp (f ≫ g) h).inv.app M ≫ (pbComp f g).inv.app ((pb h).obj M))
    {U₁ U₂ X : Scheme.{0}} (η₁ : X ⟶ U₁) (a₁ : U₁ ⟶ U₁) (p : U₁ ⟶ U₂) (a₂ : U₂ ⟶ U₂)
    (hsq : a₁ ≫ p = p ≫ a₂) (M : U₂.Modules) (β : (pb a₂).obj M ⟶ M) :
    (pbComp η₁ a₁).inv.app ((pb p).obj M) ≫
      (pb η₁).map ((pbComp a₁ p).hom.app M ≫
        eqToHom (congrArg (fun k ↦ (pb k).obj M) hsq) ≫
        (pbComp p a₂).inv.app M ≫ (pb p).map β) ≫
      (pbComp η₁ p).hom.app M =
    (pbComp (η₁ ≫ a₁) p).hom.app M ≫
      eqToHom (congrArg (fun k ↦ (pb k).obj M)
        ((Category.assoc η₁ a₁ p).trans ((congrArg (η₁ ≫ ·) hsq).trans
          (Category.assoc η₁ p a₂).symm))) ≫
      (pbComp (η₁ ≫ p) a₂).inv.app M ≫ (pb (η₁ ≫ p)).map β := by
  have hcr : (pbComp η₁ (a₁ ≫ p)).inv.app M ≫
      (pb η₁).map (eqToHom (congrArg (fun k ↦ (pb k).obj M) hsq)) =
      eqToHom (congrArg (fun k ↦ (pb k).obj M) (congrArg (η₁ ≫ ·) hsq)) ≫
        (pbComp η₁ (p ≫ a₂)).inv.app M := by
    have : ∀ {g₁ g₂ : U₁ ⟶ U₂} (hg : g₁ = g₂),
        (pbComp η₁ g₁).inv.app M ≫ (pb η₁).map (eqToHom (congrArg (fun k ↦ (pb k).obj M) hg)) =
          eqToHom (congrArg (fun k ↦ (pb k).obj M) (congrArg (η₁ ≫ ·) hg)) ≫
            (pbComp η₁ g₂).inv.app M := fun hg ↦ by subst hg; simp
    exact this hsq
  have hnat := (pbComp η₁ p).hom.naturality β
  dsimp only [Functor.comp_map] at hnat
  simp only [Functor.map_comp, Category.assoc]
  rw [hnat, reassoc_of% (ha_hom η₁ a₁ p M), reassoc_of% hcr, reassoc_of% (ha_inv η₁ p a₂ M),
    Iso.inv_hom_id_app_assoc]
  simp only [eqToHom_trans_assoc]

private lemma inv_comp_conj {X : Scheme.{0}} {A B C : InvertibleSheaf X}
    {A' B' C' : X.Modules} (hA : A.obj = A') (hB : B.obj = B') (hC : C.obj = C')
    {f : A ⟶ B} {g : B ⟶ C} {f' : A' ⟶ B'} {g' : B' ⟶ C'}
    (hf : f.hom = eqToHom hA ≫ f' ≫ eqToHom hB.symm)
    (hg : g.hom = eqToHom hB ≫ g' ≫ eqToHom hC.symm) :
    (f ≫ g).hom = eqToHom hA ≫ (f' ≫ g') ≫ eqToHom hC.symm := by
  change f.hom ≫ g.hom = _; rw [hf, hg]; simp only [Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]

private lemma inv_pb_map_conj {X Y : Scheme.{0}} (f : X ⟶ Y) {A B : InvertibleSheaf Y}
    {A' B' : Y.Modules} (hA : A.obj = A') (hB : B.obj = B')
    {φ : A ⟶ B} {φ' : A' ⟶ B'} (hφ : φ.hom = eqToHom hA ≫ φ' ≫ eqToHom hB.symm) :
    ((InvertibleSheaf.pullback f).map φ).hom =
      eqToHom ((InvertibleSheaf.pullback_obj_obj f A).trans
        (congrArg (Scheme.Modules.pullback f).obj hA)) ≫
      (Scheme.Modules.pullback f).map φ' ≫
      eqToHom ((InvertibleSheaf.pullback_obj_obj f B).trans
        (congrArg (Scheme.Modules.pullback f).obj hB)).symm := by
  rw [InvertibleSheaf.pullback_map, hφ, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma natTrans_app_eqToHom {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (α : F ⟶ G) {X Y : C} (h : X = Y) :
    α.app X = eqToHom (congrArg F.obj h) ≫ α.app Y ≫ eqToHom (congrArg G.obj h).symm := by
  subst h; simp

private lemma pullback_linωInvHom_compat_mod {U₁ U₂ X : Scheme.{0}} {G : Type} [Group G]
    {σ₁ : G →* Aut U₁} {σ₂ : G →* Aut U₂} (p : U₁ ⟶ U₂)
    (hp : ∀ g : G, (σ₁ g).asIso.hom ≫ p = p ≫ (σ₂ g).asIso.hom)
    (ω : InvertibleSheaf U₂) (lin : SheafLinearization σ₂ ω.obj) (η₁ : X ⟶ U₁) (g : G) :
    (InvertibleSheaf.pullbackComp η₁ (σ₁ g⁻¹).asIso.hom).inv.app
        ((InvertibleSheaf.pullback p).obj ω) ≫
      (InvertibleSheaf.pullback η₁).map
        (linωInvHom (ω := (InvertibleSheaf.pullback p).obj ω) (lin.pullback p hp) g) ≫
      (InvertibleSheaf.pullbackComp η₁ p).hom.app ω =
    (InvertibleSheaf.pullbackComp (η₁ ≫ (σ₁ g⁻¹).asIso.hom) p).hom.app ω ≫
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω)
        (by rw [Category.assoc, hp g⁻¹, ← Category.assoc])) ≫
      (InvertibleSheaf.pullbackComp (η₁ ≫ p) (σ₂ g⁻¹).asIso.hom).inv.app ω ≫
      (InvertibleSheaf.pullback (η₁ ≫ p)).map (linωInvHom lin g) := by
  let hsq : (η₁ ≫ (σ₁ g⁻¹).asIso.hom) ≫ p = (η₁ ≫ p) ≫ (σ₂ g⁻¹).asIso.hom :=
    (Category.assoc η₁ (σ₁ g⁻¹).asIso.hom p).trans ((congrArg (η₁ ≫ ·) (hp g⁻¹)).trans
      (Category.assoc η₁ p (σ₂ g⁻¹).asIso.hom).symm)
  have hc : ∀ {f g' : U₁ ⟶ U₂} (h : f = g'), (Scheme.Modules.pullbackCongr h).hom.app ω.obj =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ω.obj) h) := fun h ↦ by
    subst h; simp [Scheme.Modules.pullbackCongr]
  have hcsq : (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (hp g⁻¹))).hom.app ω.obj =
      (Scheme.Modules.pullbackComp (σ₁ g⁻¹).asIso.hom p).hom.app ω.obj ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ω.obj) (hp g⁻¹)) ≫
        (Scheme.Modules.pullbackComp p (σ₂ g⁻¹).asIso.hom).inv.app ω.obj := by
    rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, hc (hp g⁻¹)]
  have hmod := pb_lin_compat_aux (@Scheme.Modules.pullback) (@Scheme.Modules.pullbackComp)
    (@Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app)
    (@Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app)
    η₁ (σ₁ g⁻¹).asIso.hom p (σ₂ g⁻¹).asIso.hom (hp g⁻¹) ω.obj (lin.β g)
  rw [← reassoc_of% hcsq] at hmod
  have hpω := InvertibleSheaf.pullback_obj_obj p ω
  have hA : ((InvertibleSheaf.pullback (η₁ ≫ (σ₁ g⁻¹).asIso.hom)).obj ((InvertibleSheaf.pullback p).obj ω)).obj =
      (Scheme.Modules.pullback (η₁ ≫ (σ₁ g⁻¹).asIso.hom)).obj ((Scheme.Modules.pullback p).obj ω.obj) :=
    (InvertibleSheaf.pullback_obj_obj _ _).trans (congrArg _ hpω)
  have hB : ((InvertibleSheaf.pullback η₁).obj
        ((InvertibleSheaf.pullback (σ₁ g⁻¹).asIso.hom).obj ((InvertibleSheaf.pullback p).obj ω))).obj =
      (Scheme.Modules.pullback η₁).obj
        ((Scheme.Modules.pullback (σ₁ g⁻¹).asIso.hom).obj ((Scheme.Modules.pullback p).obj ω.obj)) :=
    (InvertibleSheaf.pullback_obj_obj _ _).trans
      (congrArg _ ((InvertibleSheaf.pullback_obj_obj _ _).trans (congrArg _ hpω)))
  have hC : ((InvertibleSheaf.pullback η₁).obj ((InvertibleSheaf.pullback p).obj ω)).obj =
      (Scheme.Modules.pullback η₁).obj ((Scheme.Modules.pullback p).obj ω.obj) :=
    (InvertibleSheaf.pullback_obj_obj _ _).trans (congrArg _ hpω)
  have hD : ((InvertibleSheaf.pullback (η₁ ≫ p)).obj ω).obj =
      (Scheme.Modules.pullback (η₁ ≫ p)).obj ω.obj := InvertibleSheaf.pullback_obj_obj _ _
  have hE : ((InvertibleSheaf.pullback ((η₁ ≫ (σ₁ g⁻¹).asIso.hom) ≫ p)).obj ω).obj =
      (Scheme.Modules.pullback ((η₁ ≫ (σ₁ g⁻¹).asIso.hom) ≫ p)).obj ω.obj := InvertibleSheaf.pullback_obj_obj _ _
  have hF : ((InvertibleSheaf.pullback ((η₁ ≫ p) ≫ (σ₂ g⁻¹).asIso.hom)).obj ω).obj =
      (Scheme.Modules.pullback ((η₁ ≫ p) ≫ (σ₂ g⁻¹).asIso.hom)).obj ω.obj := InvertibleSheaf.pullback_obj_obj _ _
  have hG : ((InvertibleSheaf.pullback (η₁ ≫ p)).obj ((InvertibleSheaf.pullback (σ₂ g⁻¹).asIso.hom).obj ω)).obj =
      (Scheme.Modules.pullback (η₁ ≫ p)).obj ((Scheme.Modules.pullback (σ₂ g⁻¹).asIso.hom).obj ω.obj) :=
    (InvertibleSheaf.pullback_obj_obj _ _).trans
      (congrArg _ (InvertibleSheaf.pullback_obj_obj _ _))
  have hf₁ : ((InvertibleSheaf.pullbackComp η₁ (σ₁ g⁻¹).asIso.hom).inv.app
      ((InvertibleSheaf.pullback p).obj ω)).hom =
      eqToHom hA ≫ (Scheme.Modules.pullbackComp η₁ (σ₁ g⁻¹).asIso.hom).inv.app
        ((Scheme.Modules.pullback p).obj ω.obj) ≫ eqToHom hB.symm := by
    rw [InvertibleSheaf.pullbackComp_inv_app_hom,
      natTrans_app_eqToHom (Scheme.Modules.pullbackComp η₁ (σ₁ g⁻¹).asIso.hom).inv hpω]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hf₂ : ((InvertibleSheaf.pullback η₁).map
      (linωInvHom (ω := (InvertibleSheaf.pullback p).obj ω) (lin.pullback p hp) g)).hom =
      eqToHom hB ≫ (Scheme.Modules.pullback η₁).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (hp g⁻¹))).hom.app ω.obj ≫
          (Scheme.Modules.pullback p).map (lin.β g)) ≫ eqToHom hC.symm :=
    inv_pb_map_conj η₁ ((InvertibleSheaf.pullback_obj_obj _ _).trans (congrArg _ hpω)) hpω
      (by
        dsimp only [linωInvHom, ObjectProperty.homMk_hom, SheafLinearization.pullback]
        exact (congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm))
  have hf₃ : ((InvertibleSheaf.pullbackComp η₁ p).hom.app ω).hom =
      eqToHom hC ≫ (Scheme.Modules.pullbackComp η₁ p).hom.app ω.obj ≫ eqToHom hD.symm :=
    InvertibleSheaf.pullbackComp_hom_app_hom η₁ p ω
  have hg₁ : ((InvertibleSheaf.pullbackComp (η₁ ≫ (σ₁ g⁻¹).asIso.hom) p).hom.app ω).hom =
      eqToHom hA ≫ (Scheme.Modules.pullbackComp (η₁ ≫ (σ₁ g⁻¹).asIso.hom) p).hom.app ω.obj ≫ eqToHom hE.symm :=
    InvertibleSheaf.pullbackComp_hom_app_hom (η₁ ≫ (σ₁ g⁻¹).asIso.hom) p ω
  have hg₂ : (eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hsq)).hom =
      eqToHom hE ≫ eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj ω.obj) hsq) ≫
        eqToHom hF.symm := by
    have heq : ∀ {S : Scheme.{0}} {L₁ L₂ : InvertibleSheaf S} (h : L₁ = L₂),
        (eqToHom h).hom = eqToHom (congrArg ObjectProperty.FullSubcategory.obj h) := fun h ↦ by
      subst h; rfl
    rw [heq, eqToHom_trans, eqToHom_trans]
  have hg₃ : ((InvertibleSheaf.pullbackComp (η₁ ≫ p) (σ₂ g⁻¹).asIso.hom).inv.app ω).hom =
      eqToHom hF ≫ (Scheme.Modules.pullbackComp (η₁ ≫ p) (σ₂ g⁻¹).asIso.hom).inv.app ω.obj ≫ eqToHom hG.symm :=
    InvertibleSheaf.pullbackComp_inv_app_hom (η₁ ≫ p) (σ₂ g⁻¹).asIso.hom ω
  have hg₄ : ((InvertibleSheaf.pullback (η₁ ≫ p)).map (linωInvHom lin g)).hom =
      eqToHom hG ≫ (Scheme.Modules.pullback (η₁ ≫ p)).map (lin.β g) ≫ eqToHom hD.symm :=
    inv_pb_map_conj (η₁ ≫ p) (InvertibleSheaf.pullback_obj_obj (σ₂ g⁻¹).asIso.hom ω) rfl
      (by
        dsimp only [linωInvHom, ObjectProperty.homMk_hom]
        rw [eqToHom_refl, Category.comp_id])
  apply ObjectProperty.hom_ext
  exact (inv_comp_conj hA hB hD hf₁ (inv_comp_conj hB hC hD hf₂ hf₃)).trans
    ((congrArg (fun x ↦ eqToHom hA ≫ x ≫ eqToHom hD.symm) hmod).trans
      (inv_comp_conj hA hE hD hg₁
        (inv_comp_conj hE hF hD hg₂ (inv_comp_conj hF hG hD hg₃ hg₄))).symm)

/-- Pulls back a weight-1 fiber trivialization across `hηp : η ≫ p = η_g`. -/
def liftTriv₁ {U₁ U₂ : Scheme.{0}} (p : U₁ ⟶ U₂) (ω : InvertibleSheaf U₂)
    {η : Spec (.of ℂ) ⟶ U₁} {η_g : Spec (.of ℂ) ⟶ U₂} (hηp : η ≫ p = η_g)
    (t_g : (InvertibleSheaf.pullback η_g).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) :
    (InvertibleSheaf.pullback η).obj ((InvertibleSheaf.pullback p).obj ω) ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
  (InvertibleSheaf.pullbackComp η p).app ω ≪≫
    eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hηp) ≪≫ t_g

/-- Pulls back a weight-1 fiber scalar identity from `(ω, lin)` to `(p^* ω, lin.pullback p hp)`. -/
theorem pullback_linω_triv₁_eq {U₁ U₂ : Scheme.{0}} {G : Type} [Group G]
    {σ₁ : G →* Aut U₁} {σ₂ : G →* Aut U₂} (p : U₁ ⟶ U₂)
    (hp : ∀ g : G, (σ₁ g).asIso.hom ≫ p = p ≫ (σ₂ g).asIso.hom)
    (ω : InvertibleSheaf U₂) (lin : SheafLinearization σ₂ ω.obj) (g : G)
    {η₁ η₂ : Spec (.of ℂ) ⟶ U₁} {η₁_g η₂_g : Spec (.of ℂ) ⟶ U₂}
    (h₁ : η₁ ≫ p = η₁_g) (h₂ : η₂ ≫ p = η₂_g)
    (hη : η₁ ≫ (σ₁ g⁻¹).asIso.hom = η₂) (hη_g : η₁_g ≫ (σ₂ g⁻¹).asIso.hom = η₂_g)
    (t₁ : (InvertibleSheaf.pullback η₁_g).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (t₂ : (InvertibleSheaf.pullback η₂_g).obj ω ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (c : ℂ)
    (hglob : (InvertibleSheaf.pullbackComp η₁_g (σ₂ g⁻¹).asIso.hom).inv.app ω ≫
        (InvertibleSheaf.pullback η₁_g).map (linωInvHom lin g) ≫ t₁.hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hη_g) ≫ t₂.hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c))) :
    (InvertibleSheaf.pullbackComp η₁ (σ₁ g⁻¹).asIso.hom).inv.app
        ((InvertibleSheaf.pullback p).obj ω) ≫
      (InvertibleSheaf.pullback η₁).map
        (linωInvHom (ω := (InvertibleSheaf.pullback p).obj ω) (lin.pullback p hp) g) ≫
      (liftTriv₁ p ω h₁ t₁).hom =
    eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj
        ((InvertibleSheaf.pullback p).obj ω)) hη) ≫
      (liftTriv₁ p ω h₂ t₂).hom ≫
      ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)) := by
  subst h₁ h₂ hη
  dsimp only [liftTriv₁, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Iso.app_hom]
  simp only [Category.id_comp]
  rw [reassoc_of% (pullback_linωInvHom_compat_mod p hp ω lin η₁ g), hglob]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma evalViaTriv₁_true_act_abstract
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {hg : 2 ≤ Module.finrank ℚ F} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m) (φO : U.S.OUnr →+* ℂ)
    {η₁ η₂ : Spec (.of ℂ) ⟶ (levelCoverTrueAbelianOpen U 𝔫).toScheme}
    {η₁_g η₂_g : Spec (.of ℂ) ⟶ (yTrueAbelianOpenμ U.G 𝔫).toScheme}
    (h₁ : η₁ ≫ levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫) = η₁_g)
    (h₂ : η₂ ≫ levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫) = η₂_g)
    (ho₁ : η₁ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY' =
      Spec.map (CommRingCat.ofHom φO))
    (ho₂ : η₂ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY' =
      Spec.map (CommRingCat.ofHom φO))
    (g_s : TrueCoverGroup U.G 𝔫)
    (hη_g : η₁_g ≫ (restrictAction (yTrueActμ U.G 𝔫)
      (isInvariant_yTrueAbelianOpenμ U.G 𝔫) g_s⁻¹).asIso.hom = η₂_g)
    (t₁ : (InvertibleSheaf.pullback η₁_g).obj ω_glob ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (t₂ : (InvertibleSheaf.pullback η₂_g).obj ω_glob ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (c : ℂ)
    (hglob : (InvertibleSheaf.pullbackComp η₁_g
        (restrictAction (yTrueActμ U.G 𝔫)
          (isInvariant_yTrueAbelianOpenμ U.G 𝔫) g_s⁻¹).asIso.hom).inv.app ω_glob ≫
        (InvertibleSheaf.pullback η₁_g).map (linωInvHom lin_glob g_s) ≫ t₁.hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω_glob) hη_g) ≫ t₂.hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ c)))
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω k).obj, ⊤)) :
    let pOpen := levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)
    let H := mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm
    evalViaTriv₁ η₁ (liftTriv₁ pOpen ω_glob h₁ t₁) k
        (linSectionsAct (H.linω.tensorPow k) g_s s) =
      c ^ k * evalViaTriv₁ η₂ (liftTriv₁ pOpen ω_glob h₂ t₂) k s := by
  let pOpen := levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)
  let hpOpen := levelCoverOfFieldOpenProj_act U 𝔫 (orbitFieldFamμ U.G 𝔫)
  have hη_u : η₁ ≫ (restrictAction (levelCoverTrue U 𝔫).σY'
      (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g_s⁻¹).asIso.hom = η₂ := by
    apply (cancel_mono (levelCoverTrueAbelianOpen U 𝔫).ι).mp
    apply pullback.hom_ext
    · have hres : (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 =
          pOpen ≫ (yTrueAbelianOpenμ U.G 𝔫).ι := (Scheme.Hom.resLE_comp_ι _ _).symm
      have hmid : (η₁ ≫ (restrictAction (levelCoverOfField U 𝔫 (orbitFieldFamμ U.G 𝔫)).σY'
            (isInvariant_levelCoverOfFieldAbelianOpen U 𝔫 (orbitFieldFamμ U.G 𝔫))
            g_s⁻¹).asIso.hom) ≫ pOpen = η₂ ≫ pOpen :=
        (Category.assoc _ _ _).trans ((congrArg (η₁ ≫ ·) (hpOpen g_s⁻¹)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (hη_g.trans h₂.symm))))
      exact Eq.trans (Category.assoc _ _ _) (Eq.trans
        (Eq.trans (congrArg ((η₁ ≫ (restrictAction (levelCoverOfField U 𝔫 (orbitFieldFamμ U.G 𝔫)).σY'
            (isInvariant_levelCoverOfFieldAbelianOpen U 𝔫 (orbitFieldFamμ U.G 𝔫))
            g_s⁻¹).asIso.hom) ≫ ·) hres)
          (Eq.trans (Category.assoc _ _ _).symm
            (Eq.trans (congrArg (· ≫ (yTrueAbelianOpenμ U.G 𝔫).ι) hmid)
              (Eq.trans (Category.assoc _ _ _) (congrArg (η₂ ≫ ·) hres.symm)))))
        (Category.assoc _ _ _).symm)
    · have hri := restrictAction_hom_ι (levelCoverTrue U 𝔫).σY'
          (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g_s⁻¹
      have hlhs : ((η₁ ≫ (restrictAction (levelCoverTrue U 𝔫).σY'
          (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g_s⁻¹).asIso.hom) ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι) ≫ (levelCoverTrue U 𝔫).sY' =
          η₁ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
            (((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom ≫ (levelCoverTrue U 𝔫).sY') := by
        rw [Category.assoc η₁, hri, Category.assoc, Category.assoc]
      exact hlhs.trans ((congrArg (η₁ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ ·)
        ((levelCoverTrue U 𝔫).hσY'_over g_s⁻¹)).trans
        ((ho₁.trans ho₂.symm).trans (Category.assoc _ _ _).symm))
  have hfib_u := pullback_linω_triv₁_eq pOpen hpOpen ω_glob lin_glob g_s
    h₁ h₂ hη_u hη_g t₁ t₂ c hglob
  exact evalViaTriv₁_linSectionsAct (ω := (InvertibleSheaf.pullback pOpen).obj ω_glob)
    (lin_glob.pullback pOpen hpOpen) g_s hη_u
    (liftTriv₁ pOpen ω_glob h₁ t₁) (liftTriv₁ pOpen ω_glob h₂ t₂) c hfib_u k s

/-- Weight-`k` complex evaluation transformation law for `linSectionsAct` on
`mkS7HodgeSheafODataTrue` along any cusp stabilizer element `g_s` lifting to `γ_s` with
`b = γ_q⁻¹ * γ_s * γ_q ∈ BorelPlus F`. -/
theorem evalViaTriv₁_cusp_stab_act
    {hg : 2 ≤ Module.finrank ℚ F} (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (Q : S7QuotientProjModel (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫))
    (m : ℕ) (hm : 0 < m) (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫)
    {γ_q : GL (Fin 2) F} (hγ_q : γ_q ∈ GL2Plus F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (η_unr : HilbertHalfSpace F →
      (Spec (.of ℂ) ⟶ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).toScheme))
    (hη_p : ∀ τ, η_unr τ ≫ levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫
        (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫) = cuspGlobPt P p 𝔫 o q₀ γ_q τ)
    (hη_over : ∀ τ, η_unr τ ≫ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
        (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).sY' = Spec.map (CommRingCat.ofHom φO))
    (g_s : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫)
    (hq' : trueCoverActQ P p 𝔫 o g_s⁻¹ q₀ = q₀)
    (γ_s : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hγ_s : QuotientGroup.mk (s := orbitCore (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)) γ_s =
      yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 g_s⁻¹ o q₀)
    (hb : γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q ∈ BorelPlus F)
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 Q
      (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) m hm).ω k).obj, ⊤))
    (τ : HilbertHalfSpace F) :
    let U := mkTrueSetup P p 𝔫
    let pOpen := levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)
    let b := γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q
    let H := mkS7HodgeSheafODataTrue hg U 𝔫 Q
      (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) m hm
    evalViaTriv₁ (η_unr τ)
        (liftTriv₁ pOpen _ (hη_p τ) (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q τ)) k
        (linSectionsAct (H.linω.tensorPow k) g_s s) =
      borelSign (k : ℤ) ℂ b *
        evalViaTriv₁ (η_unr (b • τ))
          (liftTriv₁ pOpen _ (hη_p (b • τ)) (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q (b • τ))) k s := by
  let b := γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q
  obtain ⟨hη_g, hfib_g⟩ :=
    trueCoverGluedHodgeLin_cusp_stab_eval P p 𝔫 o q₀ hγ_q g_s hq' γ_s hγ_s hb τ
  exact (evalViaTriv₁_true_act_abstract (mkTrueSetup P p 𝔫) 𝔫 Q
    (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) m hm φO
    (hη_p τ) (hη_p (b • τ)) (hη_over τ) (hη_over (b • τ)) g_s hη_g
    (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q τ) (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q (b • τ))
    (borelSign 1 ℂ b) hfib_g k s).trans
    (congrArg (· * _) (borelSign_pow_eq k b))

end PullbackToUnr

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
