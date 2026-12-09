module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeExt
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeMap
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeRes
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Coherence for Exterior-Power Pullbacks on Affine Hodge Lines

1. `abelianTopDiff_obj_iso` / `hodgeLineToSheafExt`: identifies `(hodgeLine R B g).obj` with
   `sheafExt (abelianHodgeSheaf R B) g`.
2. Abstract pullback pseudofunctor and `pullbackExteriorPowerComparison` coherence helpers.
3. `abelianHodgeSheaf_baseChange_overId_eq`: identifies `abelianHodgeSheafBaseChangeIso ≫
   abelianHodgeSheafIsoOverId` with the direct lift `q_VU`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section Definitions

/-- Identifies `(abelianTopDiff R B g).obj` with `sheafExt (B.toScheme.relativeDifferentials R) g`. -/
def abelianTopDiff_obj_iso (R : Type) [CommRing R] (B : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] :
    let _ : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
    (abelianTopDiff R B g).obj ≅ sheafExt (B.toScheme.relativeDifferentials R) g :=
  let _ : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
  let _ : SmoothOfRelativeDimension g (B.toScheme ↘ Spec (.of R)) := ‹_›
  eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj
      (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R B.toScheme g)) ≪≫
    (SheafOfModules.exteriorPower B.toScheme.sheaf g).mapIso
      (eqToIso (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R B.toScheme g))

/-- Identifies `(hodgeLine R B g).obj` with `sheafExt (abelianHodgeSheaf R B) g`. -/
def hodgeLineToSheafExt (R : Type) [CommRing R] (B : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g B.toOver.hom] :
    let _ : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
    (hodgeLine R B g).obj ≅ sheafExt (abelianHodgeSheaf R B) g :=
  let _ : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
  eqToIso (hodgeLine_obj R B g) ≪≫
    (Scheme.Modules.pullback B.zeroSection).mapIso (abelianTopDiff_obj_iso R B g) ≪≫
    @asIso _ _ _ _ ((Scheme.Modules.pullbackExteriorPowerComparison B.zeroSection g).app
      (B.toScheme.relativeDifferentials R))
      (Scheme.Modules.isIso_pullbackExteriorPowerComparison_app B.zeroSection g
        (B.toScheme.relativeDifferentials R))

end Definitions

section AbstractCoherence

private lemma pullbackId_inv_comp_pullbackComp_hom {X Y : Scheme.{0}} (g : X ⟶ Y) (M : Y.Modules) :
    (Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp (𝟙 X) g).hom.app M =
      eqToHom (by simp) := by
  have h := Scheme.Modules.pseudofunctor_right_unitality_app g M
  have h1 := congrArg ((Scheme.Modules.pullbackComp (𝟙 X) g).hom.app M ≫ ·) h
  rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] at h1
  have h2 := congrArg ((Scheme.Modules.pullbackId X).inv.app ((Scheme.Modules.pullback g).obj M) ≫ ·) h1
  rw [Iso.inv_hom_id_app, ← Category.assoc] at h2
  have h3 := congrArg (· ≫ eqToHom (by simp : (Scheme.Modules.pullback (𝟙 X ≫ g)).obj M =
      (Scheme.Modules.pullback g).obj M)) h2
  erw [Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h3
  exact h3.symm

private lemma pullbackCongr_hom_app_comp_pullbackComp_inv_app {X Y Z : Scheme.{0}}
    {a b : X ⟶ Y} (p : a = b) (f : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp a f).inv.app M ≫
        (Scheme.Modules.pullbackCongr p).hom.app ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullbackCongr (congrArg (· ≫ f) p)).hom.app M ≫
        (Scheme.Modules.pullbackComp b f).inv.app M := by
  subst p; simp [Scheme.Modules.pullbackCongr]

private lemma pullbackComp_inv_comp_pullback_map_pullbackComp_hom {W X Y Z : Scheme.{0}}
    (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp (f ≫ g) h).inv.app M ≫
        (Scheme.Modules.pullbackComp f g).inv.app ((Scheme.Modules.pullback h).obj M) ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).hom.app M) =
      (Scheme.Modules.pullbackCongr (Category.assoc f g h)).hom.app M ≫
        (Scheme.Modules.pullbackComp f (g ≫ h)).inv.app M := by
  have hc := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app f g h M
  have hc' := congrArg (· ≫ (Scheme.Modules.pullback f).map
    ((Scheme.Modules.pullbackComp g h).hom.app M)) hc
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id] at hc'
  erw [Category.comp_id] at hc'
  have hc'' := congrArg ((Scheme.Modules.pullbackCongr (Category.assoc f g h)).hom.app M ≫ ·) hc'
  have hcongr : (Scheme.Modules.pullbackCongr (Category.assoc f g h)).hom.app M ≫
      eqToHom (by rw [Category.assoc] :
        (Scheme.Modules.pullback (f ≫ (g ≫ h))).obj M =
          (Scheme.Modules.pullback ((f ≫ g) ≫ h)).obj M) = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [← Category.assoc ((Scheme.Modules.pullbackCongr _).hom.app M), hcongr, Category.id_comp] at hc''
  exact hc''.symm

private lemma pullback_map_pullbackCongr_hom_comp_pullbackComp_inv {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) {a b : Y ⟶ Z} (p : a = b) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp f a).inv.app M ≫
        (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr p).hom.app M) =
      (Scheme.Modules.pullbackCongr (congrArg (f ≫ ·) p)).hom.app M ≫
        (Scheme.Modules.pullbackComp f b).inv.app M := by
  subst p; simp [Scheme.Modules.pullbackCongr]

lemma pullbackExteriorPowerComparison_congr {X Y : Scheme.{0}} {f g : X ⟶ Y}
    (h : f = g) (n : ℕ) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app ((SheafOfModules.exteriorPower Y.sheaf n).obj M) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison g n).app M =
      (Scheme.Modules.pullbackExteriorPowerComparison f n).app M ≫
        (SheafOfModules.exteriorPower X.sheaf n).map ((Scheme.Modules.pullbackCongr h).hom.app M) := by
  subst h
  dsimp [Scheme.Modules.pullbackCongr]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

lemma pullbackExteriorPowerComparison_comp_hom {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp f g).hom.app ((SheafOfModules.exteriorPower Z.sheaf n).obj M) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) n).app M =
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackExteriorPowerComparison g n).app M) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f n).app ((Scheme.Modules.pullback g).obj M) ≫
        (SheafOfModules.exteriorPower X.sheaf n).map ((Scheme.Modules.pullbackComp f g).hom.app M) := by
  have hc := congrArg ((Scheme.Modules.pullbackComp f g).hom.app
      ((SheafOfModules.exteriorPower Z.sheaf n).obj M) ≫ ·)
    (pullbackExteriorPowerComparison_comp f g n M)
  erw [Iso.hom_inv_id_app_assoc] at hc
  have hid : (SheafOfModules.exteriorPower X.sheaf n).map
        ((Scheme.Modules.pullbackComp f g).inv.app M) ≫
        (SheafOfModules.exteriorPower X.sheaf n).map
          ((Scheme.Modules.pullbackComp f g).hom.app M) =
      𝟙 _ :=
    ((SheafOfModules.exteriorPower X.sheaf n).mapIso
      ((Scheme.Modules.pullbackComp f g).app M)).inv_hom_id
  refine Eq.symm (calc
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackExteriorPowerComparison g n).app M) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f n).app ((Scheme.Modules.pullback g).obj M) ≫
        (SheafOfModules.exteriorPower X.sheaf n).map ((Scheme.Modules.pullbackComp f g).hom.app M)
      = ((Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackExteriorPowerComparison g n).app M) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison f n).app ((Scheme.Modules.pullback g).obj M)) ≫
          (SheafOfModules.exteriorPower X.sheaf n).map ((Scheme.Modules.pullbackComp f g).hom.app M) :=
        (Category.assoc _ _ _).symm
    _ = ((Scheme.Modules.pullbackComp f g).hom.app ((SheafOfModules.exteriorPower Z.sheaf n).obj M) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) n).app M ≫
          (SheafOfModules.exteriorPower X.sheaf n).map ((Scheme.Modules.pullbackComp f g).inv.app M)) ≫
          (SheafOfModules.exteriorPower X.sheaf n).map ((Scheme.Modules.pullbackComp f g).hom.app M) :=
        congrArg (· ≫ _) hc.symm
    _ = (Scheme.Modules.pullbackComp f g).hom.app ((SheafOfModules.exteriorPower Z.sheaf n).obj M) ≫
          ((Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) n).app M ≫
            ((SheafOfModules.exteriorPower X.sheaf n).map ((Scheme.Modules.pullbackComp f g).inv.app M) ≫
              (SheafOfModules.exteriorPower X.sheaf n).map ((Scheme.Modules.pullbackComp f g).hom.app M))) :=
        (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    _ = (Scheme.Modules.pullbackComp f g).hom.app ((SheafOfModules.exteriorPower Z.sheaf n).obj M) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison (f ≫ g) n).app M :=
        congrArg ((Scheme.Modules.pullbackComp f g).hom.app _ ≫ ·)
          ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _)))

private lemma abelianHodgeSheaf_coh_step {S₁ S₂ A₁ A₂ A₃ : Scheme.{0}}
    (ρ : S₁ ⟶ S₂) (z₁ : S₂ ⟶ A₁) (z₂ : S₁ ⟶ A₂) (z₃ : S₁ ⟶ A₃)
    (gpb : A₂ ⟶ A₁) (e : A₃ ⟶ A₂) (q_VU : A₃ ⟶ A₁)
    (hbc : z₂ ≫ gpb = ρ ≫ z₁) (hzero : z₃ ≫ e = z₂) (hfst : e ≫ gpb = q_VU)
    (hz_qVU : z₃ ≫ q_VU = ρ ≫ z₁) (Ω_U : A₁.Modules)
    (Ω_UV : A₂.Modules) (Ω_V : A₃.Modules)
    (α : (Scheme.Modules.pullback gpb).obj Ω_U ⟶ Ω_UV)
    (β : (Scheme.Modules.pullback e).obj Ω_UV ⟶ Ω_V)
    (γ : (Scheme.Modules.pullback q_VU).obj Ω_U ⟶ Ω_V)
    (hrel : (Scheme.Modules.pullback e).map α ≫ β =
      (Scheme.Modules.pullbackComp e gpb).hom.app Ω_U ≫
        (Scheme.Modules.pullbackCongr hfst).hom.app Ω_U ≫ γ) :
    let hid : z₃ ≫ e = 𝟙 S₁ ≫ z₂ := hzero.trans (Category.id_comp _).symm
    ((Scheme.Modules.pullbackComp ρ z₁).hom.app Ω_U ≫
        (Scheme.Modules.pullbackCongr hbc.symm).hom.app Ω_U ≫
        (Scheme.Modules.pullbackComp z₂ gpb).inv.app Ω_U ≫
        (Scheme.Modules.pullback z₂).map α) ≫
      ((Scheme.Modules.pullbackId S₁).inv.app ((Scheme.Modules.pullback z₂).obj Ω_UV) ≫
        (Scheme.Modules.pullbackComp (𝟙 S₁) z₂).hom.app Ω_UV ≫
        (Scheme.Modules.pullbackCongr hid.symm).hom.app Ω_UV ≫
        (Scheme.Modules.pullbackComp z₃ e).inv.app Ω_UV ≫
        (Scheme.Modules.pullback z₃).map β) =
      (Scheme.Modules.pullbackComp ρ z₁).hom.app Ω_U ≫
        (Scheme.Modules.pullbackCongr hz_qVU.symm).hom.app Ω_U ≫
        (Scheme.Modules.pullbackComp z₃ q_VU).inv.app Ω_U ≫
        (Scheme.Modules.pullback z₃).map γ := by
  intro hid
  have hn1 := (Scheme.Modules.pullbackId S₁).inv.naturality ((Scheme.Modules.pullback z₂).map α)
  have hn2 := (Scheme.Modules.pullbackComp (𝟙 S₁) z₂).hom.naturality α
  have hn3 := (Scheme.Modules.pullbackCongr hid.symm).hom.naturality α
  have hn4 := (Scheme.Modules.pullbackComp z₃ e).inv.naturality α
  dsimp only [Functor.comp_map, Functor.id_map] at hn1 hn2 hn4
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback z₂).map α), hn1, Category.assoc,
    reassoc_of% hn2, reassoc_of% hn3, reassoc_of% hn4,
    ← Functor.map_comp (Scheme.Modules.pullback z₃), hrel, Functor.map_comp, Functor.map_comp]
  have hmid : (Scheme.Modules.pullbackComp z₂ gpb).inv.app Ω_U ≫
        (Scheme.Modules.pullbackId S₁).inv.app ((Scheme.Modules.pullback z₂).obj ((Scheme.Modules.pullback gpb).obj Ω_U)) ≫
        (Scheme.Modules.pullbackComp (𝟙 S₁) z₂).hom.app ((Scheme.Modules.pullback gpb).obj Ω_U) ≫
        (Scheme.Modules.pullbackCongr hid.symm).hom.app ((Scheme.Modules.pullback gpb).obj Ω_U) ≫
        (Scheme.Modules.pullbackComp z₃ e).inv.app ((Scheme.Modules.pullback gpb).obj Ω_U) ≫
        (Scheme.Modules.pullback z₃).map ((Scheme.Modules.pullbackComp e gpb).hom.app Ω_U) =
      (Scheme.Modules.pullbackCongr (congrArg (· ≫ gpb) hzero.symm)).hom.app Ω_U ≫
        (Scheme.Modules.pullbackCongr (Category.assoc z₃ e gpb)).hom.app Ω_U ≫
        (Scheme.Modules.pullbackComp z₃ (e ≫ gpb)).inv.app Ω_U := by
    rw [← Category.assoc ((Scheme.Modules.pullbackId S₁).inv.app _),
      pullbackId_inv_comp_pullbackComp_hom]
    have hcongr_eq : eqToHom (by simp) ≫
          (Scheme.Modules.pullbackCongr hid.symm).hom.app ((Scheme.Modules.pullback gpb).obj Ω_U) =
        (Scheme.Modules.pullbackCongr hzero.symm).hom.app ((Scheme.Modules.pullback gpb).obj Ω_U) := by
      simp [Scheme.Modules.pullbackCongr]
    rw [← Category.assoc (eqToHom _), hcongr_eq,
      ← Category.assoc ((Scheme.Modules.pullbackComp z₂ gpb).inv.app Ω_U),
      pullbackCongr_hom_app_comp_pullbackComp_inv_app hzero.symm gpb Ω_U]
    simp only [Category.assoc]
    exact congrArg _ (pullbackComp_inv_comp_pullback_map_pullbackComp_hom z₃ e gpb Ω_U)
  rw [reassoc_of% hmid,
    reassoc_of% (pullback_map_pullbackCongr_hom_comp_pullbackComp_inv z₃ hfst Ω_U)]
  have hcongr_top : (Scheme.Modules.pullbackCongr hbc.symm).hom.app Ω_U ≫
        (Scheme.Modules.pullbackCongr (congrArg (· ≫ gpb) hzero.symm)).hom.app Ω_U ≫
        (Scheme.Modules.pullbackCongr (Category.assoc z₃ e gpb)).hom.app Ω_U ≫
        (Scheme.Modules.pullbackCongr (congrArg (z₃ ≫ ·) hfst)).hom.app Ω_U =
      (Scheme.Modules.pullbackCongr hz_qVU.symm).hom.app Ω_U := by
    simp [Scheme.Modules.pullbackCongr]
  rw [reassoc_of% hcongr_top]

lemma pullbackCongr_hom_app_comp_relativeDifferentialsPullbackHom {R R' : Type}
    [CommRing R] [CommRing R'] [Algebra R R'] {X Y : Scheme.{0}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))] {p₁ p₂ : Y ⟶ X} (hp : p₁ = p₂)
    (sq₁ : CommSq p₁ (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (sq₂ : CommSq p₂ (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    (Scheme.Modules.pullbackCongr hp).hom.app (X.relativeDifferentials R) ≫
        relativeDifferentialsPullbackHom sq₂ =
      relativeDifferentialsPullbackHom sq₁ := by
  subst hp; simp [Scheme.Modules.pullbackCongr]

end AbstractCoherence

section AbelianHodgeCoherence

lemma abelianHodgeSheaf_baseChange_overId_eq {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1) :
    let R := Γ(S, U.1)
    let R' := Γ(S, V.1)
    let _ : Algebra R R' := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    let ρ := affineRestrictSpec U V hVU
    let A_U := A.baseChange U.2.fromSpec
    let A_V := A.baseChange V.2.fromSpec
    let A_UV := A_U.baseChange (resSpecMap hVU)
    let e := resAbelianIso A hVU
    let q_VU := affineBaseChangeLift A hVU
    let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
    let _ : A_V.toScheme.Over (Spec (.of R')) := ⟨A_V.toOver.hom⟩
    let _ : A_UV.toScheme.Over (Spec (.of R')) := ⟨A_UV.toOver.hom⟩
    let _ : A_V.toScheme.Over (Spec (.of R)) := ⟨A_V.toOver.hom ≫ ρ⟩
    let _ : q_VU.IsOver (Spec (.of R)) := ⟨affineBaseChangeLift_snd A hVU⟩
    let H_qVU : IsPullback q_VU (A_V.toScheme ↘ Spec (.of R')) (A_U.toScheme ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
      isPullback_affineBaseChangeLift A hVU
    have hsnd := abelianBaseChangeIso_hom_snd A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
      (affineRestrictSpec_fromSpec U V hVU) q_VU
      (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
    have hzero := abelianBaseChangeIso_zeroSection A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
      (affineRestrictSpec_fromSpec U V hVU) q_VU
      (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
    have hz_qVU : A_V.zeroSection ≫ q_VU = ρ ≫ A_U.zeroSection :=
      zeroSection_baseChangeLift A U.2.fromSpec V.2.fromSpec ρ (affineRestrictSpec_fromSpec U V hVU)
    (abelianHodgeSheafBaseChangeIso R R' A_U).hom ≫
        (abelianHodgeSheafIsoOverId R' e hsnd hzero).hom =
      (Scheme.Modules.pullbackComp ρ A_U.zeroSection).hom.app (A_U.toScheme.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackCongr hz_qVU.symm).hom.app (A_U.toScheme.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackComp A_V.zeroSection q_VU).inv.app (A_U.toScheme.relativeDifferentials R) ≫
        (Scheme.Modules.pullback A_V.zeroSection).map (relativeDifferentialsBaseChangeIso H_qVU).hom := by
  intro R R' _ ρ A_U A_V A_UV e q_VU _ _ _ _ _ H_qVU hsnd hzero hz_qVU
  let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
  have hfρ : f = ρ := rfl
  let gpb : A_UV.toScheme ⟶ A_U.toScheme := pullback.fst A_U.toOver.hom f
  let _ : A_UV.toScheme.Over (Spec (.of R)) := ⟨A_UV.toOver.hom ≫ f⟩
  let H_gpb : IsPullback gpb (A_UV.toScheme ↘ Spec (.of R')) (A_U.toScheme ↘ Spec (.of R)) f :=
    IsPullback.of_hasPullback A_U.toOver.hom f
  let H_e := isPullback_overId_self R' e hsnd
  have _ : gpb.IsOver (Spec (.of R)) := ⟨pullback.condition⟩
  have _ : e.hom.IsOver (Spec (.of R')) := ⟨hsnd⟩
  have hfst : e.hom ≫ gpb = q_VU := abelianBaseChangeIso_hom_fst A U.2.fromSpec V.2.fromSpec
    (resSpecMap hVU) (affineRestrictSpec_fromSpec U V hVU) q_VU
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  have hbc : A_UV.zeroSection ≫ gpb = f ≫ A_U.zeroSection := by
    dsimp only [A_UV]; rw [A_U.zeroSection_baseChange (resSpecMap hVU)]
    exact pullback.lift_fst _ _ _
  have hz_f : A_V.zeroSection ≫ q_VU = f ≫ A_U.zeroSection := hz_qVU.trans (congrArg (· ≫ _) hfρ.symm)
  let Ω_U := A_U.toScheme.relativeDifferentials R
  have hrel : (Scheme.Modules.pullback e.hom).map (relativeDifferentialsBaseChangeIso H_gpb).hom ≫
        (relativeDifferentialsBaseChangeIso H_e).hom =
      (Scheme.Modules.pullbackComp e.hom gpb).hom.app Ω_U ≫
        (Scheme.Modules.pullbackCongr hfst).hom.app Ω_U ≫
        (relativeDifferentialsBaseChangeIso H_qVU).hom := by
    rw [relativeDifferentialsBaseChangeIso_hom H_qVU]
    have hcomp := @relativeDifferentialsPullbackHom_comp R R' R' _ _ _
      (inferInstance : Algebra R R') (Algebra.id R') (inferInstance : Algebra R R')
      A_V.toScheme A_UV.toScheme A_U.toScheme _ _ _ e.hom gpb
      H_e.toCommSq H_gpb.toCommSq (by rw [hfst]; exact H_qVU.toCommSq)
    have hcongr : (Scheme.Modules.pullbackCongr hfst).hom.app Ω_U ≫
          relativeDifferentialsPullbackHom H_qVU.toCommSq =
        relativeDifferentialsPullbackHom (by rw [hfst]; exact H_qVU.toCommSq) :=
      pullbackCongr_hom_app_comp_relativeDifferentialsPullbackHom hfst _ _
    rw [hcongr, hcomp]
    dsimp only [Ω_U]
    rw [relativeDifferentialsBaseChangeIso_hom, relativeDifferentialsBaseChangeIso_hom,
      Iso.hom_inv_id_app_assoc]
  have hstep := abelianHodgeSheaf_coh_step f A_U.zeroSection A_UV.zeroSection A_V.zeroSection
    gpb e.hom q_VU hbc hzero hfst hz_f Ω_U
    (A_UV.toScheme.relativeDifferentials R') (A_V.toScheme.relativeDifferentials R')
    (relativeDifferentialsBaseChangeIso H_gpb).hom (relativeDifferentialsBaseChangeIso H_e).hom
    (relativeDifferentialsBaseChangeIso H_qVU).hom hrel
  dsimp only [abelianHodgeSheafBaseChangeIso, abelianHodgeSheafIsoOverId,
    abelianHodgeSheafPullIsoOverId, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  exact hstep

end AbelianHodgeCoherence

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
