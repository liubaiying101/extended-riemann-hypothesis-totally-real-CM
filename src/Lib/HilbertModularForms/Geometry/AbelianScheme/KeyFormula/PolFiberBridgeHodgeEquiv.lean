module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalModel
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeExtRing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeCoh
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeCohAux
import Mathlib.Tactic.Lemma

/-!
# Affine-Open Exterior-Power Equivalence for `globalHodgeLine`

Constructs `affineHodgeExtEquiv : Γ((globalHodgeLine S A g).obj, U) ≃ₗ[Γ(S, U)] ⋀[Γ(S, U)]^g ω_{A_U}`
and proves the section-level pullback compatibility lemmas used by `PolFiberBridgeHodge`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section RingTransport

def σRingEquiv (R : Type) [CommRing R] : Γ(Spec (.of R), ⊤) ≃+* R :=
  (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv

def ωTopToOmega (R : Type) [CommRing R] (B : AbelianScheme (Spec (.of R))) :
    Γ(abelianHodgeSheaf R B, ⊤) →ₛₗ[(σRingEquiv R : Γ(Spec (.of R), ⊤) →+* R)]
      abelianHodgeOmega R B where
  toFun x := (abelianHodgeModuleSpecΓEquiv R B).symm x
  map_add' _ _ := rfl
  map_smul' r x := by
    let : Algebra R Γ(Spec (.of R), ⊤) :=
      ((Spec (.of R)).baseRingToStructurePresheaf R).app (.op ⊤) |>.hom.toAlgebra
    have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _; simp
    have h2 : Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) ((σRingEquiv R) r) = r := by
      rw [Scheme.Modules.baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
      change ((Scheme.ΓSpecIso (.of R)).hom ≫ (Scheme.ΓSpecIso (.of R)).inv) r = r
      rw [Iso.hom_inv_id, CommRingCat.id_apply]
    let z : abelianHodgeOmega R B := (abelianHodgeModuleSpecΓEquiv R B).symm x
    have h1 : (((σRingEquiv R) r • z : abelianHodgeOmega R B) : Γ(abelianHodgeSheaf R B, ⊤)) = r • x := by
      have h := Scheme.Modules.base_smul_globalSections R (Spec (.of R)) (abelianHodgeSheaf R B)
        ((σRingEquiv R) r) x
      rw [h2] at h
      exact h
    exact h1.symm

def omegaToωTop (R : Type) [CommRing R] (B : AbelianScheme (Spec (.of R))) :
    abelianHodgeOmega R B →ₛₗ[((σRingEquiv R).symm : R →+* Γ(Spec (.of R), ⊤))]
      Γ(abelianHodgeSheaf R B, ⊤) where
  toFun x := (abelianHodgeModuleSpecΓEquiv R B x : Γ(abelianHodgeSheaf R B, ⊤))
  map_add' _ _ := rfl
  map_smul' r x := by
    let : Algebra R Γ(Spec (.of R), ⊤) :=
      ((Spec (.of R)).baseRingToStructurePresheaf R).app (.op ⊤) |>.hom.toAlgebra
    have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _; simp
    have h2 : Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r =
        ((σRingEquiv R).symm : R →+* Γ(Spec (.of R), ⊤)) r := by
      rw [Scheme.Modules.baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
      rfl
    let y : Γ(abelianHodgeSheaf R B, ⊤) := abelianHodgeModuleSpecΓEquiv R B x
    have h := Scheme.Modules.base_smul_globalSections R (Spec (.of R)) (abelianHodgeSheaf R B) r y
    rw [h2] at h
    exact h

lemma ωTopToOmega_omegaToωTop (R : Type) [CommRing R] (B : AbelianScheme (Spec (.of R)))
    (x : abelianHodgeOmega R B) : ωTopToOmega R B (omegaToωTop R B x) = x :=
  (abelianHodgeModuleSpecΓEquiv R B).symm_apply_apply x

lemma omegaToωTop_ωTopToOmega (R : Type) [CommRing R] (B : AbelianScheme (Spec (.of R)))
    (y : Γ(abelianHodgeSheaf R B, ⊤)) : omegaToωTop R B (ωTopToOmega R B y) = y :=
  (abelianHodgeModuleSpecΓEquiv R B).apply_symm_apply y

def extTopToOmegaEquiv (R : Type) [CommRing R] (B : AbelianScheme (Spec (.of R))) (g : ℕ) :
    ⋀[Γ(Spec (.of R), ⊤)]^g Γ(abelianHodgeSheaf R B, ⊤) ≃+ ⋀[R]^g (abelianHodgeOmega R B) :=
  let F := exteriorPowerBaseChangeSemilinear (σRingEquiv R : Γ(Spec (.of R), ⊤) →+* R)
    (ωTopToOmega R B) g
  let G := exteriorPowerBaseChangeSemilinear ((σRingEquiv R).symm : R →+* Γ(Spec (.of R), ⊤))
    (omegaToωTop R B) g
  { toFun := F
    invFun := G
    map_add' := F.map_add
    left_inv := fun x ↦ by
      induction exteriorPower.mem_span_ιMulti x using Submodule.span_induction with
      | zero => simp [F, G]
      | add x y _ _ hx hy => simp only [_root_.map_add] at hx hy ⊢; rw [hx, hy]
      | smul a x _ hx =>
        change G (F (a • x)) = a • x
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
        exact congrArg₂ (· • ·) (RingEquiv.symm_apply_apply (σRingEquiv R) a) hx
      | mem x hx =>
        obtain ⟨m, rfl⟩ := hx
        dsimp [F, G]
        rw [exteriorPowerBaseChangeSemilinear_ιMulti, exteriorPowerBaseChangeSemilinear_ιMulti]
        rfl
    right_inv := fun y ↦ by
      induction exteriorPower.mem_span_ιMulti y using Submodule.span_induction with
      | zero => simp [F, G]
      | add x y _ _ hx hy => simp only [_root_.map_add] at hx hy ⊢; rw [hx, hy]
      | smul b y _ hy =>
        change F (G (b • y)) = b • y
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
        exact congrArg₂ (· • ·) (RingEquiv.apply_symm_apply (σRingEquiv R) b) hy
      | mem y hy =>
        obtain ⟨m, rfl⟩ := hy
        dsimp [F, G]
        rw [exteriorPowerBaseChangeSemilinear_ιMulti, exteriorPowerBaseChangeSemilinear_ιMulti]
        rfl }

lemma extTopToOmegaEquiv_ιMulti (R : Type) [CommRing R]
    (B : AbelianScheme (Spec (.of R))) (g : ℕ) (m : Fin g → Γ(abelianHodgeSheaf R B, ⊤)) :
    extTopToOmegaEquiv R B g (exteriorPower.ιMulti Γ(Spec (.of R), ⊤) g m) =
      exteriorPower.ιMulti R g (fun j ↦ ωTopToOmega R B (m j)) :=
  exteriorPowerBaseChangeSemilinear_ιMulti _ (ωTopToOmega R B) g m

lemma extTopToOmegaEquiv_smul (R : Type) [CommRing R] (B : AbelianScheme (Spec (.of R)))
    (g : ℕ) (a : Γ(Spec (.of R), ⊤)) (x : ⋀[Γ(Spec (.of R), ⊤)]^g Γ(abelianHodgeSheaf R B, ⊤)) :
    extTopToOmegaEquiv R B g (a • x) = (σRingEquiv R a) • extTopToOmegaEquiv R B g x :=
  LinearMap.map_smulₛₗ (exteriorPowerBaseChangeSemilinear (σRingEquiv R : Γ(Spec (.of R), ⊤) →+* R)
    (ωTopToOmega R B) g) a x

end RingTransport

section AffineEquiv

/-- Canonical `Γ(S, U)`-linear equivalence between sections of `globalHodgeLine S A g` over an
affine open `U` and `⋀[Γ(S, U)]^g (abelianHodgeOmega Γ(S, U) (A.baseChange U.2.fromSpec))`. -/
def affineHodgeExtEquiv {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (U : S.affineOpens) :
    Γ((globalHodgeLine S A g).obj, U.1) ≃ₗ[Γ(S, U.1)]
      ⋀[Γ(S, U.1)]^g (abelianHodgeOmega Γ(S, U.1) (A.baseChange U.2.fromSpec)) :=
  let R := Γ(S, U.1)
  let A_U := A.baseChange U.2.fromSpec
  let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
  let _ : SmoothOfRelativeDimension g A_U.toOver.hom := smooth_baseChange A g U.2.fromSpec
  have _ : (A_U.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  have _ : (abelianHodgeSheaf R A_U).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback A_U.zeroSection _
  let hModel := globalHodgeLineLocalModel S A g
  let eU : Γ((globalHodgeLine S A g).obj, U.1) ≃+ Γ((affineHodgeLine A g U).obj, ⊤) :=
    AddEquiv.ofBijective (hModel.choose U) (hModel.choose_spec.1 U)
  let eExt : Γ((affineHodgeLine A g U).obj, ⊤) ≃+
      Γ(sheafExt (abelianHodgeSheaf R A_U) g, ⊤) :=
    AddEquiv.ofBijective ((hodgeLineToSheafExt R A_U g).hom.app ⊤).hom
      (ConcreteCategory.bijective_of_isIso ((hodgeLineToSheafExt R A_U g).hom.app ⊤))
  let eSec : Γ(sheafExt (abelianHodgeSheaf R A_U) g, ⊤) ≃+
      ⋀[Γ(Spec (.of R), ⊤)]^g Γ(abelianHodgeSheaf R A_U, ⊤) :=
    (extToSectionsEquiv (abelianHodgeSheaf R A_U) g
      (AlgebraicGeometry.isAffineOpen_top (Spec (.of R)))).symm.toAddEquiv
  let eAdd := eU.trans (eExt.trans (eSec.trans (extTopToOmegaEquiv R A_U g)))
  { toAddEquiv := eAdd
    map_smul' := fun r s ↦ by
      dsimp only [eAdd, AddEquiv.trans_apply, RingHom.id_apply]
      have hs1 : eU (r • s) = (Scheme.ΓSpecIso (.of R)).inv r • eU s := hModel.choose_spec.2.1 U r s
      have hs2 : eExt ((Scheme.ΓSpecIso (.of R)).inv r • eU s) =
          (Scheme.ΓSpecIso (.of R)).inv r • eExt (eU s) := by
        change ((hodgeLineToSheafExt R A_U g).hom.app ⊤) ((Scheme.ΓSpecIso (.of R)).inv r • eU s) =
          (Scheme.ΓSpecIso (.of R)).inv r • ((hodgeLineToSheafExt R A_U g).hom.app ⊤) (eU s)
        exact Scheme.Modules.Hom.app_smul _ _ _
      have hs3 : eSec ((Scheme.ΓSpecIso (.of R)).inv r • eExt (eU s)) =
          (Scheme.ΓSpecIso (.of R)).inv r • eSec (eExt (eU s)) := by
        change (extToSectionsEquiv (abelianHodgeSheaf R A_U) g
            (AlgebraicGeometry.isAffineOpen_top (Spec (.of R)))).symm
            ((Scheme.ΓSpecIso (.of R)).inv r • eExt (eU s)) =
          (Scheme.ΓSpecIso (.of R)).inv r •
            (extToSectionsEquiv (abelianHodgeSheaf R A_U) g
              (AlgebraicGeometry.isAffineOpen_top (Spec (.of R)))).symm (eExt (eU s))
        exact LinearEquiv.map_smul _ _ _
      have hs4 : extTopToOmegaEquiv R A_U g
            ((Scheme.ΓSpecIso (.of R)).inv r • eSec (eExt (eU s))) =
          r • extTopToOmegaEquiv R A_U g (eSec (eExt (eU s))) := by
        refine (extTopToOmegaEquiv_smul R A_U g _ _).trans (congrArg (· • _) ?_)
        change ((Scheme.ΓSpecIso (.of R)).inv ≫ (Scheme.ΓSpecIso (.of R)).hom) r = r
        rw [Iso.inv_hom_id, CommRingCat.id_apply]
      exact (congrArg (fun x ↦ extTopToOmegaEquiv R A_U g (eSec (eExt x))) hs1).trans
        ((congrArg (fun x ↦ extTopToOmegaEquiv R A_U g (eSec x)) hs2).trans
          ((congrArg (extTopToOmegaEquiv R A_U g) hs3).trans hs4)) }

private lemma moduleSpecΓ_comp_pullbackSections {R R' : Type} [CommRing R] [CommRing R']
    [Algebra R R'] {M : (Spec (.of R)).Modules} {M' N : (Spec (.of R')).Modules}
    (Φ : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj M ⟶ N)
    (Φ₁ : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj M ⟶ M')
    (Φ₂ : M' ⟶ N) (hΦ : Φ = Φ₁ ≫ Φ₂) (m : moduleSpecΓFunctor.obj M) :
    ((Φ.app ⊤ ((Spec.map (CommRingCat.ofHom (algebraMap R R'))).pullbackSections M ⊤ m)) :
      moduleSpecΓFunctor.obj N) =
    (moduleSpecΓFunctor.map Φ₂).hom
      ((moduleSpecΓFunctor.map Φ₁).hom
        ((CommRingCat.Hom.moduleSpecΓPullback (CommRingCat.ofHom (algebraMap R R'))).app M
          ((ModuleCat.extendScalarsAlgebraMapIso (moduleSpecΓFunctor.obj M)).inv ((1 : R') ⊗ₜ[R] m)))) := by
  subst hΦ
  let φ : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom (algebraMap R R')
  have h1 : (((Φ₁ ≫ Φ₂).app ⊤ ((Spec.map φ).pullbackSections M ⊤ m)) :
        moduleSpecΓFunctor.obj N) =
      (moduleSpecΓFunctor.map (Φ₁ ≫ Φ₂)).hom
        ((CommRingCat.Hom.moduleSpecΓPullback φ).app M
          ((ModuleCat.extendScalarsAlgebraMapIso (moduleSpecΓFunctor.obj M)).inv ((1 : R') ⊗ₜ[R] m))) := by
    have h3 : (CommRingCat.Hom.moduleSpecΓPullback φ).app M
          ((ModuleCat.extendScalarsAlgebraMapIso (moduleSpecΓFunctor.obj M)).inv ((1 : R') ⊗ₜ[R] m)) =
        (moduleSpecΓFunctor (R := .of R)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app M) m := by
      rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
      exact CommRingCat.Hom.moduleSpecΓPullback_app_one_tmul φ M m
    erw [Scheme.Hom.pullbackSections_apply]
    exact congrArg (moduleSpecΓFunctor.map (Φ₁ ≫ Φ₂)).hom h3.symm
  have h2 : (moduleSpecΓFunctor.map (Φ₁ ≫ Φ₂)).hom
        ((CommRingCat.Hom.moduleSpecΓPullback φ).app M
          ((ModuleCat.extendScalarsAlgebraMapIso (moduleSpecΓFunctor.obj M)).inv ((1 : R') ⊗ₜ[R] m))) =
      (moduleSpecΓFunctor.map Φ₂).hom
        ((moduleSpecΓFunctor.map Φ₁).hom
          ((CommRingCat.Hom.moduleSpecΓPullback φ).app M
            ((ModuleCat.extendScalarsAlgebraMapIso (moduleSpecΓFunctor.obj M)).inv ((1 : R') ⊗ₜ[R] m)))) := by
    rw [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact h1.trans h2

lemma ωTopToOmega_Φ_pullbackSections {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1)
    (x : abelianHodgeOmega Γ(S, U.1) (A.baseChange U.2.fromSpec)) :
    let R := Γ(S, U.1)
    let R' := Γ(S, V.1)
    let _ : Algebra R R' := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    let ρ := affineRestrictSpec U V hVU
    let A_U := A.baseChange U.2.fromSpec
    let A_V := A.baseChange V.2.fromSpec
    let e := resAbelianIso A hVU
    let q_VU := affineBaseChangeLift A hVU
    have hsnd := abelianBaseChangeIso_hom_snd A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
      (affineRestrictSpec_fromSpec U V hVU) q_VU
      (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
    have hzero := abelianBaseChangeIso_zeroSection A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
      (affineRestrictSpec_fromSpec U V hVU) q_VU
      (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
    let Φ := (abelianHodgeSheafBaseChangeIso R R' A_U).hom ≫
      (abelianHodgeSheafIsoOverId R' e hsnd hzero).hom
    ωTopToOmega R' A_V (Φ.app ⊤ (ρ.pullbackSections (abelianHodgeSheaf R A_U) ⊤ (omegaToωTop R A_U x))) =
      affineHodgeOmegaResEquiv A hVU ((1 : R') ⊗ₜ[R] x) := by
  intro R R' instAlg ρ A_U A_V e q_VU hsnd hzero Φ
  let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
  have _ : (A_U.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  have _ : (abelianHodgeSheaf R A_U).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback A_U.zeroSection _
  have hab : (ρ.pullbackSections (abelianHodgeSheaf R A_U) ⊤ (omegaToωTop R A_U x) :
        Γ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj
          (abelianHodgeSheaf R A_U), ⊤)) =
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))).pullbackSections
        (abelianHodgeSheaf R A_U) ⊤ (omegaToωTop R A_U x) := by
    rw [Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply]
    rfl
  have hL : ωTopToOmega R' A_V (Φ.app ⊤ (ρ.pullbackSections (abelianHodgeSheaf R A_U) ⊤ (omegaToωTop R A_U x))) =
      ωTopToOmega R' A_V (Φ.app ⊤ ((Spec.map (CommRingCat.ofHom (algebraMap R R'))).pullbackSections
        (abelianHodgeSheaf R A_U) ⊤ (omegaToωTop R A_U x))) :=
    congrArg (fun z ↦ ωTopToOmega R' A_V (Φ.app ⊤ z)) hab
  have hm : omegaToωTop R A_U x = abelianHodgeModuleSpecΓEquiv R A_U x := rfl
  have h1 := @moduleSpecΓ_comp_pullbackSections R R' _ _ instAlg
    (abelianHodgeSheaf R A_U)
    (abelianHodgeSheaf R' (A_U.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R R')))))
    (abelianHodgeSheaf R' A_V)
    Φ
    (abelianHodgeSheafBaseChangeIso R R' A_U).hom
    (abelianHodgeSheafIsoOverId R' e hsnd hzero).hom
    rfl
    (abelianHodgeModuleSpecΓEquiv R A_U x)
  have h5 : (moduleSpecΓFunctor.map (abelianHodgeSheafBaseChangeIso R R' A_U).hom).hom
        ((CommRingCat.Hom.moduleSpecΓPullback (CommRingCat.ofHom (algebraMap R R'))).app
            (abelianHodgeSheaf R A_U)
          ((ModuleCat.extendScalarsAlgebraMapIso
              (moduleSpecΓFunctor.obj (abelianHodgeSheaf R A_U))).inv
            ((1 : R') ⊗ₜ[R] (abelianHodgeModuleSpecΓEquiv R A_U x)))) =
      abelianHodgeModuleSpecΓEquiv R'
          (A_U.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
        (abelianHodgeOmegaBaseChangeEquiv R R' A_U ((1 : R') ⊗ₜ[R] x)) := by
    dsimp only [abelianHodgeOmegaBaseChangeEquiv, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply]
    exact congrArg (fun k ↦
        (moduleSpecΓFunctor.map (abelianHodgeSheafBaseChangeIso R R' A_U).hom).hom k)
      (congrArg (fun g : (ModuleCat.extendScalars (CommRingCat.ofHom (algebraMap R R')).hom).obj
            (moduleSpecΓFunctor.obj (abelianHodgeSheaf R A_U)) ⟶
          moduleSpecΓFunctor.obj ((Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap R R')))).obj (abelianHodgeSheaf R A_U)) ↦
        g ((ModuleCat.extendScalarsAlgebraMapIso
            (moduleSpecΓFunctor.obj (abelianHodgeSheaf R A_U))).inv
          ((1 : R') ⊗ₜ[R] (abelianHodgeModuleSpecΓEquiv R A_U x))))
        (CommRingCat.Hom.moduleSpecΓPullbackIso_hom
          (CommRingCat.ofHom (algebraMap R R')) (abelianHodgeSheaf R A_U)).symm)
  have h5' := congrArg
    (moduleSpecΓFunctor.map (abelianHodgeSheafIsoOverId R' e hsnd hzero).hom).hom h5
  have h15 := h1.trans h5'
  have h6 : (moduleSpecΓFunctor.map (abelianHodgeSheafIsoOverId R' e hsnd hzero).hom).hom
        (abelianHodgeModuleSpecΓEquiv R'
            (A_U.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
          (abelianHodgeOmegaBaseChangeEquiv R R' A_U ((1 : R') ⊗ₜ[R] x))) =
      abelianHodgeModuleSpecΓEquiv R' A_V
        (abelianHodgeOmegaEquivOverId R' e hsnd hzero
          (abelianHodgeOmegaBaseChangeEquiv R R' A_U ((1 : R') ⊗ₜ[R] x))) := by
    dsimp only [abelianHodgeOmegaEquivOverId, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have h156 := h15.trans h6
  have h156' := (congrArg (ωTopToOmega R' A_V) h156).trans
    (LinearEquiv.symm_apply_apply (abelianHodgeModuleSpecΓEquiv R' A_V) _)
  conv_rhs at hL => rw [hm]
  have h_all := hL.trans h156'
  refine h_all.trans ?_
  conv_rhs => dsimp only [affineHodgeOmegaResEquiv, LinearEquiv.trans_apply]

lemma pullbackExteriorPowerComparison_pullbackSections_top {X Y : Scheme.{0}}
    (ρ : Y ⟶ X) (g : ℕ) (M : X.Modules) (m : Fin g → Γ(M, ⊤)) :
    (((Scheme.Modules.pullbackExteriorPowerComparison ρ g).app M).app ⊤)
        (ρ.pullbackSections (sheafExt M g) ⊤ (M.exteriorPowerMk (R := X.sheaf) (.op ⊤) m)) =
      ((Scheme.Modules.pullback ρ).obj M).exteriorPowerMk (R := Y.sheaf) (.op ⊤)
        (fun j ↦ ρ.pullbackSections M ⊤ (m j)) := by
  have h := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
    (Scheme.Modules.pullbackPushforwardAdjunction ρ) g M (.op ⊤) m
  rw [← Scheme.Modules.pullbackExteriorPowerComparison_eq] at h
  have hrhs : (fun j ↦ ρ.pullbackSections M ⊤ (m j)) =
      fun j ↦ ((Scheme.Modules.pullbackPushforwardAdjunction ρ).unit.app M).val.app (.op ⊤) (m j) :=
    funext fun j ↦ Scheme.Hom.pullbackSections_apply ρ M ⊤ (m j)
  rw [hrhs]
  erw [Scheme.Hom.pullbackSections_apply]
  exact h

end AffineEquiv

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
