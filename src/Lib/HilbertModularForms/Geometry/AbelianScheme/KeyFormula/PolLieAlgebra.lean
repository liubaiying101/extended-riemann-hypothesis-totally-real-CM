module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianHodgeOmega
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Dualizable

/-!
# Lie Algebra of an Abelian Scheme and Arbitrary Base Change

Defines `lieAlg R A := Module.Dual R (abelianHodgeOmega R A)` for an abelian scheme
`A : AbelianScheme (Spec (.of R))`, proves `finite_projective_lieAlg` (finite projective of
constant rank `g`), and establishes canonical base-change isomorphisms
`abelianHodgeOmegaBaseChangeEquiv` and `lieAlgBaseChangeEquiv` for arbitrary ring maps `R → R'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

open Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- The Lie algebra `Lie(A/R) = Hom_R(ω_{A/R}, R)` of an abelian scheme `A` over `Spec (.of R)`. -/
abbrev lieAlg (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) : Type u :=
  Module.Dual R (abelianHodgeOmega R A)

/-- Builds an `R'`-linear map `(R' ⊗[R] N) →ₗ[R'] P` from an `R`-bilinear map
`f : R' →ₗ[R] N →ₗ[R] P` satisfying `f (s' * r') n = s' • f r' n`. -/
def liftBaseChangeLinear {R R' N P : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [Module R' P]
    [IsScalarTower R R' P] (f : R' →ₗ[R] N →ₗ[R] P)
    (hsmul : ∀ (s' r' : R') (n : N), f (s' * r') n = s' • f r' n) :
    (R' ⊗[R] N) →ₗ[R'] P where
  toFun := TensorProduct.lift f
  map_add' := map_add _
  map_smul' s' t := by
    induction t using TensorProduct.inductionOn with
    | tmul r' n =>
      rw [TensorProduct.smul_tmul', RingHom.id_apply]
      change TensorProduct.lift f ((s' * r') ⊗ₜ[R] n) = s' • TensorProduct.lift f (r' ⊗ₜ[R] n)
      simp only [TensorProduct.lift.tmul]
      exact hsmul s' r' n
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, RingHom.id_apply]

@[simp]
lemma liftBaseChangeLinear_tmul {R R' N P : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] [Module R' P]
    [IsScalarTower R R' P] (f : R' →ₗ[R] N →ₗ[R] P)
    (hsmul : ∀ (s' r' : R') (n : N), f (s' * r') n = s' • f r' n) (r' : R') (n : N) :
    liftBaseChangeLinear f hsmul (r' ⊗ₜ[R] n) = f r' n :=
  TensorProduct.lift.tmul r' n

/-- Scales the codomain of an `R`-linear map `M →ₗ[R] R'` by an element `s' : R'`. -/
def scaleTargetMap {R R' M : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [AddCommGroup M] [Module R M] (f : M →ₗ[R] R') (s' : R') : M →ₗ[R] R' where
  toFun m := s' * f m
  map_add' m₁ m₂ := by simp [mul_add]
  map_smul' c m := by simp only [LinearMap.map_smul, RingHom.id_apply, Algebra.smul_def]; ring

/-- Lifts `f : M →ₗ[R] R'` to an `R'`-linear functional on `R' ⊗[R] M`. -/
def liftTargetLinear {R R' M : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    [AddCommGroup M] [Module R M] (f : M →ₗ[R] R') : Module.Dual R' (R' ⊗[R] M) :=
  liftBaseChangeLinear
    { toFun := fun s' ↦ scaleTargetMap f s'
      map_add' := fun s₁ s₂ ↦ LinearMap.ext fun m ↦ by simp [scaleTargetMap, add_mul]
      map_smul' := fun c s' ↦ LinearMap.ext fun m ↦ by
        simp only [scaleTargetMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Algebra.smul_def, RingHom.id_apply]
        ring }
    (fun a s' m ↦ by simp [scaleTargetMap, smul_eq_mul, mul_assoc])

/-- The canonical `R'`-linear map `R' ⊗[R] Module.Dual R M →ₗ[R'] Module.Dual R' (R' ⊗[R] M)`. -/
def dualBaseChangeToFun (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (M : Type u) [AddCommGroup M] [Module R M] :
    (R' ⊗[R] Module.Dual R M) →ₗ[R'] Module.Dual R' (R' ⊗[R] M) :=
  liftBaseChangeLinear
    { toFun := fun r' ↦
        { toFun := fun φ ↦ liftTargetLinear (scaleTargetMap (Algebra.linearMap R R' ∘ₗ φ) r')
          map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun t ↦ by
            induction t using TensorProduct.inductionOn with
            | tmul s' m => simp [liftTargetLinear, scaleTargetMap, mul_add]
            | add x y hx hy =>
              simp only [map_add, LinearMap.add_apply] at hx hy ⊢
              rw [hx, hy]
          map_smul' := fun c φ ↦ LinearMap.ext fun t ↦ by
            induction t using TensorProduct.inductionOn with
            | tmul s' m =>
              simp only [liftTargetLinear, scaleTargetMap, liftBaseChangeLinear_tmul,
                LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
                Algebra.linearMap_apply, LinearMap.smul_apply, smul_eq_mul, map_mul,
                Algebra.smul_def, RingHom.id_apply]
              ring
            | add x y hx hy =>
              simp only [map_add, LinearMap.smul_apply] at hx hy ⊢
              rw [hx, hy] }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s' m => simp [liftTargetLinear, scaleTargetMap, add_mul, mul_add]
        | add x y hx hy =>
          simp only [LinearMap.add_apply, map_add] at hx hy ⊢
          rw [hx, hy]
      map_smul' := fun c r' ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s' m =>
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, liftTargetLinear,
            scaleTargetMap, liftBaseChangeLinear_tmul, LinearMap.coe_comp, Function.comp_apply,
            Algebra.linearMap_apply, Algebra.smul_def, RingHom.id_apply]
          ring
        | add x y hx hy =>
          simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.smul_apply] at hx hy ⊢
          rw [hx, hy] }
    (fun a r' φ ↦ LinearMap.ext fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul s' m =>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, liftTargetLinear, scaleTargetMap,
          liftBaseChangeLinear_tmul, LinearMap.coe_comp, Function.comp_apply,
          Algebra.linearMap_apply, LinearMap.smul_apply, smul_eq_mul]
        ring
      | add x y hx hy =>
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.smul_apply] at hx hy ⊢
        rw [hx, hy])

/-- Canonical base change of `Module.Dual R M` for a finite projective `R`-module `M`. -/
def dualBaseChangeEquiv (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    (R' ⊗[R] Module.Dual R M) ≃ₗ[R'] Module.Dual R' (R' ⊗[R] M) := by
  let eComm : (R' ⊗[R] Module.Dual R M) ≃ₗ[R] (Module.Dual R M ⊗[R] R') :=
    TensorProduct.comm R R' (Module.Dual R M)
  let eDual : (Module.Dual R M ⊗[R] R') ≃ₗ[R] (M →ₗ[R] R') :=
    LinearEquiv.ofBijective (dualTensorHom R M R') dualTensorHom_bijective
  let eLift : (M →ₗ[R] R') ≃ₗ[R] Module.Dual R' (R' ⊗[R] M) :=
    { toFun := liftTargetLinear
      invFun := fun g ↦
        { toFun := fun m ↦ g ((1 : R') ⊗ₜ[R] m)
          map_add' := fun m₁ m₂ ↦ by rw [TensorProduct.tmul_add, map_add]
          map_smul' := fun c m ↦ by
            rw [RingHom.id_apply]
            calc g ((1 : R') ⊗ₜ[R] (c • m))
                = g (c • ((1 : R') ⊗ₜ[R] m)) := by rw [TensorProduct.tmul_smul]
              _ = g ((algebraMap R R' c) • ((1 : R') ⊗ₜ[R] m)) := by
                  rw [IsScalarTower.algebraMap_smul]
              _ = (algebraMap R R' c) • g ((1 : R') ⊗ₜ[R] m) := g.map_smul _ _
              _ = c • g ((1 : R') ⊗ₜ[R] m) := IsScalarTower.algebraMap_smul _ _ _ }
      left_inv := fun f ↦ LinearMap.ext fun m ↦ by simp [liftTargetLinear, scaleTargetMap]
      right_inv := fun g ↦ LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s' m =>
          change s' * g ((1 : R') ⊗ₜ[R] m) = g (s' ⊗ₜ[R] m)
          rw [← smul_eq_mul, ← g.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        | add x y hx hy =>
          simp only [map_add] at hx hy ⊢
          rw [hx, hy]
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s' m => simp [liftTargetLinear, scaleTargetMap, mul_add]
        | add x y hx hy =>
          simp only [map_add, LinearMap.add_apply] at hx hy ⊢
          rw [hx, hy]
      map_smul' := fun c f ↦ LinearMap.ext fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s' m =>
          simp only [liftTargetLinear, scaleTargetMap, liftBaseChangeLinear_tmul,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Algebra.smul_def,
            RingHom.id_apply]
          ring
        | add x y hx hy =>
          simp only [map_add, LinearMap.smul_apply] at hx hy ⊢
          rw [hx, hy] }
  have hfun : (dualBaseChangeToFun R R' M : _ → _) = eComm.trans (eDual.trans eLift) := by
    funext x
    apply LinearMap.ext
    intro t
    induction x using TensorProduct.inductionOn with
    | tmul r' φ =>
      induction t using TensorProduct.inductionOn with
      | tmul s' m =>
        dsimp [eComm, eDual, eLift]
        simp only [dualBaseChangeToFun, liftBaseChangeLinear_tmul, LinearMap.coe_mk, AddHom.coe_mk,
          liftTargetLinear, scaleTargetMap, LinearMap.coe_comp, Function.comp_apply,
          Algebra.linearMap_apply, dualTensorHom_apply, Algebra.smul_def]
        ring
      | add y z hy hz =>
        simp only [map_add] at hy hz ⊢
        rw [hy, hz]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply] at hx hy ⊢
      rw [hx, hy]
  refine LinearEquiv.ofBijective (dualBaseChangeToFun R R' M) ?_
  rw [hfun]
  exact (eComm.trans (eDual.trans eLift)).bijective

@[simp]
lemma dualBaseChangeEquiv_tmul_tmul (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (r' s' : R') (φ : Module.Dual R M) (m : M) :
    dualBaseChangeEquiv R R' M (r' ⊗ₜ[R] φ) (s' ⊗ₜ[R] m) =
      (r' * s') * algebraMap R R' (φ m) := by
  dsimp [dualBaseChangeEquiv]
  simp only [dualBaseChangeToFun, liftBaseChangeLinear_tmul, LinearMap.coe_mk, AddHom.coe_mk,
    liftTargetLinear, scaleTargetMap, LinearMap.coe_comp, Function.comp_apply,
    Algebra.linearMap_apply]
  ring

/-- Canonical isomorphism `f^* ω_{A/R} ≅ ω_{A_{R'}/R'}` for any ring map `R → R'`. -/
def abelianHodgeSheafBaseChangeIso (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) :
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    (Scheme.Modules.pullback f).obj (abelianHodgeSheaf R A) ≅
      abelianHodgeSheaf R' (A.baseChange f) :=
  let φ : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom (algebraMap R R')
  let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map φ
  let A' := A.baseChange f
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  letI : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
  let gpb : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
  have hcomp : A'.zeroSection ≫ gpb = f ≫ A.zeroSection := by
    rw [A.zeroSection_baseChange f]
    exact pullback.lift_fst _ _ _
  have H_A : IsPullback gpb (A'.toScheme ↘ Spec (.of R')) (A.toScheme ↘ Spec (.of R)) f :=
    IsPullback.of_hasPullback A.toOver.hom f
  (Scheme.Modules.pullbackComp f A.zeroSection).app _ ≪≫
    (Scheme.Modules.pullbackCongr hcomp.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp A'.zeroSection gpb).app _).symm ≪≫
    (Scheme.Modules.pullback A'.zeroSection).mapIso (relativeDifferentialsBaseChangeIso H_A)

/-- Identification of `abelianHodgeOmega R A` with `moduleSpecΓFunctor.obj (abelianHodgeSheaf R A)`. -/
def abelianHodgeModuleSpecΓEquiv (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) :
    abelianHodgeOmega R A ≃ₗ[R] moduleSpecΓFunctor.obj (abelianHodgeSheaf R A) where
  toFun x := (x : Γ(abelianHodgeSheaf R A, ⊤))
  invFun x := (x : abelianHodgeOmega R A)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    let : Algebra R Γ(Spec (.of R), ⊤) :=
      ((Spec (.of R)).baseRingToStructurePresheaf R).app (.op ⊤) |>.hom.toAlgebra
    have hid : ((Spec (.of R)) ↘ Spec (.of R)) = 𝟙 _ := by
      change Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 _; simp
    let y : Γ(abelianHodgeSheaf R A, ⊤) := x
    have h1 : (r • x : Γ(abelianHodgeSheaf R A, ⊤)) =
        Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r • y :=
      Scheme.Modules.base_smul_globalSections R (Spec (.of R)) (abelianHodgeSheaf R A) r y
    have h2 : Scheme.Modules.baseRingToGlobalSections R (Spec (.of R)) r =
        (Scheme.ΓSpecIso (.of R)).inv r := by
      rw [Scheme.Modules.baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    rw [RingHom.id_apply]
    erw [h1, h2]
    rfl

/-- Canonical base change `R' ⊗[R] ω_{A/R} ≃ₗ[R'] ω_{A_{R'}/R'}` for any ring map `R → R'`. -/
def abelianHodgeOmegaBaseChangeEquiv (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) :
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    (R' ⊗[R] abelianHodgeOmega R A) ≃ₗ[R'] abelianHodgeOmega R' (A.baseChange f) := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of R' := CommRingCat.ofHom (algebraMap R R')
  let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map φ
  let A' := A.baseChange f
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  letI : A'.toScheme.Over (Spec (.of R')) := ⟨A'.toOver.hom⟩
  haveI : (A.toScheme.relativeDifferentials R).IsQuasicoherent := inferInstance
  haveI : (abelianHodgeSheaf R A).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pullback A.zeroSection _
  let e1 := (abelianHodgeModuleSpecΓEquiv R A).baseChange R R' _ _
  let e2 := (ModuleCat.extendScalarsAlgebraMapIso
      (moduleSpecΓFunctor.obj (abelianHodgeSheaf R A))).symm.toLinearEquiv ≪≫ₗ
    (CommRingCat.Hom.moduleSpecΓPullbackIso φ (abelianHodgeSheaf R A)).toLinearEquiv
  let e3 := (moduleSpecΓFunctor.mapIso (abelianHodgeSheafBaseChangeIso R R' A)).toLinearEquiv
  exact e1 ≪≫ₗ e2 ≪≫ₗ e3 ≪≫ₗ (abelianHodgeModuleSpecΓEquiv R' A').symm

/-- Canonical base change `R' ⊗[R] Lie(A/R) ≃ₗ[R'] Lie(A_{R'}/R')` when `A` is smooth of
relative dimension `g`. -/
def lieAlgBaseChangeEquiv (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let f : Spec (.of R') ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R'))
    (R' ⊗[R] lieAlg R A) ≃ₗ[R'] lieAlg R' (A.baseChange f) :=
  have ⟨hFin, hProj, _⟩ := finite_projective_abelianHodgeOmega R A g
  let _ : Module.Finite R (abelianHodgeOmega R A) := hFin
  let _ : Module.Projective R (abelianHodgeOmega R A) := hProj
  (dualBaseChangeEquiv R R' (abelianHodgeOmega R A)).trans
    (LinearEquiv.dualMap (abelianHodgeOmegaBaseChangeEquiv R R' A).symm)

theorem finite_projective_lieAlg (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    Module.Finite R (lieAlg R A) ∧
      Module.Projective R (lieAlg R A) ∧
      ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (lieAlg R A) p = g := by
  obtain ⟨hFin, hProj, hRank⟩ := finite_projective_abelianHodgeOmega R A g
  have : Module.Finite R (abelianHodgeOmega R A) := hFin
  have : Module.Projective R (abelianHodgeOmega R A) := hProj
  obtain ⟨hFinDual, hProjDual⟩ :=
    @ModuleCat.finite_projective_of_hasLeftDual R _ (ModuleCat.of R (lieAlg R A))
      { leftDual := ModuleCat.of R (abelianHodgeOmega R A)
        exact := ModuleCat.exactPairingDual (ModuleCat.of R (abelianHodgeOmega R A)) }
  refine ⟨hFinDual, hProjDual, fun p ↦ ?_⟩
  let K := p.asIdeal.ResidueField
  have h1 : Module.finrank K (K ⊗[R] lieAlg R A) =
      Module.finrank K (Module.Dual K (K ⊗[R] abelianHodgeOmega R A)) :=
    ((dualBaseChangeEquiv R K (abelianHodgeOmega R A)).trans
      (LinearEquiv.dualMap (LinearEquiv.refl K _))).finrank_eq
  have : Module.Finite K (K ⊗[R] abelianHodgeOmega R A) := inferInstance
  have h2 : Module.finrank K (Module.Dual K (K ⊗[R] abelianHodgeOmega R A)) =
      Module.finrank K (K ⊗[R] abelianHodgeOmega R A) :=
    Subspace.dual_finrank_eq
  rw [Module.rankAtStalk_eq, h1, h2, ← Module.rankAtStalk_eq, hRank p]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
