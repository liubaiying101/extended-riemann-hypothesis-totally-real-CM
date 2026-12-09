module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingActFun
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.AffineTensorSections
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Isomorphism `ℱ ≅ f_* ω^!` and Trace Morphism `dualizingTrace`

Proves that for a finite morphism `f : X ⟶ P` such that `pushℰ f` is finite locally free
and any quasicoherent `ω : P.Modules`, the canonical comparison `dualizingComparison f ω` is an
isomorphism, and defines the trace morphism `dualizingTrace f ω : f_* ω^! ⟶ ω`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
open MonoidalClosed Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

section ComparisonIso

open Functor.LaxMonoidal Functor.OplaxMonoidal

private def localActBil {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) (U : P.Opens) :
    letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    Γ(X, f ⁻¹ᵁ U) ⊗[Γ(P, U)] Γ(relℱ f ω, U) →ₗ[Γ(P, U)] Γ(relℱ f ω, U) :=
  letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun s ↦ actFun f ω U a s
          map_add' := actFun_add_right f ω U a
          map_smul' := actFun_smul_right f ω U a }
      map_add' := fun a b ↦ LinearMap.ext (actFun_add_left f ω U a b)
      map_smul' := fun r a ↦ LinearMap.ext (actFun_smul_left f ω U r a) }

def extendScalarsSectionsEquiv {X P : Scheme.{0}} (f : X ⟶ P) (M : P.Modules)
    [M.IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    Γ(X, f ⁻¹ᵁ U) ⊗[Γ(P, U)] Γ(M, U) ≃ₗ[Γ(X, f ⁻¹ᵁ U)]
      Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) :=
  letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  (ModuleCat.extendScalarsAlgebraMapIso (R := Γ(P, U)) (S := Γ(X, f ⁻¹ᵁ U))
    (.of Γ(P, U) Γ(M, U))).symm.toLinearEquiv.trans (f.pullbackSectionsEquiv M hU hV)

lemma extendScalarsSectionsEquiv_tmul {X P : Scheme.{0}} (f : X ⟶ P) (M : P.Modules)
    [M.IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (a : Γ(X, f ⁻¹ᵁ U)) (m : Γ(M, U)) :
    letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    extendScalarsSectionsEquiv f M hU hV (a ⊗ₜ[Γ(P, U)] m) = a • f.pullbackSections M U m := by
  let : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  have ha : a ⊗ₜ[Γ(P, U)] m = a • ((1 : Γ(X, f ⁻¹ᵁ U)) ⊗ₜ[Γ(P, U)] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ha, LinearEquiv.map_smul, extendScalarsSectionsEquiv, LinearEquiv.trans_apply,
    ← f.pullbackSectionsEquiv_one_tmul M hU hV m]
  congr 1
  exact congrArg (f.pullbackSectionsEquiv M hU hV)
    (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (.of Γ(P, U) Γ(M, U)) (1 : Γ(X, f ⁻¹ᵁ U)) m)

private lemma extendScalarsSectionsEquiv_symm_pullbackSections {X P : Scheme.{0}} (f : X ⟶ P)
    (M : P.Modules) [M.IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U)) (m : Γ(M, U)) :
    letI : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
    (extendScalarsSectionsEquiv f M hU hV).symm (f.pullbackSections M U m) =
      (1 : Γ(X, f ⁻¹ᵁ U)) ⊗ₜ[Γ(P, U)] m := by
  let : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  rw [extendScalarsSectionsEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    f.pullbackSectionsEquiv_symm_pullbackSections]
  erw [ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]

private def localEvMul {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    [(relℱ f ω).IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    Γ((Scheme.Modules.pullback f).obj (relℱ f ω), f ⁻¹ᵁ U) →+ Γ(relℱ f ω, U) :=
  (localActBil f ω U).toAddMonoidHom.comp
    (extendScalarsSectionsEquiv f (relℱ f ω) hU hV).symm.toAddEquiv.toAddMonoidHom

private lemma localEvMul_pullbackSections {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    [(relℱ f ω).IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U)) (s : Γ(relℱ f ω, U)) :
    localEvMul f ω hU hV (f.pullbackSections (relℱ f ω) U s) = s := by
  let : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  change localActBil f ω U
    ((extendScalarsSectionsEquiv f (relℱ f ω) hU hV).symm (f.pullbackSections (relℱ f ω) U s)) = s
  rw [extendScalarsSectionsEquiv_symm_pullbackSections]
  exact (TensorProduct.lift.tmul (1 : Γ(X, f ⁻¹ᵁ U)) s).trans (actFun_one f ω U s)

private lemma localEvMul_smul_pullbackSections {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    [(relℱ f ω).IsQuasicoherent] {U : P.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U)) (a : Γ(X, f ⁻¹ᵁ U)) (s : Γ(relℱ f ω, U)) :
    localEvMul f ω hU hV (a • f.pullbackSections (relℱ f ω) U s) = actFun f ω U a s := by
  let : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  rw [← extendScalarsSectionsEquiv_tmul f (relℱ f ω) hU hV a s]
  change localActBil f ω U ((extendScalarsSectionsEquiv f (relℱ f ω) hU hV).symm
    (extendScalarsSectionsEquiv f (relℱ f ω) hU hV _)) = _
  rw [LinearEquiv.symm_apply_apply]
  exact TensorProduct.lift.tmul a s

lemma bijective_dualizingComparison_app_of_isAffineOpen {X P : Scheme.{0}} (f : X ⟶ P)
    (ω : P.Modules) [IsFinite f] [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation]
    [ω.IsQuasicoherent] (U : P.Opens) (hU : IsAffineOpen U) :
    Function.Bijective ((dualizingComparison f ω).app U) := by
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := hU.preimage f
  let : Algebra Γ(P, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : (relℱ f ω).IsQuasicoherent := isQuasicoherent_relℱ f ω
  let eF := extendScalarsSectionsEquiv f (relℱ f ω) hU hV
  let eE := extendScalarsSectionsEquiv f (pushℰ f) hU hV
  let eCok := sectionsCokernelEquiv (act₁ f ω - act₂ f ω) hV
  let evMul := localEvMul f ω hU hV
  have hev_kill_tmul (a b : Γ(X, f ⁻¹ᵁ U)) (x : Γ(pushℰ f, U)) (s : Γ(relℱ f ω, U)) :
      evMul ((act₁ f ω - act₂ f ω).app (f ⁻¹ᵁ U) (μSec (f ⁻¹ᵁ U)
        ((Scheme.Modules.pullback f).obj (pushℰ f)) ((Scheme.Modules.pullback f).obj (relℱ f ω))
        (eE (a ⊗ₜ[Γ(P, U)] x) ⊗ₜ[Γ(X, f ⁻¹ᵁ U)] eF (b ⊗ₜ[Γ(P, U)] s)))) = 0 := by
    rw [extendScalarsSectionsEquiv_tmul, extendScalarsSectionsEquiv_tmul]
    have htmul :
        ((a • f.pullbackSections (pushℰ f) U x) ⊗ₜ[Γ(X, f ⁻¹ᵁ U)]
          (b • f.pullbackSections (relℱ f ω) U s)) =
        (a * b) • (f.pullbackSections (pushℰ f) U x ⊗ₜ[Γ(X, f ⁻¹ᵁ U)]
          f.pullbackSections (relℱ f ω) U s) := by
      have hL := ((TensorProduct.mk Γ(X, f ⁻¹ᵁ U) Γ((Scheme.Modules.pullback f).obj (pushℰ f), f ⁻¹ᵁ U)
        Γ((Scheme.Modules.pullback f).obj (relℱ f ω), f ⁻¹ᵁ U)).flip
        (b • f.pullbackSections (relℱ f ω) U s)).map_smul a (f.pullbackSections (pushℰ f) U x)
      have hR := (TensorProduct.mk Γ(X, f ⁻¹ᵁ U) Γ((Scheme.Modules.pullback f).obj (pushℰ f), f ⁻¹ᵁ U)
        Γ((Scheme.Modules.pullback f).obj (relℱ f ω), f ⁻¹ᵁ U)
        (f.pullbackSections (pushℰ f) U x)).map_smul b (f.pullbackSections (relℱ f ω) U s)
      exact hL.trans ((congrArg (a • ·) hR).trans (smul_smul a b _))
    rw [htmul, (μSec (f ⁻¹ᵁ U) _ _).map_smul, Hom.app_smul, mul_comm a b]
    let xS : Γ(X, f ⁻¹ᵁ U) := f.pushforwardStructureAlgebraSectionsRingEquiv U x
    have hx' : toPushℰ f U xS = x :=
      (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm_apply_apply x
    rw [← hx', act_sub_pullbackSections, smul_sub, smul_smul, _root_.map_sub,
      localEvMul_smul_pullbackSections, localEvMul_smul_pullbackSections, actFun_mul, sub_eq_zero]
  have hev_kill (z : Γ((Scheme.Modules.pullback f).obj (pushℰ f) ⊗
      (Scheme.Modules.pullback f).obj (relℱ f ω), f ⁻¹ᵁ U)) :
      evMul ((act₁ f ω - act₂ f ω).app (f ⁻¹ᵁ U) z) = 0 := by
    obtain ⟨w, rfl⟩ := surjective_μ_sectionsFunctor_of_isAffineOpen
      ((Scheme.Modules.pullback f).obj (pushℰ f))
      ((Scheme.Modules.pullback f).obj (relℱ f ω)) (f ⁻¹ᵁ U) hV z
    let φ := (((act₁ f ω - act₂ f ω).app (f ⁻¹ᵁ U)).hom).comp
      (μ (sectionsFunctor (f ⁻¹ᵁ U)) ((Scheme.Modules.pullback f).obj (pushℰ f))
        ((Scheme.Modules.pullback f).obj (relℱ f ω))).hom.toAddMonoidHom
    have hev_add (u v : Γ((Scheme.Modules.pullback f).obj (relℱ f ω), f ⁻¹ᵁ U)) :
        evMul (u + v) = evMul u + evMul v := evMul.map_add u v
    change evMul (φ w) = 0
    induction w using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [φ.map_add, hev_add, hx, hy, add_zero]
    | tmul p q =>
      obtain ⟨wp, rfl⟩ := eE.surjective p
      obtain ⟨wq, rfl⟩ := eF.surjective q
      induction wp using TensorProduct.inductionOn with
      | add x₁ x₂ hx₁ hx₂ =>
        rw [LinearEquiv.map_add]
        erw [TensorProduct.add_tmul]
        rw [φ.map_add, hev_add, hx₁, hx₂, add_zero]
      | tmul a x =>
        induction wq using TensorProduct.inductionOn with
        | add y₁ y₂ hy₁ hy₂ =>
          rw [LinearEquiv.map_add]
          erw [TensorProduct.tmul_add]
          rw [φ.map_add, hev_add, hy₁, hy₂, add_zero]
        | tmul b s => exact hev_kill_tmul a b x s
  have hcomp_app (s : Γ(relℱ f ω, U)) :
      eCok ((dualizingComparison f ω).app U s) =
        Submodule.Quotient.mk (f.pullbackSections (relℱ f ω) U s) := by
    rw [dualizingComparison]
    erw [pullbackPushforwardAdjunction_homEquiv_app_apply f
      (Limits.cokernel.π (act₁ f ω - act₂ f ω)) U s, sectionsCokernelEquiv_π_app]
    rfl
  refine ⟨fun s₁ s₂ h ↦ ?_, fun y ↦ ?_⟩
  · have hq := congrArg eCok h
    rw [hcomp_app, hcomp_app] at hq
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp hq
    have hk := hev_kill z
    have hhz : (act₁ f ω - act₂ f ω).app (f ⁻¹ᵁ U) z =
        f.pullbackSections (relℱ f ω) U s₁ - f.pullbackSections (relℱ f ω) U s₂ := hz
    rw [hhz, _root_.map_sub, localEvMul_pullbackSections, localEvMul_pullbackSections,
      sub_eq_zero] at hk
    exact hk
  · obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (eCok y)
    have hmem_pb : ∀ w : Γ(X, f ⁻¹ᵁ U) ⊗[Γ(P, U)] Γ(relℱ f ω, U),
        (eF w : (sectionsFunctor (f ⁻¹ᵁ U)).obj ((Scheme.Modules.pullback f).obj (relℱ f ω))) -
          (f.pullbackSections (relℱ f ω) U (evMul (eF w)) :
            (sectionsFunctor (f ⁻¹ᵁ U)).obj ((Scheme.Modules.pullback f).obj (relℱ f ω))) ∈
          LinearMap.range ((sectionsFunctor (f ⁻¹ᵁ U)).map (act₁ f ω - act₂ f ω)).hom := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ =>
        rw [LinearEquiv.map_add, _root_.map_add, _root_.map_add, ← sub_add_sub_comm]
        change ((eF w₁ : (sectionsFunctor (f ⁻¹ᵁ U)).obj _) -
            (f.pullbackSections (relℱ f ω) U (evMul (eF w₁)) : (sectionsFunctor (f ⁻¹ᵁ U)).obj _)) +
            ((eF w₂ : (sectionsFunctor (f ⁻¹ᵁ U)).obj _) -
              (f.pullbackSections (relℱ f ω) U (evMul (eF w₂)) : (sectionsFunctor (f ⁻¹ᵁ U)).obj _)) ∈
          LinearMap.range ((sectionsFunctor (f ⁻¹ᵁ U)).map (act₁ f ω - act₂ f ω)).hom
        exact Submodule.add_mem _ hw₁ hw₂
      | tmul a s =>
        rw [extendScalarsSectionsEquiv_tmul, localEvMul_smul_pullbackSections]
        refine ⟨-μSec (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj (pushℰ f))
          ((Scheme.Modules.pullback f).obj (relℱ f ω))
          (f.pullbackSections (pushℰ f) U (toPushℰ f U a) ⊗ₜ[Γ(X, f ⁻¹ᵁ U)]
            f.pullbackSections (relℱ f ω) U s), ?_⟩
        rw [sectionsFunctor_map_hom_apply, _root_.map_neg, act_sub_pullbackSections, neg_sub]
    obtain ⟨w, hw⟩ := eF.surjective q
    have hmem : (q : (sectionsFunctor (f ⁻¹ᵁ U)).obj _) -
          (f.pullbackSections (relℱ f ω) U (evMul q) : (sectionsFunctor (f ⁻¹ᵁ U)).obj _) ∈
        LinearMap.range ((sectionsFunctor (f ⁻¹ᵁ U)).map (act₁ f ω - act₂ f ω)).hom := by
      rw [← hw]; exact hmem_pb w
    have hq_eq : (Submodule.Quotient.mk (q : (sectionsFunctor (f ⁻¹ᵁ U)).obj _)) =
        Submodule.Quotient.mk (f.pullbackSections (relℱ f ω) U (evMul q) :
          (sectionsFunctor (f ⁻¹ᵁ U)).obj _) :=
      (Submodule.Quotient.eq _).mpr hmem
    refine ⟨evMul q, eCok.injective ?_⟩
    exact (hcomp_app (evMul q)).trans (hq_eq.symm.trans hq)

lemma isIso_dualizingComparison {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) [IsFinite f]
    [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation] [ω.IsQuasicoherent] :
    IsIso (dualizingComparison f ω) :=
  isIso_of_bijective_app_of_isAffineOpen (dualizingComparison f ω)
    (bijective_dualizingComparison_app_of_isAffineOpen f ω)

def dualizingTrace {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) [IsFinite f]
    [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation] [ω.IsQuasicoherent] :
    (pushforward f).obj (dualizingSheaf f ω) ⟶ ω :=
  @Iso.inv _ _ _ _ (@asIso _ _ _ _ (dualizingComparison f ω) (isIso_dualizingComparison f ω)) ≫
    trℱ f ω

lemma dualizingComparison_app_actFun {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    (U : P.Opens) (a : Γ(X, f ⁻¹ᵁ U)) (s : Γ(relℱ f ω, U)) :
    let y : Γ(dualizingSheaf f ω, f ⁻¹ᵁ U) := (dualizingComparison f ω).app U s
    (dualizingComparison f ω).app U (actFun f ω U a s) = a • y := by
  intro y
  have h1 : (dualizingComparison f ω).app U (actFun f ω U a s) =
      (Limits.cokernel.π (act₁ f ω - act₂ f ω)).app (f ⁻¹ᵁ U)
        (f.pullbackSections (relℱ f ω) U (actFun f ω U a s)) :=
    pullbackPushforwardAdjunction_homEquiv_app_apply f
      (Limits.cokernel.π (act₁ f ω - act₂ f ω)) U (actFun f ω U a s)
  have h2 : y = (Limits.cokernel.π (act₁ f ω - act₂ f ω)).app (f ⁻¹ᵁ U)
      (f.pullbackSections (relℱ f ω) U s) :=
    pullbackPushforwardAdjunction_homEquiv_app_apply f
      (Limits.cokernel.π (act₁ f ω - act₂ f ω)) U s
  rw [h1, h2]
  exact cokernel_π_pullbackSections_actFun f ω U a s

lemma dualizingComparison_comp_dualizingTrace {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    [IsFinite f] [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation] [ω.IsQuasicoherent] :
    dualizingComparison f ω ≫ dualizingTrace f ω = trℱ f ω := by
  have := isIso_dualizingComparison f ω
  simp [dualizingTrace]

end ComparisonIso

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
