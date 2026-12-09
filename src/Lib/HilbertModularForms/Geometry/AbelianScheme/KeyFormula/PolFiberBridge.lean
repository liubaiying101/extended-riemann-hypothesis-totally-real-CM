module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExact
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberInjective
public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeEv
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodge
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgePairing
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageAux
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Global Polarization–Hodge Determinant Bridge

Constructs the affine-open `Γ(S, U)`-linear isomorphisms
`Γ(⋀^g R¹ π_* 𝒪_A, U) ≃ₗ[Γ(S, U)] Γ((globalHodgeLine S A g).dual.obj, U)`, verifies restriction
compatibility on affine inclusions `V ≤ U`, glues to a global isomorphism
`⋀^g R¹ π_* 𝒪_A ≅ (globalHodgeLine S A g).dual.obj`, and exports
`nonempty_det_firstDirectImageUnit_iso_globalHodgeLine_dual`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section LocalEquiv

private def affineBridgeEquivAux {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M)
    (Ua : S.affineOpens) :
    Γ(sheafExt (firstDirectImageUnit A g).obj g, Ua.1) ≃ₗ[Γ(S, Ua.1)]
      Γ((globalHodgeLine S A g).dual.obj, Ua.1) :=
  let R := Γ(S, Ua.1)
  let A_U := A.baseChange Ua.2.fromSpec
  let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
  let _ : SmoothOfRelativeDimension g A_U.toOver.hom := smooth_baseChange A g Ua.2.fromSpec
  let _ : Module R (Cohomology (SheafOfModules.unit A_U.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule R A_U.toScheme _ 1
  have _ : (firstDirectImageUnit A g).obj.IsQuasicoherent := inferInstance
  have ⟨hFin, hProj, hRk⟩ := finite_projective_abelianHodgeOmega R A_U g
  let _ := hFin; let _ := hProj
  have hUa : IsAffineOpen Ua.1 := Ua.2
  (extToSectionsEquiv (firstDirectImageUnit A g).obj g hUa).symm.trans
    (((affineH1Equiv A Ua).exteriorPower g).trans
      (((affinePolLieEquiv (g := g) A M hpol Ua).exteriorPower g).trans
        ((detDualEquiv R (abelianHodgeOmega R A_U) g hRk).trans
          ((affineHodgeExtEquiv A g Ua).dualMap.trans
            (evSecEquiv (globalHodgeLine S A g) Ua).symm))))

private def affineBridgeEquiv {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M)
    (U : S.Opens) (hU : IsAffineOpen U) :
    Γ(sheafExt (firstDirectImageUnit A g).obj g, U) ≃ₗ[Γ(S, U)]
      Γ((globalHodgeLine S A g).dual.obj, U) :=
  affineBridgeEquivAux A M hpol ⟨U, hU⟩

private lemma affineBridgeEquivAux_apply_ιMulti {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M)
    (Ua : S.affineOpens)
    (hFin : Module.Finite Γ(S, Ua.1) (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)))
    (hProj : Module.Projective Γ(S, Ua.1) (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)))
    (hRk : ∀ p : PrimeSpectrum Γ(S, Ua.1),
      Module.rankAtStalk (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) p = g)
    (m : Fin g → Γ((firstDirectImageUnit A g).obj, Ua.1)) :
    affineBridgeEquivAux A M hpol Ua
        (extToSections (firstDirectImageUnit A g).obj g Ua.1
          (exteriorPower.ιMulti Γ(S, Ua.1) g m)) =
      (evSecEquiv (globalHodgeLine S A g) Ua).symm
        ((affineHodgeExtEquiv A g Ua).dualMap
          (@detDualEquiv Γ(S, Ua.1)
            (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) _ _ _ hFin hProj g hRk
            (exteriorPower.ιMulti Γ(S, Ua.1) g
              (fun i ↦ affinePolLieEquiv (g := g) A M hpol Ua (affineH1Equiv A Ua (m i)))))) := by
  let _ : (A.baseChange Ua.2.fromSpec).toScheme.Over (Spec (.of Γ(S, Ua.1))) :=
    ⟨(A.baseChange Ua.2.fromSpec).toOver.hom⟩
  let _ : Module Γ(S, Ua.1)
      (Cohomology (SheafOfModules.unit (A.baseChange Ua.2.fromSpec).toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec).toScheme _ 1
  have _ : (firstDirectImageUnit A g).obj.IsQuasicoherent := inferInstance
  have _ : SmoothOfRelativeDimension g (A.baseChange Ua.2.fromSpec).toOver.hom :=
    smooth_baseChange A g Ua.2.fromSpec
  have h1 : (extToSectionsEquiv (firstDirectImageUnit A g).obj g Ua.2).symm
        (extToSections (firstDirectImageUnit A g).obj g Ua.1
          (exteriorPower.ιMulti Γ(S, Ua.1) g m)) =
      exteriorPower.ιMulti Γ(S, Ua.1) g m :=
    LinearEquiv.symm_apply_apply
      (extToSectionsEquiv (firstDirectImageUnit A g).obj g Ua.2)
      (exteriorPower.ιMulti Γ(S, Ua.1) g m)
  have h2 := LinearEquiv.exteriorPower_apply_ιMulti (affineH1Equiv A Ua) g m
  have h3 := LinearEquiv.exteriorPower_apply_ιMulti
    (affinePolLieEquiv (g := g) A M hpol Ua) g (fun i ↦ affineH1Equiv A Ua (m i))
  have heq : ∀ (F₁ F₂ : Module.Finite Γ(S, Ua.1)
          (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)))
        (P₁ P₂ : Module.Projective Γ(S, Ua.1)
          (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)))
        (r₁ r₂ : ∀ p : PrimeSpectrum Γ(S, Ua.1),
          Module.rankAtStalk (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) p = g)
        (x : ↥(⋀[Γ(S, Ua.1)]^g (Module.Dual Γ(S, Ua.1)
          (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec))))),
        (@detDualEquiv Γ(S, Ua.1) (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec))
          _ _ _ F₁ P₁ g r₁ x) =
        (@detDualEquiv Γ(S, Ua.1) (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec))
          _ _ _ F₂ P₂ g r₂ x) := by
    intro F₁ F₂ P₁ P₂ r₁ r₂ x
    cases Subsingleton.elim F₁ F₂; cases Subsingleton.elim P₁ P₂; rfl
  have hcomp := (congrArg ((affinePolLieEquiv (g := g) A M hpol Ua).exteriorPower g)
      ((congrArg ((affineH1Equiv A Ua).exteriorPower g) h1).trans h2)).trans h3
  dsimp only [affineBridgeEquivAux]
  refine congrArg (fun z ↦ (evSecEquiv (globalHodgeLine S A g) Ua).symm
      ((affineHodgeExtEquiv A g Ua).dualMap z)) ?_
  refine Eq.trans (congrArg _ hcomp) ?_
  exact heq _ hFin _ hProj _ hRk _

private lemma affineBridgeEquivAux_res_ιMulti {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsReduced S] (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M)
    (Va Ua : S.affineOpens) (hVU : Va.1 ≤ Ua.1)
    (m : Fin g → Γ((firstDirectImageUnit A g).obj, Ua.1)) :
    (globalHodgeLine S A g).dual.obj.presheaf.map (homOfLE hVU).op
        (affineBridgeEquivAux A M hpol Ua
          (extToSections (firstDirectImageUnit A g).obj g Ua.1
            (exteriorPower.ιMulti Γ(S, Ua.1) g m))) =
      affineBridgeEquivAux A M hpol Va
        ((sheafExt (firstDirectImageUnit A g).obj g).presheaf.map (homOfLE hVU).op
          (extToSections (firstDirectImageUnit A g).obj g Ua.1
            (exteriorPower.ιMulti Γ(S, Ua.1) g m))) := by
  let instAlg : Algebra Γ(S, Ua.1) Γ(S, Va.1) := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  have _ : SmoothOfRelativeDimension g (A.baseChange Ua.2.fromSpec).toOver.hom :=
    smooth_baseChange A g Ua.2.fromSpec
  have _ : SmoothOfRelativeDimension g (A.baseChange Va.2.fromSpec).toOver.hom :=
    smooth_baseChange A g Va.2.fromSpec
  have _ : (firstDirectImageUnit A g).obj.IsQuasicoherent := inferInstance
  have ⟨hFinU, hProjU, hRkU⟩ :=
    finite_projective_abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec) g
  have ⟨hFinV, hProjV, hRkV⟩ :=
    finite_projective_abelianHodgeOmega Γ(S, Va.1) (A.baseChange Va.2.fromSpec) g
  let _ := hFinU; let _ := hProjU; let _ := hFinV; let _ := hProjV
  let v : Fin g → lieAlg Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec) :=
    fun i ↦ affinePolLieEquiv (g := g) A M hpol Ua (affineH1Equiv A Ua (m i))
  have hRHS_eq : affineBridgeEquivAux A M hpol Va
        ((sheafExt (firstDirectImageUnit A g).obj g).presheaf.map (homOfLE hVU).op
          (extToSections (firstDirectImageUnit A g).obj g Ua.1
            (exteriorPower.ιMulti Γ(S, Ua.1) g m))) =
      (evSecEquiv (globalHodgeLine S A g) Va).symm
        ((affineHodgeExtEquiv A g Va).dualMap
          (detDualEquiv Γ(S, Va.1)
            (abelianHodgeOmega Γ(S, Va.1) (A.baseChange Va.2.fromSpec)) g hRkV
            (exteriorPower.ιMulti Γ(S, Va.1) g
              (fun i ↦ affineLieAlgResEquiv A hVU g ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)] v i))))) := by
    refine (congrArg (affineBridgeEquivAux A M hpol Va)
      (extToSections_res_ιMulti _ _ hVU m)).trans ?_
    refine (affineBridgeEquivAux_apply_ιMulti A M hpol Va hFinV hProjV hRkV _).trans ?_
    refine congrArg (fun f ↦ (evSecEquiv (globalHodgeLine S A g) Va).symm
      ((affineHodgeExtEquiv A g Va).dualMap
        (@detDualEquiv Γ(S, Va.1)
          (abelianHodgeOmega Γ(S, Va.1) (A.baseChange Va.2.fromSpec)) _ _ _ hFinV hProjV g hRkV
          (exteriorPower.ιMulti Γ(S, Va.1) g f)))) (funext fun i ↦ ?_)
    exact affinePolLieEquiv_res A M hpol hVU (m i)
  have hLHS_eq := affineBridgeEquivAux_apply_ιMulti A M hpol Ua hFinU hProjU hRkU m
  dsimp only [v, instAlg] at hLHS_eq hRHS_eq
  apply (evSecEquiv (globalHodgeLine S A g) Va).injective
  let testEquiv : (Γ(S, Va.1) ⊗[Γ(S, Ua.1)] ⋀[Γ(S, Ua.1)]^g
        (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec))) →ₗ[Γ(S, Va.1)]
      Γ((globalHodgeLine S A g).obj, Va.1) :=
    (affineHodgeExtEquiv A g Va).symm.toLinearMap.comp
      ((LinearEquiv.exteriorPower (affineHodgeOmegaResEquiv A hVU) g).toLinearMap.comp
        (TauCeti.exteriorPower.equivBaseChange Γ(S, Va.1) g).symm.toLinearMap)
  have hsurj : Function.Surjective testEquiv :=
    (affineHodgeExtEquiv A g Va).symm.surjective.comp
      ((LinearEquiv.exteriorPower (affineHodgeOmegaResEquiv A hVU) g).surjective.comp
        (TauCeti.exteriorPower.equivBaseChange Γ(S, Va.1) g).symm.surjective)
  apply LinearMap.ext; intro y
  obtain ⟨z, rfl⟩ := hsurj y
  have hcomp :
      ((evSecEquiv (globalHodgeLine S A g) Va
          ((globalHodgeLine S A g).dual.obj.presheaf.map (homOfLE hVU).op
            (affineBridgeEquivAux A M hpol Ua
              (extToSections (firstDirectImageUnit A g).obj g Ua.1
                (exteriorPower.ιMulti Γ(S, Ua.1) g m))))).comp testEquiv) =
        ((evSecEquiv (globalHodgeLine S A g) Va
          (affineBridgeEquivAux A M hpol Va
            ((sheafExt (firstDirectImageUnit A g).obj g).presheaf.map (homOfLE hVU).op
              (extToSections (firstDirectImageUnit A g).obj g Ua.1
                (exteriorPower.ιMulti Γ(S, Ua.1) g m))))).comp testEquiv) := by
    refine TensorProduct.AlgebraTensorModule.ext fun r' u ↦ ?_
    induction exteriorPower.mem_span_ιMulti u using Submodule.span_induction with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      simp only [TensorProduct.tmul_add, map_add, LinearMap.comp_apply] at hx₁ hx₂ ⊢
      rw [hx₁, hx₂]
    | smul c x _ hx =>
      have hsm : r' ⊗ₜ[Γ(S, Ua.1)] (c • x) =
          algebraMap Γ(S, Ua.1) Γ(S, Va.1) c • (r' ⊗ₜ[Γ(S, Ua.1)] x) := by
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul (R := Γ(S, Ua.1)) (A := Γ(S, Va.1))]
      rw [hsm, LinearMap.map_smul, LinearMap.map_smul, hx]
    | mem x hx =>
      obtain ⟨ω, rfl⟩ := hx
      have hres_ω := affineHodgeExtEquiv_res A g hVU ω
      dsimp only at hres_ω
      have htest : testEquiv (r' ⊗ₜ[Γ(S, Ua.1)] exteriorPower.ιMulti Γ(S, Ua.1) g ω) =
          r' • (globalHodgeLine S A g).obj.presheaf.map (homOfLE hVU).op
            ((affineHodgeExtEquiv A g Ua).symm (exteriorPower.ιMulti Γ(S, Ua.1) g ω)) := by
        dsimp only [testEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, LinearEquiv.map_smul,
          LinearEquiv.exteriorPower_apply_ιMulti, LinearEquiv.map_smul]
        refine congrArg (r' • ·) ?_
        apply (affineHodgeExtEquiv A g Va).injective
        rw [LinearEquiv.apply_symm_apply]
        refine Eq.trans ?_ hres_ω.symm
        refine congrArg (exteriorPower.ιMulti Γ(S, Va.1) g) (funext fun j ↦ ?_)
        refine congrArg (affineHodgeOmegaResEquiv A hVU) ?_
        rfl
      have hev_symm : ∀ (W : S.affineOpens)
            (f : Module.Dual Γ(S, W.1) Γ((globalHodgeLine S A g).obj, W.1))
            (y : Γ((globalHodgeLine S A g).obj, W.1)),
            evSec (globalHodgeLine S A g) W.1 ((evSecEquiv (globalHodgeLine S A g) W).symm f) y =
              f y := fun W f y ↦ by
        change (evSecEquiv (globalHodgeLine S A g) W
          ((evSecEquiv (globalHodgeLine S A g) W).symm f)) y = _
        rw [LinearEquiv.apply_symm_apply]
      simp only [LinearMap.comp_apply]
      rw [htest, LinearMap.map_smul, LinearMap.map_smul]
      refine congrArg (r' • ·) ?_
      change evSec (globalHodgeLine S A g) Va.1 _ _ = evSec (globalHodgeLine S A g) Va.1 _ _
      rw [← evSec_res (globalHodgeLine S A g) hVU, hLHS_eq, hRHS_eq]
      let v' : Fin g → lieAlg Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec) :=
        fun i ↦ affinePolLieEquiv (g := g) A M hpol Ua (affineH1Equiv A Ua (m i))
      have hL : S.presheaf.map (homOfLE hVU).op
            (evSec (globalHodgeLine S A g) Ua.1
              ((evSecEquiv (globalHodgeLine S A g) Ua).symm
                ((affineHodgeExtEquiv A g Ua).dualMap
                  (detDualEquiv Γ(S, Ua.1)
                    (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) g hRkU
                    (exteriorPower.ιMulti Γ(S, Ua.1) g v'))))
              ((affineHodgeExtEquiv A g Ua).symm (exteriorPower.ιMulti Γ(S, Ua.1) g ω))) =
          Matrix.det (Matrix.of fun i j ↦ algebraMap Γ(S, Ua.1) Γ(S, Va.1) (v' i (ω j))) := by
        rw [hev_symm, LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
        change algebraMap Γ(S, Ua.1) Γ(S, Va.1)
          (detDualLinear Γ(S, Ua.1)
            (abelianHodgeOmega Γ(S, Ua.1) (A.baseChange Ua.2.fromSpec)) g
            (exteriorPower.ιMulti Γ(S, Ua.1) g v')
            (exteriorPower.ιMulti Γ(S, Ua.1) g ω)) = _
        rw [detDualLinear_ιMulti_ιMulti, RingHom.map_det]
        rfl
      have hR : evSec (globalHodgeLine S A g) Va.1
            ((evSecEquiv (globalHodgeLine S A g) Va).symm
              ((affineHodgeExtEquiv A g Va).dualMap
                (detDualEquiv Γ(S, Va.1)
                  (abelianHodgeOmega Γ(S, Va.1) (A.baseChange Va.2.fromSpec)) g hRkV
                  (exteriorPower.ιMulti Γ(S, Va.1) g
                    (fun i ↦ affineLieAlgResEquiv A hVU g ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)] v' i))))))
            ((globalHodgeLine S A g).obj.presheaf.map (homOfLE hVU).op
              ((affineHodgeExtEquiv A g Ua).symm (exteriorPower.ιMulti Γ(S, Ua.1) g ω))) =
          Matrix.det (Matrix.of fun i j ↦ algebraMap Γ(S, Ua.1) Γ(S, Va.1) (v' i (ω j))) := by
        rw [hev_symm, LinearEquiv.dualMap_apply, hres_ω]
        change detDualLinear Γ(S, Va.1)
            (abelianHodgeOmega Γ(S, Va.1) (A.baseChange Va.2.fromSpec)) g
            (exteriorPower.ιMulti Γ(S, Va.1) g
              (fun i ↦ affineLieAlgResEquiv A hVU g ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)] v' i)))
            (exteriorPower.ιMulti Γ(S, Va.1) g
              (fun j ↦ affineHodgeOmegaResEquiv A hVU
                ((1 : Γ(S, Va.1)) ⊗ₜ[Γ(S, Ua.1)] ω j))) = _
        rw [detDualLinear_ιMulti_ιMulti]
        congr 1; ext i j
        exact affineLieAlgResEquiv_pair A (g := g) hVU (v' i) (ω j)
      exact hL.trans hR.symm
  exact LinearMap.congr_fun hcomp z

private lemma affineBridgeEquiv_res {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M)
    {V U : S.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U)
    (s : Γ(sheafExt (firstDirectImageUnit A g).obj g, U)) :
    (globalHodgeLine S A g).dual.obj.presheaf.map (homOfLE hVU).op
        (affineBridgeEquiv A M hpol U hU s) =
      affineBridgeEquiv A M hpol V hV
        ((sheafExt (firstDirectImageUnit A g).obj g).presheaf.map (homOfLE hVU).op s) := by
  have _ : (firstDirectImageUnit A g).obj.IsQuasicoherent := inferInstance
  obtain ⟨z, rfl⟩ := (extToSectionsEquiv (firstDirectImageUnit A g).obj g hU).surjective s
  change (globalHodgeLine S A g).dual.obj.presheaf.map (homOfLE hVU).op
      (affineBridgeEquiv A M hpol U hU (extToSections (firstDirectImageUnit A g).obj g U z)) =
    affineBridgeEquiv A M hpol V hV
      ((sheafExt (firstDirectImageUnit A g).obj g).presheaf.map (homOfLE hVU).op
        (extToSections (firstDirectImageUnit A g).obj g U z))
  induction exteriorPower.mem_span_ιMulti z using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
  | smul r x _ hx =>
    rw [LinearMap.map_smul, LinearEquiv.map_smul, (globalHodgeLine S A g).dual.obj.map_smul, hx,
      (sheafExt (firstDirectImageUnit A g).obj g).map_smul, LinearEquiv.map_smul]
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact affineBridgeEquivAux_res_ιMulti A M hpol ⟨V, hV⟩ ⟨U, hU⟩ hVU m

end LocalEquiv

section GlobalTheorem

/-- For an abelian scheme `A → S` of relative dimension `g ≥ 1` over a reduced locally
Noetherian base `S` and an ample/polarizing line bundle `M` satisfying `PolFiberInjective A M`,
`det (R¹ π_* 𝒪_A) ≅ ω_{A/S}⁻¹`. -/
theorem nonempty_det_firstDirectImageUnit_iso_globalHodgeLine_dual
    {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) {g : ℕ} (hg : 1 ≤ g)
    [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) (hpol : PolFiberInjective A M) :
    Nonempty ((FiniteLocallyFreeSheaf.det (firstDirectImageUnit A g)).obj ≅
      (globalHodgeLine S A g).dual.obj) := by
  let _ := hg
  let φ : sheafExt (firstDirectImageUnit A g).obj g ⟶ (globalHodgeLine S A g).dual.obj :=
    homOfAffineOpens (fun U hU ↦ (affineBridgeEquiv A M hpol U hU).toLinearMap)
      (fun hV hU hVU s ↦ affineBridgeEquiv_res A M hpol hV hU hVU s)
  have hφ : IsIso φ := isIso_of_bijective_on_affineOpens φ fun U hU ↦ by
    have hfun : (φ.app U : Γ(sheafExt (firstDirectImageUnit A g).obj g, U) →
          Γ((globalHodgeLine S A g).dual.obj, U)) =
        affineBridgeEquiv A M hpol U hU :=
      funext (homOfAffineOpens_app _ _ U hU)
    rw [hfun]
    exact (affineBridgeEquiv A M hpol U hU).bijective
  exact ⟨det_obj_iso_exteriorPower (firstDirectImageUnit A g) (firstDirectImageUnit_rank A g) ≪≫
    @asIso _ _ _ _ φ hφ⟩

end GlobalTheorem

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
