module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingSheafBase
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Tactic.Lemma

/-!
# Local `𝒪_X`-Action `actFun` on `relℱ f ω`

Establishes the monoidal section helpers for `sectionsFunctor U`, defines `toPushℰ` and the
local scalar action `actFun f ω U : Γ(X, f ⁻¹ᵁ U) → Γ(relℱ f ω, U) → Γ(relℱ f ω, U)`,
and proves unit, associativity, linearity, and cokernel compatibility laws.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
open MonoidalClosed Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

section SectionsMonoidalHelpers

open Functor.LaxMonoidal

def μSec {Y : Scheme.{0}} (U : Y.Opens) (M N : Y.Modules) :
    Γ(M, U) ⊗[Γ(Y, U)] Γ(N, U) →ₗ[Γ(Y, U)] Γ(M ⊗ N, U) :=
  (μ (sectionsFunctor U) M N).hom

private lemma sectionsFunctor_μ_natural_left {Y : Scheme.{0}} (U : Y.Opens)
    {M₁ M₂ N : Y.Modules} (g : M₁ ⟶ M₂) (x : Γ(M₁, U)) (y : Γ(N, U)) :
    (g ▷ N).app U (μSec U M₁ N (x ⊗ₜ[Γ(Y, U)] y)) =
      μSec U M₂ N (g.app U x ⊗ₜ[Γ(Y, U)] y) := by
  have hn := μ_natural (sectionsFunctor U) g (𝟙 N)
  have hn' := congrArg (fun φ ↦ φ.hom (x ⊗ₜ[Γ(Y, U)] y)) hn
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn'
  have h1 : (((sectionsFunctor U).map g ⊗ₘ (sectionsFunctor U).map (𝟙 N)).hom
      (x ⊗ₜ[Γ(Y, U)] y)) = g.app U x ⊗ₜ[Γ(Y, U)] y := by
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    rfl
  rw [h1, tensorHom_id] at hn'
  exact hn'.symm

lemma sectionsFunctor_μ_natural_right {Y : Scheme.{0}} (U : Y.Opens)
    {M N₁ N₂ : Y.Modules} (g : N₁ ⟶ N₂) (x : Γ(M, U)) (y : Γ(N₁, U)) :
    (M ◁ g).app U (μSec U M N₁ (x ⊗ₜ[Γ(Y, U)] y)) =
      μSec U M N₂ (x ⊗ₜ[Γ(Y, U)] g.app U y) := by
  have hn := μ_natural (sectionsFunctor U) (𝟙 M) g
  have hn' := congrArg (fun φ ↦ φ.hom (x ⊗ₜ[Γ(Y, U)] y)) hn
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn'
  have h1 : (((sectionsFunctor U).map (𝟙 M) ⊗ₘ (sectionsFunctor U).map g).hom
      (x ⊗ₜ[Γ(Y, U)] y)) = x ⊗ₜ[Γ(Y, U)] g.app U y := by
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    rfl
  rw [h1, id_tensorHom] at hn'
  exact hn'.symm

lemma sectionsFunctor_left_unitality_tmul {Y : Scheme.{0}} (U : Y.Opens)
    (F : Y.Modules) (a : Γ(Y, U)) (s : Γ(F, U)) :
    (λ_ F).hom.app U (μSec U (𝟙_ Y.Modules) F (a ⊗ₜ[Γ(Y, U)] s)) = a • s := by
  have hl := Functor.LaxMonoidal.left_unitality (sectionsFunctor U) F
  have hl' := congrArg (fun φ ↦ φ.hom (a ⊗ₜ[Γ(Y, U)] s)) hl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hl'
  have h0 : (ε (sectionsFunctor U)).hom a = a :=
    (congrArg (fun φ ↦ φ.hom a) (sectionsFunctor_ε U)).trans rfl
  have h1 : ((ε (sectionsFunctor U) ▷ (sectionsFunctor U).obj F).hom (a ⊗ₜ[Γ(Y, U)] s)) =
      a ⊗ₜ[Γ(Y, U)] s := by
    rw [← tensorHom_id]
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul, h0]
    rfl
  rw [h1] at hl'
  exact hl'.symm

end SectionsMonoidalHelpers

section ActFunSection

open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- View a section of `X` over `f ⁻¹ᵁ U` as a section of `pushℰ f` over `U`. -/
def toPushℰ {X P : Scheme.{0}} (f : X ⟶ P) (U : P.Opens) (a : Γ(X, f ⁻¹ᵁ U)) :
    Γ(pushℰ f, U) :=
  (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm a

private lemma toPushℰ_one {X P : Scheme.{0}} (f : X ⟶ P) (U : P.Opens) :
    toPushℰ f U 1 = (oneℰ f).app U (1 : Γ(P, U)) := by
  have h1 : toPushℰ f U 1 = (1 : Γ(f.pushforwardStructureAlgebra.X, U)) :=
    map_one (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm
  rw [h1, ← map_one (algebraMap Γ(P, U) Γ(f.pushforwardStructureAlgebra.X, U)),
    CommMon.sections_algebraMap_def f.pushforwardStructureAlgebra U (1 : Γ(P, U)),
    sectionsFunctor_ε U]
  rfl

private lemma toPushℰ_mul {X P : Scheme.{0}} (f : X ⟶ P) (U : P.Opens) (a b : Γ(X, f ⁻¹ᵁ U)) :
    toPushℰ f U (a * b) =
      (mulℰ f).app U (μSec U (pushℰ f) (pushℰ f) (toPushℰ f U a ⊗ₜ[Γ(P, U)] toPushℰ f U b)) := by
  change (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm (a * b) = _
  rw [map_mul]
  exact CommMon.sections_mul_def f.pushforwardStructureAlgebra U (toPushℰ f U a) (toPushℰ f U b)

private lemma toPushℰ_smul {X P : Scheme.{0}} (f : X ⟶ P) (U : P.Opens) (r : Γ(P, U))
    (a : Γ(X, f ⁻¹ᵁ U)) :
    toPushℰ f U ((f.app U).hom r * a) = r • toPushℰ f U a := by
  apply (f.pushforwardStructureAlgebraSectionsRingEquiv U).injective
  have h1 : (f.pushforwardStructureAlgebraSectionsRingEquiv U)
      (toPushℰ f U ((f.app U).hom r * a)) = (f.app U).hom r * a :=
    (f.pushforwardStructureAlgebraSectionsRingEquiv U).apply_symm_apply _
  have halg : r • (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm a =
      algebraMap Γ(P, U) Γ(f.pushforwardStructureAlgebra.X, U) r *
        (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm a :=
    Algebra.smul_def r _
  change (f.pushforwardStructureAlgebraSectionsRingEquiv U)
    (toPushℰ f U ((f.app U).hom r * a)) =
    (f.pushforwardStructureAlgebraSectionsRingEquiv U)
      (r • (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm a)
  rw [h1, halg, map_mul, f.pushforwardStructureAlgebraSectionsRingEquiv_apply,
    f.pushforwardStructureAlgebra_algebraMap]
  exact congrArg (_ * ·) ((f.pushforwardStructureAlgebraSectionsRingEquiv U).apply_symm_apply a).symm

/-- Scalar action of `Γ(X, f ⁻¹ᵁ U)` on `Γ(relℱ f ω, U)` induced by `actℱ f ω`. -/
def actFun {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) (U : P.Opens)
    (a : Γ(X, f ⁻¹ᵁ U)) (s : Γ(relℱ f ω, U)) : Γ(relℱ f ω, U) :=
  ((actℱ f ω).app U)
    (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U a ⊗ₜ[Γ(P, U)] s))

lemma actFun_one {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) (U : P.Opens)
    (s : Γ(relℱ f ω, U)) :
    actFun f ω U 1 s = s := by
  have hμ1 : μSec U (𝟙_ P.Modules) (relℱ f ω) ((1 : Γ(P, U)) ⊗ₜ[Γ(P, U)] s) =
      (λ_ (relℱ f ω)).inv.app U s := by
    have hl := sectionsFunctor_left_unitality_tmul U (relℱ f ω) 1 s
    rw [one_smul] at hl
    have hinv := congrArg ((λ_ (relℱ f ω)).inv.app U) hl
    have hcomp : ((λ_ (relℱ f ω)).inv.app U) (((λ_ (relℱ f ω)).hom.app U)
        (μSec U (𝟙_ P.Modules) (relℱ f ω) ((1 : Γ(P, U)) ⊗ₜ[Γ(P, U)] s))) =
        ((λ_ (relℱ f ω)).hom ≫ (λ_ (relℱ f ω)).inv).app U
          (μSec U (𝟙_ P.Modules) (relℱ f ω) ((1 : Γ(P, U)) ⊗ₜ[Γ(P, U)] s)) := rfl
    rw [hcomp, Iso.hom_inv_id, Hom.id_app, ConcreteCategory.id_apply] at hinv
    exact hinv
  have hnat := (sectionsFunctor_μ_natural_left U (oneℰ f) (1 : Γ(P, U)) s).symm
  have hcalc : actFun f ω U 1 s =
      ((λ_ (relℱ f ω)).inv ≫ (oneℰ f ▷ relℱ f ω) ≫ actℱ f ω).app U s := by
    unfold actFun
    rw [toPushℰ_one, hnat, hμ1]
    rfl
  rw [hcalc, actℱ_one, Hom.id_app, ConcreteCategory.id_apply]

lemma actFun_mul {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) (U : P.Opens)
    (a b : Γ(X, f ⁻¹ᵁ U)) (s : Γ(relℱ f ω, U)) :
    actFun f ω U a (actFun f ω U b s) = actFun f ω U (a * b) s := by
  let a' := toPushℰ f U a; let b' := toPushℰ f U b
  have hassoc := congrArg (fun φ ↦ φ.hom ((a' ⊗ₜ[Γ(P, U)] b') ⊗ₜ[Γ(P, U)] s))
    (Functor.LaxMonoidal.associativity (sectionsFunctor U) (pushℰ f) (pushℰ f) (relℱ f ω))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hassoc
  have hwL := (sectionsFunctor_μ_natural_right U (actℱ f ω) a'
    (μSec U (pushℰ f) (relℱ f ω) (b' ⊗ₜ[Γ(P, U)] s))).symm
  have hwR := (sectionsFunctor_μ_natural_left U (mulℰ f)
    (μSec U (pushℰ f) (pushℰ f) (a' ⊗ₜ[Γ(P, U)] b')) s).symm
  have hactL : actFun f ω U a (actFun f ω U b s) =
      ((pushℰ f ◁ actℱ f ω) ≫ actℱ f ω).app U
        (μSec U (pushℰ f) (pushℰ f ⊗ relℱ f ω)
          (a' ⊗ₜ[Γ(P, U)] μSec U (pushℰ f) (relℱ f ω) (b' ⊗ₜ[Γ(P, U)] s))) := by
    change ((actℱ f ω).app U)
      (μSec U (pushℰ f) (relℱ f ω) (a' ⊗ₜ[Γ(P, U)] actFun f ω U b s)) = _
    rw [show actFun f ω U b s = (actℱ f ω).app U (μSec U (pushℰ f) (relℱ f ω)
      (b' ⊗ₜ[Γ(P, U)] s)) from rfl, hwL]
    rfl
  have hactR : actFun f ω U (a * b) s =
      ((mulℰ f ▷ relℱ f ω) ≫ actℱ f ω).app U
        (μSec U (pushℰ f ⊗ pushℰ f) (relℱ f ω)
          (μSec U (pushℰ f) (pushℰ f) (a' ⊗ₜ[Γ(P, U)] b') ⊗ₜ[Γ(P, U)] s)) := by
    change ((actℱ f ω).app U)
      (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U (a * b) ⊗ₜ[Γ(P, U)] s)) = _
    rw [toPushℰ_mul, hwR]
    rfl
  rw [hactL, hactR, actℱ_assoc]
  change (actℱ f ω).app U ((mulℰ f ▷ relℱ f ω).app U ((α_ (pushℰ f) (pushℰ f) (relℱ f ω)).inv.app U
    (μSec U (pushℰ f) (pushℰ f ⊗ relℱ f ω)
      (a' ⊗ₜ[Γ(P, U)] μSec U (pushℰ f) (relℱ f ω) (b' ⊗ₜ[Γ(P, U)] s))))) =
    (actℱ f ω).app U ((mulℰ f ▷ relℱ f ω).app U (μSec U (pushℰ f ⊗ pushℰ f) (relℱ f ω)
      (μSec U (pushℰ f) (pushℰ f) (a' ⊗ₜ[Γ(P, U)] b') ⊗ₜ[Γ(P, U)] s)))
  congr 2
  have h1 : (μ (sectionsFunctor U) (pushℰ f) (pushℰ f) ▷ (sectionsFunctor U).obj (relℱ f ω)).hom
      ((a' ⊗ₜ[Γ(P, U)] b') ⊗ₜ[Γ(P, U)] s) =
      μSec U (pushℰ f) (pushℰ f) (a' ⊗ₜ[Γ(P, U)] b') ⊗ₜ[Γ(P, U)] s := by
    rw [← tensorHom_id]
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    rfl
  have h2 : ((sectionsFunctor U).obj (pushℰ f) ◁ μ (sectionsFunctor U) (pushℰ f) (relℱ f ω)).hom
      (a' ⊗ₜ[Γ(P, U)] (b' ⊗ₜ[Γ(P, U)] s)) =
      a' ⊗ₜ[Γ(P, U)] μSec U (pushℰ f) (relℱ f ω) (b' ⊗ₜ[Γ(P, U)] s) := by
    rw [← id_tensorHom]
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    rfl
  have h3 : (α_ ((sectionsFunctor U).obj (pushℰ f)) ((sectionsFunctor U).obj (pushℰ f))
      ((sectionsFunctor U).obj (relℱ f ω))).hom.hom ((a' ⊗ₜ[Γ(P, U)] b') ⊗ₜ[Γ(P, U)] s) =
      a' ⊗ₜ[Γ(P, U)] (b' ⊗ₜ[Γ(P, U)] s) := rfl
  rw [h1, h3] at hassoc
  erw [h2] at hassoc
  have hinv := congrArg ((α_ (pushℰ f) (pushℰ f) (relℱ f ω)).inv.app U) hassoc
  have hcomp : ((α_ (pushℰ f) (pushℰ f) (relℱ f ω)).inv.app U)
      (((sectionsFunctor U).map (α_ (pushℰ f) (pushℰ f) (relℱ f ω)).hom).hom
        (μSec U (pushℰ f ⊗ pushℰ f) (relℱ f ω)
          (μSec U (pushℰ f) (pushℰ f) (a' ⊗ₜ[Γ(P, U)] b') ⊗ₜ[Γ(P, U)] s))) =
      ((α_ (pushℰ f) (pushℰ f) (relℱ f ω)).hom ≫
        (α_ (pushℰ f) (pushℰ f) (relℱ f ω)).inv).app U _ := rfl
  erw [hcomp] at hinv
  rw [Iso.hom_inv_id, Hom.id_app, ConcreteCategory.id_apply] at hinv
  exact hinv.symm

lemma actFun_smul_left {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) (U : P.Opens)
    (r : Γ(P, U)) (a : Γ(X, f ⁻¹ᵁ U)) (s : Γ(relℱ f ω, U)) :
    actFun f ω U (((f.app U).hom r) * a) s = r • actFun f ω U a s := by
  let φ : Γ(pushℰ f ⊗ relℱ f ω, U) →ₗ[Γ(P, U)] Γ(relℱ f ω, U) :=
    ((sectionsFunctor U).map (actℱ f ω)).hom
  have hs : (r • toPushℰ f U a) ⊗ₜ[Γ(P, U)] s = r • (toPushℰ f U a ⊗ₜ[Γ(P, U)] s) :=
    ((TensorProduct.mk Γ(P, U) Γ(pushℰ f, U) Γ(relℱ f ω, U)).flip s).map_smul r (toPushℰ f U a)
  change φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U (((f.app U).hom r) * a) ⊗ₜ[Γ(P, U)] s)) =
    r • φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U a ⊗ₜ[Γ(P, U)] s))
  rw [toPushℰ_smul, hs, (μSec U (pushℰ f) (relℱ f ω)).map_smul, φ.map_smul]

lemma actFun_add_left {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) (U : P.Opens)
    (a b : Γ(X, f ⁻¹ᵁ U)) (s : Γ(relℱ f ω, U)) :
    actFun f ω U (a + b) s = actFun f ω U a s + actFun f ω U b s := by
  let φ : Γ(pushℰ f ⊗ relℱ f ω, U) →ₗ[Γ(P, U)] Γ(relℱ f ω, U) :=
    ((sectionsFunctor U).map (actℱ f ω)).hom
  have ha : toPushℰ f U (a + b) = toPushℰ f U a + toPushℰ f U b :=
    map_add (f.pushforwardStructureAlgebraSectionsRingEquiv U).symm a b
  change φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U (a + b) ⊗ₜ[Γ(P, U)] s)) =
    φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U a ⊗ₜ[Γ(P, U)] s)) +
      φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U b ⊗ₜ[Γ(P, U)] s))
  rw [ha, TensorProduct.add_tmul, (μSec U (pushℰ f) (relℱ f ω)).map_add, φ.map_add]

lemma actFun_add_right {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) (U : P.Opens)
    (a : Γ(X, f ⁻¹ᵁ U)) (s t : Γ(relℱ f ω, U)) :
    actFun f ω U a (s + t) = actFun f ω U a s + actFun f ω U a t := by
  let φ : Γ(pushℰ f ⊗ relℱ f ω, U) →ₗ[Γ(P, U)] Γ(relℱ f ω, U) :=
    ((sectionsFunctor U).map (actℱ f ω)).hom
  change φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U a ⊗ₜ[Γ(P, U)] (s + t))) =
    φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U a ⊗ₜ[Γ(P, U)] s)) +
      φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U a ⊗ₜ[Γ(P, U)] t))
  rw [TensorProduct.tmul_add, (μSec U (pushℰ f) (relℱ f ω)).map_add, φ.map_add]

lemma actFun_smul_right {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) (U : P.Opens)
    (a : Γ(X, f ⁻¹ᵁ U)) (r : Γ(P, U)) (s : Γ(relℱ f ω, U)) :
    actFun f ω U a (r • s) = r • actFun f ω U a s := by
  let φ : Γ(pushℰ f ⊗ relℱ f ω, U) →ₗ[Γ(P, U)] Γ(relℱ f ω, U) :=
    ((sectionsFunctor U).map (actℱ f ω)).hom
  change φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U a ⊗ₜ[Γ(P, U)] (r • s))) =
    r • φ (μSec U (pushℰ f) (relℱ f ω) (toPushℰ f U a ⊗ₜ[Γ(P, U)] s))
  rw [TensorProduct.tmul_smul, (μSec U (pushℰ f) (relℱ f ω)).map_smul, φ.map_smul]

lemma act_sub_pullbackSections {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules) (U : P.Opens)
    (a : Γ(X, f ⁻¹ᵁ U)) (s : Γ(relℱ f ω, U)) :
    (act₁ f ω - act₂ f ω).app (f ⁻¹ᵁ U) (μSec (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj (pushℰ f))
      ((Scheme.Modules.pullback f).obj (relℱ f ω))
      (f.pullbackSections (pushℰ f) U (toPushℰ f U a) ⊗ₜ[Γ(X, f ⁻¹ᵁ U)]
        f.pullbackSections (relℱ f ω) U s)) =
      f.pullbackSections (relℱ f ω) U (actFun f ω U a s) -
        a • f.pullbackSections (relℱ f ω) U s := by
  let a' := toPushℰ f U a
  have h1 : (act₁ f ω).app (f ⁻¹ᵁ U) (μSec (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj (pushℰ f))
      ((Scheme.Modules.pullback f).obj (relℱ f ω))
      (f.pullbackSections (pushℰ f) U a' ⊗ₜ[Γ(X, f ⁻¹ᵁ U)] f.pullbackSections (relℱ f ω) U s)) =
      f.pullbackSections (relℱ f ω) U (actFun f ω U a s) := by
    simp only [act₁, Hom.comp_app]
    have hd : (δ (Scheme.Modules.pullback f) (pushℰ f) (relℱ f ω)).app (f ⁻¹ᵁ U)
        (f.pullbackSections (pushℰ f ⊗ relℱ f ω) U
          (μSec U (pushℰ f) (relℱ f ω) (a' ⊗ₜ[Γ(P, U)] s))) =
        μSec (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj (pushℰ f))
          ((Scheme.Modules.pullback f).obj (relℱ f ω))
          (f.pullbackSections (pushℰ f) U a' ⊗ₜ[Γ(X, f ⁻¹ᵁ U)]
            f.pullbackSections (relℱ f ω) U s) :=
      f.δ_app_pullbackSections_μ (pushℰ f) U (relℱ f ω) a' s
    have hid := congrArg
      (fun φ : (Scheme.Modules.pullback f).obj (pushℰ f ⊗ relℱ f ω) ⟶
          (Scheme.Modules.pullback f).obj (pushℰ f ⊗ relℱ f ω) ↦
        φ.app (f ⁻¹ᵁ U) (f.pullbackSections (pushℰ f ⊗ relℱ f ω) U
          (μSec U (pushℰ f) (relℱ f ω) (a' ⊗ₜ[Γ(P, U)] s))))
      (IsIso.hom_inv_id (δ (Scheme.Modules.pullback f) (pushℰ f) (relℱ f ω)))
    rw [Hom.comp_app, ConcreteCategory.comp_apply, Hom.id_app, ConcreteCategory.id_apply] at hid
    have hd_inv : (inv (δ (Scheme.Modules.pullback f) (pushℰ f) (relℱ f ω))).app (f ⁻¹ᵁ U)
        (μSec (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj (pushℰ f))
          ((Scheme.Modules.pullback f).obj (relℱ f ω))
          (f.pullbackSections (pushℰ f) U a' ⊗ₜ[Γ(X, f ⁻¹ᵁ U)]
            f.pullbackSections (relℱ f ω) U s)) =
        f.pullbackSections (pushℰ f ⊗ relℱ f ω) U
          (μSec U (pushℰ f) (relℱ f ω) (a' ⊗ₜ[Γ(P, U)] s)) :=
      (congrArg ((inv (δ (Scheme.Modules.pullback f) (pushℰ f) (relℱ f ω))).app (f ⁻¹ᵁ U))
        hd.symm).trans hid
    change ((Scheme.Modules.pullback f).map (actℱ f ω)).app (f ⁻¹ᵁ U)
      ((inv (δ (Scheme.Modules.pullback f) (pushℰ f) (relℱ f ω))).app (f ⁻¹ᵁ U)
        (μSec (f ⁻¹ᵁ U) _ _ (f.pullbackSections (pushℰ f) U a' ⊗ₜ[Γ(X, f ⁻¹ᵁ U)]
          f.pullbackSections (relℱ f ω) U s))) = _
    rw [hd_inv, Scheme.Hom.pullbackSections_naturality]
    rfl
  have hcounit : ((pullbackPushforwardAdjunction f).counit.app (𝟙_ X.Modules)).app (f ⁻¹ᵁ U)
      (f.pullbackSections (pushℰ f) U a') = a := by
    rw [← pullbackPushforwardAdjunction_homEquiv_app_apply f
      ((pullbackPushforwardAdjunction f).counit.app (𝟙_ X.Modules)) U a',
      Adjunction.homEquiv_unit, (pullbackPushforwardAdjunction f).right_triangle_components,
      Hom.id_app, ConcreteCategory.id_apply]
    exact f.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply U a
  have h2 : (act₂ f ω).app (f ⁻¹ᵁ U) (μSec (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj (pushℰ f))
      ((Scheme.Modules.pullback f).obj (relℱ f ω))
      (f.pullbackSections (pushℰ f) U a' ⊗ₜ[Γ(X, f ⁻¹ᵁ U)] f.pullbackSections (relℱ f ω) U s)) =
      a • f.pullbackSections (relℱ f ω) U s := by
    simp only [act₂, Hom.comp_app]
    let counit₁ : (Scheme.Modules.pullback f).obj (pushℰ f) ⟶ 𝟙_ X.Modules :=
      (pullbackPushforwardAdjunction f).counit.app (𝟙_ X.Modules)
    have hn := sectionsFunctor_μ_natural_left (f ⁻¹ᵁ U) (N := (Scheme.Modules.pullback f).obj (relℱ f ω))
      counit₁ (f.pullbackSections (pushℰ f) U a') (f.pullbackSections (relℱ f ω) U s)
    change (λ_ ((Scheme.Modules.pullback f).obj (relℱ f ω))).hom.app (f ⁻¹ᵁ U)
      ((counit₁ ▷ (Scheme.Modules.pullback f).obj (relℱ f ω)).app (f ⁻¹ᵁ U)
        (μSec (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj (pushℰ f))
          ((Scheme.Modules.pullback f).obj (relℱ f ω))
          (f.pullbackSections (pushℰ f) U a' ⊗ₜ[Γ(X, f ⁻¹ᵁ U)] f.pullbackSections (relℱ f ω) U s))) = _
    rw [hn, hcounit]
    exact sectionsFunctor_left_unitality_tmul (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj (relℱ f ω))
      a (f.pullbackSections (relℱ f ω) U s)
  rw [Hom.sub_app]
  exact congrArg₂ Sub.sub h1 h2

lemma cokernel_π_pullbackSections_actFun {X P : Scheme.{0}} (f : X ⟶ P) (ω : P.Modules)
    (U : P.Opens) (a : Γ(X, f ⁻¹ᵁ U)) (s : Γ(relℱ f ω, U)) :
    (Limits.cokernel.π (act₁ f ω - act₂ f ω)).app (f ⁻¹ᵁ U)
        (f.pullbackSections (relℱ f ω) U (actFun f ω U a s)) =
      a • (Limits.cokernel.π (act₁ f ω - act₂ f ω)).app (f ⁻¹ᵁ U)
        (f.pullbackSections (relℱ f ω) U s) := by
  let z : Γ((Scheme.Modules.pullback f).obj (pushℰ f) ⊗
      (Scheme.Modules.pullback f).obj (relℱ f ω), f ⁻¹ᵁ U) :=
    μSec (f ⁻¹ᵁ U) ((Scheme.Modules.pullback f).obj (pushℰ f))
      ((Scheme.Modules.pullback f).obj (relℱ f ω))
      (f.pullbackSections (pushℰ f) U (toPushℰ f U a) ⊗ₜ[Γ(X, f ⁻¹ᵁ U)]
        f.pullbackSections (relℱ f ω) U s)
  let π := Limits.cokernel.π (act₁ f ω - act₂ f ω)
  have h0 : π.app (f ⁻¹ᵁ U) ((act₁ f ω - act₂ f ω).app (f ⁻¹ᵁ U) z) = 0 := by
    have hcomp : π.app (f ⁻¹ᵁ U) ((act₁ f ω - act₂ f ω).app (f ⁻¹ᵁ U) z) =
        ((act₁ f ω - act₂ f ω) ≫ π).app (f ⁻¹ᵁ U) z := rfl
    rw [hcomp, Limits.cokernel.condition]
    rfl
  rw [act_sub_pullbackSections, map_sub, sub_eq_zero] at h0
  exact h0.trans (Hom.app_smul _ _ _)

end ActFunSection

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
