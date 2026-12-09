module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.RelativeDuality
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjTopDual
import Mathlib.Tactic.Lemma
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.RelativeSpec.Adjunction

/-!
# Top-Degree Grothendieck-Serre Duality for `dualizingSheaf` over `ℙ^{n+1}_L`

Combines relative duality (`dualizingHomLinearEquivPushforward`) with `ℙ^{n+1}_L` Serre duality
(`projTopDualMap_bijective_of_isQuasicoherent_of_isFiniteType`) to establish the top-degree
duality equivalence `(E ⟶ dualizingSheaf f ω_P) ≃ₗ[L] Module.Dual L (Cohomology E (n + 1))`
for every coherent `𝒪_X`-module `E`, naturally in `E`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

attribute [local instance] baseHomModule

section TopDegreeDuality

def projTopDualMapOfEq (L : Type) [Field L] [Infinite L] (n : ℕ)
    {P : Scheme.{0}} [instP : P.Over (Spec (.of L))]
    (hP : P = Proj (homogeneousSubmodule L (Fin (n + 2) → L)))
    (hP_over : HEq instP
      (inferInstance : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Over (Spec (.of L))))
    (ω : P.Modules)
    (hω : HEq ω (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L))
      (-((n + 2 : ℕ) : ℤ))))
    (F : P.Modules) : (F ⟶ ω) →ₗ[L] Module.Dual L (Cohomology F (n + 1)) := by
  subst hP
  have h1 := eq_of_heq hP_over
  subst h1
  have h2 := eq_of_heq hω
  subst h2
  exact projTopDualMap L n F

lemma projTopDualMapOfEq_bijective (L : Type) [Field L] [Infinite L] (n : ℕ)
    {P : Scheme.{0}} [instP : P.Over (Spec (.of L))]
    (hP : P = Proj (homogeneousSubmodule L (Fin (n + 2) → L)))
    (hP_over : HEq instP
      (inferInstance : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Over (Spec (.of L))))
    (ω : P.Modules)
    (hω : HEq ω (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L))
      (-((n + 2 : ℕ) : ℤ))))
    (F : P.Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Function.Bijective (projTopDualMapOfEq L n hP hP_over ω hω F) := by
  subst hP
  have h1 := eq_of_heq hP_over
  subst h1
  have h2 := eq_of_heq hω
  subst h2
  exact projTopDualMap_bijective_of_isQuasicoherent_of_isFiniteType L n F

lemma projTopDualMapOfEq_naturality (L : Type) [Field L] [Infinite L] (n : ℕ)
    {P : Scheme.{0}} [instP : P.Over (Spec (.of L))]
    (hP : P = Proj (homogeneousSubmodule L (Fin (n + 2) → L)))
    (hP_over : HEq instP
      (inferInstance : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Over (Spec (.of L))))
    (ω : P.Modules)
    (hω : HEq ω (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L))
      (-((n + 2 : ℕ) : ℤ))))
    {F₁ F₂ : P.Modules} (u : F₁ ⟶ F₂) (φ : F₂ ⟶ ω) :
    projTopDualMapOfEq L n hP hP_over ω hω F₁ (u ≫ φ) =
      (projTopDualMapOfEq L n hP hP_over ω hω F₂ φ).comp (cohomologyMapBaseLinear L P u (n + 1)) := by
  subst hP
  have h1 := eq_of_heq hP_over
  subst h1
  have h2 := eq_of_heq hω
  subst h2
  exact projTopDualMap_naturality L n u φ

def dualizingTopDualEquiv (L : Type) [Field L] [Infinite L] (n : ℕ)
    {X P : Scheme.{0}} [X.Over (Spec (.of L))] [instP : P.Over (Spec (.of L))]
    (hP : P = Proj (homogeneousSubmodule L (Fin (n + 2) → L)))
    (hP_over : HEq instP
      (inferInstance : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Over (Spec (.of L))))
    (ω : P.Modules) [ω.IsQuasicoherent]
    (hω : HEq ω (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L))
      (-((n + 2 : ℕ) : ℤ))))
    (f : X ⟶ P) [f.IsOver (Spec (.of L))] [IsFinite f] [(pushℰ f).IsLocallyFree]
    [(pushℰ f).IsFinitePresentation] (E : X.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    (E ⟶ dualizingSheaf f ω) ≃ₗ[L] Module.Dual L (Cohomology E (n + 1)) :=
  haveI : ((pushforward f).obj E).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_pushforward E f
  haveI : ((pushforward f).obj E).IsFiniteType :=
    Scheme.Modules.isFiniteType_of_finite_sections _ fun U hU ↦
      E.finite_sections_pushforward f U hU
  let e1 := dualizingHomLinearEquivPushforward L f ω E
  let e2 := LinearEquiv.ofBijective
    (projTopDualMapOfEq L n hP hP_over ω hω ((pushforward f).obj E))
    (projTopDualMapOfEq_bijective L n hP hP_over ω hω ((pushforward f).obj E))
  let e3 := (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom L E (n + 1)).symm.dualMap
  (e1.trans e2).trans e3

lemma dualizingTopDualEquiv_naturality (L : Type) [Field L] [Infinite L] (n : ℕ)
    {X P : Scheme.{0}} [X.Over (Spec (.of L))] [instP : P.Over (Spec (.of L))]
    (hP : P = Proj (homogeneousSubmodule L (Fin (n + 2) → L)))
    (hP_over : HEq instP
      (inferInstance : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Over (Spec (.of L))))
    (ω : P.Modules) [ω.IsQuasicoherent]
    (hω : HEq ω (Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L))
      (-((n + 2 : ℕ) : ℤ))))
    (f : X ⟶ P) [f.IsOver (Spec (.of L))] [IsFinite f] [(pushℰ f).IsLocallyFree]
    [(pushℰ f).IsFinitePresentation] {E₁ E₂ : X.Modules}
    [E₁.IsQuasicoherent] [E₁.IsFiniteType] [E₂.IsQuasicoherent] [E₂.IsFiniteType]
    (u : E₁ ⟶ E₂) (θ : E₂ ⟶ dualizingSheaf f ω) :
    dualizingTopDualEquiv L n hP hP_over ω hω f E₁ (u ≫ θ) =
      (dualizingTopDualEquiv L n hP hP_over ω hω f E₂ θ).comp
        (cohomologyMapBaseLinear L X u (n + 1)) := by
  ext x
  dsimp only [dualizingTopDualEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    LinearEquiv.dualMap_apply, LinearMap.comp_apply]
  have hl (E : X.Modules) [E.IsQuasicoherent] [E.IsFiniteType] (φ : E ⟶ dualizingSheaf f ω) :
      dualizingHomLinearEquivPushforward L f ω E φ = dualizingHomToPushforward f ω E φ := rfl
  have h1 : dualizingHomToPushforward f ω E₁ (u ≫ θ) =
      (pushforward f).map u ≫ dualizingHomToPushforward f ω E₂ θ := by
    simp [dualizingHomToPushforward, Functor.map_comp, Category.assoc]
  rw [hl, hl, h1, projTopDualMapOfEq_naturality]
  simp only [LinearMap.comp_apply,
    Scheme.Hom.cohomologyPushforwardBaseLinearEquivOfIsAffineHom_symm_apply]
  have hinv : (cohomologyFunctor X (n + 1)).map u ≫
      (f.cohomologyPushforwardIsoOfIsAffineHom E₂ (n + 1)).inv =
      (f.cohomologyPushforwardIsoOfIsAffineHom E₁ (n + 1)).inv ≫
        (cohomologyFunctor P (n + 1)).map ((pushforward f).map u) := by
    have hs := Scheme.Hom.cohomologyPushforwardIsoOfIsAffineHom_naturality f u (n + 1)
    apply (cancel_epi (f.cohomologyPushforwardIsoOfIsAffineHom E₁ (n + 1)).hom).mp
    erw [← Category.assoc, ← hs, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  have hx : ((f.cohomologyPushforwardIsoOfIsAffineHom E₂ (n + 1)).inv)
        ((cohomologyMapBaseLinear L X u (n + 1)) x) =
      (cohomologyMapBaseLinear L P ((pushforward f).map u) (n + 1))
        ((f.cohomologyPushforwardIsoOfIsAffineHom E₁ (n + 1)).inv x) := by
    rw [cohomologyMapBaseLinear_apply, cohomologyMapBaseLinear_apply]
    have hcomp := ConcreteCategory.congr_hom hinv x
    have hL : ((f.cohomologyPushforwardIsoOfIsAffineHom E₁ (n + 1)).inv ≫
        (cohomologyFunctor P (n + 1)).map ((pushforward f).map u)) x =
      ((cohomologyFunctor P (n + 1)).map ((pushforward f).map u))
        ((f.cohomologyPushforwardIsoOfIsAffineHom E₁ (n + 1)).inv x) := by
      erw [AddCommGrpCat.comp_apply]
    have hR : ((cohomologyFunctor X (n + 1)).map u ≫
        (f.cohomologyPushforwardIsoOfIsAffineHom E₂ (n + 1)).inv) x =
      (f.cohomologyPushforwardIsoOfIsAffineHom E₂ (n + 1)).inv
        ((cohomologyFunctor X (n + 1)).map u x) := by
      erw [AddCommGrpCat.comp_apply]
    exact (hR.symm.trans hcomp).trans hL
  exact congrArg (projTopDualMapOfEq L n hP hP_over ω hω _ _) hx.symm

end TopDegreeDuality

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
