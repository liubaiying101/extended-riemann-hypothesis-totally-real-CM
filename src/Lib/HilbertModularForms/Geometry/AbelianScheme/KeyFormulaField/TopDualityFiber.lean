module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.TopDualityAssembly
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.TopDualityBaseChange
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.TopDualityField
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension

/-!
# Link 5 Base-Change Fiber Wrappers (`Spec (.of K) ⟶ S`)

Specializes the arbitrary-field Link 5 theorems of `TopDualityField` and `TopDualityAssembly` to
every field-valued base change `A_K := A.baseChange f` of an abelian scheme `A → S`, matching the
fields of `KeyFormula.FieldFiberDualityInput`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.AlgebraicGeometry.AbelianVariety
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

attribute [local instance] baseHomModule

private lemma smooth_baseChange_over {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (K : Type) [Field K] (f : Spec (.of K) ⟶ S) :
    SmoothOfRelativeDimension g (A.baseChange f).toOver.hom := by
  rw [AbelianScheme.smoothOfRelativeDimension_iff]
  intro t
  rw [AbelianScheme.relativeDimension_baseChange]
  exact ((A.smoothOfRelativeDimension_iff g).mp inferInstance) (f t)

/-- **Link 5 Fiber Wrapper (1):** negative ample vanishing on any field fiber `Spec (.of K) ⟶ S`. -/
theorem subsingleton_cohomology_dual_ne_fiber {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    (K : Type) [Field K] (f : Spec (.of K) ⟶ S)
    (hM : (LineBundleClass.mk
      ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom f)).obj M)).IsAmple)
    (hsym : LineBundleClass.pullback ι[(A.baseChange f).toOver].left (LineBundleClass.mk
        ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom f)).obj M)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom f)).obj M))
    (q : ℕ) (hq : q ≠ g) :
    Subsingleton (Cohomology
      ((InvertibleSheaf.pullback (pullback.fst A.toOver.hom f)).obj M).dual.obj q) := by
  have : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
    smooth_baseChange_over A g K f
  exact subsingleton_cohomology_dual_ne_abelianScheme_field (A.baseChange f) g _ hM hsym q hq

/-- **Link 5 Fiber Wrapper (2):** `dim_K H^g(A_K, 𝒪_{A_K}) = 1` matching
`KeyFormula.FieldFiberDualityInput.finrank_unit_top`. -/
theorem finrank_cohomology_unit_top_fiber {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (K : Type) [Field K] (f : Spec (.of K) ⟶ S) :
    letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
    letI : Module K (Cohomology (𝟙_ (A.baseChange f).toScheme.Modules) g) :=
      cohomologyBaseModule K (A.baseChange f).toScheme _ g
    Module.finrank K (Cohomology (𝟙_ (A.baseChange f).toScheme.Modules) g) = 1 := by
  have : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
    smooth_baseChange_over A g K f
  exact finrank_cohomology_unit_top_abelianScheme_field K (A.baseChange f) g

/-- **Link 5 Fiber Wrapper (3):** `dim_K H^g(A_K, M_K⁻¹) = dim_K H⁰(A_K, M_K)`. -/
theorem finrank_cohomology_dual_top_eq_finrank_zero_fiber {S : Scheme.{0}} (A : AbelianScheme S)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    (K : Type) [Field K] (f : Spec (.of K) ⟶ S) :
    let p₁ : (A.baseChange f).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    let M_K := (InvertibleSheaf.pullback p₁).obj M
    letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
    Module.finrank K (Cohomology M_K.dual.obj g) = Module.finrank K (Cohomology M_K.obj 0) := by
  have : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
    smooth_baseChange_over A g K f
  exact finrank_cohomology_dual_top_eq_finrank_zero_abelianScheme_field K (A.baseChange f) g _

/-- **Link 5 Fiber Wrapper (4):** `H^g(A_K, δ_d^∨)` bijectivity matching
`KeyFormula.FieldFiberDualityInput.bijective_dualEval_top`. -/
theorem bijective_cohomology_dualEval_top_fiber {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    {d : ℕ} (s : Fin d → Γ(M.obj, ⊤)) (K : Type) [Field K] (f : Spec (.of K) ⟶ S)
    (hs : let p₁ : (A.baseChange f).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
      let M_K := (InvertibleSheaf.pullback p₁).obj M
      let s_K := fieldPullbackSectionTuple p₁ M s
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      Function.Bijective (fun c : Fin d → K ↦
        ∑ i, c i • (cohomologyZeroBaseLinearEquiv K (A.baseChange f).toScheme M_K.obj).symm
          (s_K i))) :
    let p₁ : (A.baseChange f).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    Function.Bijective (cohomologyMap (fieldKoszulDualEvalMap
      ((InvertibleSheaf.pullback p₁).obj M) (fieldPullbackSectionTuple p₁ M s)) g) := by
  have : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
    smooth_baseChange_over A g K f
  exact bijective_cohomology_dualEval_top_abelianScheme_field K (A.baseChange f) g _ _ hs

/-- **Link 5 Fiber Wrapper (4')**: fiber `H^g(A_K, δ_d^∨)` bijectivity from `finrank = d` and
`LinearIndependent`. -/
theorem bijective_cohomology_dualEval_top_fiber_of_linearIndependent {S : Scheme.{0}}
    (A : AbelianScheme S) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme) {d : ℕ} (s : Fin d → Γ(M.obj, ⊤))
    (K : Type) [Field K] (f : Spec (.of K) ⟶ S)
    (hdim : let p₁ : (A.baseChange f).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
      let M_K := (InvertibleSheaf.pullback p₁).obj M
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      Module.finrank K (Cohomology M_K.obj 0) = d)
    (hlin : let p₁ : (A.baseChange f).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
      let M_K := (InvertibleSheaf.pullback p₁).obj M
      let s_K := fieldPullbackSectionTuple p₁ M s
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      LinearIndependent K fun i : Fin d ↦
        (cohomologyZeroBaseLinearEquiv K (A.baseChange f).toScheme M_K.obj).symm (s_K i)) :
    let p₁ : (A.baseChange f).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
    Function.Bijective (cohomologyMap (fieldKoszulDualEvalMap
      ((InvertibleSheaf.pullback p₁).obj M) (fieldPullbackSectionTuple p₁ M s)) g) := by
  have : SmoothOfRelativeDimension g (A.baseChange f).toOver.hom :=
    smooth_baseChange_over A g K f
  exact bijective_cohomology_dualEval_top_abelianScheme_field_of_linearIndependent
    K (A.baseChange f) g _ _ hdim hlin

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
