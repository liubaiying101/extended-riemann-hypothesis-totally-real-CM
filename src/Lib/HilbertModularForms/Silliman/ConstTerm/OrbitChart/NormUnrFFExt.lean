module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.NormUnrBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.UnrBaseChangeGeom
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExpHelpers
import Mathlib.Tactic.HaveI

/-!
# Function-Field Extensionality on `normUnr U sX` (`NormUnrFFExt`)

1. `surjective_selfNorm_functionFieldMap`: `K(X) → K(selfNorm X)` is bijective.
2. `normUnr_functionField_ext`: two ring homs out of `K(normUnr U sX)` agree as soon as they agree
   on the images of sections `t ∈ Γ(X, V)` of one affine open `V ∋ η_X` and on `O_unr`-constants.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section NormUnrFFExt

/-- `dominantFunctionFieldMap (selfNormTo X)` is surjective (normalization in `K(X)`). -/
theorem surjective_selfNorm_functionFieldMap (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] :
    Function.Surjective (dominantFunctionFieldMap (selfNormTo X)).hom := fun y ↦
  ⟨(normFunctionFieldHom X X.functionField).hom y,
    (normFunctionFieldHom X X.functionField).hom.injective
      ((normFunctionFieldHom_commutes X X.functionField _).trans
        (by rw [Algebra.algebraMap_self, RingHom.id_apply]))⟩

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Ring homs out of `K(normUnr U sX)` are determined by sections of one affine open of `X`
containing `η_X` and by `O_unr`-constants. -/
theorem normUnr_functionField_ext (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob))
    [AlgebraicGeometry.IsIntegral (normUnr U sX)]
    {V : X.Opens} (hV : IsAffineOpen V) (hηV : genericPoint X ∈ V)
    {R : Type} [Field R] (f₁ f₂ : (normUnr U sX).functionField →+* R)
    (h₁ : letI : IsDominant (normUnrToNorm U sX) := isDominant_pullbackFst_gUnr U _
      letI : Nonempty V := ⟨⟨genericPoint X, hηV⟩⟩
      ∀ t : Γ(X, V),
        f₁ ((dominantFunctionFieldMap (normUnrToNorm U sX)).hom
          ((dominantFunctionFieldMap (selfNormTo X)).hom ((X.germToFunctionField V).hom t))) =
        f₂ ((dominantFunctionFieldMap (normUnrToNorm U sX)).hom
          ((dominantFunctionFieldMap (selfNormTo X)).hom ((X.germToFunctionField V).hom t))))
    (h₂ : ∀ r : U.S.OUnr,
      f₁ (toStalkO (normUnrBase U sX) (genericPoint (normUnr U sX)) r) =
        f₂ (toStalkO (normUnrBase U sX) (genericPoint (normUnr U sX)) r)) :
    f₁ = f₂ := by
  let _ : Nonempty V := ⟨⟨genericPoint X, hηV⟩⟩
  let Y := selfNorm X
  let sY : Y ⟶ Spec (.of U.G.OGlob) := selfNormTo X ≫ sX
  have _ : IsDominant (normUnrToNorm U sX) := isDominant_pullbackFst_gUnr U sY
  let e := (dominantFunctionFieldMap (selfNormTo X)).hom
  let d := (dominantFunctionFieldMap (normUnrToNorm U sX)).hom
  -- Step 1: `f₁ ∘ d = f₂ ∘ d` on `K(selfNorm X)`.
  have hY : f₁.comp d = f₂.comp d := by
    let _ : Algebra Γ(X, V) X.functionField := (X.germToFunctionField V).hom.toAlgebra
    have _ : IsFractionRing Γ(X, V) X.functionField :=
      functionField_isFractionRing_of_isAffineOpen X V hV
    have hX : (f₁.comp d).comp e = (f₂.comp d).comp e :=
      IsFractionRing.ringHom_ext (A := Γ(X, V)) fun t ↦ h₁ t
    refine RingHom.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := surjective_selfNorm_functionFieldMap X y
    exact RingHom.congr_fun hX x
  -- Step 2: the affine chart `W' = selfNormTo ⁻¹ᵁ V` of `selfNorm X` and its base change.
  let W' : Y.Opens := selfNormTo X ⁻¹ᵁ V
  have hW' : IsAffineOpen W' := hV.preimage (selfNormTo X)
  have hηW' : genericPoint Y ∈ W' := by
    change selfNormTo X (genericPoint Y) ∈ V
    rwa [(selfNormTo X).genericPoint_eq_of_isDominant]
  obtain ⟨hW'', hηW''⟩ := isAffineOpen_and_mem_pullback_gUnr U sY W' hW' hηW'
  let W'' := pullback.fst sY (gUnr U) ⁻¹ᵁ W'
  let _ : Nonempty W'' := ⟨⟨_, hηW''⟩⟩
  let _ : Algebra Γ(normUnr U sX, W'') (normUnr U sX).functionField :=
    ((normUnr U sX).germToFunctionField W'').hom.toAlgebra
  have _ : IsFractionRing Γ(normUnr U sX, W'') (normUnr U sX).functionField :=
    functionField_isFractionRing_of_isAffineOpen (normUnr U sX) W'' hW''
  refine IsFractionRing.ringHom_ext (A := Γ(normUnr U sX, W'')) fun a ↦ ?_
  let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  have hchart := ringHom_eq_of_bcChart sY (R' := U.S.OUnr) hW'
    (f := f₁.comp ((normUnr U sX).germToFunctionField W'').hom)
    (g := f₂.comp ((normUnr U sX).germToFunctionField W'').hom) (fun s ↦ by
      have hg : ((normUnr U sX).germToFunctionField W'').hom ((pullback.fst sY (gUnr U)).app W' s) =
          d ((Y.germToFunctionField W').hom s) :=
        (ConcreteCategory.congr_hom
          (germToFunctionField_comp_dominantFunctionFieldMap (normUnrToNorm U sX) W') s).symm
      change f₁ (((normUnr U sX).germToFunctionField W'').hom ((pullback.fst sY (gUnr U)).app W' s)) =
        f₂ (((normUnr U sX).germToFunctionField W'').hom ((pullback.fst sY (gUnr U)).app W' s))
      rw [hg]; exact RingHom.congr_fun hY _) (fun r ↦ by
      have hr := germ_toOpenO_eq_toStalkO (pullback.snd sY (gUnr U)) W'' hηW'' r
      change f₁ (((normUnr U sX).germToFunctionField W'').hom
          (toOpenO (pullback.snd sY (gUnr U)) W'' r)) =
        f₂ (((normUnr U sX).germToFunctionField W'').hom (toOpenO (pullback.snd sY (gUnr U)) W'' r))
      rw [hr]; exact h₂ r)
  exact RingHom.congr_fun hchart a

end NormUnrFFExt

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
