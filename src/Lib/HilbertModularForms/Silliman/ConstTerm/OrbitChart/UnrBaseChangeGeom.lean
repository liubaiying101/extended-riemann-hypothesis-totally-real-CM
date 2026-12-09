module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExpHelpers
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
import Mathlib.Tactic.Lemma

/-!
# Geometry of `O_unr`-Base Changes (`UnrBaseChangeGeom`)

Flatness and dominance of `pullback.fst sX (gUnr U)` for integral `X` over `Spec U.G.OGlob`, and
affine preimages containing the generic point.
-/
@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section UnrBaseChangeGeom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Base change `pullback.fst sX (gUnr U) : pullback sX (gUnr U) ⟶ X` is flat. -/
theorem flat_pullbackFst_gUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {X : Scheme.{0}} (sX : X ⟶ Spec (.of U.G.OGlob)) :
    Flat (pullback.fst sX (gUnr U)) := by
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  have : Flat (gUnr U) := Flat.SpecMap_iff.mpr U.S.flat_toUnr
  exact MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback sX (gUnr U)).flip inferInstance

/-- Base change `pullback.fst sX (gUnr U)` between integral schemes is dominant. -/
theorem isDominant_pullbackFst_gUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob))
    [AlgebraicGeometry.IsIntegral (pullback sX (gUnr U))] :
    IsDominant (pullback.fst sX (gUnr U)) := by
  have : Flat (pullback.fst sX (gUnr U)) := flat_pullbackFst_gUnr U sX
  obtain ⟨y₀⟩ := (inferInstance : Nonempty ↥(pullback sX (gUnr U) : Scheme.{0}))
  obtain ⟨z, -, hzf⟩ := Flat.generalizingMap (pullback.fst sX (gUnr U))
    (genericPoint_specializes (pullback.fst sX (gUnr U) y₀))
  have hgen : pullback.fst sX (gUnr U) (genericPoint (pullback sX (gUnr U) : Scheme.{0})) = genericPoint X := by
    have hsp : pullback.fst sX (gUnr U) (genericPoint (pullback sX (gUnr U) : Scheme.{0})) ⤳ genericPoint X :=
      hzf ▸ (genericPoint_specializes z).map (pullback.fst sX (gUnr U)).continuous
    refine ((genericPoint_spec X).eq ?_).symm
    rw [isGenericPoint_def]
    have hsub : closure {genericPoint X} ⊆
        closure {pullback.fst sX (gUnr U) (genericPoint (pullback sX (gUnr U) : Scheme.{0}))} :=
      closure_minimal (Set.singleton_subset_iff.mpr (hsp.mem_closed isClosed_closure (subset_closure rfl)))
        isClosed_closure
    rw [(genericPoint_spec X), Set.univ_subset_iff] at hsub
    exact hsub
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset
    (closure_mono (Set.singleton_subset_iff.mpr ⟨genericPoint (pullback sX (gUnr U) : Scheme.{0}), hgen⟩))
    (genericPoint_spec X))⟩

/-- Preimage of an affine open containing `genericPoint X` under `pullback.fst sX (gUnr U)` is
affine and contains `genericPoint (pullback sX (gUnr U) : Scheme.{0})`. -/
lemma isAffineOpen_and_mem_pullback_gUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob))
    [AlgebraicGeometry.IsIntegral (pullback sX (gUnr U))]
    (W : X.Opens) (hW : IsAffineOpen W) (hηW : genericPoint X ∈ W) :
    IsAffineOpen (pullback.fst sX (gUnr U) ⁻¹ᵁ W) ∧
      genericPoint (pullback sX (gUnr U) : Scheme.{0}) ∈ pullback.fst sX (gUnr U) ⁻¹ᵁ W := by
  have : IsDominant (pullback.fst sX (gUnr U)) := isDominant_pullbackFst_gUnr U sX
  have : IsAffineHom (pullback.fst sX (gUnr U)) := by
    let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    exact isAffineHom_bcFst sX (R' := U.S.OUnr)
  refine ⟨hW.preimage (pullback.fst sX (gUnr U)), ?_⟩
  change pullback.fst sX (gUnr U) (genericPoint (pullback sX (gUnr U) : Scheme.{0})) ∈ W
  rw [genericPoint_map_of_isDominant (pullback.fst sX (gUnr U))]
  exact hηW

end UnrBaseChangeGeom

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
