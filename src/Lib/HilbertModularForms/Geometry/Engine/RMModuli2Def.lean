module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientGlue
public import Lib.HilbertModularForms.Geometry.Engine.RMShiftedTwoTorsionAction
import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientUniversal

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
open scoped nonZeroDivisors NumberField MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

def rmShiftedAct (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    (rmShiftedTwoTorsion Xsh).carrier ⟶ Xsh.U_sh.toScheme :=
  (exists_rmShiftedTwoTorsion_equivRel Xsh).choose

/-- The forgetful moduli scheme `rmModuli2 := U♯ / A_{U♯}[2]` over `Spec O`. -/
def rmModuli2 (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) : Scheme.{0} :=
  letI : IsEquivalenceRelation (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh) :=
    (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.1
  letI := (rmShiftedTwoTorsion Xsh).finite
  letI := (rmShiftedTwoTorsion Xsh).flat
  letI := (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
  relQuotient (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh)

/-- Finite locally free quotient projection `π : U♯ ⟶ rmModuli2`. -/
def rmModuli2π (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    Xsh.U_sh.toScheme ⟶ rmModuli2 Xsh :=
  letI : IsEquivalenceRelation (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh) :=
    (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.1
  letI := (rmShiftedTwoTorsion Xsh).finite
  letI := (rmShiftedTwoTorsion Xsh).flat
  letI := (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
  have hcov : HasRelStableAffineCover (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh) :=
    (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.2.1
  relQuotientπ hcov

/-- `rmModuli2π` is finite, flat, surjective, LFP, has constant finrank `2 ^ (2 * [F : ℚ])`, and
`rmModuli2` admits a unique structure morphism `rmModuli2 ⟶ Spec O`. -/
theorem rmModuli2_quotient_props (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    IsFinite (rmModuli2π Xsh) ∧ Flat (rmModuli2π Xsh) ∧ Surjective (rmModuli2π Xsh) ∧
      LocallyOfFinitePresentation (rmModuli2π Xsh) ∧
      IsKernelPair (rmModuli2π Xsh) (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh) ∧
      (∀ x : Xsh.U_sh.toScheme,
        (rmModuli2π Xsh).finrank (rmModuli2π Xsh x) = 2 ^ (2 * Module.finrank ℚ F)) ∧
      ∃! toBase : rmModuli2 Xsh ⟶ Spec (.of O),
        rmModuli2π Xsh ≫ toBase = Xsh.U_sh.ι ≫ Csh.scheme.hom := by
  have hex := (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec
  have hrel : IsEquivalenceRelation (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh) := hex.2.1
  have := (rmShiftedTwoTorsion Xsh).finite; have := (rmShiftedTwoTorsion Xsh).flat
  have := (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
  have hcov : HasRelStableAffineCover (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh) := hex.2.2.1
  refine ⟨@isFinite_relQuotientπ _ _ _ _ hrel _ _ _ hcov,
    @flat_relQuotientπ _ _ _ _ hrel _ _ _ hcov,
    @surjective_relQuotientπ _ _ _ _ hrel _ _ _ hcov,
    @locallyOfFinitePresentation_relQuotientπ _ _ _ _ hrel _ _ _ hcov,
    @isKernelPair_relQuotientπ _ _ _ _ hrel _ _ _ hcov, fun x ↦ ?_,
    @existsUnique_relQuotient_desc _ _ _ _ hrel _ _ _ hcov _ (Xsh.U_sh.ι ≫ Csh.scheme.hom) hex.1.symm⟩
  exact (@finrank_relQuotientπ_eq _ _ _ _ hrel _ _ _ hcov x).trans (hex.2.2.2.1 x)

end Lib.HilbertModularForms.Geometry.Engine
