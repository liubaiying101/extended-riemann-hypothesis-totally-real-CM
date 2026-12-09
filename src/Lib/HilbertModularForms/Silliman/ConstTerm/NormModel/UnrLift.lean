module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.UnrCompositum
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Tensor-Product Algebra Lift Helper (`UnrLift`)

Constructs `unrLiftHom : K(Y_tame_unr U c) ⊗[K(M.Y c)] E →ₐ[K(Y_tame_unr U c)] unrCompositum U c E`
and its `tmul` evaluation lemma `unrLiftHom_tmul`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section UnrLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Canonical `K(Y_tame_unr U c)`-algebra homomorphism from `K(Y_tame_unr U c) ⊗[K(M.Y c)] E`
into `unrCompositum U c E`. -/
def unrLiftHom (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (E : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      IntermediateField (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)))
    [hfin : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      FiniteDimensional (U.G.Y c).functionField ↥E] :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
      (qExp_Y_glob U.G c).toAlgebra
    letI : Algebra (U.G.Y c).functionField (Y_tame_unr U c).functionField := yGlobAlgUnrFF U c
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    ((Y_tame_unr U c).functionField ⊗[(U.G.Y c).functionField] ↥E) →ₐ[(Y_tame_unr U c).functionField]
      ↥(unrCompositum U c E) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
  letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (U.G.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  letI : Algebra (U.G.Y c).functionField (Y_tame_unr U c).functionField := yGlobAlgUnrFF U c
  letI : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  have : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  letI : Algebra (U.G.Y c).functionField ↥(unrCompositum U c E) :=
    ((algebraMap (Y_tame_unr U c).functionField ↥(unrCompositum U c E)).comp
      (dominantFunctionFieldMap (prY_tame_unr U c)).hom).toAlgebra
  haveI : IsScalarTower (U.G.Y c).functionField (Y_tame_unr U c).functionField
      ↥(unrCompositum U c E) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let f₂ : ↥E →ₐ[(U.G.Y c).functionField] ↥(unrCompositum U c E) :=
    { toFun := fun e ↦ ⟨ι_unr U c e.1, mem_unrCompositum_of_mem U c e⟩
      map_one' := Subtype.ext (ι_unr U c).map_one
      map_mul' := fun a b ↦ Subtype.ext ((ι_unr U c).map_mul a.1 b.1)
      map_zero' := Subtype.ext (ι_unr U c).map_zero
      map_add' := fun a b ↦ Subtype.ext ((ι_unr U c).map_add a.1 b.1)
      commutes' := fun y ↦ Subtype.ext <| by
        change ι_unr U c (qExp_Y_glob U.G c y) =
          qExp_tame_unr U c ((dominantFunctionFieldMap (prY_tame_unr U c)).hom y)
        exact (qExp_tame_unr_prY U c y).symm }
  Algebra.TensorProduct.lift (Algebra.ofId (Y_tame_unr U c).functionField _) f₂
    (fun _ _ ↦ Commute.all _ _)

lemma unrLiftHom_tmul (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (E : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      IntermediateField (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)))
    [hfin : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      FiniteDimensional (U.G.Y c).functionField ↥E]
    (y : letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
      letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
        @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
      (Y_tame_unr U c).functionField)
    (e : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      ↥E) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
      (qExp_Y_glob U.G c).toAlgebra
    letI : Algebra (U.G.Y c).functionField (Y_tame_unr U c).functionField := yGlobAlgUnrFF U c
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    (unrLiftHom U c E (y ⊗ₜ[(U.G.Y c).functionField] e)).1 =
      qExp_tame_unr U c y * ι_unr U c e.1 := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IrreducibleSpace ↥(Y_tame_unr U c) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  let : Algebra (U.G.Y c).functionField (Y_tame_unr U c).functionField := yGlobAlgUnrFF U c
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  have : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  let : Algebra (U.G.Y c).functionField ↥(unrCompositum U c E) :=
    ((algebraMap (Y_tame_unr U c).functionField ↥(unrCompositum U c E)).comp
      (dominantFunctionFieldMap (prY_tame_unr U c)).hom).toAlgebra
  have : IsScalarTower (U.G.Y c).functionField (Y_tame_unr U c).functionField
      ↥(unrCompositum U c E) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  dsimp only [unrLiftHom]
  erw [Algebra.TensorProduct.lift_tmul]
  rfl

end UnrLift

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
