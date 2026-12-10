module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.UnrLinearDisjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Unramified Compositum Subfield Constructor (`UnrCompositum`)

Constructs `unrCompositum U c E` inside `Frac(FormalQSeries F (M_lev U c) (KUnr U))`
over `(Y_tame_unr U c).functionField` for any finite-dimensional `E / K(M.Y c)`,
along with finite dimensionality and monotonicity.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section UnrCompositum

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `K(M.Y c)`-algebra structure on `K(Y_tame_unr U c)` via `dominantFunctionFieldMap (prY_tame_unr U c)`. -/
@[instance_reducible]
def yGlobAlgUnrFF (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
    Algebra (U.G.Y c).functionField (Y_tame_unr U c).functionField :=
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IrreducibleSpace ↥(Y_tame_unr U c) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
  have : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  (dominantFunctionFieldMap (prY_tame_unr U c)).hom.toAlgebra

/-- `K(Y_tame_unr U c)`-linear span map for a basis `bE` of `E / K(M.Y c)`. -/
def unrSpanMap (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    {E : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      IntermediateField (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob))}
    {ι : Type*} [Fintype ι]
    (bE : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      Module.Basis ι (U.G.Y c).functionField ↥E) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    (ι → (Y_tame_unr U c).functionField) →ₗ[(Y_tame_unr U c).functionField]
      FractionRing (FormalQSeries F (M_lev U c) (KUnr U)) :=
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  { toFun := fun f ↦ ∑ i, qExp_tame_unr U c (f i) * ι_unr U c (bE i).1
    map_add' := fun f g ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.add_apply, (qExp_tame_unr U c).map_add, add_mul]
    map_smul' := fun y f ↦ by
      change (∑ i, qExp_tame_unr U c (y * f i) * ι_unr U c (bE i).1) =
        qExp_tame_unr U c y * ∑ i, qExp_tame_unr U c (f i) * ι_unr U c (bE i).1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(qExp_tame_unr U c).map_mul, mul_assoc] }

lemma iota_mem_range_unrSpanMap (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F)
    {E : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      IntermediateField (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob))}
    {ι : Type*} [Fintype ι]
    (bE : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      Module.Basis ι (U.G.Y c).functionField ↥E)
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
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    ι_unr U c e.1 ∈ LinearMap.range (unrSpanMap U c bE) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  have : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  refine ⟨fun i ↦ (dominantFunctionFieldMap (prY_tame_unr U c)).hom (bE.repr e i), ?_⟩
  have he : e.1 = ∑ i, qExp_Y_glob U.G c (bE.repr e i) * (bE i).1 := by
    have hsum : e = ∑ i, (bE.repr e i) • bE i := (bE.sum_repr e).symm
    conv_lhs => rw [hsum]
    rw [IntermediateField.coe_sum]
    rfl
  dsimp only [unrSpanMap, LinearMap.coe_mk, AddHom.coe_mk]
  conv_rhs => rw [he, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(ι_unr U c).map_mul]
  congr 1
  exact qExp_tame_unr_prY U c (bE.repr e i)

/-- Compositum intermediate field `K(Y_tame_unr U c) · ι_unr(E)` inside
`Frac(FormalQSeries F (M_lev U c) (KUnr U))`. -/
def unrCompositum (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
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
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    IntermediateField (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  letI : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  have : Module.Free (U.G.Y c).functionField ↥E := Module.Free.of_divisionRing _ _
  let bE := Module.finBasis (U.G.Y c).functionField ↥E
  let V := LinearMap.range (unrSpanMap U c bE)
  have h1 : (1 : FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) ∈ V := by
    simpa only [OneMemClass.coe_one, map_one] using iota_mem_range_unrSpanMap U c bE 1
  have hmul : ∀ {x y}, x ∈ V → y ∈ V → x * y ∈ V := fun {x y} hx hy ↦ by
    obtain ⟨fx, rfl⟩ := hx
    obtain ⟨fy, rfl⟩ := hy
    change (∑ i, qExp_tame_unr U c (fx i) * ι_unr U c (bE i).1) *
        (∑ j, qExp_tame_unr U c (fy j) * ι_unr U c (bE j).1) ∈ V
    rw [Finset.sum_mul]
    refine V.sum_mem fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine V.sum_mem fun j _ ↦ ?_
    have hterm : (qExp_tame_unr U c (fx i) * ι_unr U c (bE i).1) *
          (qExp_tame_unr U c (fy j) * ι_unr U c (bE j).1) =
        (fx i * fy j) • ι_unr U c (bE i * bE j : ↥E).1 := by
      change _ = qExp_tame_unr U c (fx i * fy j) * ι_unr U c ((bE i).1 * (bE j).1)
      rw [(qExp_tame_unr U c).map_mul, (ι_unr U c).map_mul]; ring
    rw [hterm]
    exact V.smul_mem _ (iota_mem_range_unrSpanMap U c bE (bE i * bE j))
  have : FiniteDimensional (Y_tame_unr U c).functionField
      (Fin (Module.finrank (U.G.Y c).functionField ↥E) → (Y_tame_unr U c).functionField) :=
    Module.Finite.pi
  have : FiniteDimensional (Y_tame_unr U c).functionField ↥V :=
    Module.Finite.range (unrSpanMap U c bE)
  have hinv : ∀ {x}, x ∈ V → x⁻¹ ∈ V := fun {x} hx ↦ by
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact V.zero_mem
    let mulX : ↥V →ₗ[(Y_tame_unr U c).functionField] ↥V :=
      { toFun := fun v ↦ ⟨x * v.1, hmul hx v.2⟩
        map_add' := fun u v ↦ Subtype.ext (mul_add x u.1 v.1)
        map_smul' := fun r v ↦ Subtype.ext (mul_left_comm x _ v.1) }
    have hinj : Function.Injective mulX := fun u v huv ↦ Subtype.ext <|
      mul_left_cancel₀ hx0 (congrArg Subtype.val huv)
    obtain ⟨w, hw⟩ := (LinearMap.surjective_of_injective hinj) ⟨1, h1⟩
    have hwinv : x⁻¹ = w.1 := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hw)
    rw [hwinv]; exact w.2
  { carrier := V
    mul_mem' := hmul
    one_mem' := h1
    add_mem' := fun hx hy ↦ V.add_mem hx hy
    zero_mem' := V.zero_mem
    algebraMap_mem' := fun y ↦ by
      have hy : algebraMap (Y_tame_unr U c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) y = y • 1 := by
        rw [Algebra.smul_def, mul_one]
      rw [hy]
      exact V.smul_mem y h1
    inv_mem' := fun {x} hx ↦ hinv hx }

lemma finiteDimensional_unrCompositum (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F)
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
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    FiniteDimensional (Y_tame_unr U c).functionField ↥(unrCompositum U c E) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  have : Module.Free (U.G.Y c).functionField ↥E := Module.Free.of_divisionRing _ _
  have : FiniteDimensional (Y_tame_unr U c).functionField
      (Fin (Module.finrank (U.G.Y c).functionField ↥E) → (Y_tame_unr U c).functionField) :=
    Module.Finite.pi
  exact Module.Finite.range (unrSpanMap U c (Module.finBasis (U.G.Y c).functionField ↥E))

lemma mem_unrCompositum_of_mem (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    {E : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      IntermediateField (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob))}
    [hfin : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      FiniteDimensional (U.G.Y c).functionField ↥E]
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
    letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    ι_unr U c e.1 ∈ unrCompositum U c E := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  have : Module.Free (U.G.Y c).functionField ↥E := Module.Free.of_divisionRing _ _
  exact iota_mem_range_unrSpanMap U c (Module.finBasis (U.G.Y c).functionField ↥E) e

lemma unrCompositum_mono (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    {E₁ E₂ : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      IntermediateField (U.G.Y c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob))}
    [hfin₁ : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      FiniteDimensional (U.G.Y c).functionField ↥E₁]
    [hfin₂ : letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
      letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
      letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
      letI : Algebra (U.G.Y c).functionField
          (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
        (qExp_Y_glob U.G c).toAlgebra
      FiniteDimensional (U.G.Y c).functionField ↥E₂]
    (hE : E₁ ≤ E₂) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    unrCompositum U c E₁ ≤ unrCompositum U c E₂ := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    (qExp_Y_glob U.G c).toAlgebra
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  intro x hx
  have : Module.Free (U.G.Y c).functionField ↥E₁ := Module.Free.of_divisionRing _ _
  let b₁ := Module.finBasis (U.G.Y c).functionField ↥E₁
  change x ∈ LinearMap.range (unrSpanMap U c b₁) at hx
  obtain ⟨f, rfl⟩ := hx
  change (∑ i, qExp_tame_unr U c (f i) * ι_unr U c (b₁ i).1) ∈ unrCompositum U c E₂
  refine (unrCompositum U c E₂).sum_mem fun i _ ↦ (unrCompositum U c E₂).mul_mem
    ((unrCompositum U c E₂).algebraMap_mem (f i)) ?_
  exact mem_unrCompositum_of_mem U c ⟨(b₁ i).1, hE (b₁ i).2⟩

end UnrCompositum

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
