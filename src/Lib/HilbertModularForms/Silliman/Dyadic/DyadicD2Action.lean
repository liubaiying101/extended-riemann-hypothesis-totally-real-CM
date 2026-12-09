module

public import Lib.HilbertModularForms.Silliman.DyadicHiAlgHelper
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.PowerSeriesNormal
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.TypeStar

/-!
# Galois action on dyadic character evaluations

Glue for instantiating `exists_invariant_dvr_functional`:
- `isPGroup_units_zmod_two_pow`: `(ZMod (2 ^ b))ˣ` is a `2`-group;
- `finite_residueField_of_padic`, `charP_two_residueField_of_padic`: the residue field of a DVR
  finite over `ℤ_[2]` is finite of characteristic `2`;
- `dyadicCharAction`: a group acting on `H/F` through `ρ` acts on `dyadicHiChars D O' → K` by
  `(g • v) χ = χ (ρ g) * v χ`, and this action preserves the image of `dyadicHiJointEvalK`
  (`dyadicCharAction_mem_range`).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open IsLocalRing Lib.BrumerStark
open scoped MonoidAlgebra AlgebraMonoidAlgebra IsMulCommutative

/-- The unit group of `ZMod (2 ^ b)` is a `2`-group. -/
theorem isPGroup_units_zmod_two_pow (b : ℕ) : IsPGroup 2 (ZMod (2 ^ b))ˣ := by
  have : NeZero (2 ^ b) := ⟨pow_ne_zero b two_ne_zero⟩
  refine IsPGroup.of_card (n := b - 1) ?_
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rcases b with _ | n
  · simp
  · rw [Nat.totient_prime_pow_succ Nat.prime_two]
    simp

section ResidueField

variable (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[2] O']
  [Module.Finite ℤ_[2] O']

/-- The residue field of a DVR finite over `ℤ_[2]` is finite. -/
theorem finite_residueField_of_padic : Finite (ResidueField O') := by
  have : FaithfulSMul ℤ_[2] O' := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Ribet.algebraMap_padicInt_injective_of_dvr (O := O'))
  exact ResidueField.finite_of_finite (R := ℤ_[2]) inferInstance

/-- The residue field of a DVR finite over `ℤ_[2]` has characteristic `2`. -/
theorem charP_two_residueField_of_padic : CharP (ResidueField O') 2 :=
  Geometry.Classical.X1.charP_residueField_of_padic O'

end ResidueField

section Action

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- The action of `G` (through `ρ : G →* Gal(H/F)`) on `dyadicHiChars D O' → FractionRing O'`
by multiplication with `χ (ρ g)` in the `χ`-coordinate. -/
def dyadicCharAction (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O']
    {G : Type*} [Group G] (ρ : G →* (H ≃ₐ[F] H)) :
    G →* Module.End O' (dyadicHiChars D O' → FractionRing O') where
  toFun g :=
    { toFun := fun v χ ↦ algebraMap O' (FractionRing O') ((χ.1 (ρ g) : O'ˣ) : O') * v χ
      map_add' := fun v w ↦ funext fun χ ↦ by simp [mul_add]
      map_smul' := fun r v ↦ funext fun χ ↦ by
        simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply]
        ring }
  map_one' := by
    ext v χ
    simp
  map_mul' g h := by
    ext v χ
    simp [map_mul, mul_assoc]

theorem dyadicCharAction_apply (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O']
    {G : Type*} [Group G] (ρ : G →* (H ≃ₐ[F] H)) (g : G)
    (v : dyadicHiChars D O' → FractionRing O') (χ : dyadicHiChars D O') :
    dyadicCharAction D O' ρ g v χ =
      algebraMap O' (FractionRing O') ((χ.1 (ρ g) : O'ˣ) : O') * v χ :=
  rfl

theorem dyadicHiJointEvalK_apply (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O']
    (r : dyadicHiRingOver F H O' D.τ) (χ : dyadicHiChars D O') :
    dyadicHiJointEvalK D O' r χ = algebraMap O' (FractionRing O') (dyadicHiEval D O' χ r) :=
  rfl

/-- `dyadicCharAction` preserves the image of the joint evaluation: it is multiplication by the
group element `ρ g` in `dyadicHiRingOver F H O' D.τ`. -/
theorem dyadicCharAction_mem_range (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O']
    {G : Type*} [Group G] (ρ : G →* (H ≃ₐ[F] H)) :
    ∀ g, ∀ m ∈ LinearMap.range (dyadicHiJointEvalK D O').toLinearMap,
      dyadicCharAction D O' ρ g m ∈ LinearMap.range (dyadicHiJointEvalK D O').toLinearMap := by
  rintro g _ ⟨r, rfl⟩
  refine ⟨algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O' D.τ)
    (MonoidAlgebra.single (ρ g) (1 : ℤ)) * r, funext fun χ ↦ ?_⟩
  simp only [AlgHom.toLinearMap_apply, dyadicCharAction_apply, dyadicHiJointEvalK_apply,
    map_mul, dyadicHiEval_single, Int.cast_one, one_mul]

end Action

end Lib.HilbertModularForms.Silliman.Dyadic
