module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RMConcreteFamilyGoodArc
public import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactDef
import Lib.RingTheory.Jacobson.Int
import Mathlib.Tactic.ByContra

/-!
# Proof of `RMBadReductionCusp` from the Four Reduction Interfaces

Combines `I_GA`, `I_Dich`, `I_D5`, and `I_GR` with the Jacobson closed-point principle
(`Lib.RingTheory.Jacobson.exists_isClosed_singleton_mem_of_locallyClosed`) and
`RMGoodReductionArcProp` to prove `RMBadReductionCusp X π`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Discharges `RMBadReductionCusp X π` from the four pillar interfaces `I_GA`, `I_Dich`, `I_D5`,
and `I_GR` together with `RMGoodReductionArcProp X`. -/
theorem rmBadReductionCusp_of_interfaces
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Countable O]
    [Algebra.FiniteType ℤ O]
    {ιO : O →+* ℂ} (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (hX : RMGoodReductionArcProp X)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hGA : I_GA X)
    (hDich : I_Dich X)
    (hD5 : I_D5 X π)
    (hGR : I_GR X) :
    RMBadReductionCusp X π := by
  have _ := hπ
  intro z hzU
  by_contra hzC
  let Bad : Set C.scheme.left :=
    (X.U_ab : Set C.scheme.left)ᶜ ∩ π.left ⁻¹' (rmCuspLocus C0)ᶜ
  have hBad_lc : IsLocallyClosed Bad :=
    X.U_ab.isOpen.isClosed_compl.isLocallyClosed.inter
      ((isClosed_rmCuspLocus C0).isOpen_compl.preimage π.left.continuous).isLocallyClosed
  have : IsProper C.scheme.hom :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).1
  obtain ⟨z₀, ⟨hz₀U, hz₀C⟩, hz₀_cl⟩ :=
    Lib.RingTheory.Jacobson.exists_isClosed_singleton_mem_of_locallyClosed
      C.scheme.hom hBad_lc ⟨z, hzU, hzC⟩
  obtain ⟨γ⟩ := hGA z₀ hz₀_cl hz₀U
  rcases hDich z₀ γ with hgood | htoric
  · have hG := hGR z₀ γ hgood
    let f : CommRingCat.of O ⟶ CommRingCat.of γ.v.valuationSubring :=
      Spec.preimage (γ.valArc ≫ C.scheme.hom)
    have hu : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : γ.v.valuationSubring) := by
      simpa only [map_natCast] using hT.map f.hom
    obtain ⟨u, hu_eq⟩ := hu
    have hu_val : ((u : γ.v.valuationSubring) : ℂ) =
        (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) := by
      exact_mod_cast hu_eq
    have hle : γ.v (Nat.card (RMLevelIndex P e (r * r * n))) ≤ 1 := by
      rw [← hu_val]
      exact (Valuation.mem_valuationSubring_iff γ.v _).mp u.1.2
    have hge : 1 ≤ γ.v (Nat.card (RMLevelIndex P e (r * r * n))) := by
      have hmul : (((u⁻¹ : γ.v.valuationSubringˣ) : γ.v.valuationSubring) : ℂ) *
          (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) = 1 := by
        rw [← hu_val]
        exact_mod_cast congrArg Subtype.val u.inv_val
      calc (1 : NNReal) = γ.v 1 := (map_one γ.v).symm
        _ = γ.v (((u⁻¹ : γ.v.valuationSubringˣ) : γ.v.valuationSubring) : ℂ) *
            γ.v (Nat.card (RMLevelIndex P e (r * r * n))) := by rw [← hmul, map_mul]
        _ ≤ 1 * γ.v (Nat.card (RMLevelIndex P e (r * r * n))) :=
          mul_le_mul_of_nonneg_right
            ((Valuation.mem_valuationSubring_iff γ.v _).mp u⁻¹.1.2) zero_le
        _ = γ.v (Nat.card (RMLevelIndex P e (r * r * n))) := one_mul _
    have hvT : γ.v (Nat.card (RMLevelIndex P e (r * r * n))) = 1 := le_antisymm hle hge
    have hlands : LandsIn γ.valArc X.U_ab :=
      hX X.τ₀ hG hvT γ.valArc γ.specMap_comp_valArc
    exact hz₀U (γ.valArc_closed ▸ hlands (Set.mem_univ (IsLocalRing.closedPoint γ.v.valuationSubring)))
  · exact hz₀C (hD5 z₀ γ htoric)

/-- Discharges the Fix-B1 augmented target `RMBadReductionCuspAug X C_aug` from the augmented
pillar interfaces `I_GA_aug`, `I_Dich`, `I_D5_aug`, and `I_GR_aug` together with
`RMGoodReductionArcProp X`. -/
theorem rmBadReductionCusp_aug_of_interfaces
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Countable O]
    [Algebra.FiniteType ℤ O]
    {ιO : O →+* ℂ} (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (hX : RMGoodReductionArcProp X)
    (C_aug : RMAugLevelClosure C C0)
    (hGA : I_GA_aug X C_aug)
    (hDich : I_Dich X)
    (hD5 : I_D5_aug X C_aug)
    (hGR : I_GR_aug X C_aug) :
    RMBadReductionCuspAug X C_aug := by
  intro z hzU
  by_contra hzC
  let Bad : Set C_aug.scheme.left :=
    (rmAugOpenAbelianLocus X C_aug : Set C_aug.scheme.left)ᶜ ∩
      (rmAugProjNull C_aug).left ⁻¹' (rmAugCuspLocus C0)ᶜ
  have hBad_lc : IsLocallyClosed Bad :=
    (rmAugOpenAbelianLocus X C_aug).isOpen.isClosed_compl.isLocallyClosed.inter
      ((isClosed_rmAugCuspLocus C0).isOpen_compl.preimage
        (rmAugProjNull C_aug).left.continuous).isLocallyClosed
  have : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
  obtain ⟨z₀, ⟨hz₀U, hz₀C⟩, hz₀_cl⟩ :=
    Lib.RingTheory.Jacobson.exists_isClosed_singleton_mem_of_locallyClosed
      C_aug.scheme.hom hBad_lc ⟨z, hzU, hzC⟩
  obtain ⟨γ⟩ := hGA z₀ hz₀_cl hz₀U
  rcases hDich ((rmAugProj1 C_aug).left z₀) γ.toBase with hgood | htoric
  · have hG := hGR z₀ γ hgood
    let f : CommRingCat.of O ⟶ CommRingCat.of γ.v.valuationSubring :=
      Spec.preimage (γ.toBase.valArc ≫ C.scheme.hom)
    have hu : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : γ.v.valuationSubring) := by
      simpa only [map_natCast] using hT.map f.hom
    obtain ⟨u, hu_eq⟩ := hu
    have hu_val : ((u : γ.v.valuationSubring) : ℂ) =
        (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) := by
      exact_mod_cast hu_eq
    have hle : γ.v (Nat.card (RMLevelIndex P e (r * r * n))) ≤ 1 := by
      rw [← hu_val]
      exact (Valuation.mem_valuationSubring_iff γ.v _).mp u.1.2
    have hge : 1 ≤ γ.v (Nat.card (RMLevelIndex P e (r * r * n))) := by
      have hmul : (((u⁻¹ : γ.v.valuationSubringˣ) : γ.v.valuationSubring) : ℂ) *
          (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) = 1 := by
        rw [← hu_val]
        exact_mod_cast congrArg Subtype.val u.inv_val
      calc (1 : NNReal) = γ.v 1 := (map_one γ.v).symm
        _ = γ.v (((u⁻¹ : γ.v.valuationSubringˣ) : γ.v.valuationSubring) : ℂ) *
            γ.v (Nat.card (RMLevelIndex P e (r * r * n))) := by rw [← hmul, map_mul]
        _ ≤ 1 * γ.v (Nat.card (RMLevelIndex P e (r * r * n))) :=
          mul_le_mul_of_nonneg_right
            ((Valuation.mem_valuationSubring_iff γ.v _).mp u⁻¹.1.2) zero_le
        _ = γ.v (Nat.card (RMLevelIndex P e (r * r * n))) := one_mul _
    have hvT : γ.v (Nat.card (RMLevelIndex P e (r * r * n))) = 1 := le_antisymm hle hge
    have hlands : LandsIn γ.toBase.valArc X.U_ab :=
      hX X.τ₀ hG hvT γ.toBase.valArc γ.toBase.specMap_comp_valArc
    have hmem : (rmAugProj1 C_aug).left z₀ ∈ X.U_ab :=
      γ.toBase.valArc_closed ▸ hlands (Set.mem_univ (IsLocalRing.closedPoint γ.v.valuationSubring))
    exact hz₀U hmem
  · exact hz₀C (hD5 z₀ γ htoric)

end Lib.HilbertModularForms.Geometry.Engine
