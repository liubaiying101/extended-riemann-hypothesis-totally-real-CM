module

public import Lib.AlgebraicGeometry.Degeneration.DVRCompleteExt
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReductionDischarge
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeInterface
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RMConcreteFamilyGoodArc
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.ThetaMatch
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Proof of `I_D5_aug` and `RMBadReductionCuspAug` from `PolRangeIndexLeProp`

Applies `d5_witness_dichotomy` (`ThetaMatch`) and `mem_rmAugCuspLocus_of_d5_dichotomy` (`Pullback`)
to prove:
1. `rm_I_D5_aug_of_polRangeLe`: `PolRangeIndexLeProp → I_D5_aug X C_aug` for every concrete RM
   family `X` and augmented closure `C_aug` over an arbitrary commutative ring `O`;
2. `rmBadReductionCusp_aug_of_polRangeLe`: combines `rmBadReductionCusp_aug_of_iD5`
   (`GoodReductionDischarge`) with `rm_I_D5_aug_of_polRangeLe`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti.AlgebraicGeometry
  Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section FieldTowerHelpers

private lemma algebra_isAlgebraic_of_dvrFrac_finite
    (V' E' F₁ : Type) [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E']
    [NontriviallyNormedField F₁] [na : NormedAlgebra (DVRFrac V' E') F₁]
    [hfin_mod : Module.Finite (DVRFrac V' E') F₁] [Algebra E' F₁]
    (hAlgCompat : ∀ c : E', algebraMap E' F₁ c =
      @algebraMap (DVRFrac V' E') F₁ _ _ na.toAlgebra ((WithVal.equiv (dvrValuation V' E')).symm c)) :
    Algebra.IsAlgebraic E' F₁ := by
  let _ : Algebra (DVRFrac V' E') F₁ := na.toAlgebra
  have hfin : @Algebra.IsAlgebraic (DVRFrac V' E') F₁ _ _ na.toAlgebra :=
    @Algebra.IsAlgebraic.of_finite (DVRFrac V' E') F₁ _ _ _ na.toAlgebra hfin_mod
  let e : DVRFrac V' E' ≃+* E' := WithVal.equiv (dvrValuation V' E')
  rw [Algebra.isAlgebraic_def]
  intro x
  obtain ⟨p, hp0, hpx⟩ := hfin.isAlgebraic x
  refine ⟨p.map e.toRingHom, ?_, ?_⟩
  · intro h0
    apply hp0
    ext n
    have hn := congrArg (fun q : Polynomial E' ↦ q.coeff n) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
    exact e.injective (hn.trans (map_zero e).symm)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap E' F₁).comp e.toRingHom =
        @algebraMap (DVRFrac V' E') F₁ _ _ na.toAlgebra := by
      ext c
      change algebraMap E' F₁ (e c) = @algebraMap (DVRFrac V' E') F₁ _ _ na.toAlgebra c
      rw [hAlgCompat (e c)]
      exact congrArg (@algebraMap (DVRFrac V' E') F₁ _ _ na.toAlgebra) (e.symm_apply_apply c)
    rw [hcomp]
    exact hpx

private lemma dvrToUnitBall_tower_eq
    (V V' E E' F₁ : Type) [CommRing V] [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Field E] [Field E'] [Algebra V E] [Algebra V' E'] [IsFractionRing V' E']
    [Algebra V V'] [Algebra E E'] [Algebra V E']
    [IsScalarTower V V' E'] [IsScalarTower V E E']
    [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [na : NormedAlgebra (DVRFrac V' E') F₁]
    [Algebra E' F₁] [Algebra E F₁] [IsScalarTower E E' F₁]
    (hAlgCompat : ∀ c : E', algebraMap E' F₁ c =
      @algebraMap (DVRFrac V' E') F₁ _ _ na.toAlgebra ((WithVal.equiv (dvrValuation V' E')).symm c))
    (a : V) :
    (dvrToUnitBall V' E' F₁ (algebraMap V V' a) : F₁) =
      algebraMap E F₁ (algebraMap V E a) := by
  have hcoe : (dvrToUnitBall V' E' F₁ (algebraMap V V' a) : F₁) =
      @algebraMap (DVRFrac V' E') F₁ _ _ na.toAlgebra
        ((WithVal.equiv (dvrValuation V' E')).symm (algebraMap V' E' (algebraMap V V' a))) := rfl
  rw [hcoe, ← hAlgCompat, ← IsScalarTower.algebraMap_apply V V' E',
    IsScalarTower.algebraMap_apply V E E', ← IsScalarTower.algebraMap_apply E E' F₁]

end FieldTowerHelpers

section Discharge

/-- Unconditional discharge of `I_D5_aug X C_aug` from `PolRangeIndexLeProp`, valid for EVERY
concrete RM family `X` and augmented closure `C_aug` over an arbitrary commutative ring `O`. -/
theorem rm_I_D5_aug_of_polRangeLe
    (hPolRange : PolRangeIndexLeProp)
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) :
    I_D5_aug X C_aug := by
  intro z₀ arc htor
  rcases htor with ⟨V', _, _, _, _, _, _, _, _, E', _, _, _, _, _, _, _, 𝒜, _, _, _, _,
    eA, _, _, _, _, _, _, _, _, ⟨j, hj_open, hj_mon⟩⟩
  have : IsAdicComplete (IsLocalRing.maximalIdeal V') V' :=
    isAdicComplete_of_moduleFinite_dvr arc.toBase.V V'
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap arc.toBase.E E').injective
  have : IsCommMonObj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜) :=
    isCommMonObj_genericFibre arc.toBase eA
  have : SmoothOfRelativeDimension (Module.finrank ℚ F)
      ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom :=
    smoothOfRelativeDimension_genericFibre arc.toBase eA
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V'
  let L_E := X.N_U.pull (genericFibreToFamily arc.toBase eA)
  have hL_E : L_E.IsProjEmbedding ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom :=
    isProjEmbedding_genericFibre arc.toBase eA
  have hpar_E := parallelogramLaw_genericFibre arc.toBase eA
  let M_tor := 2 * Fintype.card (RMLevelIndex P e (r * r * n))
  have hM_tor : 0 < M_tor := mul_pos (by decide) Fintype.card_pos
  have h2_dvd : 2 ∣ M_tor := dvd_mul_right _ _
  have hT_dvd : Fintype.card (RMLevelIndex P e (r * r * n)) ∣ M_tor := dvd_mul_left _ _
  obtain ⟨F₁, _, _, _, _, _, _, _, ⟨w⟩⟩ :=
    exists_uniformization_points V' E' 𝒜 ϖ hϖ j L_E hL_E hpar_E hM_tor
  let : Algebra arc.toBase.E F₁ :=
    (RingHom.comp (algebraMap E' F₁) (algebraMap arc.toBase.E E')).toAlgebra
  have : IsScalarTower arc.toBase.E E' F₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj
      ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)) :=
    ((Over.pullback (Spec.algebraMap E' F₁)).mapCommMon.obj
      ⟨(Over.pullback (Spec.algebraMap V' E')).obj 𝒜⟩).comm
  have : Algebra.IsAlgebraic arc.toBase.E E' := algebra_isAlgebraic_of_dvr_finite arc.toBase V' E'
  have : Algebra.IsAlgebraic E' F₁ := algebra_isAlgebraic_of_dvrFrac_finite V' E' F₁ w.hAlgCompat
  have : Algebra.IsAlgebraic arc.toBase.E F₁ := Algebra.IsAlgebraic.trans arc.toBase.E E' F₁
  obtain ⟨ι_F₁, hι⟩ := exists_ringHom_extend_complex arc.toBase F₁
  obtain ⟨k, ht, E₀, Θ, v, c₀, hv_inl, hv_inr, h_match_inl, h_match_inr, hdich⟩ :=
    d5_witness_dichotomy hPolRange arc.toBase eA w ι_F₁ hι hM_tor h2_dvd hT_dvd
  have h_tower : ∀ a : arc.toBase.V,
      (dvrToUnitBall V' E' F₁ (algebraMap arc.toBase.V V' a) : F₁) =
        algebraMap arc.toBase.E F₁ (algebraMap arc.toBase.V arc.toBase.E a) :=
    dvrToUnitBall_tower_eq arc.toBase.V V' arc.toBase.E E' F₁ w.hAlgCompat
  exact mem_rmAugCuspLocus_of_d5_dichotomy arc h_tower ht E₀ Θ v hv_inl hv_inr
    h_match_inl h_match_inr hdich

/-- End-to-end discharge of `RMBadReductionCuspAug X C_aug` from the single polarization-range
index bound `PolRangeIndexLeProp`. -/
theorem rmBadReductionCusp_aug_of_polRangeLe
    (hPolRange : PolRangeIndexLeProp)
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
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
    (C_aug : RMAugLevelClosure C C0) :
    RMBadReductionCuspAug X C_aug :=
  Lib.HilbertModularForms.Geometry.Engine.Compactification.rmBadReductionCusp_aug_of_iD5 hT X hX C_aug
    (rm_I_D5_aug_of_polRangeLe hPolRange X C_aug)

end Discharge

end Lib.HilbertModularForms.Geometry.Engine
