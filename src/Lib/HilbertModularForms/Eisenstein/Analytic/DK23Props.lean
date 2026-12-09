module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.ConstTermBasic
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsGroupRing
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsW1Unram
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsWkEqOne
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsWkGtOne
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Eisenstein.Analytic.LevelRaisedConst

/-!
# Assembly of `EisensteinConstTermProp`

Proves `rayCharLValueST_eq_smoothedLValueT` (Dasgupta–Kakde 2023, Lemma 8.13a) and constructs
`theorem eisensteinConstTerm : EisensteinConstTermProp`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

/-- Bridge between `rayCharLValueST` and `Lib.BrumerStark.smoothedLValueT` via `rayClassArtinMap`
(`Change 86` / Lemma 8.13a compatibility). -/
theorem rayCharLValueST_eq_smoothedLValueT (F H : Type) [Field F] [NumberField F] [Field H]
    [NumberField H] [Algebra F H] [IsAbelianGalois F H] (𝔠 : (Ideal (𝓞 F))⁰)
    (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠))
    (S T : Finset (HeightOneSpectrum (𝓞 F))) (χ : (H ≃ₐ[F] H) →* ℂˣ) :
    rayCharLValueST (χ.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)) S T 0 =
      Lib.BrumerStark.smoothedLValueT F H S T χ := by
  have hχ_eq : rayCharToMathlibHecke (χ.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)) =
      Lib.BrumerStark.galCharToHecke F H χ := by
    ext c
    simp [rayCharToMathlibHecke, Lib.BrumerStark.galCharToHecke]
  have hL : New.Tower.heckeLContinued
        (rayCharToMathlibHecke (χ.comp (rayClassArtinMap (narrowRayModulus 𝔠) hadm)))
        (rayCharToMathlibHecke_isFiniteOrder _) 0 =
      New.Tower.heckeLContinued (Lib.BrumerStark.galCharToHecke F H χ)
        (Lib.BrumerStark.galCharToHecke_isFiniteOrder F H χ) 0 := by
    congr 1
  simp only [rayCharLValueST, rayCharLValue, rayCharPrimEval, Lib.BrumerStark.smoothedLValueT,
    neg_zero, Complex.cpow_zero, sub_zero, Complex.cpow_one, mul_one, hL]
  congr 1
  · congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_; rw [hχ_eq]
  · refine Finset.prod_congr rfl fun v _ ↦ ?_; rw [hχ_eq, mul_comm]

/-- Discharges frozen Wave 0 seam `S-#2` (`EisensteinConstTermProp`). -/
theorem eisensteinConstTerm : EisensteinConstTermProp where
  hasEisenstein := fun F _ _ _ P k hk 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hnotex ↦
    hasEisenstein_all (F := F) P k hk 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hnotex
  constTerm_gt_one := fun F _ _ _ P k hk 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hprim hnotex 𝒜 ↦
    constTerm_gt_one (F := F) P k hk 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hprim hnotex 𝒜
  constTerm_eq_one := fun F _ _ _ P 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hprim hcop 𝒜 ↦
    constTerm_eq_one (F := F) P 𝔫₁ 𝔫₂ χ₁ χ₂ hsgn hprim hcop 𝒜
  constTerm_levelRaised_gt_one := fun F _ _ _ P k hk 𝔫₁ 𝔫₂ 𝔩 𝔪 χ₁ χ₂ hsgn hcop0 hsq1 hcop1 hsq2
      hcop2 hcop21 hsql hcopl hml hnotex 𝒜 ↦
    constTerm_levelRaised_gt_one (F := F) P k hk 𝔫₁ 𝔫₂ 𝔩 𝔪 χ₁ χ₂ hsgn hcop0 hsq1 hcop1 hsq2
      hcop2 hcop21 hsql hcopl hml hnotex 𝒜
  constTerm_levelRaised_eq_one := fun F _ _ _ P 𝔫₁ 𝔫₂ 𝔩 𝔪 χ₁ χ₂ hsgn hcop hsq1 hcop1 hsq2 hcop2
      hsql hcopl hml 𝒜 ↦
    constTerm_levelRaised_eq_one (F := F) P 𝔫₁ 𝔫₂ 𝔩 𝔪 χ₁ χ₂ hsgn hcop hsq1 hcop1 hsq2 hcop2
      hsql hcopl hml 𝒜
  constTerm_analyticWk_gt_one := constTerm_analyticWk_gt_one
  constTerm_analyticWk_eq_one := constTerm_analyticWk_eq_one
  constTerm_W1_pUnram := constTerm_W1_pUnram
  rayCharLValueST_eq_smoothedLValueT := rayCharLValueST_eq_smoothedLValueT
  prop_8_14_groupRingW := prop_8_14_groupRingW

end Lib.HilbertModularForms
