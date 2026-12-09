module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSix
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixOrder

/-!
# Cusp Vanishing of `modularRatioSix`

Proves `modularRatioSix_dyadic_cusp_coeff_zero`: if `⇑f ∣[g] mapGL ℝ γ` vanishes at `∞`,
then `(laurentQExpansion (cuspDatumGamma N γ) (modularRatioSix N f).1).coeff 0 = 0`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Filter Matrix.SpecialLinearGroup ModularForm PowerSeries
  Subgroup.CompactifiedQuotient UpperHalfPlane
open scoped MatrixGroups ModularForm Topology

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- Vanishing of `coeff 0` of `modularRatioSix N f` at `γ • ∞` when `f ∣[g] γ` vanishes at `∞`. -/
theorem modularRatioSix_dyadic_cusp_coeff_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) (γ : SL(2, ℤ))
    (hlim : Tendsto (⇑f ∣[(g : ℤ)] mapGL ℝ γ) atImInfty (nhds 0)) :
    (laurentQExpansion (cuspDatumGamma N γ) (modularRatioSix N f).1).coeff 0 = 0 := by
  rw [laurentQExpansion_cusp_modularRatioSix N hN f γ, ← PowerSeries.coe_pow,
    ← PowerSeries.coe_pow, coeff_zero_div_powerSeries (by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        qExpansion_E6_coeff_zero (NeZero.ne N), one_pow]
      exact one_ne_zero)]
  have hf0 : (qExpansion (N : ℝ) (⇑f ∣[(g : ℤ)] mapGL ℝ γ)).coeff 0 = 0 := by
    rw [UpperHalfPlane.qExpansion_coeff_zero (Nat.cast_pos.mpr (NeZero.pos N))
      (analyticAt_cuspFunction_slash f γ ⟨N, NeZero.pos N⟩ (conj_T_mem_Gamma1 N γ))
      (periodic_slash_of_conj_T_mem f γ ⟨N, NeZero.pos N⟩ (conj_T_mem_Gamma1 N γ))]
    exact UpperHalfPlane.IsZeroAtImInfty.valueAtInfty_eq_zero hlim
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, zero_pow (by norm_num), zero_div]

end Lib.HilbertModularForms.Geometry.Classical.X1
