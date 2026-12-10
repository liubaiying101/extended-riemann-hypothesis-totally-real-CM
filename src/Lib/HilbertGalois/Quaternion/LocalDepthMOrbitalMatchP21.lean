module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP20
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma hasSum_inv_nat_pow_complex (q : ℕ) (hq : 1 < q) :
    HasSum (fun k : ℕ ↦ ((q : ℂ)⁻¹) ^ (k + 1)) (((q : ℂ) - 1)⁻¹) := by
  have hr0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hr1 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq)
  have hreal := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((q : ℝ)⁻¹)
  have hcpx : HasSum (fun k : ℕ ↦ ((q : ℂ)⁻¹) * ((q : ℂ)⁻¹) ^ k)
      (((q : ℂ)⁻¹) * (1 - (q : ℂ)⁻¹)⁻¹) := by
    have hmap := hreal.map Complex.ofRealHom Complex.continuous_ofReal
    refine hmap.congr_fun (fun k ↦ by simp [Complex.ofRealHom]) |>.trans_eq ?_
    simp [Complex.ofRealHom]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqm1 : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.ne')
  have hval : ((q : ℂ)⁻¹) * (1 - (q : ℂ)⁻¹)⁻¹ = ((q : ℂ) - 1)⁻¹ := by
    field_simp [hq0, hqm1]
  rw [hval] at hcpx
  refine hcpx.congr_fun fun k ↦ ?_
  rw [pow_succ']

end OrbitalMatching

end Lib.HilbertGalois.LDM
