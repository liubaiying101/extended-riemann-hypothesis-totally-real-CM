module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.IntegralLatticeAssembly
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GammaInvariants
import Lib.HilbertModularForms.Silliman.Rationality.Descent.InvarianceConstructors
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ModSubspaceInvariance
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspLimit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Unconditional Shimura Rationality (`g ≥ 2` and `GoodBase`)

Combines `Discharge.GammaInvariants` with `IntegralLatticeAssembly` to prove:
* `clause1_geTwo_unconditional`: `IntegralLatticeFull P k 𝔫` and cuspidal rationality for every
  totally real number field `F` with `2 ≤ [F : ℚ]`, every polarization `P`, every weight `k ≥ 2`,
  and every nonzero ideal `𝔫`.
* `integralLatticeFull_goodBase_unconditional`: `Lib.BrumerStark.IntegralLatticeFullFor .goodBase`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField TensorProduct
open Lib.BrumerStark Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

private lemma autTensorAction_eq_discharge {K M : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup M] [Module K M] (σ : ℂ ≃ₐ[K] ℂ) (z : ℂ ⊗[K] M) :
    Descent.autTensorAction σ z = Discharge.autTensorAction σ z := by
  induction z using TensorProduct.inductionOn with
  | tmul c m => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Unconditional Route C++ `S3` (`2 ≤ [F : ℚ]`):** holds for every totally real number field `F`
of degree at least `2`, all polarizations `P`, all weights `k ≥ 2`, and all nonzero ideals `𝔫`. -/
theorem clause1_geTwo_unconditional {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) :
    IntegralLatticeFull P k 𝔫 ∧
      qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ :=
  clause1_geTwo_of_m3
    (S3M3InvarianceInput.ofAutStable
      (fun {_} _ _ _ hF P 𝔫 {_} hd {_} hf cl ↦ Discharge.component_mem_pkg hF P 𝔫 hd hf cl)
      (fun {_} _ _ _ hF P 𝔫 {_} hd σ z hz ↦ by
        let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        rw [autTensorAction_eq_discharge]
        exact Discharge.modSubspace_aut hF P 𝔫 hd σ z hz)
      (fun {_} _ _ _ hF P 𝔫 {_} hd σ m hm ↦ Discharge.modSubspace_gal hF P 𝔫 hd σ m hm)
      (fun {_} _ _ _ hF P 𝔫 {_} hd σ z hz ↦ by
        let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        rw [autTensorAction_eq_discharge]
        exact Discharge.cuspSubspace_aut hF P 𝔫 hd σ z hz)
      (fun {_} _ _ _ hF P 𝔫 {_} hd σ m hm ↦ Discharge.cuspSubspace_gal hF P 𝔫 hd σ m hm))
    hF P k hk 𝔫

/-- **Unconditional Route C++ `S3` for `GoodBase` fields (`IntegralLatticeFullFor .goodBase`).** -/
theorem integralLatticeFull_goodBase_unconditional :
    Lib.BrumerStark.IntegralLatticeFullFor .goodBase :=
  fun _ _ _ _ hGood P k hk 𝔫 ↦ clause1_geTwo_unconditional (GoodBase.two_le_finrank hGood) P k hk 𝔫

end Lib.HilbertModularForms.Silliman.Rationality.Descent
