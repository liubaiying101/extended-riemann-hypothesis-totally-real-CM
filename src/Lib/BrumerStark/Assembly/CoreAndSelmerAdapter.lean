module

public import Lib.BrumerStark.Statement.OddTarget
import Lib.BrumerStark.Core.EulerFactorDepletion
import Lib.BrumerStark.Core.FittingBridge
import Lib.BrumerStark.Core.LValueUnique
import Lib.BrumerStark.Core.SmoothPrime
import Lib.BrumerStark.Selmer.ToRayDual

/-!
# Selmer and Stickelberger Proposition Adapters

Derives four propositions of `Lib.BrumerStark.Statement.OddTarget` from the results of
`Lib.BrumerStark.Core` and `Lib.BrumerStark.Selmer`:

* `selmerToRayDual : SelmerToRayDualProp` (Dasgupta–Kakde (2023), Lemma 3.1 and Fitting
  functoriality) from `selmerToRayDualT_baseChange_surjective` and
  `memFittingIdealZero_of_surjective`.
* `eulerFactorDepletion : EulerFactorDepletionProp` (Dasgupta–Kakde (2023), §1) from
  `stickelbergerSharpT_eq_mul_eulerDepletionFactor` with `frob = arithFrob F H` and
  `localCoeff_galCharToHecke_of_isUnramifiedIn`.
* `condOneOfDeligneRibet : CondOneOfDeligneRibetProp` (Dasgupta–Kakde (2023), §1) from
  `isSmoothPrime_of_isDeligneRibetPrime`.
* `lValueBridge : LValueBridgeProp` (Dasgupta–Kakde (2023), §1) from
  `isStickelbergerSharp_iff_isStickelbergerSharpT_singleton`.

This file does not import `Lib.Unformalized`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark

namespace CoreSelGlue

/-- For an odd prime `ℓ`, `2` is a unit in `ℤ_[ℓ]`. -/
theorem isUnit_two_padicInt {ℓ : ℕ} [Fact ℓ.Prime] (hℓ_odd : ℓ ≠ 2) : IsUnit (2 : ℤ_[ℓ]) := by
  by_contra hnu
  have hdvd : (ℓ : ℤ_[ℓ]) ∣ (2 : ℤ_[ℓ]) :=
    (PadicInt.norm_lt_one_iff_dvd (2 : ℤ_[ℓ])).mp (PadicInt.not_isUnit_iff.mp hnu)
  obtain ⟨a, ha⟩ := hdvd
  have hval := congrArg PadicInt.toZMod ha
  have hℓ0 : (PadicInt.toZMod (ℓ : ℤ_[ℓ]) : ZMod ℓ) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  rw [map_ofNat, map_mul, hℓ0, zero_mul] at hval
  have h2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp hval
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
  · exact (Fact.out : ℓ.Prime).ne_one h1
  · exact hℓ_odd h2'

end CoreSelGlue

/-- **`T-SEL` output** (DK Lemma 3.1, `dk.txt L894–928`): the surjection
`ℤ_ℓ[G]⁻ ⊗ Sel_Σ^T(H) ↠ ℤ_ℓ[G]⁻ ⊗ Cl^T(H)^∨` and the induced Fitting-ideal inclusion. -/
theorem selmerToRayDual : SelmerToRayDualProp := by
  intro ℓ _ F H _ _ _ _ _ _ _ _ D Sram _
  have hsurj := selmerToRayDualT_baseChange_surjective F H Sram D.T D.hT_cond1 ℤ_[ℓ]
    (CoreSelGlue.isUnit_two_padicInt D.hℓ_odd)
  exact ⟨⟨_, hsurj⟩, fun _ hx ↦ memFittingIdealZero_of_surjective hsurj hx⟩

/-- **`T-CORE` output** (Euler-factor depletion, DK §1 `dk.txt L124–134`):
`Θ_{S,T}^# = Θ_{Σ,T}^# ∏_{v ∈ S \ Σ} (1 - σ_v)` with `σ_v = arithFrob F H v`. -/
theorem eulerFactorDepletion : EulerFactorDepletionProp := by
  intro F H _ _ _ _ _ _ S Sig T hSig hunr Θ_S Θ_Sig hΘ_S hΘ_Sig
  classical
  refine ⟨arithFrob F H, fun v hv χ ↦ ?_, ?_⟩
  · have h := localCoeff_galCharToHecke_of_isUnramifiedIn χ v (hunr v hv)
    by_cases hu : (galCharToHecke F H χ).IsUnramifiedAt v
    · simp only [hu, ↓reduceIte] at h
      exact h.symm
    · simp only [hu, ↓reduceIte] at h
      exact absurd h.symm (χ (arithFrob F H v)).ne_zero
  · convert stickelbergerSharpT_eq_mul_eulerDepletionFactor hSig hunr hΘ_Sig hΘ_S using 2
    rfl

/-- **`T-CORE` bridge** (DK §1, `dk.txt L145–150`): a Deligne–Ribet prime unramified in `H`
gives Condition (1) for `T = {q}`. -/
theorem condOneOfDeligneRibet : CondOneOfDeligneRibetProp := by
  intro F H _ _ _ _ _ q hq_unr hq_DR
  exact isSmoothPrime_of_isDeligneRibetPrime q hq_unr hq_DR

/-- **`T-CORE` bridge** (DK §1, `dk.txt L121–134`): `IsStickelbergerSharp F H S q` implies
`IsStickelbergerSharpT F H S {q}` when `S ⊇ S_ram` and `q ∉ S`. -/
theorem lValueBridge : LValueBridgeProp := by
  intro F H _ _ _ _ _ _ _ S hS_ram q hqS Θ_sharp
  exact (isStickelbergerSharp_iff_isStickelbergerSharpT_singleton hS_ram hqS Θ_sharp).mp

end Lib.BrumerStark
