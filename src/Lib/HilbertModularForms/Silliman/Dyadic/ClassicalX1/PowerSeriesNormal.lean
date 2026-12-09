module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Normality of `O⟦q⟧`, Residue Characteristic 2, and Twisted Primitive Root `ζN_inf`

Provides:
- `isIntegrallyClosed_powerSeries_of_dvr : IsIntegrallyClosed (PowerSeries O)`
- `charP_residueField_of_padic : CharP (ResidueField O) 2`
- `uniformizer_dvd_two_of_padic : ϖ ∣ (2 : O)`
- `exists_twist_primitiveRoot` producing `ζN_inf : O` with `IsUnit (1 - ζN_inf)` and
  `ιK (algebraMap O _ ζN_inf) = Complex.exp (2 * π * I / (2^b * M'))`.
-/

@[expose] public section

noncomputable section

open IsLocalRing PowerSeries

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma isIntegrallyClosed_powerSeries_of_dvr (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] : IsIntegrallyClosed (PowerSeries O) := by
  have : IsRegularLocalRing O := inferInstance
  have : IsRegularLocalRing (MvPowerSeries Unit O) := TauCeti.MvPowerSeries.isRegularLocalRing _
  have : IsRegularRing (MvPowerSeries Unit O) := TauCeti.isRegularRing_of_isRegularLocalRing
  exact TauCeti.IsRegularRing.isIntegrallyClosed (MvPowerSeries Unit O)

lemma charP_residueField_of_padic (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [Module.Finite ℤ_[2] O] : CharP (ResidueField O) 2 := by
  have h2m : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have h1 := PadicInt.isUnit_iff.mp h
    have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
    rw [h2] at h1
    norm_num at h1
  let P : Ideal ℤ_[2] := Ideal.comap (algebraMap ℤ_[2] O) (maximalIdeal O)
  have _ : Algebra.IsIntegral ℤ_[2] O := Algebra.IsIntegral.of_finite ℤ_[2] O
  have hP_max : P.IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ_[2] O)
      (Algebra.IsIntegral.isIntegral (R := ℤ_[2])) (maximalIdeal O)
  have hP_eq : P = maximalIdeal ℤ_[2] := eq_maximalIdeal hP_max
  have h2O : (2 : O) ∈ maximalIdeal O := by
    have hmem : (2 : ℤ_[2]) ∈ P := hP_eq ▸ h2m
    rw [Ideal.mem_comap, map_ofNat] at hmem
    exact hmem
  have h2res : ((2 : ℕ) : ResidueField O) = 0 := by
    rw [Nat.cast_ofNat, ← map_ofNat (residue O) 2, residue_eq_zero_iff]
    exact h2O
  exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2res

lemma uniformizer_dvd_two_of_padic (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [Module.Finite ℤ_[2] O] {ϖ : O} (hϖ : Irreducible ϖ) :
    ϖ ∣ (2 : O) := by
  have _ : CharP (ResidueField O) 2 := charP_residueField_of_padic O
  have h20 : residue O 2 = 0 := by
    change residue O ((2 : ℕ) : O) = 0
    rw [map_natCast, CharP.cast_eq_zero]
  have h2m : (2 : O) ∈ maximalIdeal O := (residue_eq_zero_iff (2 : O)).mp h20
  rwa [← eq_maximalIdeal (PrincipalIdealRing.isMaximal_of_irreducible hϖ),
    Ideal.mem_span_singleton] at h2m

/-- Twist `ζN` to `ζN_inf := ζN ^ k` so `ιK (algebraMap O _ ζN_inf) = exp(2πi / N)` and `IsUnit (1 - ζN_inf)`. -/
theorem exists_twist_primitiveRoot (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [Module.Finite ℤ_[2] O] (ιK : FractionRing O →+* ℂ)
    {b M' : ℕ} (_hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM'odd : Odd M')
    {ζN : O} (hζN : IsPrimitiveRoot ζN (2 ^ b * M')) :
    ∃ ζN_inf : O, IsPrimitiveRoot ζN_inf (2 ^ b * M') ∧ IsUnit (1 - ζN_inf) ∧
      ιK (algebraMap O (FractionRing O) ζN_inf) =
        Complex.exp (2 * Real.pi * Complex.I / ((2 ^ b * M' : ℕ) : ℂ)) := by
  let N := 2 ^ b * M'
  have hNpos : 0 < N := Nat.mul_pos (pow_pos (by norm_num) b) (by omega)
  have hN0 : N ≠ 0 := hNpos.ne'
  let _ : NeZero N := ⟨hN0⟩
  let ι : O →+* ℂ := ιK.comp (algebraMap O (FractionRing O))
  have hinj : Function.Injective ι := ιK.injective.comp (IsFractionRing.injective O _)
  have hζℂ : IsPrimitiveRoot (ι ζN) N := hζN.map_of_injective hinj
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (N : ℂ))
  have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN0
  obtain ⟨k, _, hk⟩ := hζℂ.eq_pow_of_pow_eq_one hω.pow_eq_one
  have hcop : Nat.Coprime k N :=
    ((IsPrimitiveRoot.pow_iff_coprime hζℂ hNpos k).mp (hk.symm ▸ hω))
  let ζN_inf := ζN ^ k
  have hζ_inf : IsPrimitiveRoot ζN_inf N := hζN.pow_of_coprime k hcop
  have hunit : IsUnit (1 - ζN_inf) := by
    rw [← notMem_maximalIdeal]
    intro hmem
    have hres1 : residue O ζN_inf = 1 := by
      have h0 : residue O (1 - ζN_inf) = 0 := (residue_eq_zero_iff _).mpr hmem
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0.symm
    let ζ₀ : O := ζN_inf ^ (2 ^ b)
    have hζ₀ : IsPrimitiveRoot ζ₀ M' := by
      rw [IsPrimitiveRoot.iff_def]
      refine ⟨by rw [← pow_mul, hζ_inf.pow_eq_one], fun l hl ↦ ?_⟩
      dsimp only [ζ₀] at hl
      rw [← pow_mul] at hl
      have hd := hζ_inf.dvd_of_pow_eq_one (2 ^ b * l) hl
      exact (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num) b)).mp hd
    have hsum : ∑ i ∈ Finset.range M', ζ₀ ^ i = 0 := hζ₀.geom_sum_eq_zero (by omega)
    have hres0 : residue O ζ₀ = 1 := by simp [ζ₀, map_pow, hres1]
    have hres_sum := congrArg (residue O) hsum
    rw [map_sum, map_zero] at hres_sum
    have hM0 : (M' : ResidueField O) = 0 := by
      simpa [map_pow, hres0] using hres_sum
    have _ : CharP (ResidueField O) 2 := charP_residueField_of_padic O
    have hdvd2 : 2 ∣ M' := (CharP.cast_eq_zero_iff (ResidueField O) 2 M').mp hM0
    exact (Nat.not_even_iff_odd.mpr hM'odd) (even_iff_two_dvd.mpr hdvd2)
  dsimp only [ω] at hk
  exact ⟨ζN_inf, hζ_inf, hunit, by simpa [ζN_inf, ι, map_pow, N] using hk⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
