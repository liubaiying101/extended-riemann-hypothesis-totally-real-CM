module

public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Interface.WildOrdinarity
public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.BrumerStark.Galois.DetCyclotomic
import Lib.HilbertGalois.BaseChange.CentralCharExtension
import Lib.HilbertGalois.BaseChange.UniformizerDescent

/-!
# Wild and tame `ℓ`-ordinarity over good base fields

Proves `wildOrdinarity_of_seams :
HilbertNewformProp → QuaternionJLProp → CarayolSplitPrimeShimuraProp → WildOrdinarityProp`.
A good base field `F` (`Lib.BrumerStark.GoodBase F`) has even degree and a second place `v₀ ≠ v`
above `ℓ` for every `v ∣ ℓ`, so the statement follows directly on `F` from
`CentralCharExtension.quatOrdinaryData_of_cuspForm` and
`UniformizerDescent.exists_ordinaryBasisAt_even_two_places`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms Lib.HilbertGalois Lib.BrumerStark Lib.HilbertGalois.Carayol
open scoped NumberField nonZeroDivisors Matrix Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

/-- **Main Theorem of Track `T-BC2` (`G-#4`)**: `HilbertNewformProp`, `QuaternionJLProp`, and
`CarayolSplitPrimeShimuraProp` imply `WildOrdinarityProp` for ALL primes `ℓ` (including `ℓ = 2`), all
totally real good base fields `F` (`Lib.BrumerStark.GoodBase F`), all odd parallel weights `k ≥ 3`,
and arbitrary (possibly wildly ramified) nebentypus `ψ`.

The good-base hypothesis supplies the two inputs of the even-degree two-place argument: `[F : ℚ]`
is even, and the given `v ∣ ℓ` has a second place `v₀ ≠ v` above `ℓ`. -/
theorem wildOrdinarity_of_seams :
    HilbertNewformProp → QuaternionJLProp → CarayolSplitPrimeShimuraProp → WildOrdinarityProp := by
  intro _hNewf hJL hCar ℓ _ F _ _ _ _ hGood k hk_odd hk3 𝔫 h𝔫 O' _ _ _ _ _ ι hι ψ f hf hf0
    a α ha hα hαu ρ hρ_cont hρ_ss _hρ_unram hρ_tr hρ_det v hv A hA
  have hdeg : 2 ≤ Module.finrank ℚ F := hGood.two_le_finrank
  have heven : Even (Module.finrank ℚ F) := hGood.1
  obtain ⟨v₀, hv₀_ne, hv₀_ell⟩ := hGood.2 ℓ v hv
  -- Quaternionic ordinary data at `v` whose Hecke eigenvalues are those of `f`.
  obtain ⟨Q, hQ_α, hQ_S, hQ_a⟩ :=
    quatOrdinaryData_of_cuspForm hJL hdeg heven hk_odd hk3 h𝔫 hι hf hf0 ha hα hαu v hv
  -- Away from the level and `ℓ`, Frobenius traces and determinants of `ρ` match that data.
  have hmatch : ∀ u : New.FinPlace F, u ∉ Q.S → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob B u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u ∧
          ι ((ρ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q.a_S u := by
    intro u huS _ hu_ell B hBu τ hτ
    have hu_ndvd : ¬ u.asIdeal ∣ 𝔫.1 := (hQ_S u).mp huS
    obtain ⟨hQaT, hQaS⟩ := hQ_a u huS
    refine ⟨?_, ?_⟩
    · rw [hQaT]
      exact congrArg ι (hρ_tr u hu_ndvd hu_ell B hBu τ hτ)
    · rw [hQaS, hρ_det u hu_ndvd hu_ell B hBu τ hτ, map_mul, map_pow, map_natCast,
        ← New.FinPlace.q, mul_left_comm, ← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hdet_cyc : ∃ M : ℕ, 0 < M ∧ ∀ g : Gal(New.Ω/F),
      (ρ g : Matrix (Fin 2) (Fin 2) O').det ^ M =
        algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g : ℤ_[ℓ]) ^ ((k - 1) * M)) :=
    ⟨Nat.card (NarrowRayClassGroup 𝔫),
      Lib.BrumerStark.Galois.det_pow_eq_cyclotomic hρ_cont hρ_det⟩
  obtain ⟨M, hM⟩ := exists_ordinaryBasisAt_even_two_places hJL hCar hdeg heven hk_odd hk3 hι
    hv hv₀_ell hv₀_ne.symm Q subset_rfl hρ_cont hρ_ss hmatch hdet_cyc A hA
  exact ⟨M, hQ_α ▸ hM⟩

end Lib.HilbertGalois.BaseChange
