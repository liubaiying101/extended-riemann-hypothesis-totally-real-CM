module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# Good Base Fields and Extension-Closed Base-Field Classes

Defines `Lib.BrumerStark.GoodBase F` for a number field `F` (even degree over `ℚ` and at least two
distinct finite places above every rational prime `p`), together with
`Lib.BrumerStark.BaseFieldClass` for bundling an extension-closed predicate on number fields.

This module imports only Mathlib so that it can serve as a lightweight leaf across `Lib/`.

## Main definitions and results

* `Lib.BrumerStark.GoodBase`: `F` has even degree over `ℚ`, and for every prime `p` and every finite
  place `v` of `F` above `p`, there is another finite place `v' ≠ v` of `F` above `p`.
* `Lib.BrumerStark.GoodBase.two_le_finrank`, `Lib.BrumerStark.GoodBase.one_lt_finrank`: basic
  degree lower bounds.
* `Lib.BrumerStark.GoodBase.mono`: `GoodBase` is preserved by arbitrary extensions of number fields.
* `Lib.BrumerStark.GoodBase.exists_two_places`: every rational prime `p` admits two distinct finite
  places of `F` above it.
* `Lib.BrumerStark.BaseFieldClass`, `BaseFieldClass.all`, `BaseFieldClass.goodBase`:
  extension-closed predicates on number fields.
-/

@[expose] public section

open NumberField IsDedekindDomain
open scoped NumberField

namespace Lib.BrumerStark

/-- A number field `F` is a *good base* if `[F : ℚ]` is even and no rational prime `p` has a unique
finite place of `F` lying above it (equivalently, every rational prime has at least two places in
`F`). -/
def GoodBase (F : Type) [Field F] [NumberField F] : Prop :=
  Even (Module.finrank ℚ F) ∧
    ∀ (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F)),
      (p : 𝓞 F) ∈ v.asIdeal →
        ∃ v' : HeightOneSpectrum (𝓞 F), v' ≠ v ∧ (p : 𝓞 F) ∈ v'.asIdeal

theorem GoodBase.two_le_finrank {F : Type} [Field F] [NumberField F] (h : GoodBase F) :
    2 ≤ Module.finrank ℚ F := by
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  obtain ⟨k, hk⟩ := h.1
  omega

theorem GoodBase.one_lt_finrank {F : Type} [Field F] [NumberField F] (h : GoodBase F) :
    1 < Module.finrank ℚ F :=
  lt_of_lt_of_le one_lt_two h.two_le_finrank

/-- `GoodBase` is upward-closed under extensions of number fields: the degree multiplies by
`[K : F]`, and pulling a place `w ∣ p` of `K` down to `v` in `F`, choosing a distinct `v' ∣ p` in
`F`, and lifting `v'` back to `K` produces a place `w' ≠ w` above `p`. -/
theorem GoodBase.mono {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (h : GoodBase F) : GoodBase K := by
  refine ⟨?_, ?_⟩
  · rw [← Module.finrank_mul_finrank ℚ F K]
    exact h.1.mul_right _
  · intro p _ w hw
    let v : HeightOneSpectrum (𝓞 F) := w.under (𝓞 F)
    have hv : (p : 𝓞 F) ∈ v.asIdeal := by
      simpa [v, Ideal.under_def, Ideal.mem_comap] using hw
    obtain ⟨v', hv'_ne, hv'_mem⟩ := h.2 p v hv
    obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v'.asIdeal.primesOver (𝓞 K)))
    let w' : HeightOneSpectrum (𝓞 K) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v'.ne_bot Q⟩
    refine ⟨w', ?_, ?_⟩
    · intro hww'
      apply hv'_ne
      apply HeightOneSpectrum.ext
      have hQ : Q = w.asIdeal := congrArg HeightOneSpectrum.asIdeal hww'
      rw [hQlo.over, hQ]
      rfl
    · have hmem : (p : 𝓞 F) ∈ Q.under (𝓞 F) := hQlo.over ▸ hv'_mem
      simpa [Ideal.under_def, Ideal.mem_comap] using hmem

/-- Every rational prime `p` has at least two distinct finite places above it in a `GoodBase` field
`F`. -/
theorem GoodBase.exists_two_places {F : Type} [Field F] [NumberField F] (h : GoodBase F)
    (p : ℕ) [Fact p.Prime] :
    ∃ u v₀ : HeightOneSpectrum (𝓞 F),
      u ≠ v₀ ∧ (p : 𝓞 F) ∈ u.asIdeal ∧ (p : 𝓞 F) ∈ v₀.asIdeal := by
  have hp : p.Prime := Fact.out
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime hp_ne).mpr (Nat.prime_iff_prime_int.mp hp)
  have hP_ne_bot : P ≠ ⊥ := by
    simp [P, hp.ne_zero]
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (P.primesOver (𝓞 F)))
  let u : HeightOneSpectrum (𝓞 F) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot hP_ne_bot Q⟩
  have hu : (p : 𝓞 F) ∈ u.asIdeal := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := hQlo.over ▸ Ideal.mem_span_singleton_self (p : ℤ)
    simpa [Ideal.under_def, Ideal.mem_comap] using hmem
  obtain ⟨v₀, hv₀_ne, hv₀⟩ := h.2 p u hu
  exact ⟨u, v₀, hv₀_ne.symm, hu, hv₀⟩

/-- A predicate on number fields that is stable under passing to finite extensions. -/
structure BaseFieldClass where
  /-- The property imposed on a base number field. -/
  pred : ∀ (F : Type) [Field F] [NumberField F], Prop
  /-- Stability of `pred` under extensions of number fields. -/
  mono : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
    pred F → pred K

/-- The unrestricted base-field class containing all number fields. -/
def BaseFieldClass.all : BaseFieldClass where
  pred _ := True
  mono _ := trivial

/-- The base-field class of number fields satisfying `GoodBase`. -/
def BaseFieldClass.goodBase : BaseFieldClass where
  pred F := GoodBase F
  mono h := h.mono

end Lib.BrumerStark
