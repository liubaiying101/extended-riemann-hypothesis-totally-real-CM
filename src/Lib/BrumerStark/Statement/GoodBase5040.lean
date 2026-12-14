module

public import Lib.BrumerStark.Statement.GoodBase
public import Lib.GaloisRep.Main.SelmerModules
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp

/-!
# `GoodBase` for the Maximal Real Subfield of a CM Field Containing `ζ₅₀₄₀`

Proves `Lib.BrumerStark.GoodBase.of_cmFieldWithRoot5040`: for any CM field `E` with
`[New.CMFieldWithRoot5040 E]`, its maximal real subfield `E⁺ = NumberField.maximalRealSubfield E`
satisfies `GoodBase E⁺`.

## Proof outline

From a primitive `5040`-th root of unity `ζ ∈ E`, we form primitive roots of orders `3, 4, 5, 7, 8`
and write down explicit Gauss-sum square roots `√2, √3, √5, √7` in `E`. Any element of `E` whose
square is a natural number has real image under every complex embedding and therefore lies in `E⁺`.
Thus `E⁺` contains `√2, √3, √6, √7`, and `√105 = √3 · √5 · √7`.

* **Even degree**: `ℚ(√2) ≤ E⁺` has degree `2` over `ℚ`, so `2 ∣ [E⁺ : ℚ]`.
* **At least two places above every prime `p`**: using the nontrivial `ℚ`-automorphism of a
  quadratic subfield `ℚ(√d) ≤ E⁺` sending `√d ↦ -√d`, any prime `w` of `𝓞_{ℚ(√d)}` above `p` is
  moved to a distinct prime `w' ≠ w` above `p`, which lifts to a distinct place of `E⁺`:
  - `p = 2`: `d = 105 = 8 · 13 + 1` splits in `ℚ(√105)` via `β = (1 + √105) / 2`.
  - `p = 3`: `d = 7`, since `1² ≡ 7 (mod 3)` and `3 ∤ 7`.
  - `p ≥ 5`: by multiplicativity of the Legendre symbol `(2/p)(3/p) = (6/p)`, at least one of
    `d ∈ {2, 3, 6}` is a nonzero square modulo `p`.
-/

@[expose] public section

open NumberField IsDedekindDomain
open scoped NumberField IntermediateField Polynomial

namespace Lib.BrumerStark

section QuadraticSplitting

/-- An integer `d` divisible by a prime `r` to exact multiplicity `1` is not a square in `ℚ`. -/
private lemma not_isSquare_rat_of_prime_dvd {d : ℤ} (r : ℕ) (hr : r.Prime)
    (hd : (r : ℤ) ∣ d) (hd2 : ¬ (r : ℤ) ^ 2 ∣ d) : ¬ IsSquare (d : ℚ) := by
  rintro ⟨q, hq⟩
  have hq_int : IsIntegral ℤ q :=
    ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C d (by norm_num), by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        eq_intCast, sq, ← hq, sub_self]⟩
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  have hm : d = m * m := Int.cast_injective (α := ℚ) (by simpa [Int.cast_mul] using hq)
  have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hrm : (r : ℤ) ∣ m := (hr_int.dvd_or_dvd (hm ▸ hd)).elim id id
  exact hd2 (by rw [hm, ← sq]; exact pow_dvd_pow_of_dvd hrm 2)

/-- If `α² = d` with `d : ℤ` not a square in `ℚ`, then `minpoly ℚ α = X² - d`. -/
private lemma minpoly_eq_X_sq_sub_C {F : Type} [Field F] [CharZero F] {α : F} {d : ℤ}
    (hα : α ^ 2 = (d : F)) (hd : ¬ IsSquare (d : ℚ)) :
    minpoly ℚ α = Polynomial.X ^ 2 - Polynomial.C (d : ℚ) := by
  let P : ℚ[X] := Polynomial.X ^ 2 - Polynomial.C (d : ℚ)
  have hmon : P.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hirr : Irreducible P :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ hd ⟨b, by rw [← sq, hb]⟩
  have haeval : Polynomial.aeval α P = 0 := by
    simp [P, hα]
  exact (minpoly.eq_of_irreducible_of_monic hirr haeval hmon).symm

/-- A quadratic subfield `ℚ⟮α⟯` with `α² = d` (`d` a nonsquare integer) admits a `ℚ`-automorphism
negating `α`. -/
private lemma exists_neg_aut_adjoin {F : Type} [Field F] [NumberField F] {α : F} {d : ℤ}
    (hα : α ^ 2 = (d : F)) (hd : ¬ IsSquare (d : ℚ)) :
    ∃ σ : ℚ⟮α⟯ ≃ₐ[ℚ] ℚ⟮α⟯,
      σ (IntermediateField.AdjoinSimple.gen ℚ α) = -IntermediateField.AdjoinSimple.gen ℚ α := by
  have hmin : minpoly ℚ α = Polynomial.X ^ 2 - Polynomial.C (d : ℚ) :=
    minpoly_eq_X_sq_sub_C hα hd
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  let e : AdjoinRoot (minpoly ℚ α) ≃ₐ[ℚ] ℚ⟮α⟯ := IntermediateField.adjoinRootEquivAdjoin ℚ hint
  let g : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
  have hg_sq : g ^ 2 = (d : ℚ⟮α⟯) := Subtype.ext hα
  have hneg : (minpoly ℚ α).eval₂ (Algebra.ofId ℚ ℚ⟮α⟯) (-g) = 0 := by
    rw [hmin, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      eq_ratCast, Rat.cast_intCast, even_two.neg_pow, hg_sq, sub_self]
  let f : ℚ⟮α⟯ →ₐ[ℚ] ℚ⟮α⟯ :=
    (AdjoinRoot.liftAlgHom (minpoly ℚ α) (Algebra.ofId ℚ ℚ⟮α⟯) (-g) hneg).comp e.symm.toAlgHom
  have hbij : Function.Bijective f :=
    ⟨f.injective, (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp f.injective⟩
  refine ⟨AlgEquiv.ofBijective f hbij, ?_⟩
  have hsymm : e.symm g = AdjoinRoot.root (minpoly ℚ α) :=
    e.symm_apply_eq.mpr (IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hint).symm
  change AdjoinRoot.liftAlgHom (minpoly ℚ α) (Algebra.ofId ℚ ℚ⟮α⟯) (-g) hneg (e.symm g) = -g
  rw [hsymm]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- If a `ℚ`-automorphism `σ` of a subfield `K` moves the restriction `w = v.under (𝓞 K)` of a
place `v ∣ p` of `F`, then lifting `σ⁻¹(w)` to `F` yields a distinct place `v' ≠ v` above `p`. -/
private lemma exists_ne_place_of_aut_ne {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] {p : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    (hv : (p : 𝓞 F) ∈ v.asIdeal) (σ : K ≃ₐ[ℚ] K)
    (hne : (v.under (𝓞 K)).asIdeal.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom ≠
      (v.under (𝓞 K)).asIdeal) :
    ∃ v' : HeightOneSpectrum (𝓞 F), v' ≠ v ∧ (p : 𝓞 F) ∈ v'.asIdeal := by
  let w : HeightOneSpectrum (𝓞 K) := v.under (𝓞 K)
  let σ₀ : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let w' : HeightOneSpectrum (𝓞 K) :=
    { asIdeal := w.asIdeal.comap σ₀.toRingHom
      isPrime := w.isPrime.comap σ₀.toRingHom
      ne_bot := by
        intro hbot
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
        have hmem : σ₀.symm x ∈ w.asIdeal.comap σ₀.toRingHom := by
          rw [Ideal.mem_comap]
          simpa using hx
        rw [hbot, Ideal.mem_bot] at hmem
        exact hx0 (by simpa using congrArg σ₀ hmem) }
  have hw'_p : (p : 𝓞 K) ∈ w'.asIdeal := by
    simpa [w', w, Ideal.under_def, Ideal.mem_comap] using hv
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (w'.asIdeal.primesOver (𝓞 F)))
  let v' : HeightOneSpectrum (𝓞 F) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w'.ne_bot Q⟩
  refine ⟨v', ?_, ?_⟩
  · intro heq
    apply hne
    have hQ : Q = v.asIdeal := congrArg HeightOneSpectrum.asIdeal heq
    exact hQlo.over.trans (by rw [hQ]; rfl)
  · have hmem : (p : 𝓞 K) ∈ Q.under (𝓞 K) := hQlo.over ▸ hw'_p
    simpa [Ideal.under_def, Ideal.mem_comap] using hmem

/-- If `F` contains `α` with `α² = d` (`d` a nonsquare integer), and `p` is an odd prime not
dividing `d` such that `d` is a square modulo `p`, then every place `v ∣ p` of `F` has a distinct
partner `v' ∣ p`. -/
private lemma exists_ne_place_above_odd_of_sq {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {α : F} {d a : ℤ}
    (hα : α ^ 2 = (d : F)) (hd : ¬ IsSquare (d : ℚ)) (hpd : ¬ (p : ℤ) ∣ d)
    (ha : (p : ℤ) ∣ a ^ 2 - d) (v : HeightOneSpectrum (𝓞 F)) (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    ∃ v' : HeightOneSpectrum (𝓞 F), v' ≠ v ∧ (p : 𝓞 F) ∈ v'.asIdeal := by
  have hp : p.Prime := Fact.out
  let g : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
  have hg_sq : g ^ 2 = (d : ℚ⟮α⟯) := Subtype.ext hα
  have hg_int : IsIntegral ℤ g :=
    ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C d (by norm_num), by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        eq_intCast, hg_sq, sub_self]⟩
  let α₀ : 𝓞 ℚ⟮α⟯ := ⟨g, hg_int⟩
  have hα₀_sq : α₀ ^ 2 = (d : 𝓞 ℚ⟮α⟯) := RingOfIntegers.coe_injective hg_sq
  obtain ⟨σ, hσ⟩ := exists_neg_aut_adjoin hα hd
  let σ₀ : 𝓞 ℚ⟮α⟯ ≃+* 𝓞 ℚ⟮α⟯ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσ₀ : σ₀ α₀ = -α₀ := RingOfIntegers.coe_injective hσ
  refine exists_ne_place_of_aut_ne (K := ℚ⟮α⟯) hv σ fun heq ↦ ?_
  let w : HeightOneSpectrum (𝓞 ℚ⟮α⟯) := v.under (𝓞 ℚ⟮α⟯)
  have hw_p : (p : 𝓞 ℚ⟮α⟯) ∈ w.asIdeal := by
    simpa [w, Ideal.under_def, Ideal.mem_comap] using hv
  have hσ_mem : ∀ x : 𝓞 ℚ⟮α⟯, x ∈ w.asIdeal → σ₀ x ∈ w.asIdeal := fun x hx ↦ by
    have : x ∈ w.asIdeal.comap σ₀.toRingHom := heq.symm ▸ hx
    exact this
  -- Factor `a² - d = (a - α₀)(a + α₀) ∈ w`; invariance under `σ₀` puts both factors in `w`.
  obtain ⟨t, ht⟩ := ha
  have hprod : ((a : 𝓞 ℚ⟮α⟯) - α₀) * ((a : 𝓞 ℚ⟮α⟯) + α₀) ∈ w.asIdeal := by
    have hcast : ((a ^ 2 - d : ℤ) : 𝓞 ℚ⟮α⟯) = ((p * t : ℤ) : 𝓞 ℚ⟮α⟯) :=
      congrArg Int.cast ht
    have hfac : ((a : 𝓞 ℚ⟮α⟯) - α₀) * ((a : 𝓞 ℚ⟮α⟯) + α₀) = (p : 𝓞 ℚ⟮α⟯) * (t : 𝓞 ℚ⟮α⟯) := by
      calc ((a : 𝓞 ℚ⟮α⟯) - α₀) * ((a : 𝓞 ℚ⟮α⟯) + α₀)
          = (a : 𝓞 ℚ⟮α⟯) ^ 2 - α₀ ^ 2 := by ring
        _ = ((a ^ 2 - d : ℤ) : 𝓞 ℚ⟮α⟯) := by rw [hα₀_sq]; push_cast; rfl
        _ = (p : 𝓞 ℚ⟮α⟯) * (t : 𝓞 ℚ⟮α⟯) := by rw [hcast]; push_cast; rfl
    rw [hfac]
    exact w.asIdeal.mul_mem_right _ hw_p
  have hboth : (a : 𝓞 ℚ⟮α⟯) - α₀ ∈ w.asIdeal ∧ (a : 𝓞 ℚ⟮α⟯) + α₀ ∈ w.asIdeal := by
    rcases w.isPrime.mem_or_mem hprod with hminus | hplus
    · refine ⟨hminus, ?_⟩
      simpa [map_sub, map_intCast, hσ₀, sub_neg_eq_add] using hσ_mem _ hminus
    · refine ⟨?_, hplus⟩
      simpa [map_add, map_intCast, hσ₀, sub_eq_add_neg] using hσ_mem _ hplus
  have h2α : (2 : 𝓞 ℚ⟮α⟯) * α₀ ∈ w.asIdeal := by
    have hsub := w.asIdeal.sub_mem hboth.2 hboth.1
    rwa [show ((a : 𝓞 ℚ⟮α⟯) + α₀) - ((a : 𝓞 ℚ⟮α⟯) - α₀) = 2 * α₀ by ring] at hsub
  have h4d : ((4 * d : ℤ) : 𝓞 ℚ⟮α⟯) ∈ w.asIdeal := by
    have hsq := w.asIdeal.mul_mem_right ((2 : 𝓞 ℚ⟮α⟯) * α₀) h2α
    have h4d_eq : (2 * α₀) * (2 * α₀) = ((4 * d : ℤ) : 𝓞 ℚ⟮α⟯) := by
      calc (2 * α₀) * (2 * α₀) = 4 * α₀ ^ 2 := by ring
        _ = ((4 * d : ℤ) : 𝓞 ℚ⟮α⟯) := by rw [hα₀_sq]; push_cast; rfl
    rwa [h4d_eq] at hsq
  -- Since `p` is odd and `p ∤ d`, `p` and `4 * d` are coprime in `ℤ`, giving `1 ∈ w`.
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_dvd : ¬ (p : ℤ) ∣ 4 * d := by
    intro h4
    rcases hp_int.dvd_or_dvd h4 with hp4 | hpd'
    · have hp4_nat : p ∣ 2 ^ 2 := by exact_mod_cast hp4
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp4_nat))
    · exact hpd hpd'
  obtain ⟨r, s, hrs⟩ := hp_int.coprime_iff_not_dvd.mpr hp_not_dvd
  have hone : (1 : 𝓞 ℚ⟮α⟯) ∈ w.asIdeal := by
    have hcast : (r : 𝓞 ℚ⟮α⟯) * (p : 𝓞 ℚ⟮α⟯) +
        (s : 𝓞 ℚ⟮α⟯) * ((4 * d : ℤ) : 𝓞 ℚ⟮α⟯) = 1 := by
      exact_mod_cast hrs
    rw [← hcast]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw_p) (w.asIdeal.mul_mem_left _ h4d)
  exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

/-- If `F` contains `α` with `α² = 8k + 1` (a nonsquare integer), then `β = (1 + α) / 2` is
integral with `β(1 - β) = -2k`, so every place `v ∣ 2` of `F` has a distinct partner `v' ∣ 2`. -/
private lemma exists_ne_place_above_two_of_sq_mod_eight {F : Type} [Field F] [NumberField F]
    {α : F} {k : ℤ} (hα : α ^ 2 = ((8 * k + 1 : ℤ) : F))
    (hd : ¬ IsSquare ((8 * k + 1 : ℤ) : ℚ))
    (v : HeightOneSpectrum (𝓞 F)) (hv : ((2 : ℕ) : 𝓞 F) ∈ v.asIdeal) :
    ∃ v' : HeightOneSpectrum (𝓞 F), v' ≠ v ∧ ((2 : ℕ) : 𝓞 F) ∈ v'.asIdeal := by
  let g : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
  have hg_sq : g ^ 2 = ((8 * k + 1 : ℤ) : ℚ⟮α⟯) := Subtype.ext hα
  let β : ℚ⟮α⟯ := (1 + g) / 2
  have hβ_eq : β ^ 2 - β - ((2 * k : ℤ) : ℚ⟮α⟯) = 0 := by
    dsimp only [β]
    have h2 : (2 : ℚ⟮α⟯) ≠ 0 := by norm_num
    field_simp [h2]
    push_cast at hg_sq ⊢
    linear_combination hg_sq
  have hβ_int : IsIntegral ℤ β := by
    let P : ℤ[X] := Polynomial.X ^ 2 - Polynomial.X - Polynomial.C (2 * k)
    have hmon : P.Monic := by
      rw [show P = Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (2 * k)) by simp [P, sub_sub]]
      refine Polynomial.monic_X_pow_sub (lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_)
      rw [max_lt_iff, Polynomial.degree_X]
      exact ⟨by decide, lt_of_le_of_lt Polynomial.degree_C_le (by decide)⟩
    refine ⟨P, hmon, ?_⟩
    dsimp only [P]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, eq_intCast]
    exact hβ_eq
  let β₀ : 𝓞 ℚ⟮α⟯ := ⟨β, hβ_int⟩
  obtain ⟨σ, hσ⟩ := exists_neg_aut_adjoin hα hd
  let σ₀ : 𝓞 ℚ⟮α⟯ ≃+* 𝓞 ℚ⟮α⟯ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσ₀ : σ₀ β₀ = 1 - β₀ := by
    apply RingOfIntegers.coe_injective
    change σ ((1 + g) / 2) = 1 - (1 + g) / 2
    rw [map_div₀, map_add, map_one, map_ofNat, hσ]
    ring
  refine exists_ne_place_of_aut_ne (K := ℚ⟮α⟯) hv σ fun heq ↦ ?_
  let w : HeightOneSpectrum (𝓞 ℚ⟮α⟯) := v.under (𝓞 ℚ⟮α⟯)
  have hw_2 : ((2 : ℕ) : 𝓞 ℚ⟮α⟯) ∈ w.asIdeal := by
    simpa [w, Ideal.under_def, Ideal.mem_comap, map_ofNat] using hv
  have hσ_mem : ∀ x : 𝓞 ℚ⟮α⟯, x ∈ w.asIdeal → σ₀ x ∈ w.asIdeal := fun x hx ↦ by
    have : x ∈ w.asIdeal.comap σ₀.toRingHom := heq.symm ▸ hx
    exact this
  have hprod : β₀ * (1 - β₀) ∈ w.asIdeal := by
    have hfac : β₀ * (1 - β₀) = ((2 : ℕ) : 𝓞 ℚ⟮α⟯) * ((-k : ℤ) : 𝓞 ℚ⟮α⟯) := by
      apply RingOfIntegers.coe_injective
      push_cast at hβ_eq ⊢
      change β * (1 - β) = 2 * (-k : ℚ⟮α⟯)
      linear_combination -hβ_eq
    rw [hfac]
    exact w.asIdeal.mul_mem_right _ hw_2
  have hboth : β₀ ∈ w.asIdeal ∧ 1 - β₀ ∈ w.asIdeal := by
    rcases w.isPrime.mem_or_mem hprod with hβ | h1β
    · exact ⟨hβ, hσ₀ ▸ hσ_mem _ hβ⟩
    · refine ⟨?_, h1β⟩
      simpa [map_sub, map_one, hσ₀] using hσ_mem _ h1β
  have hone : (1 : 𝓞 ℚ⟮α⟯) ∈ w.asIdeal := by
    have hadd := w.asIdeal.add_mem hboth.1 hboth.2
    rwa [add_sub_cancel] at hadd
  exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hone isUnit_one)

end QuadraticSplitting

section CyclotomicSquareRoots

/-- Any element of a characteristic-zero field whose square is a natural number has real image
under every complex embedding, so it belongs to `NumberField.maximalRealSubfield`. -/
private lemma mem_maximalRealSubfield_of_sq_eq_natCast {E : Type} [Field E] [CharZero E]
    {x : E} {n : ℕ} (hx : x ^ 2 = (n : E)) :
    x ∈ NumberField.maximalRealSubfield E := by
  intro φ
  have hφ : (φ x) ^ 2 = (n : ℂ) := by rw [← map_pow, hx, map_natCast]
  have hre : (φ x).re ^ 2 - (φ x).im ^ 2 = (n : ℝ) := by
    have := congrArg Complex.re hφ
    simpa [sq, Complex.mul_re] using this
  have him : (φ x).re * (φ x).im = 0 := by
    have := congrArg Complex.im hφ
    simp only [sq, Complex.mul_im, Complex.natCast_im] at this
    linarith
  have hzero : (φ x).im = 0 := by
    by_contra hne
    have hre0 : (φ x).re = 0 := (mul_eq_zero.mp him).resolve_right hne
    have hpos : 0 < (φ x).im ^ 2 := sq_pos_of_ne_zero hne
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact Complex.ext rfl (by simp [hzero])

/-- Lift an element `x : E` with `x² = n` (`n : ℕ`) to a square root of `n` in
`maximalRealSubfield E`. -/
private lemma exists_sq_eq_in_maximalRealSubfield {E : Type} [Field E] [CharZero E]
    {n : ℕ} (x : E) (hx : x ^ 2 = (n : E)) :
    ∃ r : NumberField.maximalRealSubfield E,
      r ^ 2 = ((n : ℤ) : NumberField.maximalRealSubfield E) :=
  ⟨⟨x, mem_maximalRealSubfield_of_sq_eq_natCast hx⟩, Subtype.ext (by simpa using hx)⟩

/-- If `ζ` is a primitive `2m`-th root of unity in a field (`m ≥ 1`), then `ζ ^ m = -1`. -/
private lemma pow_half_eq_neg_one {E : Type} [Field E] {ζ : E} {m : ℕ} (hm : 0 < m)
    (hζ : IsPrimitiveRoot ζ (2 * m)) : ζ ^ m = -1 := by
  have hfac : (ζ ^ m - 1) * (ζ ^ m + 1) = 0 := by
    calc (ζ ^ m - 1) * (ζ ^ m + 1) = (ζ ^ m) ^ 2 - 1 := by ring
      _ = ζ ^ (2 * m) - 1 := by rw [← pow_mul, mul_comm]
      _ = 0 := sub_eq_zero.mpr hζ.pow_eq_one
  have hne : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hm.ne' (by omega)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne))

/-- A primitive `5040`-th root of unity in `E` produces square roots of `2, 3, 5, 7` in `E`. -/
private lemma exists_sqrts_2_3_5_7 {E : Type} [Field E] {ζ : E} (hζ : IsPrimitiveRoot ζ 5040) :
    (∃ r : E, r ^ 2 = (2 : ℕ)) ∧ (∃ r : E, r ^ 2 = (3 : ℕ)) ∧
      (∃ r : E, r ^ 2 = (5 : ℕ)) ∧ (∃ r : E, r ^ 2 = (7 : ℕ)) := by
  have h3 : IsPrimitiveRoot (ζ ^ 1680) 3 := by
    simpa using hζ.pow_of_dvd (by norm_num : 1680 ≠ 0) (by norm_num : 1680 ∣ 5040)
  have h4 : IsPrimitiveRoot (ζ ^ 1260) 4 := by
    simpa using hζ.pow_of_dvd (by norm_num : 1260 ≠ 0) (by norm_num : 1260 ∣ 5040)
  have h5 : IsPrimitiveRoot (ζ ^ 1008) 5 := by
    simpa using hζ.pow_of_dvd (by norm_num : 1008 ≠ 0) (by norm_num : 1008 ∣ 5040)
  have h7 : IsPrimitiveRoot (ζ ^ 720) 7 := by
    simpa using hζ.pow_of_dvd (by norm_num : 720 ≠ 0) (by norm_num : 720 ∣ 5040)
  have h8 : IsPrimitiveRoot (ζ ^ 630) 8 := by
    simpa using hζ.pow_of_dvd (by norm_num : 630 ≠ 0) (by norm_num : 630 ∣ 5040)
  have hi : (ζ ^ 1260) ^ 2 = -1 := pow_half_eq_neg_one (m := 2) (by norm_num) h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `√2 = ζ₈ - ζ₈³`, using `ζ₈⁴ = -1`.
    let z := ζ ^ 630
    have hz4 : z ^ 4 = -1 := pow_half_eq_neg_one (m := 4) (by norm_num) h8
    refine ⟨z - z ^ 3, ?_⟩
    push_cast
    linear_combination (z ^ 2 - 2) * hz4
  · -- `√3 = ζ₄ · (2 ζ₃ + 1)`, using `ζ₄² = -1` and `1 + ζ₃ + ζ₃² = 0`.
    let z := ζ ^ 1680
    have hsum : 1 + z + z ^ 2 = 0 := by
      have := h3.geom_sum_eq_zero (by norm_num)
      simpa [z, Finset.sum_range_succ, add_assoc] using this
    have hsq : (2 * z + 1) ^ 2 = -3 := by linear_combination 4 * hsum
    refine ⟨ζ ^ 1260 * (2 * z + 1), ?_⟩
    rw [mul_pow, hi, hsq]
    norm_num
  · -- `√5 = (ζ₅ + ζ₅⁴) - (ζ₅² + ζ₅³)`.
    let z := ζ ^ 1008
    have hpow : z ^ 5 - 1 = 0 := sub_eq_zero.mpr h5.pow_eq_one
    have hsum : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
      have := h5.geom_sum_eq_zero (by norm_num)
      simpa [z, Finset.sum_range_succ, add_assoc] using this
    let A := z + z ^ 4
    let B := z ^ 2 + z ^ 3
    have hadd : A + B = -1 := by dsimp [A, B]; linear_combination hsum
    have hmul : A * B = -1 := by dsimp [A, B]; linear_combination (z + z ^ 2) * hpow + hsum
    refine ⟨A - B, ?_⟩
    calc (A - B) ^ 2 = (A + B) ^ 2 - 4 * (A * B) := by ring
      _ = (-1) ^ 2 - 4 * (-1) := by rw [hadd, hmul]
      _ = (5 : ℕ) := by norm_num
  · -- `√7 = ζ₄ · ((ζ₇ + ζ₇² + ζ₇⁴) - (ζ₇³ + ζ₇⁵ + ζ₇⁶))`.
    let z := ζ ^ 720
    have hpow : z ^ 7 - 1 = 0 := sub_eq_zero.mpr h7.pow_eq_one
    have hsum : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + z ^ 6 = 0 := by
      have := h7.geom_sum_eq_zero (by norm_num)
      simpa [z, Finset.sum_range_succ, add_assoc] using this
    let A := z + z ^ 2 + z ^ 4
    let B := z ^ 3 + z ^ 5 + z ^ 6
    have hadd : A + B = -1 := by dsimp [A, B]; linear_combination hsum
    have hmul : A * B = 2 := by
      dsimp [A, B]
      linear_combination (3 + z + z ^ 2 + z ^ 3) * hpow + hsum
    have hsq : (A - B) ^ 2 = -7 := by
      calc (A - B) ^ 2 = (A + B) ^ 2 - 4 * (A * B) := by ring
        _ = (-1) ^ 2 - 4 * 2 := by rw [hadd, hmul]
        _ = -7 := by norm_num
    refine ⟨ζ ^ 1260 * (A - B), ?_⟩
    rw [mul_pow, hi, hsq]
    norm_num

/-- For a prime `p` and `d : ℤ` that is a square modulo `p`, there exists `a : ℤ` with
`(p : ℤ) ∣ a ^ 2 - d`. -/
private lemma exists_dvd_sq_sub_of_isSquare_zmod {p : ℕ} [Fact p.Prime] {d : ℤ}
    (hs : IsSquare (d : ZMod p)) : ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 - d := by
  obtain ⟨b, hb⟩ := hs
  refine ⟨(b.val : ℤ), (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hb, sub_self]

end CyclotomicSquareRoots

/-- The maximal real subfield `E⁺` of any CM field `E` containing a primitive `5040`-th root of
unity satisfies `GoodBase E⁺`. -/
theorem GoodBase.of_cmFieldWithRoot5040 (E : Type) [Field E] [New.CMFieldWithRoot5040 E] :
    GoodBase (NumberField.maximalRealSubfield E) := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E 5040
  obtain ⟨⟨x2, hx2⟩, ⟨x3, hx3⟩, ⟨x5, hx5⟩, ⟨x7, hx7⟩⟩ := exists_sqrts_2_3_5_7 hζ
  obtain ⟨r2, hr2⟩ := exists_sq_eq_in_maximalRealSubfield x2 hx2
  obtain ⟨r3, hr3⟩ := exists_sq_eq_in_maximalRealSubfield x3 hx3
  obtain ⟨r5, hr5⟩ := exists_sq_eq_in_maximalRealSubfield x5 hx5
  obtain ⟨r7, hr7⟩ := exists_sq_eq_in_maximalRealSubfield x7 hx7
  have hnsq2 : ¬ IsSquare ((2 : ℤ) : ℚ) :=
    not_isSquare_rat_of_prime_dvd 2 (by norm_num) (by norm_num) (by norm_num)
  have hnsq3 : ¬ IsSquare ((3 : ℤ) : ℚ) :=
    not_isSquare_rat_of_prime_dvd 3 (by norm_num) (by norm_num) (by norm_num)
  have hnsq6 : ¬ IsSquare ((6 : ℤ) : ℚ) :=
    not_isSquare_rat_of_prime_dvd 2 (by norm_num) (by norm_num) (by norm_num)
  have hnsq7 : ¬ IsSquare ((7 : ℤ) : ℚ) :=
    not_isSquare_rat_of_prime_dvd 7 (by norm_num) (by norm_num) (by norm_num)
  have hnsq105 : ¬ IsSquare ((8 * 13 + 1 : ℤ) : ℚ) :=
    not_isSquare_rat_of_prime_dvd 3 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · -- Even degree: `ℚ⟮r2⟯ ≤ E⁺` has degree `2` over `ℚ`.
    have hdeg2 : Module.finrank ℚ ℚ⟮r2⟯ = 2 := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r2),
        minpoly_eq_X_sq_sub_C hr2 hnsq2]
      simp [Polynomial.natDegree_sub_C]
    rw [← Module.finrank_mul_finrank ℚ ℚ⟮r2⟯ (NumberField.maximalRealSubfield E), hdeg2]
    exact even_two.mul_right _
  · intro p _ v hv
    have hp : p.Prime := Fact.out
    by_cases hp2 : p = 2
    · subst hp2
      have hr105 : (r3 * r5 * r7) ^ 2 = ((8 * 13 + 1 : ℤ) : NumberField.maximalRealSubfield E) := by
        rw [mul_pow, mul_pow, hr3, hr5, hr7]
        norm_num
      exact exists_ne_place_above_two_of_sq_mod_eight hr105 hnsq105 v hv
    · by_cases hp3 : p = 3
      · subst hp3
        exact exists_ne_place_above_odd_of_sq (a := 1) (by norm_num) hr7 hnsq7
          (by norm_num) (by norm_num) v hv
      · -- For any prime `p ≥ 5`, `p` does not divide `2, 3, 6`, and `(2/p)(3/p) = (6/p)` forces
        -- at least one of `2, 3, 6` to be a square modulo `p`.
        have hpd2 : ¬ (p : ℤ) ∣ 2 := fun h ↦
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h))
        have hpd3 : ¬ (p : ℤ) ∣ 3 := fun h ↦
          hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast h))
        have hpd6 : ¬ (p : ℤ) ∣ 6 := fun h ↦ by
          have h' : (p : ℤ) ∣ 2 * 3 := by simpa using h
          exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h').elim hpd2 hpd3
        by_cases hs2 : IsSquare ((2 : ℤ) : ZMod p)
        · obtain ⟨a, ha⟩ := exists_dvd_sq_sub_of_isSquare_zmod hs2
          exact exists_ne_place_above_odd_of_sq hp2 hr2 hnsq2 hpd2 ha v hv
        · by_cases hs3 : IsSquare ((3 : ℤ) : ZMod p)
          · obtain ⟨a, ha⟩ := exists_dvd_sq_sub_of_isSquare_zmod hs3
            exact exists_ne_place_above_odd_of_sq hp2 hr3 hnsq3 hpd3 ha v hv
          · have h6_ne : ((6 : ℤ) : ZMod p) ≠ 0 :=
              mt (ZMod.intCast_zmod_eq_zero_iff_dvd 6 p).mp hpd6
            have hs6 : IsSquare ((6 : ℤ) : ZMod p) := by
              rw [← legendreSym.eq_one_iff p h6_ne, show (6 : ℤ) = 2 * 3 by norm_num,
                legendreSym.mul, (legendreSym.eq_neg_one_iff p).mpr hs2,
                (legendreSym.eq_neg_one_iff p).mpr hs3]
              norm_num
            obtain ⟨a, ha⟩ := exists_dvd_sq_sub_of_isSquare_zmod hs6
            have hr6 : (r2 * r3) ^ 2 = ((6 : ℤ) : NumberField.maximalRealSubfield E) := by
              rw [mul_pow, hr2, hr3]
              norm_num
            exact exists_ne_place_above_odd_of_sq hp2 hr6 hnsq6 hpd6 ha v hv

end Lib.BrumerStark
