module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Lib.HilbertModularForms.Silliman.Dyadic.CurvePrimeContradiction
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.TypeStar

/-!
# Equality of Cusp Primes from a Cubic Generator (Dedekind–Kummer at `(ϖ, Z + 1)`)

Let `ι : A₀ →+* A` with `A` a domain, and `q₁, q₂ : A →+* O⟦X⟧` two cusp `q`-expansion maps over a
DVR `O` with `qᵢ(ϖ₀) = C ϖ` and `qᵢ⁻¹(C ϖ) ∩ A₀ = (ϖ₀)`. Suppose `Z ∈ A` satisfies
`(Z + 1) Z² = ϖ₀ · γ(Z)` with `γ ∈ A₀[X]` and `qᵢ(Z + 1) ∈ (C ϖ)`, that `q₁` is injective, and that
every `x ∈ A` satisfies `s x = p(Z)` with `0 ≠ s ∈ A₀`, `p ∈ A₀[X]` (i.e. `Frac A = Frac(A₀)(Z)`).
Then `q₁⁻¹(C ϖ) = q₂⁻¹(C ϖ)` (`comap_eq_of_cubic_generator`).

The proof is elementwise: every nonzero `y ∈ A₀[Z]` satisfies `Z^{2m} y = ϖ₀^m a(Z)` with
`a(-1) ∉ (ϖ₀)` (descent along `(Z + 1) Z² = ϖ₀ γ(Z)`, terminating by `q₁`-injectivity), so
membership of `x` in either prime is decided by the same pair of exponents.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open PowerSeries

section CubicPrimeEq

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

/-- A nonzero power series over a DVR is not divisible by all powers of `C ϖ`. -/
theorem exists_not_dvd_C_pow (hϖ : Irreducible ϖ) {f : PowerSeries O} (hf : f ≠ 0) :
    ∃ n : ℕ, ¬ (PowerSeries.C ϖ) ^ n ∣ f := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, PowerSeries.coeff k f ≠ 0 := by
    by_contra h; push Not at h; exact hf (PowerSeries.ext fun k ↦ by simpa using h k)
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hk hϖ
  refine ⟨e + 1, fun ⟨g, hg⟩ ↦ ?_⟩
  have hc : PowerSeries.coeff k f = ϖ ^ (e + 1) * PowerSeries.coeff k g := by
    rw [hg, ← map_pow, PowerSeries.coeff_C_mul]
  have hc' : (u : O) = ϖ * PowerSeries.coeff k g := by
    have hne : ϖ ^ e ≠ 0 := pow_ne_zero _ hϖ.ne_zero
    apply mul_right_cancel₀ hne
    rw [← hu, hc, pow_succ]; ring
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left (hc' ▸ u.isUnit))

variable {A₀ A : Type*} [CommRing A₀] [CommRing A] [IsDomain A] (ι : A₀ →+* A) (ϖ₀ : A₀)

/-- Cusp hypotheses for a single `q : A →+* O⟦X⟧` relative to `(ι, ϖ₀, Z)`. -/
structure CubicCuspHyp (ϖ : O) (q : A →+* PowerSeries O) (Z : A) : Prop where
  hϖ : q (ι ϖ₀) = PowerSeries.C ϖ
  hcomap : ∀ r : A₀, q (ι r) ∈ Ideal.span {PowerSeries.C ϖ} ↔ r ∈ Ideal.span {ϖ₀}
  hZ : q (Z + 1) ∈ Ideal.span {PowerSeries.C ϖ}

variable {ι ϖ₀}

omit [IsDomain A] in
/-- Polynomial evaluation splits as `p(Z) = ι(p(-1)) + (Z + 1) p'(Z)`. -/
theorem eval₂_eq_add_mul (Z : A) (p : Polynomial A₀) :
    p.eval₂ ι Z = ι (p.eval (-1)) +
      (Z + 1) * (p /ₘ (Polynomial.X - Polynomial.C (-1))).eval₂ ι Z := by
  conv_lhs => rw [← Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C (-1))]
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval₂_add, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
    map_neg, map_one, sub_neg_eq_add]

omit [IsDomain O] [IsDiscreteValuationRing O] [IsDomain A] in
theorem CubicCuspHyp.notMem_of_eval {q : A →+* PowerSeries O} {Z : A}
    (h : CubicCuspHyp ι ϖ₀ ϖ q Z) {p : Polynomial A₀} (hp : p.eval (-1) ∉ Ideal.span {ϖ₀}) :
    q (p.eval₂ ι Z) ∉ Ideal.span {PowerSeries.C ϖ} := by
  intro hmem
  apply hp
  rw [← h.hcomap]
  rw [eval₂_eq_add_mul, map_add, map_mul] at hmem
  have h2 := Ideal.mul_mem_right (q ((p /ₘ (Polynomial.X - Polynomial.C (-1))).eval₂ ι Z)) _ h.hZ
  simpa using Ideal.sub_mem _ hmem h2

omit [IsDomain A] in
theorem CubicCuspHyp.sq_notMem (hϖ : Irreducible ϖ) {q : A →+* PowerSeries O} {Z : A}
    (h : CubicCuspHyp ι ϖ₀ ϖ q Z) : q (Z ^ 2) ∉ Ideal.span {PowerSeries.C ϖ} := by
  intro hmem
  have hsq : Z ^ 2 = (Z + 1) * (Z - 1) + 1 := by ring
  rw [hsq, map_add, map_mul, map_one] at hmem
  have h1 : (1 : PowerSeries O) ∈ Ideal.span {PowerSeries.C ϖ} := by
    simpa using Ideal.sub_mem _ hmem (Ideal.mul_mem_right (q (Z - 1)) _ h.hZ)
  exact (isPrime_span_C_uniformizer hϖ).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

omit [IsDomain A] in
theorem CubicCuspHyp.pow_sq_mul_notMem (hϖ : Irreducible ϖ) {q : A →+* PowerSeries O} {Z : A}
    (h : CubicCuspHyp ι ϖ₀ ϖ q Z) {m : ℕ} {a : A}
    (ha : q a ∉ Ideal.span {PowerSeries.C ϖ}) :
    q (Z ^ (2 * m) * a) ∉ Ideal.span {PowerSeries.C ϖ} := by
  have hP := isPrime_span_C_uniformizer hϖ
  rw [pow_mul, map_mul, map_pow]
  exact fun hmem ↦ (hP.mem_or_mem hmem).elim (fun h' ↦ h.sq_notMem hϖ (hP.mem_of_pow_mem _ h'))
    ha

omit [IsDomain A] in
/-- **Descent:** every element `y = p(Z)` with `q₁ y` not divisible by `(C ϖ)^n` can be written
`Z^{2m} y = ϖ₀^m a(Z)` with `a(-1) ∉ (ϖ₀)`. -/
theorem exists_descent_cubic (hϖ : Irreducible ϖ) {q₁ : A →+* PowerSeries O} {Z : A}
    (h₁ : CubicCuspHyp ι ϖ₀ ϖ q₁ Z) (pγ : Polynomial A₀)
    (hZ : (Z + 1) * Z ^ 2 = ι ϖ₀ * pγ.eval₂ ι Z) :
    ∀ n : ℕ, ∀ p : Polynomial A₀, ¬ (PowerSeries.C ϖ) ^ n ∣ q₁ (p.eval₂ ι Z) →
      ∃ (m : ℕ) (a : Polynomial A₀), a.eval (-1) ∉ Ideal.span {ϖ₀} ∧
        Z ^ (2 * m) * p.eval₂ ι Z = ι ϖ₀ ^ m * a.eval₂ ι Z := by
  intro n
  induction n with
  | zero => intro p hp; exact absurd (by simp) hp
  | succ n ih =>
    intro p hp
    by_cases hr : p.eval (-1) ∈ Ideal.span {ϖ₀}
    · obtain ⟨r', hr'⟩ := Ideal.mem_span_singleton'.mp hr
      let p' := p /ₘ (Polynomial.X - Polynomial.C (-1))
      let p₁ : Polynomial A₀ := Polynomial.C r' * Polynomial.X ^ 2 + pγ * p'
      have hstep : Z ^ 2 * p.eval₂ ι Z = ι ϖ₀ * p₁.eval₂ ι Z := by
        rw [eval₂_eq_add_mul (ι := ι) Z p, ← hr']
        simp only [p₁, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X_pow, map_mul]
        linear_combination (Polynomial.eval₂ ι Z p') * hZ
      have hp₁ : ¬ (PowerSeries.C ϖ) ^ n ∣ q₁ (p₁.eval₂ ι Z) := by
        rintro ⟨c, hc⟩
        apply hp
        have hprime := prime_C_uniformizer hϖ
        have hdvd : (PowerSeries.C ϖ) ^ (n + 1) ∣ q₁ (Z ^ 2) * q₁ (p.eval₂ ι Z) := by
          refine ⟨c, ?_⟩
          rw [← map_mul, hstep, map_mul, h₁.hϖ, hc]; ring
        exact hprime.pow_dvd_of_dvd_mul_left (n + 1)
          (fun hd ↦ h₁.sq_notMem hϖ (Ideal.mem_span_singleton.mpr hd)) hdvd
      obtain ⟨m, a, ha, hma⟩ := ih p₁ hp₁
      refine ⟨m + 1, a, ha, ?_⟩
      calc Z ^ (2 * (m + 1)) * p.eval₂ ι Z = Z ^ (2 * m) * (Z ^ 2 * p.eval₂ ι Z) := by ring
        _ = ι ϖ₀ * (Z ^ (2 * m) * p₁.eval₂ ι Z) := by rw [hstep]; ring
        _ = ι ϖ₀ ^ (m + 1) * a.eval₂ ι Z := by rw [hma]; ring
    · exact ⟨0, p, hr, by simp⟩

/-- Exponent comparison: if `π^m u x = π^n w` with `u, w ∉ 𝔓 ∋ π`, then `x ∈ 𝔓 ↔ m < n`. -/
theorem mem_iff_lt_of_pow_mul_eq {𝔓 : Ideal A} [𝔓.IsPrime] {π : A} (hπ0 : π ≠ 0) (hπ : π ∈ 𝔓)
    {m n : ℕ} {u w x : A} (hu : u ∉ 𝔓) (hw : w ∉ 𝔓) (h : π ^ m * u * x = π ^ n * w) :
    x ∈ 𝔓 ↔ m < n := by
  rcases lt_or_ge m n with hlt | hle
  · refine ⟨fun _ ↦ hlt, fun _ ↦ ?_⟩
    have hux : u * x = π ^ (n - m) * w := by
      apply mul_left_cancel₀ (pow_ne_zero m hπ0)
      calc π ^ m * (u * x) = π ^ m * u * x := by ring
        _ = π ^ n * w := h
        _ = π ^ (m + (n - m)) * w := by rw [Nat.add_sub_cancel' hlt.le]
        _ = π ^ m * (π ^ (n - m) * w) := by ring
    have hmem : u * x ∈ 𝔓 := by
      rw [hux]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (Nat.sub_pos_of_lt hlt))
    exact (Ideal.IsPrime.mem_or_mem ‹_› hmem).resolve_left hu
  · refine ⟨fun hx ↦ ?_, fun h' ↦ absurd h' (not_lt.mpr hle)⟩
    have hwx : π ^ (m - n) * u * x = w := by
      apply mul_left_cancel₀ (pow_ne_zero n hπ0)
      calc π ^ n * (π ^ (m - n) * u * x) = π ^ (n + (m - n)) * u * x := by ring
        _ = π ^ m * u * x := by rw [Nat.add_sub_cancel' hle]
        _ = π ^ n * w := h
    exact (hw (hwx ▸ Ideal.mul_mem_left _ _ hx)).elim

/-- **Cusp prime equality from a cubic generator.** -/
theorem comap_eq_of_cubic_generator (hϖ : Irreducible ϖ) {q₁ q₂ : A →+* PowerSeries O} {Z : A}
    (h₁ : CubicCuspHyp ι ϖ₀ ϖ q₁ Z) (h₂ : CubicCuspHyp ι ϖ₀ ϖ q₂ Z)
    (hq₁ : Function.Injective q₁) (pγ : Polynomial A₀)
    (hZ : (Z + 1) * Z ^ 2 = ι ϖ₀ * pγ.eval₂ ι Z)
    (hgen : ∀ x : A, ∃ s : A₀, ι s ≠ 0 ∧ ∃ p : Polynomial A₀, ι s * x = p.eval₂ ι Z) :
    Ideal.comap q₁ (Ideal.span {PowerSeries.C ϖ}) =
      Ideal.comap q₂ (Ideal.span {PowerSeries.C ϖ}) := by
  have hP := isPrime_span_C_uniformizer hϖ
  have hπ0 : ι ϖ₀ ≠ 0 := fun h0 ↦ (prime_C_uniformizer hϖ).ne_zero (by rw [← h₁.hϖ, h0, map_zero])
  have hdesc (p : Polynomial A₀) (hp : p.eval₂ ι Z ≠ 0) :
      ∃ (m : ℕ) (a : Polynomial A₀), a.eval (-1) ∉ Ideal.span {ϖ₀} ∧
        Z ^ (2 * m) * p.eval₂ ι Z = ι ϖ₀ ^ m * a.eval₂ ι Z := by
    obtain ⟨n, hn⟩ := exists_not_dvd_C_pow hϖ (fun h0 ↦ hp (hq₁ (h0.trans (map_zero q₁).symm)))
    exact exists_descent_cubic hϖ h₁ pγ hZ n p hn
  ext x
  obtain ⟨s, hs0, p, hsp⟩ := hgen x
  by_cases hy : p.eval₂ ι Z = 0
  · have hx : x = 0 := by
      rw [hy] at hsp; exact (mul_eq_zero.mp hsp).resolve_left hs0
    simp [hx]
  obtain ⟨m, as, has, hms⟩ := hdesc (Polynomial.C s) (by simpa using hs0)
  obtain ⟨n, ay, hay, hny⟩ := hdesc p hy
  rw [Polynomial.eval₂_C] at hms
  have hrel : ι ϖ₀ ^ m * (Z ^ (2 * n) * as.eval₂ ι Z) * x =
      ι ϖ₀ ^ n * (Z ^ (2 * m) * ay.eval₂ ι Z) := by
    calc ι ϖ₀ ^ m * (Z ^ (2 * n) * as.eval₂ ι Z) * x
        = Z ^ (2 * n) * (ι ϖ₀ ^ m * as.eval₂ ι Z) * x := by ring
      _ = Z ^ (2 * n) * (Z ^ (2 * m) * (ι s * x)) := by rw [← hms]; ring
      _ = Z ^ (2 * m) * (Z ^ (2 * n) * p.eval₂ ι Z) := by rw [hsp]; ring
      _ = ι ϖ₀ ^ n * (Z ^ (2 * m) * ay.eval₂ ι Z) := by rw [hny]; ring
  have key (q : A →+* PowerSeries O) (h : CubicCuspHyp ι ϖ₀ ϖ q Z) :
      x ∈ Ideal.comap q (Ideal.span {PowerSeries.C ϖ}) ↔ m < n := by
    have : (Ideal.comap q (Ideal.span {PowerSeries.C ϖ})).IsPrime := hP.comap q
    refine mem_iff_lt_of_pow_mul_eq hπ0 ?_ ?_ ?_ hrel
    · change q (ι ϖ₀) ∈ Ideal.span {PowerSeries.C ϖ}; rw [h.hϖ]; exact Ideal.subset_span rfl
    · exact h.pow_sq_mul_notMem hϖ (h.notMem_of_eval has)
    · exact h.pow_sq_mul_notMem hϖ (h.notMem_of_eval hay)
  rw [key q₁ h₁, key q₂ h₂]

end CubicPrimeEq

end Lib.HilbertModularForms.Silliman.Dyadic
