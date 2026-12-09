module

public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.PowerSeries.Weierstrass.HeightOne

/-!
# Frobenius-Twisted Verschiebung Eisenstein Property and Local Domain Quotient

Proves:
1. `frob_twisted_verschiebung_eisenstein`: over `k⟦t⟧`, the quotient power series
   `H_b(T) = h((V_2 ∘ … ∘ V_b)(T))` satisfies the exact Eisenstein conditions of degree `2^{b-1}`.
2. `eisenstein_powerSeries_quot_isLocalDomain`: any power series `H ∈ k⟦t⟧⟦T⟧` satisfying
   `coeff 0 H = t`, `∀ i < d, t ∣ coeff i H` (`1 ≤ d`), and `IsUnit (coeff d H)` factors via
   Weierstrass preparation as `u * P` with `P` Eisenstein of degree `d`, so
   `k⟦t⟧⟦T⟧ ⧸ (H)` is a local integral domain!
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open PowerSeries IsLocalRing IsDiscreteValuationRing

section Char2Eisenstein

/-- **Exact Eisenstein valuation theorem for Frobenius-twisted `V_1(V_2(...V_b(T))) / (V_2(...V_b(T)))`:**
Over `R = k⟦t⟧` (`k` a field), let `V₁(T) = T * h(T)` where `h(T) = t + u * T + O(T²)`
with `u(0) ≠ 0`. For each `m ≥ 1`, let `V_m(T)` have `V_m(0) = 0`, `t ∣ coeff 1 (V_m)`,
and `IsUnit (coeff 2 (V_m))` in `k⟦t⟧`.
Then for every `r : ℕ` (`b = r + 1`), letting `S_r = V_2 ∘ ... ∘ V_{r+1}` (`S_0 = T`),
`H := subst (S r) h` satisfies:
1. `coeff 0 H = t`,
2. `∀ i < 2^r, t ∣ coeff i H`,
3. `IsUnit (coeff (2^r) H)`. -/
theorem frob_twisted_verschiebung_eisenstein
    {k : Type*} [Field k]
    (h : PowerSeries (PowerSeries k))
    (hh0 : PowerSeries.coeff 0 h = PowerSeries.X)
    (hh1 : IsUnit (PowerSeries.coeff 1 h))
    (V : ℕ → PowerSeries (PowerSeries k))
    (hV0 : ∀ m, PowerSeries.coeff 0 (V m) = 0)
    (hV1 : ∀ m, PowerSeries.X ∣ PowerSeries.coeff 1 (V m))
    (hV2 : ∀ m, IsUnit (PowerSeries.coeff 2 (V m))) :
    let S : ℕ → PowerSeries (PowerSeries k) := fun r ↦
      Nat.rec PowerSeries.X (fun n acc ↦ PowerSeries.subst acc (V (n + 2))) r
    ∀ r : ℕ,
      let H := PowerSeries.subst (S r) h
      PowerSeries.coeff 0 H = PowerSeries.X ∧
      (∀ i < 2 ^ r, PowerSeries.X ∣ PowerSeries.coeff i H) ∧
      IsUnit (PowerSeries.coeff (2 ^ r) H) := by
  intro S
  let π : PowerSeries k →+* k := PowerSeries.constantCoeff
  have hdvd_iff (a : PowerSeries k) : PowerSeries.X ∣ a ↔ π a = 0 := by
    constructor
    · rintro ⟨q, rfl⟩; simp [π]
    · intro h0
      refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) a, ?_⟩
      ext n; cases n with
      | zero => simpa [π] using h0
      | succ n => simp
  have hunit_iff (a : PowerSeries k) : IsUnit a ↔ π a ≠ 0 := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  have hconst_subst (F G : PowerSeries (PowerSeries k)) (hG0 : PowerSeries.constantCoeff G = 0) :
      PowerSeries.constantCoeff (PowerSeries.subst G F) = PowerSeries.constantCoeff F := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero hG0)]
    rw [finsum_eq_single _ 0]
    · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [pow_succ, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hG0, mul_zero, smul_zero]
  have hsubst_lead : ∀ (F G : PowerSeries (PowerSeries k)) (d₁ d₂ : ℕ),
      1 ≤ d₁ → 1 ≤ d₂ →
      PowerSeries.constantCoeff G = 0 →
      (∀ i < d₁, π (PowerSeries.coeff i F) = 0) → π (PowerSeries.coeff d₁ F) ≠ 0 →
      (∀ j < d₂, π (PowerSeries.coeff j G) = 0) → π (PowerSeries.coeff d₂ G) ≠ 0 →
      (∀ i < d₁ * d₂, π (PowerSeries.coeff i (PowerSeries.subst G F)) = 0) ∧
      π (PowerSeries.coeff (d₁ * d₂) (PowerSeries.subst G F)) ≠ 0 := by
    intro F G d₁ d₂ hd₁ hd₂ hG0 hF_lt hF_eq hG_lt hG_eq
    have hG_has : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
    have hmap_subst : PowerSeries.map π (PowerSeries.subst G F) =
        PowerSeries.subst (PowerSeries.map π G) (PowerSeries.map π F) :=
      PowerSeries.map_subst (h := π) hG_has F
    have hpow_lead (n : ℕ) :
        (∀ j < n * d₂, PowerSeries.coeff j ((PowerSeries.map π G) ^ n) = 0) ∧
        PowerSeries.coeff (n * d₂) ((PowerSeries.map π G) ^ n) = (π (PowerSeries.coeff d₂ G)) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ]
        constructor
        · intro j hj
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases h1 : p.1 < n * d₂
          · rw [ih.1 p.1 h1, zero_mul]
          · have h2 : p.2 < d₂ := by nlinarith
            rw [PowerSeries.coeff_map, hG_lt p.2 h2, mul_zero]
        · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n * d₂, d₂)]
          · rw [ih.2, PowerSeries.coeff_map]
          · intro p hp hne
            have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            have hmul_eq : (n + 1) * d₂ = n * d₂ + d₂ := by ring
            rw [hmul_eq] at hadd
            rcases lt_trichotomy p.1 (n * d₂) with hlt | heq | hgt
            · rw [ih.1 p.1 hlt, zero_mul]
            · exact absurd (Prod.ext heq (by omega)) hne
            · have h2 : p.2 < d₂ := by omega
              rw [PowerSeries.coeff_map, hG_lt p.2 h2, mul_zero]
          · intro h
            exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by ring)) h
    have hcoeff_subst (m : ℕ) :
        π (PowerSeries.coeff m (PowerSeries.subst G F)) =
          ∑ n ∈ Finset.range (m + 1),
            π (PowerSeries.coeff n F) * PowerSeries.coeff m ((PowerSeries.map π G) ^ n) := by
      rw [← PowerSeries.coeff_map, hmap_subst]
      have hGπ0 : PowerSeries.constantCoeff (PowerSeries.map π G) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0, map_zero]
      rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero hGπ0)]
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (m + 1))]
      · refine Finset.sum_congr rfl fun n _ ↦ by simp [PowerSeries.coeff_map]
      · intro n hn
        simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
        by_contra hle; push Not at hle
        apply hn
        have hlt : m < n * d₂ := by nlinarith
        rw [(hpow_lead n).1 m hlt, smul_zero]
    constructor
    · intro i hi
      rw [hcoeff_subst i]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      by_cases h1 : n < d₁
      · rw [hF_lt n h1, zero_mul]
      · have h2 : i < n * d₂ := by nlinarith
        rw [(hpow_lead n).1 i h2, mul_zero]
    · rw [hcoeff_subst (d₁ * d₂), Finset.sum_eq_single d₁]
      · rw [(hpow_lead d₁).2]
        exact mul_ne_zero hF_eq (pow_ne_zero d₁ hG_eq)
      · intro n _ hne
        rcases lt_trichotomy n d₁ with hlt | rfl | hgt
        · rw [hF_lt n hlt, zero_mul]
        · exact absurd rfl hne
        · have h2 : d₁ * d₂ < n * d₂ := Nat.mul_lt_mul_of_pos_right hgt (by omega)
          rw [(hpow_lead n).1 _ h2, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (by nlinarith)) h
  have hS : ∀ r : ℕ,
      PowerSeries.constantCoeff (S r) = 0 ∧
      (∀ i < 2 ^ r, π (PowerSeries.coeff i (S r)) = 0) ∧
      π (PowerSeries.coeff (2 ^ r) (S r)) ≠ 0 := by
    intro r
    induction r with
    | zero =>
      refine ⟨by simp [S], fun i hi ↦ ?_, by simp [S, π]⟩
      obtain rfl : i = 0 := by omega
      simp [S, π]
    | succ r ih =>
      have h0 : PowerSeries.constantCoeff (S (r + 1)) = 0 := by
        change PowerSeries.constantCoeff (PowerSeries.subst (S r) (V (r + 2))) = 0
        rw [hconst_subst _ _ ih.1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hV0]
      have hV_lt : ∀ i < 2, π (PowerSeries.coeff i (V (r + 2))) = 0 := fun i hi ↦ by
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · rw [hV0, map_zero]
        · exact (hdvd_iff _).mp (hV1 (r + 2))
      have hV_eq : π (PowerSeries.coeff 2 (V (r + 2))) ≠ 0 := (hunit_iff _).mp (hV2 (r + 2))
      have hstep := hsubst_lead (V (r + 2)) (S r) 2 (2 ^ r) (by omega) (Nat.one_le_two_pow)
        ih.1 hV_lt hV_eq ih.2.1 ih.2.2
      rw [show 2 * 2 ^ r = 2 ^ (r + 1) by ring] at hstep
      exact ⟨h0, hstep.1, hstep.2⟩
  intro r
  have hSr := hS r
  have hH0 : PowerSeries.coeff 0 (PowerSeries.subst (S r) h) = PowerSeries.X := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hconst_subst _ _ hSr.1]
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hh0
  have hh_lt : ∀ i < 1, π (PowerSeries.coeff i h) = 0 := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [hh0]; simp [π]
  have hh_eq : π (PowerSeries.coeff 1 h) ≠ 0 := (hunit_iff _).mp hh1
  have hstep := hsubst_lead h (S r) 1 (2 ^ r) le_rfl Nat.one_le_two_pow
    hSr.1 hh_lt hh_eq hSr.2.1 hSr.2.2
  rw [one_mul] at hstep
  exact ⟨hH0, fun i hi ↦ (hdvd_iff _).mpr (hstep.1 i hi), (hunit_iff _).mpr hstep.2⟩

/-- Over `R = k⟦t⟧` (`k` a field), any power series `H ∈ k⟦t⟧⟦T⟧` with `coeff 0 H = t`,
`∀ i < d, t ∣ coeff i H` (`1 ≤ d`), and `IsUnit (coeff d H)` factors as `u * P` for an Eisenstein
distinguished polynomial `P ∈ k⟦t⟧[T]` of degree `d`. Consequently, `k⟦t⟧⟦T⟧ ⧸ Ideal.span {H}` is
a local integral domain. -/
theorem eisenstein_powerSeries_quot_isLocalDomain
    {k : Type*} [Field k] {d : ℕ} (hd : 1 ≤ d)
    (H : PowerSeries (PowerSeries k))
    (hH0 : PowerSeries.coeff 0 H = PowerSeries.X)
    (hHlt : ∀ i < d, PowerSeries.X ∣ PowerSeries.coeff i H)
    (hHd : IsUnit (PowerSeries.coeff d H)) :
    IsDomain (PowerSeries (PowerSeries k) ⧸ Ideal.span {H}) ∧
      IsLocalRing (PowerSeries (PowerSeries k) ⧸ Ideal.span {H}) := by
  classical
  let R := PowerSeries k
  have hmax : maximalIdeal R = Ideal.span {PowerSeries.X} := by
    ext a
    rw [mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      not_ne_iff, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have : IsAdicComplete (maximalIdeal R) R := hmax ▸ inferInstance
  have hHne : H ≠ 0 := fun h0 ↦ by
    have : IsUnit (0 : R) := by simp [h0] at hHd
    exact not_isUnit_zero this
  obtain ⟨m, P, u, hm, hdeg, hPdist, hHfac⟩ :=
    PowerSeries.exists_pow_mul_distinguished_mul_unit (PowerSeries.irreducible_X (R := k)) hHne
  have hmu0 : H.muInvariant = 0 := by
    refine le_antisymm ?_ bot_le
    have hle := H.muInvariant_le_addVal_coeff d
    rwa [addVal_eq_zero_iff.mpr hHd] at hle
  have hm0 : m = 0 := by exact_mod_cast hm.symm.trans hmu0
  subst hm0
  have hH_eq : H = (u : PowerSeries R) * (P : PowerSeries R) := by
    simpa using hHfac
  have hlam : H.lambdaInvariant = d := by
    rw [PowerSeries.lambdaInvariant_eq_iff]
    refine ⟨by rw [addVal_eq_zero_iff.mpr hHd, hmu0], fun i hi ↦ ?_⟩
    rw [hmu0]
    have hmem : PowerSeries.coeff i H ∈ maximalIdeal R := hmax ▸ Ideal.mem_span_singleton.mpr (hHlt i hi)
    exact pos_iff_ne_zero.mpr fun h0 ↦
      (mem_maximalIdeal _).mp hmem (addVal_eq_zero_iff.mp h0)
  have hPdeg : P.natDegree = d := hdeg.trans hlam
  have hP0_not : P.coeff 0 ∉ maximalIdeal R ^ 2 := by
    have hcoeff0 : PowerSeries.coeff 0 H =
        PowerSeries.constantCoeff (u : PowerSeries R) * P.coeff 0 := by
      rw [hH_eq, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    rw [hH0] at hcoeff0
    intro hmem2
    rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem2
    obtain ⟨q, hq⟩ := hmem2
    have hX2 : (PowerSeries.X : R) ^ 2 ∣ PowerSeries.X := by
      refine ⟨PowerSeries.constantCoeff (u : PowerSeries R) * q, ?_⟩
      calc (PowerSeries.X : R) = PowerSeries.constantCoeff (u : PowerSeries R) * P.coeff 0 := hcoeff0
        _ = PowerSeries.constantCoeff (u : PowerSeries R) * (PowerSeries.X ^ 2 * q) := by rw [hq]
        _ = PowerSeries.X ^ 2 * (PowerSeries.constantCoeff (u : PowerSeries R) * q) := by ring
    obtain ⟨r, hr⟩ := hX2
    have h1 : (1 : R) = PowerSeries.X * r := by
      have hmul : PowerSeries.X * 1 = PowerSeries.X * (PowerSeries.X * r) := by
        calc (PowerSeries.X : R) * 1 = PowerSeries.X := mul_one _
          _ = PowerSeries.X ^ 2 * r := hr
          _ = PowerSeries.X * (PowerSeries.X * r) := by ring
      exact mul_left_cancel₀ (PowerSeries.irreducible_X (R := k)).ne_zero hmul
    exact (PowerSeries.irreducible_X (R := k)).not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, h1.symm⟩)
  have hPeis : P.IsEisensteinAt (maximalIdeal R) :=
    hPdist.monic.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal R).ne_top
      (fun {n} hn ↦ hPdist.mem hn) hP0_not
  have hPirr : Irreducible P :=
    hPeis.irreducible (maximalIdeal.isMaximal R).isPrime hPdist.monic.isPrimitive (by omega)
  have hPprime : Prime (P : PowerSeries R) :=
    hPdist.prime_coe_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr)
  have hspan_eq : Ideal.span {H} = Ideal.span {(P : PowerSeries R)} := by
    rw [hH_eq]
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨u⁻¹, by
      change (u : PowerSeries R) * (P : PowerSeries R) * ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) = (P : PowerSeries R)
      calc (u : PowerSeries R) * (P : PowerSeries R) * ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)
          = (P : PowerSeries R) * ((u : PowerSeries R) * ((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by ring
        _ = (P : PowerSeries R) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
  have hprime_ideal : (Ideal.span {H}).IsPrime := by
    rw [hspan_eq]
    exact (Ideal.span_singleton_prime hPprime.ne_zero).mpr hPprime
  have : (Ideal.span {H}).IsPrime := hprime_ideal
  have : IsDomain (PowerSeries R ⧸ Ideal.span {H}) := Ideal.Quotient.isDomain (Ideal.span {H})
  exact ⟨inferInstance, IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {H}))
    Ideal.Quotient.mk_surjective⟩

end Char2Eisenstein

end Lib.HilbertModularForms.Silliman.Dyadic
