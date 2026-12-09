module

public import Lib.HilbertGalois.Rational.SplittingPrimes
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Explicit integral basis, conjugation, norm, and trace in `𝓞 (realQuadField d)`

* Definitions: `realQuadSqrtInt`, `realQuadOmega`, `realQuadConj`, `realQuadNorm`,
  `realQuadTrace`.
* Theorems: `realQuadOmega_sq`, `exists_unique_int_omega`, `realQuadConj_omega`,
  `realQuadConj_sqrtInt`, `realQuadConj_involutive`, `realQuadConj_mul_self`,
  `realQuadConj_add_self`, `realQuadNorm_eq`, `realQuadTrace_eq`, `realQuadNorm_sqrtInt`.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial
open scoped NumberField

namespace Lib.HilbertGalois.Rational

/-- `√d` as an algebraic integer in `𝓞 (realQuadField d)`. -/
def realQuadSqrtInt (d : ℕ) : 𝓞 (realQuadField d) :=
  ⟨realQuadSqrtMem d, ⟨X ^ 2 - C (d : ℤ), monic_X_pow_sub_C _ two_ne_zero, by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eq_intCast, Int.cast_natCast]
    exact sub_eq_zero.mpr (Subtype.ext (realQuadSqrt_sq d))⟩⟩

/-- The integral generator `ω = (1 + √d) / 2 ∈ 𝓞 (realQuadField d)` for `d ≡ 1 (mod 8)`. -/
def realQuadOmega (d : ℕ) (hd8 : d % 8 = 1) : 𝓞 (realQuadField d) :=
  ⟨(1 + realQuadSqrtMem d) / 2, by
    let m : ℤ := ((d : ℤ) - 1) / 4
    refine ⟨X ^ 2 - X - C m, by rw [sub_sub]; exact (monic_X_pow 2).sub_of_left (by compute_degree!), ?_⟩
    have hm : (4 : realQuadField d) * (m : realQuadField d) = (d : realQuadField d) - 1 := by
      exact_mod_cast (by omega : 4 * m = d - 1)
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eq_intCast]
    apply mul_left_cancel₀ (show (4 : realQuadField d) ≠ 0 by norm_num)
    have hsq : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
    linear_combination hsq - hm⟩

/-- The Galois involution `σ : 𝓞 K_d →+* 𝓞 K_d` induced by `quadGalAut d`. -/
def realQuadConj (d : ℕ) : 𝓞 (realQuadField d) →+* 𝓞 (realQuadField d) :=
  NumberField.RingOfIntegers.mapRingHom (quadGalAut d).toRingHom

/-- The integer norm `N_{K_d / ℚ}(x) ∈ ℤ` of an algebraic integer `x ∈ 𝓞 K_d`. -/
def realQuadNorm (d : ℕ) (x : 𝓞 (realQuadField d)) : ℤ :=
  Algebra.norm ℤ x

/-- The integer trace `Tr_{K_d / ℚ}(x) ∈ ℤ` of an algebraic integer `x ∈ 𝓞 K_d`. -/
def realQuadTrace (d : ℕ) (x : 𝓞 (realQuadField d)) : ℤ :=
  Algebra.trace ℤ (𝓞 (realQuadField d)) x

private lemma isIntegral_realQuadSqrt (d : ℕ) : IsIntegral ℚ (realQuadSqrt d) :=
  ⟨X ^ 2 - C (d : ℚ), monic_X_pow_sub_C _ two_ne_zero, by simp [realQuadSqrt_sq]⟩

private lemma realQuadSqrtMem_sq (d : ℕ) : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) :=
  Subtype.ext (realQuadSqrt_sq d)

private lemma realQuadSqrtInt_sq (d : ℕ) :
    realQuadSqrtInt d ^ 2 = (d : 𝓞 (realQuadField d)) :=
  Subtype.ext (realQuadSqrtMem_sq d)

private lemma rat_sq_ne_prime {d : ℕ} (hd : d.Prime) (r : ℚ) : r ^ 2 ≠ (d : ℚ) := fun hr2 ↦ by
  have hz : (d : ℤ) * (r.den : ℤ) ^ 2 = r.num ^ 2 := by
    exact_mod_cast (by rw [← hr2, ← mul_pow, Rat.mul_den_eq_num] :
      (d : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2)
  have hnat : d * r.den ^ 2 = r.num.natAbs ^ 2 := by
    have := congrArg Int.natAbs hz
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  obtain ⟨k, hk⟩ := hd.dvd_of_dvd_pow ⟨r.den ^ 2, hnat.symm⟩
  have hden2 : d * k ^ 2 = r.den ^ 2 := mul_left_cancel₀ hd.ne_zero (by rw [hnat, hk]; ring)
  exact hd.not_dvd_one (r.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ (hd.dvd_of_dvd_pow ⟨k ^ 2, hden2.symm⟩))

private lemma exists_int_add_int_mul_omega {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (x : 𝓞 (realQuadField d)) :
    ∃ u B : ℤ, x = (u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) *
      realQuadOmega d hd8 := by
  let K := realQuadField d
  let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis (isIntegral_realQuadSqrt d)
  obtain ⟨f, hf_deg, hf⟩ := pb.exists_eq_aeval (x : K)
  have hf_lt : f.natDegree < 2 := by
    rwa [← pb.finrank, finrank_realQuadField_of_prime hd] at hf_deg
  have hf_eq : f = C (f.coeff 0) + C (f.coeff 1) * X := by
    ext n; rcases n with _ | _ | n <;>
      [simp; simp; simp [coeff_eq_zero_of_natDegree_lt (show f.natDegree < n + 2 by omega)]]
  set a := f.coeff 0; set b := f.coeff 1; let σ := quadGalAut d
  have hx_eq : (x : K) = (a : K) + (b : K) * realQuadSqrtMem d := by
    rw [hf, hf_eq, map_add, map_mul, aeval_C, aeval_C, aeval_X]; rfl
  have hσx : σ (x : K) = (a : K) - (b : K) * realQuadSqrtMem d := by
    rw [hx_eq, map_add, map_mul, map_ratCast, map_ratCast, quadGalAut_sqrt hd]; ring
  have hσ_int : IsIntegral ℤ (σ (x : K)) :=
    (NumberField.RingOfIntegers.mapRingHom σ.toRingHom x).2
  have h2a_int : IsIntegral ℤ (2 * a) := isIntegral_algebraMap_iff.mp <|
    (show (x : K) + σ (x : K) = algebraMap ℚ K (2 * a) by
      rw [hσx, hx_eq, map_mul, map_ofNat]; simp only [eq_ratCast]; ring) ▸ x.2.add hσ_int
  have hc_int : IsIntegral ℤ (a ^ 2 - (d : ℚ) * b ^ 2) := isIntegral_algebraMap_iff.mp <|
    (show (x : K) * σ (x : K) = algebraMap ℚ K (a ^ 2 - (d : ℚ) * b ^ 2) by
      rw [hσx, hx_eq]; simp only [map_sub, map_pow, map_mul, map_natCast, eq_ratCast]
      linear_combination -((b : K) ^ 2) * realQuadSqrtMem_sq d) ▸ x.2.mul hσ_int
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2a_int
  obtain ⟨C, hC⟩ := IsIntegrallyClosed.isIntegral_iff.mp hc_int
  simp only [eq_intCast] at hA hC
  let q := 2 * b
  have hq_sq : (d : ℚ) * q ^ 2 = ((A ^ 2 - 4 * C : ℤ) : ℚ) := by push_cast; rw [hA, hC]; ring
  have hq_den : q.den = 1 := by
    have hz : (d : ℤ) * q.num ^ 2 = (A ^ 2 - 4 * C) * (q.den : ℤ) ^ 2 := by
      exact_mod_cast (by rw [← Rat.mul_den_eq_num, mul_pow, ← mul_assoc, hq_sq] :
        (d : ℚ) * (q.num : ℚ) ^ 2 = ((A ^ 2 - 4 * C : ℤ) : ℚ) * (q.den : ℚ) ^ 2)
    have hnat : d * q.num.natAbs ^ 2 = (A ^ 2 - 4 * C).natAbs * q.den ^ 2 := by
      have := congrArg Int.natAbs hz; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hdvd : q.den ^ 2 ∣ d := (q.reduced.symm.pow 2 2).dvd_of_dvd_mul_right
      ⟨(A ^ 2 - 4 * C).natAbs, hnat.trans (mul_comm _ _)⟩
    by_contra hne
    have hpow : q.den.minFac ^ 2 ∣ d :=
      (pow_dvd_pow_of_dvd (Nat.minFac_dvd q.den) 2).trans hdvd
    have heq : q.den.minFac = d :=
      ((hd.dvd_iff_eq (Nat.minFac_prime hne).ne_one).mp
        ((dvd_pow_self _ two_ne_zero).trans hpow)).symm
    rw [heq] at hpow; nlinarith [Nat.le_of_dvd hd.pos hpow, hd.two_le]
  let B : ℤ := q.num
  have hB : (B : ℚ) = 2 * b := by simpa [B, hq_den] using (Rat.mul_den_eq_num q).symm
  have h4 : 4 ∣ A ^ 2 - B ^ 2 := by
    have hz : A ^ 2 - (d : ℤ) * B ^ 2 = 4 * C := by
      exact_mod_cast (by push_cast; rw [hA, hB]; linarith [hC] :
        ((A ^ 2 - (d : ℤ) * B ^ 2 : ℤ) : ℚ) = ((4 * C : ℤ) : ℚ))
    have : (d : ℤ) - 1 = 4 * (((d : ℤ) - 1) / 4) := by omega
    exact ⟨C + ((d : ℤ) - 1) / 4 * B ^ 2, by nlinarith⟩
  obtain ⟨u, hu⟩ : 2 ∣ A - B := by
    have hev : Even (A ^ 2 - B ^ 2) :=
      even_iff_two_dvd.mpr (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4)
    rwa [Int.even_sub, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero,
      ← Int.even_sub, even_iff_two_dvd] at hev
  refine ⟨u, B, Subtype.ext ?_⟩
  change (x : K) = (u : K) + (B : K) * ((1 + realQuadSqrtMem d) / 2)
  have huq : (2 : K) * (u : K) = (A : K) - (B : K) := by exact_mod_cast hu.symm
  have hAq : (A : K) = 2 * (a : K) := by exact_mod_cast hA
  have hBq : (B : K) = 2 * (b : K) := by exact_mod_cast hB
  rw [hx_eq]; apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  linear_combination -hAq - hBq * realQuadSqrtMem d - huq

private lemma realQuad_int_unique {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) {u₁ B₁ u₂ B₂ : ℤ}
    (h : (u₁ : 𝓞 (realQuadField d)) + B₁ * realQuadOmega d hd8 =
      u₂ + B₂ * realQuadOmega d hd8) : u₁ = u₂ ∧ B₁ = B₂ := by
  have hK : (u₁ : realQuadField d) + (B₁ : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) =
      (u₂ : realQuadField d) + (B₂ : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) :=
    congrArg Subtype.val h
  have hB : B₁ = B₂ := by
    by_contra hne
    let r : ℚ := -(2 * (u₁ - u₂ : ℚ) + (B₁ - B₂ : ℚ)) / (B₁ - B₂ : ℚ)
    have hdenq : (B₁ - B₂ : ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    have hr0 : r * ((B₁ : ℚ) - B₂) = -(2 * ((u₁ : ℚ) - u₂) + ((B₁ : ℚ) - B₂)) :=
      div_mul_cancel₀ _ hdenq
    have hs : realQuadSqrtMem d = (r : realQuadField d) := by
      apply mul_left_cancel₀ (by exact_mod_cast hdenq : ((B₁ : realQuadField d) - B₂) ≠ 0)
      have hr := congrArg (algebraMap ℚ (realQuadField d)) hr0
      simp only [map_mul, map_sub, map_add, map_neg, map_ofNat, eq_ratCast, Rat.cast_intCast] at hr
      linear_combination 2 * hK - hr
    exact rat_sq_ne_prime hd r
      (by exact_mod_cast (by rw [← hs]; exact realQuadSqrtMem_sq d : (r : realQuadField d) ^ 2 = d))
  subst hB
  exact ⟨by exact_mod_cast (by linear_combination hK : (u₁ : realQuadField d) = u₂), rfl⟩

/-- Quadratic relation `ω² = ω + (d - 1) / 4`. -/
theorem realQuadOmega_sq {d : ℕ} (hd8 : d % 8 = 1) :
    realQuadOmega d hd8 ^ 2 = realQuadOmega d hd8 + (((d : ℤ) - 1) / 4 : ℤ) := by
  have hm : (4 : 𝓞 (realQuadField d)) * (((d : ℤ) - 1) / 4 : ℤ) =
      (d : 𝓞 (realQuadField d)) - 1 := by
    exact_mod_cast (by omega : (4 : ℤ) * (((d : ℤ) - 1) / 4) = d - 1)
  apply mul_left_cancel₀ (show (4 : 𝓞 (realQuadField d)) ≠ 0 by norm_num)
  rw [mul_add, hm]
  apply Subtype.ext
  change (4 : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) ^ 2 =
    (4 : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) + ((d : realQuadField d) - 1)
  linear_combination realQuadSqrtMem_sq d

/-- Every `x ∈ 𝓞 K_d` has a unique representation `x = u + B · ω` with `u, B ∈ ℤ`. -/
theorem exists_unique_int_omega {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (x : 𝓞 (realQuadField d)) :
    ∃! p : ℤ × ℤ, x = (p.1 : 𝓞 (realQuadField d)) + (p.2 : 𝓞 (realQuadField d)) *
      realQuadOmega d hd8 := by
  obtain ⟨u, B, hx⟩ := exists_int_add_int_mul_omega hd hd8 x
  refine ⟨(u, B), hx, fun ⟨u', B'⟩ hx' ↦ ?_⟩
  obtain ⟨hu, hB⟩ := realQuad_int_unique hd hd8 (hx.symm.trans hx')
  exact Prod.ext hu.symm hB.symm

/-- `σ(√d) = -√d` in `𝓞 K_d`. -/
theorem realQuadConj_sqrtInt {d : ℕ} (hd : d.Prime) :
    realQuadConj d (realQuadSqrtInt d) = -realQuadSqrtInt d :=
  Subtype.ext (quadGalAut_sqrt hd)

/-- `σ(ω) = 1 - ω` in `𝓞 K_d`. -/
theorem realQuadConj_omega {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) :
    realQuadConj d (realQuadOmega d hd8) = 1 - realQuadOmega d hd8 := by
  apply Subtype.ext
  change quadGalAut d ((1 + realQuadSqrtMem d) / 2) = 1 - (1 + realQuadSqrtMem d) / 2
  rw [map_div₀, map_add, map_one, map_ofNat, quadGalAut_sqrt hd]
  ring

/-- `σ(σ(x)) = x` in `𝓞 K_d`. -/
theorem realQuadConj_involutive {d : ℕ} (hd : d.Prime) (x : 𝓞 (realQuadField d)) :
    realQuadConj d (realQuadConj d x) = x :=
  Subtype.ext (quadGalAut_sq hd x)

private noncomputable def realQuadCoordMap {d : ℕ} (hd8 : d % 8 = 1) :
    (Fin 2 → ℤ) →ₗ[ℤ] 𝓞 (realQuadField d) where
  toFun v := (v 0 : 𝓞 (realQuadField d)) + (v 1 : 𝓞 (realQuadField d)) * realQuadOmega d hd8
  map_add' v w := by simp; ring
  map_smul' c v := by simp [zsmul_eq_mul]; ring

private noncomputable def realQuadCoordEquiv {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) :
    𝓞 (realQuadField d) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (LinearEquiv.ofBijective (realQuadCoordMap hd8)
    ⟨fun v w h ↦ by
      obtain ⟨h0, h1⟩ := realQuad_int_unique hd hd8 h
      ext i; fin_cases i <;> assumption,
     fun x ↦ by
      obtain ⟨⟨u, B⟩, h, _⟩ := exists_unique_int_omega hd hd8 x
      exact ⟨![u, B], by simp [realQuadCoordMap, h.symm]⟩⟩).symm

private lemma realQuadCoordEquiv_apply {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (u B : ℤ) :
    realQuadCoordEquiv hd hd8 ((u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) *
      realQuadOmega d hd8) = ![u, B] :=
  (realQuadCoordEquiv hd hd8).eq_symm_apply.mp
    (by simp [realQuadCoordEquiv, realQuadCoordMap])

private lemma realQuadNorm_trace_coord {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (u B : ℤ) :
    realQuadNorm d ((u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8) =
      u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 ∧
    realQuadTrace d ((u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8) =
      2 * u + B := by
  let b : Module.Basis (Fin 2) ℤ (𝓞 (realQuadField d)) :=
    Module.Basis.ofEquivFun (realQuadCoordEquiv hd hd8)
  let x := (u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8
  have hb0 : b 0 = 1 := by
    simp [b, realQuadCoordEquiv, realQuadCoordMap]
  have hb1 : b 1 = realQuadOmega d hd8 := by
    simp [b, realQuadCoordEquiv, realQuadCoordMap]
  have hcol0 : ∀ i : Fin 2, Algebra.leftMulMatrix b x i 0 = ![u, B] i := fun i ↦ by
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul,
      LinearMap.mul_apply', hb0, mul_one, Module.Basis.ofEquivFun_repr_apply,
      realQuadCoordEquiv_apply]
  have hx1 : x * realQuadOmega d hd8 =
      ((B * (((d : ℤ) - 1) / 4) : ℤ) : 𝓞 (realQuadField d)) +
        ((u + B : ℤ) : 𝓞 (realQuadField d)) * realQuadOmega d hd8 := by
    dsimp [x]; push_cast
    linear_combination (B : 𝓞 (realQuadField d)) * realQuadOmega_sq hd8
  have hcol1 : ∀ i : Fin 2, Algebra.leftMulMatrix b x i 1 = ![B * (((d : ℤ) - 1) / 4), u + B] i :=
    fun i ↦ by
      rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply', hb1, hx1, Module.Basis.ofEquivFun_repr_apply,
        realQuadCoordEquiv_apply]
  refine ⟨?_, ?_⟩
  · rw [realQuadNorm, Algebra.norm_eq_matrix_det b, Matrix.det_fin_two,
      hcol0 0, hcol1 1, hcol1 0, hcol0 1]
    simp; ring
  · rw [realQuadTrace, Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two,
      hcol0 0, hcol1 1]
    simp; ring

/-- `x * σ(x) = N(x)` in `𝓞 K_d`. -/
theorem realQuadConj_mul_self {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (x : 𝓞 (realQuadField d)) :
    x * realQuadConj d x = (realQuadNorm d x : 𝓞 (realQuadField d)) := by
  obtain ⟨⟨u, B⟩, rfl, _⟩ := exists_unique_int_omega hd hd8 x
  rw [(realQuadNorm_trace_coord hd hd8 u B).1, map_add, map_mul, map_intCast, map_intCast,
    realQuadConj_omega hd hd8]
  push_cast
  linear_combination -(B : 𝓞 (realQuadField d)) ^ 2 * realQuadOmega_sq hd8

/-- `x + σ(x) = Tr(x)` in `𝓞 K_d`. -/
theorem realQuadConj_add_self {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (x : 𝓞 (realQuadField d)) :
    x + realQuadConj d x = (realQuadTrace d x : 𝓞 (realQuadField d)) := by
  obtain ⟨⟨u, B⟩, rfl, _⟩ := exists_unique_int_omega hd hd8 x
  rw [(realQuadNorm_trace_coord hd hd8 u B).2, map_add, map_mul, map_intCast, map_intCast,
    realQuadConj_omega hd hd8]
  push_cast; ring

/-- Coordinate formula `N(u + B ω) = u² + u B - ((d - 1)/4) B²` and `Tr(u + B ω) = 2 u + B`. -/
theorem realQuadNorm_trace_omega {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (u B : ℤ) :
    realQuadNorm d ((u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8) =
      u ^ 2 + u * B - ((d : ℤ) - 1) / 4 * B ^ 2 ∧
    realQuadTrace d ((u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8) =
      2 * u + B :=
  realQuadNorm_trace_coord hd hd8 u B

/-- `N(√d) = -d` and `Tr(√d) = 0`. -/
theorem realQuadNorm_trace_sqrtInt {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) :
    realQuadNorm d (realQuadSqrtInt d) = -(d : ℤ) ∧
    realQuadTrace d (realQuadSqrtInt d) = 0 := by
  refine ⟨Int.cast_injective (α := 𝓞 (realQuadField d)) ?_,
    Int.cast_injective (α := 𝓞 (realQuadField d)) ?_⟩
  · rw [← realQuadConj_mul_self hd hd8, realQuadConj_sqrtInt hd]
    push_cast
    rw [mul_neg, ← sq, realQuadSqrtInt_sq d]
  · rw [← realQuadConj_add_self hd hd8, realQuadConj_sqrtInt hd, add_neg_cancel, Int.cast_zero]

end Lib.HilbertGalois.Rational
