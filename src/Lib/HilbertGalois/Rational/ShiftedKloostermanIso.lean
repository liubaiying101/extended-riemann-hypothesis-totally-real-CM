module

public import Lib.HilbertGalois.Rational.DLevel
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
public import Lib.HilbertGalois.Rational.ShiftedKloostermanCongr
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.CoprimeRepresentative

/-!
# Coprime-representative norm-1 isometry for `shiftedKernelKloosterman`
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Constructs `(ν₀, φ)` realizing the global norm-1 isometry `𝓞 K_d →+ (𝔟')²` modulo `N a₁`. -/
theorem exists_shifted_kloosterman_map {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰)
    (h𝔟_cop : IsCoprime 𝔟.1 (liftLevel d (dLevel d 𝔫)).1)
    (m : ℕ) {a₁ : ℕ} (ha₁ : 1 ≤ a₁)
    (νB : 𝓞 (realQuadField d)) (hνB : νB ∈ shiftedSqConjIdeal d 𝔟) :
    let N := Ideal.absNorm 𝔫.1
    let N₁' := kernelCofactor 𝔫 ψ
    let B := Ideal.absNorm 𝔟.1
    let M := N * a₁
    ¬ d ∣ B ∧
    ∃ (ν₀ : 𝓞 (realQuadField d)) (φ : 𝓞 (realQuadField d) →+ shiftedSqConjIdeal d 𝔟),
      (∀ k y : 𝓞 (realQuadField d), (φ (k * y)).1 = k * (φ y).1) ∧
      (∀ y : 𝓞 (realQuadField d),
        (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d (φ y).1 / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) then
          kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), (φ y).1, -((realQuadNorm d (φ y).1 / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
            Complex.exp (2 * Real.pi * Complex.I * (((realQuadSymp d νB (φ y).1 / (B : ℤ) ^ 2 : ℤ) : ℂ) / (M : ℂ))) else 0) =
        (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) then
          kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), y, -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
            Complex.exp (2 * Real.pi * Complex.I * ((realQuadSymp d ν₀ y : ℂ) / (M : ℂ))) else 0)) ∧
      (∀ Y ∈ shiftedSqConjIdeal d 𝔟, ∃ y : 𝓞 (realQuadField d), ∃ Z ∈ shiftedSqConjIdeal d 𝔟,
        (φ y : 𝓞 (realQuadField d)) = Y + (M : 𝓞 (realQuadField d)) * Z) ∧
      (∀ y : 𝓞 (realQuadField d), (∃ Z ∈ shiftedSqConjIdeal d 𝔟,
        (φ y : 𝓞 (realQuadField d)) = (M : 𝓞 (realQuadField d)) * Z) →
        ∃ z : 𝓞 (realQuadField d), y = (M : 𝓞 (realQuadField d)) * z) ∧
      (∀ r ∈ Nat.divisors a₁,
        (((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν₀ ↔
          νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟)) ∧
      (∀ r ∈ Nat.divisors a₁, ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν₀ →
        ((realQuadNorm d ν₀ / (r : ℤ) ^ 2 : ℤ) : ZMod (N * (a₁ / r))) =
          (((realQuadNorm d νB / ((B : ℤ) ^ 2)) / (r : ℤ) ^ 2 : ℤ) : ZMod (N * (a₁ / r)))) := by
  dsimp only; let _ := hdN; have hd : d.Prime := Fact.out
  set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ; set N₁' := kernelCofactor 𝔫 ψ
  set B := Ideal.absNorm 𝔟.1; set M := N * a₁; set Q := N * d * a₁ ^ 3
  obtain ⟨hf'N, _, hN₁'0, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hN0 : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫; have hB0 : B ≠ 0 := absNorm_quadIdeal_ne_zero 𝔟
  have hM_pos : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero hN0) ha₁
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hN0) hd.pos) (pow_pos ha₁ 3)
  have hdLevel_norm : Ideal.absNorm (dLevel d 𝔫).1 = N * d := by
    simp only [dLevel, hd.ne_zero, ↓reduceDIte, Submonoid.coe_mul, map_mul, N]
    rw [Ideal.absNorm_span_singleton, show (d : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) d by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]
  have hcop_sub : ∀ {I : Ideal (𝓞 (realQuadField d))} {n₁ n₂ : ℕ},
      n₁ ∣ n₂ → IsCoprime I (Ideal.span {(n₂ : 𝓞 (realQuadField d))}) →
      IsCoprime I (Ideal.span {(n₁ : 𝓞 (realQuadField d))}) := fun {I n₁ n₂} ⟨k, hk⟩ h ↦ by
    rw [Ideal.isCoprime_iff_sup_eq] at h ⊢
    exact top_le_iff.mp (h ▸ sup_le le_sup_left (le_sup_of_le_right (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr ⟨(k : 𝓞 _), by rw [hk]; push_cast; ring⟩)))))
  have h𝔟_cop_d : IsCoprime 𝔟.1 (Ideal.span {(d : 𝓞 (realQuadField d))}) :=
    hcop_sub (dvd_mul_left d N) (by simpa [liftLevel_eq_span_absNorm, hdLevel_norm] using h𝔟_cop)
  have h𝔟_d : ¬ d ∣ B := fun hdB ↦ hd.not_dvd_one
    ((Ideal.absNorm_coprime_of_isCoprime_span_natCast h𝔟_cop_d) ▸ Nat.dvd_gcd hdB dvd_rfl)
  let 𝔔 : (Ideal (𝓞 (realQuadField d)))⁰ := ⟨Ideal.span {(Q : 𝓞 (realQuadField d))},
    Ideal.span_singleton_nonZeroDivisors.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hQ_pos.ne'))⟩
  obtain ⟨u, 𝔧, hu0, hupos, hu_eq, h𝔧_cop⟩ := exists_isTotallyPositive_span_eq_mul_isCoprime 𝔟 𝔔
  obtain ⟨v, 𝔠, hv0, hvpos, hv_eq, h𝔠_cop⟩ := exists_isTotallyPositive_span_eq_mul_isCoprime 𝔧 𝔔
  have h_uv_id : Ideal.span {v} * 𝔟.1 = Ideal.span {u} * 𝔠.1 := by
    rw [hv_eq, mul_comm 𝔧.1 𝔠.1, mul_assoc, mul_comm 𝔧.1 𝔟.1, ← hu_eq, mul_comm]
  set u' := realQuadConj d u; set v' := realQuadConj d v; set C := Ideal.absNorm 𝔠.1
  have hu'0 : u' ≠ 0 := fun h ↦ hu0 (by rw [← realQuadConj_involutive hd u]; exact (congrArg (realQuadConj d) h).trans (map_zero _))
  have hv'0 : v' ≠ 0 := fun h ↦ hv0 (by rw [← realQuadConj_involutive hd v]; exact (congrArg (realQuadConj d) h).trans (map_zero _))
  have hC0 : C ≠ 0 := absNorm_quadIdeal_ne_zero 𝔠
  have h_uv_sq : Ideal.span {v' ^ 2} * shiftedSqConjIdeal d 𝔟 =
      Ideal.span {u' ^ 2} * shiftedSqConjIdeal d 𝔠 := by
    have h := congrArg (fun I ↦ (Ideal.map (realQuadConj d) I) ^ 2) h_uv_id
    change Ideal.span {v' ^ 2} * (Ideal.map (realQuadConj d) 𝔟.1) ^ 2 =
      Ideal.span {u' ^ 2} * (Ideal.map (realQuadConj d) 𝔠.1) ^ 2
    simpa only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, mul_pow, Ideal.span_singleton_pow] using h
  have norm_tp : ∀ {x : 𝓞 (realQuadField d)}, x ≠ 0 → IsTotallyPositive (x : realQuadField d) →
      0 < realQuadNorm d x := fun {x} hx0 hxp ↦
    Int.cast_pos.mp ((Algebra.coe_norm_int x).symm ▸ norm_pos_of_isTotallyPositive (RingOfIntegers.coe_ne_zero_iff.mpr hx0) hxp)
  have hNu_pos := norm_tp hu0 hupos; have hNv_pos := norm_tp hv0 hvpos
  have hNvB_eq : realQuadNorm d v * (B : ℤ) = realQuadNorm d u * (C : ℤ) := by
    have hn := congrArg (fun I ↦ (Ideal.absNorm I : ℤ)) h_uv_id
    simp only [map_mul, Ideal.absNorm_span_singleton, Nat.cast_mul, Int.natCast_natAbs] at hn
    change |(realQuadNorm d v : ℤ)| * (B : ℤ) = |(realQuadNorm d u : ℤ)| * (C : ℤ) at hn
    rwa [abs_of_pos hNv_pos, abs_of_pos hNu_pos] at hn
  have hnorm_div_sq : ∀ {A B_id : 𝓞 (realQuadField d)}, A ∈ shiftedSqConjIdeal d 𝔟 →
      B_id ∈ shiftedSqConjIdeal d 𝔠 → v' ^ 2 * A = u' ^ 2 * B_id →
      realQuadNorm d A / (B : ℤ) ^ 2 = realQuadNorm d B_id / (C : ℤ) ^ 2 := fun {A B_id} hA hB_id heq ↦ by
    obtain ⟨hBA, _, _⟩ := sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hA hA
    obtain ⟨hCB, _, _⟩ := sq_absNorm_dvd_of_mem_sqConj hd8 𝔠 hB_id hB_id
    have hnv : realQuadNorm d v ^ 2 * realQuadNorm d A = realQuadNorm d u ^ 2 * realQuadNorm d B_id := by
      have h := congrArg (realQuadNorm d) heq
      rw [realQuadNorm_mul, realQuadNorm_mul] at h
      have hpv : realQuadNorm d (v' ^ 2) = realQuadNorm d v ^ 2 := by
        change Algebra.norm ℤ (v' ^ 2) = _; rw [map_pow]; exact congrArg (· ^ 2) (realQuadConj_norm hd hd8 v)
      have hpu : realQuadNorm d (u' ^ 2) = realQuadNorm d u ^ 2 := by
        change Algebra.norm ℤ (u' ^ 2) = _; rw [map_pow]; exact congrArg (· ^ 2) (realQuadConj_norm hd hd8 u)
      rwa [hpv, hpu] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hNu_pos.ne' (Int.ofNat_ne_zero.mpr hC0))) (by
      calc (realQuadNorm d u * (C : ℤ)) ^ 2 * (realQuadNorm d A / (B : ℤ) ^ 2)
          = (realQuadNorm d v * (B : ℤ)) ^ 2 * (realQuadNorm d A / (B : ℤ) ^ 2) := by rw [hNvB_eq]
        _ = realQuadNorm d v ^ 2 * ((B : ℤ) ^ 2 * (realQuadNorm d A / (B : ℤ) ^ 2)) := by ring
        _ = realQuadNorm d u ^ 2 * ((C : ℤ) ^ 2 * (realQuadNorm d B_id / (C : ℤ) ^ 2)) := by
          rw [Int.mul_ediv_cancel' hBA, hnv, Int.mul_ediv_cancel' hCB]
        _ = _ := by ring)
  have h𝔠'_cop : IsCoprime (shiftedSqConjIdeal d 𝔠) 𝔔.1 := by
    refine IsCoprime.pow_left (Ideal.isCoprime_iff_sup_eq.mpr ?_)
    rw [Ideal.isCoprime_iff_sup_eq] at h𝔠_cop
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (h𝔠_cop ▸ Submodule.mem_top : (1 : 𝓞 _) ∈ _)
    obtain ⟨y', rfl⟩ := Ideal.mem_span_singleton.mp hy
    have hxy' : realQuadConj d x + (Q : 𝓞 _) * realQuadConj d y' = 1 := by simpa using congrArg (realQuadConj d) hxy
    exact top_le_iff.mp (fun z _ ↦ mul_one z ▸ Ideal.mul_mem_left _ z
      (hxy' ▸ Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hx))
        (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨realQuadConj d y', by ring⟩))))
  obtain ⟨e, he_mem, fQ, hfQ_mem, he_eq⟩ := Submodule.mem_sup.mp
    ((Ideal.isCoprime_iff_sup_eq.mp h𝔠'_cop) ▸ Submodule.mem_top : (1 : 𝓞 _) ∈ _)
  obtain ⟨f₀, rfl⟩ := Ideal.mem_span_singleton.mp hfQ_mem
  have he_sub : e = 1 + ((-(Q : ℤ) : ℤ) : 𝓞 (realQuadField d)) * f₀ := by rw [eq_sub_of_add_eq he_eq]; push_cast; ring
  have hNe_dvd : (Q : ℤ) ∣ realQuadNorm d e - 1 := by
    rw [he_sub, realQuadNorm_add_mul_int hd hd8 (-(Q : ℤ)) 1 f₀, show realQuadNorm d 1 = 1 from map_one _]
    exact ⟨-realQuadTrace d (realQuadConj d 1 * f₀) + (Q : ℤ) * realQuadNorm d f₀, by ring⟩
  have hC_cop_Q : Nat.Coprime C Q := Ideal.absNorm_coprime_of_isCoprime_span_natCast h𝔠_cop
  obtain ⟨ν_𝔠, hν_𝔠_mem, hν_𝔠_eq⟩ := Ideal.mem_span_singleton_mul.mp
    (h_uv_sq ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (v' ^ 2)) hνB)
  have hprod_C : 𝔠.1 ^ 2 * (conjIdeal d 𝔠).1 ^ 2 = Ideal.span {((C ^ 2 : ℕ) : 𝓞 (realQuadField d))} := by
    rw [← mul_pow, mul_conjIdeal_eq_span_absNorm hd8 𝔠, Ideal.span_singleton_pow, Nat.cast_pow]
  have he_conj_mem : realQuadConj d e ∈ 𝔠.1 ^ 2 := by
    refine (mem_map_conj_iff hd _ _).mp ?_; rw [Ideal.map_pow]; exact he_mem
  obtain ⟨w₀, hw₀⟩ := Ideal.mem_span_singleton.mp (hprod_C ▸ Ideal.mul_mem_mul he_conj_mem hν_𝔠_mem)
  set ν₀ : 𝓞 (realQuadField d) := (C : 𝓞 (realQuadField d)) * w₀
  have hCν₀ : (C : 𝓞 (realQuadField d)) * ν₀ = realQuadConj d e * ν_𝔠 := by
    dsimp [ν₀]; rw [← mul_assoc, ← sq, ← Nat.cast_pow, ← hw₀]
  obtain ⟨hC_ν𝔠, _, _⟩ := sq_absNorm_dvd_of_mem_sqConj hd8 𝔠 hν_𝔠_mem hν_𝔠_mem
  have hNν₀ : realQuadNorm d ν₀ = realQuadNorm d e * (realQuadNorm d νB / (B : ℤ) ^ 2) := by
    rw [hnorm_div_sq hνB hν_𝔠_mem hν_𝔠_eq.symm]
    have hn : realQuadNorm d (C : 𝓞 _) * realQuadNorm d ν₀ = realQuadNorm d (realQuadConj d e) * realQuadNorm d ν_𝔠 := by
      rw [← realQuadNorm_mul, ← realQuadNorm_mul, hCν₀]
    rw [realQuadNorm_natCast hd hd8 C, realQuadConj_norm hd hd8 e] at hn
    exact mul_left_cancel₀ (pow_ne_zero 2 (Int.ofNat_ne_zero.mpr hC0)) (by rw [hn, mul_left_comm, Int.mul_ediv_cancel' hC_ν𝔠])
  have hφ_ex : ∀ y : 𝓞 (realQuadField d), ∃ Y ∈ shiftedSqConjIdeal d 𝔟,
      v' ^ 2 * Y = u' ^ 2 * (C : 𝓞 (realQuadField d)) * e * y := fun y ↦ Ideal.mem_span_singleton_mul.mp (by
    rw [h_uv_sq, show u' ^ 2 * (C : 𝓞 _) * e * y = u' ^ 2 * ((C : 𝓞 _) * y * e) by ring]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_left _ _ he_mem))
  let φ : 𝓞 (realQuadField d) →+ shiftedSqConjIdeal d 𝔟 :=
    { toFun := fun y ↦ ⟨(hφ_ex y).choose, (hφ_ex y).choose_spec.1⟩
      map_zero' := Subtype.ext (mul_left_cancel₀ (pow_ne_zero 2 hv'0) (by
        dsimp; rw [(hφ_ex 0).choose_spec.2]; simp only [mul_zero]))
      map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_left_cancel₀ (pow_ne_zero 2 hv'0) (by
        have h0 := (hφ_ex (y₁ + y₂)).choose_spec.2
        have h1 := (hφ_ex y₁).choose_spec.2; have h2 := (hφ_ex y₂).choose_spec.2
        change v' ^ 2 * (hφ_ex (y₁ + y₂)).choose = v' ^ 2 * ((hφ_ex y₁).choose + (hφ_ex y₂).choose)
        rw [h0, mul_add (v' ^ 2), h1, h2]; ring)) }
  have hφ_eq : ∀ y, v' ^ 2 * (φ y : 𝓞 (realQuadField d)) = u' ^ 2 * (C : 𝓞 _) * e * y :=
    fun y ↦ (hφ_ex y).choose_spec.2
  have modD_ne0 : ∀ x, IsCoprime (Ideal.span {x}) (Ideal.span {(d : 𝓞 (realQuadField d))}) →
      realQuadModD hd hd8 x ≠ 0 := fun x hx h0 ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.isCoprime_iff_sup_eq.mp hx) ▸ Submodule.mem_top : (1 : 𝓞 _) ∈ _)
    obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.mp ha; obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton.mp hb
    have h1 := congrArg (realQuadModD hd hd8) hab
    rw [map_add, map_mul, map_mul, h0, zero_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, map_one] at h1
    exact zero_ne_one h1
  have h𝔧_cop_d : IsCoprime 𝔧.1 (Ideal.span {(d : 𝓞 (realQuadField d))}) :=
    hcop_sub ⟨N * a₁ ^ 3, by dsimp [Q]; ring⟩ h𝔧_cop
  have h𝔠_cop_d : IsCoprime 𝔠.1 (Ideal.span {(d : 𝓞 (realQuadField d))}) :=
    hcop_sub ⟨N * a₁ ^ 3, by dsimp [Q]; ring⟩ h𝔠_cop
  have hMod_u' : realQuadModD hd hd8 u' ≠ 0 := by
    rw [(realQuadModD_conj_norm_trace hd hd8 u).1]
    exact modD_ne0 u (by rw [hu_eq]; exact h𝔟_cop_d.mul_left h𝔧_cop_d)
  have hMod_v' : realQuadModD hd hd8 v' ≠ 0 := by
    rw [(realQuadModD_conj_norm_trace hd hd8 v).1]
    exact modD_ne0 v (by rw [hv_eq]; exact h𝔧_cop_d.mul_left h𝔠_cop_d)
  have hMod_C : (C : ZMod d) ≠ 0 := fun h ↦ hd.not_dvd_one
    (hC_cop_Q ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff C d).mp h) ⟨N * a₁ ^ 3, by dsimp [Q]; ring⟩)
  have hMod_e : realQuadModD hd hd8 e = 1 := by
    rw [he_sub, map_add, map_one, map_mul, map_intCast, show ((-(Q : ℤ) : ℤ) : ZMod d) = 0 by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr (dvd_neg.mpr
        (Int.natCast_dvd_natCast.mpr ⟨N * a₁ ^ 3, by dsimp [Q]; ring⟩)), zero_mul, add_zero]
  have hφ_sum_eq : ∀ y : 𝓞 (realQuadField d),
      (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d (φ y).1 / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) then
        kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), (φ y).1, -((realQuadNorm d (φ y).1 / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
          Complex.exp (2 * Real.pi * Complex.I * (((realQuadSymp d νB (φ y).1 / (B : ℤ) ^ 2 : ℤ) : ℂ) / (M : ℂ))) else 0) =
      (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d y + (d : ℤ) * (m : ℤ) then
        kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), y, -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
          Complex.exp (2 * Real.pi * Complex.I * ((realQuadSymp d ν₀ y : ℂ) / (M : ℂ))) else 0) := fun y ↦ by
    have hnormY : realQuadNorm d (φ y).1 / (B : ℤ) ^ 2 = realQuadNorm d e * realQuadNorm d y := by
      have hce_mem : (C : 𝓞 _) * e * y ∈ shiftedSqConjIdeal d 𝔠 := Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ he_mem)
      rw [hnorm_div_sq (φ y).2 hce_mem (by rw [hφ_eq y]; ring),
        realQuadNorm_mul, realQuadNorm_mul, realQuadNorm_natCast hd hd8 C, mul_assoc,
        Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by exact_mod_cast hC0))]
    have hsympY : realQuadSymp d νB (φ y).1 / (B : ℤ) ^ 2 = realQuadSymp d ν₀ y := by
      have hνc : u ^ 2 * realQuadConj d ν_𝔠 = v ^ 2 * realQuadConj d νB := by
        have h := congrArg (realQuadConj d) hν_𝔠_eq; dsimp [u', v'] at h
        simpa only [map_mul, map_pow, realQuadConj_involutive hd] using h
      have hCν₀c : (C : 𝓞 _) * realQuadConj d ν₀ = e * realQuadConj d ν_𝔠 := by
        simpa only [map_mul, map_natCast, realQuadConj_involutive hd] using congrArg (realQuadConj d) hCν₀
      have hNB_id : ((realQuadNorm d v : ℤ) : 𝓞 (realQuadField d)) * (B : 𝓞 (realQuadField d)) =
          ((realQuadNorm d u : ℤ) : 𝓞 (realQuadField d)) * (C : 𝓞 (realQuadField d)) := by exact_mod_cast hNvB_eq
      have h1 : (realQuadNorm d v : 𝓞 _) ^ 2 * (realQuadConj d νB * (φ y).1) =
          (realQuadNorm d v : 𝓞 _) ^ 2 * ((B : 𝓞 _) ^ 2 * (realQuadConj d ν₀ * y)) := by
        calc (realQuadNorm d v : 𝓞 _) ^ 2 * (realQuadConj d νB * (φ y).1)
            = (v ^ 2 * realQuadConj d νB) * (v' ^ 2 * (φ y).1) := by rw [← realQuadConj_mul_self hd hd8 v]; ring
          _ = (u ^ 2 * realQuadConj d ν_𝔠) * (u' ^ 2 * (C : 𝓞 _) * e * y) := by rw [hνc, hφ_eq]
          _ = (realQuadNorm d u : 𝓞 _) ^ 2 * (C : 𝓞 _) * ((e * realQuadConj d ν_𝔠) * y) := by
            rw [← realQuadConj_mul_self hd hd8 u]; ring
          _ = ((realQuadNorm d u : 𝓞 _) * (C : 𝓞 _)) ^ 2 * (realQuadConj d ν₀ * y) := by rw [← hCν₀c]; ring
          _ = _ := by rw [← hNB_id]; ring
      have h2 := mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast hNv_pos.ne' : (realQuadNorm d v : 𝓞 _) ≠ 0)) h1
      have htr : realQuadTrace d (realQuadConj d νB * (φ y).1 * realQuadSqrtInt d) =
          (B : ℤ) ^ 2 * realQuadTrace d (realQuadConj d ν₀ * y * realQuadSqrtInt d) := by
        rw [show realQuadConj d νB * (φ y).1 * realQuadSqrtInt d =
          ((B : ℤ) ^ 2) • (realQuadConj d ν₀ * y * realQuadSqrtInt d) by rw [h2, zsmul_eq_mul]; push_cast; ring]
        exact LinearMap.map_smul (Algebra.trace ℤ _) ((B : ℤ) ^ 2) _
      obtain ⟨s, hs⟩ := realQuadTrace_mul_sqrt_dvd_d hd hd8 ν₀ y
      have hd_ne : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne_zero
      rw [realQuadSymp, realQuadSymp, htr, hs, show (B : ℤ) ^ 2 * ((d : ℤ) * s) = (d : ℤ) * ((B : ℤ) ^ 2 * s) by ring,
        Int.mul_ediv_cancel_left _ hd_ne, Int.mul_ediv_cancel_left _ hd_ne,
        Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by exact_mod_cast hB0))]
    have hQ_dvd_norm : (Q : ℤ) ∣ realQuadNorm d (φ y).1 / (B : ℤ) ^ 2 - realQuadNorm d y := by
      rw [hnormY, show realQuadNorm d e * realQuadNorm d y - realQuadNorm d y = (realQuadNorm d e - 1) * realQuadNorm d y by ring]
      exact dvd_mul_of_dvd_left hNe_dvd _
    refine kloostermanSummand_eq_of_congr 𝔫 ψ ha₁
      (dvd_trans (Int.natCast_dvd_natCast.mpr ⟨d * a₁ ^ 2, by dsimp [Q, M]; ring⟩) hQ_dvd_norm) (fun _ _ ↦ by
        have hNa_ne : ((N₁' * a₁ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast mul_ne_zero hN₁'0 (by omega)
        have hQ_eq : (Q : ℤ) = (f' * d * a₁ ^ 2 : ℕ) * ((N₁' * a₁ : ℕ) : ℤ) := by
          exact_mod_cast (show Q = f' * d * a₁ ^ 2 * (N₁' * a₁) by dsimp [Q, N, N₁', f']; rw [← hf'N]; ring)
        obtain ⟨k, hk⟩ := hQ_dvd_norm
        have hn1 : realQuadNorm d (φ y).1 / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) =
            (realQuadNorm d y + (d : ℤ) * (m : ℤ)) + ((f' * d * a₁ ^ 2 : ℕ) : ℤ) * k * ((N₁' * a₁ : ℕ) : ℤ) := by
          rw [sub_eq_iff_eq_add.mp hk, hQ_eq]; ring
        rw [hn1, Int.add_mul_ediv_right _ _ hNa_ne,
          show -(((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ)) + ((f' * d * a₁ ^ 2 : ℕ) : ℤ) * k) -
            -((realQuadNorm d y + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ)) = -((f' * d * a₁ ^ 2 : ℕ) : ℤ) * k by ring]
        exact dvd_mul_of_dvd_left (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr ⟨f' * a₁ ^ 2, by ring⟩)) k)
      (by rw [hsympY, sub_self]; exact dvd_zero _) (fun _ ↦ by
        have hm := congrArg (realQuadModD hd hd8) (hφ_eq y)
        simp only [map_mul, map_pow, map_natCast, hMod_e, mul_one] at hm
        exact ⟨fun h ↦ (realQuadModD_eq_zero_iff hd hd8 y).mp ((mul_eq_zero.mp (by
            rw [(realQuadModD_eq_zero_iff hd hd8 _).mpr h, mul_zero] at hm; exact hm.symm)).resolve_left
            (mul_ne_zero (pow_ne_zero 2 hMod_u') hMod_C)),
          fun h ↦ (realQuadModD_eq_zero_iff hd hd8 _).mp ((mul_eq_zero.mp (by
            rw [(realQuadModD_eq_zero_iff hd hd8 _).mpr h, mul_zero] at hm; exact hm)).resolve_left
            (pow_ne_zero 2 hMod_v'))⟩)
  obtain ⟨a_C, b_M, hab_CM⟩ := (Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using hC_cop_Q.coprime_dvd_right ⟨d * a₁ ^ 2, by dsimp [Q, M]; ring⟩) : IsCoprime (C : ℤ) (M : ℤ))
  have hQ_M : (Q : 𝓞 (realQuadField d)) = (M : 𝓞 _) * ((d * a₁ ^ 2 : ℕ) : 𝓞 _) := by
    exact_mod_cast (show Q = M * (d * a₁ ^ 2) by dsimp [Q, M]; ring)
  have hab : (a_C : 𝓞 (realQuadField d)) * (C : 𝓞 _) + (b_M : 𝓞 _) * (M : 𝓞 _) = 1 := by exact_mod_cast hab_CM
  have he_M : e = 1 - (M : 𝓞 (realQuadField d)) * ((d * a₁ ^ 2 : ℕ) : 𝓞 _) * f₀ := by
    calc e = 1 - (Q : 𝓞 _) * f₀ := eq_sub_of_add_eq he_eq
      _ = _ := by rw [hQ_M]
  have hφ_surj : ∀ Y ∈ shiftedSqConjIdeal d 𝔟, ∃ y : 𝓞 (realQuadField d), ∃ Z ∈ shiftedSqConjIdeal d 𝔟,
      (φ y : 𝓞 (realQuadField d)) = Y + (M : 𝓞 (realQuadField d)) * Z := fun Y hY ↦ by
    obtain ⟨Y_𝔠, hY_𝔠_mem, hY_𝔠_eq⟩ := Ideal.mem_span_singleton_mul.mp
      (h_uv_sq ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (v' ^ 2)) hY)
    obtain ⟨Z, hZ_mem, hZ_eq⟩ := Ideal.mem_span_singleton_mul.mp (h_uv_sq.symm ▸ Ideal.mul_mem_mul
      (Ideal.mem_span_singleton_self (u' ^ 2)) (Ideal.mul_mem_left _ _ hY_𝔠_mem :
        (-((b_M : 𝓞 _) + (C : 𝓞 _) * ((d * a₁ ^ 2 : ℕ) : 𝓞 _) * f₀ * (a_C : 𝓞 _)) * Y_𝔠) ∈ shiftedSqConjIdeal d 𝔠))
    refine ⟨(a_C : 𝓞 _) * Y_𝔠, Z, hZ_mem, mul_left_cancel₀ (pow_ne_zero 2 hv'0) ?_⟩
    rw [hφ_eq, mul_add, ← hY_𝔠_eq, mul_left_comm (v' ^ 2) (M : 𝓞 _) Z, hZ_eq]
    linear_combination u' ^ 2 * Y_𝔠 * hab +
      u' ^ 2 * (C : 𝓞 (realQuadField d)) * (a_C : 𝓞 (realQuadField d)) * Y_𝔠 * he_M
  have hφ_inj : ∀ y : 𝓞 (realQuadField d), (∃ Z ∈ shiftedSqConjIdeal d 𝔟,
      (φ y : 𝓞 (realQuadField d)) = (M : 𝓞 (realQuadField d)) * Z) → ∃ z : 𝓞 (realQuadField d), y = (M : 𝓞 (realQuadField d)) * z := by
    rintro y ⟨Z, hZ, hMZ⟩
    obtain ⟨Z_𝔠, _, hZ_𝔠_eq⟩ := Ideal.mem_span_singleton_mul.mp
      (h_uv_sq ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (v' ^ 2)) hZ)
    have hCe : (C : 𝓞 _) * e * y = (M : 𝓞 _) * Z_𝔠 := mul_left_cancel₀ (pow_ne_zero 2 hu'0) (by
      calc u' ^ 2 * ((C : 𝓞 _) * e * y) = v' ^ 2 * (φ y).1 := by rw [hφ_eq]; ring
        _ = (M : 𝓞 _) * (v' ^ 2 * Z) := by rw [hMZ]; ring
        _ = u' ^ 2 * ((M : 𝓞 _) * Z_𝔠) := by rw [← hZ_𝔠_eq]; ring)
    refine ⟨(a_C : 𝓞 _) * Z_𝔠 + (b_M : 𝓞 _) * y + (a_C : 𝓞 _) * (C : 𝓞 _) * ((d * a₁ ^ 2 : ℕ) : 𝓞 _) * f₀ * y, ?_⟩
    linear_combination -y * hab + (a_C : 𝓞 (realQuadField d)) * hCe -
      (a_C : 𝓞 (realQuadField d)) * (C : 𝓞 (realQuadField d)) * y * he_M
  have hφ_mul : ∀ (k y : 𝓞 (realQuadField d)), (φ (k * y)).1 = k * (φ y).1 := fun k y ↦
    mul_left_cancel₀ (pow_ne_zero 2 hv'0) (by rw [hφ_eq, mul_left_comm (v' ^ 2), hφ_eq]; ring)
  have hdvd : ∀ r ∈ Nat.divisors a₁, (((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν₀ ↔
      νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟) := fun r hr ↦ by
    have hr_Q : r ∣ Q := (Nat.dvd_of_mem_divisors hr).trans ⟨N * d * a₁ ^ 2, by dsimp [Q]; ring⟩
    have hC_cop_r : IsCoprime (C : 𝓞 (realQuadField d)) (r : 𝓞 _) := by
      have hcr : IsCoprime (C : ℤ) (r : ℤ) := Int.isCoprime_iff_nat_coprime.mpr
        (by simpa using hC_cop_Q.coprime_dvd_right hr_Q)
      simpa using hcr.map (Int.castRingHom (𝓞 (realQuadField d)))
    have he_cop_r : IsCoprime (realQuadConj d e) (r : 𝓞 (realQuadField d)) := ⟨1, (Q / r : ℕ) * realQuadConj d f₀, by
      calc 1 * realQuadConj d e + ((Q / r : ℕ) : 𝓞 _) * realQuadConj d f₀ * (r : 𝓞 _)
          = realQuadConj d e + ((r * (Q / r) : ℕ) : 𝓞 _) * realQuadConj d f₀ := by push_cast; ring
        _ = realQuadConj d e + (Q : 𝓞 _) * realQuadConj d f₀ := by rw [Nat.mul_div_cancel' hr_Q]
        _ = 1 := by simpa only [map_add, map_mul, map_natCast, map_one] using congrArg (realQuadConj d) he_eq⟩
    have hr_ν_iff : ((r : ℕ) : 𝓞 _) ∣ ν₀ ↔ ν_𝔠 ∈ Ideal.span {((r : ℕ) : 𝓞 _)} * shiftedSqConjIdeal d 𝔠 := by
      rw [show (((r : ℕ) : 𝓞 _) ∣ ν₀) ↔ (((r : ℕ) : 𝓞 _) ∣ (C : 𝓞 _) * ν₀) from
          ⟨fun h ↦ dvd_mul_of_dvd_right h _, fun h ↦ hC_cop_r.symm.dvd_of_dvd_mul_left h⟩,
        hCν₀, show (((r : ℕ) : 𝓞 _) ∣ realQuadConj d e * ν_𝔠) ↔ (((r : ℕ) : 𝓞 _) ∣ ν_𝔠) from
          ⟨fun h ↦ he_cop_r.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h _⟩]
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ Ideal.mem_span_singleton.mp (Ideal.mul_le_left h)⟩
      have h1 : e * ν_𝔠 ∈ Ideal.span {((r : ℕ) : 𝓞 _)} * shiftedSqConjIdeal d 𝔠 := by
        rw [hw, mul_left_comm]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mul_mem_right w _ he_mem)
      have h2 : (Q : 𝓞 _) * f₀ * ν_𝔠 ∈ Ideal.span {((r : ℕ) : 𝓞 _)} * shiftedSqConjIdeal d 𝔠 := by
        rw [show (Q : 𝓞 _) * f₀ * ν_𝔠 = ((r : ℕ) : 𝓞 _) * (((Q / r : ℕ) : 𝓞 _) * f₀) * ν_𝔠 by
          rw [← mul_assoc ((r : ℕ) : 𝓞 _), ← Nat.cast_mul, Nat.mul_div_cancel' hr_Q]]
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩) hν_𝔠_mem
      simpa [← add_mul, he_eq, one_mul] using Ideal.add_mem _ h1 h2
    have hid_eq : Ideal.span {v' ^ 2} * (Ideal.span {((r : ℕ) : 𝓞 _)} * shiftedSqConjIdeal d 𝔟) =
        Ideal.span {u' ^ 2} * (Ideal.span {((r : ℕ) : 𝓞 _)} * shiftedSqConjIdeal d 𝔠) := by
      calc Ideal.span {v' ^ 2} * (Ideal.span {((r : ℕ) : 𝓞 _)} * shiftedSqConjIdeal d 𝔟)
          = Ideal.span {((r : ℕ) : 𝓞 _)} * (Ideal.span {v' ^ 2} * shiftedSqConjIdeal d 𝔟) := mul_left_comm _ _ _
        _ = Ideal.span {((r : ℕ) : 𝓞 _)} * (Ideal.span {u' ^ 2} * shiftedSqConjIdeal d 𝔠) := by rw [h_uv_sq]
        _ = Ideal.span {u' ^ 2} * (Ideal.span {((r : ℕ) : 𝓞 _)} * shiftedSqConjIdeal d 𝔠) := mul_left_comm _ _ _
    rw [hr_ν_iff]; constructor
    · intro h
      obtain ⟨w, hw, hweq⟩ := Ideal.mem_span_singleton_mul.mp (hid_eq ▸
        (hν_𝔠_eq ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (u' ^ 2)) h) :
        v' ^ 2 * νB ∈ Ideal.span {v' ^ 2} * (Ideal.span {((r : ℕ) : 𝓞 _)} * shiftedSqConjIdeal d 𝔟))
      rwa [← mul_left_cancel₀ (pow_ne_zero 2 hv'0) hweq]
    · intro h
      obtain ⟨w, hw, hweq⟩ := Ideal.mem_span_singleton_mul.mp (hid_eq.symm ▸
        (hν_𝔠_eq.symm ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (v' ^ 2)) h) :
        u' ^ 2 * ν_𝔠 ∈ Ideal.span {u' ^ 2} * (Ideal.span {((r : ℕ) : 𝓞 _)} * shiftedSqConjIdeal d 𝔠))
      rwa [← mul_left_cancel₀ (pow_ne_zero 2 hu'0) hweq]
  refine ⟨h𝔟_d, ν₀, φ, hφ_mul, hφ_sum_eq, hφ_surj, hφ_inj, hdvd, ?_⟩
  · intro r hr hν₀_dvd
    have hr_pos : 0 < r := Nat.pos_of_mem_divisors hr; have hr_dvd : r ∣ a₁ := Nat.dvd_of_mem_divisors hr
    obtain ⟨wB, hwB_mem, hwB_eq⟩ := Ideal.mem_span_singleton_mul.mp ((hdvd r hr).mp hν₀_dvd)
    obtain ⟨hB_wB, _, _⟩ := sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hwB_mem hwB_mem
    have hr2_ne : (r : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hr_pos.ne')
    have hnorm_wB : realQuadNorm d νB / (B : ℤ) ^ 2 = (r : ℤ) ^ 2 * (realQuadNorm d wB / (B : ℤ) ^ 2) := by
      have hn : realQuadNorm d νB = (r : ℤ) ^ 2 * realQuadNorm d wB := by
        rw [← hwB_eq, realQuadNorm_mul, realQuadNorm_natCast hd hd8 r]
      obtain ⟨q, hq⟩ := hB_wB
      rw [hn, hq, show (r : ℤ) ^ 2 * ((B : ℤ) ^ 2 * q) = (B : ℤ) ^ 2 * ((r : ℤ) ^ 2 * q) by ring,
        Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by exact_mod_cast hB0)),
        Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by exact_mod_cast hB0))]
    rw [hNν₀, hnorm_wB, mul_left_comm, Int.mul_ediv_cancel_left _ hr2_ne, Int.mul_ediv_cancel_left _ hr2_ne]
    have he_mod : (realQuadNorm d e : ZMod (N * (a₁ / r))) = 1 := by
      rw [← Int.cast_one, ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨r, by rw [mul_assoc, Nat.div_mul_cancel hr_dvd]⟩
        ⟨d * a₁ ^ 2, by dsimp [Q]; ring⟩)) (dvd_sub_comm.mp hNe_dvd)
    rw [Int.cast_mul, he_mod, one_mul]

end Lib.HilbertGalois.Rational
