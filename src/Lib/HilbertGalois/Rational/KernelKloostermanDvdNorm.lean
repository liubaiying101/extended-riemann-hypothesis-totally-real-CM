module

public import Lib.HilbertGalois.Rational.KernelKloostermanDvdHelpers
import Lib.HilbertGalois.Rational.NormGaussSumGlobal
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.PiTensorProduct

/-!
# Norm-trace exponential sum evaluation for `KernelKloostermanDvd`
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

theorem dvdNorm_trace_sum_eq {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    {N a' M T : ℕ} (hN : 1 ≤ N) (ha' : 1 ≤ a') (hM : M = N * d * a')
    (hcopT : Nat.Coprime T (N * d)) (ν : 𝓞 (realQuadField d))
    {s : ℤ} (hs : ((M / Nat.gcd T M : ℕ) : ℤ) ∣ ((T / Nat.gcd T M : ℕ) : ℤ) * s - 1) :
    ∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M,
      dvdCexpDiv M (-(T : ℤ) * realQuadNorm d (dvdQuadPt hd8 u v) +
        realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 u v)) =
    if ((Nat.gcd T M : ℕ) : 𝓞 (realQuadField d)) ∣ ν then
      ((Nat.gcd T M : ℕ) : ℂ) ^ 2 * (legendreSym d ((T / Nat.gcd T M : ℕ) : ℤ) : ℂ) *
        (Real.sqrt d : ℂ) * ((M / Nat.gcd T M : ℕ) : ℂ) *
        dvdCexpDiv (M / Nat.gcd T M) (s * (realQuadNorm d ν / ((Nat.gcd T M : ℕ) : ℤ) ^ 2))
    else 0 := by
  have hd : d.Prime := Fact.out
  have hM_pos : 0 < M := by rw [hM]; exact Nat.mul_pos (Nat.mul_pos hN hd.pos) ha'
  set r := Nat.gcd T M; set t := T / r; set B := M / r
  have hr_dvd_T : r ∣ T := Nat.gcd_dvd_left T M; have hr_dvd_M : r ∣ M := Nat.gcd_dvd_right T M
  have hr_pos : 0 < r := Nat.gcd_pos_of_pos_right T hM_pos
  have hB_pos : 0 < B := Nat.div_pos (Nat.le_of_dvd hM_pos hr_dvd_M) hr_pos
  have : NeZero B := ⟨hB_pos.ne'⟩
  have hrB : r * B = M := Nat.mul_div_cancel' hr_dvd_M; have hrt : r * t = T := Nat.mul_div_cancel' hr_dvd_T
  have hcop_tB : Nat.Coprime t B := Nat.coprime_of_dvd fun p hp hpt hpB ↦ hp.not_dvd_one
    ((Nat.mul_dvd_mul_iff_left hr_pos).mp (by
      have hdiv : r * p ∣ T.gcd M := Nat.dvd_gcd (hrt ▸ mul_dvd_mul_left r hpt) (hrB ▸ mul_dvd_mul_left r hpB)
      simpa only [mul_one] using hdiv))
  have hcop_rd : Nat.Coprime r d := (hcopT.coprime_dvd_left hr_dvd_T).coprime_dvd_right (dvd_mul_left d N)
  have hdB : d ∣ B := by
    have ha'_dvd : r ∣ a' := (hcopT.coprime_dvd_left hr_dvd_T).dvd_of_dvd_mul_left (show r ∣ (N * d) * a' from hM ▸ hr_dvd_M)
    exact (Nat.mul_left_cancel hr_pos (by
      rw [hrB, hM, show N * d * a' = r * (N * d * (a' / r)) by
        conv_lhs => rw [← Nat.mul_div_cancel' ha'_dvd]
        ring] :
      r * B = r * (N * d * (a' / r)))) ▸ dvd_mul_of_dvd_left (dvd_mul_left d N) _
  rw [show M = B * r by rw [mul_comm, hrB], dvdSum_range_mul_split B r]; simp_rw [dvdSum_range_mul_split B r]
  have hsplit_term : ∀ u₀ v₀ u₁ v₁ : ℕ,
      dvdCexpDiv (B * r) (-(T : ℤ) * realQuadNorm d (dvdQuadPt hd8 (u₀ + B * u₁ : ℕ) (v₀ + B * v₁ : ℕ)) +
        realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 (u₀ + B * u₁ : ℕ) (v₀ + B * v₁ : ℕ))) =
      dvdCexpDiv M (-(T : ℤ) * realQuadNorm d (dvdQuadPt hd8 u₀ v₀) +
        realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 u₀ v₀)) *
      (dvdCexpDiv r ((u₁ : ℤ) * realQuadTrace d (realQuadConj d ν)) *
       dvdCexpDiv r ((v₁ : ℤ) * realQuadTrace d (realQuadConj d ν * realQuadOmega d hd8))) := by
    intro u₀ v₀ u₁ v₁; let w₀ := dvdQuadPt hd8 u₀ v₀; let z := dvdQuadPt hd8 u₁ v₁
    have hw_eq : dvdQuadPt hd8 ((u₀ + B * u₁ : ℕ) : ℤ) ((v₀ + B * v₁ : ℕ) : ℤ) = w₀ + (B : 𝓞 (realQuadField d)) * z := by
      dsimp [w₀, z, dvdQuadPt]; push_cast; ring
    have htr_z : realQuadTrace d (realQuadConj d ν * z) = (u₁ : ℤ) * realQuadTrace d (realQuadConj d ν) +
        (v₁ : ℤ) * realQuadTrace d (realQuadConj d ν * realQuadOmega d hd8) := by
      have h1 : realQuadConj d ν * z = (u₁ : ℤ) • realQuadConj d ν + (v₁ : ℤ) • (realQuadConj d ν * realQuadOmega d hd8) := by
        dsimp [z, dvdQuadPt]; rw [zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
      rw [realQuadTrace, h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
    have hexp_per : dvdCexpDiv (B * r) (-(T : ℤ) * realQuadNorm d (w₀ + (B : 𝓞 (realQuadField d)) * z) +
          realQuadTrace d (realQuadConj d ν * (w₀ + (B : 𝓞 (realQuadField d)) * z))) =
        dvdCexpDiv M (-(T : ℤ) * realQuadNorm d w₀ + realQuadTrace d (realQuadConj d ν * w₀) +
          (B : ℤ) * realQuadTrace d (realQuadConj d ν * z)) := by
      rw [mul_comm B r, hrB]; refine dvdCexpDiv_periodic M hM_pos.ne' ?_
      have hnorm := dvdRealQuadNorm_add_mul_int d hd hd8 B w₀ z
      push_cast at hnorm; rw [hnorm]
      have htr2 : realQuadTrace d (realQuadConj d ν * (w₀ + (B : 𝓞 (realQuadField d)) * z)) =
          realQuadTrace d (realQuadConj d ν * w₀) + (B : ℤ) * realQuadTrace d (realQuadConj d ν * z) := by
        rw [mul_add, ← mul_assoc, mul_comm (realQuadConj d ν) (B : 𝓞 (realQuadField d)), mul_assoc,
          ← nsmul_eq_mul B, realQuadTrace, map_add, map_nsmul, nsmul_eq_mul]; rfl
      rw [htr2]
      have hTB : (T : ℤ) * (B : ℤ) = (t : ℤ) * (M : ℤ) := by exact_mod_cast (by rw [← hrt, ← hrB]; ring : T * B = t * M)
      refine ⟨-((t : ℤ) * realQuadTrace d (realQuadConj d w₀ * z) + (t : ℤ) * (B : ℤ) * realQuadNorm d z), ?_⟩
      linear_combination -realQuadTrace d (realQuadConj d w₀ * z) * hTB - (B : ℤ) * realQuadNorm d z * hTB
    rw [hw_eq, hexp_per, htr_z]; dsimp [dvdCexpDiv]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'; have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
    push_cast; rw [show (M : ℂ) = (B : ℂ) * (r : ℂ) by exact_mod_cast (by rw [mul_comm, hrB] : M = B * r)]; field_simp; ring
  have hsum_split : (∑ u₀ ∈ Finset.range B, ∑ u₁ ∈ Finset.range r, ∑ v₀ ∈ Finset.range B, ∑ v₁ ∈ Finset.range r,
      dvdCexpDiv (B * r) (-(T : ℤ) * realQuadNorm d (dvdQuadPt hd8 (u₀ + B * u₁ : ℕ) (v₀ + B * v₁ : ℕ)) +
        realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 (u₀ + B * u₁ : ℕ) (v₀ + B * v₁ : ℕ)))) =
      (∑ u₀ ∈ Finset.range B, ∑ v₀ ∈ Finset.range B, dvdCexpDiv M (-(T : ℤ) * realQuadNorm d (dvdQuadPt hd8 u₀ v₀) +
          realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 u₀ v₀))) *
      ((∑ u₁ ∈ Finset.range r, dvdCexpDiv r ((u₁ : ℤ) * realQuadTrace d (realQuadConj d ν))) *
       (∑ v₁ ∈ Finset.range r, dvdCexpDiv r ((v₁ : ℤ) * realQuadTrace d (realQuadConj d ν * realQuadOmega d hd8)))) := by
    simp_rw [hsplit_term]
    calc _ = ∑ u₀ ∈ Finset.range B, ∑ v₀ ∈ Finset.range B, ∑ u₁ ∈ Finset.range r, ∑ v₁ ∈ Finset.range r, _ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ u₀ ∈ Finset.range B, ∑ v₀ ∈ Finset.range B, _ * (_ * _) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ = _ := by simp_rw [← Finset.sum_mul]
  rw [hsum_split, dvdSum_range_cexp_eq r hr_pos, dvdSum_range_cexp_eq r hr_pos]
  have hdvd_iff : ((r : ℤ) ∣ realQuadTrace d (realQuadConj d ν) ∧
      (r : ℤ) ∣ realQuadTrace d (realQuadConj d ν * realQuadOmega d hd8)) ↔ ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν := by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨⟨a₀, b₀⟩, hν', -⟩ := exists_unique_int_omega hd hd8 (realQuadConj d ν)
      let k₀ : ℤ := ((d : ℤ) - 1) / 4; have hk₀ : 1 + 4 * k₀ = (d : ℤ) := by dsimp [k₀]; omega
      have htr1 : realQuadTrace d (realQuadConj d ν) = 2 * a₀ + b₀ := by rw [hν']; exact (realQuadNorm_trace_omega hd hd8 a₀ b₀).2
      have htr2 : realQuadTrace d (realQuadConj d ν * realQuadOmega d hd8) = 2 * (b₀ * k₀) + (a₀ + b₀) := by
        rw [show realQuadConj d ν * realQuadOmega d hd8 = dvdQuadPt hd8 (b₀ * k₀) (a₀ + b₀) by
          rw [hν']; dsimp [dvdQuadPt]; push_cast; linear_combination (b₀ : 𝓞 (realQuadField d)) * realQuadOmega_sq hd8]
        exact (realQuadNorm_trace_omega hd hd8 _ _).2
      have hcop_rz : IsCoprime (r : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop_rd
      obtain ⟨a₁', ha₁'⟩ := hcop_rz.dvd_of_dvd_mul_left (show (r : ℤ) ∣ (d : ℤ) * a₀ by
        rw [show (d : ℤ) * a₀ = (1 + 2 * k₀) * realQuadTrace d (realQuadConj d ν) -
          realQuadTrace d (realQuadConj d ν * realQuadOmega d hd8) by rw [htr1, htr2, ← hk₀]; ring]
        exact dvd_sub (dvd_mul_of_dvd_right h1 _) h2)
      obtain ⟨b₁', hb₁'⟩ := hcop_rz.dvd_of_dvd_mul_left (show (r : ℤ) ∣ (d : ℤ) * b₀ by
        rw [show (d : ℤ) * b₀ = 2 * realQuadTrace d (realQuadConj d ν * realQuadOmega d hd8) -
          realQuadTrace d (realQuadConj d ν) by rw [htr1, htr2, ← hk₀]; ring]
        exact dvd_sub (dvd_mul_of_dvd_right h2 2) h1)
      exact ⟨realQuadConj d (dvdQuadPt hd8 a₁' b₁'), by
        simpa [realQuadConj_involutive hd] using congrArg (realQuadConj d)
          (show realQuadConj d ν = ((r : ℕ) : 𝓞 (realQuadField d)) * dvdQuadPt hd8 a₁' b₁' by
            rw [hν', ha₁', hb₁']; dsimp [dvdQuadPt]; push_cast; ring)⟩
    · rintro ⟨ν₀, rfl⟩
      have hconj : realQuadConj d (((r : ℕ) : 𝓞 (realQuadField d)) * ν₀) = (r : ℤ) • realQuadConj d ν₀ := by
        rw [map_mul, map_natCast, zsmul_eq_mul, Int.cast_natCast]
      rw [hconj]
      exact ⟨⟨realQuadTrace d (realQuadConj d ν₀), by rw [realQuadTrace, map_smul, smul_eq_mul]; rfl⟩,
        ⟨realQuadTrace d (realQuadConj d ν₀ * realQuadOmega d hd8), by rw [smul_mul_assoc, realQuadTrace, map_smul, smul_eq_mul]; rfl⟩⟩
  by_cases hν : ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν
  · simp only [hν, ↓reduceIte, (hdvd_iff.mpr hν).1, (hdvd_iff.mpr hν).2]
    obtain ⟨ν₀, hν₀⟩ := hν
    have hnorm_ν : realQuadNorm d ν = (r : ℤ) ^ 2 * realQuadNorm d ν₀ := by
      apply Int.cast_injective (α := 𝓞 (realQuadField d))
      rw [← realQuadConj_mul_self hd hd8, hν₀, map_mul, map_natCast, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast, ← realQuadConj_mul_self hd hd8 ν₀]; ring
    rw [hnorm_ν, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (by exact_mod_cast hr_pos.ne'))]
    have hmain : (∑ u₀ ∈ Finset.range B, ∑ v₀ ∈ Finset.range B,
        dvdCexpDiv M (-(T : ℤ) * realQuadNorm d (dvdQuadPt hd8 u₀ v₀) + realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 u₀ v₀))) =
        ∑ p : ZMod B, ∑ q : ZMod B, dvdCexpDiv B (-(t : ℤ) * realQuadNorm d (dvdQuadPt hd8 p.val q.val) +
            realQuadTrace d (realQuadConj d ν₀ * dvdQuadPt hd8 p.val q.val)) := by
      rw [dvdSum_range_eq_zmod B]; simp_rw [dvdSum_range_eq_zmod B]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have htr0 : realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 p.val q.val) =
          (r : ℤ) * realQuadTrace d (realQuadConj d ν₀ * dvdQuadPt hd8 p.val q.val) := by
        rw [show realQuadConj d ν * dvdQuadPt hd8 p.val q.val = (r : ℤ) • (realQuadConj d ν₀ * dvdQuadPt hd8 p.val q.val) by
          rw [hν₀, map_mul, map_natCast, zsmul_eq_mul, Int.cast_natCast]; ring, realQuadTrace, map_smul, smul_eq_mul]; rfl
      dsimp [dvdCexpDiv]; congr 1; have hr0c : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      rw [htr0]; push_cast; rw [show (M : ℂ) = (B : ℂ) * (r : ℂ) by exact_mod_cast (by rw [mul_comm, hrB] : M = B * r),
        show (T : ℂ) = (r : ℂ) * (t : ℂ) by exact_mod_cast hrt.symm]; field_simp
    obtain ⟨⟨a₀, b₀⟩, hν₀', -⟩ := exists_unique_int_omega hd hd8 ν₀
    let shiftU : ZMod B ≃ ZMod B := Equiv.addRight ((s * a₀ : ℤ) : ZMod B)
    let shiftV : ZMod B ≃ ZMod B := Equiv.addRight ((s * b₀ : ℤ) : ZMod B)
    rw [hmain, ← Equiv.sum_comp shiftU]
    have hshift : ∀ p : ZMod B, (∑ q : ZMod B,
        dvdCexpDiv B (-(t : ℤ) * realQuadNorm d (dvdQuadPt hd8 (shiftU p).val q.val) +
          realQuadTrace d (realQuadConj d ν₀ * dvdQuadPt hd8 (shiftU p).val q.val))) =
        dvdCexpDiv B (s * realQuadNorm d ν₀) *
          ∑ q : ZMod B, dvdCexpDiv B (-(t : ℤ) * realQuadNorm d (dvdQuadPt hd8 p.val q.val)) := by
      intro p; rw [← Equiv.sum_comp shiftV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      let z₀ := dvdQuadPt hd8 p.val q.val; let w' := dvdQuadPt hd8 (shiftU p).val (shiftV q).val
      obtain ⟨δ₁, hδ₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (p.val + s * a₀ : ℤ) ((shiftU p).val : ℤ) B).mp (by simp [shiftU])
      obtain ⟨δ₂, hδ₂⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (q.val + s * b₀ : ℤ) ((shiftV q).val : ℤ) B).mp (by simp [shiftV])
      have hw' : w' = (z₀ + (s : 𝓞 (realQuadField d)) * ν₀) + (B : 𝓞 (realQuadField d)) * dvdQuadPt hd8 δ₁ δ₂ := by
        dsimp [w', z₀, dvdQuadPt]; rw [hν₀']
        have h1' : ((shiftU p).val : 𝓞 (realQuadField d)) = (p.val : 𝓞 (realQuadField d)) +
            (s : 𝓞 (realQuadField d)) * a₀ + (B : 𝓞 (realQuadField d)) * δ₁ := by exact_mod_cast (by linarith : ((shiftU p).val : ℤ) = p.val + s * a₀ + B * δ₁)
        have h2' : ((shiftV q).val : 𝓞 (realQuadField d)) = (q.val : 𝓞 (realQuadField d)) +
            (s : 𝓞 (realQuadField d)) * b₀ + (B : 𝓞 (realQuadField d)) * δ₂ := by exact_mod_cast (by linarith : ((shiftV q).val : ℤ) = q.val + s * b₀ + B * δ₂)
        push_cast; rw [h1', h2']; ring
      have htr_shift : realQuadTrace d (realQuadConj d ν₀ * (z₀ + (s : 𝓞 (realQuadField d)) * ν₀)) =
          realQuadTrace d (realQuadConj d ν₀ * z₀) + 2 * s * realQuadNorm d ν₀ := by
        rw [show realQuadConj d ν₀ * (z₀ + (s : 𝓞 (realQuadField d)) * ν₀) =
            realQuadConj d ν₀ * z₀ + (s * realQuadNorm d ν₀) • (1 : 𝓞 (realQuadField d)) by
          rw [zsmul_eq_mul, mul_one]; push_cast; rw [← realQuadConj_mul_self hd hd8 ν₀]; ring,
          realQuadTrace, map_add, map_smul, smul_eq_mul,
          show (Algebra.trace ℤ (𝓞 (realQuadField d))) 1 = 2 by
            simpa [realQuadTrace] using (realQuadNorm_trace_omega hd hd8 1 0).2]; dsimp [realQuadTrace]; ring
      have htr_δ : realQuadTrace d (realQuadConj d ν₀ * ((z₀ + (s : 𝓞 (realQuadField d)) * ν₀) +
          (B : 𝓞 (realQuadField d)) * dvdQuadPt hd8 δ₁ δ₂)) =
          realQuadTrace d (realQuadConj d ν₀ * (z₀ + (s : 𝓞 (realQuadField d)) * ν₀)) +
            (B : ℤ) * realQuadTrace d (realQuadConj d ν₀ * dvdQuadPt hd8 δ₁ δ₂) := by
        rw [mul_add, ← mul_assoc, mul_comm (realQuadConj d ν₀) (B : 𝓞 (realQuadField d)), mul_assoc,
          ← nsmul_eq_mul B, realQuadTrace, map_add, map_nsmul, nsmul_eq_mul]; rfl
      obtain ⟨k, hk⟩ := hs
      have hnorm1 := dvdRealQuadNorm_add_mul_int d hd hd8 B (z₀ + (s : 𝓞 (realQuadField d)) * ν₀) (dvdQuadPt hd8 δ₁ δ₂)
      push_cast at hnorm1
      have hnorm2 := dvdRealQuadNorm_add_mul_int d hd hd8 s z₀ ν₀
      have hdvd_B1 : (B : ℤ) ∣ (-(t : ℤ) * realQuadNorm d w' + realQuadTrace d (realQuadConj d ν₀ * w')) -
          (-(t : ℤ) * realQuadNorm d (z₀ + (s : 𝓞 (realQuadField d)) * ν₀) +
            realQuadTrace d (realQuadConj d ν₀ * (z₀ + (s : 𝓞 (realQuadField d)) * ν₀))) := by
        rw [hw', hnorm1, htr_δ]
        refine ⟨realQuadTrace d (realQuadConj d ν₀ * dvdQuadPt hd8 δ₁ δ₂) -
          (t : ℤ) * (realQuadTrace d (realQuadConj d (z₀ + (s : 𝓞 (realQuadField d)) * ν₀) * dvdQuadPt hd8 δ₁ δ₂) +
            (B : ℤ) * realQuadNorm d (dvdQuadPt hd8 δ₁ δ₂)), ?_⟩
        ring
      have hdvd_B2 : (B : ℤ) ∣ (-(t : ℤ) * realQuadNorm d (z₀ + (s : 𝓞 (realQuadField d)) * ν₀) +
            realQuadTrace d (realQuadConj d ν₀ * (z₀ + (s : 𝓞 (realQuadField d)) * ν₀))) -
          (-(t : ℤ) * realQuadNorm d z₀ + s * realQuadNorm d ν₀) := by
        have htr_sym : realQuadTrace d (realQuadConj d z₀ * ν₀) = realQuadTrace d (realQuadConj d ν₀ * z₀) := by
          apply Int.cast_injective (α := 𝓞 (realQuadField d))
          rw [← realQuadConj_add_self hd hd8, ← realQuadConj_add_self hd hd8, map_mul, realQuadConj_involutive hd,
            map_mul, realQuadConj_involutive hd]; ring
        rw [hnorm2, htr_shift, htr_sym]
        refine ⟨-k * (realQuadTrace d (realQuadConj d ν₀ * z₀) + s * realQuadNorm d ν₀), ?_⟩
        linear_combination -(realQuadTrace d (realQuadConj d ν₀ * z₀) + s * realQuadNorm d ν₀) * hk
      have hdvd_B : (B : ℤ) ∣ (-(t : ℤ) * realQuadNorm d w' + realQuadTrace d (realQuadConj d ν₀ * w')) -
          (-(t : ℤ) * realQuadNorm d z₀ + s * realQuadNorm d ν₀) := by
        simpa only [sub_add_sub_cancel] using dvd_add hdvd_B1 hdvd_B2
      rw [dvdCexpDiv_periodic B hB_pos.ne' hdvd_B]; dsimp [dvdCexpDiv]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hshift, ← Finset.mul_sum]
    have hnorm_sum : (∑ p : ZMod B, ∑ q : ZMod B, dvdCexpDiv B (-(t : ℤ) * realQuadNorm d (dvdQuadPt hd8 p.val q.val))) =
        normGaussSum d B (-(t : ℤ)) := by
      rw [normGaussSum, dvdSum_range_eq_zmod B]; simp_rw [dvdSum_range_eq_zmod B]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp [dvdCexpDiv, dvdQuadPt]; rw [(realQuadNorm_trace_omega hd hd8 p.val q.val).1]
    rw [hnorm_sum, normGaussSum_eq_of_dvd hd8 hB_pos hdB (Nat.isCoprime_iff_coprime.mpr hcop_tB.symm).neg_right,
      show legendreSym d (-(t : ℤ)) = legendreSym d (t : ℤ) from by
        rw [legendreSym.at_neg (by omega : d ≠ 2), ZMod.χ₄_nat_one_mod_four (by omega : d % 4 = 1), one_mul]]; ring
  · simp only [hν, ↓reduceIte]
    by_cases h1 : (r : ℤ) ∣ realQuadTrace d (realQuadConj d ν)
    · simp [h1, show ¬ (r : ℤ) ∣ realQuadTrace d (realQuadConj d ν * realQuadOmega d hd8) from fun h2 ↦ hν (hdvd_iff.mp ⟨h1, h2⟩)]
    · simp [h1]


end Lib.HilbertGalois.Rational
