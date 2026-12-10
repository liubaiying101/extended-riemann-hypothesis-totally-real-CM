module

public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Lib.HilbertGalois.Rational.ShiftedLatticeAction
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Congruence and basis-reduction helpers for `shiftedKernelKloosterman`
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

lemma realQuadNorm_mul {d : ℕ} (a b : 𝓞 (realQuadField d)) :
    realQuadNorm d (a * b) = realQuadNorm d a * realQuadNorm d b :=
  map_mul (Algebra.norm ℤ) a b

lemma realQuadNorm_natCast {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (n : ℕ) :
    realQuadNorm d (n : 𝓞 (realQuadField d)) = (n : ℤ) ^ 2 :=
  Int.cast_injective (α := 𝓞 (realQuadField d)) <| by
    rw [← realQuadConj_mul_self hd hd8, map_natCast, ← sq]; push_cast; ring

lemma realQuadConj_norm {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (x : 𝓞 (realQuadField d)) : realQuadNorm d (realQuadConj d x) = realQuadNorm d x :=
  Int.cast_injective (α := 𝓞 (realQuadField d)) <| by
    rw [← realQuadConj_mul_self hd hd8, realQuadConj_involutive hd, mul_comm, realQuadConj_mul_self hd hd8]

lemma mem_map_conj_iff {d : ℕ} (hd : d.Prime) (I : Ideal (𝓞 (realQuadField d)))
    (x : 𝓞 (realQuadField d)) : x ∈ Ideal.map (realQuadConj d) I ↔ realQuadConj d x ∈ I :=
  ⟨fun hx ↦ by
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective (realQuadConj d)
      fun y ↦ ⟨realQuadConj d y, realQuadConj_involutive hd y⟩).mp hx
    rwa [realQuadConj_involutive hd],
   fun hx ↦ by rw [← realQuadConj_involutive hd x]; exact Ideal.mem_map_of_mem (realQuadConj d) hx⟩

lemma mem_sqConjIdeal_conj_mem {d : ℕ} (hd : d.Prime) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰)
    {x : 𝓞 (realQuadField d)} (hx : x ∈ shiftedSqConjIdeal d 𝔟) : realQuadConj d x ∈ 𝔟.1 ^ 2 := by
  rw [shiftedSqConjIdeal, conjIdeal, ← Ideal.map_pow] at hx; exact (mem_map_conj_iff hd _ x).mp hx

lemma dvd_int_of_natCast_dvd_intCast {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (n : ℕ) (z : ℤ) (h : (n : 𝓞 (realQuadField d)) ∣ (z : 𝓞 (realQuadField d))) : (n : ℤ) ∣ z := by
  obtain ⟨w, hw⟩ := h; obtain ⟨⟨u, v⟩, rfl, -⟩ := exists_unique_int_omega hd hd8 w
  have hU := (exists_unique_int_omega hd hd8 (z : 𝓞 (realQuadField d))).choose_spec.2
  exact ⟨u, congrArg Prod.fst ((hU (z, 0) (by simp)).trans
    (hU ((n : ℤ) * u, (n : ℤ) * v) (by rw [hw]; push_cast; ring)).symm)⟩

lemma realQuadTrace_mul_sqrt_dvd_d {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (a b : 𝓞 (realQuadField d)) : (d : ℤ) ∣ realQuadTrace d (realQuadConj d a * b * realQuadSqrtInt d) := by
  have hz : realQuadModD hd hd8 (realQuadConj d a * b * realQuadSqrtInt d) = 0 := by
    rw [map_mul, (realQuadModD_eq_zero_iff hd hd8 _).mpr dvd_rfl, mul_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
    (by rw [(realQuadModD_conj_norm_trace hd hd8 _).2.2, hz, mul_zero])

lemma realQuadNorm_add_mul_int {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (s : ℤ) (y z : 𝓞 (realQuadField d)) :
    realQuadNorm d (y + (s : 𝓞 (realQuadField d)) * z) =
      realQuadNorm d y + s * realQuadTrace d (realQuadConj d y * z) + s ^ 2 * realQuadNorm d z := by
  apply Int.cast_injective (α := 𝓞 (realQuadField d)); rw [← realQuadConj_mul_self hd hd8]
  simp only [map_add, map_mul, map_intCast, Int.cast_add, Int.cast_mul, Int.cast_pow]
  have htr : ((realQuadTrace d (realQuadConj d y * z) : ℤ) : 𝓞 (realQuadField d)) =
      realQuadConj d y * z + y * realQuadConj d z := by
    rw [← realQuadConj_add_self hd hd8, map_mul, realQuadConj_involutive hd]
  rw [htr, ← realQuadConj_mul_self hd hd8 y, ← realQuadConj_mul_self hd hd8 z]; ring

lemma sq_absNorm_dvd_of_mem_sqConj {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {X Y : 𝓞 (realQuadField d)}
    (hX : X ∈ shiftedSqConjIdeal d 𝔟) (hY : Y ∈ shiftedSqConjIdeal d 𝔟) :
    let B := Ideal.absNorm 𝔟.1
    ((B : ℤ) ^ 2 ∣ realQuadNorm d X) ∧ ((B : ℤ) ^ 2 ∣ realQuadTrace d (realQuadConj d X * Y)) ∧
      ((B : ℤ) ^ 2 ∣ realQuadSymp d X Y) := by
  have hd : d.Prime := Fact.out; set B := Ideal.absNorm 𝔟.1
  have hprod : 𝔟.1 ^ 2 * (conjIdeal d 𝔟).1 ^ 2 = Ideal.span {((B ^ 2 : ℕ) : 𝓞 (realQuadField d))} := by
    rw [← mul_pow, mul_conjIdeal_eq_span_absNorm hd8 𝔟, Ideal.span_singleton_pow, Nat.cast_pow]
  have hXY : realQuadConj d X * Y ∈ Ideal.span {((B ^ 2 : ℕ) : 𝓞 (realQuadField d))} :=
    hprod ▸ Ideal.mul_mem_mul (mem_sqConjIdeal_conj_mem hd 𝔟 hX) hY
  have hXX : realQuadConj d X * X ∈ Ideal.span {((B ^ 2 : ℕ) : 𝓞 (realQuadField d))} :=
    hprod ▸ Ideal.mul_mem_mul (mem_sqConjIdeal_conj_mem hd 𝔟 hX) hX
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast dvd_int_of_natCast_dvd_intCast hd hd8 (B ^ 2) (realQuadNorm d X)
      (Ideal.mem_span_singleton.mp (by rw [← realQuadConj_mul_self hd hd8 X, mul_comm]; exact hXX))
  · have htr : (realQuadTrace d (realQuadConj d X * Y) : 𝓞 (realQuadField d)) ∈
        Ideal.span {((B ^ 2 : ℕ) : 𝓞 (realQuadField d))} := by
      rw [← realQuadConj_add_self hd hd8]; refine Ideal.add_mem _ hXY ?_
      rw [map_mul, realQuadConj_involutive hd, mul_comm, ← hprod]
      exact Ideal.mul_mem_mul (mem_sqConjIdeal_conj_mem hd 𝔟 hY) hX
    exact_mod_cast dvd_int_of_natCast_dvd_intCast hd hd8 (B ^ 2) _ (Ideal.mem_span_singleton.mp htr)
  · obtain ⟨W, hW⟩ := Ideal.mem_span_singleton.mp hXY
    obtain ⟨S, hS⟩ := realQuadTrace_mul_sqrt_dvd_d hd hd8 1 W; rw [map_one, one_mul] at hS
    have htr : realQuadTrace d (realQuadConj d X * Y * realQuadSqrtInt d) = (B : ℤ) ^ 2 * ((d : ℤ) * S) := by
      rw [hW, ← hS, show ((B ^ 2 : ℕ) : 𝓞 _) * W * realQuadSqrtInt d =
        ((B : ℤ) ^ 2) • (W * realQuadSqrtInt d) by rw [zsmul_eq_mul]; push_cast; ring]
      exact LinearMap.map_smul (Algebra.trace ℤ _) ((B : ℤ) ^ 2) _
    rw [realQuadSymp, htr, mul_left_comm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne_zero)]
    exact dvd_mul_right _ _

lemma cexp_div_congr {s₁ s₂ : ℤ} {c : ℕ} (hc : c ≠ 0) (hdvd : (c : ℤ) ∣ s₁ - s₂) :
    Complex.exp (2 * Real.pi * Complex.I * ((s₁ : ℂ) / (c : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((s₂ : ℂ) / (c : ℂ))) := by
  obtain ⟨k, hk⟩ := hdvd; have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have h1 : s₁ = s₂ + (c : ℤ) * k := by linarith
  rw [h1]; push_cast
  rw [show 2 * Real.pi * Complex.I * (((s₂ : ℂ) + (c : ℂ) * (k : ℂ)) / (c : ℂ)) =
      2 * Real.pi * Complex.I * ((s₂ : ℂ) / (c : ℂ)) + (k : ℤ) * (2 * Real.pi * Complex.I) by field_simp,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma kloostermanSummand_eq_of_congr {d : ℕ} [Fact d.Prime]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {m a₁ : ℕ} (ha₁ : 1 ≤ a₁)
    {Y₁ Y₂ : 𝓞 (realQuadField d)} {n₁ n₂ s₁ s₂ : ℤ}
    (hnM : ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : ℤ) ∣ n₁ - n₂)
    (hcd : (d : ℤ) ∣ (a₁ : ℤ) → realQuadSqrtInt d ∣ Y₂ →
      (d : ℤ) ∣ -((n₁ + (d : ℤ) * (m : ℤ)) / ((kernelCofactor 𝔫 ψ * a₁ : ℕ) : ℤ)) -
        -((n₂ + (d : ℤ) * (m : ℤ)) / ((kernelCofactor 𝔫 ψ * a₁ : ℕ) : ℤ)))
    (hs : ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : ℤ) ∣ s₁ - s₂)
    (hsqrt : (d : ℤ) ∣ (a₁ : ℤ) → (realQuadSqrtInt d ∣ Y₁ ↔ realQuadSqrtInt d ∣ Y₂)) :
    let N := Ideal.absNorm 𝔫.1; let N₁' := kernelCofactor 𝔫 ψ; let M := N * a₁
    (if ((N₁' * a₁ : ℕ) : ℤ) ∣ n₁ + (d : ℤ) * (m : ℤ) then
      kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), Y₁, -((n₁ + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
        Complex.exp (2 * Real.pi * Complex.I * ((s₁ : ℂ) / (M : ℂ))) else 0) =
    (if ((N₁' * a₁ : ℕ) : ℤ) ∣ n₂ + (d : ℤ) * (m : ℤ) then
      kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), Y₂, -((n₂ + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
        Complex.exp (2 * Real.pi * Complex.I * ((s₂ : ℂ) / (M : ℂ))) else 0) := by
  dsimp only; set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ; set N₁' := kernelCofactor 𝔫 ψ
  set M := N * a₁; obtain ⟨hf'N, _, hN₁'0, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hM_eq : (M : ℤ) = (f' : ℤ) * ((N₁' * a₁ : ℕ) : ℤ) := by
    exact_mod_cast (show N * a₁ = f' * (N₁' * a₁) by dsimp [N, N₁', f']; rw [← hf'N]; ring)
  have hNa_ne : ((N₁' * a₁ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast mul_ne_zero hN₁'0 (by omega)
  have hdvd_iff : ((N₁' * a₁ : ℕ) : ℤ) ∣ n₁ + (d : ℤ) * (m : ℤ) ↔ ((N₁' * a₁ : ℕ) : ℤ) ∣ n₂ + (d : ℤ) * (m : ℤ) := by
    have hd1 : ((N₁' * a₁ : ℕ) : ℤ) ∣ (n₁ + (d : ℤ) * (m : ℤ)) - (n₂ + (d : ℤ) * (m : ℤ)) := by
      simpa only [add_sub_add_right_eq_sub] using dvd_trans ⟨(f' : ℤ), by rw [hM_eq, mul_comm]⟩ hnM
    exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using dvd_sub h hd1, fun h ↦ by simpa only [sub_add_cancel] using dvd_add hd1 h⟩
  simp only [hdvd_iff]; split_ifs with h₂
  · obtain ⟨k, hk⟩ := hnM; obtain ⟨q₂, hq₂⟩ := h₂
    have hn₁_eq : n₁ + (d : ℤ) * (m : ℤ) = ((N₁' * a₁ : ℕ) : ℤ) * (q₂ + (f' : ℤ) * k) := by
      have h1 : n₁ = n₂ + (M : ℤ) * k := by linarith
      rw [h1, hM_eq, show n₂ + (f' : ℤ) * ((N₁' * a₁ : ℕ) : ℤ) * k + (d : ℤ) * (m : ℤ) =
        (n₂ + (d : ℤ) * (m : ℤ)) + ((N₁' * a₁ : ℕ) : ℤ) * ((f' : ℤ) * k) by ring, hq₂]; ring
    set c₁ := -((n₁ + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))
    set c₂ := -((n₂ + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))
    have hcdiff : c₁ - c₂ = -((f' : ℤ) * k) := by
      dsimp [c₁, c₂]; rw [hq₂, hn₁_eq, Nat.cast_mul]
      have hNa' : (N₁' : ℤ) * (a₁ : ℤ) ≠ 0 := by exact_mod_cast hNa_ne
      rw [Int.mul_ediv_cancel_left _ hNa', Int.mul_ediv_cancel_left _ hNa']; ring
    have hlw : kernelLevelWeight 𝔫 ψ c₁ = kernelLevelWeight 𝔫 ψ c₂ := by
      simpa using kernelLevelWeight_congr_mul 𝔫 ψ isCoprime_one_left
        (by rw [one_mul, hcdiff]; exact dvd_neg.mpr (dvd_mul_right _ _))
    have hgc : kernelGenusChar d N₁' ⟨(a₁ : ℤ), Y₁, c₁⟩ = kernelGenusChar d N₁' ⟨(a₁ : ℤ), Y₂, c₂⟩ := by
      unfold kernelGenusChar; dsimp only; by_cases hda : (d : ℤ) ∣ (a₁ : ℤ)
      · simp only [hda, not_true_eq_false, ↓reduceIte]
        by_cases hy₂ : realQuadSqrtInt d ∣ Y₂
        · have hy₁ := (hsqrt hda).mpr hy₂; have hd_c : (d : ℤ) ∣ c₁ - c₂ := hcd hda hy₂
          have hcz : (c₁ : ZMod d) = (c₂ : ZMod d) := (ZMod.intCast_eq_intCast_iff_dvd_sub c₁ c₂ d).mpr (dvd_sub_comm.mp hd_c)
          have hdc_iff : (d : ℤ) ∣ c₁ ↔ (d : ℤ) ∣ c₂ :=
            ⟨fun h ↦ by simpa using dvd_sub h hd_c, fun h ↦ by simpa using dvd_add hd_c h⟩
          by_cases hc₂ : (d : ℤ) ∣ c₂ <;> simp [hy₁, hy₂, hc₂, hdc_iff, legendreSym, hcz]
        · simp [hy₂, mt (hsqrt hda).mp hy₂]
      · simp [hda]
    simp only [kernelWeight]; rw [hlw, hgc, cexp_div_congr (mul_ne_zero (absNorm_ne_zero_of_mem 𝔫) (by omega)) hs]
  · rfl

lemma shiftedSummand_congr {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) (h𝔟_d : ¬ d ∣ Ideal.absNorm 𝔟.1)
    {m a₁ : ℕ} (ha₁ : 1 ≤ a₁) (νB : 𝓞 (realQuadField d)) (hνB : νB ∈ shiftedSqConjIdeal d 𝔟)
    {Y₁ Y₂ Z : 𝓞 (realQuadField d)} (hY₂ : Y₂ ∈ shiftedSqConjIdeal d 𝔟) (hZ : Z ∈ shiftedSqConjIdeal d 𝔟)
    (hY : Y₁ = Y₂ + ((Ideal.absNorm 𝔫.1 * a₁ : ℕ) : 𝓞 (realQuadField d)) * Z) :
    let N := Ideal.absNorm 𝔫.1; let N₁' := kernelCofactor 𝔫 ψ; let B := Ideal.absNorm 𝔟.1; let M := N * a₁
    (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d Y₁ / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ) then
      kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), Y₁, -((realQuadNorm d Y₁ / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
        Complex.exp (2 * Real.pi * Complex.I * (((realQuadSymp d νB Y₁ / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ))) else 0) =
    (if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d Y₂ / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ) then
      kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), Y₂, -((realQuadNorm d Y₂ / ((B : ℤ) ^ 2) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
        Complex.exp (2 * Real.pi * Complex.I * (((realQuadSymp d νB Y₂ / ((B : ℤ) ^ 2) : ℤ) : ℂ) / (M : ℂ))) else 0) := by
  dsimp only; have hd : d.Prime := Fact.out; set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ
  set N₁' := kernelCofactor 𝔫 ψ; set B := Ideal.absNorm 𝔟.1; set M := N * a₁
  obtain ⟨hf'N, _, hN₁'0, _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hB0 : (B : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟))
  obtain ⟨hBY₂, hBtr, _⟩ := sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hY₂ hZ
  obtain ⟨hBZ, _, _⟩ := sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hZ hZ
  obtain ⟨_, _, hBSZ⟩ := sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hνB hZ
  obtain ⟨_, _, hBSY₂⟩ := sq_absNorm_dvd_of_mem_sqConj hd8 𝔟 hνB hY₂
  have hnorm_diff : realQuadNorm d Y₁ / (B : ℤ) ^ 2 = realQuadNorm d Y₂ / (B : ℤ) ^ 2 +
      (M : ℤ) * (realQuadTrace d (realQuadConj d Y₂ * Z) / (B : ℤ) ^ 2) +
      (M : ℤ) ^ 2 * (realQuadNorm d Z / (B : ℤ) ^ 2) := by
    have h1 : realQuadNorm d Y₁ = realQuadNorm d Y₂ + (M : ℤ) * realQuadTrace d (realQuadConj d Y₂ * Z) +
        (M : ℤ) ^ 2 * realQuadNorm d Z := by rw [hY]; exact_mod_cast realQuadNorm_add_mul_int hd hd8 (M : ℤ) Y₂ Z
    obtain ⟨q₁, hq₁⟩ := hBY₂; obtain ⟨q₂, hq₂⟩ := hBtr; obtain ⟨q₃, hq₃⟩ := hBZ
    rw [h1, hq₁, hq₂, hq₃, show (B : ℤ) ^ 2 * q₁ + (M : ℤ) * ((B : ℤ) ^ 2 * q₂) +
        (M : ℤ) ^ 2 * ((B : ℤ) ^ 2 * q₃) = (B : ℤ) ^ 2 * (q₁ + (M : ℤ) * q₂ + (M : ℤ) ^ 2 * q₃) by ring,
      Int.mul_ediv_cancel_left _ hB0, Int.mul_ediv_cancel_left _ hB0, Int.mul_ediv_cancel_left _ hB0, Int.mul_ediv_cancel_left _ hB0]
  refine kloostermanSummand_eq_of_congr 𝔫 ψ ha₁
    (by rw [hnorm_diff]; exact ⟨realQuadTrace d (realQuadConj d Y₂ * Z) / (B : ℤ) ^ 2 +
      (M : ℤ) * (realQuadNorm d Z / (B : ℤ) ^ 2), by ring⟩) ?_ ?_ ?_
  · intro hda hy₂
    have hmod0 : realQuadModD hd hd8 (realQuadConj d Y₂ * Z) = 0 := by
      rw [map_mul, (realQuadModD_conj_norm_trace hd hd8 Y₂).1, (realQuadModD_eq_zero_iff hd hd8 Y₂).mpr hy₂, zero_mul]
    have htr_d : (d : ℤ) ∣ realQuadTrace d (realQuadConj d Y₂ * Z) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (by rw [(realQuadModD_conj_norm_trace hd hd8 _).2.2, hmod0, mul_zero])
    have hdB_nat : Nat.Coprime d B := hd.coprime_iff_not_dvd.mpr h𝔟_d
    have hcop : IsCoprime (d : ℤ) ((B : ℤ) ^ 2) :=
      (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hdB_nat) : IsCoprime (d : ℤ) (B : ℤ)).pow_right
    have hd_trB : (d : ℤ) ∣ realQuadTrace d (realQuadConj d Y₂ * Z) / (B : ℤ) ^ 2 :=
      hcop.dvd_of_dvd_mul_left (by rwa [Int.mul_ediv_cancel' hBtr])
    have hNa_ne : ((N₁' * a₁ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast mul_ne_zero hN₁'0 (by omega)
    have hM_eq : (M : ℤ) = (f' : ℤ) * ((N₁' * a₁ : ℕ) : ℤ) := by
      exact_mod_cast (show N * a₁ = f' * (N₁' * a₁) by dsimp [N, N₁', f']; rw [← hf'N]; ring)
    set K := (f' : ℤ) * (realQuadTrace d (realQuadConj d Y₂ * Z) / (B : ℤ) ^ 2) +
      (M : ℤ) * (f' : ℤ) * (realQuadNorm d Z / (B : ℤ) ^ 2)
    have hsplit : realQuadNorm d Y₁ / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ) =
        (realQuadNorm d Y₂ / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) + K * ((N₁' * a₁ : ℕ) : ℤ) := by
      dsimp [K]; rw [hnorm_diff, hM_eq]; push_cast; ring
    rw [hsplit, Int.add_mul_ediv_right _ _ hNa_ne,
      show -(((realQuadNorm d Y₂ / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ)) + K) -
        -((realQuadNorm d Y₂ / (B : ℤ) ^ 2 + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ)) = -K by ring]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hd_trB _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hda N) _) _))
  · have htr : realQuadTrace d (realQuadConj d νB * Y₁ * realQuadSqrtInt d) =
        realQuadTrace d (realQuadConj d νB * Y₂ * realQuadSqrtInt d) +
        (M : ℤ) * realQuadTrace d (realQuadConj d νB * Z * realQuadSqrtInt d) := by
      have h1 : realQuadConj d νB * Y₁ * realQuadSqrtInt d =
          realQuadConj d νB * Y₂ * realQuadSqrtInt d + (M : ℤ) • (realQuadConj d νB * Z * realQuadSqrtInt d) := by
        rw [hY, zsmul_eq_mul]; push_cast; ring
      rw [realQuadTrace, h1, LinearMap.map_add, LinearMap.map_smul, smul_eq_mul]; rfl
    obtain ⟨s₁, hs₁⟩ := realQuadTrace_mul_sqrt_dvd_d hd hd8 νB Y₂
    obtain ⟨s₂, hs₂⟩ := realQuadTrace_mul_sqrt_dvd_d hd hd8 νB Z
    have hsymp : realQuadSymp d νB Y₁ = realQuadSymp d νB Y₂ + (M : ℤ) * realQuadSymp d νB Z := by
      rw [realQuadSymp, realQuadSymp, realQuadSymp, htr, hs₁, hs₂,
        show (d : ℤ) * s₁ + (M : ℤ) * ((d : ℤ) * s₂) = (d : ℤ) * (s₁ + (M : ℤ) * s₂) by ring,
        Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne_zero),
        Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne_zero), Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne_zero)]
    obtain ⟨k₁, hk₁⟩ := hBSY₂; obtain ⟨k₂, hk₂⟩ := hBSZ
    rw [hsymp, hk₁, hk₂, show (B : ℤ) ^ 2 * k₁ + (M : ℤ) * ((B : ℤ) ^ 2 * k₂) =
      (B : ℤ) ^ 2 * (k₁ + (M : ℤ) * k₂) by ring, Int.mul_ediv_cancel_left _ hB0, Int.mul_ediv_cancel_left _ hB0]
    exact ⟨k₂, by ring⟩
  · intro hda
    have hsq_K : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)
    have hsq_d : (d : 𝓞 (realQuadField d)) = realQuadSqrtInt d * realQuadSqrtInt d :=
      Subtype.ext (by rw [← sq]; exact hsq_K.symm)
    have hd_MZ : (d : ℤ) ∣ (M : ℤ) := dvd_mul_of_dvd_right hda N
    have hd_M : (d : 𝓞 (realQuadField d)) ∣ (M : 𝓞 (realQuadField d)) :=
      ⟨(hd_MZ.choose : 𝓞 _), by exact_mod_cast hd_MZ.choose_spec⟩
    have hsqrt_M : realQuadSqrtInt d ∣ ((M : ℕ) : 𝓞 (realQuadField d)) * Z :=
      dvd_mul_of_dvd_left (dvd_trans ⟨realQuadSqrtInt d, hsq_d⟩ hd_M) Z
    rw [hY]; exact ⟨fun h ↦ (dvd_add_left hsqrt_M).mp h, fun h ↦ dvd_add h hsqrt_M⟩

def finMod (z : ℤ) (M : ℕ) (hM : 0 < M) : Fin M :=
  ⟨(z % (M : ℤ)).toNat, by
    have hM0 : (M : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr hM.ne'
    have hMp : (0 : ℤ) < M := Int.natCast_pos.mpr hM
    exact_mod_cast (Int.toNat_of_nonneg (Int.emod_nonneg z hM0) ▸ Int.emod_lt_of_pos z hMp : ((z % (M : ℤ)).toNat : ℤ) < M)⟩

lemma finMod_spec (z : ℤ) (M : ℕ) (hM : 0 < M) :
    z = ((finMod z M hM : ℕ) : ℤ) + (M : ℤ) * (z / (M : ℤ)) := by
  have h := (Int.emod_add_mul_ediv z (M : ℤ)).symm
  rwa [← Int.toNat_of_nonneg (Int.emod_nonneg z (Int.ofNat_ne_zero.mpr hM.ne'))] at h

lemma ideal_mod_repr {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) {M : ℕ} (hM_pos : 0 < M)
    (Y : 𝓞 (realQuadField d)) (hY : Y ∈ shiftedSqConjIdeal d 𝔟) :
    ∃! f : Module.Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → Fin M,
      ∃ Z ∈ shiftedSqConjIdeal d 𝔟,
        Y = (∑ j, ((f j : ℕ) : 𝓞 (realQuadField d)) * shiftedBasisElem d 𝔟 j) +
          (M : 𝓞 (realQuadField d)) * Z := by
  let hb_spec := shiftedBasisElem_spec hd8 𝔟
  obtain ⟨c, hc, hc_uniq⟩ := (hb_spec.2 Y).mp hY
  let f : Module.Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → Fin M :=
    fun j ↦ finMod (c j) M hM_pos
  refine ⟨f, ⟨∑ j, (c j / (M : ℤ) : 𝓞 _) * shiftedBasisElem d 𝔟 j,
      Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_spec.1 j).2, ?_⟩, ?_⟩
  · rw [hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdiv : (c j : 𝓞 (realQuadField d)) = ((f j : ℕ) : 𝓞 _) + (M : 𝓞 _) * (c j / (M : ℤ) : 𝓞 _) := by
      exact_mod_cast finMod_spec (c j) M hM_pos
    rw [hdiv]; ring
  · rintro f' ⟨Z, hZ, hYZ⟩; obtain ⟨g, hg, _⟩ := (hb_spec.2 Z).mp hZ
    have h_eq : Y = ∑ j, (((f' j : ℕ) : ℤ) + (M : ℤ) * g j : ℤ) * shiftedBasisElem d 𝔟 j := by
      rw [hYZ, hg, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; push_cast; ring
    have hfg := funext fun j ↦ congr_fun ((hc_uniq _ hc).trans (hc_uniq _ h_eq).symm) j
    ext j; have hj := congrArg (fun z : ℤ ↦ z % (M : ℤ)) (congr_fun hfg j)
    have h1 : c j % (M : ℤ) = (f j : ℤ) :=
      (Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hM_pos.ne'))).symm
    have h2 : (((f' j : ℕ) : ℤ) + (M : ℤ) * g j) % (M : ℤ) = (f' j : ℤ) := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (f' j).isLt)]
    rw [h1, h2] at hj; exact_mod_cast hj.symm


end Lib.HilbertGalois.Rational
