module

public import Lib.HilbertGalois.Rational.KernelFourierDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelGaussSum
import Lib.HilbertGalois.Rational.KernelKloostermanCoprime
import Lib.HilbertGalois.Rational.KernelKloostermanDvdNorm
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Global Kloosterman identity for `d ∣ a₁` and unified theorem

* `realQuadSymp_mul_sqrt`: `T(ν, √d · w) = Tr(ν' · w)`.
* `fullWeight_fourier_expansion`: finite Fourier expansion of
  `[N₁' a' ∣ Y] · w_N(-Y / (N₁' a')) · (-Y / (N₁' a') / d)` modulo `N d a'` via `G_tot(1)`.
* `kernelKloosterman_eq_of_dvd`: global Kloosterman identity for `d ∣ a₁` via the `d`-to-1 map
  `w ↦ √d w`, completion of the square `w₀ = z + s⁻¹ ν'`, and `normGaussSum_eq_of_dvd`.
* `kernelKloosterman_eq`: unified Kloosterman identity for all `1 ≤ a₁`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Symplectic pairing against `√d · w` reduces to the trace `Tr_{K/ℚ}(ν' · w)`. -/
theorem realQuadSymp_mul_sqrt {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (ν w : 𝓞 (realQuadField d)) :
    realQuadSymp d ν (realQuadSqrtInt d * w) = realQuadTrace d (realQuadConj d ν * w) := by
  let _ := hd8; rw [realQuadSymp]
  have hmul : realQuadConj d ν * (realQuadSqrtInt d * w) * realQuadSqrtInt d =
      (d : ℤ) • (realQuadConj d ν * w) := by
    rw [zsmul_eq_mul, Int.cast_natCast]; linear_combination (realQuadConj d ν * w) * dvdRealQuadSqrtInt_sq d
  rw [hmul, realQuadTrace, LinearMap.map_smul, smul_eq_mul]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hd.ne_zero)

/-- Finite Fourier expansion of `[N₁' a' ∣ Y] · w_N(-Y/(N₁'a')) · (-Y/(N₁'a') / d)` mod `N d a'`. -/
theorem fullWeight_fourier_expansion {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {a' : ℕ} (ha' : 1 ≤ a') (Y : ℤ) :
    (if ((kernelCofactor 𝔫 ψ * a' : ℕ) : ℤ) ∣ Y then
        kernelLevelWeight 𝔫 ψ (-(Y / ((kernelCofactor 𝔫 ψ * a' : ℕ) : ℤ))) *
          (legendreSym d (-(Y / ((kernelCofactor 𝔫 ψ * a' : ℕ) : ℤ))) : ℂ)
      else 0) =
      (kernelGaussSum d 𝔫 ψ 1 / ((Ideal.absNorm 𝔫.1 * d * a' : ℕ) : ℂ)) *
        ∑ T ∈ Finset.range (Ideal.absNorm 𝔫.1 * d * a'),
          kernelBCChar d 𝔫 ψ T *
            Complex.exp (2 * Real.pi * Complex.I *
              (((T : ℤ) * Y : ℤ) : ℂ) / ((Ideal.absNorm 𝔫.1 * d * a' : ℕ) : ℂ)) := by
  set N := Ideal.absNorm 𝔫.1; set f' := kernelModulus 𝔫 ψ
  set N₁' := kernelCofactor 𝔫 ψ; set M := N * d * a'
  obtain ⟨hf'N, hf'_ne, hN₁'_ne, -⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hd : d.Prime := Fact.out
  have hM_eq : M = (f' * d) * (N₁' * a') := by dsimp [M, N, f', N₁']; rw [← hf'N]; ring
  have hNa'_pos : 0 < N₁' * a' := Nat.mul_pos (Nat.pos_of_ne_zero hN₁'_ne) ha'
  have hf'd_pos : 0 < f' * d := Nat.mul_pos (Nat.pos_of_ne_zero hf'_ne) hd.pos
  have hM_pos : 0 < M := by rw [hM_eq]; exact Nat.mul_pos hf'd_pos hNa'_pos
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  have hrhs : (kernelGaussSum d 𝔫 ψ 1 / (M : ℂ)) *
      ∑ T ∈ Finset.range M, kernelBCChar d 𝔫 ψ T * dvdCexpDiv M ((T : ℤ) * Y) =
      (M : ℂ)⁻¹ * ∑ s ∈ Finset.range (f' * d),
        kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          (if (M : ℤ) ∣ (s : ℤ) * ((N₁' * a' : ℕ) : ℤ) + Y then (M : ℂ) else 0) := by
    rw [div_eq_mul_inv, mul_comm (kernelGaussSum d 𝔫 ψ 1) (M : ℂ)⁻¹, mul_assoc, Finset.mul_sum]
    have hstep1 : ∀ T ∈ Finset.range M,
        kernelGaussSum d 𝔫 ψ 1 * (kernelBCChar d 𝔫 ψ T * dvdCexpDiv M ((T : ℤ) * Y)) =
        ∑ s ∈ Finset.range (f' * d), kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          dvdCexpDiv M ((T : ℤ) * ((s : ℤ) * ((N₁' * a' : ℕ) : ℤ) + Y)) := fun T _ ↦ by
      rw [← mul_assoc, ← kernelGaussSum_eq_mul_bcChar hd8 𝔫 hdN ψ T, kernelGaussSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [dvdCexpDiv]; rw [show kernelModulus 𝔫 ψ = f' from rfl, mul_assoc, ← Complex.exp_add]
      congr 2; rw [show (M : ℂ) = ((f' * d : ℕ) : ℂ) * ((N₁' * a' : ℕ) : ℂ) by exact_mod_cast hM_eq]
      have hN₁'c : (N₁' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁'_ne
      have ha'c : (a' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hf'c : (f' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf'_ne
      have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
      push_cast; field_simp
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]; congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by rw [← Finset.mul_sum, dvdSum_range_cexp_eq M hM_pos]
  change _ = (kernelGaussSum d 𝔫 ψ 1 / (M : ℂ)) * ∑ T ∈ Finset.range M, kernelBCChar d 𝔫 ψ T * dvdCexpDiv M ((T : ℤ) * Y)
  rw [hrhs]
  by_cases hY : ((N₁' * a' : ℕ) : ℤ) ∣ Y
  · simp only [hY, ↓reduceIte]
    set q : ℤ := Y / ((N₁' * a' : ℕ) : ℤ)
    have hYq : Y = ((N₁' * a' : ℕ) : ℤ) * q := (Int.mul_ediv_cancel' hY).symm
    have hNa'z : ((N₁' * a' : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hNa'_pos.ne'
    have : NeZero (f' * d) := ⟨hf'd_pos.ne'⟩
    let s₀ : ℕ := ((-q : ℤ) : ZMod (f' * d)).val
    have hs₀_lt : s₀ < f' * d := ZMod.val_lt _
    have hdvd_iff : ∀ s ∈ Finset.range (f' * d),
        ((M : ℤ) ∣ (s : ℤ) * ((N₁' * a' : ℕ) : ℤ) + Y) ↔ s = s₀ := fun s hs ↦ by
      rw [hM_eq, hYq, Nat.cast_mul, show (s : ℤ) * ((N₁' * a' : ℕ) : ℤ) + ((N₁' * a' : ℕ) : ℤ) * q =
        ((s : ℤ) + q) * ((N₁' * a' : ℕ) : ℤ) by ring, mul_dvd_mul_iff_right hNa'z, ← sub_neg_eq_add,
        ← ZMod.intCast_eq_intCast_iff_dvd_sub, eq_comm, Int.cast_natCast]
      exact ⟨fun h ↦ by have hv := congrArg ZMod.val h; simpa [s₀, ZMod.val_natCast_of_lt (Finset.mem_range.mp hs)] using hv,
        fun h ↦ by simp [h, s₀]⟩
    have hsum_eq : ∑ s ∈ Finset.range (f' * d),
        kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          (if (M : ℤ) ∣ (s : ℤ) * ((N₁' * a' : ℕ) : ℤ) + Y then (M : ℂ) else 0) =
        kernelLevelWeight 𝔫 ψ (s₀ : ℤ) * (legendreSym d (s₀ : ℤ) : ℂ) * (M : ℂ) := by
      have hite : ∀ s ∈ Finset.range (f' * d), kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) *
          (if (M : ℤ) ∣ (s : ℤ) * ((N₁' * a' : ℕ) : ℤ) + Y then (M : ℂ) else 0) =
          if s = s₀ then kernelLevelWeight 𝔫 ψ (s : ℤ) * (legendreSym d (s : ℤ) : ℂ) * (M : ℂ) else 0 :=
        fun s hs ↦ by simp only [hdvd_iff s hs]; split_ifs <;> simp
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.range (f' * d)) s₀]; simp [Finset.mem_range.mpr hs₀_lt]
    rw [hsum_eq, ← mul_assoc, mul_comm (M : ℂ)⁻¹ _, mul_assoc, inv_mul_cancel₀ hM0, mul_one]
    have hs₀_dvd : ((f' * d : ℕ) : ℤ) ∣ (s₀ : ℤ) - (-q) := by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp [s₀]
    rw [show kernelLevelWeight 𝔫 ψ (s₀ : ℤ) = kernelLevelWeight 𝔫 ψ (-q) from by
        simpa using kernelLevelWeight_congr_mul 𝔫 ψ isCoprime_one_left
          (by simpa using dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_right f' d)) hs₀_dvd),
      show legendreSym d (s₀ : ℤ) = legendreSym d (-q) from by
        have hzd : ((-q : ℤ) : ZMod d) = ((s₀ : ℤ) : ZMod d) :=
          (ZMod.intCast_eq_intCast_iff_dvd_sub (-q) (s₀ : ℤ) d).mpr
            (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left d f')) hs₀_dvd)
        simp only [legendreSym, hzd]]
  · simp only [hY, ↓reduceIte]
    rw [Finset.sum_eq_zero (fun s _ ↦ by
      have hnot : ¬ (M : ℤ) ∣ (s : ℤ) * ((N₁' * a' : ℕ) : ℤ) + Y := fun hdiv ↦
        hY ((Int.dvd_add_right (dvd_mul_left _ (s : ℤ))).mp
          (dvd_trans (by rw [hM_eq]; exact Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)) hdiv))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]), mul_zero]

/-- Global Kloosterman identity for `1 ≤ a₁` with `d ∣ a₁`. -/
theorem kernelKloosterman_eq_of_dvd {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (m : ℕ) {a₁ : ℕ} (ha₁ : 1 ≤ a₁) (hda₁ : d ∣ a₁) (ν : 𝓞 (realQuadField d)) :
    kernelKloosterman d hd8 𝔫 ψ m a₁ ν =
      (kernelGaussSum d 𝔫 ψ 1 / (Real.sqrt d : ℂ)) *
        ∑ r ∈ (Nat.divisors a₁).filter (fun r ↦ ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν),
          (r : ℂ) * kernelBCChar d 𝔫 ψ r *
            kloostermanSum (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ)
              (realQuadNorm d ν / (r : ℤ) ^ 2) (Ideal.absNorm 𝔫.1 * (a₁ / r)) := by
  have hd : d.Prime := Fact.out
  obtain ⟨a', ha'_eq⟩ := hda₁
  have ha' : 1 ≤ a' := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at ha'_eq; rw [ha'_eq] at ha₁; omega
  subst ha'_eq
  set N := Ideal.absNorm 𝔫.1; set M := N * d * a'
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos hN hd.pos) ha'
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
  let F : ℕ → ℂ := fun T ↦ kernelBCChar d 𝔫 ψ T * dvdCexpDiv M ((T : ℤ) * (m : ℤ)) *
    ∑ u ∈ Finset.range M, ∑ v ∈ Finset.range M,
      dvdCexpDiv M (-(T : ℤ) * realQuadNorm d (dvdQuadPt hd8 u v) + realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 u v))
  have h1 : (d : ℂ) * kernelKloosterman d hd8 𝔫 ψ m (d * a') ν =
      (kernelGaussSum d 𝔫 ψ 1 / (M : ℂ)) * ∑ T ∈ Finset.range M, F T := by
    rw [dvdKernelKloosterman_sqrt_reparam hd8 𝔫 ψ m ha' ν, show N * (d * a') = M by dsimp [M]; ring]
    have hstep : ∀ u ∈ Finset.range M, ∀ v ∈ Finset.range M,
        (if ((kernelCofactor 𝔫 ψ * a' : ℕ) : ℤ) ∣ (m : ℤ) - realQuadNorm d (dvdQuadPt hd8 u v) then
            kernelLevelWeight 𝔫 ψ (-(((m : ℤ) - realQuadNorm d (dvdQuadPt hd8 u v)) / ((kernelCofactor 𝔫 ψ * a' : ℕ) : ℤ))) *
              (legendreSym d (-(((m : ℤ) - realQuadNorm d (dvdQuadPt hd8 u v)) / ((kernelCofactor 𝔫 ψ * a' : ℕ) : ℤ))) : ℂ)
          else 0) * dvdCexpDiv M (realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 u v)) =
        ∑ T ∈ Finset.range M, (kernelGaussSum d 𝔫 ψ 1 / (M : ℂ)) *
          (kernelBCChar d 𝔫 ψ T * dvdCexpDiv M ((T : ℤ) * (m : ℤ)) *
            dvdCexpDiv M (-(T : ℤ) * realQuadNorm d (dvdQuadPt hd8 u v) +
              realQuadTrace d (realQuadConj d ν * dvdQuadPt hd8 u v))) := fun u _ v _ ↦ by
      rw [fullWeight_fourier_expansion hd8 𝔫 hdN ψ ha' ((m : ℤ) - realQuadNorm d (dvdQuadPt hd8 u v)),
        show (Ideal.absNorm 𝔫.1 * d * a' : ℕ) = M from rfl, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      dsimp [dvdCexpDiv]; congr 1
      rw [mul_assoc (kernelBCChar d 𝔫 ψ T), mul_assoc (kernelBCChar d 𝔫 ψ T), ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ hstep u hu v hv]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm]
    rw [Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun T _ ↦ by simp_rw [← Finset.mul_sum]; rfl
  have hbc_zero : ∀ T : ℕ, ¬ Nat.Coprime T (N * d) → kernelBCChar d 𝔫 ψ T = 0 := fun T hnc ↦ by
    unfold kernelBCChar
    by_cases hcN : Nat.Coprime T N
    · have hdT : d ∣ T := hd.dvd_iff_not_coprime.mpr fun hcd ↦ hnc (hcN.mul_right hcd.symm)
      simp [(legendreSym.eq_zero_iff d (T : ℤ)).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd T d).mpr (Int.natCast_dvd_natCast.mpr hdT))]
    · have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
      have h0 : ratDirichletChar 𝔫 ψ (T : ZMod N) = 0 := by
        simpa using (DirichletCharacter.apply_eq_zero_iff (ratDirichletChar 𝔫 ψ) T).mpr (by rwa [Nat.isCoprime_iff_coprime])
      rw [h0, mul_zero]
  let S_r := (Nat.divisors (d * a')).filter fun r ↦ ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν
  have hpart : ∑ T ∈ Finset.range M, F T =
      ∑ r ∈ S_r.filter (fun r ↦ Nat.Coprime r (N * d)),
        ∑ T ∈ (Finset.range M).filter (fun T ↦ Nat.gcd T M = r), F T := by
    rw [← Finset.sum_biUnion (fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦
      hne ((Finset.mem_filter.mp hT₁).2.symm.trans (Finset.mem_filter.mp hT₂).2))]
    refine (Finset.sum_subset (fun T hT ↦ by rcases Finset.mem_biUnion.mp hT with ⟨_, _, hrT⟩; exact (Finset.mem_filter.mp hrT).1)
      fun T hT hnot ↦ ?_).symm
    by_cases hcopT : Nat.Coprime T (N * d)
    · set r := Nat.gcd T M; have hrT : r ∣ T := Nat.gcd_dvd_left T M; have hrM : r ∣ M := Nat.gcd_dvd_right T M
      have hcop_rNd : Nat.Coprime r (N * d) := hcopT.coprime_dvd_left hrT
      have hr_a' : r ∣ a' := hcop_rNd.dvd_of_dvd_mul_left (show r ∣ (N * d) * a' from hrM)
      have hr_div : r ∈ Nat.divisors (d * a') := Nat.mem_divisors.mpr ⟨hr_a'.trans (dvd_mul_left a' d), (mul_pos hd.pos ha').ne'⟩
      by_cases hν : ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν
      · exact False.elim (hnot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr_div, hν⟩, hcop_rNd⟩,
          Finset.mem_filter.mpr ⟨hT, rfl⟩⟩))
      · have hr_pos : 0 < r := Nat.gcd_pos_of_pos_right T hM_pos
        have : NeZero (M / r) := ⟨(Nat.div_pos (Nat.le_of_dvd hM_pos hrM) hr_pos).ne'⟩
        have hcop_tB : Nat.Coprime (T / r) (M / r) := Nat.coprime_of_dvd fun p hp hpt hpB ↦ hp.not_dvd_one
          ((Nat.mul_dvd_mul_iff_left hr_pos).mp (by
            have hdiv : r * p ∣ T.gcd M := Nat.dvd_gcd ((Nat.mul_div_cancel' hrT) ▸ mul_dvd_mul_left r hpt)
              ((Nat.mul_div_cancel' hrM) ▸ mul_dvd_mul_left r hpB)
            simpa only [mul_one] using hdiv))
        have hs : ((M / r : ℕ) : ℤ) ∣ ((T / r : ℕ) : ℤ) * ((ZMod.unitOfCoprime (T / r) hcop_tB)⁻¹ : (ZMod (M / r))ˣ).1.val - 1 := by
          rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_one, Int.cast_mul, Int.cast_natCast,
            Int.cast_natCast, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (T / r) hcop_tB, ← Units.val_mul,
            mul_inv_cancel, Units.val_one]
        have hS0 := dvdNorm_trace_sum_eq hd8 hN ha' rfl hcopT ν hs
        change _ = if ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν then _ else 0 at hS0
        simp only [hν, ↓reduceIte] at hS0; dsimp [F]; rw [hS0]; ring
    · simp [F, hbc_zero T hcopT]
  have hr_term : ∀ r ∈ S_r.filter (fun r ↦ Nat.Coprime r (N * d)),
      ∑ T ∈ (Finset.range M).filter (fun T ↦ Nat.gcd T M = r), F T =
        (M : ℂ) * (Real.sqrt d : ℂ) * (r : ℂ) * kernelBCChar d 𝔫 ψ r *
          kloostermanSum N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (N * (d * a' / r)) := by
    intro r hr
    have hcop_rNd := (Finset.mem_filter.mp hr).2
    have hr_da' : r ∣ d * a' := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
    have hν := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_da' (mul_pos hd.pos ha')
    have hr_a' : r ∣ a' := (hcop_rNd.coprime_dvd_right (dvd_mul_left d N)).dvd_of_dvd_mul_left hr_da'
    set B := M / r; have hrM : r ∣ M := hr_a'.trans (dvd_mul_left a' (N * d))
    have hrB : r * B = M := Nat.mul_div_cancel' hrM
    have hB_eq : B = N * (d * a' / r) := by
      rw [Nat.mul_div_assoc d hr_a']
      exact Nat.mul_left_cancel hr_pos (by
        calc r * B = M := hrB
          _ = N * d * (r * (a' / r)) := by dsimp [M]; rw [Nat.mul_div_cancel' hr_a']
          _ = r * (N * (d * (a' / r))) := by ring)
    have hB_ge2 : 2 ≤ B := le_trans hd.two_le (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hM_pos hrM) hr_pos)
      (hB_eq ▸ dvd_mul_of_dvd_right (Nat.mul_div_assoc d hr_a' ▸ dvd_mul_right d _) N))
    have : NeZero B := ⟨by omega⟩; have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
    have hbij : ∑ T ∈ (Finset.range M).filter (fun T ↦ Nat.gcd T M = r), F T =
        ∑ x : (ZMod B)ˣ, F (r * (x⁻¹ : (ZMod B)ˣ).1.val) :=
      (Finset.sum_bij (fun (x : (ZMod B)ˣ) _ ↦ r * (x⁻¹ : (ZMod B)ˣ).1.val)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrB ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr_pos),
          by rw [← hrB, Nat.gcd_mul_left, (ZMod.isUnit_iff_coprime (x⁻¹ : (ZMod B)ˣ).1.val B).mp (by simp), mul_one]⟩)
        (fun x₁ _ x₂ _ h ↦ by
          have hval := Nat.eq_of_mul_eq_mul_left hr_pos h
          rw [← inv_inv x₁, ← inv_inv x₂]; congr 1
          exact Units.ext (by rw [← ZMod.natCast_zmod_val (x₁⁻¹ : (ZMod B)ˣ).1, ← ZMod.natCast_zmod_val (x₂⁻¹ : (ZMod B)ˣ).1, hval]))
        (fun T hT ↦ by
          have hTm := Finset.mem_filter.mp hT; have hrT : r ∣ T := hTm.2 ▸ Nat.gcd_dvd_left T M
          have hcop_tB : Nat.Coprime (T / r) B := Nat.coprime_of_dvd fun p hp hpt hpB ↦ hp.not_dvd_one (by
            have hdvdT : r * p ∣ T := (Nat.mul_div_cancel' hrT) ▸ mul_dvd_mul_left r hpt
            have hdvdM : r * p ∣ M := hrB ▸ mul_dvd_mul_left r hpB
            have hdiv : r * p ∣ T.gcd M := Nat.dvd_gcd hdvdT hdvdM
            rw [hTm.2] at hdiv
            exact (Nat.mul_dvd_mul_iff_left hr_pos).mp (by simpa only [mul_one] using hdiv))
          refine ⟨(ZMod.unitOfCoprime (T / r) hcop_tB)⁻¹, Finset.mem_univ _, ?_⟩
          rw [inv_inv, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Nat.lt_of_mul_lt_mul_left
            (by rw [Nat.mul_div_cancel' hrT, hrB]; exact Finset.mem_range.mp hTm.1)), Nat.mul_div_cancel' hrT])
        fun _ _ ↦ rfl).symm
    have hkloo : kloostermanSum N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (N * (d * a' / r)) =
        ∑ x : (ZMod B)ˣ, (⇑(ratDirichletChar 𝔫 ψ)⁻¹) ((x.1.val : ℕ) : ZMod N) *
          dvdCexpDiv B ((m : ℤ) * ((x⁻¹ : (ZMod B)ˣ).1.val : ℤ) + (realQuadNorm d ν / (r : ℤ) ^ 2) * (x.1.val : ℤ)) := by
      have hB0 : B ≠ 0 := by omega
      have hB1 : B ≠ 1 := by omega
      rw [← hB_eq, kloostermanSum]; simp only [hB0, ↓reduceDIte, hB1, ↓reduceIte]; rfl
    rw [hbij, hkloo, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    set t : ℕ := (x⁻¹ : (ZMod B)ˣ).1.val; set s : ℕ := x.1.val
    have hcop_tB : Nat.Coprime t B := (ZMod.isUnit_iff_coprime t B).mp (by simp [t])
    have hcop_T_Nd : Nat.Coprime (r * t) (N * d) := hcop_rNd.mul_left (hcop_tB.coprime_dvd_right (by
      rw [hB_eq, Nat.mul_div_assoc d hr_a']; exact ⟨a' / r, by ring⟩))
    have hgcd_T_M : Nat.gcd (r * t) M = r := by rw [← hrB, Nat.gcd_mul_left, hcop_tB, mul_one]
    have hs_div : (B : ℤ) ∣ (t : ℤ) * (s : ℤ) - 1 := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
      have h1 := congrArg (fun u : (ZMod B)ˣ ↦ (u : ZMod B)) (inv_mul_cancel x)
      simp only [Units.val_mul, Units.val_one] at h1; simp [t, s] at h1 ⊢
    have hs_div' : ((M / (r * t).gcd M : ℕ) : ℤ) ∣ ((r * t / (r * t).gcd M : ℕ) : ℤ) * (s : ℤ) - 1 := by
      rw [hgcd_T_M, Nat.mul_div_cancel_left _ hr_pos]; exact hs_div
    have hS := dvdNorm_trace_sum_eq hd8 hN ha' rfl hcop_T_Nd ν hs_div'
    rw [show (N * d * a' : ℕ) = M from rfl, hgcd_T_M, Nat.mul_div_cancel_left _ hr_pos] at hS
    simp only [hν, ↓reduceIte] at hS
    dsimp [F]; rw [show -((r : ℤ) * (t : ℤ)) = -((r * t : ℕ) : ℤ) by push_cast; ring, hS, show B = M / r from rfl]
    have hleg_sq : (legendreSym d (t : ℤ) : ℂ) * (legendreSym d (t : ℤ) : ℂ) = 1 := by
      have hdt : ¬ (d : ℤ) ∣ (t : ℤ) := fun hdvd ↦ hd.not_dvd_one
        ((hcop_T_Nd.coprime_dvd_left (dvd_mul_left t r)).coprime_dvd_right (dvd_mul_left d N) ▸
          Nat.dvd_gcd (Int.natCast_dvd_natCast.mp hdvd) dvd_rfl)
      exact_mod_cast (by rw [← sq]; exact legendreSym.sq_one d fun h0 ↦ hdt ((ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp h0))
    have hbc_mul : kernelBCChar d 𝔫 ψ (r * t) * (legendreSym d (t : ℤ) : ℂ) =
        kernelBCChar d 𝔫 ψ r * ratDirichletChar 𝔫 ψ ((t : ℕ) : ZMod N) := by
      simp only [kernelBCChar, Nat.cast_mul, legendreSym.mul, Int.cast_mul, map_mul]
      calc _ = (legendreSym d (r : ℤ) : ℂ) * ratDirichletChar 𝔫 ψ (r : ZMod N) * ratDirichletChar 𝔫 ψ (t : ZMod N) *
              ((legendreSym d (t : ℤ) : ℂ) * (legendreSym d (t : ℤ) : ℂ)) := by ring
        _ = _ := by rw [hleg_sq, mul_one]
    have hχ_inv : (⇑(ratDirichletChar 𝔫 ψ)⁻¹) ((s : ℕ) : ZMod N) = ratDirichletChar 𝔫 ψ ((t : ℕ) : ZMod N) := by
      have hstN : ((s : ℕ) : ZMod N) * ((t : ℕ) : ZMod N) = 1 := by
        rw [← Nat.cast_mul, ← Int.cast_natCast, ← Int.cast_one, ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact (Int.natCast_dvd_natCast.mpr (hB_eq ▸ dvd_mul_right N _)).trans
          (dvd_sub_comm.mp (by simpa [mul_comm (t : ℤ) (s : ℤ)] using hs_div))
      rw [MulChar.inv_apply_eq_inv']; exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, hstN, map_one])
    have hexp_comb : dvdCexpDiv M (((r * t : ℕ) : ℤ) * (m : ℤ)) *
        dvdCexpDiv B ((s : ℤ) * (realQuadNorm d ν / (r : ℤ) ^ 2)) =
        dvdCexpDiv B ((m : ℤ) * (t : ℤ) + (realQuadNorm d ν / (r : ℤ) ^ 2) * (s : ℤ)) := by
      dsimp [dvdCexpDiv]; rw [← Complex.exp_add]; congr 1
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'; have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; rw [show (M : ℂ) = (r : ℂ) * (B : ℂ) by exact_mod_cast hrB.symm]; field_simp
    have hM_mul : (r : ℂ) ^ 2 * (B : ℂ) = (M : ℂ) * (r : ℂ) := by exact_mod_cast (by rw [← hrB]; ring : r ^ 2 * B = M * r)
    rw [show M / r = B from rfl, show (r : ℤ) * (t : ℤ) * (m : ℤ) = ((r * t : ℕ) : ℤ) * (m : ℤ) by push_cast; ring]
    calc _ = ((r : ℂ) ^ 2 * (B : ℂ)) * (Real.sqrt d : ℂ) *
            (kernelBCChar d 𝔫 ψ (r * t) * (legendreSym d (t : ℤ) : ℂ)) *
            (dvdCexpDiv M (((r * t : ℕ) : ℤ) * (m : ℤ)) * dvdCexpDiv B ((s : ℤ) * (realQuadNorm d ν / (r : ℤ) ^ 2))) := by ring
      _ = _ := by rw [hM_mul, hbc_mul, hχ_inv, hexp_comb]; simp only [t, s]; ring
  have hRHS : ∑ r ∈ S_r.filter (fun r ↦ Nat.Coprime r (N * d)),
      (r : ℂ) * kernelBCChar d 𝔫 ψ r *
        kloostermanSum N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (N * (d * a' / r)) =
      ∑ r ∈ S_r, (r : ℂ) * kernelBCChar d 𝔫 ψ r *
        kloostermanSum N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ) (realQuadNorm d ν / (r : ℤ) ^ 2) (N * (d * a' / r)) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hc <;> [rfl; simp [hbc_zero r hc]]
  have hsqrt_ne : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hd.pos : (0 : ℝ) < d)).ne'
  have hd_sq : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  apply mul_left_cancel₀ hd_ne
  rw [h1, hpart, Finset.sum_congr rfl hr_term]; simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]; simp_rw [← mul_assoc] at hRHS ⊢
  rw [hRHS]; dsimp only [S_r, N]; rw [← hd_sq]; field_simp

/-- Unified global Kloosterman identity for all `1 ≤ a₁`. -/
theorem kernelKloosterman_eq {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (m : ℕ) {a₁ : ℕ} (ha₁ : 1 ≤ a₁) (ν : 𝓞 (realQuadField d)) :
    kernelKloosterman d hd8 𝔫 ψ m a₁ ν =
      (kernelGaussSum d 𝔫 ψ 1 / (Real.sqrt d : ℂ)) *
        ∑ r ∈ (Nat.divisors a₁).filter (fun r ↦ ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν),
          (r : ℂ) * kernelBCChar d 𝔫 ψ r *
            kloostermanSum (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ)
              (realQuadNorm d ν / (r : ℤ) ^ 2) (Ideal.absNorm 𝔫.1 * (a₁ / r)) := by
  by_cases hda₁ : d ∣ a₁
  · exact kernelKloosterman_eq_of_dvd hd8 𝔫 hdN ψ m ha₁ hda₁ ν
  · exact kernelKloosterman_eq_of_not_dvd hd8 𝔫 hdN ψ m ha₁ hda₁ ν


end Lib.HilbertGalois.Rational
