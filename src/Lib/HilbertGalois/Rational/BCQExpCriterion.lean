module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.SaitoShintaniDefs
import Lib.HilbertGalois.Rational.BCCoeffHeckeT
import Lib.HilbertGalois.Rational.BCCoeffHeckeU
import Lib.HilbertGalois.Rational.BCCoeffShift
import Lib.HilbertGalois.Rational.QuadPrimeTrichotomy
import Lib.HilbertGalois.Rational.QuadSplitCount
import Lib.HilbertModularForms.Hecke.QExpCompat
import Mathlib.Tactic.TypeStar

/-!
# `q`-expansion criterion for the Saito–Shintani lift

If `F ∈ S_k(𝔫 d 𝓞_{K_d}, ψ ∘ N)` over `K_d` has DK `q`-expansion coefficients
`C₁ · bcCoeff + C₂ · bcShift` (at the prime `w_d ∋ d`) with `(C₁, C₂) ≠ (0, 0)`, `b(1) ≠ 0`, `ε` a
base-change weight with `ε(ℓ) = 0`, and `b` satisfying the rational `T_q`- and `U_ℓ`-recursions, then
`F ≠ 0`, `T_w F = liftedEigenvalue · F` for all `w ∤ 𝔫 d`, and `U_w F = liftedUValue · F` for all
`w ∣ ℓ`.

Proof idea: `qExp_heckeT` + `bcCoeff_heckeT_rec` / `bcCoeff_mul_ell` give
`qExp (T_w F) = λ · qExp F` (constant terms vanish on cusp forms), and `qExp_injOn` concludes.
`N w = ℓ` for `w ∣ ℓ`: `ℓ` is not inert (`exists_split_primes_realQuadField` gives a prime of norm
`ℓ`, contradicting `quadSplitCount_of_inert`). `F ≠ 0` since `qExp F` has coefficient
`C₁ · b(1)` at `𝔪 = 1` and `C₂ · b(1)` at `𝔪 = w_d` when `C₁ = 0`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace Lib.HilbertGalois.Rational

theorem saitoShintani_conclusion_of_qExp {d ℓ k T : ℕ} [Fact ℓ.Prime] (hℓ_odd : Odd ℓ)
    [NumberField.IsTotallyReal (realQuadField d)] (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (hℓ_dvd : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    (hsplit : IsSplittingPrime (Ideal.absNorm 𝔫.1) ℓ T d)
    {O' : Type*} [CommRing O'] (ι : O' →+* ℂ) (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (a α : HeightOneSpectrum (𝓞 ℚ) → O') (P' : PolarizationData (realQuadField d))
    (ε b : ℕ → ℂ) (C₁ C₂ : ℂ) (wd : HeightOneSpectrum (𝓞 (realQuadField d)))
    (hwd : (d : 𝓞 (realQuadField d)) ∈ wd.asIdeal) (F : AdelicFn (realQuadField d))
    (hε : IsBCChar d 𝔫 ι ψ ε) (hεℓ : ε ℓ = 0) (hb : IsRatHeckeSeq k 𝔫 ι ψ a b)
    (hbU : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal →
      ∀ m : ℕ, b (ℓ * m) = ι (α v) * b m)
    (hb1 : b 1 ≠ 0) (hC : C₁ ≠ 0 ∨ C₂ ≠ 0)
    (hF : F ∈ CuspFormsChar (k : ℤ) (liftLevel d (dLevel d 𝔫))
      ((Units.map ι.toMonoidHom).comp (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ))))
    (hcoeff : ∀ 𝔪 : (Ideal (𝓞 (realQuadField d)))⁰,
      (qExp P' (k : ℤ) F).coeff 𝔪 = C₁ * bcCoeff d k ε b 𝔪 + C₂ * bcShift d k ε b wd 𝔪) :
    F ≠ 0 ∧
      (∀ w : HeightOneSpectrum (𝓞 (realQuadField d)),
        ¬ w.asIdeal ∣ (liftLevel d (dLevel d 𝔫)).1 →
        heckeT (k : ℤ) (liftLevel d (dLevel d 𝔫)) (primeIdeal0 w) F =
          ι (liftedEigenvalue k 𝔫 ψ a d w) • F) ∧
      (∀ w : HeightOneSpectrum (𝓞 (realQuadField d)), (ℓ : 𝓞 (realQuadField d)) ∈ w.asIdeal →
        heckeU (k : ℤ) (liftLevel d (dLevel d 𝔫)) (primeIdeal0 w) F =
          ι (liftedUValue d α w) • F) := by
  classical
  let _ := hℓ_odd
  have hℓ : ℓ.Prime := Fact.out
  have hd : d.Prime := hsplit.1
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
  have hk_toNat : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have hFM_char : F ∈ ModularFormsChar (k : ℤ) (liftLevel d (dLevel d 𝔫))
      ((Units.map ι.toMonoidHom).comp (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ))) :=
    CuspFormsChar_le_ModularFormsChar _ _ _ hF
  have hFC : F ∈ CuspForms (k : ℤ) (K1 (liftLevel d (dLevel d 𝔫))) :=
    CuspFormsChar_le_CuspForms _ _ _ hF
  have hFM : F ∈ ModularForms (k : ℤ) (K1 (liftLevel d (dLevel d 𝔫))) :=
    CuspForms_le_ModularForms _ _ hFC
  have hF_hol : F ∈ holomorphicSubmodule := ModularForms_le_holomorphic _ _ hFM
  have hconst_zero : ∀ cl : NarrowClassGroup (realQuadField d),
      (qExp P' (k : ℤ) F).const cl = 0 :=
    fun cl ↦ const_eq_zero_of_mem_CuspForms P' hFC cl
  have hbc1 : bcCoeff d k ε b 1 = b 1 := by
    rw [bcCoeff]
    have hN1 : Ideal.absNorm ((1 : (Ideal (𝓞 (realQuadField d)))⁰).1) = 1 := by
      rw [Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top]
    rw [hN1, Nat.divisors_one, Finset.filter_eq_self.mpr (fun r hr ↦ by
      obtain rfl := Finset.mem_singleton.mp hr
      simp), Finset.sum_singleton]
    simp [hε.1]
  have hwd_ndvd1 : ¬ wd.asIdeal ∣ (1 : (Ideal (𝓞 (realQuadField d)))⁰).1 := fun h ↦
    wd.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.mpr (Ideal.dvd_iff_le.mp h (by simp)))
  have hwd_lvl : ∀ w : HeightOneSpectrum (𝓞 (realQuadField d)),
      ¬ w.asIdeal ∣ (liftLevel d (dLevel d 𝔫)).1 → w ≠ wd := by
    rintro w hw rfl
    apply hw
    have hle : (dLevel d 𝔫).1 ≤ Ideal.span {(d : 𝓞 ℚ)} := by
      simp only [dLevel, hd.ne_zero, ↓reduceDIte, Submonoid.coe_mul]
      exact Ideal.mul_le_right
    have hmap : Ideal.map (algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)))
        (Ideal.span {(d : 𝓞 ℚ)}) ≤ w.asIdeal := by
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le, Set.singleton_subset_iff]
      change algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)) (d : 𝓞 ℚ) ∈ w.asIdeal
      simpa using hwd
    exact Ideal.dvd_iff_le.mpr ((Ideal.map_mono hle).trans hmap)
  refine ⟨?_, ?_, ?_⟩
  · intro hF0
    have hq0 : ∀ 𝔪, (qExp P' (k : ℤ) F).coeff 𝔪 = 0 := by
      intro 𝔪
      have h0 : qExp P' (k : ℤ) (0 : AdelicFn (realQuadField d)) = 0 :=
        (qExpLinear P' (k : ℤ)).map_zero
      rw [hF0, h0]
      rfl
    by_cases hC₁ : C₁ = 0
    · have hC₂ : C₂ ≠ 0 := hC.resolve_left (not_not.mpr hC₁)
      have hdd : idealDiv (primeIdeal0 wd) (primeIdeal0 wd) = 1 :=
        idealDiv_eq_of_eq_mul (mul_one _).symm
      have hwdwd : wd.asIdeal ∣ (primeIdeal0 wd).1 := dvd_rfl
      have h1 := hcoeff (primeIdeal0 wd)
      simp only [hC₁, zero_mul, zero_add, bcShift, hwdwd, ↓reduceIte, hdd, hbc1, hq0] at h1
      exact mul_ne_zero hC₂ hb1 h1.symm
    · have h1 := hcoeff 1
      simp only [bcShift, hwd_ndvd1, ↓reduceIte, mul_zero, add_zero, hbc1, hq0] at h1
      exact mul_ne_zero hC₁ hb1 h1.symm
  · intro w hw
    have hw' : ¬ w.asIdeal ∣ (liftLevel d 𝔫).1 :=
      fun h ↦ hw (h.trans (liftLevel_dvd_liftLevel_dLevel d 𝔫))
    have hne : w ≠ wd := hwd_lvl w hw
    have hLHS_mem : heckeT (k : ℤ) (liftLevel d (dLevel d 𝔫)) (primeIdeal0 w) F ∈
        ModularForms (k : ℤ) (K1 (liftLevel d (dLevel d 𝔫))) :=
      heckeT_mem_ModularForms hFM
    have hRHS_mem : ι (liftedEigenvalue k 𝔫 ψ a d w) • F ∈
        ModularForms (k : ℤ) (K1 (liftLevel d (dLevel d 𝔫))) :=
      (ModularForms (k : ℤ) (K1 (liftLevel d (dLevel d 𝔫)))).smul_mem _ hFM
    refine qExp_injOn P' (k : ℤ) (liftLevel d (dLevel d 𝔫)) hLHS_mem hRHS_mem ?_
    rw [qExp_heckeT P' hk1 (primeIdeal0_isPrime w) hFM_char]
    have hsmul : qExp P' (k : ℤ) (ι (liftedEigenvalue k 𝔫 ψ a d w) • F) =
        ι (liftedEigenvalue k 𝔫 ψ a d w) • qExp P' (k : ℤ) F :=
      (qExpLinear P' (k : ℤ)).map_smul _ ⟨F, hF_hol⟩
    rw [hsmul]
    refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun cl ↦ ?_)
    · change (qExp P' (k : ℤ) F).coeff (𝔪 * primeIdeal0 w) +
          (if (primeIdeal0 w).1 ∣ 𝔪.1 then
            charOnIdeal ((Units.map ι.toMonoidHom).comp (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ))) (primeIdeal0 w).1 *
              (Ideal.absNorm (primeIdeal0 w).1 : ℂ) ^ ((k : ℤ) - 1).toNat *
              (qExp P' (k : ℤ) F).coeff (idealDiv 𝔪 (primeIdeal0 w))
          else 0) =
        ι (liftedEigenvalue k 𝔫 ψ a d w) * (qExp P' (k : ℤ) F).coeff 𝔪
      rw [primeIdeal0_val, hk_toNat, ← charOnIdeal_map ι (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ)) w.asIdeal,
        charOnIdeal_liftChar_dLevel d 𝔫 ψ w hw,
        hcoeff (𝔪 * primeIdeal0 w), hcoeff (idealDiv 𝔪 (primeIdeal0 w)), hcoeff 𝔪]
      have hrec := bcCoeff_heckeT_rec hd ι ψ a ε b hε hb w hw' 𝔪
      have hrec2 := bcShift_heckeT_rec (wd := wd) hd ι ψ a hε hb hw' hne 𝔪
      split_ifs with hdvd
      · simp only [hdvd, ↓reduceIte] at hrec hrec2
        linear_combination C₁ * hrec + C₂ * hrec2
      · simp only [hdvd, ↓reduceIte] at hrec hrec2
        linear_combination C₁ * hrec + C₂ * hrec2
    · change (qExp P' (k : ℤ) F).const (cl * (NarrowClassGroup.mk0 (primeIdeal0 w))⁻¹) +
          charOnIdeal ((Units.map ι.toMonoidHom).comp (liftChar d (dLevel d 𝔫) (dLevelChar d 𝔫 ψ))) (primeIdeal0 w).1 *
            (Ideal.absNorm (primeIdeal0 w).1 : ℂ) ^ ((k : ℤ) - 1).toNat *
            (qExp P' (k : ℤ) F).const (cl * NarrowClassGroup.mk0 (primeIdeal0 w)) =
        ι (liftedEigenvalue k 𝔫 ψ a d w) * (qExp P' (k : ℤ) F).const cl
      rw [hconst_zero, hconst_zero, hconst_zero]
      ring
  · intro w hwℓ
    let v := New.FinPlace.below ℚ w
    have hℓ_below : (ℓ : 𝓞 ℚ) ∈ v.asIdeal := by
      change algebraMap (𝓞 ℚ) (𝓞 (realQuadField d)) (ℓ : 𝓞 ℚ) ∈ w.asIdeal
      simpa using hwℓ
    have hv_dvd : v.asIdeal ∣ 𝔫.1 := hℓ_dvd v hℓ_below
    have hw_dvd : w.asIdeal ∣ (liftLevel d (dLevel d 𝔫)).1 :=
      (Ideal.dvd_iff_le.mpr (Ideal.map_le_of_le_comap (Ideal.dvd_iff_le.mp hv_dvd))).trans
        (liftLevel_dvd_liftLevel_dLevel d 𝔫)
    have hne : w ≠ wd := by
      rintro rfl
      have hcop : IsCoprime (ℓ : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes hℓ hd).mpr hsplit.2.2.2.2.1.symm)
      obtain ⟨u, v', huv⟩ := hcop
      have h1 : ((u * ℓ + v' * d : ℤ) : 𝓞 (realQuadField d)) ∈ w.asIdeal := by
        push_cast
        exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ (by exact_mod_cast hwℓ))
          (w.asIdeal.mul_mem_left _ (by exact_mod_cast hwd))
      rw [huv, Int.cast_one] at h1
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hwN : Ideal.absNorm w.asIdeal = ℓ := by
      rcases quadPrime_trichotomy hd hℓ w hwℓ with
          ⟨_, _, _, hNw, _⟩ | ⟨hqw, hNw⟩ | ⟨_, hNw⟩
      · exact hNw
      · exfalso
        have hcount0 : quadSplitCount d ℓ = 0 := quadSplitCount_of_inert hℓ hqw hNw
        obtain ⟨𝔭₁, _, _, _, _, h𝔭₁_norm, _⟩ := exists_split_primes_realQuadField hd
          hsplit.2.2.1 hℓ hsplit.2.2.2.2.1.symm (Or.inr hsplit.2.2.2.2.2.1)
        have : Finite {𝔞 : Ideal (𝓞 (realQuadField d)) // Ideal.absNorm 𝔞 = ℓ} :=
          (Ring.HasFiniteQuotients.finite_absNorm_eq ℓ).to_subtype
        have : Nonempty {𝔞 : Ideal (𝓞 (realQuadField d)) // Ideal.absNorm 𝔞 = ℓ} :=
          ⟨⟨𝔭₁.asIdeal, h𝔭₁_norm⟩⟩
        have hpos : 0 < quadSplitCount d ℓ := Nat.card_pos
        omega
      · exact hNw
    have hLHS_mem : heckeU (k : ℤ) (liftLevel d (dLevel d 𝔫)) (primeIdeal0 w) F ∈
        ModularForms (k : ℤ) (K1 (liftLevel d (dLevel d 𝔫))) :=
      heckeU_mem_ModularForms hFM
    have hRHS_mem : ι (liftedUValue d α w) • F ∈
        ModularForms (k : ℤ) (K1 (liftLevel d (dLevel d 𝔫))) :=
      (ModularForms (k : ℤ) (K1 (liftLevel d (dLevel d 𝔫)))).smul_mem _ hFM
    refine qExp_injOn P' (k : ℤ) (liftLevel d (dLevel d 𝔫)) hLHS_mem hRHS_mem ?_
    rw [qExp_heckeU_of_dvd P' (primeIdeal0_isPrime w) hw_dvd hFM]
    have hsmul : qExp P' (k : ℤ) (ι (liftedUValue d α w) • F) =
        ι (liftedUValue d α w) • qExp P' (k : ℤ) F :=
      (qExpLinear P' (k : ℤ)).map_smul _ ⟨F, hF_hol⟩
    rw [hsmul]
    refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun cl ↦ ?_)
    · change (qExp P' (k : ℤ) F).coeff (𝔪 * primeIdeal0 w) =
        ι (liftedUValue d α w) * (qExp P' (k : ℤ) F).coeff 𝔪
      rw [hcoeff (𝔪 * primeIdeal0 w), hcoeff 𝔪, liftedUValue,
        bcCoeff_mul_ell hd hℓ ε b hε.2.1 hεℓ (ι (α v)) (hbU v hℓ_below) w hwℓ hwN 𝔪,
        bcShift_mul_ell hd hℓ hε.2.1 hεℓ (ι (α v)) (hbU v hℓ_below) hwℓ hwN hne 𝔪]
      ring
    · change (qExp P' (k : ℤ) F).const (cl * (NarrowClassGroup.mk0 (primeIdeal0 w))⁻¹) =
        ι (liftedUValue d α w) * (qExp P' (k : ℤ) F).const cl
      rw [hconst_zero, hconst_zero, mul_zero]

end Lib.HilbertGalois.Rational
