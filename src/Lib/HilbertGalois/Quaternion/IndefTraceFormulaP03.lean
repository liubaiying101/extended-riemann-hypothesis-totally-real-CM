module

public import Lib.HilbertGalois.Quaternion.BergmanPoincareBall
public import Lib.HilbertGalois.Quaternion.GL2RealHypCoords
import Lib.HilbertGalois.Quaternion.ArchimedeanMatching
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP02
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma trace_symMatrix_ram (D : QuatAlg F) (τ : InfinitePlace F)
    (hram : ¬ D.IsSplitAtInfPlace τ) (n : ℕ) (γ : D.Carrierˣ) :
    ‖Matrix.trace (symMatrix n (D.toGL2Complex τ γ).val)‖ ≤
        (n + 1 : ℝ) * (Real.sqrt (realEmb τ (D.nrd γ.val))) ^ n ∧
      (D.trd γ.val = 0 → Odd n → Matrix.trace (symMatrix n (D.toGL2Complex τ γ).val) = 0) := by
  have hd_pos : 0 < realEmb τ (D.nrd γ.val) := nrd_pos_of_ramInfPlace D τ hram γ.ne_zero
  set d := realEmb τ (D.nrd γ.val); set t := realEmb τ (D.trd γ.val); set r := Real.sqrt d
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
  have hEmb (y : F) : τ.embedding y = (realEmb τ y : ℂ) :=
    (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) y).symm
  obtain ⟨htr_M, hdet_M⟩ := toGL2Complex_tr_det D τ γ
  by_cases hc : γ ∈ D.centerUnits
  · obtain ⟨a, rfl⟩ := hc
    have htr_a : D.trd (D.centerUnitsHom a).val = 2 * (a : F) := by
      simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd]
    have hnrd_a : realEmb τ (D.nrd (D.centerUnitsHom a).val) = (realEmb τ (a : F)) ^ 2 := by
      simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
    have hM : (D.toGL2Complex τ (D.centerUnitsHom a)).val =
        (realEmb τ (a : F) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [QuatAlg.toGL2Complex, QuatAlg.centerUnitsHom, quatMap, quatComplexSplit, hEmb]
    have htr_sym : Matrix.trace (symMatrix n (D.toGL2Complex τ (D.centerUnitsHom a)).val) =
        (realEmb τ (a : F) : ℂ) ^ n * (n + 1 : ℂ) := by
      rw [hM, symMatrix_smul_trace', symMatrix_one]
      simp [Matrix.trace_one, Fintype.card_fin]
    refine ⟨?_, fun htr0 _ ↦ ?_⟩
    · rw [htr_sym, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        show ‖(n + 1 : ℂ)‖ = (n + 1 : ℝ) by
          rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)],
        show r = |realEmb τ (a : F)| by simp [r, d, hnrd_a, Real.sqrt_sq_eq_abs]]
      exact le_of_eq (mul_comm _ _)
    · exfalso; rw [htr_a] at htr0; exact a.ne_zero ((mul_eq_zero.mp htr0).resolve_left two_ne_zero)
  · have hx_pos : 0 < realEmb τ (D.nrd (⟨0, γ.val.imI, γ.val.imJ, γ.val.imK⟩ : D.Carrier)) := by
      refine nrd_pos_of_ramInfPlace D τ hram fun h0 ↦ hc ?_
      have hi0 : γ.val.imI = 0 := by simpa using congrArg QuaternionAlgebra.imI h0
      have hj0 : γ.val.imJ = 0 := by simpa using congrArg QuaternionAlgebra.imJ h0
      have hk0 : γ.val.imK = 0 := by simpa using congrArg QuaternionAlgebra.imK h0
      have hre0 : γ.val.re ≠ 0 := fun hr ↦ γ.ne_zero (QuaternionAlgebra.ext hr hi0 hj0 hk0)
      exact ⟨Units.mk0 γ.val.re hre0, Units.ext (QuaternionAlgebra.ext rfl hi0.symm hj0.symm hk0.symm)⟩
    have hlt : t ^ 2 < 4 * d := by
      have h1 : 4 * d - t ^ 2 = 4 * realEmb τ (D.nrd (⟨0, γ.val.imI, γ.val.imJ, γ.val.imK⟩ : D.Carrier)) := by
        simp [t, d, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]; ring
      linarith
    let θ : ℝ := Real.arccos (t / (2 * r))
    have habs : |t / (2 * r)| < 1 := by
      rw [abs_div, abs_of_pos (mul_pos two_pos hr_pos), div_lt_one (mul_pos two_pos hr_pos)]
      exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (by rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith)
        (mul_pos two_pos hr_pos).le)
    have hcos : Real.cos θ = t / (2 * r) := Real.cos_arccos (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le
    have hsin : Real.sin θ ≠ 0 := by
      rw [Real.sin_arccos]
      have hsq : (t / (2 * r)) ^ 2 < 1 := by
        rw [div_pow, div_lt_one (sq_pos_of_pos (mul_pos two_pos hr_pos)), mul_pow, Real.sq_sqrt hd_pos.le]; linarith
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    let α₁ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let α₂ : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    let l₁ : ℂ := (r : ℂ) * α₁; let l₂ : ℂ := (r : ℂ) * α₂
    have hne : l₁ ≠ l₂ := fun heq ↦ by
      have him := congrArg Complex.im (sub_eq_zero.mpr (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') heq))
      rw [show α₁ = Complex.exp ((θ : ℂ) * Complex.I) from by dsimp [α₁]; ring_nf,
        show α₂ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by dsimp [α₂]; push_cast; ring_nf,
        Complex.exp_mul_I, Complex.exp_mul_I] at him
      simp [Complex.sin_neg] at him; exact hsin him
    have hM_tr : Matrix.trace (D.toGL2Complex τ γ).val = l₁ + l₂ := by
      have hsum : α₁ + α₂ = 2 * (Real.cos θ : ℂ) := by
        rw [show α₁ = Complex.exp ((θ : ℂ) * Complex.I) from by dsimp [α₁]; ring_nf,
          show α₂ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by dsimp [α₂]; push_cast; ring_nf,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      rw [htr_M, hEmb, show l₁ + l₂ = (r : ℂ) * (α₁ + α₂) from (mul_add _ _ _).symm, hsum, hcos]
      change (t : ℂ) = _; push_cast; field_simp [hr_pos.ne']
    have hM_det : (D.toGL2Complex τ γ).val.det = l₁ * l₂ := by
      have hmul : α₁ * α₂ = 1 := by
        dsimp [α₁, α₂]; rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring, Complex.exp_zero]
      rw [hdet_M, hEmb, show l₁ * l₂ = (r : ℂ) ^ 2 * (α₁ * α₂) from by dsimp [l₁, l₂]; ring,
        hmul, mul_one, ← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le]
    obtain ⟨P, hP⟩ := exists_conj_diag_fin_two' (D.toGL2Complex τ γ).val l₁ l₂ hne hM_tr hM_det
    have htr_eq : Matrix.trace (symMatrix n (D.toGL2Complex τ γ).val) =
        (r : ℂ) ^ n * ∑ i : Fin (n + 1), α₁ ^ (n - i.1) * α₂ ^ i.1 := by
      rw [← trace_symMatrix_conj n (D.toGL2Complex τ γ).val P, hP,
        show !![l₁, 0; 0, l₂] = (r : ℂ) • !![α₁, 0; 0, α₂] by
          ext i j; fin_cases i <;> fin_cases j <;> simp [l₁, l₂],
        symMatrix_smul_trace', trace_symMatrix_diag']
    have hnorm_α₁ : ‖α₁‖ = 1 := by simp [α₁, mul_comm Complex.I]
    have hnorm_α₂ : ‖α₂‖ = 1 := by
      simpa [α₂, show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring] using
        Complex.norm_exp_ofReal_mul_I (-θ)
    refine ⟨?_, fun htr0 hodd ↦ ?_⟩
    · rw [htr_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le n)
      calc ‖∑ i : Fin (n + 1), α₁ ^ (n - i.1) * α₂ ^ i.1‖
          ≤ ∑ i : Fin (n + 1), ‖α₁ ^ (n - i.1) * α₂ ^ i.1‖ := norm_sum_le _ _
        _ = ∑ _ : Fin (n + 1), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_mul, norm_pow, norm_pow, hnorm_α₁, hnorm_α₂, one_pow, one_pow, one_mul]
        _ = (n + 1 : ℝ) := by simp
    · have htr_C : l₁ + l₂ = 0 := by rw [← hM_tr, htr_M, htr0, map_zero]
      have hα2 : α₂ = -α₁ := by
        have := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne')
          (show (r : ℂ) * (α₁ + α₂) = (r : ℂ) * 0 by rw [mul_add, mul_zero]; exact htr_C)
        exact eq_neg_of_add_eq_zero_right this
      have hsum_neg : ∑ i : Fin (n + 1), α₁ ^ (n - i.1) * α₂ ^ i.1 =
          α₁ ^ n * ∑ i : Fin (n + 1), (-1 : ℂ) ^ i.1 := by
        have hterm (i : Fin (n + 1)) : α₁ ^ (n - i.1) * α₂ ^ i.1 = α₁ ^ n * (-1 : ℂ) ^ i.1 := by
          rw [hα2, neg_pow α₁, mul_left_comm, ← pow_add,
            Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt), mul_comm]
        simp_rw [hterm, ← Finset.mul_sum]
      have hS0 : ∑ i : Fin (n + 1), (-1 : ℂ) ^ i.1 = 0 := by
        set S := ∑ i : Fin (n + 1), (-1 : ℂ) ^ i.1
        have hrev : S = -S := by
          calc S = ∑ i : Fin (n + 1), (-1 : ℂ) ^ (Fin.rev i).1 :=
                (Equiv.sum_comp Fin.revPerm fun i : Fin (n + 1) ↦ (-1 : ℂ) ^ i.1).symm
            _ = ∑ i : Fin (n + 1), -((-1 : ℂ) ^ i.1) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hi : i.1 ≤ n := Nat.le_of_lt_succ i.isLt
                have hadd : (Fin.rev i).1 + i.1 = n := by simp [Fin.rev]; omega
                have hpow : (-1 : ℂ) ^ (Fin.rev i).1 * (-1 : ℂ) ^ i.1 = (-1 : ℂ) ^ n := by
                  rw [← pow_add, hadd]
                rw [hodd.neg_one_pow] at hpow
                rcases eq_or_ne ((-1 : ℂ) ^ i.1) 1 with h1 | h1
                · rw [h1, mul_one] at hpow; rw [h1, hpow]
                · have hm1 : (-1 : ℂ) ^ i.1 = -1 := (neg_one_pow_eq_or ℂ i.1).resolve_left h1
                  rw [hm1, mul_neg_one] at hpow; rw [hm1]; linear_combination -hpow
            _ = -S := by dsimp [S]; rw [Finset.sum_neg_distrib]
        have htwo : (2 : ℂ) * S = 0 := by
          calc (2 : ℂ) * S = S + S := two_mul S
            _ = S + -S := by rw [← hrev]
            _ = 0 := add_neg_cancel S
        exact (mul_eq_zero.mp htwo).resolve_left (two_ne_zero' ℂ)
      rw [htr_eq, hsum_neg, hS0, mul_zero, mul_zero]

lemma indefWeightRep_trace_norm_le (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hcurve : D.IsIndefiniteCurveQuat τ₀) (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (k₀ : ℤ) (hconst : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = k₀)
    (γ : D.plusGroup τ₀) :
    ‖LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.1)‖ *
        (realEmb τ₀ (D.nrd γ.1.val)) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) ≤
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((w.k τ.1 : ℝ) - 1)) *
        (finIdeleNorm (D.adelicNrd (D.diagEmb γ.1))) ^ (-(((k₀ : ℝ) - 2) / 2)) := by
  let I := {τ : InfinitePlace F // τ ≠ τ₀}
  have hnrd_pos (τ : InfinitePlace F) : 0 < realEmb τ (D.nrd γ.1.val) := by
    by_cases hτ : τ = τ₀
    · exact hτ ▸ γ.2
    · exact nrd_pos_of_ramInfPlace D τ (hcurve.2 τ hτ) γ.1.ne_zero
  have hrep := indefWeightRep_trace_eq D τ₀ w γ.1
  have hdet_C (τ : I) : (D.toGL2Complex τ.1 γ.1).det.val = (realEmb τ.1 (D.nrd γ.1.val) : ℂ) := by
    rw [show (D.toGL2Complex τ.1 γ.1).det.val = (D.toGL2Complex τ.1 γ.1).val.det from rfl,
      (toGL2Complex_tr_det D τ.1 γ.1).2]
    exact (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ.1) _).symm
  have hdet_norm (τ : I) : ‖((D.toGL2Complex τ.1 γ.1).det.val) ^ w.detPow τ.1‖ =
      (realEmb τ.1 (D.nrd γ.1.val)) ^ (w.detPow τ.1 : ℝ) := by
    rw [hdet_C τ, norm_zpow, Complex.norm_real, Real.norm_of_nonneg (hnrd_pos τ.1).le, Real.rpow_intCast]
  have hsym_norm (τ : I) : ‖Matrix.trace (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ.1).val)‖ ≤
      ((w.k τ.1 : ℝ) - 1) * (realEmb τ.1 (D.nrd γ.1.val)) ^ (((w.k τ.1 : ℝ) - 2) / 2) := by
    have h1 := (trace_symMatrix_ram D τ.1 (hcurve.2 τ.1 τ.2) (w.k τ.1 - 2) γ.1).1
    have hcast1 : ((w.k τ.1 - 2 : ℕ) : ℝ) + 1 = (w.k τ.1 : ℝ) - 1 := by
      rw [Nat.cast_sub (hw τ.1)]; push_cast; ring
    have hcast2 : (Real.sqrt (realEmb τ.1 (D.nrd γ.1.val))) ^ (w.k τ.1 - 2) =
        (realEmb τ.1 (D.nrd γ.1.val)) ^ (((w.k τ.1 : ℝ) - 2) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hnrd_pos τ.1).le,
        Nat.cast_sub (hw τ.1), Nat.cast_ofNat]
      congr 1; ring
    simpa only [hcast1, hcast2] using h1
  have hrep_bd : ‖LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.1)‖ ≤
      (∏ τ : I, ((w.k τ.1 : ℝ) - 1)) *
        ∏ τ : I, (realEmb τ.1 (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2) := by
    rw [hrep, norm_mul, norm_prod, norm_prod]
    simp_rw [hdet_norm]
    calc (∏ τ : I, (realEmb τ.1 (D.nrd γ.1.val)) ^ (w.detPow τ.1 : ℝ)) *
          ∏ τ : I, ‖Matrix.trace (symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ.1).val)‖
        ≤ (∏ τ : I, (realEmb τ.1 (D.nrd γ.1.val)) ^ (w.detPow τ.1 : ℝ)) *
          ∏ τ : I, (((w.k τ.1 : ℝ) - 1) * (realEmb τ.1 (D.nrd γ.1.val)) ^ (((w.k τ.1 : ℝ) - 2) / 2)) :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              fun τ _ ↦ hsym_norm τ) (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (hnrd_pos _).le _)
      _ = (∏ τ : I, ((w.k τ.1 : ℝ) - 1)) *
          ∏ τ : I, (realEmb τ.1 (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2) := by
            rw [Finset.prod_mul_distrib, mul_left_comm, ← Finset.prod_mul_distrib]
            congr 1; refine Finset.prod_congr rfl fun τ _ ↦ ?_
            rw [← Real.rpow_add (hnrd_pos τ.1)]
            congr 1
            have hc := hconst τ.1
            have hcr : (2 : ℝ) * (w.detPow τ.1 : ℝ) + (w.k τ.1 : ℝ) = (k₀ : ℝ) := by exact_mod_cast hc
            linarith
  have hτ₀_exp : (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) = ((k₀ : ℝ) - 2) / 2 := by
    have hcr : (2 : ℝ) * (w.detPow τ₀ : ℝ) + (w.k τ₀ : ℝ) = (k₀ : ℝ) := by exact_mod_cast hconst τ₀
    linarith
  have hprod_fin : (∏ τ : I, (realEmb τ.1 (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2)) *
      (realEmb τ₀ (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2) =
      (finIdeleNorm (D.adelicNrd (D.diagEmb γ.1))) ^ (-(((k₀ : ℝ) - 2) / 2)) := by
    have hall : (∏ τ : I, (realEmb τ.1 (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2)) *
        (realEmb τ₀ (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2) =
        ∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne (fun τ ↦ (realEmb τ (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2)) τ₀,
        mul_comm]
    rw [hall, ← prod_rpow_eq Finset.univ _ (fun τ _ ↦ (hnrd_pos τ).le)]
    have hpf : finIdeleNorm (D.adelicNrd (D.diagEmb γ.1)) *
        (∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.val)) = 1 := by
      have hnrd0 : D.nrd γ.1.val ≠ 0 := (map_ne_zero_iff _ (realEmb τ₀).injective).mp (hnrd_pos τ₀).ne'
      have hadelic : D.adelicNrd (D.diagEmb γ.1) = New.principalIdele (Units.mk0 (D.nrd γ.1.val) hnrd0) :=
        Units.ext (by change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.1.val) = _; simp [QuatAlg.nrd, quatNrd, quatMap])
      have hpf0 := finIdeleNorm_principal_mul_norm (Units.mk0 (D.nrd γ.1.val) hnrd0)
      simp only [Units.val_mk0] at hpf0
      rwa [← hadelic, ← prod_realEmb_eq_norm', abs_of_pos (Finset.prod_pos fun τ _ ↦ hnrd_pos τ)] at hpf0
    have hinv : ∏ τ : InfinitePlace F, realEmb τ (D.nrd γ.1.val) =
        (finIdeleNorm (D.adelicNrd (D.diagEmb γ.1)))⁻¹ := eq_inv_of_mul_eq_one_right hpf
    rw [hinv, Real.inv_rpow (finIdeleNorm_pos _).le, ← Real.rpow_neg (finIdeleNorm_pos _).le]
  calc ‖LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D.indefWeightRep τ₀ w γ.1)‖ *
        (realEmb τ₀ (D.nrd γ.1.val)) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ))
      ≤ ((∏ τ : I, ((w.k τ.1 : ℝ) - 1)) *
          ∏ τ : I, (realEmb τ.1 (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2)) *
        (realEmb τ₀ (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2) := by
          rw [hτ₀_exp]; exact mul_le_mul_of_nonneg_right hrep_bd (Real.rpow_nonneg (hnrd_pos τ₀).le _)
    _ = (∏ τ : I, ((w.k τ.1 : ℝ) - 1)) *
          ((∏ τ : I, (realEmb τ.1 (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2)) *
            (realEmb τ₀ (D.nrd γ.1.val)) ^ (((k₀ : ℝ) - 2) / 2)) := by ring
    _ = _ := by rw [hprod_fin]

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma continuous_bergmanDiag1D (k : ℕ) (g : GL (Fin 2) ℝ) :
    Continuous (bergmanDiag1D k g) := by
  have hcoe : Continuous fun z : UpperHalfPlane ↦ (z : ℂ) := UpperHalfPlane.continuous_coe
  have hsmul : Continuous fun z : UpperHalfPlane ↦ ((g • z : UpperHalfPlane) : ℂ) :=
    UpperHalfPlane.continuous_coe.comp (continuous_const_smul g)
  have hbf : Continuous fun z : UpperHalfPlane ↦ bergmanFactor1D k z (g • z) :=
    Continuous.zpow₀ ((hcoe.sub (Complex.continuous_conj.comp hsmul)).div_const _) _
      fun z ↦ Or.inl (div_ne_zero (sub_conj_ne_zero z (g • z)) (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have hden : Continuous fun z : UpperHalfPlane ↦
      ((UpperHalfPlane.denom g z) ^ (-(k : ℤ))) :=
    Continuous.zpow₀ ((continuous_const.mul hcoe).add continuous_const) _
      fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero g z)
  have hfac : Continuous fun z : UpperHalfPlane ↦
      conj ((((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g z) ^ (-(k : ℤ))) :=
    Complex.continuous_conj.comp (continuous_const.mul hden)
  exact (hbf.mul hfac).mul ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow k)

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma norm_bergmanDiag1D (k : ℕ) {g : GL (Fin 2) ℝ} (hg : 0 < (g.det : ℝ))
    (z : UpperHalfPlane) :
    ‖bergmanDiag1D k g z‖ =
      ‖bergmanFactor1D k z (g • z)‖ * z.im ^ ((k : ℝ) / 2) * (g • z).im ^ ((k : ℝ) / 2) := by
  have hdet_r : ‖(((g.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)‖ = (g.det : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hg.le _)]
  have hden_ne := UpperHalfPlane.denom_ne_zero g z
  have hden_pow : ‖(UpperHalfPlane.denom g z) ^ (-(k : ℤ))‖ =
      (Complex.normSq (UpperHalfPlane.denom g z)) ^ (-((k : ℝ) / 2)) := by
    rw [norm_zpow, zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _),
      show ‖UpperHalfPlane.denom g z‖ = Real.sqrt (Complex.normSq (UpperHalfPlane.denom g z)) from
        ((Real.sqrt_eq_iff_mul_self_eq (Complex.normSq_nonneg _) (norm_nonneg _)).mpr
          (Complex.normSq_eq_norm_sq _ |>.trans (sq _))).symm,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (Complex.normSq_nonneg _)]
    congr 1; ring
  have him_smul : (g • z).im ^ ((k : ℝ) / 2) =
      (g.det : ℝ) ^ ((k : ℝ) / 2) * z.im ^ ((k : ℝ) / 2) *
        (Complex.normSq (UpperHalfPlane.denom g z)) ^ (-((k : ℝ) / 2)) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg, div_eq_mul_inv,
      Real.mul_rpow (mul_nonneg hg.le z.im_pos.le) (inv_nonneg.mpr (Complex.normSq_nonneg _)),
      Real.mul_rpow hg.le z.im_pos.le,
      Real.inv_rpow (Complex.normSq_nonneg _), ← Real.rpow_neg (Complex.normSq_nonneg _)]
  have hzim : ((z.im : ℝ) ^ k : ℝ) = z.im ^ ((k : ℝ) / 2) * z.im ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_add z.im_pos, add_halves, Real.rpow_natCast]
  rw [bergmanDiag1D, norm_mul, norm_mul, Complex.norm_conj, norm_mul, hdet_r, hden_pow,
    show ‖((z.im : ℝ) ^ k : ℂ)‖ = (z.im : ℝ) ^ k by
      rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg z.im_pos.le _)],
    hzim, him_smul]
  ring

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma norm_bergmanDiag1D_mul (k : ℕ) {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ)) (z : UpperHalfPlane) :
    ‖bergmanDiag1D k (g₁ * g₂) z‖ =
      ‖bergmanFactor1D k (g₁⁻¹ • z) (g₂ • z)‖ *
        (g₁⁻¹ • z).im ^ ((k : ℝ) / 2) * (g₂ • z).im ^ ((k : ℝ) / 2) := by
  have hg12 : 0 < ((g₁ * g₂).det : ℝ) := by simpa using mul_pos hg₁ hg₂
  have hg₁_inv : 0 < (g₁⁻¹.det : ℝ) := by simpa using inv_pos.mpr hg₁
  rw [norm_bergmanDiag1D k hg12 z, mul_smul]
  have hsmul := congrArg norm (bergmanFactor1D_smul k hg₁ (g₁⁻¹ • z) (g₂ • z))
  rw [smul_inv_smul, norm_mul, norm_mul, Complex.norm_conj] at hsmul
  have hden_norm (w : UpperHalfPlane) :
      ‖(((g₁.det : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ) * (UpperHalfPlane.denom g₁ w) ^ (-(k : ℤ))‖ =
        (g₁.det : ℝ) ^ ((k : ℝ) / 2) *
          (Complex.normSq (UpperHalfPlane.denom g₁ w)) ^ (-((k : ℝ) / 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hg₁.le _),
      norm_zpow, zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _),
      show ‖UpperHalfPlane.denom g₁ w‖ = Real.sqrt (Complex.normSq (UpperHalfPlane.denom g₁ w)) from
        ((Real.sqrt_eq_iff_mul_self_eq (Complex.normSq_nonneg _) (norm_nonneg _)).mpr
          (Complex.normSq_eq_norm_sq _ |>.trans (sq _))).symm,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (Complex.normSq_nonneg _)]
    congr 1; ring_nf
  have him_w (w : UpperHalfPlane) : (g₁ • w).im ^ ((k : ℝ) / 2) =
      w.im ^ ((k : ℝ) / 2) * ((g₁.det : ℝ) ^ ((k : ℝ) / 2) *
        (Complex.normSq (UpperHalfPlane.denom g₁ w)) ^ (-((k : ℝ) / 2))) := by
    rw [UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg₁, div_eq_mul_inv,
      Real.mul_rpow (mul_nonneg hg₁.le w.im_pos.le) (inv_nonneg.mpr (Complex.normSq_nonneg _)),
      Real.mul_rpow hg₁.le w.im_pos.le,
      Real.inv_rpow (Complex.normSq_nonneg _), ← Real.rpow_neg (Complex.normSq_nonneg _)]
    ring
  rw [← hsmul, hden_norm (g₁⁻¹ • z), hden_norm (g₂ • z)]
  have heq₁ : ‖bergmanFactor1D k z (g₁ • (g₂ • z))‖ *
      ((g₁.det : ℝ) ^ ((k : ℝ) / 2) * Complex.normSq (UpperHalfPlane.denom g₁ (g₁⁻¹ • z : UpperHalfPlane)) ^ (-((k : ℝ) / 2))) *
      ((g₁.det : ℝ) ^ ((k : ℝ) / 2) * Complex.normSq (UpperHalfPlane.denom g₁ (g₂ • z : UpperHalfPlane)) ^ (-((k : ℝ) / 2))) *
      (g₁⁻¹ • z).im ^ ((k : ℝ) / 2) * (g₂ • z).im ^ ((k : ℝ) / 2) =
      ‖bergmanFactor1D k z (g₁ • (g₂ • z))‖ *
        ((g₁⁻¹ • z).im ^ ((k : ℝ) / 2) * ((g₁.det : ℝ) ^ ((k : ℝ) / 2) *
          Complex.normSq (UpperHalfPlane.denom g₁ (g₁⁻¹ • z : UpperHalfPlane)) ^ (-((k : ℝ) / 2)))) *
        ((g₂ • z).im ^ ((k : ℝ) / 2) * ((g₁.det : ℝ) ^ ((k : ℝ) / 2) *
          Complex.normSq (UpperHalfPlane.denom g₁ (g₂ • z : UpperHalfPlane)) ^ (-((k : ℝ) / 2)))) := by ring
  rw [heq₁, ← him_w (g₁⁻¹ • z), ← him_w (g₂ • z), smul_inv_smul]

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma isCompact_box1D' {a b c : ℝ} (ha : 0 < a) :
    IsCompact {w : UpperHalfPlane | a ≤ w.im ∧ w.im ≤ b ∧ |w.re| ≤ c} := by
  let R : Set ℂ := Complex.equivRealProdCLM.toHomeomorph ⁻¹' (Set.Icc (-c) c ×ˢ Set.Icc a b)
  rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
  have himg : ((↑) : UpperHalfPlane → ℂ) '' {w : UpperHalfPlane | a ≤ w.im ∧ w.im ≤ b ∧ |w.re| ≤ c} = R := by
    ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, R, Set.mem_preimage, Set.mem_prod,
      Set.mem_Icc, ContinuousLinearEquiv.coe_toHomeomorph, Complex.equivRealProdCLM_apply, abs_le]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ⟨⟨hw.2.2.1, hw.2.2.2⟩, hw.1, hw.2.1⟩,
      fun hz ↦ ⟨⟨z, ha.trans_le hz.2.1⟩, ⟨hz.2.1, hz.2.2, hz.1.1, hz.1.2⟩, rfl⟩⟩
  exact himg ▸ Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma hypBall1D_volume_const' :
    ∃ V : ℝ, 0 < V ∧ ∀ z : UpperHalfPlane,
      volume {x : UpperHalfPlane | hypDistSq1D z x < 1} = ENNReal.ofReal V := by
  let B1 : Set UpperHalfPlane := {w | hypDistSq1D UpperHalfPlane.I w < 1}
  have hcont_I : Continuous (hypDistSq1D UpperHalfPlane.I) :=
    ((continuous_const.sub UpperHalfPlane.continuous_coe).norm.pow 2).div
      (continuous_const.mul UpperHalfPlane.continuous_im) fun w ↦ by positivity
  have hB1_open : IsOpen B1 := isOpen_Iio.preimage hcont_I
  have hB1_pos : 0 < volume B1 := by
    rw [UpperHalfPlane.volume_eq_lintegral]
    have himg_open : IsOpen (((↑) : UpperHalfPlane → ℂ) '' B1) :=
      UpperHalfPlane.isOpenEmbedding_coe.isOpenMap B1 hB1_open
    by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
    have hae := (lintegral_eq_zero_iff (by fun_prop)).mp h0
    have hempty : volume (((↑) : UpperHalfPlane → ℂ) '' B1) = 0 := by
      have hfalse : ∀ᵐ z ∂(volume.restrict (((↑) : UpperHalfPlane → ℂ) '' B1)), False := by
        filter_upwards [hae, ae_restrict_mem himg_open.measurableSet] with z hz0 ⟨w, _, hwz⟩
        subst hwz
        exact (ENNReal.coe_pos.mpr (pow_pos (div_pos one_pos (nnNorm_pos.mpr w.im_ne_zero)) 2)).ne' hz0
      rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    have hB1_ne : B1.Nonempty := ⟨UpperHalfPlane.I, by simp [B1, hypDistSq1D]⟩
    exact himg_open.measure_ne_zero volume (hB1_ne.image _) hempty
  have hsub : B1 ⊆ {w : UpperHalfPlane | 1 / 6 ≤ w.im ∧ w.im ≤ 6 ∧ |w.re| ≤ 5} := fun w hw ↦ by
    have hny : ‖(w : ℂ) - Complex.I‖ ^ 2 < 4 * w.im := by
      rw [Set.mem_ofPred_eq, hypDistSq1D, UpperHalfPlane.coe_I, UpperHalfPlane.I_im, mul_one, norm_sub_rev] at hw
      linarith [(div_lt_iff₀ (by positivity : 0 < 4 * w.im)).mp hw]
    have hsq : w.re ^ 2 + (w.im - 1) ^ 2 = ‖(w : ℂ) - Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    have hw_sq : w.re ^ 2 + (w.im - 1) ^ 2 < 4 * w.im := hsq ▸ hny
    refine ⟨by nlinarith [sq_nonneg w.re, sq_nonneg w.im], ?_, ?_⟩
    · have : w.im ^ 2 < 6 * w.im := by nlinarith [sq_nonneg w.re]
      nlinarith [w.im_pos]
    · have : w.re ^ 2 < 25 := by nlinarith [sq_nonneg (w.im - 1), w.im_pos]
      rw [abs_le]; constructor <;> nlinarith
  have hB1_lt : volume B1 < ⊤ := (measure_mono hsub).trans_lt (isCompact_box1D' (by norm_num)).measure_lt_top
  refine ⟨(volume B1).toReal, ENNReal.toReal_pos hB1_pos.ne' hB1_lt.ne, fun z ↦ ?_⟩
  let g : GL (Fin 2) ℝ := z.toSL2R
  have hpre : {x : UpperHalfPlane | hypDistSq1D z x < 1} = (fun x : UpperHalfPlane ↦ g⁻¹ • x) ⁻¹' B1 := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, B1]
    have h1 := hypDistSq1D_smul (g := g⁻¹) (by simp [g]) z x
    have h2 : g⁻¹ • z = UpperHalfPlane.I := by
      rw [inv_smul_eq_iff]; exact (UpperHalfPlane.toSL2R_smul_I z).symm
    rw [← h1, h2]
  rw [hpre, (measurePreserving_smul g⁻¹ volume).measure_preimage hB1_open.measurableSet.nullMeasurableSet,
    ENNReal.ofReal_toReal hB1_lt.ne]

end Lib.HilbertGalois.ITF
