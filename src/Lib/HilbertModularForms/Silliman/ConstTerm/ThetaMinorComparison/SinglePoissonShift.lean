module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.FractionalIdeal.Norm
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonAux
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoisson
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Nagata
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoisson

/-!
# Linearly Shifted Degree-1 Hermite Poisson Summation Proof

Proves `fractionalIdeal_hermite1_poisson_shift` (`n = 1`, with linear twist `exp(2πi Tr(z β))`).
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.Rationality
open scoped nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ShiftedPoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Linearly shifted degree-1 Hermite-Gaussian Poisson summation** (`n = 1`) on any invertible
fractional ideal `J`:
`∑_{z ∈ J} (z + a)_{w₀} exp(πi ∑_w (e_w (z+a)_w² ζ_w + 2 z_w β_w))`
`= (N(J) √|disc F|)⁻¹ * (∏_w (-i e_w ζ_w)^{-1/2}) * (e_{w₀} ζ_{w₀})⁻¹ *`
`  ∑_{η ∈ J^*} (η - β)_{w₀} exp(πi ∑_w ((η - β)_w² / e_w * (-1 / ζ_w) + 2 (η - β)_w a_w))`. -/
theorem fractionalIdeal_hermite1_poisson_shift (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e)
    (ζ : HilbertHalfSpace F) (a β : F) (w₀ : InfinitePlace F) :
    (∑' z : (J : Submodule (𝓞 F) F), (realEmb w₀ ((z : F) + a) : ℂ) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w e : ℂ) * (realEmb w ((z : F) + a) : ℂ) ^ 2 * (ζ w : ℂ) +
          2 * (realEmb w (z : F) : ℂ) * (realEmb w β : ℂ)))) =
      ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) *
          Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
        (∏ w : InfinitePlace F, (-Complex.I * (realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        ((realEmb w₀ e : ℂ) * (ζ w₀ : ℂ))⁻¹ *
        ∑' η : (dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          (realEmb w₀ ((η : F) - β) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w ((η : F) - β) : ℂ) ^ 2 / (realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
              2 * (realEmb w ((η : F) - β) : ℂ) * (realEmb w a : ℂ))) := by
  classical
  let g := Module.finrank ℚ F
  let Jd : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 (dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F))
    (dual_ne_zero ℤ ℚ J.ne_zero)
  obtain ⟨M, hM, hMβ⟩ : ∃ M : ℕ, 0 < M ∧ (M : F) * β ∈ (Jd : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨d, hd, hdi⟩ := (Jd⁻¹ : FractionalIdeal (𝓞 F)⁰ F).isFractional
    obtain ⟨r_β, n₀, hn₀, hβ_eq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) β
    have hn₀F : algebraMap (𝓞 F) F n₀ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (nonZeroDivisors.ne_zero hn₀)
    let a : 𝓞 F := d * n₀
    have ha0 : a ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hd) (nonZeroDivisors.ne_zero hn₀)
    have hI0 : Ideal.span ({a} : Set (𝓞 F)) ≠ ⊥ := by simp [ha0]
    have hMpos : 0 < Ideal.absNorm (Ideal.span ({a} : Set (𝓞 F))) :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span ({a} : Set (𝓞 F))))
    refine ⟨Ideal.absNorm (Ideal.span ({a} : Set (𝓞 F))), hMpos, ?_⟩
    have haβ : algebraMap (𝓞 F) F a * β ∈ (Jd : FractionalIdeal (𝓞 F)⁰ F) := by
      have hd_mem : algebraMap (𝓞 F) F d ∈ (Jd : FractionalIdeal (𝓞 F)⁰ F) := by
        have hle : spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F d) * (Jd⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
          intro x hx; obtain ⟨y, hy, rfl⟩ := mem_singleton_mul.mp hx
          obtain ⟨r, hr⟩ := hdi y hy
          exact (mem_one_iff (𝓞 F)⁰).mpr ⟨r, by simpa [Algebra.smul_def] using hr⟩
        have hmul := mul_le_mul_of_nonneg_right hle (FractionalIdeal.zero_le (Jd : FractionalIdeal (𝓞 F)⁰ F))
        rw [mul_assoc, inv_mul_cancel₀ Jd.ne_zero, mul_one, one_mul] at hmul
        exact spanSingleton_le_iff_mem.mp hmul
      rw [show algebraMap (𝓞 F) F a * β = algebraMap (𝓞 F) F r_β * algebraMap (𝓞 F) F d by
        rw [show a = d * n₀ from rfl, map_mul, ← hβ_eq, mul_assoc, mul_div_cancel₀ _ hn₀F, mul_comm]]
      simpa [Algebra.smul_def] using (Jd : Submodule (𝓞 F) F).smul_mem r_β hd_mem
    have hcF : (Ideal.absNorm (Ideal.span ({a} : Set (𝓞 F))) : F) =
        algebraMap (𝓞 F) F c * algebraMap (𝓞 F) F a := by
      have := congrArg (algebraMap (𝓞 F) F) hc
      rw [map_natCast, map_mul, mul_comm] at this; exact this
    rw [hcF, mul_assoc]
    simpa [Algebra.smul_def] using (Jd : Submodule (𝓞 F) F).smul_mem c haβ
  have hMF : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let uM : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 (spanSingleton (𝓞 F)⁰ (M : F))
    (spanSingleton_ne_zero_iff.mpr hMF)
  let J₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ := uM * J
  have hJ₀_le : (J₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ J := by
    change spanSingleton (𝓞 F)⁰ (M : F) * (J : FractionalIdeal (𝓞 F)⁰ F) ≤ J
    calc spanSingleton (𝓞 F)⁰ (M : F) * (J : FractionalIdeal (𝓞 F)⁰ F)
        ≤ 1 * (J : FractionalIdeal (𝓞 F)⁰ F) :=
          mul_le_mul_of_nonneg_right
            (spanSingleton_le_iff_mem.mpr ((mem_one_iff (𝓞 F)⁰).mpr ⟨(M : 𝓞 F), map_natCast _ M⟩))
            (FractionalIdeal.zero_le _)
      _ = J := one_mul _
  have hJ₀_dual : dual ℤ ℚ (J₀ : FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ (M : F)⁻¹ * (Jd : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [dual_mul_eq_inv_mul_dual J₀, show (J₀ : FractionalIdeal (𝓞 F)⁰ F) =
        spanSingleton (𝓞 F)⁰ (M : F) * (J : FractionalIdeal (𝓞 F)⁰ F) from rfl,
      mul_inv, spanSingleton_inv, mul_assoc, ← dual_mul_eq_inv_mul_dual J]; rfl
  have hβ_J₀d : β ∈ dual ℤ ℚ (J₀ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hJ₀_dual]; exact mem_singleton_mul.mpr ⟨(M : F) * β, hMβ, by field_simp [hMF]⟩
  let K : AddSubgroup (J : Submodule (𝓞 F) F) :=
    (J₀ : Submodule (𝓞 F) F).toAddSubgroup.comap (J : Submodule (𝓞 F) F).toAddSubgroup.subtype
  obtain ⟨hQ_fin, hQ_card⟩ := card_quot_nat_mul_fracIdeal J hM
  let _ : Fintype ((J : Submodule (𝓞 F) F) ⧸ K) := @Fintype.ofFinite _ hQ_fin
  have hcard_Q : Fintype.card ((J : Submodule (𝓞 F) F) ⧸ K) = M ^ g := by
    rw [← Nat.card_eq_fintype_card]; exact hQ_card
  let eqvK : K ≃ (J₀ : Submodule (𝓞 F) F) :=
    { toFun := fun x ↦ ⟨(x.1 : F), x.2⟩
      invFun := fun z ↦ ⟨⟨(z : F), hJ₀_le z.2⟩, z.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eqvC : (((J : Submodule (𝓞 F) F) ⧸ K) × K) ≃ (J : Submodule (𝓞 F) F) :=
    Equiv.ofBijective (fun p ↦ p.1.out + p.2.1)
      ⟨fun ⟨q₁, k₁⟩ ⟨q₂, k₂⟩ h ↦ by
        have hq : q₁ = q₂ := by
          rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
          change QuotientAddGroup.mk q₁.out = QuotientAddGroup.mk q₂.out
          rw [QuotientAddGroup.eq]
          have : -q₁.out + q₂.out = k₁.1 - k₂.1 := by
            apply Subtype.ext
            have hv : (q₁.out : F) + (k₁.1 : F) = (q₂.out : F) + (k₂.1 : F) := congrArg Subtype.val h
            change -(q₁.out : F) + (q₂.out : F) = (k₁.1 : F) - (k₂.1 : F); linear_combination -hv
          rw [this]; exact K.sub_mem k₁.2 k₂.2
        subst hq; exact Prod.ext rfl (Subtype.ext (add_left_cancel h)),
       fun z ↦ ⟨⟨QuotientAddGroup.mk z, ⟨z - (QuotientAddGroup.mk z : _ ⧸ K).out, by
         have hq := (QuotientAddGroup.eq (s := K)).mp
           (Quotient.out_eq (QuotientAddGroup.mk z : _ ⧸ K))
         rwa [show z - (QuotientAddGroup.mk z : _ ⧸ K).out =
           -(QuotientAddGroup.mk z : _ ⧸ K).out + z by rw [sub_eq_neg_add]]⟩⟩,
        add_sub_cancel _ _⟩⟩
  let fL (z : (J : Submodule (𝓞 F) F)) : ℂ :=
    (realEmb w₀ ((z : F) + a) : ℂ) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w e : ℂ) * (realEmb w ((z : F) + a) : ℂ) ^ 2 * (ζ w : ℂ) +
          2 * (realEmb w (z : F) : ℂ) * (realEmb w β : ℂ)))
  have hα_im (w : InfinitePlace F) : 0 < ((realEmb w e : ℂ) * (ζ w : ℂ)).im := by
    rw [Complex.im_ofReal_mul]
    exact mul_pos (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w)) (ζ w).im_pos
  have hfL_summ : Summable fL := by
    refine Summable.of_norm ?_
    refine (summable_hermite1_shift_norm J hα_im (fun w ↦ realEmb w a) (fun w ↦ realEmb w β) w₀).congr fun z ↦ ?_
    dsimp only [fL]; congr 1
    exact congrArg₂ (· * ·) (by rw [map_add])
      (congrArg Complex.exp (congrArg (Real.pi * Complex.I * ·)
        (Finset.sum_congr rfl fun w _ ↦ by rw [map_add]; ring)))
  let pref_prod : ℂ :=
    (∏ w : InfinitePlace F, (-Complex.I * (realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
      ((realEmb w₀ e : ℂ) * (ζ w₀ : ℂ))⁻¹
  let cJ₀ : ℂ := ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) *
    Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹
  let cJ : ℂ := ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) *
    Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹
  let J₀d : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 (dual ℤ ℚ (J₀ : FractionalIdeal (𝓞 F)⁰ F))
    (dual_ne_zero ℤ ℚ J₀.ne_zero)
  let baseR (ξ : (J₀d : Submodule (𝓞 F) F)) : ℂ :=
    (realEmb w₀ (ξ : F) : ℂ) *
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w (ξ : F) : ℂ) ^ 2 / (realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
          2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ)))
  let χ (ξ : (J₀d : Submodule (𝓞 F) F)) (q : (J : Submodule (𝓞 F) F) ⧸ K) : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I *
      ∑ w : InfinitePlace F, (realEmb w ((q.out : F) * ((ξ : F) + β)) : ℂ))
  have hαd_im (w : InfinitePlace F) : 0 < ((-1 / (ζ w : ℂ)) / (realEmb w e : ℂ)).im := by
    rw [Complex.div_ofReal_im]
    refine div_pos ?_ (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
    simp only [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_neg]
    exact div_pos (ζ w).im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero (ζ w)))
  have hbaseR_summ (q : (J : Submodule (𝓞 F) F) ⧸ K) :
      Summable (fun ξ : (J₀d : Submodule (𝓞 F) F) ↦ χ ξ q * baseR ξ) := by
    refine Summable.of_norm ?_
    have hbd := summable_hermite1_shift_norm J₀d hαd_im (fun _ ↦ 0)
      (fun w ↦ realEmb w a) w₀
    refine hbd.congr fun ξ ↦ ?_
    have hχ_norm : ‖χ ξ q‖ = 1 := by
      dsimp only [χ]; rw [Complex.norm_exp, ← Complex.ofReal_sum,
        show (2 : ℂ) * Real.pi * Complex.I * ((∑ w, realEmb w ((q.out : F) * ((ξ : F) + β)) : ℝ) : ℂ) =
          ((2 * Real.pi * ∑ w, realEmb w ((q.out : F) * ((ξ : F) + β)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, Real.exp_zero]
    symm; rw [norm_mul, hχ_norm, one_mul]; dsimp only [baseR]; congr 1
    refine congrArg₂ (· * ·) (by simp) (congrArg Complex.exp (congrArg (Real.pi * Complex.I * ·)
      (Finset.sum_congr rfl fun w _ ↦ by simp; ring)))
  have hcoset_pois (q : (J : Submodule (𝓞 F) F) ⧸ K) :
      (∑' k : K, fL (eqvC (q, k))) =
        cJ₀ * pref_prod * ∑' ξ : (J₀d : Submodule (𝓞 F) F), χ ξ q * baseR ξ := by
    let ph_q : ℂ := Complex.exp (2 * Real.pi * Complex.I *
      ∑ w : InfinitePlace F, (realEmb w ((q.out : F) * β) : ℂ))
    have hterm (k : K) : fL (eqvC (q, k)) = ph_q *
        ((realEmb w₀ (((eqvK k : (J₀ : Submodule (𝓞 F) F)) : F) + ((q.out : F) + a)) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((1 : ℝ) * realEmb w e : ℂ) *
              (realEmb w (((eqvK k : (J₀ : Submodule (𝓞 F) F)) : F) + ((q.out : F) + a)) : ℂ) ^ 2 *
              (ζ w : ℂ))) := by
      have hzβ : Complex.exp (2 * Real.pi * Complex.I *
          ∑ w : InfinitePlace F, (realEmb w ((k.1 : F) * β) : ℂ)) = 1 := by
        rw [exp_two_pi_I_trace_eq_one_iff]
        obtain ⟨y, hy, hky⟩ := mem_singleton_mul.mp (show (k.1 : F) ∈ (J₀ : FractionalIdeal (𝓞 F)⁰ F) from k.2)
        obtain ⟨m, hm⟩ := (mem_dual (A := ℤ) (K := ℚ) J.ne_zero).mp hMβ y hy
        rw [Algebra.traceForm_apply] at hm
        refine ⟨m, ?_⟩
        rw [hky, show (M : F) * y * β = (M : F) * β * y by ring, hm.symm]; rfl
      have hz_eq : ((eqvC (q, k) : (J : Submodule (𝓞 F) F)) : F) + a =
          ((eqvK k : (J₀ : Submodule (𝓞 F) F)) : F) + ((q.out : F) + a) := by
        change (q.out : F) + (k.1 : F) + a = (k.1 : F) + ((q.out : F) + a); ring
      dsimp only [fL, ph_q]
      rw [mul_left_comm, ← hz_eq, ← Complex.exp_add]
      congr 1
      calc Complex.exp (Real.pi * Complex.I * ∑ w,
            ((realEmb w e : ℂ) * (realEmb w ((eqvC (q, k) : F) + a) : ℂ) ^ 2 * (ζ w : ℂ) +
              2 * (realEmb w (eqvC (q, k) : F) : ℂ) * (realEmb w β : ℂ)))
          = Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w ((k.1 : F) * β) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w ((q.out : F) * β) : ℂ) +
                Real.pi * Complex.I * ∑ w, ((1 : ℝ) * realEmb w e : ℂ) *
                  (realEmb w ((eqvC (q, k) : F) + a) : ℂ) ^ 2 * (ζ w : ℂ)) := by
            rw [← Complex.exp_add]; congr 1
            simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [show (eqvC (q, k) : F) = (q.out : F) + (k.1 : F) from rfl]
            simp only [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul,
              Complex.ofReal_one, one_mul]; ring
        _ = _ := by rw [hzβ, one_mul]
    rw [tsum_congr hterm, tsum_mul_left]
    have hp := fractionalIdeal_hermite1_poisson J₀ he (n := 1) one_ne_zero ζ ((q.out : F) + a) w₀
    rw [← eqvK.tsum_eq] at hp
    simp only [Nat.cast_one, one_mul, Complex.ofReal_one] at hp ⊢
    change ph_q * (∑' k : K, _) = cJ₀ * pref_prod * _
    rw [hp]
    have hmul_p : ph_q * (cJ₀ * (∏ w : InfinitePlace F,
          (-Complex.I * (realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        ((realEmb w₀ e : ℂ) * (ζ w₀ : ℂ))⁻¹ *
        ∑' ξ : (J₀d : Submodule (𝓞 F) F), (realEmb w₀ (ξ : F) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (ξ : F) : ℂ) ^ 2 / (realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
              2 * (realEmb w (ξ : F) : ℂ) * (realEmb w ((q.out : F) + a) : ℂ)))) =
        cJ₀ * pref_prod * (ph_q * ∑' ξ : (J₀d : Submodule (𝓞 F) F), (realEmb w₀ (ξ : F) : ℂ) *
          Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((realEmb w (ξ : F) : ℂ) ^ 2 / (realEmb w e : ℂ) * (-1 / (ζ w : ℂ)) +
              2 * (realEmb w (ξ : F) : ℂ) * (realEmb w ((q.out : F) + a) : ℂ)))) := by
      dsimp only [pref_prod]; ring
    refine hmul_p.trans (congrArg (cJ₀ * pref_prod * ·) ?_)
    rw [← tsum_mul_left]; refine tsum_congr fun ξ ↦ ?_
    dsimp only [ph_q, χ, baseR]
    rw [mul_left_comm, mul_left_comm (Complex.exp _), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hstep1 : (∑' z, fL z) =
      cJ₀ * pref_prod * ∑' ξ : (J₀d : Submodule (𝓞 F) F), (∑ q, χ ξ q) * baseR ξ := by
    have hcomp_s : Summable (fun p : ((J : Submodule (𝓞 F) F) ⧸ K) × K ↦ fL (eqvC p)) :=
      hfL_summ.comp_injective eqvC.injective
    rw [← eqvC.tsum_eq,
      hcomp_s.tsum_prod' fun q ↦ hcomp_s.comp_injective (Prod.mk_right_injective q),
      tsum_fintype]
    have hsum_eq : ∑ q, ∑' k : K, fL (eqvC (q, k)) =
        cJ₀ * pref_prod * ∑ q, ∑' ξ : (J₀d : Submodule (𝓞 F) F), χ ξ q * baseR ξ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ hcoset_pois q
    rw [hsum_eq, ← Summable.tsum_finsetSum fun q _ ↦ hbaseR_summ q]
    congr 1; exact tsum_congr fun ξ ↦ (Finset.sum_mul _ _ _).symm
  have hχ_well (ξ : (J₀d : Submodule (𝓞 F) F)) (y₁ y₂ : (J : Submodule (𝓞 F) F))
      (hy : y₁ - y₂ ∈ K) :
      Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w ((y₁ : F) * ((ξ : F) + β)) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w ((y₂ : F) * ((ξ : F) + β)) : ℂ)) := by
    have hd : Complex.exp (2 * Real.pi * Complex.I *
        ∑ w, (realEmb w (((y₁ - y₂ : (J : Submodule (𝓞 F) F)) : F) * ((ξ : F) + β)) : ℂ)) = 1 := by
      rw [exp_two_pi_I_trace_eq_one_iff]
      have hξβ : (ξ : F) + β ∈ dual ℤ ℚ (J₀ : FractionalIdeal (𝓞 F)⁰ F) :=
        (dual ℤ ℚ (J₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ξ.2 hβ_J₀d
      obtain ⟨m, hm⟩ := (mem_dual (A := ℤ) (K := ℚ) J₀.ne_zero).mp hξβ _ hy
      rw [Algebra.traceForm_apply, mul_comm] at hm
      exact ⟨m, hm.symm⟩
    calc _ = Complex.exp (2 * Real.pi * Complex.I *
              ∑ w, (realEmb w (((y₁ - y₂ : (J : Submodule (𝓞 F) F)) : F) * ((ξ : F) + β)) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ∑ w, (realEmb w ((y₂ : F) * ((ξ : F) + β)) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [show ((y₁ - y₂ : (J : Submodule (𝓞 F) F)) : F) = (y₁ : F) - (y₂ : F) from rfl]
          simp only [map_sub, map_mul, map_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add]
          ring
      _ = _ := by rw [hd, one_mul]
  have horth (ξ : (J₀d : Submodule (𝓞 F) F)) :
      ∑ q : (J : Submodule (𝓞 F) F) ⧸ K, χ ξ q =
        if (ξ : F) + β ∈ (Jd : FractionalIdeal (𝓞 F)⁰ F) then ((M ^ g : ℕ) : ℂ) else 0 := by
    split_ifs with hmem
    · have h1 (q : (J : Submodule (𝓞 F) F) ⧸ K) : χ ξ q = 1 := by
        dsimp only [χ]; rw [exp_two_pi_I_trace_eq_one_iff]
        obtain ⟨m, hm⟩ := (mem_dual (A := ℤ) (K := ℚ) J.ne_zero).mp hmem (q.out : F) q.out.2
        rw [Algebra.traceForm_apply, mul_comm] at hm
        exact ⟨m, hm.symm⟩
      simp [h1, hcard_Q]
    · have hex : ∃ y : (J : Submodule (𝓞 F) F),
          ∀ m : ℤ, Algebra.trace ℚ F ((y : F) * ((ξ : F) + β)) ≠ m := by
        by_contra hall; push Not at hall; apply hmem
        exact (mem_dual (A := ℤ) (K := ℚ) J.ne_zero).mpr fun y hy ↦ by
          obtain ⟨m, hm⟩ := hall ⟨y, hy⟩
          exact ⟨m, by rw [Algebra.traceForm_apply, mul_comm]; exact hm.symm⟩
      obtain ⟨y, hy⟩ := hex
      let q₀ : (J : Submodule (𝓞 F) F) ⧸ K := QuotientAddGroup.mk y
      have hχ_ne : χ ξ q₀ ≠ 1 := by
        have hq₀ : χ ξ q₀ = Complex.exp (2 * Real.pi * Complex.I *
            ∑ w, (realEmb w ((y : F) * ((ξ : F) + β)) : ℂ)) :=
          hχ_well ξ q₀.out y (by
            have := (QuotientAddGroup.eq (s := K)).mp (Quotient.out_eq q₀)
            rwa [show q₀.out - y = -(-q₀.out + y) by abel, neg_mem_iff])
        rw [hq₀, ne_eq, exp_two_pi_I_trace_eq_one_iff]; rintro ⟨m, hm⟩; exact hy m hm
      have hmul_sum : χ ξ q₀ * ∑ q, χ ξ q = ∑ q, χ ξ q := by
        rw [Finset.mul_sum]
        conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft q₀)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hadd : χ ξ (q₀ + q) = Complex.exp (2 * Real.pi * Complex.I *
            ∑ w, (realEmb w (((q₀.out + q.out : (J : Submodule (𝓞 F) F)) : F) * ((ξ : F) + β)) : ℂ)) :=
          hχ_well ξ (q₀ + q).out (q₀.out + q.out) (by
            have hmk : (QuotientAddGroup.mk (q₀ + q).out : _ ⧸ K) =
                QuotientAddGroup.mk (q₀.out + q.out) := by
              rw [QuotientAddGroup.mk_add]
              exact (Quotient.out_eq (q₀ + q)).trans
                (congrArg₂ (· + ·) (Quotient.out_eq q₀).symm (Quotient.out_eq q).symm)
            have := (QuotientAddGroup.eq (s := K)).mp hmk
            rwa [show (q₀ + q).out - (q₀.out + q.out) = -(-(q₀ + q).out + (q₀.out + q.out)) by abel,
              neg_mem_iff])
        change χ ξ q₀ * χ ξ q = χ ξ (q₀ + q)
        rw [hadd]; dsimp only [χ]; rw [← Complex.exp_add]; congr 1
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [show ((q₀.out + q.out : (J : Submodule (𝓞 F) F)) : F) = (q₀.out : F) + (q.out : F) from rfl]
        simp only [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
      exact (mul_eq_zero.mp (show (χ ξ q₀ - 1) * ∑ q, χ ξ q = 0 by linear_combination hmul_sum)).resolve_left
        (sub_ne_zero.mpr hχ_ne)
  let emb (η : ↥(Jd : Submodule (𝓞 F) F)) : ↥(J₀d : Submodule (𝓞 F) F) :=
    ⟨(η : F) - β, (J₀d : Submodule (𝓞 F) F).sub_mem
      (by
        change (η : F) ∈ (J₀d : FractionalIdeal (𝓞 F)⁰ F)
        rw [show (J₀d : FractionalIdeal (𝓞 F)⁰ F) = _ from hJ₀_dual]
        exact mem_singleton_mul.mpr ⟨(M : F) * (η : F),
          by simpa [Algebra.smul_def] using (Jd : Submodule (𝓞 F) F).smul_mem (M : 𝓞 F) η.2,
          by field_simp [hMF]⟩) hβ_J₀d⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (sub_left_injective (congrArg Subtype.val h))
  have htsum_sub : (∑' ξ : (J₀d : Submodule (𝓞 F) F), (∑ q, χ ξ q) * baseR ξ) =
      ((M ^ g : ℕ) : ℂ) * ∑' η : (Jd : Submodule (𝓞 F) F), baseR (emb η) := by
    rw [← tsum_mul_left, ← Function.Injective.tsum_eq hemb_inj]
    · refine tsum_congr fun η ↦ ?_
      simp [horth (emb η), emb]
    · intro ξ hξ
      by_cases hm : (ξ : F) + β ∈ (Jd : FractionalIdeal (𝓞 F)⁰ F)
      · exact ⟨⟨(ξ : F) + β, hm⟩, Subtype.ext (by simp [emb])⟩
      · exfalso; exact hξ (by simp [horth ξ, hm])
  have hc_cancel : cJ₀ * ((M ^ g : ℕ) : ℂ) = cJ := by
    have hnorm : FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) =
        ((M ^ g : ℕ) : ℚ) * FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) := by
      change FractionalIdeal.absNorm (spanSingleton (𝓞 F)⁰ (M : F) * (J : FractionalIdeal (𝓞 F)⁰ F)) = _
      rw [map_mul, absNorm_spanSingleton_eq, Algebra.norm_natCast]
      have hpos : (0 : ℚ) ≤ ((M : ℚ) ^ g) := by positivity
      rw [abs_of_nonneg hpos]; push_cast; rfl
    have hMg_ne : ((M : ℂ) ^ g) ≠ 0 := pow_ne_zero g (Nat.cast_ne_zero.mpr hM.ne')
    have hNJ_ne : ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≠ 0 := by
      exact_mod_cast FractionalIdeal.absNorm_eq_zero_iff.not.mpr J.ne_zero
    have hdisc_ne : Real.sqrt |(NumberField.discr F : ℝ)| ≠ 0 :=
      (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'
    dsimp only [cJ₀, cJ]
    rw [hnorm]; push_cast
    have hNJc : (((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hNJ_ne
    have hdc : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdisc_ne
    field_simp [hMg_ne, hNJc, hdc]
  let S : ℂ := ∑' η : (Jd : Submodule (𝓞 F) F), baseR (emb η)
  change (∑' z, fL z) = _
  rw [hstep1, htsum_sub, show cJ₀ * pref_prod * (((M ^ g : ℕ) : ℂ) * S) =
      (cJ₀ * ((M ^ g : ℕ) : ℂ)) * pref_prod * S by ring, hc_cancel]
  dsimp only [S, pref_prod, baseR, emb, cJ]; rw [← mul_assoc]; rfl

end ShiftedPoisson

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
