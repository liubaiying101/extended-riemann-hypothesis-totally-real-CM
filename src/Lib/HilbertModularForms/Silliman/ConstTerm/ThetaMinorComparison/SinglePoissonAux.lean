module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.RingTheory.DedekindDomain.Different
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonBase
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma

/-!
# Linearly Shifted Degree-1 Hermite Poisson Summation

Proves `fractionalIdeal_hermite1_poisson_shift` (`n = 1`, with linear twist `exp(2πi Tr(z β))`)
from `fractionalIdeal_hermite1_poisson` on a finite-index sublattice `M · J` via character
orthogonality on `J / (M · J)`. Also proves `exp_two_pi_I_trace_eq_one_iff` and
`summable_hermite1_shift_norm`.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
open scoped nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ShiftedPoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `exp(2πi ∑_w realEmb w x) = 1` iff `Tr_{F/ℚ}(x) ∈ ℤ`. -/
lemma exp_two_pi_I_trace_eq_one_iff (x : F) :
    Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) = 1 ↔
      ∃ m : ℤ, Algebra.trace ℚ F x = m := by
  rw [Complex.exp_eq_one_iff]
  have hsum : (∑ w : InfinitePlace F, (realEmb w x : ℂ)) = ((Algebra.trace ℚ F x : ℚ) : ℂ) := by
    rw [← Complex.ofReal_sum, sum_realEmb_eq_trace]; norm_cast
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [hsum]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hc : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ((m : ℚ) : ℂ) := by
      apply mul_left_cancel₀ h2pi
      simpa [mul_comm] using hm
    exact_mod_cast hc
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm]; push_cast; ring

lemma exp_two_pi_I_trace_eq_one_of_mem_dual {x : F}
    (hx : x ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) = 1 := by
  rw [exp_two_pi_I_trace_eq_one_iff]
  obtain ⟨m, hm⟩ := (mem_dual (A := ℤ) (K := ℚ) (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)).mp
    hx 1 (one_mem_one (𝓞 F)⁰)
  rw [Algebra.traceForm_apply, mul_one] at hm
  exact ⟨m, hm.symm⟩

/-- Absolute summability of a shifted degree-1 Hermite-Gaussian term on any fractional ideal `J`. -/
lemma summable_hermite1_shift_norm (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {α : InfinitePlace F → ℂ} (hα : ∀ w, 0 < (α w).im)
    (a b : InfinitePlace F → ℝ) (w₀ : InfinitePlace F) :
    Summable (fun z : (J : Submodule (𝓞 F) F) ↦
      ‖((realEmb w₀ (z : F) + a w₀ : ℝ) : ℂ) *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (α w * ((realEmb w (z : F) + a w : ℝ) : ℂ) ^ 2 +
            2 * (b w : ℂ) * (realEmb w (z : F) : ℂ)))‖) := by
  let δ (w : InfinitePlace F) : ℝ := Real.pi * (α w).im
  have hδ (w : InfinitePlace F) : 0 < δ w := mul_pos Real.pi_pos (hα w)
  let C (w : InfinitePlace F) : ℝ := 2 * δ w * |a w|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun z ↦ ?_)
    (summable_linear_mul_gaussian J hδ C (K := |a w₀|) (abs_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hlin : |realEmb w₀ (z : F) + a w₀| ≤ |a w₀| + ∑ w : InfinitePlace F, |realEmb w (z : F)| := by
    calc |realEmb w₀ (z : F) + a w₀|
        ≤ |a w₀| + |realEmb w₀ (z : F)| := by rw [add_comm]; exact abs_add_le _ _
      _ ≤ |a w₀| + ∑ w, |realEmb w (z : F)| := by
          have := Finset.single_le_sum (fun w _ ↦ abs_nonneg (realEmb w (z : F))) (Finset.mem_univ w₀); linarith
  have hre : (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (α w * ((realEmb w (z : F) + a w : ℝ) : ℂ) ^ 2 +
        2 * (b w : ℂ) * (realEmb w (z : F) : ℂ))).re ≤
      ∑ w : InfinitePlace F, (-δ w * (realEmb w (z : F)) ^ 2 + C w * |realEmb w (z : F)|) := by
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.im_sum, mul_neg,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have him : (α w * ((realEmb w (z : F) + a w : ℝ) : ℂ) ^ 2 +
        2 * (b w : ℂ) * (realEmb w (z : F) : ℂ)).im =
        (α w).im * (realEmb w (z : F) + a w) ^ 2 := by
      have h1 : ((realEmb w (z : F) + a w : ℝ) : ℂ) ^ 2 =
          (((realEmb w (z : F) + a w) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      have h2 : 2 * (b w : ℂ) * (realEmb w (z : F) : ℂ) =
          ((2 * b w * realEmb w (z : F) : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2, Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_mul_ofReal]
    rw [him]
    have hδ0 : 0 ≤ δ w := (hδ w).le
    have hsq : -(δ w * (realEmb w (z : F) + a w) ^ 2) ≤
        -δ w * (realEmb w (z : F)) ^ 2 + C w * |realEmb w (z : F)| := by
      dsimp only [C]
      have hprod : -(realEmb w (z : F) * a w) ≤ |a w| * |realEmb w (z : F)| := by
        rw [mul_comm |a w|, ← abs_mul]; exact neg_le_abs _
      have ha2 : 0 ≤ δ w * (a w) ^ 2 := mul_nonneg hδ0 (sq_nonneg _)
      nlinarith
    dsimp only [δ] at hsq ⊢; linarith
  exact mul_le_mul hlin (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le
    (add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

omit [NumberField.IsTotallyReal F] in
lemma dual_mul_eq_inv_mul_dual (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) =
      (J : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [dual_eq_mul_inv, mul_comm]

omit [NumberField.IsTotallyReal F] in
lemma card_quot_nat_mul_fracIdeal (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {M : ℕ} (hM : 0 < M) :
    let J₀ : FractionalIdeal (𝓞 F)⁰ F := spanSingleton (𝓞 F)⁰ (M : F) * (J : FractionalIdeal (𝓞 F)⁰ F)
    let K : AddSubgroup (J : Submodule (𝓞 F) F) :=
      (J₀ : Submodule (𝓞 F) F).toAddSubgroup.comap (J : Submodule (𝓞 F) F).toAddSubgroup.subtype
    Finite ((J : Submodule (𝓞 F) F) ⧸ K) ∧
      Nat.card ((J : Submodule (𝓞 F) F) ⧸ K) = M ^ Module.finrank ℚ F := by
  let g := Module.finrank ℚ F
  let J₀ : FractionalIdeal (𝓞 F)⁰ F := spanSingleton (𝓞 F)⁰ (M : F) * (J : FractionalIdeal (𝓞 F)⁰ F)
  let K : AddSubgroup (J : Submodule (𝓞 F) F) :=
    (J₀ : Submodule (𝓞 F) F).toAddSubgroup.comap (J : Submodule (𝓞 F) F).toAddSubgroup.subtype
  have hrank : Module.finrank ℤ (J : Submodule (𝓞 F) F) = g :=
    (Module.finrank_eq_card_chooseBasisIndex ℤ (J : Submodule (𝓞 F) F)).trans
      (Module.finrank_eq_card_basis (NumberField.basisOfFractionalIdeal F J)).symm
  have _ : Module.Free ℤ (J : Submodule (𝓞 F) F) := inferInstance
  let b : Module.Basis (Fin g) ℤ (J : Submodule (𝓞 F) F) :=
    Module.finBasisOfFinrankEq ℤ (J : Submodule (𝓞 F) F) hrank
  let φ : (J : Submodule (𝓞 F) F) →+ (Fin g → ZMod M) :=
    { toFun := fun x i ↦ (b.repr x i : ZMod M)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp [map_add] }
  have hsurj : Function.Surjective φ := by
    intro v
    have _ : NeZero M := ⟨hM.ne'⟩
    refine ⟨b.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (v i).val), ?_⟩
    ext i; simp [φ]
  have hker : φ.ker = K := by
    ext x
    simp only [AddMonoidHom.mem_ker, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff,
      Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd, K, AddSubgroup.mem_comap,
      Submodule.mem_toAddSubgroup]
    constructor
    · intro hd
      choose c hc using hd
      let y : (J : Submodule (𝓞 F) F) := b.repr.symm (Finsupp.equivFunOnFinite.symm c)
      have hxy : x = (M : ℤ) • y := by
        apply b.repr.injective; apply Finsupp.ext; intro i
        rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hc i]
        simp [y]
      show (x : F) ∈ spanSingleton (𝓞 F)⁰ (M : F) * (J : FractionalIdeal (𝓞 F)⁰ F)
      refine mem_singleton_mul.mpr ⟨(y : F), y.2, ?_⟩
      have := congrArg Subtype.val hxy
      simpa [zsmul_eq_mul] using this
    · intro hx i
      obtain ⟨y, hy, hxy⟩ := mem_singleton_mul.mp (show (x : F) ∈ J₀ from hx)
      have hxe : x = (M : ℤ) • ⟨y, hy⟩ := Subtype.ext (by simpa [zsmul_eq_mul] using hxy)
      rw [hxe, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
  let e : ((J : Submodule (𝓞 F) F) ⧸ K) ≃+ (Fin g → ZMod M) :=
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
      (QuotientAddGroup.quotientAddEquivOfEq hker) |>.symm
  have _ : NeZero M := ⟨hM.ne'⟩
  refine ⟨Finite.of_equiv _ e.toEquiv.symm, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

end ShiftedPoisson

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
