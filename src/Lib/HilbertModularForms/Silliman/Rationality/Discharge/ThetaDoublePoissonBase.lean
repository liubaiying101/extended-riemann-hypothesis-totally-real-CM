module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaFactoring
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaStepA
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Double-Poisson Base Setup (`ThetaDoublePoissonBase`)

1. Upper-half-space inversion `zetaE21`, `cpow_half_neg_I_mul_zetaE21_tau`, `absNorm_dual_one`.
2. Dual-lattice quotient `dualOneZ F ⧸ dualOneMulSubmod F M`, finiteness, and denominator clearing.
3. Ideal coset bijection `idealCosetEquiv` and finite Fourier coefficient `C_e21`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section DoublePoissonBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Auxiliary upper-half-space point `zetaE21 c τ w = -1 / τ w - c_w` with `-1 / zetaE21 = E21 c • τ`. -/
def zetaE21 (c : F) (τ : HilbertHalfSpace F) : HilbertHalfSpace F := fun w ↦
  ⟨-1 / (τ w : ℂ) - (realEmb w c : ℂ), by
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, neg_div, Complex.neg_im, one_div,
      Complex.inv_im, neg_neg]
    exact div_pos (τ w).im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero (τ w)))⟩

lemma neg_inv_zetaE21_eq_smul (c : F) (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
    -1 / (zetaE21 c τ w : ℂ) = ((E21 c • τ) w : ℂ) := by
  have hτ : (τ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero (τ w)
  have hden : (realEmb w c : ℂ) * (τ w : ℂ) + 1 ≠ 0 := by
    have hd := UpperHalfPlane.denom_ne_zero (toGLReal w (E21 c)) (τ w)
    simpa [toGLReal, UpperHalfPlane.denom, E21_coe] using hd
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos (E21_mem_GL2Plus c) w)]
  simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, E21_coe,
    Matrix.GeneralLinearGroup.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_one, map_zero, Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, add_zero]
  change -1 / (-1 / (τ w : ℂ) - (realEmb w c : ℂ)) =
    (τ w : ℂ) / ((realEmb w c : ℂ) * (τ w : ℂ) + 1)
  rw [show (-1 / (τ w : ℂ) - (realEmb w c : ℂ)) =
      -((realEmb w c : ℂ) * (τ w : ℂ) + 1) / (τ w : ℂ) by field_simp [hτ]; ring]
  field_simp [hτ, hden]

lemma zetaE21_mul_tau (c : F) (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
    (zetaE21 c τ w : ℂ) * (τ w : ℂ) = -((realEmb w c : ℂ) * (τ w : ℂ) + 1) := by
  have hτ : (τ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero (τ w)
  change (-1 / (τ w : ℂ) - (realEmb w c : ℂ)) * (τ w : ℂ) = _; field_simp [hτ]; ring

lemma cpow_half_neg_I_mul_zetaE21_tau (c : F) (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
    (-Complex.I * (zetaE21 c τ w : ℂ)) ^ (1 / 2 : ℂ) * (-Complex.I * (τ w : ℂ)) ^ (1 / 2 : ℂ) =
      ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ) := by
  let z₁ : ℂ := -Complex.I * (zetaE21 c τ w : ℂ)
  let z₂ : ℂ := -Complex.I * (τ w : ℂ)
  have hz₁_re : 0 < z₁.re := by simp [z₁, UpperHalfPlane.coe_im, (zetaE21 c τ w).im_pos]
  have hz₂_re : 0 < z₂.re := by simp [z₂, UpperHalfPlane.coe_im, (τ w).im_pos]
  have hz₁0 : z₁ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz₁_re; exact lt_irrefl _ hz₁_re
  have hz₂0 : z₂ ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz₂_re; exact lt_irrefl _ hz₂_re
  have harg₁ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₁_re))
  have harg₂ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz₂_re))
  have harg_sum : z₁.arg + z₂.arg ∈ Set.Ioc (-Real.pi) Real.pi := ⟨by linarith, by linarith⟩
  have hprod : z₁ * z₂ = (realEmb w c : ℂ) * (τ w : ℂ) + 1 := by
    calc z₁ * z₂ = (-Complex.I) ^ 2 * ((zetaE21 c τ w : ℂ) * (τ w : ℂ)) := by dsimp [z₁, z₂]; ring
      _ = -((zetaE21 c τ w : ℂ) * (τ w : ℂ)) := by simp [Complex.I_sq]
      _ = (realEmb w c : ℂ) * (τ w : ℂ) + 1 := by rw [zetaE21_mul_tau, neg_neg]
  rw [← hprod, Complex.cpow_def_of_ne_zero hz₁0, Complex.cpow_def_of_ne_zero hz₂0,
    Complex.cpow_def_of_ne_zero (mul_ne_zero hz₁0 hz₂0), ← Complex.exp_add,
    Complex.log_mul hz₁0 hz₂0 harg_sum]
  ring_nf

omit [NumberField.IsTotallyReal F] in
lemma absNorm_dual_one (F : Type) [Field F] [NumberField F] :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) =
      ((NumberField.discr F).natAbs : ℚ)⁻¹ := by
  have hdiff : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) =
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
    rw [coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F)]
  rw [← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)), ← hdiff, map_inv₀,
    FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal F (𝓞 F)]

/-- The inverse different `dual ℤ ℚ 1` as a unit fractional ideal. -/
def dualOneUnit (F : Type) [Field F] [NumberField F] : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

/-- `dual ℤ ℚ 1` viewed as a `ℤ`-submodule of `F`. -/
def dualOneZ (F : Type) [Field F] [NumberField F] : Submodule ℤ F :=
  ((dualOneUnit F : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ

/-- Sublattice `M • dual ℤ ℚ 1` inside `dualOneZ F`. -/
def dualOneMulSubmod (F : Type) [Field F] [NumberField F] (M : ℕ) : Submodule ℤ (dualOneZ F) :=
  LinearMap.range ((M : ℤ) • (LinearMap.id : dualOneZ F →ₗ[ℤ] dualOneZ F))

omit [NumberField.IsTotallyReal F] in
lemma finite_dualOne_quot (F : Type) [Field F] [NumberField F] {M : ℕ} (hM : 0 < M) :
    Finite (dualOneZ F ⧸ dualOneMulSubmod F M) := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  let ι := Module.Free.ChooseBasisIndex ℤ (dualOneUnit F : FractionalIdeal (𝓞 F)⁰ F)
  let b := basisOfFractionalIdeal F (dualOneUnit F)
  have hb (i : ι) : b i ∈ dualOneZ F :=
    (mem_span_basisOfFractionalIdeal (K := F) (I := dualOneUnit F)).mp
      (Submodule.subset_span ⟨i, rfl⟩)
  refine Finite.of_surjective (fun g : ι → ZMod M ↦
      Submodule.Quotient.mk (∑ i : ι, ((g i).val : ℤ) • ⟨b i, hb i⟩)) fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H ξ =>
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      ((mem_span_basisOfFractionalIdeal (K := F) (I := dualOneUnit F)).mpr ξ.2)
    refine ⟨fun i ↦ (c i : ZMod M), (Submodule.Quotient.eq (dualOneMulSubmod F M)).mpr ?_⟩
    have hcoeff (i : ι) : ∃ k : ℤ, ((c i : ZMod M).val : ℤ) - c i = (M : ℤ) * k := by
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).mp
        (by simp : (((c i : ZMod M).val : ℤ) : ZMod M) = (c i : ZMod M))
      exact ⟨-k, by linear_combination -hk⟩
    choose k hk using hcoeff
    refine ⟨∑ i : ι, k i • ⟨b i, hb i⟩, Subtype.ext ?_⟩
    have hξ : (ξ : F) = ∑ i : ι, c i • b i := by
      simpa [Finsupp.sum_fintype, zsmul_eq_mul] using hc.symm
    change ((M : ℤ) • ∑ i : ι, k i • ⟨b i, hb i⟩ : dualOneZ F).1 =
      (∑ i : ι, ((c i : ZMod M).val : ℤ) • ⟨b i, hb i⟩ - ξ : dualOneZ F).1
    simp only [SetLike.val_smul, Submodule.coe_sub, Submodule.coe_sum]
    rw [hξ, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul, hk i, smul_smul]

omit [NumberField.IsTotallyReal F] in
lemma exists_pos_nat_mul_mem_one (x : F) :
    ∃ m : ℕ, 0 < m ∧ (m : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨⟨num, den⟩, hden_eq⟩ := IsLocalization.surj (𝓞 F)⁰ x
  let I : Ideal (𝓞 F) := Ideal.span {(den : 𝓞 F)}
  let m : ℕ := Ideal.absNorm I
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by simp [I]))
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  have hmul : (m : F) * x = ((k * num : 𝓞 F) : F) := by
    calc (m : F) * x = (((den : 𝓞 F) : F) * (k : F)) * x := by
          simpa [map_natCast, map_mul] using congrArg (· * x) (congrArg (algebraMap (𝓞 F) F) hk)
      _ = (k : F) * (x * ((den : 𝓞 F) : F)) := by ring
      _ = ((k * num : 𝓞 F) : F) := by rw [hden_eq]; push_cast; ring
  exact ⟨m, hm_pos, hmul ▸ (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨k * num, rfl⟩⟩

omit [NumberField.IsTotallyReal F] in
lemma exists_pos_nat_mul_dual_le_one (F : Type) [Field F] [NumberField F] :
    ∃ D : ℕ, 0 < D ∧ ∀ ξ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
      (D : F) * ξ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ (dualOneUnit F : FractionalIdeal (𝓞 F)⁰ F)
  let b := basisOfFractionalIdeal F (dualOneUnit F)
  choose m hm_pos hm_mem using fun i : ι ↦ exists_pos_nat_mul_mem_one (b i)
  let D : ℕ := ∏ i : ι, m i
  refine ⟨D, Finset.prod_pos fun i _ ↦ hm_pos i, fun ξ hξ ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    ((mem_span_basisOfFractionalIdeal (K := F) (I := dualOneUnit F)).mpr hξ)
  rw [show ξ = ∑ i : ι, (c i : F) * b i by simpa [Finsupp.sum_fintype, zsmul_eq_mul] using hc.symm,
    Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  rw [show (D : F) * ((c i : F) * b i) = (((c i * (q : ℤ) : ℤ) : 𝓞 F) : F) * ((m i : F) * b i) by
    have hD : (D : F) = (m i : F) * (q : F) := by exact_mod_cast hq
    rw [hD, show (((c i * (q : ℤ) : ℤ) : 𝓞 F) : F) = (c i : F) * (q : F) by push_cast; rfl]; ring,
    ← Algebra.smul_def]
  exact Submodule.smul_mem _ ((c i * (q : ℤ) : ℤ) : 𝓞 F) (hm_mem i)

lemma exp_pi_I_two_trace_one {t : F}
    (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w t : ℂ)) = 1 := by
  have h := exp_two_pi_I_trace_eq_one ht
  rwa [show 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w t : ℂ) =
      Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w t : ℂ) by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring] at h

omit [NumberField.IsTotallyReal F] in
/-- Bijection `(𝓞 F ⧸ span(M)) × 𝓞 F ≃ 𝓞 F` sending `(q, y) ↦ Quotient.out q + M * y`. -/
def idealCosetEquiv {M : ℕ} (hM : 0 < M) : (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)}) × 𝓞 F ≃ 𝓞 F :=
  let 𝔐 : Ideal (𝓞 F) := Ideal.span {(M : 𝓞 F)}
  Equiv.ofBijective (fun p ↦ Quotient.out p.1 + (M : 𝓞 F) * p.2)
    ⟨fun ⟨q₁, y₁⟩ ⟨q₂, y₂⟩ h ↦ by
      have hq : q₁ = q₂ := by
        have hm := congrArg (Ideal.Quotient.mk 𝔐) h
        have h1 : (M : 𝓞 F) * y₁ ∈ 𝔐 := 𝔐.mul_mem_right y₁ (Ideal.subset_span rfl)
        have h2 : (M : 𝓞 F) * y₂ ∈ 𝔐 := 𝔐.mul_mem_right y₂ (Ideal.subset_span rfl)
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr h1, add_zero,
          map_add, Ideal.Quotient.eq_zero_iff_mem.mpr h2, add_zero] at hm
        exact (Quotient.out_eq q₁).symm.trans (hm.trans (Quotient.out_eq q₂))
      subst hq
      exact Prod.ext rfl (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hM.ne') (add_left_cancel h)),
     fun x ↦ by
       obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp
         (Ideal.Quotient.eq.mp (Quotient.out_eq (Ideal.Quotient.mk 𝔐 x)).symm)
       exact ⟨(Ideal.Quotient.mk 𝔐 x, y), by linear_combination -hy⟩⟩

/-- Finite Fourier/Gauss-sum coefficient `C_e21` appearing in the double-Poisson law for `E₂₁(c)`. -/
def C_e21 (e : F) (n M_W : ℕ) (a b c : F) (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] : ℂ :=
  ∑ r₀ : dualOneZ F ⧸ dualOneMulSubmod F M_W,
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
          ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
        2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ) +
        2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
          (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ)))

end DoublePoissonBase

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
