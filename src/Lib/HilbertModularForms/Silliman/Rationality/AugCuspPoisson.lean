module

public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspIdeals
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# General-`δ` Cusp Poisson Limit for Two-Torsion Theta-Nulls

Applies `RMLatticePoisson.fractionalIdeal_gaussian_poisson` on `cuspPeriodUnit` and dominated
convergence on the dual lattice at `atImInfty` to prove `tendsto_slash_rmTwoTorsionTheta4_cNeZero`:
for every `δ ∈ GL2Plus F` with `δ 1 0 ≠ 0`, there exists `C_δ ≠ 0` (independent of `δ₂`) with
`Tendsto (slash 2 δ (fun τ ↦ rmTwoTorsionTheta4 P e n r τ δ₂)) atImInfty (𝓝 (C_δ * G(δ₂) ^ 4))`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section DualTailAndPoisson

private lemma tendsto_dual_gaussian_sum (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) (a : F) :
    Tendsto (fun Z : HilbertHalfSpace F ↦
      ∑' ξ : (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (Z w : ℂ) +
            2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ))))
      (atImInfty (F := F)) (𝓝 1) := by
  let Jdual := FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F)
  let Jsub : Submodule (𝓞 F) F := Jdual
  obtain ⟨d, hd_mem, hd_int⟩ := Jdual.isFractional
  have hd_ne : (d : F) ≠ 0 :=
    (IsFractionRing.to_map_eq_zero_iff (K := F)).not.mpr (nonZeroDivisors.ne_zero hd_mem)
  have hmul_int (ξ : Jsub) : ∃ x' : 𝓞 F, algebraMap (𝓞 F) F x' = (d : F) * (ξ : F) := by
    have h := hd_int (ξ : F) ξ.2
    rw [Algebra.smul_def] at h
    exact h
  let emb (ξ : Jsub) : 𝓞 F := Classical.choose (hmul_int ξ)
  have hemb (ξ : Jsub) : (emb ξ : F) = (d : F) * (ξ : F) := Classical.choose_spec (hmul_int ξ)
  have hemb_inj : Function.Injective emb := fun ξ₁ ξ₂ h ↦ Subtype.ext <|
    mul_left_cancel₀ hd_ne <| by rw [← hemb ξ₁, ← hemb ξ₂, h]
  let η : HilbertHalfSpace F := fun w ↦
    ⟨Complex.I * (((((n : ℝ) * realEmb w e) ^ 2 * (realEmb w (d : F)) ^ 2)⁻¹ : ℝ) : ℂ), by
      have hew : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
      have hdw : realEmb w (d : F) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hd_ne
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      positivity⟩
  let term (Z : HilbertHalfSpace F) (ξ : Jsub) : ℂ :=
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (Z w : ℂ) +
        2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ)))
  have hnorm (Z : HilbertHalfSpace F) (ξ : Jsub) :
      ‖term Z ξ‖ = Real.exp (-∑ w : InfinitePlace F,
        Real.pi * ((realEmb w (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w e)) * (Z w).im) := by
    dsimp only [term]
    rw [Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
      Complex.im_sum, mul_neg, Finset.mul_sum]
    refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ ?_))
    have hre1 : ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ)) =
        (((realEmb w (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w e) : ℝ) : ℂ) := by push_cast; rfl
    have hre2 : (2 * (realEmb w (ξ : F) : ℂ) * (realEmb w a : ℂ)) =
        ((2 * realEmb w (ξ : F) * realEmb w a : ℝ) : ℂ) := by push_cast; rfl
    rw [hre1, hre2, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]; ring
  let bound : Jsub → ℝ := fun ξ ↦ ‖rmThetaTerm e n η 0 0 (emb ξ)‖
  have hsum_bd : Summable bound := (summable_rmThetaTerm he hn η 0 0).norm.comp_injective hemb_inj
  have hbd_eq (ξ : Jsub) :
      bound ξ = Real.exp (-∑ w : InfinitePlace F,
        Real.pi * ((realEmb w (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w e))) := by
    dsimp only [bound]; rw [rmThetaTerm, Complex.norm_exp, mul_assoc, Complex.re_ofReal_mul,
      Complex.I_mul_re, Complex.im_sum, mul_neg, Finset.mul_sum]
    refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ ?_))
    have hew : (n : ℝ) * realEmb w e ≠ 0 := (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))).ne'
    have hdw : realEmb w (d : F) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hd_ne
    have hηim : (η w).im = (((n : ℝ) * realEmb w e) ^ 2 * (realEmb w (d : F)) ^ 2)⁻¹ := by
      change (Complex.I * (((((n : ℝ) * realEmb w e) ^ 2 * (realEmb w (d : F)) ^ 2)⁻¹ : ℝ) : ℂ)).im = _
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
    have hterm_im :
        (((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((emb ξ : F) + 0) : ℂ) ^ 2 * (η w : ℂ) +
          2 * (realEmb w ((emb ξ : F) + 0) : ℂ) * (0 : ℂ))).im =
        (n : ℝ) * realEmb w e * (realEmb w (emb ξ : F)) ^ 2 * (η w).im := by
      rw [show ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w ((emb ξ : F) + 0) : ℂ) ^ 2 * (η w : ℂ) +
            2 * (realEmb w ((emb ξ : F) + 0) : ℂ) * (0 : ℂ)) =
          (((n : ℝ) * realEmb w e * (realEmb w (emb ξ : F)) ^ 2 : ℝ) : ℂ) * (η w : ℂ) by
            simp; ring]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im,
        zero_mul, add_zero]
    rw [show (0 : RMComplexSpace F) w = 0 from rfl, hterm_im, hηim, hemb, map_mul]
    field_simp [hew, hdw]
  have him (w : InfinitePlace F) : Tendsto (fun Z : HilbertHalfSpace F ↦ (Z w).im) atImInfty atTop :=
    (Filter.tendsto_pi.mp (Filter.tendsto_comap :
      Tendsto (fun Z : HilbertHalfSpace F ↦ fun v ↦ (Z v).im) atImInfty (Filter.pi fun _ ↦ atTop))) w
  have hbound : ∀ᶠ Z in atImInfty, ∀ ξ : Jsub, ‖term Z ξ‖ ≤ bound ξ := by
    filter_upwards [Filter.eventually_all.mpr fun w ↦ (him w).eventually_ge_atTop 1] with Z hZ ξ
    rw [hnorm, hbd_eq]
    refine Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun w _ ↦ ?_))
    have hnonneg : 0 ≤ Real.pi * ((realEmb w (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w e)) := by
      have hew : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
      positivity
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hZ w) hnonneg
  let lim : Jsub → ℂ := fun ξ ↦ if ξ = 0 then 1 else 0
  have hlim_bd (ξ : Jsub) : ‖lim ξ‖ ≤ bound ξ := by
    dsimp only [lim]; rw [hbd_eq]; split_ifs with hξ
    · subst hξ; simp
    · simp [(Real.exp_pos _).le]
  have hterm (ξ : Jsub) : Tendsto (fun Z ↦ term Z ξ) atImInfty (𝓝 (lim ξ)) := by
    dsimp only [lim]; split_ifs with hξ
    · subst hξ; exact (funext fun Z ↦ by simp [term] : (fun Z ↦ term Z 0) = fun _ ↦ 1) ▸ tendsto_const_nhds
    · let w₀ : InfinitePlace F := Classical.arbitrary _
      have hξ0 : (ξ : F) ≠ 0 := fun h0 ↦ hξ (Subtype.ext h0)
      have hw₀ : 0 < Real.pi * ((realEmb w₀ (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w₀ e)) := by
        have hew : 0 < (n : ℝ) * realEmb w₀ e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
          (NumberField.isTotallyPositive_iff.mp he w₀ (IsTotallyReal.isReal w₀))
        have hξw : realEmb w₀ (ξ : F) ≠ 0 := mt (map_eq_zero (realEmb w₀)).mp hξ0
        positivity
      refine squeeze_zero_norm (fun Z ↦ ?_)
        (Real.tendsto_exp_atBot.comp ((him w₀).const_mul_atTop_of_neg (neg_lt_zero.mpr hw₀)))
      rw [hnorm]; refine Real.exp_le_exp.mpr <| by
        have hle := Finset.single_le_sum (f := fun w : InfinitePlace F ↦
            Real.pi * ((realEmb w (ξ : F)) ^ 2 / ((n : ℝ) * realEmb w e)) * (Z w).im)
          (fun w _ ↦ by
            have hew : 0 < (n : ℝ) * realEmb w e := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
              (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
            have hzim : 0 ≤ (Z w).im := (Z w).im_pos.le
            positivity) (Finset.mem_univ w₀)
        linarith
  have htsum : Tendsto (fun Z ↦ ∑' ξ : Jsub, term Z ξ) atImInfty (𝓝 (∑' ξ : Jsub, lim ξ)) := by
    have hlim_sum : Summable lim := Summable.of_norm_bounded hsum_bd hlim_bd
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero (fun ξ ↦ 2 * bound ξ))).2 (ε / 2) (half_pos hε))
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_finsetSum T fun ξ _ ↦ hterm ξ)) (ε / 2) (half_pos hε),
      hbound] with Z hZf hZb
    have hZ_sum := Summable.of_norm_bounded hsum_bd hZb
    have htail : ‖∑' ξ : (Tᶜ : Set Jsub), (term Z ξ.1 - lim ξ.1)‖ < ε / 2 :=
      (tsum_of_norm_bounded ((hsum_bd.mul_left 2).subtype _).hasSum fun ξ ↦ by
        simpa only [Function.comp_apply] using (norm_sub_le _ _).trans (by linarith [hZb ξ.1, hlim_bd ξ.1])).trans_lt
        (hT T le_rfl)
    rw [dist_eq_norm, ← hZ_sum.tsum_sub hlim_sum, ← (hZ_sum.sub hlim_sum).sum_add_tsum_compl (s := T)]
    exact (norm_add_le _ _).trans_lt ((add_lt_add (by rwa [Finset.sum_sub_distrib, ← dist_eq_norm]) htail).trans_eq
      (add_halves ε))
  have hlim_sum : ∑' ξ : Jsub, lim ξ = 1 := by
    rw [tsum_eq_single (0 : Jsub) (fun ξ hξ ↦ by simp [lim, hξ])]
    simp [lim]
  rwa [hlim_sum] at htsum

/-- **General-`δ` (`c ≠ 0`) Poisson limit for every two-torsion theta-null `rmTwoTorsionTheta4`:**
there exists a nonzero constant `C_δ ≠ 0` (independent of `δ₂`) such that
`slash 2 δ (rmTwoTorsionTheta4 · δ₂) → C_δ * cuspGaussSum(δ₂) ^ 4` along `atImInfty`. -/
theorem tendsto_slash_rmTwoTorsionTheta4_cNeZero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) (hc : δ 1 0 ≠ 0) :
    ∃ C_δ : ℂ, C_δ ≠ 0 ∧ ∀ δ₂ : RMTwoTorsionIndex P,
      Tendsto (slash 2 δ (fun τ ↦ rmTwoTorsionTheta4 P e n r τ δ₂)) (atImInfty (F := F))
        (𝓝 (C_δ * cuspGaussSum P he n r hn (δ 0 0 / δ 1 0) δ₂ ^ 4)) := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  let ac := δ 0 0 / δ 1 0
  let Iu := cuspPeriodUnit he0 hn.pos.ne' ac
  let I := cuspPeriodIntIdeal he0 hn.pos.ne' ac
  let _ : Finite (𝓞 F ⧸ I) := finite_idealQuot (cuspPeriodIntIdeal_ne_bot he0 hn.pos.ne' ac)
  let _ : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite _
  let c0 : ℂ := ((FractionalIdeal.absNorm (Iu : FractionalIdeal (𝓞 F)⁰ F) *
      Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹
  let C_δ : ℂ := detNormFactor 2 δ * c0 ^ 4 *
    ∏ w : InfinitePlace F,
      (-(realEmb w (δ 1 0) : ℂ) ^ 2 /
        (((n : ℝ) * realEmb w e : ℂ) ^ 2 * (realEmb w (δ.det : F) : ℂ) ^ 2))
  have hc0_ne : c0 ≠ 0 := by
    refine inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero ?_ ?_))
    · refine Rat.cast_ne_zero.mpr (left_ne_zero_of_mul_eq_one
        (b := FractionalIdeal.absNorm ((Iu⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) ?_)
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, FractionalIdeal.absNorm_one]
    · exact Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))
  have hne_c (w : InfinitePlace F) : ((n : ℝ) * realEmb w e : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.pos.ne')
      (Complex.ofReal_ne_zero.mpr (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).ne')
  have hC_ne : C_δ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 4 hc0_ne)) (Finset.prod_ne_zero_iff.mpr fun w _ ↦ ?_)
    · rw [detNormFactor, Complex.ofReal_ne_zero]
      have hnorm_ne : (Algebra.norm ℚ (δ.det : F) : ℝ) ≠ 0 := by
        rw [Rat.cast_ne_zero]
        exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr δ.det.ne_zero
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hnorm_ne) _).ne'
    · have hcw : (realEmb w (δ 1 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc)
      have hdw : (realEmb w (δ.det : F) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (realEmb_det_pos_of_mem_GL2Plus hδ w).ne'
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hcw))
        (mul_ne_zero (pow_ne_zero 2 (hne_c w)) (pow_ne_zero 2 hdw))
  refine ⟨C_δ, hC_ne, fun δ₂ ↦ ?_⟩
  let α := (r : F) * rmTwoTorsionLift0 P δ₂
  let β := (r : F) * rmTwoTorsionLift1 P δ₂
  let S (τ : HilbertHalfSpace F) : ℂ :=
    ∑ u : 𝓞 F ⧸ I, cuspCosetPhase e n ac α β u.out *
      ∑' ξ : (FractionalIdeal.dual ℤ ℚ (Iu : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (cuspZ hδ hc τ w : ℂ) +
            2 * (realEmb w (ξ : F) : ℂ) * (realEmb w ((u.out : F) + α) : ℂ)))
  have hslash_eq (τ : HilbertHalfSpace F) :
      slash 2 δ (fun z ↦ rmTwoTorsionTheta4 P e n r z δ₂) τ = C_δ * (S τ) ^ 4 := by
    let eqvI : (I : Type) ≃ ((Iu : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
      Equiv.ofBijective (fun z ↦ ⟨(z.1 : F), z.2⟩)
        ⟨fun z₁ z₂ h ↦ Subtype.ext (Subtype.ext (by
          have hv := congrArg Subtype.val h; exact hv)),
         fun ⟨x, hx⟩ ↦ by
          obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (cuspPeriodUnit_le_one he0 hn.pos.ne' ac hx)
          exact ⟨⟨z, show algebraMap (𝓞 F) F z ∈ _ by rwa [hz]⟩, Subtype.ext hz⟩⟩
    let eqvCoset : ((𝓞 F ⧸ I) × I) ≃ 𝓞 F :=
      Equiv.ofBijective (fun p ↦ p.1.out + p.2.1)
        ⟨fun ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ h ↦ by
          have hu : u₁ = u₂ := by
            rw [← Quotient.out_eq u₁, ← Quotient.out_eq u₂]
            change Submodule.Quotient.mk u₁.out = Submodule.Quotient.mk u₂.out
            rw [Submodule.Quotient.eq]
            have hdiff : u₁.out - u₂.out = z₂.1 - z₁.1 := by linear_combination h
            rw [hdiff]; exact I.sub_mem z₂.2 z₁.2
          subst hu; exact Prod.ext rfl (Subtype.ext (add_left_cancel h)),
         fun m ↦ ⟨⟨Submodule.Quotient.mk m, ⟨m - (Submodule.Quotient.mk m : 𝓞 F ⧸ I).out,
           (Submodule.Quotient.eq I).mp (Quotient.out_eq (Submodule.Quotient.mk m : 𝓞 F ⧸ I)).symm⟩⟩,
           by ring⟩⟩
    have hθ_eq : rmTwoTorsionTheta4 P e n r (δ • τ) δ₂ =
        (c0 * (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) *
          (cuspInvZeta hδ hc τ w : ℂ)) ^ (-(1 / 2 : ℂ))) * S τ) ^ 4 := by
      rw [rmTwoTorsionTheta4_eq_fourier P he hn hr (δ • τ) δ₂]
      congr 1
      rw [show (∑' m : 𝓞 F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((n : ℝ) * realEmb w e : ℂ) *
              ((realEmb w ((m : F) + (r : F) * rmTwoTorsionLift0 P δ₂) : ℂ) ^ 2 * ((δ • τ) w : ℂ) +
                2 * (realEmb w ((m : F) + (r : F) * rmTwoTorsionLift0 P δ₂) : ℂ) *
                  ((r : ℂ) * (realEmb w (rmTwoTorsionLift1 P δ₂) : ℂ))))) =
          ∑' m : 𝓞 F, rmThetaTerm e n (δ • τ) α (fun w ↦ (realEmb w β : ℂ)) m from
        tsum_congr fun m ↦ by simp [rmThetaTerm, α, β, map_mul, map_natCast]]
      rw [← eqvCoset.tsum_eq]
      have hprod :=
        (summable_rmThetaTerm he.2.1 hn.pos.ne' (δ • τ) α (fun w ↦ (realEmb w β : ℂ))
          |>.comp_injective eqvCoset.injective).tsum_prod'
          fun u ↦ (summable_rmThetaTerm he.2.1 hn.pos.ne' (δ • τ) α (fun w ↦ (realEmb w β : ℂ))
            |>.comp_injective eqvCoset.injective).comp_injective (Prod.mk_right_injective u)
      change ∑' c : (𝓞 F ⧸ I) × I, ((rmThetaTerm e n (δ • τ) α fun w ↦ (realEmb w β : ℂ)) ∘ eqvCoset) c = _
      rw [hprod, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hterm_split (z : I) :
          rmThetaTerm e n (δ • τ) α (fun w ↦ (realEmb w β : ℂ)) (u.out + z.1) =
            cuspCosetPhase e n ac α β u.out *
              Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
                ((n : ℝ) * realEmb w e : ℂ) *
                  (realEmb w ((z.1 : F) + ((u.out : F) + α)) : ℂ) ^ 2 * (cuspInvZeta hδ hc τ w : ℂ)) := by
        rw [← cuspCosetPhase_add_period he hn ac δ₂ u.out z.2, cuspCosetPhase, rmThetaTerm,
          ← Complex.exp_add]
        congr 1; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [(smul_eq_div_add_cuspInvZeta hδ hc τ w).1]
        simp only [map_add, Complex.ofReal_add]; ring
      have hsum_u :
          (∑' z : I, ((rmThetaTerm e n (δ • τ) α fun w ↦ (realEmb w β : ℂ)) ∘ eqvCoset) (u, z)) =
          cuspCosetPhase e n ac α β u.out *
            ∑' z : I, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              ((n : ℝ) * realEmb w e : ℂ) *
                (realEmb w ((z.1 : F) + ((u.out : F) + α)) : ℂ) ^ 2 * (cuspInvZeta hδ hc τ w : ℂ)) := by
        rw [← tsum_mul_left]
        exact tsum_congr fun z ↦ hterm_split z
      rw [hsum_u]
      have hpois := fractionalIdeal_gaussian_poisson Iu he.2.1 hn.pos.ne' (cuspInvZeta hδ hc τ) ((u.out : F) + α)
      rw [← eqvI.tsum_eq] at hpois
      have hpois' : (∑' z : I, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((n : ℝ) * realEmb w e : ℂ) *
              (realEmb w ((z.1 : F) + ((u.out : F) + α)) : ℂ) ^ 2 * (cuspInvZeta hδ hc τ w : ℂ))) =
          c0 * (∏ w : InfinitePlace F, (-Complex.I * ((n : ℝ) * realEmb w e : ℂ) *
              (cuspInvZeta hδ hc τ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
            ∑' ξ : (FractionalIdeal.dual ℤ ℚ (Iu : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
              Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
                ((realEmb w (ξ : F) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (cuspZ hδ hc τ w : ℂ) +
                  2 * (realEmb w (ξ : F) : ℂ) * (realEmb w ((u.out : F) + α) : ℂ))) := by
        refine (tsum_congr fun z ↦ rfl).trans (hpois.trans ?_)
        congr 1; refine tsum_congr fun ξ ↦ congrArg Complex.exp
          (congrArg (Real.pi * Complex.I * ·) (Finset.sum_congr rfl fun w _ ↦ ?_))
        rw [(smul_eq_div_add_cuspInvZeta hδ hc τ w).2]
      rw [hpois']; ring
    rw [slash, hθ_eq, automorphyFactor, mul_pow, mul_pow, ← Finset.prod_pow]
    have hprod_cancel :
        (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w δ) (τ w)) ^ (-(2 : ℤ))) *
          (∏ w : InfinitePlace F, ((-Complex.I * ((n : ℝ) * realEmb w e : ℂ) *
            (cuspInvZeta hδ hc τ w : ℂ)) ^ (-(1 / 2 : ℂ))) ^ 4) =
        ∏ w : InfinitePlace F, (-(realEmb w (δ 1 0) : ℂ) ^ 2 /
          (((n : ℝ) * realEmb w e : ℂ) ^ 2 * (realEmb w (δ.det : F) : ℂ) ^ 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      let A : ℂ := -Complex.I * ((n : ℝ) * realEmb w e : ℂ) * (cuspInvZeta hδ hc τ w : ℂ)
      have hA_ne : A ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hne_c w))
        (UpperHalfPlane.ne_zero _)
      have hpow4 : (A ^ (-(1 / 2 : ℂ))) ^ 4 = A⁻¹ ^ 2 := by
        calc (A ^ (-(1 / 2 : ℂ))) ^ 4
            = ((A ^ (-(1 / 2 : ℂ))) * (A ^ (-(1 / 2 : ℂ)))) ^ 2 := by ring
          _ = (A ^ (-(1 / 2 : ℂ) + -(1 / 2 : ℂ))) ^ 2 := by rw [← Complex.cpow_add _ _ hA_ne]
          _ = (A ^ (-1 : ℂ)) ^ 2 := by norm_num
          _ = A⁻¹ ^ 2 := by rw [Complex.cpow_neg_one]
      have hA_inv : A⁻¹ = -Complex.I * (cuspZ hδ hc τ w : ℂ) / ((n : ℝ) * realEmb w e : ℂ) := by
        have hζ : (cuspInvZeta hδ hc τ w : ℂ) = -1 / (cuspZ hδ hc τ w : ℂ) := rfl
        have hZne : (cuspZ hδ hc τ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero _
        dsimp [A]; rw [hζ]; field_simp [hZne, hne_c w, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have hden_ne : UpperHalfPlane.denom (toGLReal w δ) (τ w) ≠ 0 :=
        UpperHalfPlane.denom_ne_zero (toGLReal w δ) (τ w)
      have hden_eq : UpperHalfPlane.denom (toGLReal w δ) (τ w) =
          (realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ) := by
        simp [toGLReal, UpperHalfPlane.denom]
      have hdw : (realEmb w (δ.det : F) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (realEmb_det_pos_of_mem_GL2Plus hδ w).ne'
      change (UpperHalfPlane.denom (toGLReal w δ) (τ w)) ^ (-(2 : ℤ)) * (A ^ (-(1 / 2 : ℂ))) ^ 4 = _
      rw [hpow4, hA_inv, zpow_neg, zpow_two, hden_eq]
      change (((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ)) * _)⁻¹ *
        (-Complex.I * ((realEmb w (δ 1 0) : ℂ) * ((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) +
          (realEmb w (δ 1 1) : ℂ)) / (realEmb w (δ.det : F) : ℂ)) / ((n : ℝ) * realEmb w e : ℂ)) ^ 2 = _
      rw [hden_eq] at hden_ne
      field_simp [hden_ne, hdw, hne_c w]; rw [Complex.I_sq]; ring
    dsimp only [C_δ]; linear_combination (c0 ^ 4 * (S τ) ^ 4 * detNormFactor 2 δ) * hprod_cancel
  have hfun : slash 2 δ (fun z ↦ rmTwoTorsionTheta4 P e n r z δ₂) = fun τ ↦ C_δ * (S τ) ^ 4 :=
    funext hslash_eq
  rw [hfun]
  have hS : Tendsto S (atImInfty (F := F)) (𝓝 (cuspGaussSum P he n r hn ac δ₂)) := by
    have hsum : Tendsto S (atImInfty (F := F))
        (𝓝 (∑ u : 𝓞 F ⧸ I, cuspCosetPhase e n ac α β u.out * 1)) :=
      tendsto_finsetSum Finset.univ fun u _ ↦
        ((tendsto_dual_gaussian_sum Iu he.2.1 hn.pos.ne' ((u.out : F) + α)).comp
          (tendsto_cuspZ_atImInfty hδ hc)).const_mul _
    simpa [cuspGaussSum, I, ac, α, β] using hsum
  exact (hS.pow 4).const_mul C_δ

end DualTailAndPoisson

end Lib.HilbertModularForms.Silliman.Rationality
