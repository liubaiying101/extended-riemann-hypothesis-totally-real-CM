module

public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.HilbertModularForms.Analytic.FourierShift
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Theta Coset Poisson Formula and Vertical Asymptotics (`ThetaAsymptotics`)

1. Coset decomposition + `fractionalIdeal_gaussian_poisson` for `rmThetaAb e 4 u₀ u₁ (α + ζ)`.
2. `Tendsto ... atTop` asymptotics for `rmThetaAb` at `u₀ = 0`, `rmThetaAb` at `u₀ = 1/N`, and
   Gaussian dual lattice sums over `J^*`.
3. Vandermonde separation weights `exists_vandermonde_weights` avoiding finite linear hyperplanes.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge
section CosetPoisson

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exp_pi_I_two_trace_eq_one' {t : F}
    (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w t : ℂ)) = 1 := by
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp ht
    1 (FractionalIdeal.one_mem_one _)
  have htr : ∑ w : InfinitePlace F, (realEmb w t : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_sum, sum_realEmb_eq_trace, show t = t * 1 from (mul_one t).symm,
      ← Algebra.traceForm_apply, ← hm]
    simp
  rw [show Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w t : ℂ) =
      m * (2 * Real.pi * Complex.I) by rw [← Finset.mul_sum, htr]; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

omit [NumberField.IsTotallyReal F] in
/-- Every `x : F` has a positive integer multiple lying in `FractionalIdeal.dual ℤ ℚ 1`. -/
theorem exists_pos_nat_mul_mem_dual_one (x : F) :
    ∃ m : ℕ, 0 < m ∧ (m : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨⟨num, den⟩, hden_eq⟩ := IsLocalization.surj (𝓞 F)⁰ x
  let I : Ideal (𝓞 F) := Ideal.span {(den : 𝓞 F)}
  have hI_bot : I ≠ ⊥ := by simp [I]
  let m : ℕ := Ideal.absNorm I
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI_bot)
  have hm_mem : (m : 𝓞 F) ∈ I := Ideal.absNorm_mem I
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hm_mem
  have hmul : (m : F) * x = ((k * num : 𝓞 F) : F) := by
    have h1 := congrArg (algebraMap (𝓞 F) F) hk
    have h2 : (x : F) * ((den : 𝓞 F) : F) = (num : F) := hden_eq
    calc (m : F) * x = (((den : 𝓞 F) : F) * (k : F)) * x := by
          simpa [map_natCast, map_mul] using congrArg (· * x) h1
      _ = (k : F) * (x * ((den : 𝓞 F) : F)) := by ring
      _ = ((k * num : 𝓞 F) : F) := by rw [h2]; push_cast; ring
  exact ⟨m, hm_pos, FractionalIdeal.one_le_dual_one (A := ℤ) (K := ℚ) (L := F) <|
    hmul ▸ (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨k * num, rfl⟩⟩

omit [NumberField.IsTotallyReal F] in
/-- Common even positive modulus `M` clearing all cross-terms in `rmThetaAb (α + ζ)`. -/
theorem exists_coset_modulus_theta (e α u₀ u₁ : F) :
    ∃ M : ℕ, 0 < M ∧ 2 ∣ M ∧
      (4 * e * (M : F) * α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (4 * e * (M : F) * u₀ * α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (4 * e * (M : F) * u₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (2 * e * (M : F) ^ 2 * α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
  obtain ⟨m₁, hm₁, h₁⟩ := exists_pos_nat_mul_mem_dual_one (4 * e * α)
  obtain ⟨m₂, hm₂, h₂⟩ := exists_pos_nat_mul_mem_dual_one (4 * e * u₀ * α)
  obtain ⟨m₃, hm₃, h₃⟩ := exists_pos_nat_mul_mem_dual_one (4 * e * u₁)
  obtain ⟨m₄, hm₄, h₄⟩ := exists_pos_nat_mul_mem_dual_one (2 * e * α)
  let M : ℕ := 2 * m₁ * m₂ * m₃ * m₄
  have hsmul {k : ℕ} {z : F} (hz : z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      (k : F) * z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (k : F) * z = ((k : 𝓞 F) : F) * z by simp, ← Algebra.smul_def]
    exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hz
  refine ⟨M, by positivity, ⟨m₁ * m₂ * m₃ * m₄, by dsimp [M]; ring⟩,
    (by rw [show 4 * e * (M : F) * α = ((2 * m₂ * m₃ * m₄ : ℕ) : F) * ((m₁ : F) * (4 * e * α)) by
      dsimp [M]; push_cast; ring]; exact hsmul h₁),
    (by rw [show 4 * e * (M : F) * u₀ * α = ((2 * m₁ * m₃ * m₄ : ℕ) : F) * ((m₂ : F) * (4 * e * u₀ * α)) by
      dsimp [M]; push_cast; ring]; exact hsmul h₂),
    (by rw [show 4 * e * (M : F) * u₁ = ((2 * m₁ * m₂ * m₄ : ℕ) : F) * ((m₃ : F) * (4 * e * u₁)) by
      dsimp [M]; push_cast; ring]; exact hsmul h₃),
    (by rw [show 2 * e * (M : F) ^ 2 * α = ((4 * m₁ ^ 2 * m₂ ^ 2 * m₃ ^ 2 * m₄ : ℕ) : F) * ((m₄ : F) * (2 * e * α)) by
      dsimp [M]; push_cast; ring]; exact hsmul h₄)⟩

private lemma summable_exp_neg_quad_real {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ι → ℤ ↦ Real.exp (-c * ∑ i, (m i : ℝ) ^ 2)) := by
  classical
  let f : ℤ → ℝ := fun k ↦ Real.exp (-c * (k : ℝ) ^ 2)
  have hf1 : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hfabs : Summable (fun k : ℤ ↦ Real.exp (-c * |(k : ℝ)|)) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨hf1.congr fun k ↦ by simp [← Real.exp_natCast_mul, mul_comm],
       hf1.congr fun k ↦ by simp [← Real.exp_natCast_mul, mul_comm]⟩
  have hf : Summable f := Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (fun k ↦ Real.exp_le_exp.mpr <| mul_le_mul_of_nonpos_left
      (by rcases eq_or_ne k 0 with rfl | hk
          · simp
          · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
            nlinarith [sq_abs (k : ℝ)]) (neg_nonpos.mpr hc.le)) hfabs
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine summable_of_sum_le (c := (∑' k, f k) ^ Fintype.card ι)
    (fun m ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  let s : Finset ℤ := Finset.univ.biUnion fun i ↦ u.image (· i)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hm ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hm⟩)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq
    (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ k ↦ f k), Finset.prod_const,
      Finset.card_univ])).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)

/-- Absolute summability of the dual-lattice Gaussian sum for any fractional ideal `I`. -/
theorem summable_dual_gaussian (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {A : InfinitePlace F → ℂ}
    (hA : ∀ w, 0 < (-Complex.I * A w).re) (B : InfinitePlace F → ℂ) :
    Summable (fun ξ : (I : Submodule (𝓞 F) F) ↦
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((realEmb w (ξ : F) : ℂ) ^ 2 * A w + B w * (realEmb w (ξ : F) : ℂ)))) := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let b := basisOfFractionalIdeal F I
  let E := basisEmbRealEquiv I
  let Einv : (InfinitePlace F → ℝ) →L[ℝ] (ι → ℝ) :=
    ⟨E.symm.toLinearMap, E.symm.toLinearMap.continuous_of_finiteDimensional⟩
  let M : ℝ := ‖Einv‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun w ↦ Real.pi * (-Complex.I * A w).re / 2
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦
    div_pos (mul_pos Real.pi_pos (hA w)) two_pos
  let c : ℝ := δ / ((Fintype.card ι + 1 : ℝ) * M ^ 2)
  have hc : 0 < c := by positivity
  let S := ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
  let hx_span (ξ : S) : ∃ f : ι →₀ ℤ, f.sum (fun i r ↦ r • b i) = (ξ : F) :=
    Finsupp.mem_span_range_iff_exists_finsupp.mp ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mpr ξ.2)
  let coord : S → (ι → ℤ) := fun ξ i ↦ Classical.choose (hx_span ξ) i
  have hcoord_sum (ξ : S) : ∑ i, coord ξ i • b i = (ξ : F) := by
    simpa [Finsupp.sum_fintype, coord] using Classical.choose_spec (hx_span ξ)
  have hcoord_inj : Function.Injective coord := fun ξ₁ ξ₂ h ↦ Subtype.ext <| by rw [← hcoord_sum ξ₁, ← hcoord_sum ξ₂, h]
  let K₀ : ℝ := ∑ w : InfinitePlace F, (Real.pi * ‖B w‖) ^ 2 / (4 * δ)
  have hsum_dom : Summable (fun ξ : S ↦ Real.exp K₀ * Real.exp (-c * ∑ i, (coord ξ i : ℝ) ^ 2)) :=
    ((summable_exp_neg_quad_real (ι := ι) hc).comp_injective hcoord_inj).mul_left _
  refine Summable.of_norm_bounded hsum_dom fun ξ ↦ ?_
  have hnorm_v (i) : |(coord ξ i : ℝ)| ≤ ‖Einv‖ * ‖fun w : InfinitePlace F ↦ realEmb w (ξ : F)‖ := by
    have hv : (fun i ↦ (coord ξ i : ℝ)) = Einv (fun w ↦ realEmb w (ξ : F)) := by
      apply E.injective; ext w
      have hE : E (Einv (fun w' ↦ realEmb w' (ξ : F))) = fun w' ↦ realEmb w' (ξ : F) :=
        E.apply_symm_apply _
      rw [hE]
      change ∑ i, (coord ξ i : ℝ) * realEmb w (b i) = realEmb w (ξ : F)
      simpa [map_sum, zsmul_eq_mul] using congrArg (realEmb w) (hcoord_sum ξ)
    have hi : |(coord ξ i : ℝ)| ≤ ‖Einv (fun w ↦ realEmb w (ξ : F))‖ := by
      change ‖(fun j ↦ (coord ξ j : ℝ)) i‖ ≤ _
      rw [hv]; exact norm_le_pi_norm _ i
    exact hi.trans (Einv.le_opNorm _)
  have hsq : ∑ i, (coord ξ i : ℝ) ^ 2 ≤
      (Fintype.card ι : ℝ) * M ^ 2 * ∑ w : InfinitePlace F, (realEmb w (ξ : F)) ^ 2 := by
    have h1 (i) : (coord ξ i : ℝ) ^ 2 ≤ M ^ 2 * ∑ w : InfinitePlace F, (realEmb w (ξ : F)) ^ 2 := by
      have hb1 : |(coord ξ i : ℝ)| ≤ M * ‖fun w : InfinitePlace F ↦ realEmb w (ξ : F)‖ :=
        (hnorm_v i).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      have hb2 : ‖fun w : InfinitePlace F ↦ realEmb w (ξ : F)‖ ^ 2 ≤
          ∑ w : InfinitePlace F, (realEmb w (ξ : F)) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
          fun w ↦ Real.abs_le_sqrt (Finset.single_le_sum
            (f := fun w' : InfinitePlace F ↦ (realEmb w' (ξ : F)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w)))
          2).trans_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      calc (coord ξ i : ℝ) ^ 2 = |(coord ξ i : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ (M * ‖fun w : InfinitePlace F ↦ realEmb w (ξ : F)‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb1 2
        _ = M ^ 2 * ‖fun w : InfinitePlace F ↦ realEmb w (ξ : F)‖ ^ 2 := mul_pow _ _ 2
        _ ≤ M ^ 2 * ∑ w : InfinitePlace F, (realEmb w (ξ : F)) ^ 2 := mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
    exact (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ ↦ h1 i).trans_eq (by simp [mul_assoc])
  have hc_sq : -c * ∑ i, (coord ξ i : ℝ) ^ 2 ≥ -δ * ∑ w : InfinitePlace F, (realEmb w (ξ : F)) ^ 2 := by
    have hM2 : 0 < (Fintype.card ι + 1 : ℝ) * M ^ 2 := by positivity
    have hsq' : ∑ i, (coord ξ i : ℝ) ^ 2 ≤
        (Fintype.card ι + 1 : ℝ) * M ^ 2 * ∑ w : InfinitePlace F, (realEmb w (ξ : F)) ^ 2 :=
      hsq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hmul : c * ∑ i, (coord ξ i : ℝ) ^ 2 ≤ δ * ∑ w : InfinitePlace F, (realEmb w (ξ : F)) ^ 2 :=
      (mul_le_mul_of_nonneg_left hsq' hc.le).trans_eq (by dsimp only [c]; field_simp [hM2.ne'])
    linarith
  have hre : (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((realEmb w (ξ : F) : ℂ) ^ 2 * A w + B w * (realEmb w (ξ : F) : ℂ))).re =
      ∑ w : InfinitePlace F, (-Real.pi * (-Complex.I * A w).re * (realEmb w (ξ : F)) ^ 2 -
        Real.pi * (B w).im * realEmb w (ξ : F)) := by
    rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]; ring
  have hpw (w : InfinitePlace F) :
      -Real.pi * (-Complex.I * A w).re * (realEmb w (ξ : F)) ^ 2 -
          Real.pi * (B w).im * realEmb w (ξ : F) ≤
        (Real.pi * ‖B w‖) ^ 2 / (4 * δ) - δ * (realEmb w (ξ : F)) ^ 2 := by
    have hδw : 2 * δ ≤ Real.pi * (-Complex.I * A w).re := by
      have := Finset.inf'_le (fun w' ↦ Real.pi * (-Complex.I * A w').re / 2) (Finset.mem_univ w)
      linarith
    have hbw : -(Real.pi * (B w).im * realEmb w (ξ : F)) ≤ Real.pi * ‖B w‖ * |realEmb w (ξ : F)| :=
      (neg_le_abs _).trans <| by
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        gcongr; exact Complex.abs_im_le_norm (B w)
    have hcsq : Real.pi * ‖B w‖ * |realEmb w (ξ : F)| - δ * (realEmb w (ξ : F)) ^ 2 ≤
        (Real.pi * ‖B w‖) ^ 2 / (4 * δ) := by
      rw [← sq_abs (realEmb w (ξ : F)), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (2 * δ * |realEmb w (ξ : F)| - Real.pi * ‖B w‖)]
    have h1 : 2 * δ * (realEmb w (ξ : F)) ^ 2 ≤
        Real.pi * (-Complex.I * A w).re * (realEmb w (ξ : F)) ^ 2 :=
      mul_le_mul_of_nonneg_right hδw (sq_nonneg _)
    linarith
  rw [Complex.norm_exp, ← Real.exp_add, hre]
  refine Real.exp_le_exp.mpr ?_
  calc ∑ w, (-Real.pi * (-Complex.I * A w).re * (realEmb w (ξ : F)) ^ 2 -
          Real.pi * (B w).im * realEmb w (ξ : F))
      ≤ ∑ w, ((Real.pi * ‖B w‖) ^ 2 / (4 * δ) - δ * (realEmb w (ξ : F)) ^ 2) :=
        Finset.sum_le_sum fun w _ ↦ hpw w
    _ = K₀ + (-δ * ∑ w, (realEmb w (ξ : F)) ^ 2) := by
        simp only [K₀, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    _ ≤ K₀ + (-c * ∑ i, (coord ξ i : ℝ) ^ 2) := by linarith

/-- Exact coset-Poisson identity for `rmThetaAb e 4 u₀ u₁ (α + ζ)`. -/
theorem rmThetaAb_coset_poisson {e : F} (he : NumberField.IsTotallyPositive e)
    {M : ℕ} (hM : 0 < M) (u₀ u₁ α : F)
    (hM1 : 4 * e * (M : F) * α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hM2 : 4 * e * (M : F) * u₀ * α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hM3 : 4 * e * (M : F) * u₁ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hM4 : 2 * e * (M : F) ^ 2 * α ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ζ τ : HilbertHalfSpace F)
    (hτ : ∀ w, (τ w : ℂ) = (realEmb w α : ℂ) + (ζ w : ℂ))
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hJ : (J : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M : 𝓞 F)})] :
    let 𝔐 : Ideal (𝓞 F) := Ideal.span {(M : 𝓞 F)}
    rmThetaAb e 4 u₀ u₁ τ =
      ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) *
          Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
        (∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
        ∑' ξ : (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          (∑ q : 𝓞 F ⧸ 𝔐,
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (((4 : ℝ) * realEmb w e : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + u₀) : ℂ) ^ 2 *
                  (realEmb w α : ℂ) +
                ((8 : ℝ) * realEmb w e : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + u₀) : ℂ) *
                  (realEmb w u₁ : ℂ) +
                2 * (realEmb w (ξ : F) : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + u₀) : ℂ)))) *
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w (ξ : F) : ℂ) ^ 2 / ((4 : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ))) := by
  let 𝔐 : Ideal (𝓞 F) := Ideal.span {(M : 𝓞 F)}
  change rmThetaAb e 4 u₀ u₁ τ = _
  have hM0 : (M : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let f_coset : (𝓞 F ⧸ 𝔐) × 𝓞 F → 𝓞 F := fun p ↦ Quotient.out p.1 + (M : 𝓞 F) * p.2
  have hf_bij : Function.Bijective f_coset := by
    refine ⟨fun ⟨q₁, y₁⟩ ⟨q₂, y₂⟩ h ↦ ?_, fun x ↦ ?_⟩
    · have hq : q₁ = q₂ := by
        have hm : Ideal.Quotient.mk 𝔐 (f_coset (q₁, y₁)) = Ideal.Quotient.mk 𝔐 (f_coset (q₂, y₂)) :=
          congrArg (Ideal.Quotient.mk 𝔐) h
        have hmul_mem : (M : 𝓞 F) * y₁ ∈ 𝔐 := 𝔐.mul_mem_right y₁ (Ideal.subset_span rfl)
        have hmul_mem2 : (M : 𝓞 F) * y₂ ∈ 𝔐 := 𝔐.mul_mem_right y₂ (Ideal.subset_span rfl)
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hmul_mem, add_zero] at hm
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hmul_mem2, add_zero] at hm
        exact (Quotient.out_eq q₁).symm.trans (hm.trans (Quotient.out_eq q₂))
      subst hq
      have hy : y₁ = y₂ := mul_left_cancel₀ hM0 (add_left_cancel h)
      rw [hy]
    · let q := Ideal.Quotient.mk 𝔐 x
      have hdiff : x - Quotient.out q ∈ 𝔐 :=
        Ideal.Quotient.eq.mp (Quotient.out_eq q).symm
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hdiff
      exact ⟨(q, y), by dsimp [f_coset]; linear_combination -hy⟩
  let eqv_p := Equiv.ofBijective f_coset hf_bij
  let eqv_J : 𝓞 F ≃ (J : Submodule (𝓞 F) F) :=
    Equiv.ofBijective
      (fun y ↦ ⟨(M : F) * (y : F), by
        rw [FractionalIdeal.mem_coeToSubmodule, hJ, FractionalIdeal.mem_spanSingleton]
        exact ⟨y, by rw [Algebra.smul_def, mul_comm]⟩⟩)
      ⟨fun y₁ y₂ h ↦ IsFractionRing.injective (𝓞 F) F <|
          mul_left_cancel₀ (Nat.cast_ne_zero.mpr hM.ne') (congrArg Subtype.val h),
       fun ⟨v, hv⟩ ↦ by
         have hv' : v ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) := hJ ▸ hv
         rw [FractionalIdeal.mem_spanSingleton] at hv'
         obtain ⟨y, hy⟩ := hv'
         exact ⟨y, Subtype.ext (by simp [← hy, Algebra.smul_def, mul_comm])⟩⟩
  have hsum_full : Summable (fun p : (𝓞 F ⧸ 𝔐) × 𝓞 F ↦
      rmThetaTerm e 4 τ u₀ (fun w ↦ (realEmb w u₁ : ℂ)) (eqv_p p)) :=
    (summable_rmThetaTerm he (by norm_num) τ u₀ _).comp_injective eqv_p.injective
  rw [rmThetaAb, rmClassicalTheta, ← eqv_p.tsum_eq,
    Summable.tsum_prod' hsum_full (fun q ↦ hsum_full.comp_injective (fun y₁ y₂ h ↦ by
      simpa using h)), tsum_fintype]
  have hper_q (q : 𝓞 F ⧸ 𝔐) :
      (∑' y : 𝓞 F, rmThetaTerm e 4 τ u₀ (fun w ↦ (realEmb w u₁ : ℂ)) (eqv_p (q, y))) =
        ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) *
            Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹ *
          (∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w e : ℂ) * (ζ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
          ∑' ξ : (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (((4 : ℝ) * realEmb w e : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + u₀) : ℂ) ^ 2 *
                  (realEmb w α : ℂ) +
                ((8 : ℝ) * realEmb w e : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + u₀) : ℂ) *
                  (realEmb w u₁ : ℂ) +
                2 * (realEmb w (ξ : F) : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + u₀) : ℂ))) *
            Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              (realEmb w (ξ : F) : ℂ) ^ 2 / ((4 : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ))) := by
    let q₀ : F := (Quotient.out q : 𝓞 F)
    let P_q : ℂ := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((4 : ℝ) * realEmb w e : ℂ) * (realEmb w (q₀ + u₀) : ℂ) ^ 2 * (realEmb w α : ℂ) +
        ((8 : ℝ) * realEmb w e : ℂ) * (realEmb w (q₀ + u₀) : ℂ) * (realEmb w u₁ : ℂ)))
    have hterm (y : 𝓞 F) :
        rmThetaTerm e 4 τ u₀ (fun w ↦ (realEmb w u₁ : ℂ)) (eqv_p (q, y)) =
          P_q * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((4 : ℝ) * realEmb w e : ℂ) *
              (realEmb w ((eqv_J y : F) + (q₀ + u₀)) : ℂ) ^ 2 * (ζ w : ℂ)) := by
      let δ_y : F := 2 * e * (M : F) ^ 2 * α * ((y : F) ^ 2) +
        4 * e * (M : F) * α * (q₀ * (y : F)) +
        4 * e * (M : F) * u₀ * α * (y : F) +
        4 * e * (M : F) * u₁ * (y : F)
      have hδ_dual : δ_y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have hsm {x : F} (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
            (a : 𝓞 F) : x * (a : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [mul_comm, ← Algebra.smul_def]
          exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem a hx
        exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)).val.add_mem
          ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)).val.add_mem
            ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)).val.add_mem
              (by rw [show (y : F) ^ 2 = ((y ^ 2 : 𝓞 F) : F) by simp]; exact hsm hM4 (y ^ 2))
              (by rw [show q₀ * (y : F) = ((Quotient.out q * y : 𝓞 F) : F) by simp [q₀]]
                  exact hsm hM1 (Quotient.out q * y)))
            (hsm hM2 y))
          (hsm hM3 y)
      rw [rmThetaTerm]
      conv_rhs => rw [← mul_one (_ * _), ← exp_pi_I_two_trace_eq_one' hδ_dual, mul_assoc,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hcoe_p : ((eqv_p (q, y) : 𝓞 F) : F) = q₀ + (M : F) * (y : F) := by
        change (((Quotient.out q + (M : 𝓞 F) * y : 𝓞 F) : F)) = _; simp [q₀]
      have hcoe_J : (eqv_J y : F) = (M : F) * (y : F) := rfl
      rw [hcoe_p, hcoe_J, ← mul_add, ← mul_add]
      congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hτ w]; simp only [δ_y, map_add, map_mul, map_pow, map_natCast, map_ofNat,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.ofReal_ofNat]; ring
    have hpois := fractionalIdeal_gaussian_poisson J he (n := 4) (by norm_num) ζ (q₀ + u₀)
    have h4C : (((4 : ℕ) : ℝ) : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [h4C] at hpois
    have hsum_y : (∑' y : 𝓞 F, rmThetaTerm e 4 τ u₀ (fun w ↦ (realEmb w u₁ : ℂ)) (eqv_p (q, y))) =
        P_q * ∑' z : (J : Submodule (𝓞 F) F), Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((4 : ℝ) * realEmb w e : ℂ) * (realEmb w ((z : F) + (q₀ + u₀)) : ℂ) ^ 2 * (ζ w : ℂ)) := by
      rw [← eqv_J.tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun y ↦ hterm y
    rw [hsum_y, hpois]
    rw [show ∀ a b c : ℂ, P_q * (a * b * c) = a * b * (P_q * c) from fun _ _ _ ↦ by ring,
      ← tsum_mul_left]
    congr 2; ext ξ
    dsimp only [P_q]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [← mul_add, ← mul_add]; congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by dsimp [q₀]; ring
  simp_rw [hper_q, ← Finset.mul_sum]
  congr 1
  have hsumm_q (q : 𝓞 F ⧸ 𝔐) : Summable (fun ξ : (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ↦
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (((4 : ℝ) * realEmb w e : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + u₀) : ℂ) ^ 2 * (realEmb w α : ℂ) +
          ((8 : ℝ) * realEmb w e : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + u₀) : ℂ) * (realEmb w u₁ : ℂ) +
          2 * (realEmb w (ξ : F) : ℂ) * (realEmb w (((Quotient.out q : 𝓞 F) : F) + u₀) : ℂ))) *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (ξ : F) : ℂ) ^ 2 / ((4 : ℝ) * realEmb w e : ℂ) * (-1 / (ζ w : ℂ)))) := by
    let q₀ : F := (Quotient.out q : 𝓞 F)
    let P₀ : ℂ := Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (((4 : ℝ) * realEmb w e : ℂ) * (realEmb w (q₀ + u₀) : ℂ) ^ 2 * (realEmb w α : ℂ) +
        ((8 : ℝ) * realEmb w e : ℂ) * (realEmb w (q₀ + u₀) : ℂ) * (realEmb w u₁ : ℂ)))
    have hA : ∀ w, 0 < (-Complex.I * ((-1 / (ζ w : ℂ)) / ((4 : ℝ) * realEmb w e : ℂ))).re := fun w ↦ by
      have hew : 0 < (4 : ℝ) * realEmb w e := mul_pos (by norm_num)
        (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
      have hzim : 0 < (-1 / (ζ w : ℂ)).im := by
        simpa [neg_div, Complex.neg_im, one_div, Complex.inv_im] using
          div_pos (ζ w).im_pos (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero (ζ w)))
      have hre : (-Complex.I * ((-1 / (ζ w : ℂ)) / ((4 : ℝ) * realEmb w e : ℂ))).re =
          (-1 / (ζ w : ℂ)).im / ((4 : ℝ) * realEmb w e) := by
        have hc : ((4 : ℝ) * realEmb w e : ℂ) = (((4 * realEmb w e : ℝ) : ℂ)) := by push_cast; rfl
        rw [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im, hc,
          Complex.div_ofReal_im]; ring
      exact hre ▸ div_pos hzim hew
    have hs := (summable_dual_gaussian (Units.mk0 _ (FractionalIdeal.dual_ne_zero ℤ ℚ J.ne_zero))
      hA (fun w ↦ 2 * (realEmb w (q₀ + u₀) : ℂ))).mul_left P₀
    refine hs.congr fun ξ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [← mul_add, ← mul_add]; congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by dsimp [q₀]; ring
  exact ((Summable.tsum_finsetSum (fun q _ ↦ hsumm_q q)).symm).trans (tsum_congr fun ξ ↦ (Finset.sum_mul Finset.univ _ _).symm)

end CosetPoisson
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
