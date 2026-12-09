module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
public import Mathlib.RingTheory.DedekindDomain.Different
import Lib.HilbertModularForms.Analytic.FourierTorus
import Lib.HilbertModularForms.Eisenstein.Analytic.InnerLatticeSum
import Lib.TateThesis.LatticePoisson
import Lib.TateThesis.TraceDualLattice
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.TypeStar

/-! Lattice Poisson summation for `innerLatticeSum` (`Shimura 1978 Prop 3.4`). -/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology FourierTransform RealInnerProductSpace ContDiff

namespace Lib.HilbertModularForms

section NonSchwartzPoisson

open GroundTheory.Global GroundTheory.Global.LatticePoisson Module Set

private def per {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (f : E → ℂ) (x : E) : ℂ :=
  ∑' ℓ : L, f (x + ℓ)

private theorem lattice_poisson_of_summable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : E → ℂ) (hfc : Continuous f) (hfi : Integrable f)
    (hfper : Continuous (per L f)) (hfdual : Summable fun μ : dualLattice L => 𝓕 f μ) (a : E) :
    ∑' ℓ : L, f (ℓ + a) = (ZLattice.covolume L : ℂ)⁻¹ *
      ∑' μ : dualLattice L, 𝓕 f μ * Complex.exp (2 * Real.pi * Complex.I * ⟪(μ : E), a⟫) := by
  classical
  let b := Free.chooseBasis ℤ L; let ι := Free.ChooseBasisIndex ℤ L
  have hper_add : ∀ (x : E) {v : E}, v ∈ L → per L f (x + v) = per L f x := fun x {v} hv => by
    unfold per; rw [← (Equiv.addLeft (⟨v, hv⟩ : L)).tsum_eq (fun ℓ : L => f (x + ℓ))]; simp [add_assoc]
  let perCoord : C(ι → ℝ, ℂ) := ⟨fun x => per L f ((b.ofZLatticeBasis ℝ L).equivFun.symm x), hfper.comp (LinearMap.continuous_of_finiteDimensional _)⟩
  have hfac : Function.FactorsThrough perCoord (toTorus (ι := ι)) := fun x y hxy => by
    have hex : ∀ i, ∃ k : ℤ, y i = x i + k := fun i => by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (congrFun hxy i))
      exact ⟨k, by simp only [zsmul_eq_mul, mul_one] at hk; linarith⟩
    choose k hk using hex
    have hmem : (b.ofZLatticeBasis ℝ L).equivFun.symm (fun i => (k i : ℝ)) ∈ L := by
      rw [Basis.equivFun_symm_apply]; exact Submodule.sum_mem _ fun i _ => by rw [Int.cast_smul_eq_zsmul]; exact zsmul_mem (basis_mem b i) _
    change per L f ((b.ofZLatticeBasis ℝ L).equivFun.symm x) = per L f ((b.ofZLatticeBasis ℝ L).equivFun.symm y)
    rw [show y = x + fun i => (k i : ℝ) from funext fun i => by simp [hk], (b.ofZLatticeBasis ℝ L).equivFun.symm.map_add, hper_add _ hmem]
  let perTorus : C(UnitAddTorus ι, ℂ) := isQuotientMap_toTorus.lift perCoord hfac
  have hpt : ∀ x : ι → ℝ, perTorus (toTorus x) = per L f ((b.ofZLatticeBasis ℝ L).equivFun.symm x) :=
    fun x => DFunLike.congr_fun (isQuotientMap_toTorus.lift_comp perCoord hfac) x
  have hint_dom : ∀ {μ : E}, μ ∈ dualLattice L →
      ∫ y in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L), (𝐞 (-⟪y, μ⟫) : ℂ) * ∑' ℓ : L, f (y + ℓ) = 𝓕 f μ := fun {μ} hμ => by
    have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
    have : VAddInvariantMeasure L E volume := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
    have hD := ZLattice.isAddFundamentalDomain b (volume : Measure E); set D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
    have hphase : ∀ (ℓ : L) (y : E), (𝐞 (-⟪(ℓ : E) + y, μ⟫) : ℂ) = 𝐞 (-⟪y, μ⟫) := fun ℓ y => by
      obtain ⟨k, hk⟩ := (mem_dualLattice.mp hμ) ℓ ℓ.2
      rw [inner_add_left, real_inner_comm, hk, neg_add, add_comm, ← Int.cast_neg, fourierChar_add_intCast]
    have hmeas : ∀ ℓ : L, AEStronglyMeasurable (fun y => (𝐞 (-⟪y, μ⟫) : ℂ) * f (ℓ + y)) (volume.restrict D) := fun ℓ =>
      ((by fun_prop : Continuous fun y : E => (𝐞 (-⟪y, μ⟫) : ℂ)).mul (hfc.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    have hfin : ∑' ℓ : L, ∫⁻ y in D, ‖(𝐞 (-⟪y, μ⟫) : ℂ) * f (ℓ + y)‖ₑ ≠ ⊤ := by
      simp_rw [eNorm_mul, ← ofReal_norm (𝐞 _ : ℂ), Circle.norm_coe, ENNReal.ofReal_one, one_mul]
      have h2 := hD.lintegral_eq_tsum' (fun y => ‖f y‖ₑ); rw [← (Equiv.neg L).tsum_eq] at h2
      simp only [Equiv.neg_apply, neg_neg, Submodule.vadd_def, vadd_eq_add] at h2; rw [← h2]; exact hfi.2.ne
    rw [Real.fourier_eq]; simp_rw [Circle.smul_def, smul_eq_mul]
    rw [hD.integral_eq_tsum'' _ (by simpa [Circle.smul_def] using (Real.fourierIntegral_convergent_iff (μ := volume) μ).mpr hfi)]
    simp only [Submodule.vadd_def, vadd_eq_add, hphase]; rw [← integral_tsum hmeas hfin]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [← tsum_mul_left]; exact tsum_congr fun ℓ => by rw [add_comm y])
  have hmfc : ∀ m : ι → ℤ, UnitAddTorus.mFourierCoeff perTorus m = (ZLattice.covolume L)⁻¹ • 𝓕 f (dualPt b m) := fun m => by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ m 0]
    simp_rw [show ∀ x : ι → ℝ, UnitAddTorus.mFourier (-m) (fun i => (x i : UnitAddCircle)) • perTorus (fun i => (x i : UnitAddCircle)) =
        (𝐞 (-⟪(b.ofZLatticeBasis ℝ L).equivFun.symm x, dualPt b m⟫) : ℂ) * ∑' ℓ : L, f ((b.ofZLatticeBasis ℝ L).equivFun.symm x + ℓ) from fun x => by
      rw [show (fun i => (x i : UnitAddCircle)) = toTorus x from rfl, mFourier_toTorus, hpt, smul_eq_mul, inner_equivFun_symm_dualPt]
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, per]; rw [← Finset.sum_neg_distrib]]
    have hae : {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} =ᵐ[volume] {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} := by
      rw [show {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} = Set.pi univ (fun i => Ioc ((0 : ι → ℝ) i) ((1 : ι → ℝ) i)) from by ext; simp,
          show {x : ι → ℝ | ∀ i, x i ∈ Ico (0 : ℝ) 1} = Set.pi univ (fun i => Ico ((0 : ι → ℝ) i) ((1 : ι → ℝ) i)) from by ext; simp]
      exact Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm
    rw [setIntegral_congr_set hae, setIntegral_cube b (fun y => (𝐞 (-⟪y, dualPt b m⟫) : ℂ) * ∑' ℓ : L, f (y + ℓ)), hint_dom (dualPt_mem b m)]
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    ((((LatticePoisson.dualEquiv b).summable_iff.mpr hfdual).const_smul (ZLattice.covolume L)⁻¹).congr fun m => by rw [hmfc]; rfl)
    (toTorus ((b.ofZLatticeBasis ℝ L).equivFun a))
  rw [hpt, LinearEquiv.symm_apply_apply] at h
  have hsum2 : HasSum (fun μ : dualLattice L => (ZLattice.covolume L : ℂ)⁻¹ * (𝓕 f μ * Complex.exp (2 * Real.pi * Complex.I * ⟪(μ : E), a⟫))) (per L f a) := by
    rw [← (LatticePoisson.dualEquiv b).hasSum_iff]; convert h using 1; ext m
    have hin : ⟪dualPt b m, a⟫ = ∑ i, (m i : ℝ) * (b.ofZLatticeBasis ℝ L).equivFun a i := by
      rw [real_inner_comm, ← inner_equivFun_symm_dualPt b, LinearEquiv.symm_apply_apply]
    simp only [Function.comp_apply, coe_dualEquiv, hmfc, mFourier_toTorus, hin, smul_eq_mul, Complex.real_smul, Complex.ofReal_inv,
      Real.fourierChar_apply, mul_assoc]
    congr 3; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  rw [show (∑' ℓ : L, f (ℓ + a)) = per L f a from tsum_congr fun ℓ => congrArg f (add_comm _ _), ← hsum2.tsum_eq, tsum_mul_left]

end NonSchwartzPoisson

section XiDecay

private def xiKernel (k : ℤ) (s : ℂ) (y x : ℝ) : ℂ :=
  ((x : ℂ) + (y : ℂ) * Complex.I) ^ (-k) * (((x ^ (2 : ℕ) + y ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s))

private theorem continuous_xiKernel (k : ℤ) (s : ℂ) {y : ℝ} (hy : y ≠ 0) : Continuous (xiKernel k s y) :=
  (Continuous.zpow₀ (by fun_prop) _ fun x => Or.inl fun h => hy (by simpa using congrArg Complex.im h)).mul
    (Continuous.cpow (by fun_prop) continuous_const fun x => Or.inl (by simp only [Complex.ofReal_re]; positivity))

private theorem integrable_xiKernel (k : ℤ) (s : ℂ) {y : ℝ} (hy : y ≠ 0) (hs : 1 < 2 * s.re + (k : ℝ)) : Integrable (xiKernel k s y) := by
  set σ : ℝ := 2 * s.re + (k : ℝ)
  refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (by simpa using hs)).const_mul ((1 + |y|⁻¹) ^ σ)).mono'
    (continuous_xiKernel k s hy).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  set ζ : ℂ := (x : ℂ) + (y : ℂ) * Complex.I; have hζ : ζ ≠ 0 := fun h => hy (by simpa [ζ] using congrArg Complex.im h)
  have hnsq : ‖ζ‖ ^ (2 : ℕ) = x ^ (2 : ℕ) + y ^ (2 : ℕ) := by simpa [ζ, Complex.sq_norm] using Complex.normSq_add_mul_I x y
  rw [show ‖xiKernel k s y x‖ = ‖ζ‖ ^ (-σ) from by simpa [xiKernel, ζ, hnsq, show -(2 * s.re + (k : ℝ)) = -σ from rfl] using norm_eisTerm_factor_eq (k := k) (s := s) hζ]
  have hxle : |x| ≤ ‖ζ‖ := by simpa [ζ] using Complex.abs_re_le_norm ζ
  have hyle : |y| ≤ ‖ζ‖ := by simpa [ζ] using Complex.abs_im_le_norm ζ
  have h1 : 1 + ‖x‖ ≤ (1 + |y|⁻¹) * ‖ζ‖ := by
    rw [Real.norm_eq_abs]; calc 1 + |x| = |y|⁻¹ * |y| + |x| := by rw [inv_mul_cancel₀ (abs_ne_zero.mpr hy)]
      _ ≤ |y|⁻¹ * ‖ζ‖ + ‖ζ‖ := by gcongr
      _ = (1 + |y|⁻¹) * ‖ζ‖ := by ring
  have hr := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -σ ≤ 0); rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at hr
  calc ‖ζ‖ ^ (-σ) = (1 + |y|⁻¹) ^ σ * ((1 + |y|⁻¹) ^ (-σ) * ‖ζ‖ ^ (-σ)) := by rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (1 + |y|⁻¹) ^ σ * (1 + ‖x‖) ^ (-σ) := by gcongr

private theorem norm_xiIntegral_le (k : ℤ) (s : ℂ) {y : ℝ} (hy : y ≠ 0) (hs : 1 < 2 * s.re + (k : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖xiIntegral k s y t‖ ≤ C * (1 + t ^ 2)⁻¹ := by
  set f := xiKernel k s y
  let q : ℝ → ℂ := fun x => (-k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹ - s * ((2 * x / (x ^ 2 + y ^ 2) : ℝ) : ℂ)
  let q' : ℝ → ℂ := fun x => (k : ℂ) * (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹ - s * ((2 * (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 : ℝ) : ℂ)
  have hζ : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * Complex.I ≠ 0 := fun x h => hy (by simpa using congrArg Complex.im h)
  have hr : ∀ x : ℝ, x ^ 2 + y ^ 2 ≠ 0 := fun x => by positivity
  have hhr : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := fun x => by convert (hasDerivAt_pow 2 x).add_const (y ^ 2) using 1; ring
  have hz : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x := fun x => by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  have hdf : ∀ x : ℝ, HasDerivAt f (f x * q x) x := fun x => by
    have h1 := (hasDerivAt_zpow (-k) ((x : ℂ) + (y : ℂ) * Complex.I) (Or.inl (hζ x))).scomp x (hz x)
    have heq : ∀ t : ℝ, ((t ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s) = Complex.exp (-s * (Real.log (t ^ 2 + y ^ 2) : ℂ)) :=
      fun t => by rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hr t)), ← Complex.ofReal_log (by positivity), mul_comm]
    have hclog := (((Real.hasDerivAt_log (hr x)).comp x (hhr x)).ofReal_comp).congr_deriv (by push_cast; ring : _ = ((2 * x / (x ^ 2 + y ^ 2) : ℝ) : ℂ))
    have h2 : HasDerivAt (fun t : ℝ => ((t ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s)) (((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ (-s) * (-s * ((2 * x / (x ^ 2 + y ^ 2) : ℝ) : ℂ))) x :=
      (((Complex.hasDerivAt_exp _).scomp x (hclog.const_mul (-s))).congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
        (by dsimp only [Function.comp_apply]; rw [← heq x]; simp; ring)
    exact (h1.mul h2).congr_deriv (by dsimp only [Function.comp_apply, f, xiKernel, q]; rw [smul_eq_mul, one_mul, Int.cast_neg, sub_eq_add_neg, zpow_add₀ (hζ x), zpow_neg_one]; ring)
  have hdq : ∀ x : ℝ, HasDerivAt q (q' x) x := fun x =>
    (by convert (((hz x).inv (hζ x)).const_mul (-k : ℂ)) using 1; ring : HasDerivAt (fun t : ℝ => (-k : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I)⁻¹) _ x).sub
      ((((hasDerivAt_id x).const_mul 2).div (hhr x) (hr x)).congr_deriv (by simp [id_eq]; ring) |>.ofReal_comp.const_mul s)
  have hderiv_f : deriv f = fun x => f x * q x := funext fun x => (hdf x).deriv
  have hdf' : ∀ x : ℝ, HasDerivAt (deriv f) (f x * (q x ^ 2 + q' x)) x := fun x => by rw [hderiv_f]; convert (hdf x).mul (hdq x) using 1; ring
  have hcont_q : Continuous q := (continuous_const.mul (Continuous.inv₀ (f := fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) (by fun_prop) hζ)).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) hr)))
  have hcont_q' : Continuous q' := (continuous_const.mul (Continuous.inv₀ (f := fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2) (by fun_prop)
    fun x => pow_ne_zero 2 (hζ x))).sub (continuous_const.mul (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop) fun x => pow_ne_zero 2 (hr x))))
  have hcd : ContDiff ℝ 2 f := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hdf x).differentiableAt, by simp, contDiff_one_iff_deriv.mpr ⟨fun x => (hdf' x).differentiableAt, ?_⟩⟩
    rw [show deriv (deriv f) = fun x => f x * (q x ^ 2 + q' x) from funext fun x => (hdf' x).deriv]; exact (continuous_xiKernel k s hy).mul ((hcont_q.pow 2).add hcont_q')
  set M₁ : ℝ := |(k : ℝ)| * |y|⁻¹ + ‖s‖ * (2 * |y|⁻¹); set M₂ : ℝ := |(k : ℝ)| * (y ^ 2)⁻¹ + ‖s‖ * (2 * (y ^ 2)⁻¹)
  have hypos : 0 < |y| := abs_pos.mpr hy; have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
  have hqM : ∀ x : ℝ, ‖q x‖ ≤ M₁ := fun x => by
    have hinv : ‖((x : ℂ) + (y : ℂ) * Complex.I)⁻¹‖ ≤ |y|⁻¹ := by rw [norm_inv]; exact inv_anti₀ hypos (by simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I))
    have hrat : |2 * x / (x ^ 2 + y ^ 2)| ≤ 2 * |y|⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : 0 < x ^ 2 + y ^ 2), div_le_iff₀ (by positivity)]
      have h1 : 2 * |x| * |y| ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
      rw [abs_mul, abs_of_pos two_pos]; nlinarith [inv_mul_cancel₀ hypos.ne', inv_nonneg.mpr hypos.le]
    have hsub := norm_sub_le ((-k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) (s * ((2 * x / (x ^ 2 + y ^ 2) : ℝ) : ℂ))
    simp only [norm_mul, norm_neg, Complex.norm_intCast, Complex.norm_real] at hsub; exact hsub.trans (by dsimp [M₁]; gcongr)
  have hq'M : ∀ x : ℝ, ‖q' x‖ ≤ M₂ := fun x => by
    have hζ2 : y ^ 2 ≤ ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
      have := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at this
      nlinarith [abs_nonneg y, sq_abs y]
    have hinv2 : ‖(((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹‖ ≤ (y ^ 2)⁻¹ := by rw [norm_inv, norm_pow]; exact inv_anti₀ hy2 hζ2
    have hrat2 : |2 * (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2| ≤ 2 * (y ^ 2)⁻¹ := by
      have hnum : |2 * (y ^ 2 - x ^ 2)| ≤ 2 * (x ^ 2 + y ^ 2) := by
        rw [abs_mul, abs_of_pos two_pos]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [sq_nonneg x, sq_nonneg y], by linarith [sq_nonneg x, sq_nonneg y]⟩) two_pos.le
      rw [abs_div, abs_of_pos (sq_pos_of_pos (by positivity : 0 < x ^ 2 + y ^ 2))]
      calc |2 * (y ^ 2 - x ^ 2)| / (x ^ 2 + y ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) / (x ^ 2 + y ^ 2) ^ 2 := by gcongr
        _ = 2 * (x ^ 2 + y ^ 2)⁻¹ := by field_simp
        _ ≤ 2 * (y ^ 2)⁻¹ := by gcongr; exact le_add_of_nonneg_left (sq_nonneg x)
    have hsub := norm_sub_le ((k : ℂ) * (((x : ℂ) + (y : ℂ) * Complex.I) ^ 2)⁻¹) (s * ((2 * (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 : ℝ) : ℂ))
    simp only [norm_mul, Complex.norm_intCast, Complex.norm_real] at hsub; exact hsub.trans (by dsimp [M₂]; gcongr)
  have hf0 : Integrable f := integrable_xiKernel k s hy hs
  have hiter : ∀ m ≤ 2, Integrable (iteratedDeriv m f) := fun m hm => by
    interval_cases m
    · simpa using hf0
    · rw [iteratedDeriv_one, hderiv_f]; exact (hf0.norm.const_mul M₁).mono' ((continuous_xiKernel k s hy).mul hcont_q).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, mul_comm M₁]; exact mul_le_mul_of_nonneg_left (hqM x) (norm_nonneg _))
    · rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (deriv f) = fun x => f x * (q x ^ 2 + q' x) from funext fun x => (hdf' x).deriv]
      exact (hf0.norm.const_mul (M₁ ^ 2 + M₂)).mono' ((continuous_xiKernel k s hy).mul ((hcont_q.pow 2).add hcont_q')).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [norm_mul, mul_comm (M₁ ^ 2 + M₂)]; exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
            (add_le_add ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hqM x) 2)) (hq'M x))) (norm_nonneg _))
  refine ⟨(∫ v, ‖f v‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ v, ‖iteratedDeriv 2 f v‖, by positivity, fun t => ?_⟩
  have hbd := Real.one_add_sq_mul_norm_fourier_le hcd hiter t
  rw [show 𝓕 f t = xiIntegral k s y t from by
    rw [Real.fourier_real_eq_integral_exp_smul]; exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only; rw [smul_eq_mul, mul_comm (Complex.exp _)]; simp only [f, xiKernel]; congr 2; push_cast; ring)] at hbd
  exact ((le_div_iff₀' (by positivity : 0 < 1 + t ^ 2)).mpr hbd).trans_eq (div_eq_mul_inv _ _)

end XiDecay

section TotallyRealPoisson

open GroundTheory.Global NumberField.mixedEmbedding

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private theorem prod_xiIntegral_eq_mixedFourier {k : ℤ} {s : ℂ} {u t : F} (z : HilbertHalfSpace F) :
    (∏ w : InfinitePlace F, xiIntegral k s (realEmb w u * (z w).im) (realEmb w t)) =
      mixedFourier F (fun x : mixedSpace F =>
        ∏ w : InfinitePlace F, xiKernel k s (realEmb w u * (z w).im) (x.1 ⟨w, IsTotallyReal.isReal w⟩))
        (mixedEmbedding F t) := by
  classical
  have hempty : IsEmpty {w : InfinitePlace F // w.IsComplex} := ⟨fun w => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)⟩
  let eR : InfinitePlace F ≃ {w : InfinitePlace F // w.IsReal} := ⟨fun w => ⟨w, IsTotallyReal.isReal w⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  let g : InfinitePlace F → ℝ → ℂ := fun w r => xiKernel k s (realEmb w u * (z w).im) r * Complex.exp (-2 * Real.pi * Complex.I * (realEmb w t : ℂ) * (r : ℂ))
  have hm : mixedFourier F (fun x : mixedSpace F => ∏ w : InfinitePlace F, xiKernel k s (realEmb w u * (z w).im) (x.1 ⟨w, IsTotallyReal.isReal w⟩))
      (mixedEmbedding F t) = ∫ x : mixedSpace F, ∏ w : InfinitePlace F, g w (x.1 ⟨w, IsTotallyReal.isReal w⟩) := by
    rw [mixedFourier_apply, selfDualMeasure, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have htr : mixedTraceForm F x (mixedEmbedding F t) = ∑ w : InfinitePlace F, x.1 ⟨w, IsTotallyReal.isReal w⟩ * realEmb w t := by
      rw [mixedTraceForm_apply', Finset.sum_eq_zero (fun w _ => hempty.elim w), add_zero]; exact Fintype.sum_equiv eR.symm _ _ fun w => by simp [eR, mixedEmbedding_apply_isReal, realEmb]
    have hexp : Complex.exp (↑(2 * Real.pi * -mixedTraceForm F x (mixedEmbedding F t)) * Complex.I) =
        ∏ w : InfinitePlace F, Complex.exp (-2 * Real.pi * Complex.I * (realEmb w t : ℂ) * (x.1 ⟨w, IsTotallyReal.isReal w⟩ : ℂ)) := by
      rw [htr, ← Complex.exp_sum]; congr 1; push_cast; simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by ring
    dsimp only; rw [Circle.smul_def, Real.fourierChar_apply, hexp, smul_eq_mul, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun w _ => by simp only [g]; ring
  have hvol_empty : (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ)).real Set.univ = 1 := by
    rw [Measure.real_def, volume_pi, Measure.pi_univ, Finset.prod_eq_one fun w _ => hempty.elim w, ENNReal.toReal_one]
  rw [hm]; symm
  change ∫ x : ({w : InfinitePlace F // w.IsReal} → ℝ) × ({w : InfinitePlace F // w.IsComplex} → ℂ),
      (fun x₁ => ∏ w : InfinitePlace F, g w (x₁ ⟨w, IsTotallyReal.isReal w⟩)) x.1 = _
  rw [Measure.volume_eq_prod, MeasureTheory.integral_fun_fst (fun x₁ : {w : InfinitePlace F // w.IsReal} → ℝ =>
        ∏ w : InfinitePlace F, g w (x₁ ⟨w, IsTotallyReal.isReal w⟩)), hvol_empty, one_smul]
  have hpi : ∀ (x₁ : {w : InfinitePlace F // w.IsReal} → ℝ) (w : InfinitePlace F),
      (MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace F => ℝ) eR.symm x₁) w = x₁ ⟨w, IsTotallyReal.isReal w⟩ :=
    fun x₁ w => by rw [MeasurableEquiv.coe_piCongrLeft]; exact Equiv.piCongrLeft_apply_apply (fun _ : InfinitePlace F => ℝ) eR.symm x₁ ⟨w, IsTotallyReal.isReal w⟩
  simp_rw [← hpi]
  rw [(MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : InfinitePlace F => ℝ) eR.symm).integral_comp'
      (fun x₂ : InfinitePlace F → ℝ => ∏ w : InfinitePlace F, g w (x₂ w)), MeasureTheory.integral_fintype_prod_volume_eq_prod]; rfl

/-- Poisson summation for `innerLatticeSum` on `L₂ ⊆ F ⊗ ℝ` (`Shimura 1978 Prop 3.4`). -/
theorem innerLatticeSum_eq_poisson {k : ℤ} (L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {u : F} (hu : u ≠ 0) (v₀ : F) (z : HilbertHalfSpace F) {s : ℂ} (hs : 2 < 2 * s.re + (k : ℝ)) :
    innerLatticeSum k L₂ u v₀ z s =
      (idealCovolume L₂ : ℂ)⁻¹ *
        ∑' t : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)},
          archFourierCoeff k s u t.1 z *
            Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ)) := by
  classical
  let E := mixedEmbedding.euclidean.mixedSpace F
  let L : Submodule ℤ E := ZLattice.comap ℝ (idealLattice F L₂) (mixedToEuclidean F).symm.toLinearMap
  have hb_ne : ∀ w : InfinitePlace F, realEmb w u * (z w).im ≠ 0 := fun w => mul_ne_zero ((map_ne_zero _).mpr hu) (z w).im_pos.ne'
  have hs1 : 1 < 2 * s.re + (k : ℝ) := by linarith
  let f_mixed : mixedSpace F → ℂ := fun x => ∏ w : InfinitePlace F, xiKernel k s (realEmb w u * (z w).im) (x.1 ⟨w, IsTotallyReal.isReal w⟩)
  let F_euc : E → ℂ := f_mixed ∘ (mixedToEuclidean F).symm
  have hfc : Continuous F_euc := by
    have : ∀ w : InfinitePlace F, Continuous fun x : mixedSpace F => xiKernel k s (realEmb w u * (z w).im) (x.1 ⟨w, IsTotallyReal.isReal w⟩) :=
      fun w => (continuous_xiKernel k s (hb_ne w)).comp ((continuous_apply _).comp continuous_fst)
    exact (by fun_prop : Continuous f_mixed).comp (mixedToEuclidean F).symm.continuous
  have hself : selfDualMeasure F = volume := by rw [selfDualMeasure, NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_smul]
  have hempty : IsEmpty {w : InfinitePlace F // w.IsComplex} :=
    ⟨fun w => (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (IsTotallyReal.isReal w.1)⟩
  let eR : InfinitePlace F ≃ {w : InfinitePlace F // w.IsReal} := ⟨fun w => ⟨w, IsTotallyReal.isReal w⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  have hfi : Integrable F_euc := by
    have h1 := Integrable.fintype_prod fun w : InfinitePlace F => integrable_xiKernel k s (hb_ne w) hs1
    have h2 : Integrable (fun x₁ : {w : InfinitePlace F // w.IsReal} → ℝ =>
        ∏ w : InfinitePlace F, xiKernel k s (realEmb w u * (z w).im) (x₁ ⟨w, IsTotallyReal.isReal w⟩)) := by
      have hpi : ∀ x₁ w, (MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace F => ℝ) eR.symm x₁) w = x₁ ⟨w, IsTotallyReal.isReal w⟩ :=
        fun x₁ w => by rw [MeasurableEquiv.coe_piCongrLeft]; exact Equiv.piCongrLeft_apply_apply (fun _ : InfinitePlace F => ℝ) eR.symm x₁ ⟨w, IsTotallyReal.isReal w⟩
      simp_rw [← hpi]; exact ((MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : InfinitePlace F => ℝ) eR.symm).integrable_comp_emb
        (MeasurableEquiv.measurableEmbedding _)).mpr h1
    have : IsFiniteMeasure (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ)) :=
      ⟨by rw [volume_pi, Measure.pi_univ, Finset.prod_eq_one fun w _ => hempty.elim w]; norm_num⟩
    have h3 : Integrable (F_euc ∘ mixedToEuclidean F) (selfDualMeasure F) := by
      rw [show F_euc ∘ mixedToEuclidean F = f_mixed from funext fun x => by simp [F_euc], hself]
      exact h2.comp_fst (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ))
    exact (measurePreserving_mixedToEuclidean F).integrable_comp_emb (mixedToEuclidean F).toHomeomorph.measurableEmbedding |>.mp h3
  let eL : (L₂ : FractionalIdeal (𝓞 F)⁰ F) ≃ L :=
    Equiv.ofBijective (fun v => ⟨mixedToEuclidean F (mixedEmbedding F v.1), by
      show (mixedToEuclidean F).symm ((mixedToEuclidean F) (mixedEmbedding F v.1)) ∈ idealLattice F L₂
      rw [ContinuousLinearEquiv.symm_apply_apply, mem_idealLattice]; exact ⟨v.1, v.2, rfl⟩⟩)
      ⟨fun _ _ h => Subtype.ext <| (RingHom.injective (mixedEmbedding F)) <| (mixedToEuclidean F).injective (congrArg Subtype.val h),
       fun ℓ => by obtain ⟨v, hv, hve⟩ := (mem_idealLattice F L₂).mp ℓ.2; exact ⟨⟨v, hv⟩, Subtype.ext <| by
        change mixedToEuclidean F (mixedEmbedding F v) = (ℓ : E); rw [hve]; exact (mixedToEuclidean F).apply_symm_apply _⟩⟩
  have hfper : Continuous (per L F_euc) := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    let R : ℝ := ‖x₀‖ + 1; let B : ℝ := ‖(mixedToEuclidean F).symm.toContinuousLinearMap‖ * R
    let b_im : InfinitePlace F → ℝ := fun w => realEmb w u * (z w).im
    let M : ℝ := ∏ w : InfinitePlace F, (1 + (1 + B) / |b_im w|) ^ (2 * s.re + (k : ℝ))
    let u_bd : L → ℝ := fun ℓ => M * ∏ w : InfinitePlace F, (1 + |realEmb w (eL.symm ℓ).1|) ^ (-(2 * s.re + (k : ℝ)))
    have hle : ∀ ℓ : L, ∀ x ∈ Metric.closedBall (0 : E) R, ‖F_euc (x + ℓ)‖ ≤ u_bd ℓ := fun ℓ x hx => by
      let y₀ := (mixedToEuclidean F).symm x
      have hy₀_bd : ∀ w : InfinitePlace F, |y₀.1 ⟨w, IsTotallyReal.isReal w⟩| ≤ B := fun w =>
        (norm_le_pi_norm y₀.1 _).trans <| (le_max_left _ _).trans <|
          ((mixedToEuclidean F).symm.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_left (by simpa using hx) (norm_nonneg _))
      have hℓ_coe : (ℓ : E) = mixedToEuclidean F (mixedEmbedding F (eL.symm ℓ).1) := (congrArg Subtype.val (eL.apply_symm_apply ℓ)).symm
      change ‖f_mixed ((mixedToEuclidean F).symm (x + ℓ))‖ ≤ u_bd ℓ
      rw [show (mixedToEuclidean F).symm (x + ℓ) = y₀ + mixedEmbedding F (eL.symm ℓ).1 from by rw [map_add, hℓ_coe, ContinuousLinearEquiv.symm_apply_apply], norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_).trans_eq Finset.prod_mul_distrib
      set r_w := y₀.1 ⟨w, IsTotallyReal.isReal w⟩ + realEmb w (eL.symm ℓ).1; set ζ : ℂ := (r_w : ℂ) + (b_im w : ℂ) * Complex.I
      have hζne : ζ ≠ 0 := fun h => hb_ne w (by simpa [ζ, b_im] using congrArg Complex.im h)
      have hnsq : ‖ζ‖ ^ (2 : ℕ) = r_w ^ (2 : ℕ) + (b_im w) ^ (2 : ℕ) := by simpa [ζ, Complex.sq_norm] using Complex.normSq_add_mul_I r_w (b_im w)
      rw [show ‖xiKernel k s (b_im w) ((y₀ + mixedEmbedding F (eL.symm ℓ).1).1 ⟨w, IsTotallyReal.isReal w⟩)‖ = ‖ζ‖ ^ (-(2 * s.re + (k : ℝ))) from by
        rw [show (y₀ + mixedEmbedding F (eL.symm ℓ).1).1 ⟨w, IsTotallyReal.isReal w⟩ = r_w from by simp [r_w, mixedEmbedding_apply_isReal, realEmb]]
        simpa [xiKernel, ζ, hnsq] using norm_eisTerm_factor_eq (k := k) (s := s) hζne]
      have h1 : |b_im w| ≤ ‖ζ‖ := by simpa [ζ] using Complex.abs_im_le_norm ζ
      have h2 : |r_w| ≤ ‖ζ‖ := by simpa [ζ] using Complex.abs_re_le_norm ζ
      have hbw : 0 < |b_im w| := abs_pos.mpr (hb_ne w)
      have h3 : 1 + |realEmb w (eL.symm ℓ).1| ≤ (1 + (1 + B) / |b_im w|) * ‖ζ‖ := by
        have htri := abs_sub_abs_le_abs_sub (realEmb w (eL.symm ℓ).1) (-y₀.1 ⟨w, IsTotallyReal.isReal w⟩); simp only [sub_neg_eq_add, abs_neg, add_comm] at htri
        calc 1 + |realEmb w (eL.symm ℓ).1| ≤ |r_w| + (1 + B) := by linarith [hy₀_bd w]
          _ = |r_w| + (1 + B) / |b_im w| * |b_im w| := by rw [div_mul_cancel₀ _ hbw.ne']
          _ ≤ ‖ζ‖ + (1 + B) / |b_im w| * ‖ζ‖ := by gcongr
          _ = (1 + (1 + B) / |b_im w|) * ‖ζ‖ := by ring
      have hr := Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith : -(2 * s.re + (k : ℝ)) ≤ 0); rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at hr
      calc ‖ζ‖ ^ (-(2 * s.re + (k : ℝ))) = (1 + (1 + B) / |b_im w|) ^ (2 * s.re + (k : ℝ)) *
            ((1 + (1 + B) / |b_im w|) ^ (-(2 * s.re + (k : ℝ))) * ‖ζ‖ ^ (-(2 * s.re + (k : ℝ)))) := by
            rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := by gcongr
    exact (continuousOn_tsum (fun ℓ => (hfc.comp (continuous_id.add continuous_const)).continuousOn)
      (((summable_prod_inv_one_add_abs_rpow L₂ hs1).comp_injective eL.symm.injective).mul_left M) hle).continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp [R]))
  let eD : (traceDualIdeal F L₂ : FractionalIdeal (𝓞 F)⁰ F) ≃ dualLattice L :=
    Equiv.ofBijective (fun t => ⟨mixedToEuclideanConj F (mixedEmbedding F t.1), by
      rw [mem_dualLattice]; intro ℓ hℓ
      have ht : mixedEmbedding F t.1 ∈ idealLattice F (traceDualIdeal F L₂) := by rw [mem_idealLattice]; exact ⟨t.1, t.2, rfl⟩
      obtain ⟨n, hn⟩ := (mem_idealLattice_traceDualIdeal_iff F L₂ _).mp ht _ hℓ
      exact ⟨n, by rw [← (mixedToEuclidean F).apply_symm_apply ℓ, real_inner_comm, ← mixedTraceForm_eq_inner, mixedTraceForm_comm]; exact hn⟩⟩)
      ⟨fun _ _ h => Subtype.ext <| (RingHom.injective (mixedEmbedding F)) <| (mixedToEuclideanConj F).injective (congrArg Subtype.val h),
       fun μ => by
        have hmem : (mixedToEuclideanConj F).symm μ ∈ idealLattice F (traceDualIdeal F L₂) :=
          (mem_idealLattice_traceDualIdeal_iff F L₂ _).mpr fun x hx => by
            obtain ⟨n, hn⟩ := (mem_dualLattice.mp μ.2) (mixedToEuclidean F x)
              (show (mixedToEuclidean F).symm ((mixedToEuclidean F) x) ∈ idealLattice F L₂ by rwa [ContinuousLinearEquiv.symm_apply_apply])
            exact ⟨n, by rw [mixedTraceForm_comm, mixedTraceForm_eq_inner, ContinuousLinearEquiv.apply_symm_apply, real_inner_comm]; exact hn⟩
        obtain ⟨t, ht, hte⟩ := (mem_idealLattice F _).mp hmem
        exact ⟨⟨t, ht⟩, Subtype.ext <| by change mixedToEuclideanConj F (mixedEmbedding F t) = (μ : E); rw [hte]; exact (mixedToEuclideanConj F).apply_symm_apply _⟩⟩
  have hfour_eq : ∀ t : (traceDualIdeal F L₂ : FractionalIdeal (𝓞 F)⁰ F),
      𝓕 F_euc (eD t : E) = ∏ w : InfinitePlace F, xiIntegral k s (realEmb w u * (z w).im) (realEmb w t.1) := fun t => by
    change 𝓕 F_euc (mixedToEuclideanConj F (mixedEmbedding F t.1)) = _; rw [← mixedFourier_eq, prod_xiIntegral_eq_mixedFourier]
  have hfdual : Summable fun μ : dualLattice L => 𝓕 F_euc μ := by
    choose C hC0 hC using fun w : InfinitePlace F => norm_xiIntegral_le k s (hb_ne w) hs1
    refine eD.summable_iff.mp ((((summable_prod_inv_one_add_abs_rpow (traceDualIdeal F L₂)
      (by norm_num : (1 : ℝ) < 2)).mul_left (∏ w : InfinitePlace F, (2 * C w))).of_nonneg_of_le (fun _ => norm_nonneg _) fun t => ?_).of_norm)
    change ‖𝓕 F_euc (eD t : E)‖ ≤ _; rw [hfour_eq t, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_).trans_eq Finset.prod_mul_distrib
    have hle : (1 + |realEmb w t.1|) ^ (2 : ℕ) ≤ 2 * (1 + (realEmb w t.1) ^ 2) := by nlinarith [sq_nonneg (1 - |realEmb w t.1|), sq_abs (realEmb w t.1)]
    have hinv : (2 * (1 + (realEmb w t.1) ^ 2))⁻¹ ≤ (1 + |realEmb w t.1|) ^ (-(2 : ℝ)) := by
      rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) from by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]; exact inv_anti₀ (by positivity) hle
    have hw0 := hC0 w; calc ‖xiIntegral k s (realEmb w u * (z w).im) (realEmb w t.1)‖ ≤ C w * (1 + (realEmb w t.1) ^ 2)⁻¹ := hC w (realEmb w t.1)
      _ = C w * (2 * (2 * (1 + (realEmb w t.1) ^ 2))⁻¹) := by rw [mul_inv, ← mul_assoc (2 : ℝ), mul_inv_cancel₀ two_ne_zero, one_mul]
      _ ≤ C w * (2 * (1 + |realEmb w t.1|) ^ (-(2 : ℝ))) := by gcongr
      _ = 2 * C w * (1 + |realEmb w t.1|) ^ (-(2 : ℝ)) := by ring
  let a_mixed : mixedSpace F := (fun w => realEmb w.1 v₀ + realEmb w.1 u * (z w.1).re, fun w => hempty.elim w)
  let a : E := mixedToEuclidean F a_mixed; have hpoisson := lattice_poisson_of_summable L F_euc hfc hfi hfper hfdual a
  have hlhs : ∑' ℓ : L, F_euc (ℓ + a) = innerLatticeSum k L₂ u v₀ z s := by
    rw [← eL.tsum_eq]; refine tsum_congr fun v => ?_
    change f_mixed ((mixedToEuclidean F).symm (eL v + a)) = eisTerm k s u (v₀ + v.1) z
    rw [show (mixedToEuclidean F).symm (eL v + a) = mixedEmbedding F v.1 + a_mixed from by
      change (mixedToEuclidean F).symm (mixedToEuclidean F (mixedEmbedding F v.1) + mixedToEuclidean F a_mixed) = _
      rw [map_add, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]]
    have hne : ¬(u = 0 ∧ v₀ + v.1 = 0) := fun h => hu h.1; simp only [eisTerm, hne, ↓reduceIte, f_mixed]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [show (mixedEmbedding F v.1 + a_mixed).1 ⟨w, IsTotallyReal.isReal w⟩ =
      realEmb w v.1 + (realEmb w v₀ + realEmb w u * (z w).re) from by simp [a_mixed, mixedEmbedding_apply_isReal, realEmb], xiKernel]
    set r := realEmb w v.1 + (realEmb w v₀ + realEmb w u * (z w).re); set ζ₁ : ℂ := (r : ℂ) + ((realEmb w u * (z w).im : ℝ) : ℂ) * Complex.I
    set ζ₂ : ℂ := (realEmb w u : ℂ) * (z w : ℂ) + (realEmb w (v₀ + v.1) : ℂ)
    have hζeq : ζ₁ = ζ₂ := Complex.ext (by simp [ζ₁, ζ₂, r, map_add]; ring) (by simp [ζ₁, ζ₂])
    have hnsq : ‖ζ₂‖ ^ (2 : ℕ) = r ^ (2 : ℕ) + (realEmb w u * (z w).im) ^ (2 : ℕ) := by
      rw [← hζeq]; simpa [ζ₁, Complex.sq_norm] using Complex.normSq_add_mul_I r (realEmb w u * (z w).im)
    rw [hζeq, ← hnsq]
  have hcov : (ZLattice.covolume L : ℂ) = (idealCovolume L₂ : ℂ) := by
    have hmp : MeasurePreserving (mixedToEuclidean F).toHomeomorph.toMeasurableEquiv (selfDualMeasure F) volume := measurePreserving_mixedToEuclidean F
    have hmp_symm : MeasurePreserving (mixedToEuclidean F).symm volume (selfDualMeasure F) := hmp.symm
    have h1 := ZLattice.covolume_comap (idealLattice F L₂) (selfDualMeasure F) volume hmp_symm
    rw [covolume_idealLattice_selfDualMeasure] at h1; change (ZLattice.covolume L : ℂ) = _; rw [h1]; simp [idealCovolume]
  have hrhs : ∑' μ : dualLattice L, 𝓕 F_euc μ * Complex.exp (2 * Real.pi * Complex.I * ⟪(μ : E), a⟫) =
      ∑' t : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)},
        archFourierCoeff k s u t.1 z * Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ)) := by
    rw [← eD.tsum_eq]; refine tsum_congr fun t => ?_
    have hin : ⟪(eD t : E), a⟫ = ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℝ) + ∑ w : InfinitePlace F, realEmb w (u * t.1) * (z w).re := by
      rw [show ⟪(eD t : E), a⟫ = mixedTraceForm F (mixedEmbedding F t.1) a_mixed from by
          change ⟪mixedToEuclideanConj F (mixedEmbedding F t.1), mixedToEuclidean F a_mixed⟫ = _
          rw [real_inner_comm, ← mixedTraceForm_eq_inner, mixedTraceForm_comm],
        mixedTraceForm_apply', Finset.sum_eq_zero (fun w _ => hempty.elim w), add_zero,
        Fintype.sum_equiv eR.symm _ (fun w => realEmb w (t.1 * v₀) + realEmb w (u * t.1) * (z w).re)
          fun w => by dsimp [eR]; simp only [mixedEmbedding_apply_isReal, realEmb, a_mixed, map_mul]; ring, Finset.sum_add_distrib]
      congr 1; exact_mod_cast (trace_eq_sum_realEmb (t.1 * v₀)).symm
    change 𝓕 F_euc (eD t : E) * _ = _; rw [hfour_eq t, hin]
    simp only [archFourierCoeff, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ratCast, mul_add, Complex.exp_add]; ring
  rw [← hlhs, hpoisson, hcov, hrhs]

end TotallyRealPoisson

end Lib.HilbertModularForms