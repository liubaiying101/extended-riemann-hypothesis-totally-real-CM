module

public import Lib.HilbertModularForms.FiniteDim.Bound
public import Lib.HilbertModularForms.Petersson.PGL2Action
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.HilbertModularForms.Petersson.FiniteVolume
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Invariance and integrability of the Petersson integrand

Proves `GL₂⁺(F) × U`-invariance of `peterssonIntegrand k f g` (`peterssonIntegrand_smul_eq`),
its pointwise weighted-norm identity (`norm_peterssonIntegrand_eq_weightedNorm`), and
integrability with respect to `quotMeasureAt U h` for cusp forms
(`integrable_peterssonIntegrand_quotMeasureAt`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure NumberField
open UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem peterssonIntegrand_smul_eq {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    {f g : AdelicFn F} (hf : f ∈ ModularForms k U) (hg : g ∈ ModularForms k U)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ U)
    (z : HilbertHalfSpace F) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    peterssonIntegrand k f g (γ • z) (diagEmb γ * h * u) = peterssonIntegrand k f g z h := by
  have hinvf := mem_invariantSubmodule_iff.mp hf.1.1.2 u hu (γ • z) (diagEmb γ * h)
  have hinvg := mem_invariantSubmodule_iff.mp hg.1.1.2 u hu (γ • z) (diagEmb γ * h)
  have hautf := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ h) z
  have hautg := congr_fun (mem_automorphicSubmodule_iff.mp hg.1.1.1 γ hγ h) z
  have hdet_pos := toGLReal_det_pos hγ
  have hdet_eq (w : InfinitePlace F) : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
    simp [toGLReal, RingHom.map_det]
  have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun w _ ↦ hdet_eq w ▸ hdet_pos w
  have ha_ne : automorphyFactor k γ z ≠ 0 := by
    simp only [automorphyFactor, detNormFactor, mul_ne_zero_iff, Complex.ofReal_ne_zero,
      Finset.prod_ne_zero_iff]
    exact ⟨(Real.rpow_pos_of_pos (abs_pos.mpr hnorm_pos.ne') _).ne',
      fun w _ ↦ zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _)⟩
  have hf' : f (γ • z) (diagEmb γ * h * u) = (automorphyFactor k γ z)⁻¹ * f z h := by
    rw [hinvf, ← hautf, slash, inv_mul_cancel_left₀ ha_ne]
  have hg' : g (γ • z) (diagEmb γ * h * u) = (automorphyFactor k γ z)⁻¹ * g z h := by
    rw [hinvg, ← hautg, slash, inv_mul_cancel_left₀ ha_ne]
  have hden_pos : 0 < ∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖ :=
    Finset.prod_pos fun w _ ↦ norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero _ _)
  have him : (∏ w : InfinitePlace F, ((γ • z) w).im) ^ k =
      ((∏ w : InfinitePlace F, (z w).im) ^ k) * ‖automorphyFactor k γ z‖ ^ 2 := by
    have hterm (w : InfinitePlace F) : ((γ • z) w).im = realEmb w (γ.det : F) * (z w).im /
        ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖ ^ 2 := by
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos (hdet_pos w), hdet_eq w,
        Complex.normSq_eq_norm_sq]
    have hprod_im : ∏ w : InfinitePlace F, ((γ • z) w).im = (Algebra.norm ℚ (γ.det : F) : ℝ) *
        (∏ w : InfinitePlace F, (z w).im) /
        (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^ 2 := by
      simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_realEmb_eq_norm,
        Finset.prod_pow]
    have hnorm_sq : (|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((k : ℝ) / 2)) ^ 2 =
        (Algebra.norm ℚ (γ.det : F) : ℝ) ^ k := by
      rw [abs_of_pos hnorm_pos, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnorm_pos.le,
        show (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = k by norm_num, Real.rpow_intCast]
    have hnorm_af : ‖automorphyFactor k γ z‖ ^ 2 =
        (Algebra.norm ℚ (γ.det : F) : ℝ) ^ k *
          (∏ w : InfinitePlace F, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^ (-k * 2) := by
      simp only [automorphyFactor, detNormFactor, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), norm_prod, norm_zpow,
        Finset.prod_zpow, mul_pow, hnorm_sq]
      rw [← zpow_natCast _ 2, ← zpow_mul]; rfl
    rw [hprod_im, div_zpow, mul_zpow,
      show ((∏ w, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^ 2) ^ k =
        (∏ w, ‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖) ^ (2 * k) by
        rw [← zpow_natCast _ 2, ← zpow_mul]; rfl,
      show (2 : ℤ) * k = -(-k * 2) by ring, zpow_neg, div_inv_eq_mul, hnorm_af]
    ring
  have hconj : starRingEnd ℂ (automorphyFactor k γ z)⁻¹ * (automorphyFactor k γ z)⁻¹ *
      ((‖automorphyFactor k γ z‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [map_inv₀, ← mul_inv, mul_comm (starRingEnd ℂ _), Complex.mul_conj', Complex.ofReal_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha_ne)))]
  simp only [peterssonIntegrand, hf', hg', him, Complex.ofReal_mul]
  calc starRingEnd ℂ ((automorphyFactor k γ z)⁻¹ * f z h) * ((automorphyFactor k γ z)⁻¹ * g z h) *
        ((((∏ w : InfinitePlace F, (z w).im) ^ k : ℝ) : ℂ) * ((‖automorphyFactor k γ z‖ ^ 2 : ℝ) : ℂ))
      = (starRingEnd ℂ (automorphyFactor k γ z)⁻¹ * (automorphyFactor k γ z)⁻¹ *
          ((‖automorphyFactor k γ z‖ ^ 2 : ℝ) : ℂ)) *
          (starRingEnd ℂ (f z h) * g z h * (((∏ w : InfinitePlace F, (z w).im) ^ k : ℝ) : ℂ)) := by
        rw [map_mul]; ring
    _ = _ := by rw [hconj, one_mul]

theorem norm_peterssonIntegrand_eq_weightedNorm (k : ℤ) (f g : AdelicFn F)
    (z : HilbertHalfSpace F) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ‖peterssonIntegrand k f g z h‖ = weightedNorm k f z h * weightedNorm k g z h := by
  let _ := ‹IsTotallyReal F›
  have hp : 0 < ∏ w : InfinitePlace F, (z w).im := prod_im_pos z
  simp only [peterssonIntegrand, weightedNorm, norm_mul, Complex.norm_real, RCLike.norm_conj,
    Real.norm_eq_abs, ← Real.rpow_intCast (∏ w, (z w).im) k]
  rw [show (k : ℝ) = (k : ℝ) / 2 + (k : ℝ) / 2 by ring, Real.rpow_add hp,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _))]
  ring_nf

private theorem exists_global_weightedNorm_bound_of_cusp {k : ℤ}
    {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    {f : AdelicFn F} (hf : f ∈ CuspForms k U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z h, weightedNorm k f z h ≤ M := by
  classical
  obtain ⟨M₀, hM₀, hM₀U⟩ := (hasBasis_nhds_one_principalLevel F (Fin 2)).mem_iff.mp
    (hopen.mem_nhds (one_mem U))
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_siegel_cover_of_isOpen hopen
  have hbd : ∀ h : H, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : HilbertHalfSpace F, (∀ w, y₀ ≤ (z w).im) →
      weightedNorm k f z h.1 ≤ M := fun h ↦ by
    obtain ⟨M_h, hM_h, hconj⟩ := exists_map_conj_principalLevel_le F h.1 hM₀
    have hM_h0 : M_h ≠ ⊥ := hM_h
    let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F
      ⟨M_h, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM_h0)⟩
    let φ : HilbertHalfSpace F → ℂ := fun z ↦ f z h.1
    have hhol : IsHolomorphic φ := hf.1.1.2 h.1
    have hper : IsPeriodic I φ := fun β hβ z ↦ by
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ
      obtain ⟨r, hrM, rfl⟩ := hβ
      let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F r)
      have hγ_pos : γ ∈ GL2Plus F := by
        rw [mem_GL2Plus_iff, show (γ.det : F) = 1 by
          simp [γ, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]]
        exact NumberField.isTotallyPositive_one
      have hγ_mem : diagEmb γ ∈ principalLevel F (Fin 2) M_h := by
        have heq : diagEmb γ = Matrix.GeneralLinearGroup.upperRightHom
            (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] r) := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [γ, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
        rw [heq]; exact (upperRightHom_algebraMap_mem_principalLevel_iff hM_h0).mpr hrM
      have hu : h.1⁻¹ * diagEmb γ * h.1 ∈ U := hM₀U (hconj ⟨diagEmb γ, hγ_mem, rfl⟩)
      have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ_pos h.1) z
      rw [slash_upperRightHom] at haut
      have hinv := mem_invariantSubmodule_iff.mp hf.1.1.1.2 _ hu (addReal (algebraMap (𝓞 F) F r) z) h.1
      rw [show h.1 * (h.1⁻¹ * diagEmb γ * h.1) = diagEmb γ * h.1 by group] at hinv
      exact hinv.symm.trans haut
    have hfc0 : fourierCoeff I φ 0 = 0 := by
      refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      obtain ⟨S, hS, hSε⟩ := Filter.mem_comap.mp (Metric.tendsto_nhds.mp (hf.2 h.1) ε hε)
      obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp hS
      choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
      let y : InfinitePlace F → ℝ := fun _ ↦ max 1 (Finset.univ.sup' Finset.univ_nonempty m)
      have hy : ∀ w, 0 < y w := fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [fourierCoeff_eq_integral_shift hhol hper (Submodule.zero_mem _) y hy]
      simp_rw [show ∀ t, eF (0 : F) (realLinCombAt I y hy t) = 1 from fun t ↦ by simp [eF],
        inv_one, mul_one]
      have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        fun t _ ↦ (by simpa using hSε (hTS fun w _ ↦ hm w _ (by
          simp only [realLinCombAt_im, y]
          exact (Finset.le_sup' m (Finset.mem_univ w)).trans (le_max_right _ _))) :
          ‖φ (realLinCombAt I y hy t)‖ < ε).le
      rw [Measure.real_def, volume_unitCube, ENNReal.toReal_one, mul_one] at hle
      linarith
    exact exists_weightedNorm_bound_on_siegel hhol hper (hf.1.2 h.1) (Or.inr hfc0) hy₀
  choose M hM0 hM using hbd
  refine ⟨∑ h : H, M h, Finset.sum_nonneg fun h _ ↦ hM0 h, fun z g ↦ ?_⟩
  obtain ⟨γ, hγ, h, hh, u, hu, hgu, hy⟩ := hcov z g
  have hinv := weightedNorm_smul_eq hf.1 hγ (inv_mem hu) z g
  have hgh : diagEmb γ * g * u⁻¹ = h := by rw [hgu, mul_inv_cancel_right]
  rw [← hinv, hgh]
  exact (hM ⟨h, hh⟩ (γ • z) hy).trans
    (Finset.single_le_sum (f := M) (fun x _ ↦ hM0 x) (Finset.mem_univ (⟨h, hh⟩ : H)))

private theorem continuous_of_isHolomorphic {φ : HilbertHalfSpace F → ℂ}
    (hφ : IsHolomorphic φ) : Continuous φ := by
  let _ := ‹NumberField.IsTotallyReal F›
  let ι : HilbertHalfSpace F → (InfinitePlace F → ℂ) := fun z w ↦ (z w : ℂ)
  have hι_cont : Continuous ι := continuous_pi fun w ↦
    UpperHalfPlane.continuous_coe.comp (continuous_apply w)
  have hι_maps : ∀ z, ι z ∈ halfSpaceSet F := fun z w ↦ (z w).im_pos
  have heq : φ = (fun z : InfinitePlace F → ℂ ↦ φ fun w ↦ UpperHalfPlane.ofComplex (z w)) ∘ ι := by
    ext z; congr 1; funext w
    exact (UpperHalfPlane.ofComplex_apply_of_im_pos (z w).im_pos).symm
  rw [heq]
  exact hφ.continuousOn.comp_continuous hι_cont hι_maps

theorem integrable_peterssonIntegrand_quotMeasureAt {k : ℤ}
    {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])))
    (hcpt : IsCompact (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) {f g : AdelicFn F}
    (hf : f ∈ CuspForms k U) (hg : g ∈ CuspForms k U) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    Integrable (fun z ↦ peterssonIntegrand k f g z h) (quotMeasureAt U h) := by
  have : IsFiniteMeasure (quotMeasureAt U h) := isFiniteMeasure_quotMeasureAt hopen hcpt h
  obtain ⟨Mf, hMf0, hMf⟩ := exists_global_weightedNorm_bound_of_cusp hopen hf
  obtain ⟨Mg, hMg0, hMg⟩ := exists_global_weightedNorm_bound_of_cusp hopen hg
  have hcont : Continuous (fun z ↦ peterssonIntegrand k f g z h) := by
    have hcf : Continuous (fun z ↦ f z h) := continuous_of_isHolomorphic (hf.1.1.2 h)
    have hcg : Continuous (fun z ↦ g z h) := continuous_of_isHolomorphic (hg.1.1.2 h)
    have hcim : Continuous (fun z : HilbertHalfSpace F ↦ ∏ w : InfinitePlace F, (z w).im) := by
      fun_prop
    have hcz : Continuous (fun z : HilbertHalfSpace F ↦
        ((((∏ w : InfinitePlace F, (z w).im) ^ k : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp (Continuous.zpow₀ hcim k fun z ↦ Or.inl (prod_im_pos z).ne')
    exact ((continuous_star.comp hcf).mul hcg).mul hcz
  refine Integrable.of_bound hcont.aestronglyMeasurable (Mf * Mg) (ae_of_all _ fun z ↦ ?_)
  rw [norm_peterssonIntegrand_eq_weightedNorm]
  exact mul_le_mul (hMf z h) (hMg z h) (weightedNorm_nonneg _ _ _ _) hMf0

end Lib.HilbertModularForms
