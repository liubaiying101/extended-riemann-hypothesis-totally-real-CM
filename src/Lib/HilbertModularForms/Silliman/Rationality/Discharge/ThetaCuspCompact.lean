module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ModSubspaceInvariance
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCosetNonvanishingMain
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspGalChart
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspSupport
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.WeightKSubspace
public import Lib.HilbertModularForms.Silliman.Rationality.SiegelClosedRange
import Lib.HilbertModularForms.Geometry.Compactification.PolyGrowthExtension
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtAffineDensity
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartNorm
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDivisorSheet
import Lib.HilbertModularForms.Silliman.Rationality.SiegelSubgroupHelpers
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Point Extraction and Cusp Contradiction on `W_ℂ` (`ThetaCuspCompact`)

1. `exists_subseq_algHom_tendsto_augE0`: given `χ_seq : ℕ → (Γ(Y0ℂ, W_ℂ j0) →ₐ[ℂ] ℂ)` whose
   coordinate ratios `extRatioA` converge, extracts a subsequence converging pointwise to an
   algebra homomorphism `y : Γ(Y0ℂ, W_ℂ j0) →ₐ[ℂ] ℂ` (using `adjoin_extRatioC_eq_top`, integral
   equations `exists_integral_and_denom_W_ℂ`, `cauchy_root_bound`, and Tychonoff compactness).
2. `cusp_contr_of_extractRatio_ne_zero`: if a `y : Γ(Y0ℂ, W_ℂ j0) →ₐ[ℂ] ℂ` evaluates `r_sum ≠ 0`
   for a `CuspForms` component `φ` while vanishing outside a proper coset `s₀ + H` of
   `RMLevelIndex`, approximating `y` on `ℍ^F` (`exists_hom_ne_zero_close_of_finiteType_domain` +
   `exists_good_section_of_sheetPackage`) and applying `exists_subseq_compact_or_cusp_escape`
   yields a contradiction via `not_subset_properCoset_rmThetaAb_four` (compact) or cusp vanishing.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain NumberField
  NumberField.InfinitePlace Opposite Polynomial TauCeti TauCeti.AlgebraicGeometry TensorProduct
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm New
open scoped Classical Matrix nonZeroDivisors NumberField Polynomial TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CuspCompactHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

theorem exists_subseq_algHom_tendsto_augE0 (hF : 2 ≤ Module.finrank ℚ F)
    (ep : ExtParams P 𝔫 cl)
    (χ_seq : ℕ →
      (letI := y0CAlgebra ep (W_ℂ ep (augE0Idx hF ep).1)
       Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (augE0Idx hF ep).1) →ₐ[ℂ] ℂ))
    (hμ : ∀ a : ExtIndex ep,
      ∃ μ : ℂ, Tendsto (fun n ↦ χ_seq n (extRatioA ep (augE0Idx hF ep) a)) atTop (𝓝 μ)) :
    letI := y0CAlgebra ep (W_ℂ ep (augE0Idx hF ep).1)
    ∃ (ψ : ℕ → ℕ) (y : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep (augE0Idx hF ep).1) →ₐ[ℂ] ℂ),
      StrictMono ψ ∧ ∀ u, Tendsto (fun n ↦ χ_seq (ψ n) u) atTop (𝓝 (y u)) := by
  let j0 := augE0Idx hF ep
  let _ := cExtCAlgebra ep (V_ℂ ep j0.1)
  let _ := y0CAlgebra ep (W_ℂ ep j0.1)
  let B := Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1)
  let C := Γ(C_ext_ℂ ep, V_ℂ ep j0.1)
  let φ_ν := extChartPullbackAlgHom ep j0
  have hconv_C : ∀ c : C, ∃ μ : ℂ, Tendsto (fun n ↦ χ_seq n (φ_ν c)) atTop (𝓝 μ) := by
    intro c
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_
      (adjoin_extRatioC_eq_top ep j0 ▸ Algebra.mem_top : c ∈ Algebra.adjoin ℂ (Set.range (extRatioC ep j0)))
    · rintro _ ⟨a, rfl⟩
      exact hμ a
    · intro α
      exact ⟨α, by
        have hconst : (fun n ↦ (χ_seq n) (φ_ν (algebraMap ℂ ↑C α))) = fun _ ↦ α :=
          funext fun n ↦ by rw [φ_ν.commutes, (χ_seq n).commutes]; rfl
        rw [hconst]; exact tendsto_const_nhds⟩
    · rintro x y _ _ ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩
      refine ⟨μ₁ + μ₂, ?_⟩
      simpa only [map_add] using h₁.add h₂
    · rintro x y _ _ ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩
      refine ⟨μ₁ * μ₂, ?_⟩
      simpa only [map_mul] using h₁.mul h₂
  have hbdd_C : ∀ c : C, ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖χ_seq n (φ_ν c)‖ ≤ M := by
    intro c
    obtain ⟨μ, hμc⟩ := hconv_C c
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hμc 1 zero_lt_one
    let M₀ : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₀)⟩
      fun n ↦ ‖χ_seq n (φ_ν c)‖
    refine ⟨max M₀ (‖μ‖ + 1), le_max_of_le_right (by positivity), fun n ↦ ?_⟩
    rcases lt_or_ge n (N₀ + 1) with hn | hn
    · exact le_trans (Finset.le_sup' (fun k ↦ ‖χ_seq k (φ_ν c)‖) (Finset.mem_range.mpr hn))
        (le_max_left _ _)
    · have hlt : dist (χ_seq n (φ_ν c)) μ < 1 := hN₀ n (Nat.le_of_succ_le hn)
      rw [Complex.dist_eq] at hlt
      calc ‖χ_seq n (φ_ν c)‖ = ‖(χ_seq n (φ_ν c) - μ) + μ‖ := by ring_nf
        _ ≤ ‖χ_seq n (φ_ν c) - μ‖ + ‖μ‖ := norm_add_le _ _
        _ ≤ 1 + ‖μ‖ := by linarith
        _ ≤ max M₀ (‖μ‖ + 1) := by rw [add_comm]; exact le_max_right _ _
  choose M_fun hM_nonneg hM_bnd using hbdd_C
  have _ := finiteType_W_ℂ ep j0.1
  obtain ⟨S_gen, hS_gen⟩ := Algebra.FiniteType.out (R := ℂ) (A := B)
  have _ : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have _ : IsDomain B := have := j0.2; ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j0.1)).isDomain _
  let _ := ((ν0ℂ ep).appLE (V_ℂ ep j0.1) (W_ℂ ep j0.1) (W_ℂ_eq_preimage_V_ℂ ep j0.1).le).hom.toAlgebra
  choose p_fun hp_monic hp_aeval using fun b : S_gen ↦ (exists_integral_and_denom_W_ℂ ep j0 b.1).1
  let R_bnd (b : S_gen) : ℝ := 1 + ∑ k ∈ Finset.range (p_fun b).natDegree, M_fun ((p_fun b).coeff k)
  have hχ_bnd (n : ℕ) (b : S_gen) : χ_seq n b.1 ∈ Metric.closedBall (0 : ℂ) (R_bnd b) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    let q_n : ℂ[X] := (p_fun b).map ((χ_seq n).toRingHom.comp φ_ν.toRingHom)
    have hq_monic : q_n.Monic := (hp_monic b).map _
    have hq_deg : q_n.natDegree = (p_fun b).natDegree := (hp_monic b).natDegree_map _
    have hp_pos : 1 ≤ (p_fun b).natDegree := by
      by_contra h0
      have hd0 : (p_fun b).natDegree = 0 := by omega
      have h1 : p_fun b = 1 := Polynomial.eq_one_of_monic_natDegree_zero (hp_monic b) hd0
      have hae := hp_aeval b
      rw [h1, Polynomial.eval₂_one] at hae
      exact one_ne_zero hae
    have hq_ev : q_n.eval (χ_seq n b.1) = 0 := by
      rw [Polynomial.eval_map]
      have hhe := (Polynomial.hom_eval₂ (p_fun b) (algebraMap ↑C ↑B) (χ_seq n).toRingHom b.1).symm
      refine hhe.trans ?_
      change (χ_seq n) (Polynomial.aeval b.1 (p_fun b)) = 0
      rw [Polynomial.aeval_def, hp_aeval b, map_zero]
    have hcb := cauchy_root_bound (hq_deg ▸ hp_pos) hq_ev
    rw [hq_monic.leadingCoeff, norm_one, one_mul] at hcb
    refine hcb.trans (add_le_add le_rfl ?_)
    rw [hq_deg]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Polynomial.coeff_map]
    exact hM_bnd ((p_fun b).coeff k) n
  let K_comp : Set (S_gen → ℂ) := Set.pi Set.univ fun b ↦ Metric.closedBall (0 : ℂ) (R_bnd b)
  have hK_comp : IsCompact K_comp := isCompact_univ_pi fun b ↦ isCompact_closedBall _ _
  obtain ⟨y0, _, ψ, hψ_mono, hψ_tend⟩ := hK_comp.tendsto_subseq fun n b _ ↦ hχ_bnd n b
  let evS : MvPolynomial S_gen ℂ →ₐ[ℂ] B := MvPolynomial.aeval Subtype.val
  have hevS_surj : Function.Surjective evS := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, Subtype.range_coe_subtype]; exact hS_gen
  let evY : MvPolynomial S_gen ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval y0
  have hev_tend (Q : MvPolynomial S_gen ℂ) :
      Tendsto (fun n ↦ χ_seq (ψ n) (evS Q)) atTop (𝓝 (evY Q)) := by
    have hcont : Continuous (fun v : S_gen → ℂ ↦ MvPolynomial.aeval v Q) := by
      induction Q using MvPolynomial.induction_on with
      | C c => simpa using continuous_const
      | add p q hp hq =>
        rw [show (fun v : S_gen → ℂ ↦ MvPolynomial.aeval v (p + q)) =
          fun v ↦ MvPolynomial.aeval v p + MvPolynomial.aeval v q from funext fun _ ↦ map_add _ _ _]
        exact continuous_add.comp (hp.prodMk hq)
      | mul_X p i hp =>
        rw [show (fun v : S_gen → ℂ ↦ MvPolynomial.aeval v (p * MvPolynomial.X i)) =
          fun v ↦ MvPolynomial.aeval v p * v i from funext fun _ ↦ by simp]
        exact continuous_mul.comp (hp.prodMk (continuous_apply i))
    have hcomp : (fun n ↦ χ_seq (ψ n) (evS Q)) =
        fun n ↦ MvPolynomial.aeval (fun b ↦ χ_seq (ψ n) b.1) Q := funext fun n ↦ by
      clear hcont
      induction Q using MvPolynomial.induction_on with
      | C c => simp [evS]; exact (χ_seq (ψ n)).commutes c
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, evS] at hp ⊢; rw [hp]
    exact hcomp ▸ hcont.continuousAt.tendsto.comp hψ_tend
  have hker_le : RingHom.ker evS.toRingHom ≤ RingHom.ker evY.toRingHom := fun Q hQ ↦
    tendsto_nhds_unique ((funext fun _ ↦ by rw [show evS Q = 0 from hQ, map_zero] :
      (fun n ↦ χ_seq (ψ n) (evS Q)) = fun _ ↦ 0) ▸ hev_tend Q) tendsto_const_nhds
  let eB : (MvPolynomial S_gen ℂ ⧸ RingHom.ker evS.toRingHom) ≃ₐ[ℂ] B :=
    AlgEquiv.ofBijective (Ideal.Quotient.liftₐ _ evS fun _ hx ↦ hx)
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun x y hxy ↦ Ideal.Quotient.eq.mpr <| by
        change x - y ∈ RingHom.ker evS.toRingHom; rw [RingHom.mem_ker, map_sub, sub_eq_zero]; exact hxy,
       fun b ↦ let ⟨Q, hQ⟩ := hevS_surj b; ⟨Ideal.Quotient.mk _ Q, hQ⟩⟩
  let y : B →ₐ[ℂ] ℂ := (Ideal.Quotient.liftₐ _ evY fun _ hx ↦ hker_le hx).comp eB.symm.toAlgHom
  refine ⟨ψ, y, hψ_mono, fun u ↦ ?_⟩
  obtain ⟨Q, rfl⟩ := hevS_surj u
  change Tendsto _ atTop (𝓝 ((Ideal.Quotient.liftₐ _ evY fun _ hx ↦ hker_le hx) (eB.symm (eB (Ideal.Quotient.mk _ Q)))))
  rw [eB.symm_apply_apply]
  exact hev_tend Q

lemma cusp_contr_of_extractRatio_ne_zero (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (hd : 0 < d_glob)
    (cl : NarrowClassGroup F) (m_n : ℕ) (c_n : Fin m_n → ℂ)
    (s_n : Fin m_n → LExtSec (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl))
    (φ : HilbertHalfSpace F → ℂ)
    (hφ_eq : ∀ τ, φ τ = ∑ i : Fin m_n, c_n i *
      (anFun_ℂ (ep_fn P 𝔫 cl) (D_cl_pos P 𝔫 hd cl)
        (extBaseSectionC (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (s_n i).val)).1 τ)
    (hφ_cusp : ∀ δ ∈ GL2Plus F,
      Tendsto (slash ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) δ φ) (atImInfty (F := F)) (𝓝 0))
    (y : letI := y0CAlgebra (ep_fn P 𝔫 cl) (W_ℂ (ep_fn P 𝔫 cl) (augE0Idx hF (ep_fn P 𝔫 cl)).1)
      Γ(Y0ℂ (C_ext_O (ep_fn P 𝔫 cl)), W_ℂ (ep_fn P 𝔫 cl) (augE0Idx hF (ep_fn P 𝔫 cl)).1) →ₐ[ℂ] ℂ)
    (hy_r : y (letI := y0CAlgebra (ep_fn P 𝔫 cl) (W_ℂ (ep_fn P 𝔫 cl) (augE0Idx hF (ep_fn P 𝔫 cl)).1)
      ∑ i : Fin m_n, algebraMap ℂ _ (c_n i) *
        extractRatio_ℂ (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (augE0Idx hF (ep_fn P 𝔫 cl))
          (extBaseSectionC (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (s_n i).val)) ≠ 0)
    (s₀ : RMLevelIndex (P.t cl) (ep_fn P 𝔫 cl).e (extEvenLevel F 𝔫))
    (H : AddSubgroup (RMLevelIndex (P.t cl) (ep_fn P 𝔫 cl).e (extEvenLevel F 𝔫)))
    (hH : H < ⊤)
    (hy_ev : ∀ s, s - s₀ ∉ H →
      y (extRatioA (ep_fn P 𝔫 cl) (augE0Idx hF (ep_fn P 𝔫 cl)) (Sum.inr (Sum.inl s))) = 0) :
    False := by
  let ep := ep_fn P 𝔫 cl
  let D := D_cl P 𝔫 d_glob cl
  let hD := D_cl_pos P 𝔫 hd cl
  let j0 := augE0Idx hF ep
  let _ := y0CAlgebra ep (W_ℂ ep j0.1)
  let pkg := pkg_fn hF P 𝔫 cl
  have _ : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have _ : IsDomain Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1) :=
    have := j0.2; ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j0.1)).isDomain _
  have _ := finiteType_W_ℂ ep j0.1
  let r_sum : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1) :=
    ∑ i : Fin m_n, algebraMap ℂ _ (c_n i) *
      extractRatio_ℂ ep D j0 (extBaseSectionC ep D (s_n i).val)
  have hr_ne : r_sum ≠ 0 := fun h0 ↦ hy_r (by change y r_sum = 0; rw [h0, map_zero])
  obtain ⟨g_good, hg_ne, hg_pt⟩ := exists_good_section_of_sheetPackage ep j0 pkg
  have : Finite (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) := ep.instFiniteEven
  have : Fintype (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) := Fintype.ofFinite _
  let S : Finset Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1) :=
    insert r_sum (Finset.univ.image fun s ↦ extRatioA ep j0 (Sum.inr (Sum.inl s)))
  have h_approx (k : ℕ) : ∃ (τ : HilbertHalfSpace F)
      (hz : (fun w ↦ (τ w : ℂ)) ∈ V_chart ep j0.1),
      (evChart_ext ep j0 r_sum).eval hz ≠ 0 ∧
        ∀ u ∈ S, ‖(evChart_ext ep j0 u).eval hz - y u‖ < 1 / (k + 1 : ℝ) := by
    obtain ⟨χ, hχ_ne, hχ_close⟩ := exists_hom_ne_zero_close_of_finiteType_domain
      (r_sum * g_good) (mul_ne_zero hr_ne hg_ne) y S (ε := 1 / (k + 1 : ℝ)) (by positivity)
    obtain ⟨τ, hz, hτ_ev⟩ := hg_pt χ (mul_ne_zero_iff.mp (by rwa [← map_mul])).2
    refine ⟨τ, hz, ?_, fun u hu ↦ by rw [hτ_ev u]; exact hχ_close u hu⟩
    rw [hτ_ev r_sum]; exact (mul_ne_zero_iff.mp (by rwa [← map_mul])).1
  choose τ_seq hz_seq hr_seq hS_seq using h_approx
  obtain ⟨ψ, δ, γ, hψ_mono, hδ_mem, hγ_mem, h_dich⟩ :=
    exists_subseq_compact_or_cusp_escape P 1 cl (extThetaLevelGroup_le_one ep) τ_seq
  have hε_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((ψ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop).congr fun k ↦ by simp
  have hχ_tend (u : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1)) (hu : u ∈ S) :
      Tendsto (fun k ↦ (evChart_ext ep j0 u).eval (hz_seq (ψ k))) atTop (𝓝 (y u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_tend ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk' := hN k hk
    have hpos : 0 < (1 : ℝ) / ((ψ k : ℝ) + 1) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hk'
    rw [Complex.dist_eq]
    exact (hS_seq (ψ k) u hu).trans hk'
  have hγ_ev (k : ℕ) : ∃ hz' : (fun w ↦ ((γ k • τ_seq (ψ k)) w : ℂ)) ∈ V_chart ep j0.1,
      ∀ u, (evChart_ext ep j0 u).eval hz' = (evChart_ext ep j0 u).eval (hz_seq (ψ k)) := by
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ_seq (ψ k) w : ℂ)) = τ_seq (ψ k) :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ_seq (ψ k) w).im_pos
    obtain ⟨hz', h_eq⟩ := extTheta_smul_eval hF ep j0 (hγ_mem k) (hz_seq (ψ k))
    have hev_congr : ∀ (u : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j0.1))
        {z₁ z₂ : InfinitePlace F → ℂ} (hz₁ : z₁ ∈ V_chart ep j0.1) (hz₂ : z₂ ∈ V_chart ep j0.1),
        z₁ = z₂ → (evChart_ext ep j0 u).eval hz₁ = (evChart_ext ep j0 u).eval hz₂ := by
      rintro u z₁ _ hz₁ hz₂ rfl; rfl
    refine ⟨by simpa only [hτ_eq] using hz', fun u ↦ ?_⟩
    exact (hev_congr u _ hz' (by rw [hτ_eq])).trans (h_eq u)
  choose hz'_seq h_γeq using hγ_ev
  rcases h_dich with ⟨z_lim, hz_lim⟩ | h_cusp
  · let δ_inv := δ⁻¹
    have hδ_inv : δ_inv ∈ GL2Plus F := inv_mem_GL2Plus hδ_mem
    let τ_lim : HilbertHalfSpace F := δ_inv • z_lim
    have hγ_tend : Tendsto (fun k ↦ γ k • τ_seq (ψ k)) atTop (𝓝 τ_lim) := by
      have heq : (fun k ↦ γ k • τ_seq (ψ k)) = fun k ↦ δ_inv • ((δ * γ k) • τ_seq (ψ k)) := by
        ext k w; simp [δ_inv, mul_smul]
      rw [heq]
      have hcont : Continuous (fun z : HilbertHalfSpace F ↦ δ_inv • z) :=
        continuous_pi fun w ↦
          ((continuous_const_smul (toGLReal w δ_inv)).comp (continuous_apply w))
      exact hcont.continuousAt.tendsto.comp hz_lim
    have h_cont_hol : ∀ (φ₀ : HolomorphicHalfSpaceRing F), Continuous φ₀.1 := fun φ₀ ↦ by
      have hcon : ContinuousOn (fun z : InfinitePlace F → ℂ ↦
          φ₀.1 fun w ↦ UpperHalfPlane.ofComplex (z w)) (halfSpaceSet F) :=
        fun z hz ↦ (φ₀.2 z hz).continuousWithinAt
      have hcomp := hcon.comp_continuous
        (continuous_pi fun w ↦ UpperHalfPlane.continuous_coe.comp (continuous_apply w))
        fun τ w ↦ (τ w).im_pos
      refine hcomp.congr fun τ ↦ ?_
      exact congrArg φ₀.1 (funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos)
    have hev_zero : ∀ s, s - s₀ ∉ H →
        rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
          (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ_lim = 0 := fun s hs ↦ by
      let a_s : ExtIndex ep := Sum.inr (Sum.inl s)
      have h_id (k : ℕ) : (rmExtNullForm ep a_s).1 (γ k • τ_seq (ψ k)) =
          (evChart_ext ep j0 (extRatioA ep j0 a_s)).eval (hz'_seq k) *
            (rmExtNullForm ep j0.1).1 (γ k • τ_seq (ψ k)) := by
        have hτ : (fun w ↦ UpperHalfPlane.ofComplex ((γ k • τ_seq (ψ k)) w : ℂ)) =
            γ k • τ_seq (ψ k) :=
          funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos _
        have he := extRatioA_eval ep j0 a_s (hz'_seq k)
        rw [hτ] at he
        rw [he, div_mul_cancel₀ _ (by simpa only [hτ] using (hz'_seq k).2)]
      have hlhs : Tendsto (fun k ↦ (rmExtNullForm ep a_s).1 (γ k • τ_seq (ψ k))) atTop
          (𝓝 ((rmExtNullForm ep a_s).1 τ_lim)) :=
        (h_cont_hol (rmExtNullForm ep a_s)).continuousAt.tendsto.comp hγ_tend
      have hrhs1 : Tendsto (fun k ↦ (evChart_ext ep j0 (extRatioA ep j0 a_s)).eval (hz'_seq k))
          atTop (𝓝 0) := by
        have hsS : extRatioA ep j0 a_s ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s))
        have ht := hχ_tend _ hsS
        rw [hy_ev s hs] at ht
        exact ht.congr fun k ↦ (h_γeq k _).symm
      have hrhs2 : Tendsto (fun k ↦ (rmExtNullForm ep j0.1).1 (γ k • τ_seq (ψ k))) atTop
          (𝓝 ((rmExtNullForm ep j0.1).1 τ_lim)) :=
        (h_cont_hol (rmExtNullForm ep j0.1)).continuousAt.tendsto.comp hγ_tend
      have h0 : (rmExtNullForm ep a_s).1 τ_lim = 0 :=
        tendsto_nhds_unique hlhs (by
          have hmul := hrhs1.mul hrhs2
          simpa only [zero_mul, ← h_id] using hmul)
      have hpow : (rmExtNullForm ep a_s).1 τ_lim =
          (rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
            (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ_lim ^ 4) ^
              (2 ^ Module.finrank ℚ F) := by
        change rmExtNullCoords ep τ_lim a_s = _; dsimp only [a_s, rmExtNullCoords]
        rw [← pow_mul, mul_comm (4 : ℕ) (2 ^ Module.finrank ℚ F)]
      rw [hpow] at h0
      exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero h0)
    obtain ⟨s, hs, hne⟩ := not_subset_properCoset_rmThetaAb_four ep τ_lim s₀ hH
    exact hne (hev_zero s hs)
  · let δ_inv := δ⁻¹
    have hδ_inv : δ_inv ∈ GL2Plus F := inv_mem_GL2Plus hδ_mem
    let W : ℤ := ((d_glob * W_tot P 𝔫 : ℕ) : ℤ)
    let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
    have hW_eq : W = (D : ℤ) * w0 := by
      have hdw := D_cl_mul_W0 P 𝔫 d_glob cl
      dsimp only [W, w0, W0_val, D]
      exact_mod_cast hdw.symm
    have h_sl_eq (k : ℕ) : slash W δ_inv φ ((δ * γ k) • τ_seq (ψ k)) =
        (evChart_ext ep j0 r_sum).eval (hz_seq (ψ k)) *
          (slash w0 δ_inv (fun τ ↦ (rmExtNullForm ep j0.1).1 τ) ((δ * γ k) • τ_seq (ψ k))) ^ D := by
      have hδ_act : δ_inv • ((δ * γ k) • τ_seq (ψ k)) = γ k • τ_seq (ψ k) := by
        rw [← mul_smul]; simp [δ_inv, ← mul_assoc]
      have hτ : (fun w ↦ UpperHalfPlane.ofComplex ((γ k • τ_seq (ψ k)) w : ℂ)) =
          γ k • τ_seq (ψ k) :=
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos _
      have hφ_pt : φ (γ k • τ_seq (ψ k)) =
          (evChart_ext ep j0 r_sum).eval (hz'_seq k) *
            ((rmExtNullForm ep j0.1).1 (γ k • τ_seq (ψ k))) ^ D := by
        rw [hφ_eq]
        have hterm (i : Fin m_n) : (anFun_ℂ ep hD (extBaseSectionC ep D (s_n i).val)).1
            (γ k • τ_seq (ψ k)) =
            (evChart_ext ep j0 (extractRatio_ℂ ep D j0 (extBaseSectionC ep D (s_n i).val))).eval (hz'_seq k) *
              ((rmExtNullForm ep j0.1).1 (γ k • τ_seq (ψ k))) ^ D := by
          have ha := anFun_ℂ_eq_chart ep hD (extBaseSectionC ep D (s_n i).val) j0 (hz'_seq k)
          rwa [hτ] at ha
        have hsum_step : (∑ i : Fin m_n, c_n i * (anFun_ℂ (ep_fn P 𝔫 cl) (D_cl_pos P 𝔫 hd cl)
              (extBaseSectionC (ep_fn P 𝔫 cl) (D_cl P 𝔫 d_glob cl) (s_n i).val)).1 (γ k • τ_seq (ψ k))) =
            ∑ i : Fin m_n, c_n i *
              ((evChart_ext ep j0 (extractRatio_ℂ ep D j0 (extBaseSectionC ep D (s_n i).val))).eval (hz'_seq k) *
                ((rmExtNullForm ep j0.1).1 (γ k • τ_seq (ψ k))) ^ D) :=
          Finset.sum_congr rfl fun i _ ↦ congrArg _ (hterm i)
        rw [hsum_step]
        have h_alg : (evChart_ext ep j0 r_sum).eval (hz'_seq k) =
            ∑ i : Fin m_n, c_n i *
              (evChart_ext ep j0 (extractRatio_ℂ ep D j0 (extBaseSectionC ep D (s_n i).val))).eval (hz'_seq k) := by
          change ((openHolEvalAlgHom (hz'_seq k)).comp (evChart_ext ep j0)) r_sum = _
          dsimp only [r_sum]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, AlgHom.commutes]; rfl
        rw [h_alg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hpow_sl := congrFun (slash_pow w0 δ_inv (fun τ ↦ (rmExtNullForm ep j0.1).1 τ) D)
        ((δ * γ k) • τ_seq (ψ k))
      rw [← hW_eq] at hpow_sl
      change slash W δ_inv φ ((δ * γ k) • τ_seq (ψ k)) = _
      rw [slash, hδ_act, hφ_pt, h_γeq k r_sum, ← hpow_sl]
      simp only [slash, hδ_act]; ring
    obtain ⟨M, L, hL_ne, _, hL_all⟩ := exists_finite_cusp_limit_rays_ext hF ep
    obtain ⟨ν, c_ray, hc_ray, hL_ν⟩ := hL_all δ_inv hδ_inv
    have hL_j0 : Tendsto (slash w0 δ_inv (fun τ ↦ (rmExtNullForm ep j0.1).1 τ))
        (atImInfty (F := F)) (𝓝 (c_ray * L ν j0.1)) := hL_ν j0.1
    have hlim_nz : Tendsto (fun k ↦ slash W δ_inv φ ((δ * γ k) • τ_seq (ψ k))) atTop
        (𝓝 (y r_sum * (c_ray * L ν j0.1) ^ D)) := by
      have h1 := hχ_tend r_sum (Finset.mem_insert_self _ _)
      have h2 := (hL_j0.comp h_cusp).pow D
      refine (h1.mul h2).congr fun k ↦ (h_sl_eq k).symm
    have hlim_z : Tendsto (fun k ↦ slash W δ_inv φ ((δ * γ k) • τ_seq (ψ k))) atTop (𝓝 0) :=
      (hφ_cusp δ_inv hδ_inv).comp h_cusp
    have h_eq0 := tendsto_nhds_unique hlim_nz hlim_z
    exact mul_ne_zero hy_r (pow_ne_zero D (mul_ne_zero hc_ray (hL_ne ν))) h_eq0

end CuspCompactHelpers

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
