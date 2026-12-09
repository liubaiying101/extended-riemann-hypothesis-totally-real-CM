module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGAGA
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.FormalQEmbed
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Fourier / `q`-Expansion Compatibility for `C0_ext` (`ExtQExpCompat`)

Connects the algebraic cusp expansion `qOExt ep D s_O` (over `O_ext ep` with lattice
`rmExtQLattice ep`) to the analytic Fourier coefficients `fourierCoeff (periodIdeal P cl)`
of `(an_ext hF ep pkg hd s_C).1` for `s_C = extBaseChangeSectionsEquiv ep D (1 ⊗ₜ (1 ⊗ₜ s_O))`
when periodic under `periodIdeal P cl` and invariant under `totallyPositiveIntegerUnits`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain Limits NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ExtQExpCompatibility

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

private lemma sum_abs_dualEquiv_le' (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      (b.1 = 0 ∨ NumberField.IsTotallyPositive b.1) →
      ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w : InfinitePlace F, realEmb w b.1 := by
  let e := basisOfFractionalIdeal F I
  let K : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun b hb ↦ ?_⟩
  have hnn (w) : 0 ≤ realEmb w b.1 := hb.elim (fun h ↦ by simp [h]) fun hp ↦
    (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
  have htr (j) : ((dualEquiv I b j : ℤ) : ℝ) = ∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) := by
    exact_mod_cast (show ((dualEquiv I b j : ℤ) : ℂ) =
        ((∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) : ℝ) : ℂ) by
      rw [← Rat.cast_intCast, dualEquiv_apply I b j, trace_eq_sum_realEmb, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [e])
  calc ∑ j, |(dualEquiv I b j : ℝ)| = ∑ j, |∑ w, realEmb w b.1 * realEmb w (e j)| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [htr]
    _ ≤ ∑ j, ∑ w, realEmb w b.1 * |realEmb w (e j)| := Finset.sum_le_sum fun j _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun w _ ↦ by
          rw [abs_mul, abs_of_nonneg (hnn w)]
    _ = ∑ w, (∑ j, |realEmb w (e j)|) * realEmb w b.1 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ K * ∑ w, realEmb w b.1 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right
          ((Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|) (Finset.mem_univ w)).trans
            (le_max_right _ _)) (hnn w)

private lemma summable_exp_neg_abs_pi' {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ι → ℤ ↦ Real.exp (-c * ∑ j, |(n j : ℝ)|)) := by
  let f : ℤ → ℝ := fun m ↦ Real.exp (-c * |(m : ℝ)|)
  have hfn : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm],
     hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm]⟩
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine summable_of_sum_le (c := (∑' m, f m) ^ Fintype.card ι)
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  let s : Finset ℤ := Finset.univ.biUnion fun j ↦ u.image (· j)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hn ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hn⟩)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq
    (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ m ↦ f m), Finset.prod_const, Finset.card_univ])).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)

private lemma isConvergentQSeries_of_isPeriodic_an_ext (P : PolarizationData F) (cl : NarrowClassGroup F)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic (periodIdeal P cl) φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
      ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z) :
    IsConvergentQSeries (⟨fun μ ↦ fourierCoeff (periodIdeal P cl) φ μ.1⟩ : FormalQSeries F (P.t cl) ℂ) φ := by
  intro τ
  let I := periodIdeal P cl
  have hhas := hasSum_fourier hhol hper hbdd hunit τ
  let emb : PosSupport (P.t cl) → {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun μ ↦ ⟨μ.1, (dual_periodIdeal P cl).symm ▸ μ.2.1⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hnorm0 : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      b ∉ Set.range emb → ‖fourierCoeff I φ b.1 * eF b.1 τ‖ = 0 := fun b hb ↦ by
    by_cases h0 : fourierCoeff I φ b.1 = 0
    · simp [h0]
    · have hb_t : b.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← dual_periodIdeal P cl]; exact b.2
      exact absurd ⟨⟨b.1, hb_t, fourierCoeff_support_totallyPositive hhol hper hbdd hunit h0⟩, rfl⟩ hb
  have hval0 : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      b ∉ Set.range emb → fourierCoeff I φ b.1 * eF b.1 τ = 0 := fun b hb ↦ by
    by_cases h0 : fourierCoeff I φ b.1 = 0
    · simp [h0]
    · have hb_t : b.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← dual_periodIdeal P cl]; exact b.2
      exact absurd ⟨⟨b.1, hb_t, fourierCoeff_support_totallyPositive hhol hper hbdd hunit h0⟩, rfl⟩ hb
  have hsum_b : Summable fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
      ‖fourierCoeff I φ b.1 * eF b.1 τ‖ := by
    let y' : InfinitePlace F → ℝ := fun w ↦ (τ w).im / 2
    have hy' (w) : 0 < y' w := half_pos (τ w).im_pos
    obtain ⟨t₁, _, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y' hy').norm.continuousOn
    obtain ⟨K_d, hK_d, hKb⟩ := sum_abs_dualEquiv_le' I
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty y'
    have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hy' w
    let C : ℝ := ‖φ (realLinCombAt I y' hy' t₁)‖
    have hC0 : 0 ≤ C := norm_nonneg _
    have hle_b (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
        ‖fourierCoeff I φ b.1 * eF b.1 τ‖ ≤ C * Real.exp (-(2 * Real.pi * δ / K_d) * ∑ j, |(dualEquiv I b j : ℝ)|) := by
      by_cases h0 : fourierCoeff I φ b.1 = 0
      · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg hC0 (Real.exp_pos _).le
      have hbpos := fourierCoeff_support_totallyPositive hhol hper hbdd hunit h0
      have hnn (w) : 0 ≤ realEmb w b.1 := hbpos.elim (fun h ↦ by simp [h]) fun hp ↦
        (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
      have heF_eq : ‖eF b.1 τ‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w b.1 * (τ w).im) := by
        simp [eF, Complex.norm_exp, Complex.mul_re, Finset.mul_sum]
      rw [norm_mul, heF_eq]
      refine (mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_exp hhol hper y' hy' (fun _ ht ↦ ht₁ ht) b.1)
        (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
      have h1 : δ * ∑ w, realEmb w b.1 ≤ ∑ w, realEmb w b.1 * ((τ w).im - y' w) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ by
          have hyw : y' w + y' w = (τ w).im := add_halves _
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [Finset.inf'_le y' (Finset.mem_univ w), hyw]) (hnn w)
      have hck : 2 * Real.pi * δ / K_d * K_d = 2 * Real.pi * δ := div_mul_cancel₀ _ hK_d.ne'
      calc 2 * Real.pi * ∑ w, realEmb w b.1 * y' w + -2 * Real.pi * ∑ w, realEmb w b.1 * (τ w).im
          = -2 * Real.pi * ∑ w, realEmb w b.1 * ((τ w).im - y' w) := by simp only [mul_sub, Finset.sum_sub_distrib]; ring
        _ ≤ -(2 * Real.pi * (δ * ∑ w, realEmb w b.1)) := by nlinarith [Real.pi_pos]
        _ = -(2 * Real.pi * δ / K_d * (K_d * ∑ w, realEmb w b.1)) := by rw [← mul_assoc (2 * Real.pi * δ / K_d), hck]; ring
        _ ≤ -(2 * Real.pi * δ / K_d) * ∑ j, |(dualEquiv I b j : ℝ)| := by
            rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left (hKb b hbpos) (by positivity))
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_b
      (((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi' (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hδ) hK_d))).mul_left _)
  exact ⟨(Function.Injective.summable_iff hemb hnorm0).mpr hsum_b,
    (Function.Injective.hasSum_iff hemb hval0).mpr hhas⟩

/-- Base change of an `O_ext`-section `s_O` to `Γ(L0ℂ^{⊗ D}, ⊤)`. -/
def extBaseSectionC (ep : ExtParams P 𝔫 cl) (D : ℕ)
    (s_O : Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤)) :
    Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
  letI : (Y0Ext_O ep).Over (Spec (.of (O_ext ep))) := ⟨sY0Ext (C_ext_O ep)⟩
  letI : Module (O_ext ep) Γ((TauCeti.tensorPow (L0Ext_O ep) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule (O_ext ep) _ ⊤
  letI : (Y0ℂ (C_ext_O ep)).Over (Spec (.of ℂ)) := ⟨sY0ℂ ep⟩
  letI : Module ℂ Γ((TauCeti.tensorPow (L0ℂ (C_ext_O ep)) D).obj, ⊤) :=
    Scheme.Modules.sectionsBaseModule ℂ _ ⊤
  letI : Algebra (K_ext ep) ℂ := (ιK_ext ep).toAlgebra
  extBaseChangeSectionsEquiv ep D (1 ⊗ₜ[K_ext ep] ((1 : K_ext ep) ⊗ₜ[O_ext ep] s_O))

/-- **Cusp `q`-expansion compatibility for `C0_ext`:** for any global section `s_O` of
`L0Ext_O^{⊗ D}` whose complex analytification `φ = an_ext (extBaseSectionC ep D s_O)` is
`(periodIdeal P cl)`-periodic and `U⁺`-invariant, every Fourier coefficient at `ν ∈ (P.t cl)_+ ∪ {0}`
matches `ιO_ext ep` applied to the `(rmExtQLattice ep)`-coefficient of `qOExt ep D s_O` (or `0` if
`ν ∉ rmExtQLattice ep`). -/
theorem fourierCoeff_an_ext_of_tmul (hF : 2 ≤ Module.finrank ℚ F) (ep : ExtParams P 𝔫 cl)
    (pkg : ExtSheetPackage ep) {d : ℕ} (hd : 0 < d)
    (s_O : Γ((TauCeti.tensorPow (L0Ext_O ep) (extIndexInOne ep * d)).obj, ⊤))
    (hper : IsPeriodic (periodIdeal P cl) (an_ext hF ep pkg hd (extBaseSectionC ep _ s_O)).1)
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
      ∀ z, (an_ext hF ep pkg hd (extBaseSectionC ep _ s_O)).1
        (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) =
        (an_ext hF ep pkg hd (extBaseSectionC ep _ s_O)).1 z)
    (ν : PosSupport (P.t cl)) :
    fourierCoeff (periodIdeal P cl) (an_ext hF ep pkg hd (extBaseSectionC ep _ s_O)).1 ν.1 =
      ιO_ext ep (if h : ν.1 ∈ (rmExtQLattice ep : FractionalIdeal (𝓞 F)⁰ F)
        then (qOExt ep (extIndexInOne ep * d) s_O).1.coeff ⟨ν.1, h, ν.2.2⟩ else 0) := by
  let D := extIndexInOne ep * d
  have hD : 0 < D := mul_pos (extIndexInOne_pos ep) hd
  let s_C := extBaseSectionC ep D s_O
  let φ := (an_ext hF ep pkg hd s_C).1
  let j₀ : ExtNonemptyIdx ep := ⟨Sum.inl (Sum.inl 0), W_ℂ_zero_nonempty ep⟩
  have hhol : IsHolomorphic φ := (mem_classicalSubgroupForms_iff.mp (an_ext hF ep pkg hd s_C).2).2.1
  have hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ) := isPeriodic_const_an_ext_atImInfty hF ep pkg hd s_C
  let F_φ : FormalQSeries F (P.t cl) ℂ := ⟨fun μ ↦ fourierCoeff (periodIdeal P cl) φ μ.1⟩
  have hF_conv : IsConvergentQSeries F_φ φ :=
    isConvergentQSeries_of_isPeriodic_an_ext P cl hhol hper hbdd hunit
  let r_O : Γ(Y0Ext_O ep, W0_ext ep) := extractRatio_W0_ext ep D s_O
  obtain ⟨p_V0, b_V0, hkey_alg, hb_q0_ne⟩ := exists_V0_ratio_of_W0 ep r_O
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  let hch := Classical.choose_spec
    ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart (Sum.inl (Sum.inl 0)))
  let π₀ := Classical.choose hch; have hπ₀ := Classical.choose_spec hch
  obtain ⟨Q, hQ⟩ := hπ₀.1 b_V0
  obtain ⟨P_mv, hP_mv⟩ := hπ₀.1 p_V0
  let denom := rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)
  let num := fun j ↦ rmExtCoordQSeries ep j (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)
  let q_of : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep)) → FormalQSeries F (rmExtQLattice ep) (O_ext ep) :=
    fun Mv ↦ ∑ s ∈ Mv.support, FormalQSeries.constHom (Mv.coeff s) *
      denom ^ (Mv.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, num j ^ s j
  have hq_chart (Mv : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) :
      denom ^ Mv.totalDegree *
        (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
          (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) (π₀ Mv)).1 =
        q_of Mv := by
    let uinv : FormalQSeries F (rmExtQLattice ep) (O_ext ep) :=
      ↑((isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).unit⁻¹)
    have hch_eq : (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
          (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) (π₀ Mv)).1 =
        MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ num j * uinv) Mv := by
      dsimp only [rmExtNullChartToFormalRingQ0]; exact affineChartQSeriesHom_apply π₀ hπ₀.1 _ _ Mv
    rw [hch_eq]
    exact clear_denom_eval₂_ext FormalQSeries.constHom num denom uinv
      (isUnit_rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)).mul_val_inv Mv
  have hq_rel : (qOExt ep D s_O).1 * (denom ^ P_mv.totalDegree * q_of Q) =
      denom ^ Q.totalDegree * q_of P_mv * denom ^ D := by
    have hq0 := congrArg (fun x : Q0_ext ep ↦ x.1) (congrArg (qO_V0_ext ep) hkey_alg)
    rw [map_mul, qO_V0_ext_comp_ν0, qO_V0_ext_comp_ν0, ← hQ, ← hP_mv] at hq0
    change (qO_V0_ext ep r_O * denomQ0_ext ep ^ D).1 * (denom ^ P_mv.totalDegree * q_of Q) = _
    have hmul : (qO_V0_ext ep r_O * denomQ0_ext ep ^ D).1 = (qO_V0_ext ep r_O).1 * denom ^ D := rfl
    let c_Q := (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
      (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) (π₀ Q)).1
    let c_P := (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
      (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) (π₀ P_mv)).1
    have hq0' : (qO_V0_ext ep r_O).1 * c_Q = c_P := hq0
    rw [hmul, ← hq_chart Q, ← hq_chart P_mv]
    calc ((qO_V0_ext ep r_O).1 * denom ^ D) * (denom ^ P_mv.totalDegree * (denom ^ Q.totalDegree * c_Q))
        = denom ^ Q.totalDegree * (denom ^ P_mv.totalDegree * ((qO_V0_ext ep r_O).1 * c_Q)) * denom ^ D := by ring
      _ = denom ^ Q.totalDegree * (denom ^ P_mv.totalDegree * c_P) * denom ^ D := by rw [hq0']
  have hq_denomQ_ne : denom ^ P_mv.totalDegree * q_of Q ≠ 0 := by
    let : IsDomain (FormalQSeries F (rmExtQLattice ep) (O_ext ep)) := isDomain_formalQSeries
    have hd_ne : denom ≠ 0 := fun h0 ↦ denomQ0_ext_ne_zero ep (Subtype.ext h0)
    have hQ_chart_ne : (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
        (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) (π₀ Q)).1 ≠ 0 := by
      rw [hQ, ← qO_V0_ext_comp_ν0]; exact fun h0 ↦ hb_q0_ne (Subtype.ext h0)
    exact mul_ne_zero (pow_ne_zero _ hd_ne) (by rw [← hq_chart Q]; exact mul_ne_zero (pow_ne_zero _ hd_ne) hQ_chart_ne)
  let polyHol (Mv : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) :
      HolomorphicHalfSpaceRing F :=
    ∑ s ∈ Mv.support, (algebraMap ℂ (HolomorphicHalfSpaceRing F) (ιO_ext ep (Mv.coeff s))) *
      rmExtNullForm ep (Sum.inl (Sum.inl 0)) ^ (Mv.totalDegree - s.sum fun _ k ↦ k) *
      ∏ j ∈ s.support, rmExtNullForm ep j ^ s j
  let φHol : HolomorphicHalfSpaceRing F := ⟨φ, hhol⟩
  let LHS_hol : HolomorphicHalfSpaceRing F :=
    φHol * (rmExtNullForm ep (Sum.inl (Sum.inl 0)) ^ P_mv.totalDegree * polyHol Q)
  let RHS_hol : HolomorphicHalfSpaceRing F :=
    rmExtNullForm ep (Sum.inl (Sum.inl 0)) ^ Q.totalDegree * polyHol P_mv *
      rmExtNullForm ep (Sum.inl (Sum.inl 0)) ^ D
  obtain ⟨z₀, hz₀⟩ := V_chart_zero_nonempty ep
  have h_eq_V : ∀ z ∈ V_chart ep (Sum.inl (Sum.inl 0)),
      LHS_hol.1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) =
        RHS_hol.1 (fun p ↦ UpperHalfPlane.ofComplex (z p)) := fun z hz ↦ by
    let τ : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (z p)
    have h0_ne : rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ≠ 0 := hz.2
    have han_chart := anFun_ℂ_eq_chart ep hD s_C j₀ hz
    change φ τ = (evChart_ext ep j₀ (extractRatio_ℂ ep D j₀ s_C)).eval hz *
      rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ D at han_chart
    dsimp only [s_C, extBaseSectionC] at han_chart
    rw [extractRatio_ℂ_baseChange_tmul ep hD s_O] at han_chart
    have hev_eq := congrArg (fun x ↦ (evChart_ext ep j₀
        (((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom x)).eval hz) hkey_alg
    simp only [map_mul] at hev_eq
    have h_pY0_ν (x : Γ((C_ext_O ep).scheme.left, V0_ext ep)) :
        ((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom (((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom x) =
          ((ν0ℂ ep).appLE (V_ℂ ep j₀.1) (W_ℂ ep j₀.1) (W_ℂ_eq_preimage_V_ℂ ep j₀.1).le).hom
            (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom x) := by
      have h1 := Scheme.Hom.appLE_comp_appLE (pY0ℂ ep) (ν0Ext (C_ext_O ep)) (V0_ext ep) (W0_ext ep)
        (W_ℂ ep j₀.1) le_rfl le_rfl
      have h2 := Scheme.Hom.appLE_comp_appLE (ν0ℂ ep) (pC_extℂ ep) (V0_ext ep) (V_ℂ ep j₀.1)
        (W_ℂ ep j₀.1) le_rfl (W_ℂ_eq_preimage_V_ℂ ep j₀.1).le
      change (((ν0Ext (C_ext_O ep)).app (V0_ext ep) ≫ (pY0ℂ ep).appLE _ _ _).hom) x =
        (((pC_extℂ ep).appLE _ _ _ ≫ (ν0ℂ ep).appLE _ _ _).hom) x
      rw [Scheme.Hom.app_eq_appLE, h1, h2]
      exact ConcreteCategory.congr_hom (by congr 1; exact (ν0ℂ_fst ep).symm) x
    rw [← hQ, ← hP_mv, h_pY0_ν, h_pY0_ν, evChart_ext_comp_ν0ℂ, evChart_ext_comp_ν0ℂ] at hev_eq
    have hpoly_val (Mv : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) :
        (polyHol Mv).1 τ = ∑ s ∈ Mv.support, ιO_ext ep (Mv.coeff s) *
          rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (Mv.totalDegree - s.sum fun _ k ↦ k) *
          ∏ j ∈ s.support, rmExtNullCoords ep τ j ^ s j := by
      simp [polyHol]; rfl
    have hQ_clear : rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ Q.totalDegree *
        (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ Q))).eval hz =
        (polyHol Q).1 τ := by
      rw [eval_evC_mvPoly ep Q hz, hpoly_val Q]; exact clear_denom_eval₂_ext (ιO_ext ep) (rmExtNullCoords ep τ) _ _
        (mul_inv_cancel₀ h0_ne) Q
    have hP_clear : rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ P_mv.totalDegree *
        (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ P_mv))).eval hz =
        (polyHol P_mv).1 τ := by
      rw [eval_evC_mvPoly ep P_mv hz, hpoly_val P_mv]; exact clear_denom_eval₂_ext (ιO_ext ep) (rmExtNullCoords ep τ) _ _
        (mul_inv_cancel₀ h0_ne) P_mv
    have hmul_ev : ((evChart_ext ep j₀ (((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom r_O)).eval hz *
          (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ Q))).eval hz) =
        (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ P_mv))).eval hz := by
      rw [← HolomorphicOnOpen.eval_mul]; exact hev_eq
    change φ τ * (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ P_mv.totalDegree * (polyHol Q).1 τ) =
      rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ Q.totalDegree * (polyHol P_mv).1 τ *
        rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ D
    rw [han_chart, ← hQ_clear, ← hP_clear]
    let xR := (evChart_ext ep j₀ (((pY0ℂ ep).appLE (W0_ext ep) (W_ℂ ep j₀.1) le_rfl).hom r_O)).eval hz
    let xQ := (evC_ext ep j₀.1 (((pC_extℂ ep).appLE (V0_ext ep) (V_ℂ ep j₀.1) le_rfl).hom (π₀ Q))).eval hz
    let x0 := rmExtNullCoords ep τ (Sum.inl (Sum.inl 0))
    change (xR * x0 ^ D) * (x0 ^ P_mv.totalDegree * (x0 ^ Q.totalDegree * xQ)) =
      x0 ^ Q.totalDegree * (x0 ^ P_mv.totalDegree * _) * x0 ^ D
    rw [← hmul_ev]; change (xR * x0 ^ D) * (x0 ^ P_mv.totalDegree * (x0 ^ Q.totalDegree * xQ)) =
      x0 ^ Q.totalDegree * (x0 ^ P_mv.totalDegree * (xR * xQ)) * x0 ^ D; ring
  have h_hol_eq : LHS_hol = RHS_hol := by
    by_contra hne
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (((isOpen_V_chart ep (Sum.inl (Sum.inl 0))).inter isOpen_halfSpaceSet).mem_nhds ⟨hz₀, hz₀.1⟩)
    obtain ⟨z₁, hz₁_ball, hz₁_nz⟩ := halfSpaceSet_restrict_ne_zero (sub_ne_zero.mpr hne) hr
      (fun z hz ↦ (hr_sub hz).2)
    exact hz₁_nz (sub_eq_zero.mpr (h_eq_V z₁ (hr_sub hz₁_ball).1))
  let M_both_frac : FractionalIdeal (𝓞 F)⁰ F :=
    (rmExtQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ⊔ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  have hM_ne : M_both_frac ≠ 0 := fun h0 ↦ Units.ne_zero (P.t cl)
    (le_bot_iff.mp (le_sup_right.trans h0.le))
  let M_both : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 M_both_frac hM_ne
  have hle1 : (rmExtQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ≤ (M_both : FractionalIdeal (𝓞 F)⁰ F) := le_sup_left
  have hle2 : (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ≤ (M_both : FractionalIdeal (𝓞 F)⁰ F) := le_sup_right
  let emb1 := formalQSeriesEmbed hle1 ℂ; let emb2 := formalQSeriesEmbed hle2 ℂ
  have h_eq_tau (τ : HilbertHalfSpace F) :
      φ τ * (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ P_mv.totalDegree * (polyHol Q).1 τ) =
      rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ Q.totalDegree * (polyHol P_mv).1 τ *
        rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ D :=
    congrArg (fun g : HolomorphicHalfSpaceRing F ↦ g.1 τ) h_hol_eq
  have hdenom_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries (ιO_ext ep) denom)
      (fun τ ↦ rmExtNullCoords ep τ (Sum.inl (Sum.inl 0))) := by
    change IsConvergentQSeries (TateCuspData.mapFormalQSeries (ιO_ext ep)
      (rmExtCoordQSeries ep (Sum.inl (Sum.inl 0)) (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep))) _
    rw [rmExtCoordQSeries_map,
      show Units.map (ιO_ext ep).toMonoidHom (ζ_aug_ext ep) = zetaLevelComplex (P.t cl) ep.e 1 ep.r' from
        Units.ext (hζ_aug_ext ep),
      show Units.map (ιO_ext ep).toMonoidHom (ζ_ev_ext ep) = zetaEvenComplex ep from
        Units.ext (hζ_ev_ext ep),
      show Units.map (ιO_ext ep).toMonoidHom (ζ_sep_ext ep) = zetaSepComplex ep from
        Units.ext (hζ_sep_ext ep)]
    exact isConvergentQSeries_rmExtCoordQSeries ep (Sum.inl (Sum.inl 0))
  have hQ_conv := ext_qhom_isConvergent (ιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
    (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) Q
  have hP_conv := ext_qhom_isConvergent (ιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
    (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) P_mv
  have hpoly_val' (Mv : MvPolynomial (ExtIndex ep) (CommRingCat.of (O_ext ep))) (τ : HilbertHalfSpace F) :
      (polyHol Mv).1 τ = ∑ s ∈ Mv.support, ιO_ext ep (Mv.coeff s) *
        rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (Mv.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, rmExtNullCoords ep τ j ^ s j := by
    simp [polyHol]; rfl
  have hL_conv : IsConvergentQSeries
      (emb2 F_φ * emb1 (TateCuspData.mapFormalQSeries (ιO_ext ep) (denom ^ P_mv.totalDegree * q_of Q)))
      (fun τ ↦ φ τ * (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ P_mv.totalDegree * (polyHol Q).1 τ)) := by
    have hL1 : IsConvergentQSeries (TateCuspData.mapFormalQSeries (ιO_ext ep) (denom ^ P_mv.totalDegree * q_of Q))
        (fun τ ↦ rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ P_mv.totalDegree * (polyHol Q).1 τ) := by
      rw [map_mul, map_pow]
      exact hasSum_formalQSeries_mul (hdenom_conv.pow P_mv.totalDegree)
        ((funext fun τ ↦ hpoly_val' Q τ).symm ▸ hQ_conv)
    exact hasSum_formalQSeries_mul (isConvergentQSeries_embed hle2 hF_conv) (isConvergentQSeries_embed hle1 hL1)
  have hR_conv : IsConvergentQSeries
      (emb1 (TateCuspData.mapFormalQSeries (ιO_ext ep) (denom ^ Q.totalDegree * q_of P_mv * denom ^ D)))
      (fun τ ↦ φ τ * (rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ P_mv.totalDegree * (polyHol Q).1 τ)) := by
    have hR1 : IsConvergentQSeries
        (TateCuspData.mapFormalQSeries (ιO_ext ep) (denom ^ Q.totalDegree * q_of P_mv * denom ^ D))
        (fun τ ↦ rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ Q.totalDegree * (polyHol P_mv).1 τ *
          rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ D) := by
      rw [map_mul, map_mul, map_pow, map_pow]
      exact hasSum_formalQSeries_mul
        (hasSum_formalQSeries_mul (hdenom_conv.pow Q.totalDegree)
          ((funext fun τ ↦ hpoly_val' P_mv τ).symm ▸ hP_conv))
        (hdenom_conv.pow D)
    have hR0 := isConvergentQSeries_embed hle1 hR1
    intro τ; obtain ⟨hs, hh⟩ := hR0 τ; exact ⟨hs, by dsimp only; rw [h_eq_tau τ]; exact hh⟩
  have hser := formalQSeries_eq_of_isConvergentQSeries_eq hL_conv hR_conv
  have hrhs : emb1 (TateCuspData.mapFormalQSeries (ιO_ext ep) (denom ^ Q.totalDegree * q_of P_mv * denom ^ D)) =
      emb1 (TateCuspData.mapFormalQSeries (ιO_ext ep) (qOExt ep D s_O).1) *
        emb1 (TateCuspData.mapFormalQSeries (ιO_ext ep) (denom ^ P_mv.totalDegree * q_of Q)) := by
    rw [← hq_rel, map_mul, map_mul]
  rw [hrhs] at hser
  have hnz_emb : emb1 (TateCuspData.mapFormalQSeries (ιO_ext ep) (denom ^ P_mv.totalDegree * q_of Q)) ≠ 0 := by
    intro h0
    have h1 := formalQSeriesEmbed_injective hle1 ℂ (h0.trans (map_zero _).symm)
    have h2 : denom ^ P_mv.totalDegree * q_of Q = 0 :=
      FormalQSeries.ext (funext fun μ ↦ hιO_ext ep
        ((congrArg (fun f : FormalQSeries F (rmExtQLattice ep) ℂ ↦ f.coeff μ) h1).trans
          (map_zero (ιO_ext ep)).symm))
    exact hq_denomQ_ne h2
  let : IsDomain (FormalQSeries F M_both ℂ) := isDomain_formalQSeries
  have hfin := mul_right_cancel₀ hnz_emb hser
  have hc := congrArg (fun s : FormalQSeries F M_both ℂ ↦ s.coeff ⟨ν.1, hle2 ν.2.1, ν.2.2⟩) hfin
  change (if h : ν.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) then F_φ.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    (if h : ν.1 ∈ (rmExtQLattice ep : FractionalIdeal (𝓞 F)⁰ F) then
      ιO_ext ep ((qOExt ep D s_O).1.coeff ⟨ν.1, h, ν.2.2⟩) else 0) at hc
  rw [dite_eq_left_of_eq_true (eq_true ν.2.1)] at hc
  change fourierCoeff (periodIdeal P cl) φ ν.1 = _
  refine hc.trans ?_
  split_ifs
  · rfl
  · exact (map_zero (ιO_ext ep)).symm

end ExtQExpCompatibility

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
