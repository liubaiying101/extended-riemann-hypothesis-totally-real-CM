module

public import Lib.HilbertModularForms.Geometry.Engine.FormalQExpDKBridge
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.TateSheafGenerators
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AnalyticFrameEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.OrbitHodgeTheta
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Formal `q`-Expansion Map `qFormalO` and `hqExp_raw` via Fourier Uniqueness

Constructs `stdInftyCuspFin`, `formalQSeriesProj`, `qFormalOOfStdLinear`, and proves
`hqExp_raw_of_stdConvergence` via `RMFormalQSeriesUniq.formalQSeries_eq_of_isConvergentQSeries_eq`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory
  NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame

/-! ### 1. Standard-`∞` Cusp Selection & Arbitrary-Lattice `FormalQSeries` Projection -/

section FormalQSeriesProj

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Standard `∞`-cusp of narrow class `c` as an element of `CuspPUnramFin p 𝔫`. -/
def stdInftyCuspFin (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) : CuspPUnramFin p 𝔫 :=
  ⟨stdInftyCusp P 𝔫 c, stdInftyCusp_mem_CuspPUnram P p 𝔫 c⟩

private lemma formalQSeries_constHom_mul_coeff' {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {A : Type*} [CommRing A] (a : A) (f : FormalQSeries F M A) (ν : PosSupport M) :
    (FormalQSeries.constHom a * f).coeff ν = a * f.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then a else 0) * f.coeff p.2 = a * f.coeff ν
  have hmem : (PosSupport.zero M, ν) ∈ posPairs M ν :=
    FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero])
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)]
  · simp
  · rintro ⟨x, y⟩ hxy hne
    by_cases hx : x = PosSupport.zero M
    · exfalso; apply hne
      have hsum : x.1 + y.1 = ν.1 := FormalQSeries.mem_posPairs.mp hxy
      rw [hx] at hsum; exact Prod.ext hx (Subtype.ext (by simpa [PosSupport.zero] using hsum))
    · simp [hx]
  · exact fun hnot ↦ (hnot hmem).elim

/-- Unconditional `O`-linear projection `FormalQSeries F M₁ O →ₗ[O] FormalQSeries F M₂ O`. -/
def formalQSeriesProj {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (O : Type*) [CommRing O] :
    FormalQSeries F M₁ O →ₗ[O] FormalQSeries F M₂ O where
  toFun f := ⟨fun ν ↦ if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0⟩
  map_add' f g := by
    ext ν
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ + g.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
      (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) +
        (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then g.coeff ⟨ν.1, h, ν.2.2⟩ else 0)
    split_ifs <;> simp
  map_smul' a f := by
    ext ν; dsimp
    change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then (FormalQSeries.constHom a * f).coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
      (FormalQSeries.constHom a * ⟨fun μ ↦ if h : μ.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨μ.1, h, μ.2.2⟩ else 0⟩).coeff ν
    rw [formalQSeries_constHom_mul_coeff']; dsimp only; split_ifs with h
    · exact formalQSeries_constHom_mul_coeff' a f ⟨ν.1, h, ν.2.2⟩
    · simp

lemma formalQSeriesProj_map {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {O S : Type*}
    [CommRing O] [CommRing S] (φ : O →+* S) (f : FormalQSeries F M₁ O) (ν : PosSupport M₂) :
    φ ((formalQSeriesProj O f).coeff ν) =
      (formalQSeriesProj S (TateCuspData.mapFormalQSeries φ f)).coeff ν := by
  dsimp [formalQSeriesProj, TateCuspData.mapFormalQSeries]; split_ifs <;> simp

/-- Inclusion into a superlattice `M₁ ≤ M_big` preserves `IsConvergentQSeries`. -/
lemma isConvergentQSeries_of_le {M₁ M_big : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (M_big : FractionalIdeal (𝓞 F)⁰ F))
    {f : FormalQSeries F M₁ ℂ} {Ffn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) :
    IsConvergentQSeries (formalQSeriesProj (M₂ := M_big) ℂ f) Ffn := fun τ ↦ by
  let emb : PosSupport M₁ → PosSupport M_big := fun ν ↦ ⟨ν.1, hle ν.2.1, ν.2.2⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hval : ∀ μ : PosSupport M_big, μ ∉ Set.range emb →
      (formalQSeriesProj (M₂ := M_big) ℂ f).coeff μ * eF μ.1 τ = 0 := fun μ hμ ↦ by
    dsimp [formalQSeriesProj]; split_ifs with hm
    · exact (hμ ⟨⟨μ.1, hm, μ.2.2⟩, rfl⟩).elim
    · simp
  have hcomp : (fun ν : PosSupport M₁ ↦ (formalQSeriesProj (M₂ := M_big) ℂ f).coeff (emb ν) * eF (emb ν).1 τ) =
      (fun ν : PosSupport M₁ ↦ f.coeff ν * eF ν.1 τ) := funext fun ν ↦ by
    dsimp [formalQSeriesProj, emb]; simp [ν.2.1]
  have hcomp_norm : (fun ν : PosSupport M₁ ↦ ‖(formalQSeriesProj (M₂ := M_big) ℂ f).coeff (emb ν) * eF (emb ν).1 τ‖) =
      (fun ν : PosSupport M₁ ↦ ‖f.coeff ν * eF ν.1 τ‖) :=
    funext fun ν ↦ congrArg norm (congrFun hcomp ν)
  exact ⟨(Function.Injective.summable_iff hemb fun μ hμ ↦ by rw [hval μ hμ, norm_zero]).mp
      (by simpa only [Function.comp_def, hcomp_norm] using (hf τ).1),
    (Function.Injective.hasSum_iff hemb hval).mp
      (by simpa only [Function.comp_def, hcomp] using (hf τ).2)⟩

end FormalQSeriesProj

/-! ### 2. Fourier Uniqueness Across Arbitrary Lattices -/

section FourierUniqueness

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma sum_abs_dualEquiv_le (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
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

private lemma summable_exp_neg_abs_pi {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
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

/-- Any holomorphic `(periodIdeal P c)`-periodic bounded `U⁺`-invariant function on `ℍ^F` has an
absolutely convergent `FormalQSeries F (P.t c) ℂ` given by its Fourier coefficients. -/
theorem isConvergentQSeries_fourier (P : PolarizationData F) (c : NarrowClassGroup F)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic (periodIdeal P c) φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
      ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z) :
    IsConvergentQSeries (⟨fun μ ↦ fourierCoeff (periodIdeal P c) φ μ.1⟩ : FormalQSeries F (P.t c) ℂ) φ := by
  intro τ
  let I := periodIdeal P c
  have hhas := hasSum_fourier hhol hper hbdd hunit τ
  let emb : PosSupport (P.t c) → {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun μ ↦ ⟨μ.1, (dual_periodIdeal P c).symm ▸ μ.2.1⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hval0 : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      b ∉ Set.range emb → fourierCoeff I φ b.1 * eF b.1 τ = 0 := fun b hb ↦ by
    by_cases h0 : fourierCoeff I φ b.1 = 0
    · simp [h0]
    · have hb_t : b.1 ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by rw [← dual_periodIdeal P c]; exact b.2
      exact absurd ⟨⟨b.1, hb_t, fourierCoeff_support_totallyPositive hhol hper hbdd hunit h0⟩, rfl⟩ hb
  have hnorm0 : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      b ∉ Set.range emb → ‖fourierCoeff I φ b.1 * eF b.1 τ‖ = 0 := fun b hb ↦ by rw [hval0 b hb, norm_zero]
  have hsum_b : Summable fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
      ‖fourierCoeff I φ b.1 * eF b.1 τ‖ := by
    let y' : InfinitePlace F → ℝ := fun w ↦ (τ w).im / 2
    have hy' (w) : 0 < y' w := half_pos (τ w).im_pos
    obtain ⟨t₁, _, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y' hy').norm.continuousOn
    obtain ⟨K_d, hK_d, hKb⟩ := sum_abs_dualEquiv_le I
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty y'
    have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hy' w
    let C : ℝ := ‖φ (realLinCombAt I y' hy' t₁)‖
    have hle_b (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
        ‖fourierCoeff I φ b.1 * eF b.1 τ‖ ≤ C * Real.exp (-(2 * Real.pi * δ / K_d) * ∑ j, |(dualEquiv I b j : ℝ)|) := by
      by_cases h0 : fourierCoeff I φ b.1 = 0
      · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      have hbpos := fourierCoeff_support_totallyPositive hhol hper hbdd hunit h0
      have hnn (w) : 0 ≤ realEmb w b.1 := hbpos.elim (fun h ↦ by simp [h]) fun hp ↦
        (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
      rw [norm_mul, show ‖eF b.1 τ‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w b.1 * (τ w).im) by
        simp [eF, Complex.norm_exp, Complex.mul_re, Finset.mul_sum]]
      refine (mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_exp hhol hper y' hy' (fun _ ht ↦ ht₁ ht) b.1)
        (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
      have h1 : δ * ∑ w, realEmb w b.1 ≤ ∑ w, realEmb w b.1 * ((τ w).im - y' w) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left
            (by have : y' w = (τ w).im / 2 := rfl; linarith [Finset.inf'_le y' (Finset.mem_univ w)]) (hnn w)
      calc 2 * Real.pi * ∑ w, realEmb w b.1 * y' w + -2 * Real.pi * ∑ w, realEmb w b.1 * (τ w).im
          = -2 * Real.pi * ∑ w, realEmb w b.1 * ((τ w).im - y' w) := by simp only [mul_sub, Finset.sum_sub_distrib]; ring
        _ ≤ -(2 * Real.pi * (δ * ∑ w, realEmb w b.1)) := by nlinarith [Real.pi_pos]
        _ = -(2 * Real.pi * δ / K_d * (K_d * ∑ w, realEmb w b.1)) := by rw [← mul_assoc (2 * Real.pi * δ / K_d), div_mul_cancel₀ _ hK_d.ne']; ring
        _ ≤ -(2 * Real.pi * δ / K_d) * ∑ j, |(dualEquiv I b j : ℝ)| := by
            rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left (hKb b hbpos) (by positivity))
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_b
      (((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hδ) hK_d))).mul_left _)
  exact ⟨(Function.Injective.summable_iff hemb hnorm0).mpr hsum_b,
    (Function.Injective.hasSum_iff hemb hval0).mpr hhas⟩

/-- **Arbitrary-Lattice Fourier Coefficient Identification:** if `f : FormalQSeries F M₁ ℂ`
converges absolutely on `ℍ^F` to a holomorphic `(periodIdeal P c)`-periodic bounded `U⁺`-invariant
function `φ`, then for every `ν : PosSupport (P.t c)`, `fourierCoeff (periodIdeal P c) φ ν.1`
equals `(formalQSeriesProj ℂ f).coeff ν`. -/
theorem fourierCoeff_eq_of_isConvergentQSeries {M₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (P : PolarizationData F) (c : NarrowClassGroup F) {f : FormalQSeries F M₁ ℂ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic (periodIdeal P c) φ)
    (hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ))
    (hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
      ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z)
    (hf : IsConvergentQSeries f φ) (ν : PosSupport (P.t c)) :
    fourierCoeff (periodIdeal P c) φ ν.1 = (formalQSeriesProj (M₂ := P.t c) ℂ f).coeff ν := by
  have hne : ((M₁ : FractionalIdeal (𝓞 F)⁰ F) ⊔ (P.t c : FractionalIdeal (𝓞 F)⁰ F)) ≠ 0 := by
    intro h0
    have hle : (P.t c : FractionalIdeal (𝓞 F)⁰ F) ≤ 0 := h0 ▸ le_sup_right
    exact Units.ne_zero (P.t c) (le_antisymm hle zero_le)
  let M_big : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 _ hne
  have heq := formalQSeries_eq_of_isConvergentQSeries_eq
    (isConvergentQSeries_of_le (M_big := M_big) le_sup_left hf)
    (isConvergentQSeries_of_le (M_big := M_big) le_sup_right
      (isConvergentQSeries_fourier P c hhol hper hbdd hunit))
  have hν := congrArg (fun s : FormalQSeries F M_big ℂ ↦
    s.coeff ⟨ν.1, (le_sup_right : (P.t c : FractionalIdeal (𝓞 F)⁰ F) ≤ M_big) ν.2.1, ν.2.2⟩) heq
  dsimp [formalQSeriesProj] at hν ⊢
  simp only [ν.2.1, ↓reduceIte] at hν
  exact hν.symm

end FourierUniqueness

/-! ### 3. `qFormalO` Construction & `hqExp_raw` Assembly on `levelCoverTrue` -/

section QFormalOAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {hg : 2 ≤ Module.finrank ℚ F}

/-- Shorthand for the `S7HodgeSheafOData` attached to `pkgHT : TrueCoverHodgeThetaPackage`. -/
abbrev hodgeOfPkg {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin) :=
  mkS7HodgeSheafODataTrue hg U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm

/-- Type of an `O'`-linear standard-`∞` formal `q`-expansion family on
`Γ(Q.ℒ_even^{⊗ q} ⊗ H.ℰ_O r, ⊤)` landing in `FormalQSeries F (stdM c) O'`. -/
abbrev StdQExpLinear (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {H_lin : TrueCoverHodgeLinInput U.G 𝔫} (pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin)
    (stdM : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
  ∀ (q : ℕ) (r : Fin pkgHT.m) (c : NarrowClassGroup F),
    letI : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) := ⟨pkgHT.Q.toPow.toQuot.sBase⟩
    letI : Module (levelCoverTrue U 𝔫).E.O' Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
    Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤)
      →ₗ[(levelCoverTrue U 𝔫).E.O'] FormalQSeries F (stdM c) (levelCoverTrue U 𝔫).E.O'

variable {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {H_lin : TrueCoverHodgeLinInput U.G 𝔫} {pkgHT : TrueCoverHodgeThetaPackage hg U 𝔫 H_lin}
  {stdM : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ}

/-- **`B` (`qFormalO`):** `O'`-linear formal `q`-expansion map projected from any `StdQExpLinear`. -/
def qFormalOOfStdLinear (stdQ : StdQExpLinear U 𝔫 pkgHT stdM) (q : ℕ) (r : Fin pkgHT.m) :
    letI : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) := ⟨pkgHT.Q.toPow.toQuot.sBase⟩
    letI : Module (levelCoverTrue U 𝔫).E.O' Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
    Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤)
      →ₗ[(levelCoverTrue U 𝔫).E.O'] (∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) (levelCoverTrue U 𝔫).E.O') :=
  letI : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) := ⟨pkgHT.Q.toPow.toQuot.sBase⟩
  letI : Module (levelCoverTrue U 𝔫).E.O' Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
  LinearMap.pi fun c ↦ (formalQSeriesProj (M₂ := P.t c) (levelCoverTrue U 𝔫).E.O').comp (stdQ q r c)

lemma qFormalOOfStdLinear_coeff (stdQ : StdQExpLinear U 𝔫 pkgHT stdM) (q : ℕ) (r : Fin pkgHT.m)
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤))
    (c : NarrowClassGroup F) (ν : PosSupport (P.t c)) :
    (qFormalOOfStdLinear stdQ q r s₀ c).coeff ν =
      (formalQSeriesProj (M₂ := P.t c) (levelCoverTrue U 𝔫).E.O' (stdQ q r c s₀)).coeff ν := rfl

/-- **`B` (`hqExp_raw`):** proves `hqExp_raw` for any `stdQ : StdQExpLinear U 𝔫 pkgHT stdM`. -/
theorem hqExp_raw_of_stdConvergence (stdQ : StdQExpLinear U 𝔫 pkgHT stdM)
    (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 H_lin.ω_glob H_lin.lin_glob U.G.ιO)
    (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ) (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO)
    (q : ℕ) (r : Fin pkgHT.m)
    (s₀ : Γ((TauCeti.tensorPow pkgHT.Q.toPow.toQuot.ℒ_even q).obj ⊗ (hodgeOfPkg pkgHT).ℰ_O r, ⊤))
    (hconv : ∀ c : NarrowClassGroup F,
      let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
      let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
      IsConvergentQSeries (twoPiIPow F (k : ℤ) • TateCuspData.mapFormalQSeries φO (stdQ q r c s₀))
        (fun τ ↦ normFactor P (k : ℤ) c *
          evalHodgeRaw C k (liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ)) :
    let k : ℤ := 2 * (pkgHT.m * q + r.1) + 1
    let C := Gdata.ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    qExp P k (ofComponents P k 𝔫 (evalHodgeRaw C (2 * (pkgHT.m * q + r.1) + 1)
        (liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q r s₀))) =
      twoPiIPow F k • QExpansion.map φO (formalTupleToQExp P (levelCoverTrue U 𝔫).E.O' (qFormalOOfStdLinear stdQ q r s₀)) := by
  intro k C
  let H := hodgeOfPkg pkgHT
  let kN : ℕ := 2 * (pkgHT.m * q + r.1) + 1
  have hkN : (kN : ℤ) = k := by simp [kN, k]
  let fRaw := evalHodgeRaw C kN (liftSectionToHodgePowO H pkgHT.Q.hπ_over pkgHT.eℒ q r s₀)
  have hhol : ∀ c, IsHolomorphic (fRaw c) := evalHodgeRaw_holo C kN _
  have hgam : ∀ c, ∀ γ ∈ Gamma P 𝔫 c, slash k γ (fRaw c) = fRaw c := fun c γ hγ ↦ by
    have h1 := anOOfLift_gamma H pkgHT.Q.hπ_over pkgHT.eℒ pkgHT.heℒ C q r s₀ c γ hγ
    have h1' : slash k γ (twoPiIPow F (-k) • fRaw c) = twoPiIPow F (-k) • fRaw c := by
      change slash k γ ((twoPiIPow F (-(kN : ℤ)) • fRaw) c) = (twoPiIPow F (-(kN : ℤ)) • fRaw) c at h1
      simpa only [hkN, Pi.smul_apply] using h1
    rw [show slash k γ (twoPiIPow F (-k) • fRaw c) = twoPiIPow F (-k) • slash k γ (fRaw c) from
      (slashLinear k γ).map_smul _ _] at h1'
    exact funext fun τ ↦ mul_left_cancel₀ (twoPiIPow_ne_zero F _) (congrFun h1' τ)
  have hmod : ofComponents P k 𝔫 fRaw ∈ ModularForms k (K1 𝔫) :=
    ofComponents_mem_ModularForms P hgam hhol fun c ↦ koecher_isBigO_slash_of_Gamma hg P (hhol c) (hgam c)
  have hcomp_eq (c : NarrowClassGroup F) : component P c (ofComponents P k 𝔫 fRaw) = fRaw c :=
    component_ofComponents P hgam c
  have hcoeff_all (c : NarrowClassGroup F) (ν : PosSupport (P.t c)) :
      fourierCoeff (periodIdeal P c) (fRaw c) ν.1 * normFactor P k c =
        twoPiIPow F k * φO ((qFormalOOfStdLinear stdQ q r s₀ c).coeff ν) := by
    let φc : HilbertHalfSpace F → ℂ := normFactor P k c • fRaw c
    have hhol_c : IsHolomorphic φc := (hhol c).const_mul (normFactor P k c)
    have hper_c : IsPeriodic (periodIdeal P c) φc := fun x hx z ↦ by
      have hs := congrFun (hgam c _ ((unipotentAdd_mem_Gamma_iff P 𝔫 c x).mpr hx)) z
      dsimp [unipotentAdd] at hs; erw [slash_upperRightHom] at hs
      change normFactor P k c * fRaw c (addReal x z) = normFactor P k c * fRaw c z; rw [hs]
    have hbdd_c : φc =O[atImInfty] fun _ ↦ (1 : ℂ) := by
      have hb0 := component_isBigO P c hmod; rw [hcomp_eq c] at hb0; exact hb0.const_mul_left _
    have hunit_c : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F),
        ∀ z, φc (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φc z := fun ε hε z ↦ by
      have hεn : Algebra.norm ℚ ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F) = 1 := by
        simpa [← Algebra.coe_norm_int] using Units.norm_eq_one_of_isTotallyPositive ε (NumberField.mem_totallyPositiveIntegerUnits.mp hε)
      have hdet : (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1).det =
          Units.map (algebraMap (𝓞 F) F).toMonoidHom ε := Units.ext (by simp [diagGLF])
      have hden (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1)) (z w) = 1 := by
        simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
      have hs := congrFun (hgam c _ (diag_unit_mem_Gamma P 𝔫 c hε)) z
      rw [slash, automorphyFactor, detNormFactor, hdet, hεn, Finset.prod_eq_one fun w _ ↦ by rw [hden w, one_zpow]] at hs
      change normFactor P k c * _ = normFactor P k c * _; rw [show fRaw c _ = fRaw c z by simpa using hs]
    have hconv_c : IsConvergentQSeries _ (fun τ ↦ normFactor P (kN : ℤ) c * fRaw c τ) := hconv c
    have hφ_eq : (fun τ ↦ normFactor P (kN : ℤ) c * fRaw c τ) = φc :=
      funext fun τ ↦ by change normFactor P (kN : ℤ) c * fRaw c τ = normFactor P k c * fRaw c τ; rw [hkN]
    have hfc := fourierCoeff_eq_of_isConvergentQSeries P c hhol_c hper_c hbdd_c hunit_c (hφ_eq ▸ hconv_c) ν
    rw [mul_comm (fourierCoeff (periodIdeal P c) (fRaw c) ν.1),
      ← fourierCoeff_smul (periodIdeal P c) (normFactor P k c) (fRaw c) ν.1]
    refine hfc.trans ?_
    rw [qFormalOOfStdLinear_coeff]; dsimp only [formalQSeriesProj, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hm
    · change (FormalQSeries.constHom (twoPiIPow F (kN : ℤ)) *
          TateCuspData.mapFormalQSeries φO (stdQ q r c s₀)).coeff ⟨ν.1, hm, ν.2.2⟩ = _
      rw [formalQSeries_constHom_mul_coeff', hkN]; rfl
    · simp
  refine Prod.ext (funext fun 𝔪 ↦ ?_) (funext fun c ↦ ?_)
  · change fourierCoeff (periodIdeal P (posGeneratorClass 𝔪))
        (component P (posGeneratorClass 𝔪) (ofComponents P k 𝔫 fRaw)) (posGenerator P 𝔪) *
        normFactor P k (posGeneratorClass 𝔪) = _
    rw [hcomp_eq]; exact hcoeff_all (posGeneratorClass 𝔪) (posGeneratorSupport P 𝔪)
  · change fourierCoeff (periodIdeal P c) (component P c (ofComponents P k 𝔫 fRaw)) 0 * normFactor P k c = _
    rw [hcomp_eq]; exact hcoeff_all c (PosSupport.zero (P.t c))

end QFormalOAssembly

end Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
