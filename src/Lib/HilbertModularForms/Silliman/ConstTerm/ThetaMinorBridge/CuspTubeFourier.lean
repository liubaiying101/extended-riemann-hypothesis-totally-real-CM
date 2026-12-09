module

public import Lib.HilbertModularForms.FiniteDim.FourierTail
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.QSeriesEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-!
# Cusp-Tube Fourier Expansions

Extends the unit-free Fourier expansion on `ℍ^F` (`hasSum_fourier_of_isBigO` and
`fourierCoeff_support_totallyPositive_of_isBigO`) and integral-domain cancellation
(`isConvergentQSeries_of_mul_eq_cancel`) to functions that are holomorphic and periodic only on a
cusp tube `{τ ∈ ℍ^F | ∀ w, Y₀ < Im(τ w)}` via vertical shifting `τ ↦ τ + i Y₀`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField NumberField.InfinitePlace UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Compactification.TateScheme
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section CuspTube

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Open cusp tube `{z : InfinitePlace F → ℂ | ∀ w, Y₀ < (z w).im}`. -/
def cuspTubeSet (F : Type) [Field F] [NumberField F] (Y₀ : ℝ) : Set (InfinitePlace F → ℂ) :=
  {z | ∀ w, Y₀ < (z w).im}

/-- Vertical upward shift `τ ↦ τ + i Y₀` on `ℍ^F` for `Y₀ ≥ 0`. -/
def shiftIm (Y₀ : ℝ) (hY₀ : 0 ≤ Y₀) (τ : HilbertHalfSpace F) : HilbertHalfSpace F :=
  fun w ↦ ⟨(τ w : ℂ) + (Y₀ : ℂ) * Complex.I, by
    have him : ((τ w : ℂ) + (Y₀ : ℂ) * Complex.I).im = (τ w).im + Y₀ := by
      simp [Complex.add_im, Complex.mul_im]
    rw [him]
    linarith [(τ w).im_pos]⟩

/-- Vertical downward shift `τ ↦ τ - i Y₀` on `{τ ∈ ℍ^F | ∀ w, Y₀ < Im(τ w)}`. -/
def unshiftIm (Y₀ : ℝ) {τ : HilbertHalfSpace F} (hτ : ∀ w, Y₀ < (τ w).im) : HilbertHalfSpace F :=
  fun w ↦ ⟨(τ w : ℂ) - (Y₀ : ℂ) * Complex.I, by
    have him : ((τ w : ℂ) - (Y₀ : ℂ) * Complex.I).im = (τ w).im - Y₀ := by
      simp [Complex.sub_im, Complex.mul_im]
    rw [him]
    linarith [hτ w]⟩

omit [NumberField.IsTotallyReal F] in
lemma shiftIm_coe (Y₀ : ℝ) (hY₀ : 0 ≤ Y₀) (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
    (shiftIm Y₀ hY₀ τ w : ℂ) = (τ w : ℂ) + (Y₀ : ℂ) * Complex.I := rfl

omit [NumberField.IsTotallyReal F] in
lemma shiftIm_im (Y₀ : ℝ) (hY₀ : 0 ≤ Y₀) (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
    (shiftIm Y₀ hY₀ τ w).im = (τ w).im + Y₀ := by
  change ((τ w : ℂ) + (Y₀ : ℂ) * Complex.I).im = (τ w).im + Y₀
  simp [Complex.add_im, Complex.mul_im]

omit [NumberField.IsTotallyReal F] in
lemma shiftIm_unshiftIm (Y₀ : ℝ) (hY₀ : 0 ≤ Y₀) {τ : HilbertHalfSpace F}
    (hτ : ∀ w, Y₀ < (τ w).im) :
    shiftIm Y₀ hY₀ (unshiftIm Y₀ hτ) = τ := by
  funext w
  apply UpperHalfPlane.ext
  change ((τ w : ℂ) - (Y₀ : ℂ) * Complex.I) + (Y₀ : ℂ) * Complex.I = (τ w : ℂ)
  exact sub_add_cancel _ _

lemma shiftIm_addReal (Y₀ : ℝ) (hY₀ : 0 ≤ Y₀) (β : F) (τ : HilbertHalfSpace F) :
    shiftIm Y₀ hY₀ (addReal β τ) = addReal β (shiftIm Y₀ hY₀ τ) := by
  funext w
  apply UpperHalfPlane.ext
  change ((realEmb w β : ℂ) + (τ w : ℂ)) + (Y₀ : ℂ) * Complex.I =
    (realEmb w β : ℂ) + ((τ w : ℂ) + (Y₀ : ℂ) * Complex.I)
  exact add_assoc _ _ _

lemma eF_shiftIm (Y₀ : ℝ) (hY₀ : 0 ≤ Y₀) (a : F) (τ : HilbertHalfSpace F) :
    eF a (shiftIm Y₀ hY₀ τ) =
      (Real.exp (-2 * Real.pi * Y₀ * ∑ w : InfinitePlace F, realEmb w a) : ℂ) * eF a τ := by
  unfold eF
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  simp only [shiftIm_coe, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (Y₀ : ℂ) * ∑ w, (realEmb w a : ℂ)) * Complex.I_mul_I

/-- Exponential damping factor `exp(-2π Y₀ Tr(ν))` for shifting a `q`-series by `+i Y₀`. -/
def shiftWeight (Y₀ : ℝ) (a : F) : ℂ :=
  (Real.exp (-2 * Real.pi * Y₀ * ∑ w : InfinitePlace F, realEmb w a) : ℂ)

lemma shiftWeight_ne_zero (Y₀ : ℝ) (a : F) : shiftWeight Y₀ a ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

lemma shiftWeight_zero (Y₀ : ℝ) : shiftWeight (F := F) Y₀ 0 = 1 := by
  simp [shiftWeight]

lemma shiftWeight_add (Y₀ : ℝ) (a b : F) :
    shiftWeight Y₀ (a + b) = shiftWeight Y₀ a * shiftWeight Y₀ b := by
  unfold shiftWeight
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  simp only [map_add, Finset.sum_add_distrib, mul_add]

/-- Ring homomorphism `FormalQSeries F M ℂ →+* FormalQSeries F M ℂ` corresponding to `τ ↦ τ + i Y₀`,
multiplying the `ν`-th coefficient by `exp(-2π Y₀ Tr(ν))`. -/
def shiftQSeriesHom (Y₀ : ℝ) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    FormalQSeries F M ℂ →+* FormalQSeries F M ℂ where
  toFun q := ⟨fun ν ↦ q.coeff ν * shiftWeight Y₀ ν.1⟩
  map_one' := by
    classical
    apply FormalQSeries.ext; funext ν
    change (if ν = PosSupport.zero M then (1 : ℂ) else 0) * shiftWeight Y₀ ν.1 =
      (if ν = PosSupport.zero M then (1 : ℂ) else 0)
    by_cases hν : ν = PosSupport.zero M
    · subst hν; simpa [PosSupport.zero] using shiftWeight_zero (F := F) Y₀
    · simp [hν]
  map_zero' := by
    apply FormalQSeries.ext; funext ν
    exact zero_mul _
  map_add' f g := by
    apply FormalQSeries.ext; funext ν
    exact add_mul _ _ _
  map_mul' f g := by
    apply FormalQSeries.ext; funext ν
    change (∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2) * shiftWeight Y₀ ν.1 =
      ∑ p ∈ posPairs M ν, (f.coeff p.1 * shiftWeight Y₀ p.1.1) * (g.coeff p.2 * shiftWeight Y₀ p.2.1)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hadd : p.1.1 + p.2.1 = ν.1 := FormalQSeries.mem_posPairs.mp hp
    rw [← hadd, shiftWeight_add]
    ring

lemma shiftQSeriesHom_coeff (Y₀ : ℝ) {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (q : FormalQSeries F M ℂ) (ν : PosSupport M) :
    (shiftQSeriesHom Y₀ M q).coeff ν = q.coeff ν * shiftWeight Y₀ ν.1 := rfl

lemma shiftQSeriesHom_injective (Y₀ : ℝ) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Function.Injective (shiftQSeriesHom Y₀ M) := by
  intro f g hfg
  apply FormalQSeries.ext; funext ν
  have h := congrArg (fun q : FormalQSeries F M ℂ ↦ q.coeff ν) hfg
  exact mul_right_cancel₀ (shiftWeight_ne_zero Y₀ ν.1) h

lemma qSeriesEvalP3_shiftIm_iff {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀) {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (q : FormalQSeries F M ℂ) (τ : HilbertHalfSpace F) (S : ℂ) :
    QSeriesEvalP3 q (shiftIm Y₀ hY₀ τ) S ↔ QSeriesEvalP3 (shiftQSeriesHom Y₀ M q) τ S := by
  have hterm (ν : PosSupport M) :
      q.coeff ν * eF ν.1 (shiftIm Y₀ hY₀ τ) = (shiftQSeriesHom Y₀ M q).coeff ν * eF ν.1 τ := by
    rw [eF_shiftIm, shiftQSeriesHom_coeff, shiftWeight]; ring
  unfold QSeriesEvalP3
  simp_rw [hterm]

omit [NumberField.IsTotallyReal F] in
lemma isHolomorphic_comp_shiftIm {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀) {f : HilbertHalfSpace F → ℂ}
    (hhol : DifferentiableOn ℂ
      (fun z : InfinitePlace F → ℂ ↦ f (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (cuspTubeSet F Y₀)) :
    IsHolomorphic (fun τ ↦ f (shiftIm Y₀ hY₀ τ)) := by
  let T : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ z w + (Y₀ : ℂ) * Complex.I
  have hT_diff : Differentiable ℂ T :=
    differentiable_pi.mpr fun w ↦ (differentiable_apply w).add (differentiable_const _)
  have hT_maps : Set.MapsTo T (halfSpaceSet F) (cuspTubeSet F Y₀) := fun z hz w ↦ by
    change Y₀ < (z w + (Y₀ : ℂ) * Complex.I).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [hz w]
  refine (hhol.comp hT_diff.differentiableOn hT_maps).congr fun z hz ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1; funext w; apply UpperHalfPlane.ext
  have hw : 0 < (z w).im := hz w
  have hTw : 0 < (T z w).im := hY₀.trans_lt (hT_maps hz w)
  rw [shiftIm_coe, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
    UpperHalfPlane.ofComplex_apply_of_im_pos hTw]

omit [NumberField.IsTotallyReal F] in
lemma isBigO_comp_shiftIm {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀) {f : HilbertHalfSpace F → ℂ}
    (hbdd : f =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    (fun τ ↦ f (shiftIm Y₀ hY₀ τ)) =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  have htend : Tendsto (shiftIm (F := F) Y₀ hY₀) atImInfty atImInfty := by
    rw [atImInfty, tendsto_comap_iff, Filter.tendsto_pi]
    intro w
    rw [tendsto_atTop]
    intro B
    refine Filter.mem_comap.mpr ⟨Set.pi Set.univ fun _ ↦ Set.Ici B,
      Filter.univ_pi_mem_pi (fun _ ↦ Filter.Ici_mem_atTop B) (by simp [Filter.cofinite_eq_bot]), fun τ hτ ↦ ?_⟩
    have hB : B ≤ (τ w).im := hτ w (Set.mem_univ w)
    change B ≤ (shiftIm Y₀ hY₀ τ w).im
    rw [shiftIm_im]
    linarith
  exact hbdd.comp_tendsto htend

lemma isPeriodic_comp_shiftIm {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀) {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {f : HilbertHalfSpace F → ℂ}
    (hper : ∀ β ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ τ : HilbertHalfSpace F,
      (∀ w, Y₀ < (τ w).im) → f (addReal β τ) = f τ) :
    IsPeriodic I (fun τ ↦ f (shiftIm Y₀ hY₀ τ)) := by
  intro β hβ τ
  dsimp only
  rw [shiftIm_addReal]
  exact hper β hβ (shiftIm Y₀ hY₀ τ) fun w ↦ by rw [shiftIm_im]; linarith [(τ w).im_pos]

/-- **Cusp-tube Fourier expansion:** any function `f : ℍ^F → ℂ` holomorphic and `I`-periodic on
`{Im τ > Y₀}` (`Y₀ ≥ 0`) and bounded along `atImInfty`, with `I^∨ ≤ M`, admits a formal `q`-series
`q : FormalQSeries F M ℂ` converging absolutely to `f τ` for every `τ` with `∀ w, Y₀ < (τ w).im`. -/
theorem exists_qSeriesEvalP3_on_tube {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀)
    {I M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hIM : FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (M : FractionalIdeal (𝓞 F)⁰ F))
    {f : HilbertHalfSpace F → ℂ}
    (hhol : DifferentiableOn ℂ
      (fun z : InfinitePlace F → ℂ ↦ f (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (cuspTubeSet F Y₀))
    (hper : ∀ β ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ τ : HilbertHalfSpace F,
      (∀ w, Y₀ < (τ w).im) → f (addReal β τ) = f τ)
    (hbdd : f =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    ∃ q : FormalQSeries F M ℂ,
      ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 q τ (f τ) := by
  let g : HilbertHalfSpace F → ℂ := fun τ ↦ f (shiftIm Y₀ hY₀ τ)
  have hg_hol : IsHolomorphic g := isHolomorphic_comp_shiftIm hY₀ hhol
  have hg_per : IsPeriodic I g := isPeriodic_comp_shiftIm hY₀ hper
  have hg_bdd : g =O[atImInfty] fun _ ↦ (1 : ℂ) := isBigO_comp_shiftIm hY₀ hbdd
  let qg : FormalQSeries F M ℂ := ⟨fun ν ↦ fourierCoeff I g ν.1⟩
  let q : FormalQSeries F M ℂ :=
    ⟨fun ν ↦ fourierCoeff I g ν.1 * (shiftWeight Y₀ ν.1)⁻¹⟩
  have hshift_q : shiftQSeriesHom Y₀ M q = qg := by
    apply FormalQSeries.ext; funext ν
    change (fourierCoeff I g ν.1 * (shiftWeight Y₀ ν.1)⁻¹) * shiftWeight Y₀ ν.1 = fourierCoeff I g ν.1
    exact inv_mul_cancel_right₀ (shiftWeight_ne_zero Y₀ ν.1) _
  refine ⟨q, fun τ hτ ↦ ?_⟩
  let z := unshiftIm Y₀ hτ
  have hsz : shiftIm Y₀ hY₀ z = τ := shiftIm_unshiftIm Y₀ hY₀ hτ
  rw [← hsz, qSeriesEvalP3_shiftIm_iff hY₀, hshift_q]
  have hhs_dual := hasSum_fourier_of_isBigO hg_hol hg_per hg_bdd z
  let F_all : F → ℂ := fun x ↦ fourierCoeff I g x * eF x z
  have hhs_F : HasSum F_all (g z) := by
    refine (Function.Injective.hasSum_iff (f := F_all)
      (Subtype.val_injective (p := fun x : F ↦
        x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F))) ?_).mp hhs_dual
    intro x hx
    have hnot : x ∉ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) :=
      fun hm ↦ hx ⟨⟨x, hm⟩, rfl⟩
    dsimp only [F_all]
    have hfc0 : fourierCoeff I g x = 0 := by
      classical
      unfold fourierCoeff; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot
    rw [hfc0, zero_mul]
  have hhs_M : HasSum (fun ν : PosSupport M ↦ qg.coeff ν * eF ν.1 z) (g z) := by
    have hinj : Function.Injective (fun ν : PosSupport M ↦ ν.1) := Subtype.val_injective
    refine (hinj.hasSum_iff (f := F_all) ?_).mpr hhs_F
    intro x hx
    dsimp only [F_all]
    by_cases hfc : fourierCoeff I g x = 0
    · rw [hfc, zero_mul]
    · exfalso; apply hx
      have hmem_dual : x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) := by
        classical
        by_contra hnot; apply hfc; unfold fourierCoeff
        exact ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot
      have hpos : x = 0 ∨ NumberField.IsTotallyPositive x :=
        fourierCoeff_support_totallyPositive_of_isBigO hg_hol hg_per hg_bdd hfc
      exact ⟨⟨x, hIM hmem_dual, hpos⟩, rfl⟩
  exact ⟨summable_norm_iff.mpr hhs_M.summable, hhs_M⟩

/-- **Cleared-denominator identification on a cusp tube:** if `D ≠ 0`, `D * q = N`, `D` and `N`
converge to `Dfn, Nfn` on `{Im τ > Y₀}`, `g` converges to `Ffn` on `{Im τ > Y₀}`, and
`Dfn * Ffn = Nfn` on a neighborhood of some `τ₀` with `∀ w, Y₀ < (τ₀ w).im`, then `q = g` and
`QSeriesEvalP3 q τ (Ffn τ)` for all `τ` with `∀ w, Y₀ < (τ w).im`. -/
theorem qSeriesEvalP3_on_tube_of_mul_eq_cancel {Y₀ : ℝ} (hY₀ : 0 ≤ Y₀)
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {D N q g : FormalQSeries F M ℂ} {Dfn Nfn Ffn : HilbertHalfSpace F → ℂ}
    (hD_ne : D ≠ 0)
    (hD : ∀ τ, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 D τ (Dfn τ))
    (hN : ∀ τ, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 N τ (Nfn τ))
    (hg : ∀ τ, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 g τ (Ffn τ))
    (hmul : D * q = N)
    {τ₀ : HilbertHalfSpace F} (hτ₀ : ∀ w, Y₀ < (τ₀ w).im)
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)),
      Dfn (fun w ↦ UpperHalfPlane.ofComplex (z w)) * Ffn (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
        Nfn (fun w ↦ UpperHalfPlane.ofComplex (z w))) :
    q = g ∧ ∀ τ, (∀ w, Y₀ < (τ w).im) → QSeriesEvalP3 q τ (Ffn τ) := by
  let s := shiftQSeriesHom Y₀ M
  have hDs_ne : s D ≠ 0 := fun h ↦ hD_ne (shiftQSeriesHom_injective Y₀ M (h.trans (map_zero s).symm))
  have hconvD : IsConvergentQSeries (s D) (fun τ ↦ Dfn (shiftIm Y₀ hY₀ τ)) := fun τ ↦
    (qSeriesEvalP3_shiftIm_iff hY₀ D τ _).mp
      (hD _ fun w ↦ by rw [shiftIm_im]; linarith [(τ w).im_pos])
  have hconvN : IsConvergentQSeries (s N) (fun τ ↦ Nfn (shiftIm Y₀ hY₀ τ)) := fun τ ↦
    (qSeriesEvalP3_shiftIm_iff hY₀ N τ _).mp
      (hN _ fun w ↦ by rw [shiftIm_im]; linarith [(τ w).im_pos])
  have hconvg : IsConvergentQSeries (s g) (fun τ ↦ Ffn (shiftIm Y₀ hY₀ τ)) := fun τ ↦
    (qSeriesEvalP3_shiftIm_iff hY₀ g τ _).mp
      (hg _ fun w ↦ by rw [shiftIm_im]; linarith [(τ w).im_pos])
  have hmuls : s D * s q = s N := by rw [← map_mul, hmul]
  let z₀ := unshiftIm Y₀ hτ₀
  let T : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ z w + (Y₀ : ℂ) * Complex.I
  have hT_cont : Continuous T :=
    continuous_pi fun w ↦ (continuous_apply w).add continuous_const
  have hTz₀ : T (fun w ↦ (z₀ w : ℂ)) = fun w ↦ (τ₀ w : ℂ) := by
    funext w; exact sub_add_cancel _ _
  have hev_T : ∀ᶠ z in 𝓝 (fun w ↦ (z₀ w : ℂ)),
      Dfn (fun w ↦ UpperHalfPlane.ofComplex (T z w)) *
          Ffn (fun w ↦ UpperHalfPlane.ofComplex (T z w)) =
        Nfn (fun w ↦ UpperHalfPlane.ofComplex (T z w)) :=
    (hT_cont.continuousAt.tendsto.mono_right (by rw [hTz₀])).eventually hev
  have hev_half : ∀ᶠ z in 𝓝 (fun w ↦ (z₀ w : ℂ)), z ∈ halfSpaceSet F :=
    isOpen_halfSpaceSet.mem_nhds (fun w ↦ (z₀ w).im_pos)
  have hev' : ∀ᶠ z in 𝓝 (fun w ↦ (z₀ w : ℂ)),
      Dfn (shiftIm Y₀ hY₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) *
          Ffn (shiftIm Y₀ hY₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) =
        Nfn (shiftIm Y₀ hY₀ (fun w ↦ UpperHalfPlane.ofComplex (z w))) := by
    filter_upwards [hev_T, hev_half] with z hz hzh
    have hshift_eq : shiftIm Y₀ hY₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)) =
        fun w ↦ UpperHalfPlane.ofComplex (T z w) := by
      funext w; apply UpperHalfPlane.ext
      have hw : 0 < (z w).im := hzh w
      have hTw : 0 < (T z w).im := by
        change 0 < (z w + (Y₀ : ℂ) * Complex.I).im
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
        linarith
      rw [shiftIm_coe, UpperHalfPlane.ofComplex_apply_of_im_pos hw,
        UpperHalfPlane.ofComplex_apply_of_im_pos hTw]
    rwa [hshift_eq]
  have hsq : s q = s g :=
    (isConvergentQSeries_of_mul_eq_cancel hDs_ne hconvD hconvN hconvg hmuls hev').1
  have hqg : q = g := shiftQSeriesHom_injective Y₀ M hsq
  exact ⟨hqg, fun τ hτ ↦ hqg ▸ hg τ hτ⟩

omit [NumberField.IsTotallyReal F] in
/-- Cusp-tube `∀ τ, (∀ w, Y₀ < Im(τ w)) → P τ` implies `∀ᶠ τ in atImInfty, P τ`. -/
lemma eventually_atImInfty_of_tube {Y₀ : ℝ} {P : HilbertHalfSpace F → Prop}
    (h : ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) → P τ) :
    ∀ᶠ τ : HilbertHalfSpace F in atImInfty, P τ := by
  refine Filter.mem_comap.mpr ⟨Set.pi Set.univ fun _ ↦ Set.Ioi Y₀,
    Filter.univ_pi_mem_pi (fun _ ↦ Filter.Ioi_mem_atTop Y₀) (by simp [Filter.cofinite_eq_bot]),
    fun τ hτ ↦ h τ fun w ↦ hτ w (Set.mem_univ w)⟩

end CuspTube

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
