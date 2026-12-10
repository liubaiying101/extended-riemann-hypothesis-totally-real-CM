module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashLattice
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisModular
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerZeroHolomorphy
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Reduction of `normConstTerm` of `heckeEisAdelic` to `s = 0` limits

Combines `heckeEisRawS_slashSpectral_cusp`, `exists_heckeEis_continuation`, the identity theorem
on `{Re s > -1/4} \ {1 - k/2}`, and `tendsto_atImInfty_iff_fourierCoeff_zero` to prove
`normConstTerm_heckeEisAdelic_eq_limit` (re-exporting `CuspSlashLattice` and `CuspSlashedU0`).
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma isOpen_halfSpace_sdiff_singleton (a : ℂ) :
    IsOpen ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {a}) :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

private lemma isPreconnected_halfSpace_sdiff_singleton (a : ℂ) :
    IsPreconnected ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {a}) := by
  let S : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {a}
  let R : ℝ := 1 + |a.re|
  let p₀ : ℂ := (R + 1 : ℝ)
  have hR : -(1 / 4 : ℝ) < R := by have := abs_nonneg a.re; dsimp [R]; linarith
  have hbase_sub : {w : ℂ | R < w.re} ⊆ S := fun w hw ↦ ⟨lt_trans hR hw, fun h ↦ by
    change R < w.re at hw; rw [Set.mem_singleton_iff] at h; rw [h] at hw
    dsimp only [R] at hw; linarith [le_abs_self a.re]⟩
  have hbase_conv : Convex ℝ {w : ℂ | R < w.re} := fun x hx y hy u v hu hv _ ↦ by
    change R < (u • x + v • y : ℂ).re; change R < x.re at hx; change R < y.re at hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [min_le_left x.re y.re, min_le_right x.re y.re, lt_min hx hy]
  have hp₀ : p₀ ∈ {w : ℂ | R < w.re} := by change R < R + 1; linarith
  refine (IsPathConnected.isConnected ⟨p₀, hbase_sub hp₀, fun z hz ↦ ?_⟩).isPreconnected
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_halfSpace_sdiff_singleton a) z hz
  let t : ℝ := if z.im + ε / 2 = a.im then ε / 4 else ε / 2
  have ht0 : 0 < t := by dsimp [t]; split_ifs <;> positivity
  have htε : t < ε := by dsimp [t]; split_ifs <;> linarith
  have hta : z.im + t ≠ a.im := by dsimp [t]; split_ifs with h <;> [linarith; exact h]
  let z₁ : ℂ := z + ((t : ℝ) : ℂ) * Complex.I
  have hj1 : JoinedIn S z z₁ :=
    ((convex_ball z ε).isPathConnected ⟨z, Metric.mem_ball_self hε⟩).joinedIn z (Metric.mem_ball_self hε) z₁
      (by rw [Metric.mem_ball, dist_eq_norm, show z₁ - z = ((t : ℝ) : ℂ) * Complex.I by ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact htε)
      |>.mono hball
  let L : Set ℂ := {w : ℂ | -(1 / 4 : ℝ) < w.re ∧ w.im = z₁.im}
  have hz₁_im : z₁.im = z.im + t := by simp [z₁]
  have hL_sub : L ⊆ S := fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, fun h ↦ hta (by subst h; linarith)⟩
  have hL_conv : Convex ℝ L := fun x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ u v hu hv huv ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
    · nlinarith [min_le_left x.re y.re, min_le_right x.re y.re, lt_min hx1 hy1]
    · rw [hx2, hy2]; linear_combination z₁.im * huv
  let z₂ : ℂ := ((max (R + 1) z₁.re : ℝ) : ℂ) + (z₁.im : ℂ) * Complex.I
  have hz₂_re : z₂.re = max (R + 1) z₁.re := by simp [z₂]
  have hz₁_L : z₁ ∈ L := ⟨by simpa [z₁] using hz.1, rfl⟩
  have hz₂_L : z₂ ∈ L := ⟨by linarith [le_max_left (R + 1) z₁.re, hR, hz₂_re], by simp [z₂]⟩
  have hz₂_base : z₂ ∈ {w : ℂ | R < w.re} := by change R < z₂.re; linarith [le_max_left (R + 1) z₁.re, hz₂_re]
  exact ((hj1.trans ((hL_conv.isPathConnected ⟨z₁, hz₁_L⟩).joinedIn z₁ hz₁_L z₂ hz₂_L |>.mono hL_sub)).trans
    ((hbase_conv.isPathConnected ⟨p₀, hp₀⟩).joinedIn z₂ hz₂_base p₀ hp₀ |>.mono hbase_sub)).symm

private lemma differentiable_automorphyFactorSpectral (k : ℤ) (γ : GL (Fin 2) F)
    (z : HilbertHalfSpace F) :
    Differentiable ℂ (fun s ↦ automorphyFactorSpectral k s γ z) := by
  have hnorm_ne : ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, abs_ne_zero, Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero
  have h1 : Differentiable ℂ (fun s : ℂ ↦ detNormFactor k γ *
      (((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ^ s)) :=
    (differentiable_id.const_cpow (Or.inl hnorm_ne)).const_mul _
  refine h1.mul ?_
  have heq : (fun s : ℂ ↦ ∏ w : InfinitePlace F,
      let d := UpperHalfPlane.denom (toGLReal w γ) (z w)
      d ^ (-k) * ((‖d‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) =
      ∏ w ∈ Finset.univ, fun s : ℂ ↦
        let d := UpperHalfPlane.denom (toGLReal w γ) (z w)
        d ^ (-k) * ((‖d‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    ext s; simp only [Finset.prod_apply]
  rw [heq]
  refine Finset.prod_induction _ (fun f ↦ Differentiable ℂ f)
    (fun _ _ hf hg ↦ hf.mul hg) (differentiable_const 1) fun w _ ↦ ?_
  have hd : ((‖UpperHalfPlane.denom (toGLReal w γ) (z w)‖ ^ (2 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (UpperHalfPlane.denom_ne_zero _ _))
  exact (differentiable_id.neg.const_cpow (Or.inl hd)).const_mul _

private lemma differentiableOn_finsum {ι : Type*} [Finite ι] {f : ι → ℂ → ℂ} {s : Set ℂ}
    (hf : ∀ i, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun z ↦ ∑ᶠ i, f i z) s := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simp_rw [finsum_eq_sum_of_fintype]
  exact DifferentiableOn.fun_sum fun i _ ↦ hf i

private lemma tendsto_finsum_zero {α ι : Type*} [Finite ι] {l : Filter α} {f : ι → α → ℂ}
    (hf : ∀ i, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ᶠ i, f i x) l (𝓝 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  simp_rw [finsum_eq_sum_of_fintype]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih => simpa [Finset.sum_insert hi] using (hf i).add ih

omit [NumberField.IsTotallyReal F] in
private lemma cuspSlashedNonconst_quot_props (P : PolarizationData F) (k : ℤ)
    (𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰) (𝒜' : CuspRep F) (c : ClassGroup (𝓞 F)) :
    ((wideClassRep c * cuspB P 𝒜' * FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') *
        FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((wideClassRep c * cuspB P 𝒜' * FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') *
        (FractionalIdeal.mk0 F 𝔫₂)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ∧
      ((wideClassRep c * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ *
          (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((wideClassRep c * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ *
        (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F) ∧
      (∀ (q₁ : fracQuot (wideClassRep c * cuspB P 𝒜' * FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') *
          (FractionalIdeal.mk0 F 𝔫₂)⁻¹) (wideClassRep c * cuspB P 𝒜' *
          FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') * FractionalIdeal.mk0 F 𝔫₁))
        (ε : (𝓞 F)ˣ), ε ∈ eisUnits (𝔫₁ * 𝔫₂) k →
        (((ε : 𝓞 F) : F) - 1) * fracQuotRep q₁ ∈ (wideClassRep c * cuspB P 𝒜' *
          FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') * FractionalIdeal.mk0 F 𝔫₁ :
          FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ (q₂ : fracQuot (wideClassRep c * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ *
          (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹) (wideClassRep c * periodIdeal P 𝒜'.cl *
          (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ *
          FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)))
        (ε : (𝓞 F)ˣ), ε ∈ eisUnits (𝔫₁ * 𝔫₂) k →
        (((ε : 𝓞 F) : F) - 1) * fracQuotRep q₂ ∈ (wideClassRep c * periodIdeal P 𝒜'.cl *
          (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ *
          FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : FractionalIdeal (𝓞 F)⁰ F)) := by
  let 𝔤 := cuspG P 𝔫₂ 𝒜'
  let 𝔯 := wideClassRep c
  let M₁' := 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
  let L₁' := 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔫₁
  let M₂' := 𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹
  let L₂' := M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
  change (L₁' : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₁' : FractionalIdeal (𝓞 F)⁰ F) ∧
    (L₂' : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₂' : FractionalIdeal (𝓞 F)⁰ F) ∧
    (∀ (q₁ : fracQuot M₁' L₁') (ε : (𝓞 F)ˣ), ε ∈ eisUnits (𝔫₁ * 𝔫₂) k →
      (((ε : 𝓞 F) : F) - 1) * fracQuotRep q₁ ∈ (L₁' : FractionalIdeal (𝓞 F)⁰ F)) ∧
    (∀ (q₂ : fracQuot M₂' L₂') (ε : (𝓞 F)ˣ), ε ∈ eisUnits (𝔫₁ * 𝔫₂) k →
      (((ε : 𝓞 F) : F) - 1) * fracQuotRep q₂ ∈ (L₂' : FractionalIdeal (𝓞 F)⁰ F))
  have h1 : (FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one
  have h2 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [← FractionalIdeal.coe_mk0, ← Units.val_mul] using mul_le_mul_of_nonneg_left
      (FractionalIdeal.coeIdeal_le_one (I := 𝔫₂.1))
      (FractionalIdeal.zero_le ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
  have hL₁_le : (L₁' : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₁' : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [L₁', M₁', Units.val_mul] using mul_le_mul_of_nonneg_left (h1.trans h2)
      (FractionalIdeal.zero_le ((𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
  have hL₂_le : (L₂' : FractionalIdeal (𝓞 F)⁰ F) ≤ (M₂' : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show L₂' = M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) from rfl, Units.val_mul,
      FractionalIdeal.coe_mk0]
    simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := (𝔫₁ * 𝔫₂).1))
      (FractionalIdeal.zero_le (M₂' : FractionalIdeal (𝓞 F)⁰ F))
  have hM₁_prod : M₁' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = L₁' := by
    dsimp [M₁', L₁']
    rw [show FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) =
      FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ from
      Units.ext (by simp [FractionalIdeal.coe_mk0])]
    calc 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ *
          (FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂)
        = 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 *
            ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) *
            FractionalIdeal.mk0 F 𝔫₁ := by ac_rfl
      _ = 𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔫₁ := by simp
  have hε_mem : ∀ ε ∈ eisUnits (𝔫₁ * 𝔫₂) k,
      ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : FractionalIdeal (𝓞 F)⁰ F) := by
    intro ε hε
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
    exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
  refine ⟨hL₁_le, hL₂_le, fun q₁ ε hε ↦ ?_, fun q₂ ε hε ↦ ?_⟩
  · rw [mul_comm (((ε : 𝓞 F) : F) - 1)]
    exact (congrArg (fun X : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦
        fracQuotRep q₁ * (((ε : 𝓞 F) : F) - 1) ∈ (X : FractionalIdeal (𝓞 F)⁰ F))
      hM₁_prod).mp ((Units.val_mul M₁' (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))).symm ▸
        FractionalIdeal.mul_mem_mul (Quotient.out q₁).2 (hε_mem ε hε))
  · rw [mul_comm (((ε : 𝓞 F) : F) - 1)]
    exact (Units.val_mul M₂' (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))).symm ▸
      FractionalIdeal.mul_mem_mul (Quotient.out q₂).2 (hε_mem ε hε)

private lemma differentiableOn_cuspSlashedNonconst (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (𝒜' : CuspRep F) (z : HilbertHalfSpace F) :
    DifferentiableOn ℂ (cuspSlashedNonconst P k χ₁ χ₂ 𝒜' z) {s : ℂ | -(1 / 4 : ℝ) < s.re} := by
  unfold cuspSlashedNonconst
  have ht_ne : (((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]
    exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t 𝒜'.cl))
  have hpre : DifferentiableOn ℂ (fun s : ℂ ↦ heckeEisConst P k 𝔫₁ 𝔫₂ 𝒜'.cl *
      ((((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
      rayCharGaussSum χ₂) {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
    (((differentiable_id.neg.const_cpow (Or.inl ht_ne)).const_mul _).mul_const _).differentiableOn
  refine hpre.mul (differentiableOn_finsum fun c ↦ ?_)
  let 𝔯 := wideClassRep c
  have hr_ne : (((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]
    exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero 𝔯)
  have hr_diff : DifferentiableOn ℂ (fun s : ℂ ↦
      ((((FractionalIdeal.absNorm (𝔯 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
        ((k : ℂ) + 2 * s))) {s : ℂ | -(1 / 4 : ℝ) < s.re} :=
    (((differentiable_id.const_mul (2 : ℂ)).const_add (k : ℂ)).const_cpow (Or.inl hr_ne)).differentiableOn
  obtain ⟨hL₁_le, hL₂_le, hU1, hU2⟩ := cuspSlashedNonconst_quot_props P k 𝔫₁ 𝔫₂ 𝒜' c
  have _ := finite_fracQuot hL₁_le
  have _ := finite_fracQuot hL₂_le
  refine hr_diff.mul (differentiableOn_finsum fun q₁ ↦ differentiableOn_finsum fun q₂ ↦
    DifferentiableOn.const_mul ?_ _)
  exact differentiableOn_partialEisNonconstCont hk (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k)
    (fun _ h ↦ h.2) (hU1 q₁) (hU2 q₂) z

private lemma tendsto_const_mul_zero {α : Type*} {l : Filter α} (c : ℂ) {f : α → ℂ}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x ↦ c * f x) l (𝓝 0) := by
  simpa using hf.const_mul c

private lemma tendsto_cuspSlashedNonconst_zero (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (𝒜' : CuspRep F) :
    Tendsto (fun z ↦ cuspSlashedNonconst P k χ₁ χ₂ 𝒜' z 0) atImInfty (𝓝 0) := by
  unfold cuspSlashedNonconst
  dsimp only
  refine tendsto_const_mul_zero _ (tendsto_finsum_zero fun c ↦ ?_)
  obtain ⟨hL₁_le, hL₂_le, hU1, hU2⟩ := cuspSlashedNonconst_quot_props P k 𝔫₁ 𝔫₂ 𝒜' c
  have _ := finite_fracQuot hL₁_le
  have _ := finite_fracQuot hL₂_le
  refine tendsto_const_mul_zero _ (tendsto_finsum_zero fun q₁ ↦ tendsto_finsum_zero fun q₂ ↦ ?_)
  exact tendsto_const_mul_zero _
    (isHolomorphic_partialEisNonconstCont_zero hk (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k)
      (fun _ h ↦ h.2) (hU1 q₁) (hU2 q₂)).2

private lemma fourierCoeff_zero_eq_of_tendsto {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    {c : ℂ} (htend : Tendsto φ atImInfty (𝓝 c)) :
    fourierCoeff I φ 0 = c := by
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  obtain ⟨S, hS, hSε⟩ := Filter.mem_comap.mp (Metric.tendsto_nhds.mp htend ε hε)
  obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp hS
  choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
  let y : InfinitePlace F → ℝ := fun _ ↦ max 1 (Finset.univ.sup' Finset.univ_nonempty m)
  have hy : ∀ w, 0 < y w := fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [fourierCoeff_eq_integral_shift hhol hper (Submodule.zero_mem _) y hy]
  simp_rw [show ∀ t, eF (0 : F) (realLinCombAt I y hy t) = 1 from fun t ↦ by simp [eF],
    inv_one, mul_one]
  have hvol : (MeasureTheory.volume.real (unitCube I) : ℂ) = 1 := by
    rw [MeasureTheory.Measure.real_def, volume_unitCube, ENNReal.toReal_one, Complex.ofReal_one]
  have hconst : c = ∫ _ in unitCube I, c := by
    rw [MeasureTheory.setIntegral_const, Complex.real_smul, hvol, one_mul]
  have hint1 := integrableOn_fourierIntegrandAt I hhol y hy 0
  simp only [eF, map_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    Complex.exp_zero, inv_one, mul_one] at hint1
  have hint2 : MeasureTheory.Integrable (fun _ ↦ c)
      (MeasureTheory.volume.restrict (unitCube I)) :=
    (continuous_const : Continuous fun _ ↦ c).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  conv_lhs => rw [hconst, ← MeasureTheory.integral_sub hint1 hint2]
  have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    fun t _ ↦ (by simpa [dist_eq_norm] using hSε (hTS fun w _ ↦ hm w _ (by
      simp only [realLinCombAt_im, y]
      exact (Finset.le_sup' m (Finset.mem_univ w)).trans (le_max_right _ _))) :
      ‖φ (realLinCombAt I y hy t) - c‖ < ε).le
  rw [MeasureTheory.Measure.real_def, volume_unitCube, ENNReal.toReal_one, mul_one] at hle
  linarith

/-- Reduction of `normConstTerm` of `heckeEisAdelic` at a unimodular cusp representative `𝒜'`
to the `s = 0` values of analytic continuations of `cuspSlashedU0` and `cuspSlashedT0`. -/
theorem normConstTerm_heckeEisAdelic_eq_limit (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F))
    (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1)
    (hβ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (hδ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    {cU0 cT0 : ℂ}
    (hU0 : ∃ U0 : ℂ → ℂ,
      DifferentiableOn ℂ U0 ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2}) ∧
      ContinuousAt U0 0 ∧
      (∀ s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) → U0 s = cuspSlashedU0 P k χ₁ χ₂ 𝒜' s) ∧
      U0 0 = cU0)
    (hT0 : ∃ T0 : HilbertHalfSpace F → ℂ → ℂ,
      (∀ z, DifferentiableOn ℂ (T0 z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2})) ∧
      (∀ z, ContinuousAt (T0 z) 0) ∧
      (∀ z s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) → T0 z s = cuspSlashedT0 P k χ₁ χ₂ 𝒜' z s) ∧
      (∀ z, T0 z 0 = cT0)) :
    normConstTerm P k (𝔫₁ * 𝔫₂) (heckeEisAdelic P k χ₁ χ₂) 𝒜' =
      (cU0 + cT0) * normFactor P k 𝒜'.cl *
        ((((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(k : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨U0, hU0_diff, hU0_cont, hU0_raw, hU0_zero⟩ := hU0
  obtain ⟨T0, hT0_diff, hT0_cont, hT0_raw, hT0_zero⟩ := hT0
  obtain ⟨G, hG_diff, hG_cont, hG_raw, hG_zero⟩ :=
    exists_heckeEis_continuation P hk χ₁ χ₂ hsgn hprim hnotex
  have hslash_eq : ∀ z : HilbertHalfSpace F,
      slash k 𝒜'.mat (heckeEisComp P k χ₁ χ₂ 𝒜'.cl) z =
        cU0 + cT0 + cuspSlashedNonconst P k χ₁ χ₂ 𝒜' z 0 := by
    intro z
    let S₀ : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2}
    let Φ : ℂ → ℂ := fun s ↦
      automorphyFactorSpectral k s 𝒜'.mat z * G 𝒜'.cl (𝒜'.mat • z) s -
        (U0 s + T0 z s + cuspSlashedNonconst P k χ₁ χ₂ 𝒜' z s)
    have hΦ_ana : AnalyticOnNhd ℂ Φ S₀ :=
      (((differentiable_automorphyFactorSpectral k 𝒜'.mat z).differentiableOn.mul
          (hG_diff 𝒜'.cl (𝒜'.mat • z))).sub
        ((hU0_diff.add (hT0_diff z)).add
          ((differentiableOn_cuspSlashedNonconst P hk χ₁ χ₂ 𝒜' z).mono Set.sdiff_subset))).analyticOnNhd
        (isOpen_halfSpace_sdiff_singleton _)
    let s₀ : ℂ := ((max (1 : ℝ) ((3 - (k : ℝ)) / 2) : ℝ) : ℂ)
    have hs₀_re : 0 < s₀.re ∧ 2 < 2 * s₀.re + (k : ℝ) := by
      simp only [s₀, Complex.ofReal_re]
      exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        by linarith [le_max_right (1 : ℝ) ((3 - (k : ℝ)) / 2)]⟩
    have hs₀_S : s₀ ∈ S₀ := by
      refine ⟨show -(1 / 4 : ℝ) < s₀.re by linarith [hs₀_re.1], fun h ↦ ?_⟩
      have hre := congrArg Complex.re h
      simp only [s₀, Complex.ofReal_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re,
        Complex.intCast_re] at hre
      have hsre : s₀.re = max (1 : ℝ) ((3 - (k : ℝ)) / 2) := by simp [s₀]
      linarith [hs₀_re.2, hre, hsre]
    have hΦ_ev : Φ =ᶠ[𝓝 s₀] 0 := by
      have hopen : IsOpen {s : ℂ | 0 < s.re ∧ 2 < 2 * s.re + (k : ℝ)} :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt continuous_const ((continuous_const.mul Complex.continuous_re).add continuous_const))
      refine Filter.eventually_of_mem (hopen.mem_nhds hs₀_re) fun s ⟨hs1, hs2⟩ ↦ ?_
      have hsp := heckeEisRawS_slashSpectral_cusp P hk χ₁ χ₂ 𝒜' hdet hβ hδ z hs1 hs2
      dsimp only [slashSpectral] at hsp
      simp only [Φ, Pi.zero_apply, hG_raw 𝒜'.cl (𝒜'.mat • z) s hs1 hs2,
        hU0_raw s hs1 hs2, hT0_raw z s hs1 hs2]
      exact sub_eq_zero.mpr hsp
    have hΦ_S : ∀ s ∈ S₀, Φ s = 0 := fun s hs ↦
      hΦ_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_halfSpace_sdiff_singleton _) hs₀_S hΦ_ev hs
    have hΦ_ev0 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Φ s = 0 := by
      have h1 : {s : ℂ | -(1 / 4 : ℝ) < s.re} ∈ 𝓝 (0 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      have h2 : ({1 - (k : ℂ) / 2}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := by
        by_cases h0 : (1 - (k : ℂ) / 2) = 0
        · simpa [h0] using (self_mem_nhdsWithin : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] 0)
        · exact nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm h0))
      filter_upwards [nhdsWithin_le_nhds h1, h2] with s hs1 hs2
      exact hΦ_S s ⟨hs1, hs2⟩
    have hnc_cont : ContinuousAt (cuspSlashedNonconst P k χ₁ χ₂ 𝒜' z) 0 :=
      ((differentiableOn_cuspSlashedNonconst P hk χ₁ χ₂ 𝒜' z).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num))).continuousAt
    have hΦ_cont : ContinuousAt Φ 0 :=
      (((differentiable_automorphyFactorSpectral k 𝒜'.mat z).continuous.continuousAt.mul
        (hG_cont 𝒜'.cl (𝒜'.mat • z))).sub
        ((hU0_cont.add (hT0_cont z)).add hnc_cont))
    have hΦ0 : Φ 0 = 0 :=
      tendsto_nhds_unique hΦ_cont.continuousWithinAt.tendsto
        (tendsto_const_nhds.congr' (hΦ_ev0.mono fun _ hs ↦ hs.symm))
    dsimp only [Φ] at hΦ0
    rw [automorphyFactorSpectral_zero, hG_zero 𝒜'.cl (𝒜'.mat • z), hU0_zero, hT0_zero] at hΦ0
    exact sub_eq_zero.mp hΦ0
  have hadelic_eq : ∀ z : HilbertHalfSpace F,
      heckeEisAdelic P k χ₁ χ₂ z (cuspRepToGL P 𝒜') =
        cU0 + cT0 + cuspSlashedNonconst P k χ₁ χ₂ 𝒜' z 0 := fun z ↦ by
    have heq := ofComponents_eq_of_eq_mul P
      (fun c _ hγ ↦ heckeEisComp_gamma_invariant P hk χ₁ χ₂ hsgn hprim hnotex c hγ)
      (inv_mem 𝒜'.det_pos) (one_mem _) (c := 𝒜'.cl) (g := cuspRepToGL P 𝒜')
      (by simp [cuspRepToGL]) z
    rw [inv_inv] at heq
    exact heq.trans (hslash_eq z)
  have htend : Tendsto (fun z ↦ heckeEisAdelic P k χ₁ χ₂ z (cuspRepToGL P 𝒜'))
      atImInfty (𝓝 (cU0 + cT0)) := by
    simp_rw [hadelic_eq]
    simpa using tendsto_const_nhds.add (tendsto_cuspSlashedNonconst_zero P hk χ₁ χ₂ 𝒜')
  have hf := heckeEisAdelic_mem_ModularForms P hk χ₁ χ₂ hsgn hprim hnotex
  have hfc : fourierCoeff (cuspPeriodIdeal (𝔫₁ * 𝔫₂) (cuspRepToGL P 𝒜'))
      (fun z ↦ heckeEisAdelic P k χ₁ χ₂ z (cuspRepToGL P 𝒜')) 0 = cU0 + cT0 :=
    fourierCoeff_zero_eq_of_tendsto (hf.1.2 (cuspRepToGL P 𝒜'))
      (isPeriodic_at_cusp hf (cuspRepToGL P 𝒜')) htend
  have hdn : detNormFactor k 𝒜'.mat = 1 := by simp [detNormFactor, hdet]
  rw [normConstTerm, hfc, hdn, mul_one]

end Lib.HilbertModularForms
