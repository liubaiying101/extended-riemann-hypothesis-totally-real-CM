module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.PartialEisCuspBound
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Cusp boundedness `slash k γ (heckeEisComp ...) =O[atImInfty] 1` for all `γ ∈ GL₂⁺(F)`

Proves `heckeEisComp_slash_isBigO_atImInfty` by combining `partialEis_slash_eq_finset_sum`,
`partialEis_cont_and_isBigO_atImInfty`, `exists_heckeEisRawS_continuation`, and the complex
identity theorem at `s = 0`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Boundedness at `atImInfty` of `slash k γ (heckeEisComp P k χ₁ χ₂ cl)` for every `γ ∈ GL₂⁺(F)`. -/
private lemma isOpen_halfSpace_sdiff_single (a : ℂ) :
    IsOpen ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {a}) :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton

private lemma isPreconnected_halfSpace_sdiff_single (a : ℂ) :
    IsPreconnected ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {a}) := by
  let S : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {a}
  let R : ℝ := 1 + |a.re|
  let p₀ : ℂ := (R + 1 : ℝ)
  have hR : -(1 / 4 : ℝ) < R := by have := abs_nonneg a.re; dsimp [R]; linarith
  have hbase_sub : {w : ℂ | R < w.re} ⊆ S := fun w hw ↦ ⟨lt_trans hR hw, fun h ↦ by
    change R < w.re at hw; dsimp only [R] at hw
    have := congrArg Complex.re h; linarith [le_abs_self a.re]⟩
  have hbase_conv : Convex ℝ {w : ℂ | R < w.re} := fun x hx y hy u v hu hv huv ↦ by
    change R < (u • x + v • y : ℂ).re
    change R < x.re at hx; change R < y.re at hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hmin : min x.re y.re ≤ u * x.re + v * y.re := by
      nlinarith [min_le_left x.re y.re, min_le_right x.re y.re]
    linarith [lt_min hx hy]
  have hp₀ : p₀ ∈ {w : ℂ | R < w.re} := by change R < R + 1; linarith
  refine (IsPathConnected.isConnected ⟨p₀, hbase_sub hp₀, fun z hz ↦ ?_⟩).isPreconnected
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_halfSpace_sdiff_single a) z hz
  have ht_ex : ∃ t : ℝ, 0 < t ∧ t < ε ∧ z.im + t ≠ a.im := by
    by_cases h1 : z.im + ε / 2 ≠ a.im
    · exact ⟨ε / 2, by positivity, by linarith, h1⟩
    · exact ⟨ε / 4, by positivity, by linarith, fun h2 ↦ h1 (by linarith)⟩
  obtain ⟨t, ht0, htε, hta⟩ := ht_ex
  let z₁ : ℂ := z + ((t : ℝ) : ℂ) * Complex.I
  have hj1 : JoinedIn S z z₁ :=
    ((convex_ball z ε).isPathConnected ⟨z, Metric.mem_ball_self hε⟩).joinedIn z (Metric.mem_ball_self hε) z₁
      (by rw [Metric.mem_ball, dist_eq_norm, show z₁ - z = ((t : ℝ) : ℂ) * Complex.I by ring, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact htε) |>.mono hball
  let L : Set ℂ := {w : ℂ | -(1 / 4 : ℝ) < w.re ∧ w.im = z₁.im}
  have hz₁_im : z₁.im = z.im + t := by simp [z₁]
  have hL_sub : L ⊆ S := fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, fun h ↦ by
    subst h; exact hta (by linarith)⟩
  have hL_conv : Convex ℝ L := fun x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ u v hu hv huv ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
    · have hmin : min x.re y.re ≤ u * x.re + v * y.re := by
        nlinarith [min_le_left x.re y.re, min_le_right x.re y.re]
      linarith [lt_min hx1 hy1]
    · rw [hx2, hy2]; linear_combination z₁.im * huv
  let z₂ : ℂ := ((max (R + 1) z₁.re : ℝ) : ℂ) + (z₁.im : ℂ) * Complex.I
  have hz₁_L : z₁ ∈ L := ⟨by simpa [z₁] using hz.1, rfl⟩
  have hz₂_L : z₂ ∈ L := ⟨by
    change -(1 / 4 : ℝ) < (((max (R + 1) z₁.re : ℝ) : ℂ) + (z₁.im : ℂ) * Complex.I).re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero]
    linarith [le_max_left (R + 1) z₁.re, hR], by simp [z₂]⟩
  have hz₂_base : z₂ ∈ {w : ℂ | R < w.re} := by
    change R < (((max (R + 1) z₁.re : ℝ) : ℂ) + (z₁.im : ℂ) * Complex.I).re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero]
    linarith [le_max_left (R + 1) z₁.re]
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
  have hprod : Differentiable ℂ (fun s : ℂ ↦ ∏ w : InfinitePlace F,
      let d := UpperHalfPlane.denom (toGLReal w γ) (z w)
      d ^ (-k) * ((‖d‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) := by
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
  exact h1.mul hprod

omit [NumberField.IsTotallyReal F] in
private lemma isBigO_sum {ι : Type*} (s : Finset ι) (f : ι → HilbertHalfSpace F → ℂ)
    (hf : ∀ i ∈ s, f i =O[atImInfty] (fun _ ↦ (1 : ℂ))) :
    (fun z ↦ ∑ i ∈ s, f i z) =O[atImInfty] (fun _ ↦ (1 : ℂ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Asymptotics.isBigO_zero _ _
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {a : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun z ↦ ∑ i ∈ s, f i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma partialEis_slash_cont_isBigO {k : ℤ} (hk : 1 ≤ k)
    {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F)
    (hU1 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F))
    (hU2 : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L₂ : FractionalIdeal (𝓞 F)⁰ F))
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    ∃ H : HilbertHalfSpace F → ℂ → ℂ,
      (∀ z, DifferentiableOn ℂ (H z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2})) ∧
      (∀ z, ContinuousAt (H z) 0) ∧
      (∀ z s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) →
        H z s = slashSpectral k s γ (fun w ↦ partialEis k U L₁ L₂ u₀ v₀ w s) z) ∧
      (fun z ↦ H z 0) =O[atImInfty] (fun _ ↦ (1 : ℂ)) := by
  obtain ⟨U', hle, hU', L₁', L₂', S, hS, hslash⟩ :=
    partialEis_slash_eq_finset_sum hk hU hUk L₁ L₂ u₀ v₀ hU1 hU2 hγ
  choose Gp hGp_diff hGp_cont hGp_raw hGp_O using fun p : S ↦
    partialEis_cont_and_isBigO_atImInfty hk hU' (fun ε hε ↦ hUk ε (hle hε))
      L₁' L₂' p.1.1 p.1.2 (fun ε hε ↦ (hS p.1 p.2 ε hε).1) (fun ε hε ↦ (hS p.1 p.2 ε hε).2)
  have hnorm_ne : ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, abs_ne_zero, Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero
  let pre (s : ℂ) : ℂ :=
    detNormFactor k γ * (((|(Algebra.norm ℚ (γ.det : F) : ℝ)| : ℝ) : ℂ) ^ s) *
      ((U'.subgroupOf U).index : ℂ)⁻¹
  have hpre_diff : Differentiable ℂ pre :=
    ((differentiable_id.const_cpow (Or.inl hnorm_ne)).const_mul _).mul_const _
  refine ⟨fun z s ↦ pre s * ∑ p ∈ S.attach, Gp p z s, ?_, ?_, ?_, ?_⟩
  · intro z
    exact hpre_diff.differentiableOn.mul
      (DifferentiableOn.fun_sum fun p _ ↦ hGp_diff p z)
  · intro z
    exact hpre_diff.continuous.continuousAt.mul
      (continuousAt_sum S.attach _ fun p _ ↦ hGp_cont p z)
  · intro z s hs1 hs2
    rw [hslash z hs2]
    dsimp only [pre]
    congr 1
    rw [Finset.sum_congr rfl fun p _ ↦ hGp_raw p z s hs1 hs2]
    exact Finset.sum_attach S (fun p ↦ partialEis k U' L₁' L₂' p.1 p.2 z s)
  · exact (isBigO_sum S.attach (fun p z ↦ Gp p z 0) fun p _ ↦ hGp_O p).const_mul_left (pre 0)

private lemma heckeEisClassSum_slash_cont_isBigO (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (cl : NarrowClassGroup F)
    (c : ClassGroup (𝓞 F)) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    ∃ H : HilbertHalfSpace F → ℂ → ℂ,
      (∀ z, DifferentiableOn ℂ (H z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2})) ∧
      (∀ z, ContinuousAt (H z) 0) ∧
      (∀ z s, 0 < s.re → 2 < 2 * s.re + (k : ℝ) →
        H z s = slashSpectral k s γ (fun w ↦ heckeEisClassSum P k χ₁ χ₂ cl (wideClassRep c) w s) z) ∧
      (fun z ↦ H z 0) =O[atImInfty] (fun _ ↦ (1 : ℂ)) := by
  let U := eisUnits (𝔫₁ * 𝔫₂) k
  let 𝔯 := wideClassRep c
  let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
  let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
  let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
  have hJ₁_le : (J₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show J₁ = 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) from rfl, Units.val_mul,
      FractionalIdeal.coe_mk0]
    simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := (𝔫₁ * 𝔫₂).1))
      (FractionalIdeal.zero_le (𝔯 : FractionalIdeal (𝓞 F)⁰ F))
  have hJ₂_le : (J₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : (FractionalIdeal.mk0 F 𝔫₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
      rw [FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one
    have h2 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [← FractionalIdeal.coe_mk0, ← Units.val_mul] using mul_le_mul_of_nonneg_left
        (FractionalIdeal.coeIdeal_le_one (I := 𝔫₂.1))
        (FractionalIdeal.zero_le ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
    simpa [J₂, I₂, Units.val_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h1.trans h2)
        (FractionalIdeal.zero_le (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)))
      (FractionalIdeal.zero_le (𝔯 : FractionalIdeal (𝓞 F)⁰ F))
  have _ : Finite (fracQuot 𝔯 J₁) := finite_fracQuot hJ₁_le
  have _ : Finite (fracQuot I₂ J₂) := finite_fracQuot hJ₂_le
  let _ : Fintype (fracQuot 𝔯 J₁) := Fintype.ofFinite _
  let _ : Fintype (fracQuot I₂ J₂) := Fintype.ofFinite _
  have hI₂_prod : I₂ * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = J₂ := by
    dsimp [I₂, J₂]
    rw [show FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) =
      FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂ from Units.ext (by simp [FractionalIdeal.coe_mk0])]
    calc periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯 *
          (FractionalIdeal.mk0 F 𝔫₁ * FractionalIdeal.mk0 F 𝔫₂)
        = periodIdeal P cl * ((FractionalIdeal.mk0 F 𝔫₂)⁻¹ * FractionalIdeal.mk0 F 𝔫₂) *
            FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by ac_rfl
      _ = periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯 := by simp
  have hU1 : ∀ q₁ : fracQuot 𝔯 J₁, ∀ ε ∈ U,
      (((ε : 𝓞 F) : F) - 1) * fracQuotRep q₁ ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) := fun q₁ ε hε ↦ by
    have hε1 : ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
          FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
      exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
    rw [mul_comm (((ε : 𝓞 F) : F) - 1)]
    exact (Units.val_mul 𝔯 (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))).symm ▸
      FractionalIdeal.mul_mem_mul (Quotient.out q₁).2 hε1
  have hU2 : ∀ q₂ : fracQuot I₂ J₂, ∀ ε ∈ U,
      (((ε : 𝓞 F) : F) - 1) * fracQuotRep q₂ ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F) := fun q₂ ε hε ↦ by
    have hε1 : ((ε : 𝓞 F) : F) - 1 ∈ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) :
          FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
      exact ⟨(ε : 𝓞 F) - 1, hε.1, by simp⟩
    rw [mul_comm (((ε : 𝓞 F) : F) - 1)]
    exact (congrArg (fun X : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦
        fracQuotRep q₂ * (((ε : 𝓞 F) : F) - 1) ∈ (X : FractionalIdeal (𝓞 F)⁰ F))
      hI₂_prod).mp ((Units.val_mul I₂ (FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))).symm ▸
        FractionalIdeal.mul_mem_mul (Quotient.out q₂).2 hε1)
  choose Hq hHq_diff hHq_cont hHq_raw hHq_O using
    fun (q₁ : fracQuot 𝔯 J₁) (q₂ : fracQuot I₂ J₂) ↦
      partialEis_slash_cont_isBigO hk (eisUnits_finiteIndex (𝔫₁ * 𝔫₂) k) (fun _ h ↦ h.2)
        J₁ J₂ (fracQuotRep q₁) (fracQuotRep q₂) (hU1 q₁) (hU2 q₂) hγ
  let coeff (q₁ : fracQuot 𝔯 J₁) (q₂ : fracQuot I₂ J₂) : ℂ :=
    evalSignedChar χ₁ (fracQuotRep q₁) 𝔯⁻¹ *
      evalSignedChar χ₂⁻¹ (-(fracQuotRep q₂))
        (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P cl)⁻¹ * 𝔯⁻¹)
  refine ⟨fun z s ↦ ∑ q₁ : fracQuot 𝔯 J₁, ∑ q₂ : fracQuot I₂ J₂, coeff q₁ q₂ * Hq q₁ q₂ z s,
    ?_, ?_, ?_, ?_⟩
  · intro z
    exact DifferentiableOn.fun_sum fun q₁ _ ↦
      DifferentiableOn.fun_sum fun q₂ _ ↦ (hHq_diff q₁ q₂ z).const_mul (coeff q₁ q₂)
  · intro z
    exact continuousAt_sum Finset.univ _ fun q₁ _ ↦
      continuousAt_sum Finset.univ _ fun q₂ _ ↦
        (hHq_cont q₁ q₂ z).const_mul (coeff q₁ q₂)
  · intro z s hs1 hs2
    simp only [slashSpectral, heckeEisClassSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [hHq_raw q₁ q₂ z s hs1 hs2]
    dsimp only [slashSpectral, coeff]
    ring
  · refine isBigO_sum Finset.univ _ fun q₁ _ ↦
      isBigO_sum Finset.univ _ fun q₂ _ ↦ (hHq_O q₁ q₂).const_mul_left (coeff q₁ q₂)

/-- Boundedness at `atImInfty` of `slash k γ (heckeEisComp P k χ₁ χ₂ cl)` for every `γ ∈ GL₂⁺(F)`. -/
theorem heckeEisComp_slash_isBigO_atImInfty (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F))
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    slash k γ (heckeEisComp P k χ₁ χ₂ cl) =O[atImInfty] (fun _ ↦ (1 : ℂ)) := by
  let _ : Fintype (ClassGroup (𝓞 F)) := Fintype.ofFinite _
  obtain ⟨G, hG_diff, hG_cont, hG_raw, hG_zero⟩ :=
    exists_heckeEis_continuation P hk χ₁ χ₂ hsgn hprim hnotex
  choose Hc hHc_diff hHc_cont hHc_raw hHc_O using
    fun c : ClassGroup (𝓞 F) ↦ heckeEisClassSum_slash_cont_isBigO P hk χ₁ χ₂ cl c hγ
  have ht_ne : (((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]
    exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (P.t cl))
  let pre (s : ℂ) : ℂ :=
    heckeEisConst P k 𝔫₁ 𝔫₂ cl *
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-s)) *
      rayCharGaussSum χ₂
  have hpre_diff : Differentiable ℂ pre :=
    (((differentiable_id.neg.const_cpow (Or.inl ht_ne)).const_mul _).mul_const _)
  let rpow (c : ClassGroup (𝓞 F)) (s : ℂ) : ℂ :=
    (((FractionalIdeal.absNorm (wideClassRep c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
      ((k : ℂ) + 2 * s)
  have hrpow_diff (c : ClassGroup (𝓞 F)) : Differentiable ℂ (rpow c) := by
    have hr_ne : (((FractionalIdeal.absNorm (wideClassRep c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Rat.cast_ne_zero]
      exact FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero (wideClassRep c))
    exact ((differentiable_id.const_mul (2 : ℂ)).const_add (k : ℂ)).const_cpow (Or.inl hr_ne)
  let H (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
    pre s * ∑ c : ClassGroup (𝓞 F), rpow c s * Hc c z s
  have hH_diff (z : HilbertHalfSpace F) :
      DifferentiableOn ℂ (H z) ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2}) :=
    hpre_diff.differentiableOn.mul
      (DifferentiableOn.fun_sum fun c _ ↦ (hrpow_diff c).differentiableOn.mul (hHc_diff c z))
  have hH_cont (z : HilbertHalfSpace F) : ContinuousAt (H z) 0 :=
    hpre_diff.continuous.continuousAt.mul
      (continuousAt_sum Finset.univ _ fun c _ ↦
        (hrpow_diff c).continuous.continuousAt.mul (hHc_cont c z))
  have hH_raw (z : HilbertHalfSpace F) {s : ℂ} (hs1 : 0 < s.re) (hs2 : 2 < 2 * s.re + (k : ℝ)) :
      H z s = automorphyFactorSpectral k s γ z * heckeEisRawS P k χ₁ χ₂ cl (γ • z) s := by
    change pre s * ∑ c : ClassGroup (𝓞 F), rpow c s * Hc c z s =
      slashSpectral k s γ (fun w ↦ heckeEisRawS P k χ₁ χ₂ cl w s) z
    simp only [slashSpectral, heckeEisRawS, finsum_eq_sum_of_fintype, pre, rpow]
    rw [mul_left_comm (automorphyFactorSpectral k s γ z)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hHc_raw c z s hs1 hs2]
    dsimp only [slashSpectral]
    ring
  have hH_eq (z : HilbertHalfSpace F) :
      slash k γ (heckeEisComp P k χ₁ χ₂ cl) z = H z 0 := by
    let U : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2}
    let Φ : ℂ → ℂ := fun s ↦ automorphyFactorSpectral k s γ z * G cl (γ • z) s - H z s
    have hΦ_ana : AnalyticOnNhd ℂ Φ U :=
      (((differentiable_automorphyFactorSpectral k γ z).differentiableOn.mul
        (hG_diff cl (γ • z))).sub (hH_diff z)).analyticOnNhd
        (isOpen_halfSpace_sdiff_single _)
    let s₀ : ℂ := ((max (1 : ℝ) ((3 - (k : ℝ)) / 2) : ℝ) : ℂ)
    have hs₀_re : 0 < s₀.re ∧ 2 < 2 * s₀.re + (k : ℝ) := by
      simp only [s₀, Complex.ofReal_re]
      exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _),
        by linarith [le_max_right (1 : ℝ) ((3 - (k : ℝ)) / 2)]⟩
    have hs₀_U : s₀ ∈ U := by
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
      simp only [Φ, Pi.zero_apply, hG_raw cl (γ • z) s hs1 hs2, hH_raw z hs1 hs2, sub_self]
    have hΦ_U : ∀ s ∈ U, Φ s = 0 := fun s hs ↦
      hΦ_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_halfSpace_sdiff_single _) hs₀_U hΦ_ev hs
    have hΦ_ev0 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Φ s = 0 := by
      have h1 : {s : ℂ | -(1 / 4 : ℝ) < s.re} ∈ 𝓝 (0 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
      have h2 : ({1 - (k : ℂ) / 2}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := by
        by_cases h0 : (1 - (k : ℂ) / 2) = 0
        · simpa [h0] using (self_mem_nhdsWithin : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] 0)
        · exact nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm h0))
      filter_upwards [nhdsWithin_le_nhds h1, h2] with s hs1 hs2
      exact hΦ_U s ⟨hs1, hs2⟩
    have hΦ0 : Φ 0 = 0 :=
      tendsto_nhds_unique
        ((((differentiable_automorphyFactorSpectral k γ z).continuous.continuousAt.mul
          (hG_cont cl (γ • z))).sub (hH_cont z)).continuousWithinAt.tendsto)
        (tendsto_const_nhds.congr' (hΦ_ev0.mono fun _ hs ↦ hs.symm))
    change automorphyFactor k γ z * heckeEisComp P k χ₁ χ₂ cl (γ • z) = H z 0
    rw [← automorphyFactorSpectral_zero, ← hG_zero cl (γ • z)]
    exact sub_eq_zero.mp hΦ0
  simp_rw [funext hH_eq]
  exact (isBigO_sum Finset.univ (fun c z ↦ rpow c 0 * Hc c z 0)
    fun c _ ↦ (hHc_O c).const_mul_left (rpow c 0)).const_mul_left (pre 0)

end Lib.HilbertModularForms
