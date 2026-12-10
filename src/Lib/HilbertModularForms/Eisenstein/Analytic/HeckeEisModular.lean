module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisCompHolo
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisCuspBound
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisGammaInv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Modularity of `heckeEisAdelic` in `ModularForms k (K1 (𝔫₁ * 𝔫₂))`

Proves `heckeEisComp_gamma_invariant` for all `k ≥ 1` by analytic continuation from
`heckeEisRawS_gamma_invariant`, and combines it with `heckeEisComp_isHolomorphic` and
`heckeEisComp_slash_isBigO_atImInfty` to prove `heckeEisAdelic_mem_ModularForms`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma isOpen_halfSpace_sdiff_pair (a b : ℂ) :
    IsOpen ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {a, b}) :=
  (isOpen_lt continuous_const Complex.continuous_re).sdiff
    (isClosed_singleton.union isClosed_singleton)

private lemma isPreconnected_halfSpace_sdiff_pair (a b : ℂ) :
    IsPreconnected ({s : ℂ | -(1 / 4 : ℝ) < s.re} \ {a, b}) := by
  let S : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {a, b}
  let R : ℝ := 1 + |a.re| + |b.re|
  let p₀ : ℂ := (R + 1 : ℝ)
  have hR : -(1 / 4 : ℝ) < R := by have := abs_nonneg a.re; have := abs_nonneg b.re; dsimp [R]; linarith
  have hbase_sub : {w : ℂ | R < w.re} ⊆ S := fun w hw ↦ ⟨lt_trans hR hw, fun h ↦ by
    change R < w.re at hw; dsimp only [R] at hw
    rcases h with h | h
    · have := congrArg Complex.re h; linarith [le_abs_self a.re, abs_nonneg b.re]
    · have := congrArg Complex.re h; linarith [le_abs_self b.re, abs_nonneg a.re]⟩
  have hbase_conv : Convex ℝ {w : ℂ | R < w.re} := fun x hx y hy u v hu hv huv ↦ by
    change R < (u • x + v • y : ℂ).re
    change R < x.re at hx; change R < y.re at hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hmin : min x.re y.re ≤ u * x.re + v * y.re := by
      nlinarith [min_le_left x.re y.re, min_le_right x.re y.re]
    linarith [lt_min hx hy]
  have hp₀ : p₀ ∈ {w : ℂ | R < w.re} := by change R < R + 1; linarith
  refine (IsPathConnected.isConnected ⟨p₀, hbase_sub hp₀, fun z hz ↦ ?_⟩).isPreconnected
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_halfSpace_sdiff_pair a b) z hz
  have ht_ex : ∃ t : ℝ, 0 < t ∧ t < ε ∧ z.im + t ≠ a.im ∧ z.im + t ≠ b.im := by
    by_cases h1 : z.im + ε / 4 ≠ a.im ∧ z.im + ε / 4 ≠ b.im
    · exact ⟨ε / 4, by positivity, by linarith, h1.1, h1.2⟩
    · by_cases h2 : z.im + ε / 2 ≠ a.im ∧ z.im + ε / 2 ≠ b.im
      · exact ⟨ε / 2, by positivity, by linarith, h2.1, h2.2⟩
      · refine ⟨3 * ε / 4, by positivity, by linarith, ?_, ?_⟩ <;>
          (rcases not_and_or.mp h1 with h1' | h1' <;> rcases not_and_or.mp h2 with h2' | h2' <;>
            simp only [not_not] at h1' h2' <;> linarith)
  obtain ⟨t, ht0, htε, hta, htb⟩ := ht_ex
  let z₁ : ℂ := z + ((t : ℝ) : ℂ) * Complex.I
  have hj1 : JoinedIn S z z₁ :=
    ((convex_ball z ε).isPathConnected ⟨z, Metric.mem_ball_self hε⟩).joinedIn z (Metric.mem_ball_self hε) z₁
      (by rw [Metric.mem_ball, dist_eq_norm, show z₁ - z = ((t : ℝ) : ℂ) * Complex.I by ring, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]; exact htε) |>.mono hball
  let L : Set ℂ := {w : ℂ | -(1 / 4 : ℝ) < w.re ∧ w.im = z₁.im}
  have hz₁_im : z₁.im = z.im + t := by simp [z₁]
  have hL_sub : L ⊆ S := fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, fun h ↦ by
    rcases h with rfl | rfl <;> [exact hta (by linarith); exact htb (by linarith)]⟩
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

/-- `Γ_P(𝔫₁ 𝔫₂, cl)` invariance of `heckeEisComp` for all `k ≥ 1`. -/
theorem heckeEisComp_gamma_invariant (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F))
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P (𝔫₁ * 𝔫₂) cl) :
    slash k γ (heckeEisComp P k χ₁ χ₂ cl) = heckeEisComp P k χ₁ χ₂ cl := by
  obtain ⟨G, hG_diff, hG_cont, hG_raw, hG_zero⟩ :=
    exists_heckeEis_continuation P hk χ₁ χ₂ hsgn hprim hnotex
  ext z
  let U : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2, 1 - (k : ℂ) / 2}
  have hU_eq : U = {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2} := by simp [U]
  let Φ : ℂ → ℂ := fun s ↦ automorphyFactorSpectral k s γ z * G cl (γ • z) s - G cl z s
  have hΦ_ana : AnalyticOnNhd ℂ Φ U :=
    (hU_eq ▸ ((differentiable_automorphyFactorSpectral k γ z).differentiableOn.mul
      (hG_diff cl (γ • z))).sub (hG_diff cl z)).analyticOnNhd (isOpen_halfSpace_sdiff_pair _ _)
  let s₀ : ℂ := ((max (1 : ℝ) ((3 - (k : ℝ)) / 2) : ℝ) : ℂ)
  have hs₀_re : 0 < s₀.re ∧ 2 < 2 * s₀.re + (k : ℝ) := by
    simp only [s₀, Complex.ofReal_re]
    exact ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      by linarith [le_max_right (1 : ℝ) ((3 - (k : ℝ)) / 2)]⟩
  have hs₀_U : s₀ ∈ U := by
    rw [hU_eq]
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
    have hinv := congrFun (heckeEisRawS_gamma_invariant P hk χ₁ χ₂ hsgn cl hγ (s := s) hs2) z
    simp only [Φ, Pi.zero_apply, hG_raw cl (γ • z) s hs1 hs2, hG_raw cl z s hs1 hs2]
    exact sub_eq_zero.mpr hinv
  have hΦ_U : ∀ s ∈ U, Φ s = 0 := fun s hs ↦
    hΦ_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_halfSpace_sdiff_pair _ _) hs₀_U hΦ_ev hs
  have hΦ_ev0 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), Φ s = 0 := by
    have h1 : {s : ℂ | -(1 / 4 : ℝ) < s.re} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    have h2 : ({1 - (k : ℂ) / 2}ᶜ : Set ℂ) ∈ 𝓝[≠] (0 : ℂ) := by
      by_cases h0 : (1 - (k : ℂ) / 2) = 0
      · simpa [h0] using (self_mem_nhdsWithin : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] 0)
      · exact nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm h0))
    filter_upwards [nhdsWithin_le_nhds h1, h2] with s hs1 hs2
    exact hΦ_U s (hU_eq ▸ ⟨hs1, hs2⟩)
  have hΦ0 : Φ 0 = 0 :=
    tendsto_nhds_unique
      ((((differentiable_automorphyFactorSpectral k γ z).continuous.continuousAt.mul
        (hG_cont cl (γ • z))).sub (hG_cont cl z)).continuousWithinAt.tendsto)
      (tendsto_const_nhds.congr' (hΦ_ev0.mono fun _ hs ↦ hs.symm))
  have h_eq : automorphyFactor k γ z * heckeEisComp P k χ₁ χ₂ cl (γ • z) =
      heckeEisComp P k χ₁ χ₂ cl z := by
    rw [← automorphyFactorSpectral_zero, ← hG_zero cl (γ • z), ← hG_zero cl z]
    exact sub_eq_zero.mp hΦ0
  exact h_eq

/-- Membership of `heckeEisAdelic` in `ModularForms k (K1 (𝔫₁ * 𝔫₂))`. -/
theorem heckeEisAdelic_mem_ModularForms (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    heckeEisAdelic P k χ₁ χ₂ ∈ ModularForms k (K1 (𝔫₁ * 𝔫₂)) :=
  ofComponents_mem_ModularForms P
    (fun c _ hγ ↦ heckeEisComp_gamma_invariant P hk χ₁ χ₂ hsgn hprim hnotex c hγ)
    (fun c ↦ heckeEisComp_isHolomorphic P hk χ₁ χ₂ c)
    (fun c _ hγ ↦ heckeEisComp_slash_isBigO_atImInfty P hk χ₁ χ₂ hsgn hprim hnotex c hγ)

end Lib.HilbertModularForms
