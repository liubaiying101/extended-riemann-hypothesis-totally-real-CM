module

public import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDefs
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisContinuation
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisDiamondSlash
import Lib.HilbertModularForms.Eisenstein.Analytic.HeckeEisModular
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Diamond operator eigenvalue of `heckeEisAdelic` (`ModularFormsChar`)

Transfers `heckeEisRawS_diamond_slash` to `s = 0` via analytic continuation (`exists_heckeEis_continuation`)
to prove `heckeEisAdelic_mem_ModularFormsChar`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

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
private lemma scalarGL_mul_comm (x : (FiniteAdeleRing (𝓞 F) F)ˣ)
    (g : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)) :
    scalarGL x * g = g * scalarGL x := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma rightTranslate_scalarGL_mem {k : ℤ}
    {K : Subgroup (GL (Fin 2) (FiniteAdeleRing (𝓞 F) F))}
    (x : (FiniteAdeleRing (𝓞 F) F)ˣ) {f : AdelicFn F} (hf : f ∈ ModularForms k K) :
    rightTranslate (scalarGL x) f ∈ ModularForms k K := by
  refine ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ ?_,
      mem_invariantSubmodule_iff.mpr fun u hu z g ↦ ?_⟩,
      fun g ↦ hf.1.2 (g * scalarGL x)⟩,
      fun g ↦ hf.2 (g * scalarGL x)⟩
  · simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (g * scalarGL x)
  · change f z (g * u * scalarGL x) = f z (g * scalarGL x)
    rw [mul_assoc, ← scalarGL_mul_comm x u, ← mul_assoc]
    exact mem_invariantSubmodule_iff.mp hf.1.1.2 u hu z (g * scalarGL x)

private lemma heckeEisComp_diamond_slash (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F))
    (cl : NarrowClassGroup F) (𝔞 : idealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)))
    {cl' : NarrowClassGroup F} {γ : GL (Fin 2) F} {u : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)}
    (hγ : γ ∈ GL2Plus F) (hu : u ∈ K1 (𝔫₁ * 𝔫₂))
    (hdecomp : componentRep P cl * scalarGL (primeToIdele (𝔫₁ * 𝔫₂) 𝔞) =
      diagEmb γ * componentRep P cl' * u) :
    slash k γ⁻¹ (heckeEisComp P k χ₁ χ₂ cl') =
      fun z ↦
        (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ) *
          heckeEisComp P k χ₁ χ₂ cl z := by
  obtain ⟨G, hG_diff, hG_cont, hG_raw, hG_zero⟩ :=
    exists_heckeEis_continuation P hk χ₁ χ₂ hsgn hprim hnotex
  let cχ : ℂ := (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ)
  ext z
  let U : Set ℂ := {s : ℂ | -(1 / 4 : ℝ) < s.re} \ {1 - (k : ℂ) / 2}
  let Φ : ℂ → ℂ := fun s ↦ automorphyFactorSpectral k s γ⁻¹ z * G cl' (γ⁻¹ • z) s - cχ * G cl z s
  have hΦ_ana : AnalyticOnNhd ℂ Φ U :=
    (((differentiable_automorphyFactorSpectral k γ⁻¹ z).differentiableOn.mul
      (hG_diff cl' (γ⁻¹ • z))).sub ((hG_diff cl z).const_mul cχ)).analyticOnNhd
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
    have hinv := congrFun
      (heckeEisRawS_diamond_slash P hk χ₁ χ₂ hsgn cl 𝔞 hγ hu hdecomp (s := s) hs2) z
    simp only [Φ, Pi.zero_apply, hG_raw cl' (γ⁻¹ • z) s hs1 hs2, hG_raw cl z s hs1 hs2]
    exact sub_eq_zero.mpr hinv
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
      ((((differentiable_automorphyFactorSpectral k γ⁻¹ z).continuous.continuousAt.mul
        (hG_cont cl' (γ⁻¹ • z))).sub ((hG_cont cl z).const_mul cχ)).continuousWithinAt.tendsto)
      (tendsto_const_nhds.congr' (hΦ_ev0.mono fun _ hs ↦ hs.symm))
  change automorphyFactor k γ⁻¹ z * heckeEisComp P k χ₁ χ₂ cl' (γ⁻¹ • z) =
    cχ * heckeEisComp P k χ₁ χ₂ cl z
  rw [← automorphyFactorSpectral_zero, ← hG_zero cl' (γ⁻¹ • z), ← hG_zero cl z]
  exact sub_eq_zero.mp hΦ0

theorem heckeEisAdelic_mem_ModularFormsChar (P : PolarizationData F) {k : ℤ} (hk : 1 ≤ k)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign k χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂)
    (hnotex : ¬ (Module.finrank ℚ F = 1 ∧ k = 2 ∧
      RayClassCharacter.conductor χ₁ = Modulus.one F ∧
      RayClassCharacter.conductor χ₂ = Modulus.one F)) :
    heckeEisAdelic P k χ₁ χ₂ ∈
      ModularFormsChar k (𝔫₁ * 𝔫₂) (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂) := by
  have hf : heckeEisAdelic P k χ₁ χ₂ ∈ ModularForms k (K1 (𝔫₁ * 𝔫₂)) :=
    heckeEisAdelic_mem_ModularForms P hk χ₁ χ₂ hsgn hprim hnotex
  have hcomp : ∀ c, component P c (heckeEisAdelic P k χ₁ χ₂) = heckeEisComp P k χ₁ χ₂ c :=
    fun c ↦ component_ofComponents P
      (fun c' _ hγ' ↦ heckeEisComp_gamma_invariant P hk χ₁ χ₂ hsgn hprim hnotex c' hγ') c
  refine ⟨hf, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  let cχ : ℂ := (inducedProdChar 𝔫₁ 𝔫₂ χ₁ χ₂ (rayClassMk (narrowRayModulus (𝔫₁ * 𝔫₂)) 𝔞) : ℂ)
  refine component_injective P k (𝔫₁ * 𝔫₂)
    (rightTranslate_scalarGL_mem (primeToIdele (𝔫₁ * 𝔫₂) 𝔞) hf)
    ((ModularForms k (K1 (𝔫₁ * 𝔫₂))).smul_mem cχ hf) ?_
  funext cl; ext z
  let g := componentRep P cl * scalarGL (primeToIdele (𝔫₁ * 𝔫₂) 𝔞)
  obtain ⟨hγ, hu, hg⟩ := componentDecomp_spec P (𝔫₁ * 𝔫₂) g
  change heckeEisAdelic P k χ₁ χ₂ z g = cχ * component P cl (heckeEisAdelic P k χ₁ χ₂) z
  rw [apply_eq_slash_inv_component P hf hγ hu hg z, hcomp (componentDecomp P (𝔫₁ * 𝔫₂) g).1,
    hcomp cl, heckeEisComp_diamond_slash P hk χ₁ χ₂ hsgn hprim hnotex cl 𝔞 hγ hu hg]

end Lib.HilbertModularForms
