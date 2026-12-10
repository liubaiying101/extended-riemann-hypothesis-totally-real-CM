module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherFourier
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherTorus
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.Henselian.Basic

/-!
# General-`δ` Koecher Cusp Limits (`AugCuspKoecherLimit`)

`tendsto_atImInfty_of_unitInv` & `exists_slash_tendsto_atImInfty_of_rmThetaCongSubgroup`:
for `2 ≤ [F : ℚ]`, every holomorphic `rmThetaCongSubgroup`-invariant function converges along
`atImInfty` at EVERY cusp `δ ∈ GL2Plus F`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Module
  NumberField NumberField.InfinitePlace Submodule TauCeti UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section KoecherCuspLimit

omit [NumberField.IsTotallyReal F] in
theorem neBot_atImInfty : (atImInfty (F := F)).NeBot := by
  rw [atImInfty, Filter.comap_neBot_iff]
  intro t ht
  rw [Filter.mem_pi] at ht
  obtain ⟨I, _, s, hs, hsub⟩ := ht
  choose B hB using fun w : InfinitePlace F ↦ Filter.mem_atTop_sets.mp (hs w)
  let M : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty B)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let z : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I * (M : ℂ), by simp [hM_pos]⟩
  have hz (w : InfinitePlace F) : (z w).im = M := by simp [z, UpperHalfPlane.im]
  refine ⟨z, hsub fun w _ ↦ ?_⟩
  change (z w).im ∈ s w
  rw [hz w]
  exact hB w M (le_trans (Finset.le_sup' B (Finset.mem_univ w)) (le_max_right _ _))

private lemma realLinCombAt_eq_self' (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (z : HilbertHalfSpace F) :
    realLinCombAt I (fun w ↦ (z w).im) (fun w ↦ (z w).im_pos)
      ((basisEmbRealEquiv I).symm fun w ↦ (z w).re) = z := by
  ext w; simp only [realLinCombAt_coe]
  have hre := congr_fun ((basisEmbRealEquiv I).apply_symm_apply fun w ↦ (z w).re) w
  simp only [basisEmbRealEquiv_apply] at hre; rw [hre]; exact Complex.re_add_im (z w)

/-- For `2 ≤ [F : ℚ]`, any holomorphic `I`-periodic function invariant under squares of a
finite-index unit subgroup `U ≤ (𝓞 F)ˣ` converges along `atImInfty` to `fourierCoeff I φ 0`. -/
theorem tendsto_atImInfty_of_unitInv (hF : 2 ≤ Module.finrank ℚ F)
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} (hU : U.index ≠ 0)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    (hunit : ∀ u ∈ U, ∀ z,
      φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) = φ z) :
    Tendsto φ (atImInfty (F := F)) (𝓝 (fourierCoeff I φ 0)) := by
  let D := {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}
  have hsupp : ∀ b : F, fourierCoeff I φ b ≠ 0 → b = 0 ∨ NumberField.IsTotallyPositive b :=
    fun b hb ↦ fourierCoeff_support_totallyPositive_of_unitInv hF hU hhol hper hunit hb
  let y₀ : InfinitePlace F → ℝ := fun _ ↦ 1
  have hy₀ : ∀ w, 0 < y₀ w := fun _ ↦ zero_lt_one
  obtain ⟨t₁, _, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y₀ hy₀).norm.continuousOn
  let C : ℝ := ‖φ (realLinCombAt I y₀ hy₀ t₁)‖
  obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le_of_pos I
  let bound : D → ℝ := fun b ↦ C * Real.exp (-(2 * Real.pi / K) * ∑ j, |(dualEquiv I b j : ℝ)|)
  have hbound_sum : Summable bound :=
    ((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi_pos (by positivity))).mul_left C
  let limFn : D → ℂ := fun b ↦ if b.1 = 0 then fourierCoeff I φ 0 else 0
  have hlim_sum : ∑' b : D, limFn b = fourierCoeff I φ 0 := by
    let b0 : D := ⟨0, Submodule.zero_mem _⟩
    rw [tsum_eq_single b0]
    · simp [limFn, b0]
    · intro b hb; exact ite_eq_right_iff.mpr fun h ↦ (hb (Subtype.ext h)).elim
  have hterm_tend (b : D) : Tendsto (fun z ↦ fourierCoeff I φ b.1 * eF b.1 z)
      (atImInfty (F := F)) (𝓝 (limFn b)) := by
    by_cases hb0 : b.1 = 0
    · simp only [limFn, hb0, ↓reduceIte, eF, map_zero, zero_mul, Finset.sum_const_zero,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      exact tendsto_const_nhds
    · simp only [limFn, hb0, ↓reduceIte]
      by_cases hfc : fourierCoeff I φ b.1 = 0
      · simp only [hfc, zero_mul]; exact tendsto_const_nhds
      · have hbpos : NumberField.IsTotallyPositive b.1 := (hsupp b.1 hfc).resolve_left hb0
        have him (w : InfinitePlace F) : Tendsto (fun z : HilbertHalfSpace F ↦ (z w).im) atImInfty atTop :=
          (Filter.tendsto_pi.mp (Filter.tendsto_comap :
            Tendsto (fun z : HilbertHalfSpace F ↦ fun v ↦ (z v).im) atImInfty (Filter.pi fun _ ↦ atTop))) w
        have hsum_top : Tendsto (fun z : HilbertHalfSpace F ↦ ∑ w, realEmb w b.1 * (z w).im) atImInfty atTop := by
          obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
          have hpos (w) : 0 < realEmb w b.1 := NumberField.isTotallyPositive_iff.mp hbpos w (IsTotallyReal.isReal w)
          refine tendsto_atTop_mono (fun z ↦ ?_) ((him w₀).const_mul_atTop (hpos w₀))
          exact Finset.single_le_sum (fun w _ ↦ mul_nonneg (hpos w).le (z w).im_pos.le) (Finset.mem_univ w₀)
        have hexp0 : Tendsto (fun z : HilbertHalfSpace F ↦
            ‖fourierCoeff I φ b.1‖ * Real.exp (-2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im))
            atImInfty (𝓝 0) := by
          have hneg : Tendsto (fun z : HilbertHalfSpace F ↦ -(2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im))
              atImInfty atBot :=
            tendsto_neg_atTop_atBot.comp (hsum_top.const_mul_atTop (by positivity))
          simpa [neg_mul, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul ‖fourierCoeff I φ b.1‖
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine hexp0.congr fun z ↦ ?_
        rw [norm_mul, ← realLinCombAt_eq_self' I z, norm_eF_realLinCombAt]; simp [realLinCombAt_im]
  have hdom : ∀ᶠ z in atImInfty (F := F), ∀ b : D, ‖fourierCoeff I φ b.1 * eF b.1 z‖ ≤ bound b := by
    rw [Filter.Eventually, atImInfty, Filter.mem_comap]
    refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici (2 : ℝ),
      Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop (2 : ℝ), fun z hz b ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ici, forall_true_left] at hz
    by_cases h0 : fourierCoeff I φ b.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hbpos := hsupp b.1 h0
    have hnn (w) : 0 ≤ realEmb w b.1 :=
      hbpos.elim (fun h ↦ by simp [h]) fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (IsTotallyReal.isReal w)).le
    rw [norm_mul, show ‖eF b.1 z‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im) from by
      rw [← realLinCombAt_eq_self' I z, norm_eF_realLinCombAt]; simp [realLinCombAt_im]]
    refine (mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_exp hhol hper y₀ hy₀ (fun _ ht ↦ ht₁ ht) b.1)
      (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have h1 : ∑ w, realEmb w b.1 ≤ ∑ w, realEmb w b.1 * ((z w).im - y₀ w) :=
      Finset.sum_le_sum fun w _ ↦ le_mul_of_one_le_right (hnn w) (by linarith [hz w, show y₀ w = 1 from rfl])
    have hck : 2 * Real.pi / K * K = 2 * Real.pi := div_mul_cancel₀ _ hK.ne'
    calc 2 * Real.pi * ∑ w, realEmb w b.1 * y₀ w + -2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im
        = -2 * Real.pi * ∑ w, realEmb w b.1 * ((z w).im - y₀ w) := by
            simp only [mul_sub, Finset.sum_sub_distrib]; ring
      _ ≤ -(2 * Real.pi * ∑ w, realEmb w b.1) := by nlinarith [Real.pi_pos]
      _ = -(2 * Real.pi / K * (K * ∑ w, realEmb w b.1)) := by rw [← mul_assoc (2 * Real.pi / K), hck]
      _ ≤ -(2 * Real.pi / K) * ∑ j, |(dualEquiv I b j : ℝ)| := by
            rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left (hKb b hbpos) (by positivity))
  have htsum := tendsto_tsum_of_dominated_convergence hbound_sum hterm_tend hdom
  rw [hlim_sum] at htsum
  exact htsum.congr fun z ↦ (hasSum_fourier_of_support hhol hper hsupp z).tsum_eq

/-- For `2 ≤ [F : ℚ]`, any holomorphic `rmThetaCongSubgroup`-invariant function of weight `k` tends
to a finite complex limit along `atImInfty` at EVERY cusp `δ ∈ GL2Plus F`. -/
theorem exists_slash_tendsto_atImInfty_of_rmThetaCongSubgroup (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) {k : ℤ} {e : F} {n r : ℕ} (cl : NarrowClassGroup F)
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {φ : HilbertHalfSpace F → ℂ}
    (hhol : IsHolomorphic φ)
    (hinv : ∀ γ ∈ rmThetaCongSubgroup (P.t cl) e n r, slash k γ φ = φ)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) :
    ∃ L : ℂ, Tendsto (slash k δ φ) (atImInfty (F := F)) (𝓝 L) := by
  have hδ_inv : δ⁻¹ ∈ GL2Plus F := inv_mem hδ
  let 𝔪 := natIdeal F hM
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagEmb δ)⁻¹ * componentRep P cl
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F h h𝔪0
  let M₀ : (Ideal (𝓞 F))⁰ := ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM0)⟩
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F M₀
  have hslash_g : ∀ g ∈ GL2Plus F, diagEmb g ∈ principalLevel F (Fin 2) M →
      ∀ v : (𝓞 F)ˣ, (g.det : F) = algebraMap (𝓞 F) F v ^ 2 → (v : 𝓞 F) - 1 ∈ 𝔪.1 →
      slash k g (slash k δ φ) = slash k δ φ := fun g hg_pos hg_M v hv_det hv_cong ↦ by
    have hgp : δ * g * δ⁻¹ ∈ GammaPrincipal P 𝔪 cl := by
      refine ⟨mul_mem (mul_mem hδ hg_pos) hδ_inv, h⁻¹ * diagEmb g * h, hconj ⟨diagEmb g, hg_M, rfl⟩, ?_⟩
      change componentRep P cl * (h⁻¹ * diagEmb g * h) * (componentRep P cl)⁻¹ = _; simp [h, map_mul, map_inv, mul_assoc]
    have hdet_conj : ((δ * g * δ⁻¹).det : F) = algebraMap (𝓞 F) F v ^ 2 := by
      have : (δ * g * δ⁻¹).det = g.det := by
        rw [map_mul, map_mul, map_inv, mul_comm δ.det g.det, mul_assoc, mul_inv_cancel, mul_one]
      rw [this, hv_det]
    obtain ⟨_, _, h00s, h01, h10, _, h11s, _⟩ := (mem_GammaPrincipal_iff P 𝔪 cl).mp hgp
    have hM_eq : (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) := by
      dsimp only [𝔪]; rw [natIdeal, FractionalIdeal.coeIdeal_span_singleton, map_natCast]
    have hper : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) =
        (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
      rw [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv, inv_one, mul_one]
    have hper_inv : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ =
        (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹ := by rw [hper, mul_inv, inv_inv]
    have hdiag (x : F) (hxs : x - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F)) :
        ∃ a₀ : 𝓞 F, x = algebraMap (𝓞 F) F v +
          ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) * algebraMap (𝓞 F) F a₀ := by
      have hvF : algebraMap (𝓞 F) F v - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) :=
        (FractionalIdeal.mem_coeIdeal _).mpr ⟨(v : 𝓞 F) - 1, hv_cong, by simp⟩
      have hdiff : x - algebraMap (𝓞 F) F v ∈
          FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) := by
        rw [← hM_eq, show x - algebraMap (𝓞 F) F v = (x - 1) - (algebraMap (𝓞 F) F v - 1) by ring]
        exact ((𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hxs hvF
      obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_spanSingleton _).mp hdiff
      exact ⟨a₀, by rw [Algebra.smul_def] at ha₀; linear_combination -ha₀⟩
    obtain ⟨a₀, ha₀⟩ := hdiag _ h00s; obtain ⟨d₀, hd₀⟩ := hdiag _ h11s
    have hmem : δ * g * δ⁻¹ ∈ rmThetaCongSubgroup (P.t cl) e n r :=
      ⟨v, hdet_conj, ⟨a₀, d₀, ha₀, hd₀⟩, by rwa [hper, hM_eq, mul_comm] at h01, by rwa [hper_inv, hM_eq, mul_comm] at h10⟩
    rw [← slash_mul k hδ hg_pos, show δ * g = (δ * g * δ⁻¹) * δ by group,
      slash_mul k (mul_mem (mul_mem hδ hg_pos) hδ_inv) hδ, hinv _ hmem]
  have hper : IsPeriodic I (slash k δ φ) := fun β hβ z ↦ by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ; obtain ⟨t, htM, rfl⟩ := hβ
    let g : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F t)
    have hg_det : (g.det : F) = 1 := by simp [g, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    have hg_M : diagEmb g ∈ principalLevel F (Fin 2) M := by
      have heq : diagEmb g = Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] t) := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [g, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      exact heq ▸ (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr htM
    have hs := congr_fun (hslash_g g (by rw [mem_GL2Plus_iff, hg_det]; exact NumberField.isTotallyPositive_one)
      hg_M 1 (by simp [hg_det]) (by simp)) z
    rwa [slash_upperRightHom] at hs
  let M' : Ideal (𝓞 F) := M ⊓ 𝔪.1
  have hM'0 : M' ≠ ⊥ := fun h0 ↦ (Ideal.mul_eq_bot.mp (le_bot_iff.mp (h0 ▸ Ideal.mul_le_inf))).elim hM0 h𝔪0
  let qHom : (𝓞 F)ˣ →* (𝓞 F ⧸ M')ˣ := Units.map (Ideal.Quotient.mk M').toMonoidHom
  let U : Subgroup (𝓞 F)ˣ := qHom.ker
  have : Finite (𝓞 F ⧸ M') := Ideal.finiteQuotientOfFreeOfNeBot M' hM'0
  have : U.FiniteIndex := Subgroup.finiteIndex_ker qHom
  have hunit : ∀ u ∈ U, ∀ z,
      slash k δ φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) = slash k δ φ z := fun u hu z ↦ by
    let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)
    let g : GL (Fin 2) F := diagGLF α 1
    have hg_det : (g.det : F) = algebraMap (𝓞 F) F u ^ 2 := by simp [g, diagGLF, TauCeti.det_diagGL, α]
    have hg_pos : g ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, hg_det]
      exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
        rw [map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero (InfinitePlace.embedding_of_isReal hw)).mpr
          ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne_iff.mpr u.ne_zero))
    have hu_subM' : (u : 𝓞 F) - 1 ∈ M' := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      exact Units.ext_iff.mp (MonoidHom.mem_ker.mp hu)
    have hsubM : (u : 𝓞 F) ^ 2 - 1 ∈ M := by
      rw [show (u : 𝓞 F) ^ 2 - 1 = ((u : 𝓞 F) + 1) * ((u : 𝓞 F) - 1) by ring]; exact M.mul_mem_left _ hu_subM'.1
    have had_mem (x : 𝓞 F) : algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F x) ∈ integralAdeles (𝓞 F) F := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; exact (integralAdeles (𝓞 F) F).algebraMap_mem x
    have hg_M : diagEmb g ∈ principalLevel F (Fin 2) M := by
      rw [mem_principalLevel_iff]
      have h_int (i j) : (diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
        fin_cases i <;> fin_cases j <;> dsimp
        · exact (show (diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) by simp [g, diagEmb, diagGLF, α]) ▸ had_mem _
        · simp [g, diagEmb, diagGLF, zero_mem]
        · simp [g, diagEmb, diagGLF, zero_mem]
        · simp [g, diagEmb, diagGLF, one_mem]
      have hg_inv_eq : g⁻¹ = diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1 := by
        refine (eq_inv_of_mul_eq_one_left ?_).symm; apply Units.ext; ext a b
        fin_cases a <;> fin_cases b <;> simp [g, diagGLF, α, Matrix.mul_apply, Fin.sum_univ_two, inv_pow]
      have h_inv (i j) : ((diagEmb g)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).val i j ∈ integralAdeles (𝓞 F) F := by
        rw [← map_inv, hg_inv_eq]; fin_cases i <;> fin_cases j <;> dsimp
        · exact (show ((diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ^ 2)) by
            simp [diagEmb, diagGLF]; rw [← map_pow (algebraMap F 𝔸ᶠ[𝓞 F, F]), inv_pow]) ▸ had_mem _
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, one_mem]
      refine ⟨h_int, h_inv, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> dsimp
      · change (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ : integralAdeles (𝓞 F) F) - 1 ∈ completedIdeal F M
        have h00 : (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ : integralAdeles (𝓞 F) F) - 1 =
            algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((u : 𝓞 F) ^ 2 - 1) := Subtype.ext <| by
          change (diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1 = algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) ^ 2 - 1)
          rw [show (diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) by simp [g, diagEmb, diagGLF, α],
            ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], map_sub, map_one]
        rw [h00]; exact algebraMap_mem_completedIdeal (K := F) hsubM
      · have h01' : (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ : integralAdeles (𝓞 F) F) = 0 :=
          Subtype.ext (by simp [g, diagEmb, diagGLF])
        change (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ : integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h01']
      · have h10' : (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ : integralAdeles (𝓞 F) F) = 0 :=
          Subtype.ext (by simp [g, diagEmb, diagGLF])
        change (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ : integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h10']
      · have h11' : (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ : integralAdeles (𝓞 F) F) = 1 :=
          Subtype.ext (by simp [g, diagEmb, diagGLF])
        change (⟨(diagEmb g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ : integralAdeles (𝓞 F) F) - 1 ∈ _; simp [h11']
    have hs := congr_fun (hslash_g g hg_pos hg_M u hg_det hu_subM'.2) z
    have hnorm1 : |(Algebra.norm ℚ ((g.det : F)) : ℝ)| = 1 := by
      have hsq : Algebra.norm ℤ ((u : 𝓞 F) ^ 2) = 1 := by rw [map_pow]; exact Int.isUnit_sq (u.isUnit.map _)
      have hq : Algebra.norm ℚ (((u : 𝓞 F) : F) ^ 2) = 1 := by
        rw [← map_pow (algebraMap (𝓞 F) F), ← Algebra.coe_norm_int]; exact_mod_cast hsq
      rw [hg_det]; exact_mod_cast (by rw [hq, abs_one] : |Algebra.norm ℚ (algebraMap (𝓞 F) F u ^ 2)| = 1)
    have haf : automorphyFactor k g z = 1 := by
      rw [automorphyFactor, show detNormFactor k g = 1 by rw [detNormFactor, hnorm1]; simp, one_mul]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      have hdiag : toGLReal w g = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, g, diagGLF]
      rw [hdiag]; simp [UpperHalfPlane.denom]
    rwa [slash, haf, one_mul] at hs
  exact ⟨fourierCoeff I (slash k δ φ) 0,
    tendsto_atImInfty_of_unitInv hF Subgroup.FiniteIndex.index_ne_zero (hhol.slash k hδ) hper hunit⟩

end KoecherCuspLimit

end Lib.HilbertModularForms.Silliman.Rationality
