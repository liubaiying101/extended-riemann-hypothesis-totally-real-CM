module

public import Lib.HilbertModularForms.Analytic.Forms
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherFourier
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherTorus
import Lib.HilbertModularForms.Silliman.Rationality.SiegelSubgroupHelpers
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Nagata

/-!
# Cusp Limit Convergence for Adelic `ModularForms` (`ModularCuspLimit`)

Proves `exists_tendsto_slash_atImInfty_of_modularForms`: for `2 ≤ [F : ℚ]` and any
`f ∈ ModularForms k (K1 𝔫)`, `cl : NarrowClassGroup F`, and `δ ∈ GL2Plus F`, `slash k δ (component P cl f)`
converges to a limit at `atImInfty` (specifically to its `0`-th Fourier coefficient over the conjugated
principal period ideal).
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  MeasureTheory Module NumberField NumberField.InfinitePlace UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Matrix nonZeroDivisors NumberField Topology UpperHalfPlane

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CuspConvergence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem exists_tendsto_slash_atImInfty_of_modularForms (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (cl : NarrowClassGroup F)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) :
    ∃ L : ℂ, Tendsto (slash k δ (component P cl f)) (atImInfty (F := F)) (𝓝 L) := by
  let ψ : HilbertHalfSpace F → ℂ := slash k δ (component P cl f)
  have hδ_inv : δ⁻¹ ∈ GL2Plus F := inv_mem_GL2Plus hδ
  have hhol : IsHolomorphic ψ := (component_isHolomorphic P cl hf).slash k hδ
  have hψ_ad : ∀ z, ψ z = f z (diagEmb δ⁻¹ * componentRep P cl) := fun z ↦ by
    have ha := (apply_eq_slash_inv_component P hf (c := cl) hδ_inv (Subgroup.one_mem _) rfl z).symm
    simpa [ψ, inv_inv, mul_one] using ha
  have hbdd : ψ =O[atImInfty] fun _ ↦ (1 : ℂ) := by
    have hfun : ψ = fun z ↦ f z (diagEmb δ⁻¹ * componentRep P cl) := funext hψ_ad
    rw [hfun]; exact hf.2 _
  let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagEmb δ⁻¹ * componentRep P cl
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F h h𝔫0
  let M₀ : (Ideal (𝓞 F))⁰ :=
    ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM0)⟩
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F M₀
  have hslash_conj : ∀ η ∈ GL2Plus F, diagEmb η ∈ principalLevel F (Fin 2) M →
      slash k η ψ = ψ := fun η hη hη_M ↦ by
    have hmem_K1 : h⁻¹ * diagEmb η * h ∈ K1 𝔫 :=
      principalLevel_le_level1 F 𝔫.1 (hconj ⟨diagEmb η, hη_M, rfl⟩)
    ext z
    have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1 η hη h) z
    have hinv : (fun w ↦ f w (diagEmb η * h)) = ψ := by
      ext w
      rw [show diagEmb η * h = h * (h⁻¹ * diagEmb η * h) by simp [mul_assoc],
        mem_invariantSubmodule_iff.mp hf.1.1.2 _ hmem_K1, hψ_ad]
    rw [hinv] at haut
    exact haut.trans (hψ_ad z).symm
  have hper : IsPeriodic I ψ := fun b hb z ↦ by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hb
    obtain ⟨t, htM, rfl⟩ := hb
    let η := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F t)
    have hη_det : (η.det : F) = 1 := by simp [η, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    have hη_pos : η ∈ GL2Plus F := by rw [mem_GL2Plus_iff, hη_det]; exact NumberField.isTotallyPositive_one
    have hη_M : diagEmb η ∈ principalLevel F (Fin 2) M := by
      have heq : diagEmb η = Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] t) := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [η, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      exact heq ▸ (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr htM
    have hs := congr_fun (hslash_conj η hη_pos hη_M) z
    rwa [slash_upperRightHom] at hs
  let qHom : (𝓞 F)ˣ →* (𝓞 F ⧸ M)ˣ := Units.map (Ideal.Quotient.mk M).toMonoidHom
  let U : Subgroup (𝓞 F)ˣ := qHom.ker
  have _ : Finite (𝓞 F ⧸ M) := Ideal.finiteQuotientOfFreeOfNeBot M hM0
  have _ : U.FiniteIndex := Subgroup.finiteIndex_ker qHom
  have hunit : ∀ u ∈ U, ∀ z,
      ψ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) = ψ z := fun u hu z ↦ by
    let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)
    let η : GL (Fin 2) F := diagGLF α 1
    have hη_det : (η.det : F) = algebraMap (𝓞 F) F u ^ 2 := by simp [η, diagGLF, TauCeti.det_diagGL, α]
    have hη_pos : η ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, hη_det]
      exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
        rw [map_pow]; exact sq_pos_of_ne_zero ((map_ne_zero (InfinitePlace.embedding_of_isReal hw)).mpr
          ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne_iff.mpr u.ne_zero))
    have hu_subM : (u : 𝓞 F) - 1 ∈ M := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
      exact Units.ext_iff.mp (MonoidHom.mem_ker.mp hu)
    have hsubM : (u : 𝓞 F) ^ 2 - 1 ∈ M := by
      rw [show (u : 𝓞 F) ^ 2 - 1 = ((u : 𝓞 F) + 1) * ((u : 𝓞 F) - 1) by ring]
      exact M.mul_mem_left _ hu_subM
    have had_mem (x : 𝓞 F) : algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F x) ∈ integralAdeles (𝓞 F) F := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; exact (integralAdeles (𝓞 F) F).algebraMap_mem x
    have hη_M : diagEmb η ∈ principalLevel F (Fin 2) M := by
      rw [mem_principalLevel_iff]
      have h_int (i j) : (diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
        fin_cases i <;> fin_cases j <;> dsimp
        · exact (show (diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) by
            simp [η, diagEmb, diagGLF, α]) ▸ had_mem ((u : 𝓞 F) ^ 2)
        · simp [η, diagEmb, diagGLF, zero_mem]
        · simp [η, diagEmb, diagGLF, zero_mem]
        · simp [η, diagEmb, diagGLF, one_mem]
      have hη_inv_eq : η⁻¹ = diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1 := by
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;>
          simp [η, diagGLF, α, Matrix.mul_apply, Fin.sum_univ_two, inv_pow]
      have h_inv (i j) : ((diagEmb η)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).val i j ∈ integralAdeles (𝓞 F) F := by
        rw [← map_inv, hη_inv_eq]; fin_cases i <;> fin_cases j <;> dsimp
        · exact (show ((diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ^ 2)) by
            simp [diagEmb, diagGLF]; rw [← map_pow (algebraMap F 𝔸ᶠ[𝓞 F, F]), inv_pow]) ▸ had_mem _
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, one_mem]
      refine ⟨h_int, h_inv, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> dsimp
      · have h00 : (⟨(diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ :
              integralAdeles (𝓞 F) F) - 1 =
            algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((u : 𝓞 F) ^ 2 - 1) := by
          apply Subtype.ext
          change (diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1 =
            algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) ^ 2 - 1)
          rw [show (diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) by
            simp [η, diagEmb, diagGLF, α],
            ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], map_sub, map_one]
        change (⟨(diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ :
          integralAdeles (𝓞 F) F) - 1 ∈ _
        rw [h00]; exact algebraMap_mem_completedIdeal (K := F) hsubM
      · have h01' : (⟨(diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [η, diagEmb, diagGLF])
        change (⟨(diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ :
          integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h01']
      · have h10' : (⟨(diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [η, diagEmb, diagGLF])
        change (⟨(diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ :
          integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h10']
      · have h11' : (⟨(diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ :
            integralAdeles (𝓞 F) F) = 1 := Subtype.ext (by simp [η, diagEmb, diagGLF])
        change (⟨(diagEmb η : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ :
          integralAdeles (𝓞 F) F) - 1 ∈ _; simp [h11']
    have hs := congr_fun (hslash_conj η hη_pos hη_M) z
    have hnorm1 : |(Algebra.norm ℚ ((η.det : F)) : ℝ)| = 1 := by
      have hsq : Algebra.norm ℤ ((u : 𝓞 F) ^ 2) = 1 := by rw [map_pow]; exact Int.isUnit_sq (u.isUnit.map _)
      have hq : Algebra.norm ℚ (((u : 𝓞 F) : F) ^ 2) = 1 := by
        rw [← map_pow (algebraMap (𝓞 F) F), ← Algebra.coe_norm_int]; exact_mod_cast hsq
      rw [hη_det]; exact_mod_cast (by rw [hq, abs_one] : |Algebra.norm ℚ (algebraMap (𝓞 F) F u ^ 2)| = 1)
    have haf : automorphyFactor k η z = 1 := by
      rw [automorphyFactor, show detNormFactor k η = 1 by rw [detNormFactor, hnorm1]; simp, one_mul]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      have hdiag : toGLReal w η = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, η, diagGLF]
      rw [hdiag]; simp [UpperHalfPlane.denom]
    rwa [slash, haf, one_mul] at hs
  have hsupp : ∀ b : F, fourierCoeff I ψ b ≠ 0 → b = 0 ∨ NumberField.IsTotallyPositive b :=
    fun b hb ↦ fourierCoeff_support_totallyPositive_of_unitInv hF Subgroup.FiniteIndex.index_ne_zero
      hhol hper hunit hb
  refine ⟨fourierCoeff I ψ 0, ?_⟩
  obtain ⟨C, M_im, hC0, hMpos, hCM⟩ := exists_atImInfty_bound hbdd
  obtain ⟨K, hK, hKb⟩ := sum_abs_dualEquiv_le_of_pos I
  let c : ℝ := 2 * Real.pi * M_im / K
  have hc : 0 < c := by positivity
  let S₀ : ℝ := C * ∑' n : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ,
    Real.exp (-c * ∑ j, |(n j : ℝ)|)
  have htend : Tendsto (fun Y : ℝ ↦ Real.exp (-(2 * Real.pi / K) * (Y - 2 * M_im)) * S₀) atTop (𝓝 0) := by
    simpa [sub_eq_add_neg] using
      (Real.tendsto_exp_atBot.comp <| Filter.Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (by positivity)) (tendsto_id.atTop_add tendsto_const_nhds)).mul_const S₀
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const hε)
  let Y : ℝ := max (2 * M_im) Y₀
  rw [Filter.Eventually, atImInfty, Filter.mem_comap]
  refine ⟨Set.pi Set.univ fun _ ↦ Set.Ici Y,
    Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop Y, fun z hz ↦ ?_⟩
  have hsum := hasSum_fourier_of_support hhol hper hsupp z
  let b₀ : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    ⟨0, Submodule.zero_mem _⟩
  have hsum_sub : HasSum
      (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
        if b = b₀ then 0 else fourierCoeff I ψ b.1 * eF b.1 z)
      (ψ z - fourierCoeff I ψ 0) := by
    have h0 : fourierCoeff I ψ b₀.1 * eF b₀.1 z = fourierCoeff I ψ 0 := by simp [b₀, eF]
    have hs := hsum.sub (hasSum_ite_eq b₀ (fourierCoeff I ψ 0))
    refine hs.congr_fun fun b ↦ ?_
    by_cases hb : b = b₀
    · simp [hb, h0]
    · simp [hb]
  have hbd (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
      ‖if b = b₀ then 0 else fourierCoeff I ψ b.1 * eF b.1 z‖ ≤
        Real.exp (-(2 * Real.pi / K) * (Y - 2 * M_im)) *
          (C * Real.exp (-c * ∑ j, |(dualEquiv I b j : ℝ)|)) := by
    by_cases hb : b = b₀
    · simp [hb]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hC0 (Real.exp_pos _).le)
    simp only [hb, ↓reduceIte]
    by_cases hf0 : fourierCoeff I ψ b.1 = 0
    · simp [hf0]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hC0 (Real.exp_pos _).le)
    have hb0 : b.1 ≠ 0 := fun h ↦ hb (Subtype.ext h)
    have hbpos := hsupp b.1 hf0
    have hnn (w) : 0 ≤ realEmb w b.1 :=
      hbpos.elim (fun h ↦ by simp [h])
        fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
    have hz0 : dualEquiv I b₀ = 0 := funext fun j ↦ Int.cast_injective (α := ℚ) <| by simp [b₀, dualEquiv_apply]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (fun heq ↦ hb ((dualEquiv I).injective (heq.trans hz0.symm)))
    have h1j : (1 : ℝ) ≤ ∑ j, |(dualEquiv I b j : ℝ)| :=
      (by exact_mod_cast Int.one_le_abs hj₀ : (1 : ℝ) ≤ |(dualEquiv I b j₀ : ℝ)|).trans
        (Finset.single_le_sum (f := fun j ↦ |(dualEquiv I b j : ℝ)|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j₀))
    have heF_eq : ‖eF b.1 z‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im) := by
      simp [eF, Complex.norm_exp, Complex.mul_re, Finset.mul_sum]
    have hnorm_le : ‖fourierCoeff I ψ b.1 * eF b.1 z‖ ≤
        (C * Real.exp (2 * Real.pi * ∑ w, realEmb w b.1 * M_im)) * ‖eF b.1 z‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_fourierCoeff_le_exp hhol hper (fun _ ↦ M_im) (fun _ ↦ hMpos)
          (fun t _ ↦ hCM _ fun w ↦ by simp [realLinCombAt_im]) b.1) (norm_nonneg _)
    have h1 : ‖fourierCoeff I ψ b.1 * eF b.1 z‖ ≤
        C * Real.exp (-(2 * Real.pi * (Y - M_im) / K) * ∑ j, |(dualEquiv I b j : ℝ)|) := by
      refine hnorm_le.trans ?_
      rw [heF_eq, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
      have h_im : (Y - M_im) * ∑ w, realEmb w b.1 ≤ ∑ w, realEmb w b.1 * ((z w).im - M_im) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ by
          have hzw : Y ≤ (z w).im := hz w (Set.mem_univ w)
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (hnn w)
      have hck : 2 * Real.pi * (Y - M_im) / K * K = 2 * Real.pi * (Y - M_im) := div_mul_cancel₀ _ hK.ne'
      calc 2 * Real.pi * ∑ w, realEmb w b.1 * M_im + -2 * Real.pi * ∑ w, realEmb w b.1 * (z w).im
          = -2 * Real.pi * ∑ w, realEmb w b.1 * ((z w).im - M_im) := by
              simp only [mul_sub, Finset.sum_sub_distrib]; ring
        _ ≤ -(2 * Real.pi * ((Y - M_im) * ∑ w, realEmb w b.1)) := by nlinarith [Real.pi_pos]
        _ = -(2 * Real.pi * (Y - M_im) / K * (K * ∑ w, realEmb w b.1)) := by
              rw [← mul_assoc (2 * Real.pi * (Y - M_im) / K), hck]; ring
        _ ≤ -(2 * Real.pi * (Y - M_im) / K) * ∑ j, |(dualEquiv I b j : ℝ)| := by
              have hYM : 0 ≤ Y - M_im := by linarith [le_max_left (2 * M_im) Y₀]
              rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left (hKb b hbpos) (by positivity))
    refine h1.trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
    have hY2M : 0 ≤ Y - 2 * M_im := sub_nonneg.mpr (le_max_left _ _)
    have hdec : (2 * Real.pi / K) * (Y - 2 * M_im) ≤
        (2 * Real.pi * (Y - 2 * M_im) / K) * ∑ j, |(dualEquiv I b j : ℝ)| := by
      have := mul_le_mul_of_nonneg_left h1j (by positivity : 0 ≤ 2 * Real.pi * (Y - 2 * M_im) / K)
      linarith [show (2 * Real.pi * (Y - 2 * M_im) / K) * 1 = (2 * Real.pi / K) * (Y - 2 * M_im) by ring]
    linarith [show -(2 * Real.pi * (Y - M_im) / K * ∑ j, |(dualEquiv I b j : ℝ)|) =
      -(2 * Real.pi * (Y - 2 * M_im) / K * ∑ j, |(dualEquiv I b j : ℝ)|) +
        -(c * ∑ j, |(dualEquiv I b j : ℝ)|) by simp only [c]; ring]
  have hsum_bd : HasSum
      (fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
        Real.exp (-(2 * Real.pi / K) * (Y - 2 * M_im)) *
          (C * Real.exp (-c * ∑ j, |(dualEquiv I b j : ℝ)|)))
      (Real.exp (-(2 * Real.pi / K) * (Y - 2 * M_im)) * S₀) := by
    have ht := (dualEquiv I).tsum_eq (fun n ↦ Real.exp (-c * ∑ j, |(n j : ℝ)|))
    dsimp only [S₀]; rw [← ht]
    exact (((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi_pos hc)).hasSum.mul_left C).mul_left _
  exact lt_of_le_of_lt (by simpa [Complex.dist_eq] using hsum_sub.norm_le_of_bounded hsum_bd hbd)
    (hY₀ Y (le_max_right _ _))

end CuspConvergence

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
