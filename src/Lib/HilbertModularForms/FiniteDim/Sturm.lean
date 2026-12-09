module

public import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.FiniteDim.FourierTail
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Finite Siegel cover and Sturm-type vanishing bound for `M_k(K₁(𝔫))`

This file assembles the geometry-of-numbers lemmas from `SiegelGeometry` into the finite Siegel
cover `exists_finite_siegel_cover`, constructs a congruence period ideal `cuspPeriodIdeal 𝔫 h` at
every cusp representative `h ∈ GL₂(𝔸ᶠ)`, deduces global boundedness of `weightedNorm`, proves
vanishing of negative-weight forms (`eq_zero_of_weight_neg`), and establishes the Sturm-type
vanishing theorem `exists_vanishing_trace_bound`:

There exist a finite set `H ⊆ GL₂(𝔸ᶠ)` and a trace cutoff `B ≥ 0` such that any `f ∈ M_k(K₁(𝔫))`
whose Fourier coefficients at every `h ∈ H` vanish for all `b ∈ (cuspPeriodIdeal 𝔫 h)^∨` with
`b = 0 ∨ b ≫ 0` and `Tr(b) ≤ B` must be identically zero.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- A chosen nonzero integral ideal `M` (viewed as a unit fractional ideal) satisfying
`h⁻¹ K(M) h ≤ K₁(𝔫)`, providing a horizontal period lattice for the slice `z ↦ f(z, h)`. -/
def cuspPeriodIdeal (𝔫 : (Ideal (𝓞 F))⁰) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  FractionalIdeal.mk0 F <| Classical.epsilon fun M : (Ideal (𝓞 F))⁰ ↦
    (principalLevel F (Fin 2) M.1).map (MulAut.conj h⁻¹).toMonoidHom ≤ K1 𝔫

theorem cuspPeriodIdeal_spec (𝔫 : (Ideal (𝓞 F))⁰) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ∃ M : (Ideal (𝓞 F))⁰,
      cuspPeriodIdeal 𝔫 h = FractionalIdeal.mk0 F M ∧
      (principalLevel F (Fin 2) M.1).map (MulAut.conj h⁻¹).toMonoidHom ≤ K1 𝔫 := by
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have hex : ∃ M : (Ideal (𝓞 F))⁰,
      (principalLevel F (Fin 2) M.1).map (MulAut.conj h⁻¹).toMonoidHom ≤ K1 𝔫 := by
    obtain ⟨M, hM0, hle⟩ := exists_map_conj_principalLevel_le F h h𝔫
    refine ⟨⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM0)⟩,
      hle.trans (principalLevel_le_level1 F 𝔫.1)⟩
  exact ⟨_, rfl, Classical.epsilon_spec hex⟩

section TotallyReal

variable [NumberField.IsTotallyReal F]

/-- Every modular form `f ∈ M_k(K₁(𝔫))` has `z ↦ f(z, h)` periodic under `cuspPeriodIdeal 𝔫 h`. -/
theorem isPeriodic_at_cusp {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms k (K1 𝔫)) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    IsPeriodic (cuspPeriodIdeal 𝔫 h) (fun z ↦ f z h) := by
  obtain ⟨M, hM_eq, hM_conj⟩ := cuspPeriodIdeal_spec 𝔫 h
  have hM0 : M.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M.2
  intro β hβ z
  rw [hM_eq, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ
  obtain ⟨r, hrM, rfl⟩ := hβ
  let γ : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F r)
  have hγ_pos : γ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]
    have hdet : (γ.det : F) = 1 := by
      simp [γ, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    rw [hdet]
    exact NumberField.isTotallyPositive_one
  have hγ_mem : diagEmb γ ∈ principalLevel F (Fin 2) M.1 := by
    have heq : diagEmb γ = Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] r) := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [γ, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
    rw [heq]
    exact (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr hrM
  have hu : h⁻¹ * diagEmb γ * h ∈ K1 𝔫 := hM_conj ⟨diagEmb γ, hγ_mem, rfl⟩
  have hmul : diagEmb γ * h = h * (h⁻¹ * diagEmb γ * h) := by group
  have haut := congr_fun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ_pos h) z
  rw [slash_upperRightHom] at haut
  have hinv := mem_invariantSubmodule_iff.mp hf.1.1.2 _ hu (addReal (algebraMap (𝓞 F) F r) z) h
  rw [hmul, hinv] at haut
  exact haut

/-- **Finite Siegel cover of `ℍ^F × GL₂(𝔸ᶠ)` modulo `GL₂⁺(F)` and `K₁(𝔫)`.**
There exist `y₀ > 0` and a finite set `H ⊆ GL₂(𝔸ᶠ)` such that every `(z, g)` transforms under some
`γ ∈ GL₂⁺(F)` into `diagEmb γ * g ∈ h · K₁(𝔫)` for some `h ∈ H` with `Im((γ • z)_w) ≥ y₀` for all
infinite places `w`. -/
theorem exists_finite_siegel_cover (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ (y₀ : ℝ) (H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])), 0 < y₀ ∧
      ∀ (z : HilbertHalfSpace F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
        ∃ γ ∈ GL2Plus F, ∃ h ∈ H, ∃ u ∈ K1 𝔫,
          diagEmb γ * g = h * u ∧ ∀ w : InfinitePlace F, y₀ ≤ ((γ • z) w).im := by
  classical
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite (NarrowClassGroup F)
  obtain ⟨C, hC, hmink⟩ := exists_minkowski_denom_bound F
  obtain ⟨c_dir, hc_dir, hbal⟩ := exists_totallyPositiveUnit_balance F
  choose M _ hM_conj using fun cl : NarrowClassGroup F ↦ cuspPeriodIdeal_spec 𝔫 (componentRep P cl)
  choose U hU using fun cl : NarrowClassGroup F ↦ exists_finset_integralGL_cover (M cl).1
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (M cl).2)
  let H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := Finset.univ.biUnion fun cl₁ : NarrowClassGroup F ↦
    Finset.univ.biUnion fun cl₂ : NarrowClassGroup F ↦ (U cl₁).image fun u₀ ↦
      diagGL (idealIdele (P.t cl₂)) (idealIdele (P.t cl₂))⁻¹ * integralGL F (Fin 2) u₀ * componentRep P cl₁
  let normT : NarrowClassGroup F → ℝ := fun cl ↦ (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ)
  have hnormT_pos : ∀ cl, 0 < normT cl := fun cl ↦ Rat.cast_pos.mpr <| lt_of_le_of_ne
    (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  let N₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty normT
  have hN₀_pos : 0 < N₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun cl _ ↦ hnormT_pos cl
  let d : ℕ := Fintype.card (InfinitePlace F)
  have hpow_pos : 0 < N₀ ^ 2 / C ^ d := div_pos (sq_pos_of_pos hN₀_pos) (pow_pos hC d)
  refine ⟨c_dir * (N₀ ^ 2 / C ^ d) ^ (1 / (d : ℝ)), H, mul_pos hc_dir (Real.rpow_pos_of_pos hpow_pos _), fun z g ↦ ?_⟩
  obtain ⟨cl₁, γ₁, hγ₁, u₁, hu₁, hg⟩ := (exists_eq_mul_componentRep_mul P 𝔫 g).exists
  let z₁ : HilbertHalfSpace F := γ₁⁻¹ • z
  obtain ⟨c, d₀, hcd, hcd_bd⟩ := hmink z₁
  obtain ⟨cl₂, γ_sl, u_int, hγ_sl_det, ⟨α, hα_pos, hα_norm, h10, h11⟩, hdiag_sl⟩ :=
    exists_sl2_completion_of_int_pair P hcd
  have hγ_sl_pos : γ_sl ∈ GL2Plus F := by rw [mem_GL2Plus_iff, hγ_sl_det]; exact NumberField.isTotallyPositive_one
  let y : InfinitePlace F → ℝ := fun w ↦ ((γ_sl • z₁) w).im
  have hy_pos : ∀ w, 0 < y w := fun w ↦ ((γ_sl • z₁) w).im_pos
  have hy_lb : ∀ w, (realEmb w α) ^ 2 / C ≤ y w := fun w ↦ by
    have hαw_pos : 0 < realEmb w α := NumberField.isTotallyPositive_iff.mp hα_pos w (IsTotallyReal.isReal w)
    have hdenom : UpperHalfPlane.denom (toGLReal w γ_sl) (z₁ w) =
        ((realEmb w α)⁻¹ : ℂ) * ((realEmb w (c : F) : ℂ) * (z₁ w : ℂ) + (realEmb w (d₀ : F) : ℂ)) := by
      simp [UpperHalfPlane.denom, toGLReal, h10, h11, mul_add, mul_assoc]
    have hnsq_pos : 0 < Complex.normSq ((realEmb w (c : F) : ℂ) * (z₁ w : ℂ) + (realEmb w (d₀ : F) : ℂ)) := by
      have hpos := UpperHalfPlane.normSq_denom_pos (toGLReal w γ_sl) (z₁ w).im_ne_zero
      rw [hdenom, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal] at hpos
      exact pos_of_mul_pos_right hpos (inv_nonneg.mpr (mul_self_nonneg _))
    have him_eq : y w = (realEmb w α) ^ 2 * ((z₁ w).im / Complex.normSq
        ((realEmb w (c : F) : ℂ) * (z₁ w : ℂ) + (realEmb w (d₀ : F) : ℂ))) := by
      dsimp only [y]
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq,
        show ((toGLReal w γ_sl).det : ℝ) = 1 by simp [toGLReal, Matrix.GeneralLinearGroup.map_det, hγ_sl_det],
        abs_one, one_mul, hdenom, Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal, ← sq]
      field_simp [hαw_pos.ne', hnsq_pos.ne']
    have hfrac : 1 / C ≤ (z₁ w).im / Complex.normSq ((realEmb w (c : F) : ℂ) * (z₁ w : ℂ) + (realEmb w (d₀ : F) : ℂ)) := by
      rw [div_le_div_iff₀ hC hnsq_pos, one_mul]; linarith [(div_le_iff₀ (z₁ w).im_pos).mp (hcd_bd w)]
    rw [him_eq, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
  have hprod_lb : N₀ ^ 2 / C ^ d ≤ ∏ w : InfinitePlace F, y w := by
    have h1 : N₀ ≤ (Algebra.norm ℚ α : ℝ) := (Finset.inf'_le normT (Finset.mem_univ cl₂)).trans (Rat.cast_le.mpr hα_norm)
    have h2 : N₀ ^ 2 / C ^ d ≤ (∏ w : InfinitePlace F, realEmb w α) ^ 2 / C ^ d := by
      rw [prod_realEmb_eq_norm]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hN₀_pos.le h1 2) (pow_nonneg hC.le d)
    refine h2.trans ?_
    rw [show (∏ w : InfinitePlace F, realEmb w α) ^ 2 / C ^ d = ∏ w : InfinitePlace F, (realEmb w α) ^ 2 / C by
      simp [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, d]]
    gcongr with w; exact hy_lb w
  obtain ⟨ε, hε, hbal_w⟩ := hbal y hy_pos
  let εF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε; let γ_u : GL (Fin 2) F := diagGLF εF 1
  have hγ_u_pos : γ_u ∈ GL2Plus F := by
    simpa [mem_GL2Plus_iff, γ_u, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two, εF] using
      NumberField.mem_totallyPositiveIntegerUnits.mp hε
  refine ⟨γ_u * γ_sl * γ₁⁻¹, mul_mem (mul_mem hγ_u_pos hγ_sl_pos) (inv_mem hγ₁), ?_⟩
  let ε_int : (integralAdeles (𝓞 F) F)ˣ := Units.map (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)).toMonoidHom ε
  let u_ε : GL (Fin 2) (integralAdeles (𝓞 F) F) := TauCeti.diagGL ![ε_int, 1]
  obtain ⟨u₀, hu₀, hk⟩ := hU cl₁ (u_ε * u_int)
  let k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := integralGL F (Fin 2) (u₀⁻¹ * (u_ε * u_int))
  let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    diagGL (idealIdele (P.t cl₂)) (idealIdele (P.t cl₂))⁻¹ * integralGL F (Fin 2) u₀ * componentRep P cl₁
  let u₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P cl₁)⁻¹ * k * componentRep P cl₁
  refine ⟨h, Finset.mem_biUnion.mpr ⟨cl₁, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨cl₂, Finset.mem_univ _, Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩⟩⟩, u₂ * u₁, mul_mem (hM_conj cl₁ ⟨k, hk, rfl⟩) hu₁, ?_, fun w ↦ ?_⟩
  · have hcomm : diagEmb γ_u * diagGL (idealIdele (P.t cl₂)) (idealIdele (P.t cl₂))⁻¹ =
        diagGL (idealIdele (P.t cl₂)) (idealIdele (P.t cl₂))⁻¹ * integralGL F (Fin 2) u_ε := by
      have halg : algebraMap F 𝔸ᶠ[𝓞 F, F] ((ε : 𝓞 F) : F) = algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (ε : 𝓞 F) :=
        (IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] (ε : 𝓞 F)).symm
      apply Units.ext; apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [diagEmb, γ_u, diagGLF, diagGL, u_ε, εF, ε_int, halg]
      exact mul_comm _ _
    have hsplit : integralGL F (Fin 2) u_ε * integralGL F (Fin 2) u_int = integralGL F (Fin 2) u₀ * k := by
      rw [← map_mul, ← map_mul, mul_inv_cancel_left]
    calc diagEmb (γ_u * γ_sl * γ₁⁻¹) * g
        = diagEmb γ_u * (diagEmb γ_sl * ((diagEmb γ₁)⁻¹ * (diagEmb γ₁ * componentRep P cl₁ * u₁))) := by
          simp only [map_mul, map_inv, hg, mul_assoc]
      _ = (diagEmb γ_u * diagGL (idealIdele (P.t cl₂)) (idealIdele (P.t cl₂))⁻¹) *
            integralGL F (Fin 2) u_int * componentRep P cl₁ * u₁ := by
          rw [hdiag_sl]; simp only [mul_assoc, inv_mul_cancel_left]
      _ = diagGL (idealIdele (P.t cl₂)) (idealIdele (P.t cl₂))⁻¹ *
            (integralGL F (Fin 2) u_ε * integralGL F (Fin 2) u_int) * componentRep P cl₁ * u₁ := by
          rw [hcomm]; simp only [mul_assoc]
      _ = h * (u₂ * u₁) := by rw [hsplit]; simp only [h, u₂, mul_assoc, mul_inv_cancel_left]
  · have him_u : ((γ_u • (γ_sl • z₁)) w).im = realEmb w ((ε : 𝓞 F) : F) * y w := by
      have hε_pos : 0 < realEmb w ((ε : 𝓞 F) : F) := NumberField.isTotallyPositive_iff.mp
        (NumberField.mem_totallyPositiveIntegerUnits.mp hε) w (IsTotallyReal.isReal w)
      have hdiag : toGLReal w γ_u = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom εF, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, γ_u, diagGLF]
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, show ((toGLReal w γ_u).det : ℝ) =
        realEmb w ((ε : 𝓞 F) : F) by rw [hdiag]; simp [εF], show UpperHalfPlane.denom (toGLReal w γ_u)
        ((γ_sl • z₁) w) = 1 by rw [hdiag]; simp [UpperHalfPlane.denom], Complex.normSq_one, div_one, abs_of_pos hε_pos]
    rw [mul_smul, mul_smul, show γ₁⁻¹ • z = z₁ from rfl, him_u]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpow_pos.le hprod_lb (by positivity)) hc_dir.le).trans (hbal_w w)

/-- Global boundedness of `weightedNorm k f` on `ℍ^F × GL₂(𝔸ᶠ)` whenever `k ≤ 0` or the constant
term vanishes at every representative `h ∈ H` of a finite Siegel cover. -/
theorem exists_global_weightedNorm_bound {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {y₀ : ℝ} (hy₀ : 0 < y₀) {H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])}
    (hcov : ∀ (z : HilbertHalfSpace F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      ∃ γ ∈ GL2Plus F, ∃ h ∈ H, ∃ u ∈ K1 𝔫,
        diagEmb γ * g = h * u ∧ ∀ w : InfinitePlace F, y₀ ≤ ((γ • z) w).im)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫))
    (h0 : k ≤ 0 ∨ ∀ h ∈ H, fourierCoeff (cuspPeriodIdeal 𝔫 h) (fun z ↦ f z h) 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z g, weightedNorm k f z g ≤ M := by
  classical
  have hbd : ∀ h : H, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : HilbertHalfSpace F, (∀ w, y₀ ≤ (z w).im) →
      weightedNorm k f z h.1 ≤ M := fun h ↦
    exists_weightedNorm_bound_on_siegel (hf.1.2 h.1) (isPeriodic_at_cusp hf h.1) (hf.2 h.1)
      (h0.imp id fun hzero ↦ hzero h.1 h.2) hy₀
  choose M hM0 hM using hbd
  refine ⟨∑ h : H, M h, Finset.sum_nonneg fun h _ ↦ hM0 h, fun z g ↦ ?_⟩
  obtain ⟨γ, hγ, h, hh, u, hu, hgu, hy⟩ := hcov z g
  have hinv := weightedNorm_smul_eq hf hγ (inv_mem hu) z g
  have hgh : diagEmb γ * g * u⁻¹ = h := by rw [hgu, mul_inv_cancel_right]
  rw [← hinv, hgh]
  exact (hM ⟨h, hh⟩ (γ • z) hy).trans
    (Finset.single_le_sum (f := M) (fun x _ ↦ hM0 x) (Finset.mem_univ (⟨h, hh⟩ : H)))

/-- There are no nonzero Hilbert modular forms of strictly negative parallel weight `k < 0`. -/
theorem eq_zero_of_weight_neg (P : PolarizationData F) {k : ℤ} (hk : k < 0)
    {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    f = 0 := by
  obtain ⟨y₀, _, hy₀, hcov⟩ := exists_finite_siegel_cover P 𝔫
  obtain ⟨M, hM0, hM⟩ := exists_global_weightedNorm_bound hy₀ hcov hf (Or.inl hk.le)
  ext z g
  let I := cuspPeriodIdeal 𝔫 g; let φ : HilbertHalfSpace F → ℂ := fun w ↦ f w g
  have hhol : IsHolomorphic φ := hf.1.2 g; have hper : IsPeriodic I φ := isPeriodic_at_cusp hf g
  have hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ) := hf.2 g
  have hMφ : ∀ w, (∏ v : InfinitePlace F, (w v).im) ^ ((k : ℝ) / 2) * ‖φ w‖ ≤ M := fun w ↦ hM w g
  let d : ℝ := Fintype.card (InfinitePlace F); let p : ℝ := -d * (k : ℝ) / 2
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 < p := by have : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hk; dsimp only [p]; nlinarith
  have hs0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsp : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (n + 1)) ^ p) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
      (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp hs0
  have hzero0 : fourierCoeff I φ 0 = 0 := norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa [p, d, neg_mul] using hsp.const_mul M) (Eventually.of_forall fun n : ℕ ↦
      norm_fourierCoeff_zero_le_of_weightedNorm_le hhol hper hM0 hMφ (s := (1 : ℝ) / (n + 1)) (by positivity))
  have hzerop : ∀ b, NumberField.IsTotallyPositive b → fourierCoeff I φ b = 0 := fun b hb ↦ by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (2 * Real.pi * d * ((1 : ℝ) / (n + 1)))) atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (hs0.const_mul (2 * Real.pi * d))
    exact norm_le_zero_iff.mp <| le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa [p, d, neg_mul] using (hsp.const_mul _).mul hexp) (Eventually.of_forall fun n : ℕ ↦
        norm_fourierCoeff_le_of_weightedNorm_le hhol hper hM0 hMφ hb (s := (1 : ℝ) / (n + 1)) (by positivity))
  have hall : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      fourierCoeff I φ b.1 * eF b.1 z = 0 := fun b ↦ by
    by_cases h0 : fourierCoeff I φ b.1 = 0
    · simp [h0]
    · rcases fourierCoeff_support_totallyPositive_of_isBigO hhol hper hbdd h0 with hb0 | hb
      · rw [hb0] at h0; exact absurd hzero0 h0
      · exact absurd (hzerop b.1 hb) h0
  simpa [φ, hall] using (hasSum_fourier_of_isBigO hhol hper hbdd z).tsum_eq.symm

/-- **Sturm-type vanishing bound for `M_k(K₁(𝔫))`.**
There exist a finite set `H ⊆ GL₂(𝔸ᶠ)` of cusp representatives and a trace cutoff `B ≥ 0` such
that any `f ∈ M_k(K₁(𝔫))` whose Fourier coefficients at every `h ∈ H` vanish for all
`b ∈ (cuspPeriodIdeal 𝔫 h)^∨` with `b = 0 ∨ b ≫ 0` and `Tr(b) ≤ B` must be identically zero. -/
theorem exists_vanishing_trace_bound (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ (H : Finset (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (B : ℝ), 0 ≤ B ∧
      ∀ f ∈ ModularForms k (K1 𝔫),
        (∀ h ∈ H, ∀ b ∈ FractionalIdeal.dual ℤ ℚ
            (cuspPeriodIdeal 𝔫 h : FractionalIdeal (𝓞 F)⁰ F),
          (b = 0 ∨ NumberField.IsTotallyPositive b) →
          ∑ w : InfinitePlace F, realEmb w b ≤ B →
          fourierCoeff (cuspPeriodIdeal 𝔫 h) (fun z ↦ f z h) b = 0) →
        f = 0 := by
  classical
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_finite_siegel_cover P 𝔫
  by_cases hk : k < 0
  · exact ⟨H, 0, le_rfl, fun f hf _ ↦ eq_zero_of_weight_neg P hk hf⟩
  have hk0 : 0 ≤ (k : ℝ) := Int.cast_nonneg_iff.mpr (not_lt.mp hk)
  let d : ℝ := Fintype.card (InfinitePlace F)
  obtain ⟨D, hD, hD_bd⟩ := exists_rpow_mul_exp_bound (by positivity : 0 ≤ d * (k : ℝ) / 2) Real.pi_pos
  let C₀ : ℝ := Real.exp (2 * Real.pi * d) * D
  have hC₀ : 0 < C₀ := mul_pos (Real.exp_pos _) hD; have hc₀ : 0 < Real.pi * y₀ := mul_pos Real.pi_pos hy₀
  choose Bh hBh0 hBh_tail using fun h : H ↦
    exists_trace_bound_tail_le (cuspPeriodIdeal 𝔫 h.1) hc₀ (by positivity : 0 < 1 / (2 * C₀))
  let B : ℝ := ∑ h : H, Bh h
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun h _ ↦ hBh0 h
  refine ⟨H, B, hB0, fun f hf hvan ↦ ?_⟩
  obtain ⟨M, _, hM⟩ := exists_global_weightedNorm_bound hy₀ hcov hf
    (Or.inr fun h hh ↦ hvan h hh 0 (Submodule.zero_mem _) (Or.inl rfl) (by simpa using hB0))
  let S : Set ℝ := Set.range fun p : HilbertHalfSpace F × GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ weightedNorm k f p.1 p.2
  have hS_ne : S.Nonempty := ⟨_, ⟨(fun _ ↦ UpperHalfPlane.I, 1), rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨M, fun _ ⟨p, hp⟩ ↦ hp ▸ hM p.1 p.2⟩
  let M₀ : ℝ := sSup S
  have hM₀_nn : 0 ≤ M₀ :=
    (weightedNorm_nonneg k f (fun _ ↦ UpperHalfPlane.I) 1).trans
      (le_csSup hS_bdd ⟨(fun _ ↦ UpperHalfPlane.I, 1), rfl⟩)
  have hM₀_le : ∀ z g, weightedNorm k f z g ≤ M₀ := fun z g ↦ le_csSup hS_bdd ⟨(z, g), rfl⟩
  have h_half : ∀ z g, weightedNorm k f z g ≤ (1 / 2) * M₀ := fun z g ↦ by
    obtain ⟨γ, hγ, h, hh, u, hu, hgu, hy⟩ := hcov z g
    rw [← weightedNorm_smul_eq hf hγ (inv_mem hu) z g, show diagEmb γ * g * u⁻¹ = h by rw [hgu, mul_inv_cancel_right]]
    set z' := γ • z; let I := cuspPeriodIdeal 𝔫 h; let φ : HilbertHalfSpace F → ℂ := fun w ↦ f w h
    have hhol : IsHolomorphic φ := hf.1.2 h; have hper : IsPeriodic I φ := isPeriodic_at_cusp hf h
    have hbdd : φ =O[atImInfty] fun _ ↦ (1 : ℂ) := hf.2 h
    let P_im : ℝ := (∏ w : InfinitePlace F, (z' w).im) ^ ((k : ℝ) / 2)
    have hP_im_pos : 0 < P_im := Real.rpow_pos_of_pos (prod_im_pos z') _
    let tail : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} → ℝ :=
      fun b ↦ if NumberField.IsTotallyPositive b.1 ∧ Bh ⟨h, hh⟩ < ∑ w : InfinitePlace F, realEmb w b.1
        then Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) else 0
    have htail_sum : Summable tail := Summable.of_nonneg_of_le
      (fun b ↦ by dsimp [tail]; split_ifs <;> positivity)
      (fun b ↦ by dsimp [tail]; split_ifs <;> simp_all [Real.exp_nonneg]) (summable_exp_neg_trace_dual I hc₀)
    have hbd : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
        ‖fourierCoeff I φ b.1 * eF b.1 z'‖ ≤ (M₀ * C₀ / P_im) * tail b := fun b ↦ by
      by_cases hcond : NumberField.IsTotallyPositive b.1 ∧ Bh ⟨h, hh⟩ < ∑ w : InfinitePlace F, realEmb w b.1
      · have hfc := norm_fourierCoeff_le_of_weightedNorm_le hhol hper hM₀_nn (fun w ↦ hM₀_le w h) hcond.1 (s := 1) zero_lt_one
        have heF_norm : ‖eF b.1 z'‖ = Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w b.1 * (z' w).im) := by
          simp only [eF, Complex.norm_exp]; congr 1; simp [Complex.mul_re, Finset.mul_sum]
        let t : InfinitePlace F → ℝ := fun w ↦ realEmb w b.1 * (z' w).im
        have ht_pos : ∀ w, 0 < t w := fun w ↦ mul_pos
          (NumberField.isTotallyPositive_iff.mp hcond.1 w (IsTotallyReal.isReal w)) (z' w).im_pos
        let T : ℝ := ∑ w : InfinitePlace F, t w
        have hT_pos : 0 < T := Finset.sum_pos (fun w _ ↦ ht_pos w) Finset.univ_nonempty
        have hprod_le : (∏ w : InfinitePlace F, realEmb w b.1) ^ ((k : ℝ) / 2) * P_im ≤ T ^ (d * (k : ℝ) / 2) := by
          have h1 : ∏ w : InfinitePlace F, t w ≤ T ^ Fintype.card (InfinitePlace F) := by
            rw [← Finset.card_univ, ← Finset.prod_const (s := Finset.univ) (b := T)]; gcongr
            · exact fun w _ ↦ (ht_pos w).le
            · exact Finset.single_le_sum (fun v _ ↦ (ht_pos v).le) (Finset.mem_univ _)
          have hbn : 0 ≤ ∏ w : InfinitePlace F, realEmb w b.1 := Finset.prod_nonneg fun w _ ↦
            (NumberField.isTotallyPositive_iff.mp hcond.1 w (IsTotallyReal.isReal w)).le
          rw [show (∏ w : InfinitePlace F, realEmb w b.1) ^ ((k : ℝ) / 2) * P_im = (∏ w : InfinitePlace F, t w) ^ ((k : ℝ) / 2) by
            dsimp only [P_im, t]; rw [← Real.mul_rpow hbn (prod_im_pos z').le, ← Finset.prod_mul_distrib]]
          exact (Real.rpow_le_rpow (Finset.prod_nonneg fun w _ ↦ (ht_pos w).le) h1 (by positivity)).trans_eq
            (by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, mul_div_assoc])
        have hexp_le : Real.exp (-Real.pi * T) ≤ Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) :=
          Real.exp_le_exp.mpr <| by
            have : Real.pi * y₀ * ∑ w : InfinitePlace F, realEmb w b.1 ≤ Real.pi * T := by
              rw [mul_assoc, Finset.mul_sum]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ ?_) Real.pi_pos.le
              rw [mul_comm y₀]; exact mul_le_mul_of_nonneg_left (hy w)
                (NumberField.isTotallyPositive_iff.mp hcond.1 w (IsTotallyReal.isReal w)).le
            linarith
        have hmul_le : P_im * ‖fourierCoeff I φ b.1 * eF b.1 z'‖ ≤
            M₀ * C₀ * Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) := by
          rw [norm_mul, heF_norm]
          have hstep1 : P_im * (‖fourierCoeff I φ b.1‖ * Real.exp (-2 * Real.pi * T)) ≤
              M₀ * Real.exp (2 * Real.pi * d) * T ^ (d * (k : ℝ) / 2) *
                (Real.exp (-Real.pi * T) * Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1)) := by
            calc P_im * (‖fourierCoeff I φ b.1‖ * Real.exp (-2 * Real.pi * T))
                ≤ P_im * (M₀ * (∏ w : InfinitePlace F, realEmb w b.1) ^ ((k : ℝ) / 2) *
                    (1 : ℝ) ^ (-d * (k : ℝ) / 2) * Real.exp (2 * Real.pi * d * 1) * Real.exp (-2 * Real.pi * T)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfc (Real.exp_nonneg _)) hP_im_pos.le
              _ = M₀ * Real.exp (2 * Real.pi * d) * ((∏ w : InfinitePlace F, realEmb w b.1) ^ ((k : ℝ) / 2) * P_im) *
                    (Real.exp (-Real.pi * T) * Real.exp (-Real.pi * T)) := by
                  simp only [Real.one_rpow, mul_one, show Real.exp (-2 * Real.pi * T) =
                    Real.exp (-Real.pi * T) * Real.exp (-Real.pi * T) by rw [← Real.exp_add]; ring_nf]; ring
              _ ≤ _ := by gcongr
          calc P_im * (‖fourierCoeff I φ b.1‖ * Real.exp (-2 * Real.pi * T))
              ≤ M₀ * (Real.exp (2 * Real.pi * d) * (T ^ (d * (k : ℝ) / 2) * Real.exp (-Real.pi * T))) *
                  Real.exp (-(Real.pi * y₀) * ∑ w : InfinitePlace F, realEmb w b.1) := hstep1.trans_eq (by ring)
            _ ≤ _ := by dsimp only [C₀]; gcongr; exact hD_bd T hT_pos
        dsimp only [tail]; simp only [hcond]
        rw [div_mul_eq_mul_div, le_div_iff₀ hP_im_pos, mul_comm _ P_im]; exact hmul_le
      · have hfc0 : fourierCoeff I φ b.1 = 0 := by
          by_contra hne
          have hsupp := fourierCoeff_support_totallyPositive_of_isBigO hhol hper hbdd hne
          by_cases hle : ∑ w : InfinitePlace F, realEmb w b.1 ≤ B
          · exact hne (hvan h hh b.1 b.2 hsupp hle)
          · have hBhB : Bh ⟨h, hh⟩ ≤ B := Finset.single_le_sum (fun x _ ↦ hBh0 x) (Finset.mem_univ (⟨h, hh⟩ : H))
            rcases hsupp with h0 | htp
            · exact hle (by simpa [h0] using hB0)
            · exact hcond ⟨htp, hBhB.trans_lt (not_le.mp hle)⟩
        simp only [hfc0, zero_mul, norm_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg hM₀_nn hC₀.le) hP_im_pos.le) (by dsimp [tail]; split_ifs; positivity)
    calc weightedNorm k f z' h = P_im * ‖φ z'‖ := rfl
      _ ≤ P_im * ((M₀ * C₀ / P_im) * ∑' b, tail b) := mul_le_mul_of_nonneg_left
          ((hasSum_fourier_of_isBigO hhol hper hbdd z').norm_le_of_bounded
            (htail_sum.hasSum.mul_left (M₀ * C₀ / P_im)) hbd) hP_im_pos.le
      _ ≤ P_im * ((M₀ * C₀ / P_im) * (1 / (2 * C₀))) := by gcongr; exact hBh_tail ⟨h, hh⟩
      _ = (1 / 2) * M₀ := by field_simp [hP_im_pos.ne', hC₀.ne']
  have hM₀_zero : M₀ = 0 := by linarith [csSup_le hS_ne (by rintro _ ⟨⟨z, g⟩, rfl⟩; exact h_half z g)]
  ext z g; exact (weightedNorm_eq_zero_iff k f z g).mp
    (le_antisymm ((hM₀_le z g).trans_eq hM₀_zero) (weightedNorm_nonneg k f z g))

end TotallyReal

end Lib.HilbertModularForms
