module

public import Lib.HilbertGalois.Rational.BCCoeffDefs
public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
import Lib.HilbertGalois.Rational.RatClassicalAutomorphy
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Character
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Weighted norm bound and Fourier integral of `ratClassical g`

* `exists_bound_ratClassical`: global cusp-form bound `‖ratClassical g τ‖ * (Im τ)^{k/2} ≤ M`
  (via `ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO` with `t = 0`).
* `integral_ratClassical_mul_exp`: horizontal slice Fourier integral
  `∫ x in [0, 1], ratClassical g (x + i y) * e(-n x) = ratCoeff P k g n * exp(-2π n y)`
  (via `qExp_independent_of_P P ratPolarization` + `fourierCoeff_eq_integral_shift`).
* `exists_norm_ratCoeff_le`: polynomial growth bound `‖ratCoeff P k g n‖ ≤ C * n ^ k`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module NumberField
  Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private lemma realEmb_rat_eq (w : InfinitePlace ℚ) : realEmb w = algebraMap ℚ ℝ :=
  RingHom.ext fun r ↦ by simp

private lemma infinitePlace_rat_card : Fintype.card (InfinitePlace ℚ) = 1 := by
  have : Subsingleton (InfinitePlace ℚ) := ⟨fun w₁ w₂ ↦ by
    rw [← InfinitePlace.mk_embedding w₁, ← InfinitePlace.mk_embedding w₂, Subsingleton.elim w₁.embedding w₂.embedding]⟩
  exact Fintype.card_unique

private lemma rat_unit_eq_one_of_pos {u : (𝓞 ℚ)ˣ} (hpos : 0 < (((u : 𝓞 ℚ) : ℚ) : ℝ)) : u = 1 := by
  obtain h1 | h1 := Int.units_eq_one_or (Units.map Rat.ringOfIntegersEquiv.toMonoidHom u)
  · exact Units.ext <| Rat.ringOfIntegersEquiv.injective <| by simpa using congrArg Units.val h1
  · exfalso; have he : ((u : 𝓞 ℚ) : ℚ) = -1 := by
      have := congrArg (fun x : ℤˣ ↦ ((x : ℤ) : ℚ)) h1; simpa using this
    rw [he] at hpos; norm_num at hpos

private lemma rat_cusp_decay_isBigO {k : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {g : AdelicFn ℚ}
    (hg : g ∈ CuspForms (k : ℤ) (K1 𝔫)) (h : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
    (fun τ : UpperHalfPlane ↦ ‖g (fun _ ↦ τ) h‖ * τ.im ^ ((k : ℝ) / 2))
      =O[UpperHalfPlane.atImInfty] fun τ ↦ τ.im ^ (0 : ℝ) := by
  classical
  have hgM : g ∈ ModularForms (k : ℤ) (K1 𝔫) := CuspForms_le_ModularForms (k : ℤ) (K1 𝔫) hg
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  obtain ⟨M, hM0, hMconj⟩ := exists_map_conj_principalLevel_le ℚ h h𝔫0
  have hMK1 := hMconj.trans (principalLevel_le_level1 ℚ 𝔫.1)
  let I : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ :=
    FractionalIdeal.mk0 ℚ ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM0)⟩
  let φ : HilbertHalfSpace ℚ → ℂ := fun z ↦ g z h
  have hhol : IsHolomorphic φ := hgM.1.2 h
  have hbdd : φ =O[Lib.HilbertModularForms.atImInfty] fun _ ↦ (1 : ℂ) := hgM.2 h
  have hunit : ∀ ε ∈ NumberField.totallyPositiveIntegerUnits (K := ℚ),
      ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 ℚ) ℚ).toMonoidHom ε) 1 • z) = φ z := fun ε hε z ↦ by
    have hp := NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hε)
      (Classical.arbitrary (InfinitePlace ℚ)) (NumberField.IsTotallyReal.isReal _)
    change 0 < realEmb (Classical.arbitrary _) ((ε : 𝓞 ℚ) : ℚ) at hp; rw [realEmb_rat_eq] at hp
    have hε1 : ε = 1 := rat_unit_eq_one_of_pos (by simpa using hp)
    have h1 : diagGLF (1 : ℚˣ) 1 = 1 := Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [diagGLF]
    rw [hε1, map_one, h1, one_smul]
  have hper : IsPeriodic I φ := fun β hβ z ↦ by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ; obtain ⟨r, hrM, rfl⟩ := hβ
    let γ : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 ℚ) ℚ r)
    have hγ_pos : γ ∈ GL2Plus ℚ := by
      rw [mem_GL2Plus_iff, show (γ.det : ℚ) = 1 by simp [γ, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]]
      exact NumberField.isTotallyPositive_one
    have hγ_mem : diagEmb γ ∈ principalLevel ℚ (Fin 2) M := by
      have heq : diagEmb γ = Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] r) :=
        Units.ext <| Matrix.ext fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [γ, diagEmb, IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ 𝔸ᶠ[𝓞 ℚ, ℚ]]
      rw [heq]; exact (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr hrM
    have haut := congr_fun (mem_automorphicSubmodule_iff.mp hgM.1.1.1 γ hγ_pos h) z
    rw [slash_upperRightHom] at haut
    have hu : h⁻¹ * diagEmb γ * h ∈ K1 𝔫 := hMK1 ⟨diagEmb γ, hγ_mem, rfl⟩
    have hinv := mem_invariantSubmodule_iff.mp hgM.1.1.2 _ hu (addReal (algebraMap (𝓞 ℚ) ℚ r) z) h
    rw [show h * (h⁻¹ * diagEmb γ * h) = diagEmb γ * h by group] at hinv; exact hinv.symm.trans haut
  have hfc0 : fourierCoeff I φ 0 = 0 := (tendsto_atImInfty_iff_fourierCoeff_zero hhol hper hbdd hunit).mp (hg.2 h)
  obtain ⟨xM, hxM_mem, hxM_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM0
  let m : ℕ := (Rat.ringOfIntegersEquiv xM).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr (by simpa using hxM_ne)
  have hm_mem_M : (m : 𝓞 ℚ) ∈ M := by
    rcases Int.natAbs_eq (Rat.ringOfIntegersEquiv xM) with hpos | hneg
    · exact (Rat.ringOfIntegersEquiv.injective (by rw [map_natCast]; exact hpos.symm) : (m : 𝓞 ℚ) = xM) ▸ hxM_mem
    · exact (Rat.ringOfIntegersEquiv.injective (by rw [map_neg, map_natCast, hneg, neg_neg]) :
        (m : 𝓞 ℚ) = -xM) ▸ M.neg_mem hxM_mem
  have hmI : (m : ℚ) ∈ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]; exact ⟨(m : 𝓞 ℚ), hm_mem_M, by simp⟩
  obtain ⟨t₁, -, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).norm.continuousOn
  let C₁ : ℝ := ‖φ (realLinCombAt I (fun _ ↦ 1) (fun _ ↦ zero_lt_one) t₁)‖
  have hC₁ : 0 ≤ C₁ := norm_nonneg _
  have hcoeff_bd (b : ℚ) : ‖fourierCoeff I φ b‖ ≤ C₁ * Real.exp (2 * Real.pi * (b : ℝ)) := by
    have hle := norm_fourierCoeff_le_exp hhol hper (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (C := C₁) (fun _ ht ↦ ht₁ ht) b
    rwa [show ∑ w : InfinitePlace ℚ, realEmb w b * 1 = (b : ℝ) by
      simp_rw [mul_one, realEmb_rat_eq, eq_ratCast, Finset.sum_const, Finset.card_univ, infinitePlace_rat_card, one_nsmul]] at hle
  let D := {x : ℚ // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)}
  let idx (b : D) : ℤ := Classical.choose ((FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)).mp b.2 (m : ℚ) hmI)
  have hidx (b : D) : ((idx b : ℤ) : ℚ) = b.1 * (m : ℚ) := by
    simpa [idx, Algebra.traceForm_apply] using Classical.choose_spec
      ((FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)).mp b.2 (m : ℚ) hmI)
  have hidx_inj : Function.Injective idx := fun b₁ b₂ h12 ↦ Subtype.ext <|
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne') (by rw [← hidx b₁, ← hidx b₂, h12])
  let c₀ : ℝ := 2 * Real.pi / (m : ℝ); have hc₀ : 0 < c₀ := by positivity
  have hgeom : Summable (fun n : ℕ ↦ Real.exp (-c₀ * (n : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-c₀)).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc₀))).congr
      fun n ↦ by simp [← Real.exp_natCast_mul, mul_comm]
  have hS_sum : Summable (fun b : D ↦ if 0 < idx b then Real.exp (-c₀ * (idx b : ℝ)) else 0) :=
    ((summable_int_iff_summable_nat_and_neg (f := fun z : ℤ ↦ if 0 < z then Real.exp (-c₀ * (z : ℝ)) else 0)).mpr
      ⟨hgeom.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by split_ifs <;> simp [(Real.exp_pos _).le]),
       (summable_zero (α := ℝ)).congr fun n ↦ by simp; omega⟩).comp_injective hidx_inj
  let S₀ : ℝ := ∑' b : D, if 0 < idx b then Real.exp (-c₀ * (idx b : ℝ)) else 0
  have hS₀_nn : 0 ≤ S₀ := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have h_decay : ∀ τ : UpperHalfPlane, 2 ≤ τ.im → ‖φ (fun _ ↦ τ)‖ ≤ C₁ * S₀ * Real.exp (-c₀ * (τ.im - 2)) := fun τ hτ ↦ by
    have hsum := hasSum_fourier hhol hper hbdd hunit (fun _ ↦ τ)
    have heF_norm (b : ℚ) : ‖eF b (fun _ ↦ τ)‖ = Real.exp (-2 * Real.pi * (b : ℝ) * τ.im) := by
      simp only [eF, Complex.norm_exp]; congr 1; simp [Complex.mul_re, realEmb_rat_eq]; ring
    refine (hsum.norm_le_of_bounded (hS_sum.hasSum.mul_left (C₁ * Real.exp (-c₀ * (τ.im - 2)))) fun b ↦ ?_).trans_eq (by ring)
    by_cases h0 : fourierCoeff I φ b.1 = 0
    · simp only [h0, zero_mul, norm_zero]; split_ifs <;> positivity
    have hbpos := (fourierCoeff_support_totallyPositive hhol hper hbdd hunit h0).resolve_left fun hb0 ↦ h0 (hb0 ▸ hfc0)
    have hb_pos_R : (0 : ℝ) < (b.1 : ℝ) := by
      have := NumberField.isTotallyPositive_iff.mp hbpos (Classical.arbitrary _) (NumberField.IsTotallyReal.isReal _)
      change 0 < realEmb (Classical.arbitrary _) b.1 at this; rwa [realEmb_rat_eq, eq_ratCast] at this
    have hb_eq : (b.1 : ℝ) = (idx b : ℝ) / (m : ℝ) := by
      have h1 : ((idx b : ℤ) : ℝ) = (b.1 : ℝ) * (m : ℝ) := by exact_mod_cast hidx b
      field_simp [show (m : ℝ) ≠ 0 by positivity]; linarith
    have hidx_pos : 0 < idx b := by
      have : (0 : ℝ) < (idx b : ℝ) := by rw [hb_eq] at hb_pos_R; exact (div_pos_iff_of_pos_right (by positivity)).mp hb_pos_R
      exact_mod_cast this
    simp only [hidx_pos, ↓reduceIte, norm_mul, heF_norm]
    refine (mul_le_mul_of_nonneg_right (hcoeff_bd b.1) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc C₁, ← Real.exp_add, mul_assoc C₁, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC₁
    have hidx_ge_one : (1 : ℝ) ≤ (idx b : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hidx_pos
    rw [show 2 * Real.pi * (b.1 : ℝ) + -2 * Real.pi * (b.1 : ℝ) * τ.im = -(c₀ * (idx b : ℝ)) * (τ.im - 1) by
      rw [hb_eq]; dsimp [c₀]; ring, show -c₀ * (τ.im - 2) + -c₀ * (idx b : ℝ) = -c₀ * ((τ.im - 2) + (idx b : ℝ)) by ring]
    nlinarith [mul_nonneg hc₀.le (sub_nonneg.mpr hτ)]
  have htend : Filter.Tendsto (fun y : ℝ ↦ (C₁ * S₀ * Real.exp (2 * c₀)) * (y ^ k * Real.exp (-c₀ * y))) Filter.atTop (nhds 0) := by
    have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (Filter.tendsto_id.const_mul_atTop hc₀)
    have hdiv := h0.div_const (c₀ ^ k); rw [zero_div] at hdiv
    exact (by simpa using (hdiv.congr fun y ↦ by dsimp only [Function.comp_def, id_eq]; rw [mul_pow, mul_assoc (c₀ ^ k),
      mul_div_cancel_left₀ _ (pow_ne_zero k hc₀.ne'), ← neg_mul]).const_mul (C₁ * S₀ * Real.exp (2 * c₀)))
  rw [Asymptotics.isBigO_iff]; obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (htend.eventually_lt_const zero_lt_one)
  refine ⟨1, Filter.eventually_comap.mpr ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max 2 Y₀)] with y hy τ hτy; subst hτy
  have hτ2 : 2 ≤ τ.im := (le_max_left 2 Y₀).trans hy
  have hpow_le : τ.im ^ ((k : ℝ) / 2) ≤ τ.im ^ k := by
    rw [← Real.rpow_natCast τ.im k]; exact Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hτ2) (by linarith)
  have hexp : Real.exp (-c₀ * (τ.im - 2)) = Real.exp (2 * c₀) * Real.exp (-c₀ * τ.im) := by rw [← Real.exp_add]; congr 1; ring
  have hle1 : ‖φ (fun _ ↦ τ)‖ * τ.im ^ ((k : ℝ) / 2) ≤ (C₁ * S₀ * Real.exp (2 * c₀)) * (τ.im ^ k * Real.exp (-c₀ * τ.im)) :=
    (mul_le_mul (h_decay τ hτ2) hpow_le (Real.rpow_nonneg τ.im_pos.le _)
      (mul_nonneg (mul_nonneg hC₁ hS₀_nn) (Real.exp_pos _).le)).trans_eq (by rw [hexp]; ring)
  have hnn : 0 ≤ ‖φ (fun _ ↦ τ)‖ * τ.im ^ ((k : ℝ) / 2) := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg τ.im_pos.le _)
  simpa [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg τ.im_pos.le _)] using hle1.trans (hY₀ τ.im ((le_max_right 2 Y₀).trans hy)).le

private lemma sl_im_rpow (γ : SL(2, ℤ)) (τ : UpperHalfPlane) (k : ℕ) :
    (γ • τ).im ^ ((k : ℝ) / 2) = τ.im ^ ((k : ℝ) / 2) / ‖UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ‖ ^ k := by
  have him0 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
  have hdet : ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) = 1 := by simp [Matrix.SpecialLinearGroup.mapGL]
  have him : (γ • τ).im = τ.im / ‖UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ‖ ^ 2 := by
    rw [MulAction.compHom_smul_def, him0, hdet, abs_one, one_mul, Complex.normSq_eq_norm_sq]
  rw [him, Real.div_rpow τ.im_pos.le (sq_nonneg _), ← Real.rpow_natCast ‖UpperHalfPlane.denom _ τ‖ 2,
    ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]

/-- Global weighted-norm bound `‖ratClassical g τ‖ * (Im τ)^{k / 2} ≤ M` for `g ∈ S_k(𝔫, ψ)`. -/
theorem exists_bound_ratClassical {k : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : UpperHalfPlane,
      ‖ratClassical g τ‖ * τ.im ^ ((k : ℝ) / 2) ≤ M := by
  let N : ℕ := Ideal.absNorm 𝔫.1
  have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  have : NeZero N := ⟨Ideal.absNorm_eq_zero_iff.not.mpr h𝔫0⟩
  have hgM : g ∈ ModularForms (k : ℤ) (K1 𝔫) := ModularFormsChar_le (k : ℤ) 𝔫 ψ hg.1
  let F : UpperHalfPlane → ℝ := fun τ ↦ ‖ratClassical g τ‖ * τ.im ^ ((k : ℝ) / 2)
  have hcont : Continuous F :=
    (continuous_ratClassical hgM).norm.mul (UpperHalfPlane.continuous_im.rpow_const fun τ ↦ Or.inl τ.im_ne_zero)
  have hinv : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ, F (γ • τ) = F τ := fun γ hγ τ ↦ by
    let z : ℂ := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    have hz0 : z ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
    have hz_eq : z = ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) := by simp [z, UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL]
    have hslash := congrArg norm (ratClassical_slash_gamma0 hg hγ τ)
    simp only [norm_mul, norm_zpow, DirichletCharacter.norm_apply_one_one_of_mem_Gamma0 (ratDirichletChar 𝔫 ψ) hγ, one_mul] at hslash
    have hnorm_g : ‖ratClassical g (γ • τ)‖ = ‖z‖ ^ k * ‖ratClassical g τ‖ := by
      rw [← hz_eq, zpow_neg, zpow_natCast, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero k (norm_ne_zero_iff.mpr hz0))] at hslash
      simpa [mul_comm] using hslash
    change ‖ratClassical g (γ • τ)‖ * (γ • τ).im ^ ((k : ℝ) / 2) = ‖ratClassical g τ‖ * τ.im ^ ((k : ℝ) / 2)
    rw [hnorm_g, sl_im_rpow γ τ k]; change ‖z‖ ^ k * ‖ratClassical g τ‖ * (τ.im ^ ((k : ℝ) / 2) / ‖z‖ ^ k) = _
    field_simp [norm_ne_zero_iff.mpr hz0]
  have hinfty : ∀ γ : SL(2, ℤ), (fun τ ↦ F (γ • τ)) =O[UpperHalfPlane.atImInfty] fun τ ↦ τ.im ^ (0 : ℝ) := fun γ ↦ by
    let γQ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ γ
    have hγQ_det : (γQ.det : ℚ) = 1 := by simp [γQ, Matrix.SpecialLinearGroup.mapGL]
    have hγQ_pos : γQ ∈ GL2Plus ℚ := mem_GL2Plus_iff.mpr (by rw [hγQ_det]; exact NumberField.isTotallyPositive_one)
    let h : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] := (diagEmb γQ)⁻¹
    refine (rat_cusp_decay_isBigO (CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 ψ hg) h).congr_left fun τ ↦ ?_
    let z : ℂ := UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ
    have hz0 : z ≠ 0 := UpperHalfPlane.denom_ne_zero _ τ
    have haut := congr_fun (mem_automorphicSubmodule_iff.mp hgM.1.1.1 γQ hγQ_pos h) (fun _ ↦ τ)
    have hto (w : InfinitePlace ℚ) : toGLReal w γQ = Matrix.SpecialLinearGroup.mapGL ℝ γ := by
      ext i j; simp [toGLReal, γQ, Matrix.SpecialLinearGroup.mapGL, realEmb_rat_eq]
    have hsmul : γQ • (fun _ : InfinitePlace ℚ ↦ τ) = fun _ ↦ γ • τ :=
      funext fun w ↦ by simp [HilbertModularForms.smul_apply, hto, MulAction.compHom_smul_def]
    have hdet_af : detNormFactor (k : ℤ) γQ = 1 := by simp [detNormFactor, hγQ_det]
    have hden_af : (∏ w : InfinitePlace ℚ, (UpperHalfPlane.denom (toGLReal w γQ) τ) ^ (-(k : ℤ))) = z ^ (-(k : ℤ)) := by
      simp_rw [hto, Finset.prod_const, Finset.card_univ, infinitePlace_rat_card, pow_one]; rfl
    have hslash_norm : ‖g (fun _ ↦ τ) h‖ = ‖z‖ ^ (-(k : ℤ)) * ‖ratClassical g (γ • τ)‖ := by
      rw [slash, automorphyFactor, hdet_af, hden_af, one_mul, mul_inv_cancel (diagEmb γQ), hsmul] at haut
      simpa [ratClassical] using (congrArg norm haut).symm
    symm; change ‖ratClassical g (γ • τ)‖ * (γ • τ).im ^ ((k : ℝ) / 2) = ‖g (fun _ ↦ τ) h‖ * τ.im ^ ((k : ℝ) / 2)
    rw [hslash_norm, zpow_neg, zpow_natCast, sl_im_rpow γ τ k]
    change ‖ratClassical g (γ • τ)‖ * (τ.im ^ ((k : ℝ) / 2) / ‖z‖ ^ k) = _; field_simp [norm_ne_zero_iff.mpr hz0]
  obtain ⟨C, hC⟩ := ModularGroup.exists_bound_of_subgroup_invariant_of_isBigO hcont le_rfl hinfty hinv
  refine ⟨max C 0, le_max_right _ _, fun τ ↦ ?_⟩
  have hFnn : 0 ≤ F τ := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg τ.im_pos.le _)
  exact (by simpa [F, Real.norm_of_nonneg hFnn] using hC τ : F τ ≤ C).trans (le_max_left _ _)

/-- Horizontal Fourier slice of `ratClassical g` recovers `ratCoeff P k g n * exp(-2π n y)`. -/
theorem integral_ratClassical_mul_exp {k : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} (P : PolarizationData ℚ) {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : 0 < y) :
    ∫ x in Set.Icc (0 : ℝ) 1,
        ratClassical g ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) =
      ratCoeff P (k : ℤ) g n * Complex.exp (-2 * Real.pi * (n : ℝ) * y) := by
  have hgM : g ∈ ModularForms (k : ℤ) (K1 𝔫) := ModularFormsChar_le (k : ℤ) 𝔫 ψ hg.1
  have hn0 : n ≠ 0 := by omega
  let 𝔪 : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(n : 𝓞 ℚ)}, mem_nonZeroDivisors_of_ne_zero (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn0)⟩
  have hrat_eq : ratCoeff P (k : ℤ) g n = (qExp ratPolarization (k : ℤ) g).coeff 𝔪 := by
    simp only [ratCoeff, hn0, ↓reduceDIte, qExp_independent_of_P P ratPolarization hgM]; rfl
  set c := posGeneratorClass 𝔪; let I := periodIdeal ratPolarization c; let φ := component ratPolarization c g
  have hnf : normFactor ratPolarization (k : ℤ) c = 1 := by simp [normFactor, ratPolarization]
  have hφ_eq : ∀ τ : UpperHalfPlane, φ (fun _ ↦ τ) = ratClassical g τ := fun τ ↦ by
    have hrep : componentRep ratPolarization c = 1 := Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [componentRep, ratPolarization, diagGL]
    simp [φ, component, hrep, ratClassical]
  have hgen_eq : posGenerator ratPolarization 𝔪 = (n : ℚ) := by
    have hspec := posGenerator_spec ratPolarization 𝔪
    have hsp : FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (posGenerator ratPolarization 𝔪) =
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (n : ℚ) := by
      rw [hspec.2, show (ratPolarization.t c : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 by simp [ratPolarization],
        mul_one, FractionalIdeal.coeIdeal_span_singleton]; simp
    obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp.symm
    have hu' : ((u : 𝓞 ℚ) : ℚ) * (n : ℚ) = posGenerator ratPolarization 𝔪 := by
      simpa [Units.smul_def, Algebra.smul_def] using hu
    have hpos_b : 0 < ((posGenerator ratPolarization 𝔪 : ℚ) : ℝ) := by
      have := NumberField.isTotallyPositive_iff.mp hspec.1 (Classical.arbitrary _) (NumberField.IsTotallyReal.isReal _)
      change 0 < realEmb (Classical.arbitrary _) (posGenerator ratPolarization 𝔪) at this; rwa [realEmb_rat_eq, eq_ratCast] at this
    have hu_pos : 0 < (((u : 𝓞 ℚ) : ℚ) : ℝ) := by
      have hmul : (((u : 𝓞 ℚ) : ℚ) : ℝ) * (n : ℝ) = ((posGenerator ratPolarization 𝔪 : ℚ) : ℝ) := by exact_mod_cast hu'
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      nlinarith
    simpa [rat_unit_eq_one_of_pos hu_pos] using hu'.symm
  have hhol : IsHolomorphic φ := component_isHolomorphic ratPolarization c hgM
  have hper : IsPeriodic I φ := fun β hβ z ↦ by
    have h := component_slash_eq ratPolarization hgM ((unipotentAdd_mem_Gamma_iff ratPolarization 𝔫 c β).mpr hβ)
    change slash (k : ℤ) (Matrix.GeneralLinearGroup.upperRightHom β) φ = _ at h
    exact (slash_upperRightHom (k : ℤ) β φ z).symm.trans (congrFun h z)
  have hdual : (n : ℚ) ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) := by
    rw [dual_periodIdeal, show (ratPolarization.t c : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 by simp [ratPolarization]]
    exact (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr ⟨(n : 𝓞 ℚ), by simp⟩
  have hcoeff_eq : ratCoeff P (k : ℤ) g n =
      ∫ t in unitCube I, φ (realLinCombAt I (fun _ ↦ y) (fun _ ↦ hy) t) *
        (eF (n : ℚ) (realLinCombAt I (fun _ ↦ y) (fun _ ↦ hy) t))⁻¹ := by
    rw [hrat_eq]; change fourierCoeff I φ (posGenerator ratPolarization 𝔪) * normFactor ratPolarization (k : ℤ) c = _
    rw [hnf, mul_one, hgen_eq, fourierCoeff_eq_integral_shift hhol hper hdual (fun _ ↦ y) (fun _ ↦ hy)]
  let ι := Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ)
  have hcard : Fintype.card ι = 1 := by rw [card_chooseBasis_eq_card_infinitePlace I, infinitePlace_rat_card]
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (hcard ▸ zero_lt_one)
  have : Unique ι := ⟨⟨j₀⟩, fun j ↦ (Fintype.card_le_one_iff_subsingleton.mp hcard.le).elim j j₀⟩
  have hI1 : (I : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
    simp only [I, periodIdeal, ratPolarization, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul]
    ext x; rw [FractionalIdeal.mem_dual one_ne_zero, FractionalIdeal.mem_one_iff]; constructor
    · intro hx; obtain ⟨z, hz⟩ := hx 1 ((FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr ⟨1, map_one _⟩)
      exact ⟨(z : 𝓞 ℚ), by simpa [Algebra.traceForm_apply] using hz⟩
    · rintro ⟨a, rfl⟩ b hb; obtain ⟨d, hd⟩ := (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mp hb
      exact ⟨Rat.ringOfIntegersEquiv (a * d), by simp [Algebra.traceForm_apply, Rat.ringOfIntegersEquiv_apply_coe, hd]⟩
  let e₀ : ℚ := basisOfFractionalIdeal ℚ I j₀
  have he₀_pm : e₀ = 1 ∨ e₀ = -1 := by
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mp (by
      rw [← hI1]; exact (mem_span_basisOfFractionalIdeal (K := ℚ) (I := I)).mp (Submodule.subset_span ⟨j₀, rfl⟩))
    obtain ⟨c1, hc1⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      ((mem_span_basisOfFractionalIdeal (K := ℚ) (I := I)).mpr (by rw [hI1]; exact (FractionalIdeal.mem_one_iff (𝓞 ℚ)⁰).mpr ⟨1, map_one _⟩))
    have hprod : (c1 j₀ : ℤ) * Rat.ringOfIntegersEquiv a = 1 := Int.cast_injective (α := ℚ) <| by
      have hc1' : ((c1 j₀ : ℤ) : ℚ) * e₀ = 1 := by
        simpa [Finsupp.sum_fintype, Fintype.sum_unique, e₀, zsmul_eq_mul, Subsingleton.elim default j₀] using hc1
      push_cast; rw [Rat.ringOfIntegersEquiv_apply_coe, ha]; exact hc1'
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod with ⟨_, ha1⟩ | ⟨_, ha1⟩
    · left; dsimp only [e₀]; rw [← ha, ← Rat.ringOfIntegersEquiv_apply_coe, ha1, Int.cast_one]
    · right; dsimp only [e₀]; rw [← ha, ← Rat.ringOfIntegersEquiv_apply_coe, ha1, Int.cast_neg, Int.cast_one]
  let H : ℝ → ℂ := fun x ↦ ratClassical g ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ *
    Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))
  have h1d : (∫ t in unitCube I, φ (realLinCombAt I (fun _ ↦ y) (fun _ ↦ hy) t) *
        (eF (n : ℚ) (realLinCombAt I (fun _ ↦ y) (fun _ ↦ hy) t))⁻¹) =
      Complex.exp (2 * Real.pi * (n : ℝ) * y) * ∫ x in Set.Icc (0 : ℝ) 1, H (x * (e₀ : ℝ)) := by
    have heq : ∀ t : ι → ℝ, φ (realLinCombAt I (fun _ ↦ y) (fun _ ↦ hy) t) *
          (eF (n : ℚ) (realLinCombAt I (fun _ ↦ y) (fun _ ↦ hy) t))⁻¹ = Complex.exp (2 * Real.pi * (n : ℝ) * y) * H (t j₀ * (e₀ : ℝ)) := fun t ↦ by
      have hz_eq : realLinCombAt I (fun _ ↦ y) (fun _ ↦ hy) t =
          fun _ ↦ ⟨((t j₀ * (e₀ : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ := by
        ext w; simp [realLinCombAt, realEmb_rat_eq, eq_ratCast, e₀, Subsingleton.elim default j₀]
      have heF_inv : (eF (n : ℚ) (realLinCombAt I (fun _ ↦ y) (fun _ ↦ hy) t))⁻¹ =
          Complex.exp (2 * Real.pi * (n : ℝ) * y) * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((t j₀ * (e₀ : ℝ) : ℝ) : ℂ)) := by
        rw [hz_eq, eF, ← Complex.exp_neg, ← Complex.exp_add]; congr 1
        have hsum : ∑ w : InfinitePlace ℚ, (realEmb w (n : ℚ) : ℂ) * (((t j₀ * (e₀ : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
            (n : ℂ) * (((t j₀ * (e₀ : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
          simp_rw [realEmb_rat_eq, eq_ratCast, Finset.sum_const, Finset.card_univ, infinitePlace_rat_card, one_nsmul]; push_cast; rfl
        rw [hsum]; linear_combination (-2 * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ)) * Complex.I_mul_I
      rw [heF_inv, hz_eq, hφ_eq]; dsimp only [H]; ring
    simp_rw [heq, MeasureTheory.integral_const_mul]; congr 1; rw [unitCube, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
    simpa [Subsingleton.elim default j₀] using (MeasureTheory.measurePreserving_piUnique
      (fun _ : ι ↦ MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))).integral_comp' (fun x : ℝ ↦ H (x * (e₀ : ℝ)))
  have hHint : ∫ x in Set.Icc (0 : ℝ) 1, H (x * (e₀ : ℝ)) = ∫ x in Set.Icc (0 : ℝ) 1, H x := by
    rcases he₀_pm with h1 | h1
    · simp [h1]
    · have hperH : ∀ x : ℝ, H (x + 1) = H x := fun x ↦ by
        have hτ : (⟨((x + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ : UpperHalfPlane) =
            ((1 : ℤ) : ℝ) +ᵥ ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ := by ext; simp [UpperHalfPlane.coe_vadd]; ring
        have h1g := hτ ▸ ratClassical_add_int hg 1 ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩
        have h1e : Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * ((x + 1 : ℝ) : ℂ)) = Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
          rw [show -2 * Real.pi * Complex.I * (n : ℂ) * ((x + 1 : ℝ) : ℂ) =
              -2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) + ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        dsimp only [H]; rw [h1g, h1e]
      rw [h1, show (fun x : ℝ ↦ H (x * (-1 : ℚ))) = fun x ↦ H (-x) from funext fun x ↦ by simp,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_neg, neg_zero,
        show ∫ x in (-1 : ℝ)..0, H x = ∫ x in (0 : ℝ)..1, H (x - 1) from by simp]
      simp_rw [show ∀ x : ℝ, H (x - 1) = H x from fun x ↦ by simpa [sub_add_cancel] using (hperH (x - 1)).symm]
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hmul_eq : ratCoeff P (k : ℤ) g n * Complex.exp (-2 * Real.pi * (n : ℝ) * y) = ∫ x in Set.Icc (0 : ℝ) 1, H x := by
    rw [hcoeff_eq, h1d, hHint, mul_assoc, mul_comm (∫ x in Set.Icc (0 : ℝ) 1, H x), ← mul_assoc, ← Complex.exp_add,
      show 2 * (Real.pi : ℂ) * (n : ℝ) * y + -2 * (Real.pi : ℂ) * (n : ℝ) * y = 0 by ring, Complex.exp_zero, one_mul]
  simpa [H, mul_assoc] using hmul_eq.symm

/-- Polynomial coefficient bound `‖ratCoeff P k g n‖ ≤ C * n ^ k` for `g ∈ S_k(𝔫, ψ)`. -/
theorem exists_norm_ratCoeff_le {k : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} (P : PolarizationData ℚ) {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖ratCoeff P (k : ℤ) g n‖ ≤ C * (n : ℝ) ^ k := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_ratClassical hg
  refine ⟨(M + 1) * Real.exp (2 * Real.pi), mul_pos (by linarith) (Real.exp_pos _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let y : ℝ := 1 / (n : ℝ); have hy : 0 < y := one_div_pos.mpr hn_pos
  have hint := integral_ratClassical_mul_exp P hg hn hy
  rw [show Complex.exp (-2 * Real.pi * (n : ℝ) * y) = (Real.exp (-2 * Real.pi) : ℂ) from by
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (-2 * Real.pi * (n : ℝ) * (y : ℂ)) = ((-2 * Real.pi : ℝ) : ℂ) by dsimp [y]; push_cast; field_simp [hnC], Complex.ofReal_exp]] at hint
  have hnorm_lhs : ‖∫ x in Set.Icc (0 : ℝ) 1, ratClassical g ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ *
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ ≤ M * (n : ℝ) ^ ((k : ℝ) / 2) := by
    have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖ratClassical g ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ ≤ M * (n : ℝ) ^ ((k : ℝ) / 2) := fun x _ ↦ by
      rw [norm_mul, show ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 by
        rw [show -2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) = ((-2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I], mul_one]
      have hτ := hM ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩
      have him : (⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa using hy⟩ : UpperHalfPlane).im = (n : ℝ)⁻¹ := by simp [y]
      rwa [him, Real.inv_rpow hn_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)] at hτ
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; simp) hbd
    rwa [MeasureTheory.Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, mul_one] at hle
  have h2 : ‖ratCoeff P (k : ℤ) g n‖ * Real.exp (-2 * Real.pi) ≤ M * (n : ℝ) ^ ((k : ℝ) / 2) := by
    rw [show ‖ratCoeff P (k : ℤ) g n‖ * Real.exp (-2 * Real.pi) = ‖ratCoeff P (k : ℤ) g n * (Real.exp (-2 * Real.pi) : ℂ)‖ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le], ← hint]; exact hnorm_lhs
  have h1 : ‖ratCoeff P (k : ℤ) g n‖ ≤ M * Real.exp (2 * Real.pi) * (n : ℝ) ^ ((k : ℝ) / 2) := calc
    ‖ratCoeff P (k : ℤ) g n‖ = (‖ratCoeff P (k : ℤ) g n‖ * Real.exp (-2 * Real.pi)) * Real.exp (2 * Real.pi) := by
      rw [mul_assoc, ← Real.exp_add, show (-2 * Real.pi + 2 * Real.pi : ℝ) = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ (M * (n : ℝ) ^ ((k : ℝ) / 2)) * Real.exp (2 * Real.pi) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = M * Real.exp (2 * Real.pi) * (n : ℝ) ^ ((k : ℝ) / 2) := by ring
  have hpow : (n : ℝ) ^ ((k : ℝ) / 2) ≤ (n : ℝ) ^ k := by
    rw [← Real.rpow_natCast (n : ℝ) k]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  exact h1.trans (by gcongr; linarith)

end Lib.HilbertGalois.Rational
