module

public import Lib.HilbertModularForms.Newforms.LocalPrincipalSeriesReduction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Weyl-element reduction from `q · 1_{𝔭} - 1_{𝓞_𝔭}` to `1_{𝓞_𝔭}` in `LocalPrincipalSeries`

Proves `inW_ball00_of_f1`: under `μ₁` unramified, `μ₂` continuous, and
`μ₁(ϖ_𝔭) / μ₂(ϖ_𝔭) ≠ q_𝔭⁻¹`, if `q · ballF 0 1 - ballF 0 0 ∈ InW W` then `ballF 0 0 ∈ InW W`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

private lemma inW_add {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)} {f g : New.LocField 𝔭 → ℂ}
    (hf : InW W f) (hg : InW W g) : InW W (f + g) := by
  have h := inW_sum (W := W) (Finset.univ : Finset (Fin 2))
    (![f, g]) (fun i _ ↦ by fin_cases i; exact hf; exact hg)
  convert h using 1; ext x; simp [Fin.sum_univ_two]

private lemma inW_sub {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)} {f g : New.LocField 𝔭 → ℂ}
    (hf : InW W f) (hg : InW W g) : InW W (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]; exact inW_add hf (inW_smul (-1) hg)

private lemma inW_ball_sub_ball_one {𝔭 : HeightOneSpectrum (𝓞 F)}
    {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ} {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W)
    (hf₁ : InW W ((New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 0 1 - ballF 𝔭 0 0))
    (y : New.LocField 𝔭) (hy : Valued.v y ≤ 1) :
    InW W (ballF 𝔭 y 1 - ballF 𝔭 0 1) := by
  have htr : InW W ((New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 y 1 - ballF 𝔭 0 0) := by
    have h1 := inW_trans hW_inv (-y) hf₁
    rw [← ballF_close y 0 0 (by simpa using hy)]
    convert h1 using 1; ext x; simp [ballF, sub_eq_add_neg]
  have hq0 : (New.FinPlace.q 𝔭 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (New.FinPlace.q_ne_zero 𝔭)
  convert inW_smul (New.FinPlace.q 𝔭 : ℂ)⁻¹ (inW_sub htr hf₁) using 1
  ext x; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp [hq0]; ring

private lemma inW_ball1_sub_ballϖ {𝔭 : HeightOneSpectrum (𝓞 F)}
    {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ} {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W)
    (hf₁ : InW W ((New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 0 1 - ballF 𝔭 0 0))
    (m : ℕ) (hm : 1 ≤ m) :
    InW W (ballF 𝔭 1 m - ballF 𝔭 (New.uniformizer 𝔭 : New.LocField 𝔭) m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 := inW_ball_sub_ball_one hW_inv hf₁ 1 (by simp)
    have hϖ := inW_ball_sub_ball_one hW_inv hf₁ _
      (by rw [New.v_uniformizer]; exact WithZero.exp_le_exp.mpr (by decide))
    convert inW_sub h1 hϖ using 1; ext x; simp
  | succ m _ ih =>
    have hsc : InW W ((New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 0 ((m + 1 : ℕ) : ℤ) -
        ballF 𝔭 0 (m : ℤ)) := by
      convert inW_scale hW_inv ((New.uniformizer 𝔭) ^ (-(m : ℤ))) hf₁ using 1
      ext x
      have h1m : Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) ^ (-(m : ℤ)) * x) ≤
          WithZero.exp (-1) ↔ Valued.v x ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
        simpa [sub_neg_eq_add, add_comm] using v_zpow_mul_le_iff 𝔭 (-(m : ℤ)) 1 x
      have hm0 : Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) ^ (-(m : ℤ)) * x) ≤
          WithZero.exp (-0) ↔ Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
        simpa using v_zpow_mul_le_iff 𝔭 (-(m : ℤ)) 0 x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val,
        ballF, sub_zero, neg_zero] at h1m hm0 ⊢
      simp only [h1m, hm0]
    have htr1 : InW W ((New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 1 ((m + 1 : ℕ) : ℤ) -
        ballF 𝔭 1 (m : ℤ)) := by
      convert inW_trans hW_inv (-1) hsc using 1; ext x; simp [ballF, sub_eq_add_neg]
    have htrϖ : InW W ((New.FinPlace.q 𝔭 : ℂ) •
        ballF 𝔭 (New.uniformizer 𝔭 : New.LocField 𝔭) ((m + 1 : ℕ) : ℤ) -
        ballF 𝔭 (New.uniformizer 𝔭 : New.LocField 𝔭) (m : ℤ)) := by
      convert inW_trans hW_inv (-(New.uniformizer 𝔭 : New.LocField 𝔭)) hsc using 1
      ext x; simp [ballF, sub_eq_add_neg]
    have hq0 : (New.FinPlace.q 𝔭 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (New.FinPlace.q_ne_zero 𝔭)
    convert inW_smul (New.FinPlace.q 𝔭 : ℂ)⁻¹ (inW_add (inW_sub htr1 htrϖ) ih) using 1
    ext x; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; field_simp [hq0]; ring

private lemma avgStep_sub (𝔭 : HeightOneSpectrum (𝓞 F)) (k : ℤ)
    (f g : New.LocField 𝔭 → ℂ) : avgStep 𝔭 k (f - g) = avgStep 𝔭 k f - avgStep 𝔭 k g := by
  ext x; simp [avgStep, Finset.sum_sub_distrib]

private lemma avgStep_smul (𝔭 : HeightOneSpectrum (𝓞 F)) (k : ℤ) (c : ℂ)
    (f : New.LocField 𝔭 → ℂ) : avgStep 𝔭 k (c • f) = c • avgStep 𝔭 k f := by
  ext x; simp [avgStep, Finset.mul_sum]

private def avgChain (𝔭 : HeightOneSpectrum (𝓞 F)) :
    ℕ → (New.LocField 𝔭 → ℂ) → (New.LocField 𝔭 → ℂ)
  | 0, f => avgStep 𝔭 0 f
  | n + 1, f => avgChain 𝔭 n (avgStep 𝔭 ((n + 1 : ℕ) : ℤ) f)

private lemma inW_avgChain {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W) (n : ℕ) {f : New.LocField 𝔭 → ℂ}
    (hf : InW W f) : InW W (avgChain 𝔭 n f) := by
  induction n generalizing f with
  | zero => exact inW_avg hW_inv 0 hf
  | succ n ih => exact ih (inW_avg hW_inv ((n + 1 : ℕ) : ℤ) hf)

private lemma avgChain_sub (𝔭 : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (f g : New.LocField 𝔭 → ℂ) : avgChain 𝔭 n (f - g) = avgChain 𝔭 n f - avgChain 𝔭 n g := by
  induction n generalizing f g with
  | zero => exact avgStep_sub 𝔭 0 f g
  | succ n ih => simp [avgChain, avgStep_sub, ih]

private lemma avgChain_smul (𝔭 : HeightOneSpectrum (𝓞 F)) (n : ℕ) (c : ℂ)
    (f : New.LocField 𝔭 → ℂ) : avgChain 𝔭 n (c • f) = c • avgChain 𝔭 n f := by
  induction n generalizing f with
  | zero => exact avgStep_smul 𝔭 0 c f
  | succ n ih => simp [avgChain, avgStep_smul, ih]

private lemma avgChain_ball_eq (𝔭 : HeightOneSpectrum (𝓞 F)) (x₀ : New.LocField 𝔭) (n : ℕ) :
    avgChain 𝔭 n (ballF 𝔭 x₀ n) = ballF 𝔭 x₀ (-1) := by
  induction n with
  | zero => simpa [avgChain] using avgStep_ball 0 x₀
  | succ n ih =>
    simp only [avgChain]
    rw [avgStep_ball ((n + 1 : ℕ) : ℤ) x₀]
    simpa [Nat.cast_add, Nat.cast_one] using ih

private lemma wMat_mul_upperRight_mul_wMat_zero {K : Type*} [Field K] :
    wMat K * Matrix.GeneralLinearGroup.upperRightHom (0 : K) * wMat K = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wMat]

private lemma wMat_mul_upperRight_mul_wMat_ne {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    wMat K * Matrix.GeneralLinearGroup.upperRightHom x * wMat K =
      TauCeti.diagGL ![-(Units.mk0 x hx)⁻¹, Units.mk0 x hx] *
        Matrix.GeneralLinearGroup.upperRightHom (-x) *
        (wMat K * Matrix.GeneralLinearGroup.upperRightHom x⁻¹) := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [wMat, Matrix.mul_apply, Fin.sum_univ_two, hx]

private lemma v_eq_of_v_sub_lt {𝔭 : HeightOneSpectrum (𝓞 F)} {x a : New.LocField 𝔭}
    (h : Valued.v (x - a) < Valued.v a) : Valued.v x = Valued.v a := by
  apply le_antisymm
  · calc Valued.v x = Valued.v (a + (x - a)) := by ring_nf
      _ ≤ max (Valued.v a) (Valued.v (x - a)) := Valuation.map_add Valued.v a (x - a)
      _ = Valued.v a := max_eq_left h.le
  · by_contra! hlt
    have hle : Valued.v a ≤ max (Valued.v x) (Valued.v (x - a)) := by
      have : a = x - (x - a) := by ring
      conv_lhs => rw [this]
      exact Valuation.map_sub Valued.v x (x - a)
    exact (max_lt hlt h).not_ge hle

private lemma v_inv_sub_one_le_iff {𝔭 : HeightOneSpectrum (𝓞 F)} {x : New.LocField 𝔭}
    (hx : x ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    Valued.v (x⁻¹ - 1) ≤ WithZero.exp (-(m : ℤ)) ↔
      Valued.v (x - 1) ≤ WithZero.exp (-(m : ℤ)) := by
  have hm_lt : WithZero.exp (-(m : ℤ)) < (1 : WithZero (Multiplicative ℤ)) :=
    WithZero.exp_lt_exp.mpr (by omega)
  constructor <;> intro h
  · have hvxinv : Valued.v x⁻¹ = 1 := v_eq_one_of_v_sub_one_lt_one (lt_of_le_of_lt h hm_lt)
    have hvx : Valued.v x = 1 := by simpa [map_inv₀] using congrArg (·⁻¹) hvxinv
    have heq : x - 1 = -x * (x⁻¹ - 1) := by field_simp [hx]; ring
    rw [heq, map_mul, Valuation.map_neg, hvx, one_mul]; exact h
  · have hvx : Valued.v x = 1 := v_eq_one_of_v_sub_one_lt_one (lt_of_le_of_lt h hm_lt)
    have hvxinv : Valued.v x⁻¹ = 1 := by simp [hvx]
    have heq : x⁻¹ - 1 = -x⁻¹ * (x - 1) := by field_simp [hx]; ring
    rw [heq, map_mul, Valuation.map_neg, hvxinv, one_mul]; exact h

private lemma v_eq_exp_one_of_v_sub_ϖ_inv {𝔭 : HeightOneSpectrum (𝓞 F)} {x : New.LocField 𝔭}
    {k : ℕ} (h : Valued.v (x - (New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) ≤ WithZero.exp (-(k : ℤ))) :
    Valued.v x = WithZero.exp 1 := by
  have hlt : Valued.v (x - (New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) <
      Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) := by
    rw [map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg]
    exact lt_of_le_of_lt h (WithZero.exp_lt_exp.mpr (by omega))
  rw [v_eq_of_v_sub_lt hlt, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg]

private lemma v_inv_sub_ϖ_le_iff {𝔭 : HeightOneSpectrum (𝓞 F)} {x : New.LocField 𝔭}
    (hx : x ≠ 0) (k : ℕ) :
    Valued.v (x⁻¹ - (New.uniformizer 𝔭 : New.LocField 𝔭)) ≤ WithZero.exp (-((k + 2 : ℕ) : ℤ)) ↔
      Valued.v (x - (New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) ≤ WithZero.exp (-(k : ℤ)) := by
  have hϖ : (New.uniformizer 𝔭 : New.LocField 𝔭) ≠ 0 := (New.uniformizer 𝔭).ne_zero
  constructor <;> intro h
  · have hlt : Valued.v (x⁻¹ - (New.uniformizer 𝔭 : New.LocField 𝔭)) <
        Valued.v (New.uniformizer 𝔭 : New.LocField 𝔭) := by
      rw [New.v_uniformizer]; exact lt_of_le_of_lt h (WithZero.exp_lt_exp.mpr (by omega))
    have hvxinv : Valued.v x⁻¹ = WithZero.exp (-1) := by
      rw [v_eq_of_v_sub_lt hlt, New.v_uniformizer]
    have hvx : Valued.v x = WithZero.exp 1 := by
      simpa [map_inv₀, ← WithZero.exp_neg, neg_neg] using congrArg (·⁻¹) hvxinv
    have heq : x - (New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹ =
        -(New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹ * x *
          (x⁻¹ - (New.uniformizer 𝔭 : New.LocField 𝔭)) := by field_simp [hx, hϖ]; ring
    rw [heq, map_mul, map_mul, Valuation.map_neg, map_inv₀, New.v_uniformizer,
      ← WithZero.exp_neg, neg_neg, hvx, ← WithZero.exp_add]
    refine le_trans (mul_le_mul_of_nonneg_left h zero_le) ?_
    rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega)
  · have hvx : Valued.v x = WithZero.exp 1 := v_eq_exp_one_of_v_sub_ϖ_inv h
    have hvxinv : Valued.v x⁻¹ = WithZero.exp (-1) := by rw [map_inv₀, hvx, ← WithZero.exp_neg]
    have heq : x⁻¹ - (New.uniformizer 𝔭 : New.LocField 𝔭) =
        -(New.uniformizer 𝔭 : New.LocField 𝔭) * x⁻¹ *
          (x - (New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) := by field_simp [hx, hϖ]; ring
    rw [heq, map_mul, map_mul, Valuation.map_neg, New.v_uniformizer, hvxinv, ← WithZero.exp_add]
    refine le_trans (mul_le_mul_of_nonneg_left h zero_le) ?_
    rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega)

private lemma rtrans_wMat_ball_diff {𝔭 : HeightOneSpectrum (𝓞 F)}
    {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ} (hμ₁ : IsUnramifiedLocChar 𝔭 μ₁) (k : ℕ)
    (hμ₂_cond : ∀ x : (New.LocField 𝔭)ˣ,
      Valued.v ((x : New.LocField 𝔭) - 1) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) → μ₂ x = 1)
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W)
    (hg : InW W (ballF 𝔭 1 (k + 2 : ℕ) -
      ballF 𝔭 (New.uniformizer 𝔭 : New.LocField 𝔭) (k + 2 : ℕ))) :
    InW W (ballF 𝔭 1 (k + 2 : ℕ) -
      (((μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ)) *
        (New.FinPlace.q 𝔭 : ℂ)⁻¹) •
      ballF 𝔭 ((New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) (k : ℕ)) := by
  rcases hg with ⟨φ, hφW, hφ1, hφval⟩
  refine ⟨rtrans (wMat _) φ, hW_inv (wMat _) φ hφW, ?_, ?_⟩
  · change φ.1 (1 * wMat _) = 0
    have hur0 : Matrix.GeneralLinearGroup.upperRightHom (0 : New.LocField 𝔭) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have h0 := hφval 0
    rw [hur0, mul_one] at h0
    rw [one_mul, h0]
    simp only [Pi.sub_apply, ballF, zero_sub, Valuation.map_neg, map_one, New.v_uniformizer]
    have h1 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
    simp only [h1, WithZero.exp_le_exp]
    split_ifs <;> simp <;> omega
  · intro x
    change φ.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x * wMat _) = _
    by_cases hx : x = 0
    · subst hx
      rw [wMat_mul_upperRight_mul_wMat_zero, hφ1]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ballF, zero_sub, Valuation.map_neg,
        map_one, map_inv₀, New.v_uniformizer, ← WithZero.exp_neg, neg_neg]
      have h1 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
      simp only [h1, WithZero.exp_le_exp]
      split_ifs <;> simp <;> omega
    · rw [wMat_mul_upperRight_mul_wMat_ne hx, φ.2.2, hφval x⁻¹]
      set xu : (New.LocField 𝔭)ˣ := Units.mk0 x hx
      set pref : ℂ := (μ₁ (-xu⁻¹) : ℂ) * (μ₂ xu : ℂ) *
        ((locAbsVal 𝔭 (-xu⁻¹ * xu⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
      have hb1_eq : ballF 𝔭 1 (k + 2 : ℕ) x⁻¹ = ballF 𝔭 1 (k + 2 : ℕ) x := by
        simp only [ballF, v_inv_sub_one_le_iff hx (by omega : 1 ≤ k + 2)]
      have hb2_eq : ballF 𝔭 (New.uniformizer 𝔭 : New.LocField 𝔭) (k + 2 : ℕ) x⁻¹ =
          ballF 𝔭 ((New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) (k : ℕ) x := by
        simp only [ballF, v_inv_sub_ϖ_le_iff hx k]
      change pref * (ballF 𝔭 1 (k + 2 : ℕ) x⁻¹ -
        ballF 𝔭 (New.uniformizer 𝔭 : New.LocField 𝔭) (k + 2 : ℕ) x⁻¹) = _
      rw [hb1_eq, hb2_eq, mul_sub]
      have hterm1 : pref * ballF 𝔭 1 (k + 2 : ℕ) x = ballF 𝔭 1 (k + 2 : ℕ) x := by
        by_cases hb : Valued.v (x - 1) ≤ WithZero.exp (-((k + 2 : ℕ) : ℤ))
        · have hvx : Valued.v x = 1 :=
            v_eq_one_of_v_sub_one_lt_one (lt_of_le_of_lt hb (WithZero.exp_lt_exp.mpr (by omega)))
          have hvxinv : Valued.v ((-xu⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) = 1 := by
            simp [xu, hvx]
          have hv_sq : Valued.v ((-xu⁻¹ * xu⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) = 1 := by
            simp [xu, hvx]
          have hμ1 := unramified_eq_one_of_v_eq_one hμ₁ hvxinv
          have hμ2 := hμ₂_cond xu (le_trans hb (WithZero.exp_le_exp.mpr (by omega)))
          have habs : locAbsVal 𝔭 (-xu⁻¹ * xu⁻¹) = 1 := by
            simp only [locAbsVal, hv_sq, WithZero.log_one, zpow_zero]
          simp only [pref, hμ1, hμ2]
          rw [habs]
          simp
        · simp only [ballF, hb, ↓reduceIte, mul_zero]
      have hterm2 : pref * ballF 𝔭 ((New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) (k : ℕ) x =
          (((μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ)) *
            (New.FinPlace.q 𝔭 : ℂ)⁻¹) *
            ballF 𝔭 ((New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) (k : ℕ) x := by
        by_cases hb : Valued.v (x - (New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) ≤
            WithZero.exp (-(k : ℤ))
        · have hvx : Valued.v x = WithZero.exp 1 := v_eq_exp_one_of_v_sub_ϖ_inv hb
          have hv1 : Valued.v ((-(New.uniformizer 𝔭)⁻¹ * xu⁻¹ : (New.LocField 𝔭)ˣ) :
              New.LocField 𝔭) = 1 := by
            simp only [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val, map_mul,
              Valuation.map_neg, map_inv₀, New.v_uniformizer, show (xu : New.LocField 𝔭) = x from rfl,
              hvx, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_add]
            simp
          have hμ1 : μ₁ (-xu⁻¹) = μ₁ (New.uniformizer 𝔭) := by
            have heq : -xu⁻¹ = New.uniformizer 𝔭 * (-(New.uniformizer 𝔭)⁻¹ * xu⁻¹) := by
              rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel, one_mul]
            rw [heq, map_mul, unramified_eq_one_of_v_eq_one hμ₁ hv1, mul_one]
          have hv_ϖx : Valued.v (((New.uniformizer 𝔭 * xu : (New.LocField 𝔭)ˣ) :
              New.LocField 𝔭) - 1) ≤ WithZero.exp (-((k + 1 : ℕ) : ℤ)) := by
            have heq : (New.uniformizer 𝔭 : New.LocField 𝔭) * x - 1 =
                (New.uniformizer 𝔭 : New.LocField 𝔭) *
                  (x - (New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) := by
              field_simp [(New.uniformizer 𝔭).ne_zero]
            change Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) * x - 1) ≤ _
            rw [heq, map_mul, New.v_uniformizer]
            refine le_trans (mul_le_mul_of_nonneg_left hb zero_le) ?_
            rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega)
          have hμ2 : μ₂ xu = (μ₂ (New.uniformizer 𝔭))⁻¹ := by
            have hprod := hμ₂_cond _ hv_ϖx
            rw [map_mul] at hprod; exact eq_inv_of_mul_eq_one_right hprod
          have hv_sq : Valued.v ((-xu⁻¹ * xu⁻¹ : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) =
              WithZero.exp (-2) := by
            simp only [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val, map_mul,
              Valuation.map_neg, map_inv₀, show (xu : New.LocField 𝔭) = x from rfl, hvx,
              ← WithZero.exp_neg, ← WithZero.exp_add]
            norm_num
          have habs : locAbsVal 𝔭 (-xu⁻¹ * xu⁻¹) ^ (1 / 2 : ℝ) = (New.FinPlace.q 𝔭 : ℝ)⁻¹ := by
            simp only [locAbsVal, hv_sq, WithZero.log_exp]
            rw [← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
            norm_num; exact Real.rpow_neg_one _
          simp only [pref, hμ1, hμ2, Units.val_inv_eq_inv_val]
          rw [habs]
          simp [div_eq_mul_inv]
        · simp only [ballF, hb, ↓reduceIte, mul_zero]
      rw [hterm1, hterm2]
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

theorem inW_ball00_of_f1 {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    (hμ₁ : IsUnramifiedLocChar 𝔭 μ₁) (hμ₂ : Continuous μ₂)
    (hnondeg2 : (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠
      (New.FinPlace.q 𝔭 : ℂ)⁻¹)
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W)
    (hf₁ : InW W ((New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 0 1 - ballF 𝔭 0 0)) :
    InW W (ballF 𝔭 0 0) := by
  rcases continuous_locChar_eventually_one hμ₂ with ⟨m₀, hm₀, hμ₂_cond⟩
  set k : ℕ := m₀ - 1
  have hm₀_eq : m₀ = k + 1 := by omega
  rw [hm₀_eq] at hμ₂_cond
  have hdiff := inW_ball1_sub_ballϖ hW_inv hf₁ (k + 2) (by omega)
  have hrtrans := rtrans_wMat_ball_diff hμ₁ k hμ₂_cond hW_inv hdiff
  have havg := inW_avgChain hW_inv (k + 2) hrtrans
  have heq1 : avgChain 𝔭 (k + 2) (ballF 𝔭 1 (k + 2 : ℕ)) = ballF 𝔭 0 (-1) := by
    rw [avgChain_ball_eq 𝔭 1 (k + 2)]; exact ballF_close 1 0 (-1) (by simp)
  have heq2 : avgChain 𝔭 (k + 2)
      (ballF 𝔭 ((New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) (k : ℕ)) =
      (New.FinPlace.q 𝔭 : ℂ) ^ 2 • ballF 𝔭 0 (-1) := by
    simp only [avgChain]
    rw [avgStep_ball_le (j := (k : ℤ)) (k := ((k + 2 : ℕ) : ℤ)) (by omega)]
    rw [avgStep_smul, avgChain_smul]
    rw [avgStep_ball_le (j := (k : ℤ)) (k := ((k + 1 : ℕ) : ℤ)) (by omega)]
    rw [avgChain_smul, avgChain_ball_eq]
    have hclose : ballF 𝔭 ((New.uniformizer 𝔭 : New.LocField 𝔭)⁻¹) (-1) = ballF 𝔭 0 (-1) :=
      ballF_close _ 0 (-1) (by simp [New.v_uniformizer])
    rw [hclose, smul_smul, sq]
  rw [avgChain_sub, avgChain_smul, heq1, heq2] at havg
  set α : ℂ := 1 - (New.FinPlace.q 𝔭 : ℂ) *
    ((μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ))
  have hq0 : (New.FinPlace.q 𝔭 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (New.FinPlace.q_ne_zero 𝔭)
  have havg' : InW W (α • ballF 𝔭 0 (-1)) := by
    convert havg using 1; ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α]; field_simp [hq0]
  have hα0 : α ≠ 0 := by
    intro h0; apply hnondeg2
    have h1 : (New.FinPlace.q 𝔭 : ℂ) *
        ((μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ)) = 1 :=
      (sub_eq_zero.mp h0).symm
    calc ((μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ))
        = (New.FinPlace.q 𝔭 : ℂ)⁻¹ * ((New.FinPlace.q 𝔭 : ℂ) *
            ((μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ))) := by field_simp [hq0]
      _ = (New.FinPlace.q 𝔭 : ℂ)⁻¹ := by rw [h1, mul_one]
  have hb0neg1 : InW W (ballF 𝔭 0 (-1)) := by
    convert inW_smul α⁻¹ havg' using 1; ext x; simp [hα0]
  convert inW_scale hW_inv (New.uniformizer 𝔭)⁻¹ hb0neg1 using 1
  ext x
  have hv := v_zpow_mul_le_iff 𝔭 (-1) (-1) x
  simp only [zpow_neg_one, sub_self, neg_zero, WithZero.exp_zero, neg_neg] at hv
  simp only [ballF, sub_zero, Units.val_inv_eq_inv_val, neg_neg, neg_zero, WithZero.exp_zero, hv]

end Lib.HilbertModularForms
