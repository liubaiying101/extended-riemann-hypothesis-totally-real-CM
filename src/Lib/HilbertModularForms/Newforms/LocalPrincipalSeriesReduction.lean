module

public import Lib.HilbertModularForms.Newforms.LocalPrincipalSeriesHelpers
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Big-cell reduction (`InW`, `inW_step4`, `inW_decom`) for `LocalPrincipalSeries`

Defines `rtrans` and `InW` (functions on `F_𝔭` realized as `x ↦ φ(w · u(x))` for `φ ∈ W` with
`φ(1) = 0`), establishes closure under scalar multiplication, sums, translations, scaling, and
`avgStep`, and proves the dichotomy `inW_step4` and ball-decomposition `inW_decom`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Right-translation endomorphism on `LocalPrincipalSeries 𝔭 μ₁ μ₂`. -/
def rtrans {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    (g : GL (Fin 2) (New.LocField 𝔭)) (φ : LocalPrincipalSeries 𝔭 μ₁ μ₂) :
    LocalPrincipalSeries 𝔭 μ₁ μ₂ :=
  ⟨fun x ↦ φ.1 (x * g), localPrincipalSeries_rightTranslate_mem 𝔭 μ₁ μ₂ g φ.2⟩

/-- Predicate that `f : F_𝔭 → ℂ` is the big-cell restriction `x ↦ φ(w · u(x))` of some `φ ∈ W`
vanishing at `1`. -/
def InW {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    (W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)) (f : New.LocField 𝔭 → ℂ) : Prop :=
  ∃ φ ∈ W, φ.1 1 = 0 ∧ ∀ x, φ.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x) = f x

lemma inW_smul {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)} (c : ℂ) {f} (hf : InW W f) :
    InW W (c • f) := by
  rcases hf with ⟨φ, hφW, hφ1, hφf⟩
  exact ⟨c • φ, W.smul_mem c hφW, by simp [hφ1], fun x ↦ by
    change c * φ.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x) = c * f x; rw [hφf x]⟩

lemma inW_sum {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)} {ι : Type*} (s : Finset ι)
    (G : ι → New.LocField 𝔭 → ℂ) (hG : ∀ i ∈ s, InW W (G i)) : InW W (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, W.zero_mem, rfl, fun _ ↦ by simp⟩
  | @insert a s has ih =>
    obtain ⟨φ₁, hφ₁W, hφ₁1, hφ₁f⟩ := hG a (Finset.mem_insert_self a s)
    obtain ⟨φ₂, hφ₂W, hφ₂1, hφ₂f⟩ := ih fun i hi ↦ hG i (Finset.mem_insert_of_mem hi)
    refine ⟨φ₁ + φ₂, W.add_mem hφ₁W hφ₂W, by simp [hφ₁1, hφ₂1], fun x ↦ ?_⟩
    change φ₁.1 _ + φ₂.1 _ = (∑ i ∈ insert a s, G i) x
    rw [hφ₁f x, hφ₂f x, Finset.sum_insert has]; simp only [Pi.add_apply, Finset.sum_apply]

private lemma upperRightHom_mul {K : Type*} [CommRing K] (x b : K) :
    Matrix.GeneralLinearGroup.upperRightHom x * Matrix.GeneralLinearGroup.upperRightHom b =
      Matrix.GeneralLinearGroup.upperRightHom (x + b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma wMat_mul_upperRight_mul_diagGL {K : Type*} [Field K] (x : K) (d : Kˣ) :
    wMat K * Matrix.GeneralLinearGroup.upperRightHom x * TauCeti.diagGL ![1, d] =
      TauCeti.diagGL ![d, 1] * Matrix.GeneralLinearGroup.upperRightHom 0 *
        (wMat K * Matrix.GeneralLinearGroup.upperRightHom (d.val * x)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wMat, Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma inW_trans {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W) (b : New.LocField 𝔭) {f} (hf : InW W f) :
    InW W (fun x ↦ f (x + b)) := by
  rcases hf with ⟨φ, hφW, hφ1, hφf⟩
  refine ⟨rtrans (Matrix.GeneralLinearGroup.upperRightHom b) φ, hW_inv _ φ hφW, ?_, fun x ↦ ?_⟩
  · have h := φ.2.2 1 1 b 1
    have hdiag : TauCeti.diagGL ![(1 : (New.LocField 𝔭)ˣ), 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_apply]
    rw [hdiag, one_mul, mul_one, hφ1, mul_zero] at h; simpa [rtrans] using h
  · change φ.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x *
      Matrix.GeneralLinearGroup.upperRightHom b) = f (x + b)
    rw [mul_assoc, upperRightHom_mul, hφf]

lemma inW_scale {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W) (d : (New.LocField 𝔭)ˣ) {f} (hf : InW W f) :
    InW W (fun x ↦ f (d.val * x)) := by
  rcases hf with ⟨φ, hφW, hφ1, hφf⟩
  let c : ℂ := (μ₁ d : ℂ) * (μ₂ 1 : ℂ) * ((locAbsVal 𝔭 (d * 1⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    have hpos : 0 < locAbsVal 𝔭 (d * 1⁻¹) := by
      unfold locAbsVal; exact zpow_pos (Nat.cast_pos.mpr (New.FinPlace.q_pos 𝔭)) _
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne')
  have hcf : InW W (c • fun x ↦ f (d.val * x)) := by
    refine ⟨rtrans (TauCeti.diagGL ![1, d]) φ, hW_inv _ φ hφW, ?_, fun x ↦ ?_⟩
    · have h0 : TauCeti.diagGL ![(1 : (New.LocField 𝔭)ˣ), d] =
          TauCeti.diagGL ![1, d] * Matrix.GeneralLinearGroup.upperRightHom 0 * 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_apply]
      change φ.1 (1 * TauCeti.diagGL ![1, d]) = 0; rw [one_mul, h0, φ.2.2 1 d 0 1, hφ1, mul_zero]
    · change φ.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x * TauCeti.diagGL ![1, d]) =
        c * f (d.val * x); rw [wMat_mul_upperRight_mul_diagGL, φ.2.2 d 1 0 _, hφf]
  exact (show c⁻¹ • (c • fun x ↦ f (d.val * x)) = fun x ↦ f (d.val * x) from
    by ext x; simp [hc]) ▸ inW_smul c⁻¹ hcf

lemma inW_avg {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W) (k : ℤ) {f} (hf : InW W f) :
    InW W (avgStep 𝔭 k f) := by
  let _ := Fintype.ofFinite (New.ResField 𝔭)
  have hsum : avgStep 𝔭 k f = ∑ r : New.ResField 𝔭,
      fun x ↦ f (x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (k - 1) * liftRes 𝔭 r) := by
    ext x; simp [avgStep]
  exact hsum ▸ inW_sum Finset.univ _ fun r _ ↦ inW_trans hW_inv _ hf

private lemma v_add_gt_one_of_le_one {𝔭 : HeightOneSpectrum (𝓞 F)} {x y : New.LocField 𝔭}
    (hx : 1 < Valued.v x) (hy : Valued.v y ≤ 1) : 1 < Valued.v (x + y) := by
  have hle := Valuation.map_sub Valued.v (x + y) y; rw [add_sub_cancel_right] at hle
  rcases le_max_iff.mp hle with h | h
  · exact lt_of_lt_of_le hx h
  · exact absurd (lt_of_lt_of_le hx h) (not_lt.mpr hy)

private lemma translate_zero_ne_zero {𝔭 : HeightOneSpectrum (𝓞 F)}
    {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ} {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W) {n : ℕ} {f : New.LocField 𝔭 → ℂ}
    (hf : InW W f) (hne : f ≠ 0) (hsupp : ∀ x, 1 < Valued.v x → f x = 0)
    (hconst : ∀ x y, Valued.v (x - y) ≤ WithZero.exp (-(n : ℤ)) → f x = f y) :
    ∃ g : New.LocField 𝔭 → ℂ, InW W g ∧ g 0 ≠ 0 ∧ (∀ x, 1 < Valued.v x → g x = 0) ∧
      (∀ x y, Valued.v (x - y) ≤ WithZero.exp (-(n : ℤ)) → g x = g y) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  have hx₀_le : Valued.v x₀ ≤ 1 := not_lt.mp fun h ↦ hx₀ (hsupp x₀ h)
  exact ⟨fun x ↦ f (x + x₀), inW_trans hW_inv x₀ hf, by simpa using hx₀,
    fun x hx ↦ hsupp _ (v_add_gt_one_of_le_one hx hx₀_le),
    fun x y hxy ↦ hconst _ _ (by simpa [add_sub_add_right_eq_sub] using hxy)⟩

private lemma res_ne_zero_of_v_eq_one {𝔭 : HeightOneSpectrum (𝓞 F)} {x : New.LocField 𝔭}
    (hx : Valued.v x = 1) : IsLocalRing.residue (New.LocInt 𝔭) ⟨x, hx.le⟩ ≠ 0 := fun h0 ↦ by
  have hlt := (locInt_sub_lt_one_iff ⟨x, hx.le⟩ 0).mpr (by simpa using h0)
  simp only [ZeroMemClass.coe_zero, sub_zero, hx, lt_self_iff_false] at hlt

private lemma v_liftRes_mul_sub_lt_one {𝔭 : HeightOneSpectrum (𝓞 F)} {x : New.LocField 𝔭}
    (hx : Valued.v x ≤ 1) (r : New.ResField 𝔭) :
    Valued.v ((liftRes 𝔭 r : New.LocField 𝔭) * x -
      (liftRes 𝔭 (r * IsLocalRing.residue (New.LocInt 𝔭) ⟨x, hx⟩) : New.LocField 𝔭)) < 1 := by
  rw [show (liftRes 𝔭 r : New.LocField 𝔭) * x =
    ((liftRes 𝔭 r * ⟨x, hx⟩ : New.LocInt 𝔭) : New.LocField 𝔭) from rfl, locInt_sub_lt_one_iff]
  simp [map_mul, residue_liftRes_eq]

private lemma ne_zero_of_v_eq_one {𝔭 : HeightOneSpectrum (𝓞 F)} {x : New.LocField 𝔭}
    (hx : Valued.v x = 1) : x ≠ 0 := fun h0 ↦ by
  rw [h0, map_zero] at hx; exact absurd hx (by simp)

private lemma inW_step4_one {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W) {g : New.LocField 𝔭 → ℂ}
    (hg : InW W g) (hg0 : g 0 ≠ 0) (hgsupp : ∀ x, 1 < Valued.v x → g x = 0)
    (hgconst : ∀ x y, Valued.v (x - y) ≤ WithZero.exp (-1) → g x = g y) :
    InW W (ballF 𝔭 0 0) ∨ InW W ((New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 0 1 - ballF 𝔭 0 0) := by
  classical
  let _ := Fintype.ofFinite (New.ResField 𝔭)
  let S : ℂ := avgStep 𝔭 1 g 0
  have havg_eq : avgStep 𝔭 1 g = S • ballF 𝔭 0 0 := by
    ext x; by_cases hx : 1 < Valued.v x
    · simp only [Pi.smul_apply, smul_eq_mul, show ballF 𝔭 0 0 x = 0 by simp [ballF, not_le.mpr hx], mul_zero]
      exact Finset.sum_eq_zero fun r _ ↦ hgsupp _ (v_add_gt_one_of_le_one hx (by
        rw [sub_self, zpow_zero, one_mul]; exact (liftRes 𝔭 r).2))
    · have hx_le : Valued.v x ≤ 1 := not_lt.mp hx
      simp only [Pi.smul_apply, smul_eq_mul, show ballF 𝔭 0 0 x = 1 by simp [ballF, hx_le], mul_one]
      exact avgStep_const_on hgconst (by simpa using hx_le)
  by_cases hS : S = 0
  · right
    let s₀ : Finset (New.ResField 𝔭) := Finset.univ.erase 0
    let h : New.LocField 𝔭 → ℂ := ∑ r ∈ s₀, fun x ↦ g ((liftRes 𝔭 r : New.LocField 𝔭) * x)
    have hhW : InW W h := inW_sum s₀ _ fun r hr ↦
      inW_scale hW_inv (Units.mk0 _ (ne_zero_of_v_eq_one (v_liftRes_eq_one (Finset.mem_erase.mp hr).1))) hg
    have hh_eq : h = g 0 • ((New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 0 1 - ballF 𝔭 0 0) := by
      ext x; simp only [h, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      by_cases hx1 : 1 < Valued.v x
      · have hexp : ¬ Valued.v x ≤ WithZero.exp (-1) :=
          not_le.mpr (lt_of_le_of_lt (WithZero.exp_le_exp.mpr (by omega : (-1 : ℤ) ≤ 0)) hx1)
        simp only [ballF, sub_zero, neg_zero, WithZero.exp_zero, not_le.mpr hx1, hexp, ↓reduceIte,
          mul_zero, sub_zero]
        exact Finset.sum_eq_zero fun r hr ↦
          hgsupp _ (by rw [map_mul, v_liftRes_eq_one (Finset.mem_erase.mp hr).1, one_mul]; exact hx1)
      · have hx_le : Valued.v x ≤ 1 := not_lt.mp hx1
        by_cases hx_exp : Valued.v x ≤ WithZero.exp (-1)
        · have hterm : ∀ r ∈ s₀, g ((liftRes 𝔭 r : New.LocField 𝔭) * x) = g 0 := fun r hr ↦
            hgconst _ 0 (by rw [sub_zero, map_mul, v_liftRes_eq_one (Finset.mem_erase.mp hr).1, one_mul]; exact hx_exp)
          have hcard : s₀.card = New.FinPlace.q 𝔭 - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ← Nat.card_eq_fintype_card, New.card_ResField]
          simp only [ballF, sub_zero, neg_zero, WithZero.exp_zero, hx_exp, hx_le, ↓reduceIte]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub (New.FinPlace.one_le_q 𝔭), Nat.cast_one]; ring
        · have hx_eq1 : Valued.v x = 1 :=
            le_antisymm hx_le (not_lt.mp fun hlt ↦ hx_exp (v_lt_one_iff_le_exp_neg_one.mp hlt))
          let r₀ : New.ResField 𝔭 := IsLocalRing.residue (New.LocInt 𝔭) ⟨x, hx_le⟩
          have hr₀ : r₀ ≠ 0 := res_ne_zero_of_v_eq_one hx_eq1
          have hterm : ∀ r ∈ s₀, g ((liftRes 𝔭 r : New.LocField 𝔭) * x) =
              g (liftRes 𝔭 (r * r₀) : New.LocField 𝔭) := fun r _ ↦
            hgconst _ _ (v_lt_one_iff_le_exp_neg_one.mp (v_liftRes_mul_sub_lt_one hx_le r))
          have hbij : ∑ r ∈ s₀, g (liftRes 𝔭 (r * r₀) : New.LocField 𝔭) = ∑ t ∈ s₀, g (liftRes 𝔭 t : New.LocField 𝔭) :=
            Finset.sum_bij (fun r _ ↦ r * r₀)
              (fun r hr ↦ Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp hr).1 hr₀, Finset.mem_univ _⟩)
              (fun _ _ _ _ hab ↦ mul_right_cancel₀ hr₀ hab)
              (fun t ht ↦ ⟨t * r₀⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero (Finset.mem_erase.mp ht).1 (inv_ne_zero hr₀), Finset.mem_univ _⟩, by simp [hr₀]⟩)
              fun _ _ ↦ rfl
          have hsplit := Finset.add_sum_erase Finset.univ (fun t : New.ResField 𝔭 ↦ g (liftRes 𝔭 t : New.LocField 𝔭)) (Finset.mem_univ 0)
          have hfull : ∑ t : New.ResField 𝔭, g (liftRes 𝔭 t : New.LocField 𝔭) = 0 := by simpa [S, avgStep] using hS
          rw [hfull, show (liftRes 𝔭 0 : New.LocField 𝔭) = 0 by simp [liftRes]] at hsplit
          simp only [ballF, sub_zero, neg_zero, WithZero.exp_zero, hx_exp, hx_le, ↓reduceIte]
          rw [Finset.sum_congr rfl hterm, hbij, eq_neg_of_add_eq_zero_right hsplit]; ring
    exact (show (g 0)⁻¹ • h = _ from by rw [hh_eq, smul_smul, inv_mul_cancel₀ hg0, one_smul]) ▸ inW_smul (g 0)⁻¹ hhW
  · left
    exact (show S⁻¹ • avgStep 𝔭 1 g = _ from by rw [havg_eq, smul_smul, inv_mul_cancel₀ hS, one_smul]) ▸
      inW_smul S⁻¹ (inW_avg hW_inv 1 hg)

theorem inW_step4 {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W) (n : ℕ) (f : New.LocField 𝔭 → ℂ)
    (hf : InW W f) (hne : f ≠ 0) (hsupp : ∀ x, 1 < Valued.v x → f x = 0)
    (hconst : ∀ x y, Valued.v (x - y) ≤ WithZero.exp (-(n : ℤ)) → f x = f y) :
    InW W (ballF 𝔭 0 0) ∨ InW W ((New.FinPlace.q 𝔭 : ℂ) • ballF 𝔭 0 1 - ballF 𝔭 0 0) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨g, hg, hg0, hgsupp, hgconst⟩ := translate_zero_ne_zero hW_inv hf hne hsupp hconst
    have hball : ballF 𝔭 0 0 = (g 0)⁻¹ • g := by
      ext x; by_cases hx : 1 < Valued.v x
      · simp [ballF, not_le.mpr hx, hgsupp x hx]
      · simp [ballF, not_lt.mp hx, hgconst x 0 (by simpa using not_lt.mp hx), hg0]
    exact Or.inl (hball ▸ inW_smul (g 0)⁻¹ hg)
  | succ n ih =>
    obtain ⟨g, hg, hg0, hgsupp, hgconst⟩ := translate_zero_ne_zero hW_inv hf hne hsupp hconst
    cases n with
    | zero => exact inW_step4_one hW_inv hg hg0 hgsupp (by simpa using hgconst)
    | succ m =>
      let n₁ : ℕ := m + 1
      let h : New.LocField 𝔭 → ℂ := avgStep 𝔭 (n₁ + 1 : ℤ) g
      have hhW : InW W h := inW_avg hW_inv _ hg
      have hhsupp : ∀ x, 1 < Valued.v x → h x = 0 := fun x hx ↦ by
        let _ := Fintype.ofFinite (New.ResField 𝔭)
        refine Finset.sum_eq_zero fun r _ ↦ hgsupp _ (v_add_gt_one_of_le_one hx ?_)
        rw [map_mul, show (n₁ + 1 : ℤ) - 1 = (n₁ : ℤ) by ring, v_uniformizer_zpow]
        exact mul_le_one' (WithZero.exp_le_exp.mpr (by omega)) (liftRes 𝔭 r).2
      have hhconst : ∀ x y, Valued.v (x - y) ≤ WithZero.exp (-(n₁ : ℤ)) → h x = h y :=
        fun x y hxy ↦ avgStep_const_on (k := (n₁ + 1 : ℤ))
          (fun a b hab ↦ hgconst a b (by exact_mod_cast hab)) (by rwa [show (n₁ + 1 : ℤ) - 1 = (n₁ : ℤ) by ring])
      by_cases hh0 : h = 0
      · let _ := Fintype.ofFinite (New.ResField 𝔭)
        let d : New.ResField 𝔭 → New.LocField 𝔭 := fun r ↦
          1 + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (n₁ : ℤ) * (liftRes 𝔭 r : New.LocField 𝔭)
        have hdv : ∀ r, Valued.v (d r) = 1 := fun r ↦ v_eq_one_of_v_sub_one_lt_one <| by
          rw [show d r - 1 = (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (n₁ : ℤ) *
            (liftRes 𝔭 r : New.LocField 𝔭) by ring, map_mul, v_uniformizer_zpow]
          exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (liftRes 𝔭 r).2) (WithZero.exp_lt_exp.mpr (by omega))
        let k₁ : New.LocField 𝔭 → ℂ := ∑ r : New.ResField 𝔭, fun x ↦ g (d r * x)
        have hk₁W : InW W k₁ := inW_sum Finset.univ _ fun r _ ↦
          inW_scale hW_inv (Units.mk0 (d r) (ne_zero_of_v_eq_one (hdv r))) hg
        have hk₁_le : ∀ x, Valued.v x ≤ WithZero.exp (-1) → k₁ x = (New.FinPlace.q 𝔭 : ℂ) * g x := fun x hx ↦ by
          have hterm : ∀ r : New.ResField 𝔭, g (d r * x) = g x := fun r ↦ hgconst _ _ <| by
            rw [show d r * x - x = ((New.uniformizer 𝔭 : New.LocField 𝔭) ^ (n₁ : ℤ) *
              (liftRes 𝔭 r : New.LocField 𝔭)) * x by dsimp [d]; ring, map_mul, map_mul, v_uniformizer_zpow]
            calc WithZero.exp (-(n₁ : ℤ)) * Valued.v (liftRes 𝔭 r : New.LocField 𝔭) * Valued.v x
                ≤ WithZero.exp (-(n₁ : ℤ)) * 1 * WithZero.exp (-1) := mul_le_mul' (mul_le_mul_of_nonneg_left (liftRes 𝔭 r).2 zero_le) hx
              _ = WithZero.exp (-((m + 1 + 1 : ℕ) : ℤ)) := by
                  rw [mul_one, ← WithZero.exp_add, show -(n₁ : ℤ) + -1 = -((m + 1 + 1 : ℕ) : ℤ) by dsimp [n₁]; omega]
          simp [k₁, hterm, ← Nat.card_eq_fintype_card, New.card_ResField]
        have hk₁_ge1 : ∀ x, 1 ≤ Valued.v x → k₁ x = 0 := fun x hx ↦ by
          by_cases hx1 : 1 < Valued.v x
          · simp only [k₁, Finset.sum_apply]; exact Finset.sum_eq_zero fun r _ ↦ hgsupp _ (by rw [map_mul, hdv r, one_mul]; exact hx1)
          · have hx_eq1 : Valued.v x = 1 := le_antisymm (not_lt.mp hx1) hx
            let r₀ : New.ResField 𝔭 := IsLocalRing.residue (New.LocInt 𝔭) ⟨x, hx_eq1.le⟩
            have hr₀ : r₀ ≠ 0 := res_ne_zero_of_v_eq_one hx_eq1
            have hterm : ∀ r : New.ResField 𝔭, g (d r * x) =
                g (x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (n₁ : ℤ) * (liftRes 𝔭 (r * r₀) : New.LocField 𝔭)) :=
              fun r ↦ hgconst _ _ <| by
                rw [show d r * x - (x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (n₁ : ℤ) *
                    (liftRes 𝔭 (r * r₀) : New.LocField 𝔭)) = (New.uniformizer 𝔭 : New.LocField 𝔭) ^
                    (n₁ : ℤ) * ((liftRes 𝔭 r : New.LocField 𝔭) * x - (liftRes 𝔭 (r * r₀) : New.LocField 𝔭)) by
                    dsimp [d]; ring, map_mul, v_uniformizer_zpow]
                calc WithZero.exp (-(n₁ : ℤ)) * Valued.v ((liftRes 𝔭 r : New.LocField 𝔭) * x -
                        (liftRes 𝔭 (r * r₀) : New.LocField 𝔭))
                    ≤ WithZero.exp (-(n₁ : ℤ)) * WithZero.exp (-1) :=
                      mul_le_mul_of_nonneg_left (v_lt_one_iff_le_exp_neg_one.mp (v_liftRes_mul_sub_lt_one hx_eq1.le r)) zero_le
                  _ = WithZero.exp (-((m + 1 + 1 : ℕ) : ℤ)) := by
                      rw [← WithZero.exp_add, show -(n₁ : ℤ) + -1 = -((m + 1 + 1 : ℕ) : ℤ) by dsimp [n₁]; omega]
            simp only [k₁, Finset.sum_apply, hterm]
            trans ∑ t : New.ResField 𝔭, g (x + (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (n₁ : ℤ) * (liftRes 𝔭 t : New.LocField 𝔭))
            · exact Fintype.sum_equiv (Equiv.mulRight₀ r₀ hr₀) _ _ fun _ ↦ rfl
            · simpa [h, avgStep, show (n₁ + 1 : ℤ) - 1 = (n₁ : ℤ) by ring] using congrFun hh0 x
        let mfun : New.LocField 𝔭 → ℂ := fun x ↦ k₁ ((New.uniformizer 𝔭 : New.LocField 𝔭) * x)
        have hmne : mfun ≠ 0 := fun h0 ↦ mul_ne_zero (Nat.cast_ne_zero.mpr (New.FinPlace.q_ne_zero 𝔭)) hg0 <| by
          simpa [mfun, hk₁_le 0 (by simp)] using congrFun h0 0
        have hmsupp : ∀ x, 1 < Valued.v x → mfun x = 0 := fun x hx ↦ hk₁_ge1 _ <| by
          by_contra hlt; rw [not_le, v_lt_one_iff_le_exp_neg_one, map_mul, New.v_uniformizer] at hlt
          have hlt2 : WithZero.exp (-1) < WithZero.exp (-1) * Valued.v x := by
            simpa using mul_lt_mul_of_pos_left hx (WithZero.exp_pos : (0 : WithZero ℤ) < WithZero.exp (-1))
          exact absurd (lt_of_lt_of_le hlt2 hlt) (lt_irrefl _)
        have hmconst : ∀ x y, Valued.v (x - y) ≤ WithZero.exp (-(n₁ : ℤ)) → mfun x = mfun y := fun x y hxy ↦ by
          have hexp_lt : WithZero.exp (-(n₁ : ℤ)) < 1 := WithZero.exp_lt_exp.mpr (by omega)
          by_cases hx : 1 < Valued.v x
          · have hy : 1 < Valued.v y := by
              have hle := Valuation.map_add_le_max' Valued.v y (x - y); rw [add_sub_cancel] at hle
              rcases le_max_iff.mp hle with h | h
              · exact lt_of_lt_of_le hx h
              · exact absurd (lt_of_lt_of_le hx (h.trans hxy)) (not_lt.mpr hexp_lt.le)
            rw [hmsupp x hx, hmsupp y hy]
          · have hx_le : Valued.v x ≤ 1 := not_lt.mp hx
            have hy_le : Valued.v y ≤ 1 := by
              rw [show y = x - (x - y) by ring]
              exact (Valuation.map_sub Valued.v x (x - y)).trans (max_le hx_le (hxy.trans hexp_lt.le))
            have hϖ : ∀ z, Valued.v z ≤ 1 → Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) * z) ≤ WithZero.exp (-1) :=
              fun z hz ↦ by rw [map_mul, New.v_uniformizer]; exact mul_le_of_le_one_right zero_le hz
            simp only [mfun, hk₁_le _ (hϖ x hx_le), hk₁_le _ (hϖ y hy_le)]; congr 1; apply hgconst
            rw [← mul_sub, map_mul, New.v_uniformizer]
            calc WithZero.exp (-1) * Valued.v (x - y)
                ≤ WithZero.exp (-1) * WithZero.exp (-(n₁ : ℤ)) := mul_le_mul_of_nonneg_left hxy zero_le
              _ = WithZero.exp (-((m + 1 + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; dsimp [n₁]; omega
        exact ih mfun (inW_scale hW_inv (New.uniformizer 𝔭) hk₁W) hmne hmsupp hmconst
      · exact ih h hhW hh0 hhsupp hhconst

private lemma inW_ballF_zero {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W) (hb00 : InW W (ballF 𝔭 0 0)) (A : ℤ) :
    InW W (ballF 𝔭 0 A) := by
  have heq : (fun x ↦ ballF 𝔭 0 0 (((New.uniformizer 𝔭 ^ (-A) : (New.LocField 𝔭)ˣ) : New.LocField 𝔭) * x)) = ballF 𝔭 0 A := by
    ext x; simp only [ballF, sub_zero, Units.val_zpow_eq_zpow_val]
    exact if_congr (by rw [v_zpow_mul_le_iff]; simp) rfl rfl
  exact heq ▸ inW_scale hW_inv (New.uniformizer 𝔭 ^ (-A)) hb00

theorem inW_decom {𝔭 : HeightOneSpectrum (𝓞 F)} {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ}
    {W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂)}
    (hW_inv : ∀ g φ, φ ∈ W → rtrans g φ ∈ W) (hb00 : InW W (ballF 𝔭 0 0)) :
    ∀ (d : ℕ) (A B : ℤ) (g : New.LocField 𝔭 → ℂ),
      B - A ≤ d → (∀ x, WithZero.exp (-A) < Valued.v x → g x = 0) →
      (∀ x y, Valued.v (x - y) ≤ WithZero.exp (-B) → g x = g y) → InW W g := by
  intro d; induction d with
  | zero =>
    intro A B g hBA hsupp hconst
    have hAB : WithZero.exp (-A) ≤ WithZero.exp (-B) := WithZero.exp_le_exp.mpr (by omega)
    have heq : g = g 0 • ballF 𝔭 0 A := by
      ext x; by_cases hx : WithZero.exp (-A) < Valued.v x
      · simp [ballF, not_le.mpr hx, hsupp x hx]
      · simp [ballF, not_lt.mp hx, hconst x 0 (by simpa using (not_lt.mp hx).trans hAB)]
    exact heq ▸ inW_smul (g 0) (inW_ballF_zero hW_inv hb00 A)
  | succ d ih =>
    intro A B g hBA hsupp hconst
    by_cases hBA0 : B - A ≤ (d : ℤ)
    · exact ih A B g hBA0 hsupp hconst
    · classical
      have hB_le : WithZero.exp (-B) ≤ WithZero.exp (-(A + 1)) := WithZero.exp_le_exp.mpr (by omega)
      let _ := Fintype.ofFinite (New.ResField 𝔭)
      let xr : New.ResField 𝔭 → New.LocField 𝔭 := fun r ↦
        (New.uniformizer 𝔭 : New.LocField 𝔭) ^ A * (liftRes 𝔭 r : New.LocField 𝔭)
      let piece : New.ResField 𝔭 → New.LocField 𝔭 → ℂ := fun r x ↦
        if Valued.v (x - xr r) ≤ WithZero.exp (-(A + 1)) then g x else 0
      have hdecomp : g = ∑ r : New.ResField 𝔭, piece r := by
        ext x; simp only [Finset.sum_apply, piece]
        by_cases hx : WithZero.exp (-A) < Valued.v x
        · simp [hsupp x hx]
        · have hmul_le : Valued.v ((New.uniformizer 𝔭 : New.LocField 𝔭) ^ (-A) * x) ≤ 1 := by
            rw [← WithZero.exp_zero, ← neg_zero, v_zpow_mul_le_iff]; simpa using not_lt.mp hx
          obtain ⟨r₀, hr₀, huniq⟩ := exists_unique_liftRes hmul_le
          have hiff : ∀ r : New.ResField 𝔭, Valued.v (x - xr r) ≤ WithZero.exp (-(A + 1)) ↔ r = r₀ := fun r ↦ by
            have heq : (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (-A) * (x - xr r) =
                (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (-A) * x - (liftRes 𝔭 r : New.LocField 𝔭) := by
              simp only [xr, mul_sub, ← mul_assoc, ← zpow_add₀ (New.uniformizer 𝔭).ne_zero, neg_add_cancel, zpow_zero, one_mul]
            constructor
            · intro hr; apply huniq r; rw [← heq, v_zpow_mul_le_iff]; simpa [show (1 : ℤ) - -A = A + 1 by ring] using hr
            · rintro rfl; rw [show A + 1 = 1 - -A by ring, ← v_zpow_mul_le_iff, heq]; exact hr₀
          simp_rw [hiff]; simp [Finset.sum_ite_eq']
      rw [hdecomp]
      refine inW_sum Finset.univ piece fun r _ ↦ ?_
      let h : New.LocField 𝔭 → ℂ := fun y ↦ piece r (y + xr r)
      have hhW : InW W h := by
        refine ih (A + 1) B h (by omega)
          (fun y hy ↦ by simp only [h, piece, add_sub_cancel_right, not_le.mpr hy, ↓reduceIte]) fun y₁ y₂ hy ↦ ?_
        simp only [h, piece, add_sub_cancel_right]
        by_cases hy₁ : Valued.v y₁ ≤ WithZero.exp (-(A + 1))
        · have hy₂ : Valued.v y₂ ≤ WithZero.exp (-(A + 1)) := by
            rw [show y₂ = y₁ - (y₁ - y₂) by ring]
            exact (Valuation.map_sub Valued.v y₁ (y₁ - y₂)).trans (max_le hy₁ (hy.trans hB_le))
          simp only [hy₁, hy₂, ↓reduceIte]; exact hconst _ _ (by simpa [add_sub_add_right_eq_sub] using hy)
        · have hy₂ : ¬ Valued.v y₂ ≤ WithZero.exp (-(A + 1)) := fun h2 ↦ hy₁ <| by
            rw [show y₁ = y₂ + (y₁ - y₂) by ring]
            exact (Valuation.map_add_le_max' Valued.v y₂ (y₁ - y₂)).trans (max_le h2 (hy.trans hB_le))
          simp only [hy₁, hy₂, ↓reduceIte]
      exact (show piece r = fun x ↦ h (x + (-xr r)) from by ext x; simp [h]) ▸ inW_trans hW_inv (-xr r) hhW

end Lib.HilbertModularForms
