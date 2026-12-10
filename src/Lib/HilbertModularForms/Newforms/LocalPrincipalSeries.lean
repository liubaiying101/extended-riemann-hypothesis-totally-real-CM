module

public import Lib.HilbertModularForms.Newforms.LocalPrincipalSeriesHelpers
import Lib.HilbertModularForms.Newforms.LocalPrincipalSeriesBall
import Mathlib.Tactic.TypeStar

/-!
# Unramified local characters and irreducibility of `LocalPrincipalSeries`

Constructs `unramifiedLocChar 𝔭 α` with `μ₁(ϖ_𝔭) = α`, re-exports
`localPrincipalSeries_rightTranslate_mem`, and establishes irreducibility of
`LocalPrincipalSeries 𝔭 μ₁ μ₂` for `μ₁` unramified, `μ₂` continuous, and
`μ₁(ϖ_𝔭) / μ₂(ϖ_𝔭) ≠ q_𝔭^{±1}`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- The unramified character `F_𝔭ˣ →* ℂˣ` sending `New.uniformizer 𝔭` to `α`. -/
def unramifiedLocChar (𝔭 : HeightOneSpectrum (𝓞 F)) (α : ℂˣ) : (New.LocField 𝔭)ˣ →* ℂˣ where
  toFun x := α ^ (- WithZero.log (Valued.v (x : New.LocField 𝔭)))
  map_one' := by simp
  map_mul' x y := by
    have hx : Valued.v (x : New.LocField 𝔭) ≠ 0 := by simp
    have hy : Valued.v (y : New.LocField 𝔭) ≠ 0 := by simp
    rw [Units.val_mul, map_mul, WithZero.log_mul hx hy, neg_add, zpow_add]

theorem unramifiedLocChar_uniformizer (𝔭 : HeightOneSpectrum (𝓞 F)) (α : ℂˣ) :
    unramifiedLocChar 𝔭 α (New.uniformizer 𝔭) = α := by
  simp [unramifiedLocChar, New.v_uniformizer]

theorem isUnramifiedLocChar_unramifiedLocChar (𝔭 : HeightOneSpectrum (𝓞 F)) (α : ℂˣ) :
    IsUnramifiedLocChar 𝔭 (unramifiedLocChar 𝔭 α) := by
  intro u
  have hv : Valued.v ((u : New.LocInt 𝔭) : New.LocField 𝔭) = 1 := by
    have hle : Valued.v ((u : New.LocInt 𝔭) : New.LocField 𝔭) ≤ 1 := u.1.2
    have hinv : Valued.v (((u⁻¹ : (New.LocInt 𝔭)ˣ) : New.LocInt 𝔭) : New.LocField 𝔭) ≤ 1 :=
      (u⁻¹).1.2
    have h1 : ((u : New.LocInt 𝔭) : New.LocField 𝔭) *
        (((u⁻¹ : (New.LocInt 𝔭)ˣ) : New.LocInt 𝔭) : New.LocField 𝔭) = 1 := by
      have : (u : New.LocInt 𝔭) * (u⁻¹ : (New.LocInt 𝔭)ˣ) = 1 := Units.mul_inv u
      exact_mod_cast congrArg Subtype.val this
    have hmul : Valued.v ((u : New.LocInt 𝔭) : New.LocField 𝔭) *
        Valued.v (((u⁻¹ : (New.LocInt 𝔭)ˣ) : New.LocInt 𝔭) : New.LocField 𝔭) = 1 := by
      rw [← map_mul, h1, map_one]
    refine le_antisymm hle ?_
    calc (1 : WithZero (Multiplicative ℤ))
        = Valued.v ((u : New.LocInt 𝔭) : New.LocField 𝔭) *
            Valued.v (((u⁻¹ : (New.LocInt 𝔭)ˣ) : New.LocInt 𝔭) : New.LocField 𝔭) := hmul.symm
      _ ≤ Valued.v ((u : New.LocInt 𝔭) : New.LocField 𝔭) * 1 :=
            mul_le_mul_of_nonneg_left hinv zero_le
      _ = Valued.v ((u : New.LocInt 𝔭) : New.LocField 𝔭) := mul_one _
  simp [unramifiedLocChar, hv]

/-- When `μ₁` is unramified, `μ₂` is continuous, and `μ₁(ϖ) / μ₂(ϖ) ≠ q^{±1}`, no nonzero element
of `LocalPrincipalSeries 𝔭 μ₁ μ₂` is fixed by all of `SL₂(F_𝔭)`, and every nonzero `GL₂`-invariant
submodule contains a nonzero vector vanishing at `1`. -/
theorem localPrincipalSeries_ker_eval_one_irreducible (𝔭 : HeightOneSpectrum (𝓞 F))
    {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ} (hμ₁ : IsUnramifiedLocChar 𝔭 μ₁)
    (hμ₂ : Continuous μ₂)
    (hnondeg : (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠ (New.FinPlace.q 𝔭 : ℂ) ∧
      (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠ (New.FinPlace.q 𝔭 : ℂ)⁻¹)
    (W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂))
    (hW_inv : ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (φ : LocalPrincipalSeries 𝔭 μ₁ μ₂),
      φ ∈ W → (⟨fun x ↦ φ.1 (x * g), localPrincipalSeries_rightTranslate_mem 𝔭 μ₁ μ₂ g φ.2⟩ :
        LocalPrincipalSeries 𝔭 μ₁ μ₂) ∈ W)
    (hW_ne : W ≠ ⊥) :
    ∃ φ : LocalPrincipalSeries 𝔭 μ₁ μ₂, φ ∈ W ∧ φ.1 1 = 0 ∧ φ ≠ 0 := by
  have _ := hμ₁
  have _ := hμ₂
  by_contra! hno
  obtain ⟨ψ, hψW, hψne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  have hψ1 : ψ.1 1 ≠ 0 := fun h0 ↦ hψne (hno ψ hψW h0)
  let φ₀ : LocalPrincipalSeries 𝔭 μ₁ μ₂ := (ψ.1 1)⁻¹ • ψ
  have hφ₀W : φ₀ ∈ W := W.smul_mem _ hψW
  have hφ₀1 : φ₀.1 1 = 1 := by simp [φ₀, inv_mul_cancel₀ hψ1]
  have hφ₀_mul : ∀ x g : GL (Fin 2) (New.LocField 𝔭), φ₀.1 (x * g) = φ₀.1 x * φ₀.1 g := by
    intro x g
    let δ : LocalPrincipalSeries 𝔭 μ₁ μ₂ := rtrans g φ₀ - (φ₀.1 g) • φ₀
    have hδW : δ ∈ W := W.sub_mem (hW_inv g φ₀ hφ₀W) (W.smul_mem _ hφ₀W)
    have hδ1 : δ.1 1 = 0 := by simp [δ, rtrans, hφ₀1]
    have hδ0 : δ = 0 := hno δ hδW hδ1
    have hδx := congrArg (fun f : LocalPrincipalSeries 𝔭 μ₁ μ₂ ↦ f.1 x) hδ0
    simp only [δ, rtrans, Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, sub_eq_zero] at hδx
    rw [hδx, mul_comm]
  let ϖ := New.uniformizer 𝔭
  have hur0 : Matrix.GeneralLinearGroup.upperRightHom (0 : New.LocField 𝔭) = 1 :=
    Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hdiag : ∀ a d : (New.LocField 𝔭)ˣ,
      φ₀.1 (TauCeti.diagGL ![a, d]) =
        (μ₁ a : ℂ) * (μ₂ d : ℂ) * ((locAbsVal 𝔭 (a * d⁻¹) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    intro a d
    simpa [hur0, hφ₀1] using φ₀.2.2 a d 0 1
  have hconj : φ₀.1 (TauCeti.diagGL ![1, ϖ]) = φ₀.1 (TauCeti.diagGL ![ϖ, 1]) := by
    rw [← wMat_mul_diagGL_mul_inv (K := New.LocField 𝔭) ϖ 1, hφ₀_mul, hφ₀_mul]
    have hwinv : φ₀.1 (wMat _) * φ₀.1 (wMat _)⁻¹ = 1 := by
      rw [← hφ₀_mul, mul_inv_cancel, hφ₀1]
    calc φ₀.1 (wMat _) * φ₀.1 (TauCeti.diagGL ![ϖ, 1]) * φ₀.1 (wMat _)⁻¹
        = (φ₀.1 (wMat _) * φ₀.1 (wMat _)⁻¹) * φ₀.1 (TauCeti.diagGL ![ϖ, 1]) := by ring
      _ = φ₀.1 (TauCeti.diagGL ![ϖ, 1]) := by rw [hwinv, one_mul]
  rw [hdiag 1 ϖ, hdiag ϖ 1] at hconj
  have hval : locAbsVal 𝔭 ϖ = (New.FinPlace.q 𝔭 : ℝ)⁻¹ := by
    simp [locAbsVal, ϖ, New.v_uniformizer]
  have hval_inv : locAbsVal 𝔭 ϖ⁻¹ = (New.FinPlace.q 𝔭 : ℝ) := by
    rw [locAbsVal_inv, hval, inv_inv]
  simp only [map_one, Units.val_one, inv_one, one_mul, mul_one, hval, hval_inv] at hconj
  set q : ℝ := (New.FinPlace.q 𝔭 : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr (New.FinPlace.q_pos (w := 𝔭))
  have hq_half_ne : ((q⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (inv_pos.mpr hq_pos) _).ne'
  have hq_eq : (q ^ (1 / 2 : ℝ)) / (q⁻¹ ^ (1 / 2 : ℝ)) = q := by
    rw [Real.inv_rpow hq_pos.le, div_inv_eq_mul, ← Real.rpow_add hq_pos]
    norm_num
  apply hnondeg.1
  have hμ₂_ne : (μ₂ ϖ : ℂ) ≠ 0 := Units.ne_zero _
  rw [div_eq_iff hμ₂_ne]
  calc (μ₁ ϖ : ℂ)
      = ((μ₁ ϖ : ℂ) * ((q⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ)) / ((q⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
          (mul_div_cancel_right₀ _ hq_half_ne).symm
    _ = ((μ₂ ϖ : ℂ) * ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ)) / ((q⁻¹ ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
          rw [← hconj]
    _ = (q : ℂ) * (μ₂ ϖ : ℂ) := by
          rw [mul_div_assoc, ← Complex.ofReal_div, hq_eq, mul_comm]

/-- **Irreducibility of `LocalPrincipalSeries 𝔭 μ₁ μ₂`:** under `μ₁` unramified, `μ₂` continuous,
and `μ₁(ϖ_𝔭) / μ₂(ϖ_𝔭) ≠ q_𝔭^{±1}`, every nonzero `GL₂(F_𝔭)`-right-translation-invariant
`ℂ`-submodule of `LocalPrincipalSeries 𝔭 μ₁ μ₂` equals `⊤`. -/
theorem localPrincipalSeries_irreducible (𝔭 : HeightOneSpectrum (𝓞 F))
    {μ₁ μ₂ : (New.LocField 𝔭)ˣ →* ℂˣ} (hμ₁ : IsUnramifiedLocChar 𝔭 μ₁)
    (hμ₂ : Continuous μ₂)
    (hnondeg : (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠ (New.FinPlace.q 𝔭 : ℂ) ∧
      (μ₁ (New.uniformizer 𝔭) : ℂ) / (μ₂ (New.uniformizer 𝔭) : ℂ) ≠ (New.FinPlace.q 𝔭 : ℂ)⁻¹)
    (W : Submodule ℂ (LocalPrincipalSeries 𝔭 μ₁ μ₂))
    (hW_inv : ∀ (g : GL (Fin 2) (New.LocField 𝔭)) (φ : LocalPrincipalSeries 𝔭 μ₁ μ₂),
      φ ∈ W → (⟨fun x ↦ φ.1 (x * g), localPrincipalSeries_rightTranslate_mem 𝔭 μ₁ μ₂ g φ.2⟩ :
        LocalPrincipalSeries 𝔭 μ₁ μ₂) ∈ W)
    (hW_ne : W ≠ ⊥) :
    W = ⊤ := by
  have hW_inv' : ∀ g φ, φ ∈ W → rtrans g φ ∈ W := hW_inv
  obtain ⟨φ₀, hφ₀W, hφ₀1, hφ₀ne⟩ :=
    localPrincipalSeries_ker_eval_one_irreducible 𝔭 hμ₁ hμ₂ hnondeg W hW_inv hW_ne
  let f₀ : New.LocField 𝔭 → ℂ := fun x ↦ φ₀.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x)
  have hf₀_inW : InW W f₀ := ⟨φ₀, hφ₀W, hφ₀1, fun _ ↦ rfl⟩
  have hf₀_ne : f₀ ≠ 0 := by
    intro h0
    apply hφ₀ne
    refine eq_of_toFunK_eq hφ₀1 (by simp) fun x ↦ ?_
    simpa [f₀] using congrFun h0 x
  obtain ⟨M, k, hM, hk⟩ := toFunK_good φ₀ hφ₀1
  let d : (New.LocField 𝔭)ˣ := (New.uniformizer 𝔭) ^ (-(M : ℤ))
  let f₁ : New.LocField 𝔭 → ℂ := fun x ↦ f₀ (d.val * x)
  have hd_val : (d : New.LocField 𝔭) = (New.uniformizer 𝔭 : New.LocField 𝔭) ^ (-(M : ℤ)) := by
    simp [d]
  have hf₁_inW : InW W f₁ := inW_scale hW_inv' d hf₀_inW
  have hf₁_ne : f₁ ≠ 0 := by
    intro h0
    apply hf₀_ne
    ext x
    have h1 := congrFun h0 (d⁻¹.val * x)
    simpa [f₁, ← mul_assoc] using h1
  have hf₁_supp : ∀ x, 1 < Valued.v x → f₁ x = 0 := by
    intro x hx
    apply hM (d.val * x)
    rw [map_mul, hd_val, v_uniformizer_zpow, neg_neg]
    have hexp_pos : (0 : WithZero (Multiplicative ℤ)) < WithZero.exp (M : ℤ) :=
      WithZero.zero_lt_coe _
    simpa using mul_lt_mul_of_pos_left hx hexp_pos
  have hf₁_const : ∀ x y, Valued.v (x - y) ≤ WithZero.exp (-((k + M : ℕ) : ℤ)) → f₁ x = f₁ y := by
    intro x y hxy
    apply hk (d.val * x) (d.val * y)
    rw [← mul_sub, hd_val, v_zpow_mul_le_iff]
    simpa [sub_neg_eq_add, Nat.cast_add] using hxy
  have hb00 : InW W (ballF 𝔭 0 0) := by
    rcases inW_step4 hW_inv' (k + M) f₁ hf₁_inW hf₁_ne hf₁_supp hf₁_const with h | h
    · exact h
    · exact inW_ball00_of_f1 hμ₁ hμ₂ hnondeg.2 hW_inv' h
  obtain ⟨φb, hφbW, -, hφb_eq⟩ := id hb00
  have hur0 : Matrix.GeneralLinearGroup.upperRightHom (0 : New.LocField 𝔭) = 1 :=
    Units.ext <| Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  let φ₁ : LocalPrincipalSeries 𝔭 μ₁ μ₂ := rtrans (wMat _) φb
  have hφ₁W : φ₁ ∈ W := hW_inv' (wMat _) φb hφbW
  have hφ₁1 : φ₁.1 1 = 1 := by
    have h0 := hφb_eq 0
    simp only [hur0, mul_one, ballF, sub_self, map_zero, neg_zero, WithZero.exp_zero,
      zero_le, ↓reduceIte] at h0
    simpa [φ₁, rtrans] using h0
  rw [eq_top_iff]
  intro ψ _
  let ψ' : LocalPrincipalSeries 𝔭 μ₁ μ₂ := ψ - (ψ.1 1) • φ₁
  have hψ'1 : ψ'.1 1 = 0 := by simp [ψ', hφ₁1]
  obtain ⟨M', k', hM', hk'⟩ := toFunK_good ψ' hψ'1
  let g : New.LocField 𝔭 → ℂ := fun x ↦ ψ'.1 (wMat _ * Matrix.GeneralLinearGroup.upperRightHom x)
  have hg_inW : InW W g := inW_decom hW_inv' hb00 (k' + M') (-(M' : ℤ)) (k' : ℤ) g
    (by simp) (fun x hx ↦ hM' x (by simpa using hx)) hk'
  obtain ⟨φ', hφ'W, hφ'1, hφ'_eq⟩ := hg_inW
  have hψ'W : ψ' ∈ W := by
    rw [← eq_of_toFunK_eq hφ'1 hψ'1 hφ'_eq]
    exact hφ'W
  have hψ_eq : ψ = ψ' + (ψ.1 1) • φ₁ := by simp [ψ']
  rw [hψ_eq]
  exact W.add_mem hψ'W (W.smul_mem _ hφ₁W)

end Lib.HilbertModularForms
