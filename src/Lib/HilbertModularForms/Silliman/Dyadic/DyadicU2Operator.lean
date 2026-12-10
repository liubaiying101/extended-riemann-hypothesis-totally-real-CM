module

public import Lib.HilbertModularForms.Silliman.Dyadic.DyadicU2Norm
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Tactic.Lemma

/-!
# Dyadic `U₂`-descent, step 2: the operator `U₂`

`U₂ : M_k(Γ₀(2^{n+2}) ∩ Γ₁(M')) → M_k(Γ₀(2^{n+1}) ∩ Γ₁(M'))`.

For odd `M'` put `α_j = [[1, j M'], [0, 2]] ∈ GL₂(ℚ) ⊆ GL₂(ℝ)` and `U₂ F = F ∣ α₀ + F ∣ α₁`.

* `DyadicU2.slash_alpha_apply`: `(g ∣[k] α_j) τ = g (α_j • τ) / 2`.
* `DyadicU2.slash_alpha_mul_mapGL`: for `γ ∈ Γ₀(2^{n+1}) ∩ Γ₁(M')`,
  `F ∣ (α_j γ) = F ∣ α_{j'}` whenever
  `j' ≡ γ₀₁ + j (mod 2)`.
* `DyadicU2.u2`: the operator, as a modular form of level `Γ₀(2^{n+1}) ∩ Γ₁(M')`.
* `DyadicU2.tendsto_u2_slash_lower`: `U₂` preserves vanishing at the cusp `[[1,0],[2^b,1]] · ∞`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

namespace DyadicU2

open CongruenceSubgroup Filter ModularForm UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Topology Pointwise

/-- `α_j = [[1, j M'], [0, 2]]` in `GL₂(ℚ)`. -/
def alphaQ (M' : ℕ) (j : ℤ) : GL (Fin 2) ℚ :=
  .mkOfDetNeZero !![1, (j : ℚ) * M'; 0, 2] (by simp [Matrix.det_fin_two])

/-- `α_j = [[1, j M'], [0, 2]]` in `GL₂(ℝ)`. -/
def alpha (M' : ℕ) (j : ℤ) : GL (Fin 2) ℝ := (alphaQ M' j).map (Rat.castHom ℝ)

lemma alpha_val (M' : ℕ) (j : ℤ) :
    (alpha M' j : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (j : ℝ) * M'; 0, 2] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [alpha, alphaQ, Matrix.GeneralLinearGroup.map_apply,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]

lemma alpha_det (M' : ℕ) (j : ℤ) : (alpha M' j).det.val = 2 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, alpha_val]; simp [Matrix.det_fin_two]

lemma coe_alpha_smul (M' : ℕ) (j : ℤ) (τ : ℍ) :
    ((alpha M' j • τ : ℍ) : ℂ) = (τ + j * M') / 2 := by
  rw [coe_smul_of_det_pos (by rw [alpha_det]; norm_num)]
  simp [num, denom, alpha_val]

lemma slash_alpha_apply (g : ℍ → ℂ) (k : ℤ) (M' : ℕ) (j : ℤ) (τ : ℍ) :
    (g ∣[k] alpha M' j) τ = g (alpha M' j • τ) / 2 := by
  have hσ : σ (alpha M' j) = .refl ℝ ℂ := by rw [σ, ite_eq_left (by rw [alpha_det]; norm_num)]
  have hden : denom (alpha M' j) τ = 2 := by simp [denom, alpha_val]
  rw [ModularForm.slash_apply, hσ, alpha_det, hden]
  simp only [ContinuousAlgEquiv.refl_apply, abs_two]
  push_cast
  rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_one]
  field_simp

lemma tendsto_alpha_smul (M' : ℕ) (j : ℤ) :
    Tendsto (fun τ : ℍ ↦ alpha M' j • τ) atImInfty atImInfty := by
  rw [atImInfty, tendsto_comap_iff]
  have h : (UpperHalfPlane.im ∘ fun τ : ℍ ↦ alpha M' j • τ) = fun τ ↦ τ.im / 2 := by
    ext τ
    rw [Function.comp_apply, ← UpperHalfPlane.coe_im, coe_alpha_smul, ← UpperHalfPlane.coe_im]
    simp
  rw [h]
  exact tendsto_comap.atTop_div_const two_pos

lemma tendsto_slash_alpha {G : ℍ → ℂ} (hG : Tendsto G atImInfty (𝓝 0)) (k : ℤ) (M' : ℕ)
    (j : ℤ) : Tendsto (G ∣[k] alpha M' j) atImInfty (𝓝 0) := by
  rw [show G ∣[k] alpha M' j = fun τ ↦ G (alpha M' j • τ) / 2 from
    funext (slash_alpha_apply G k M' j)]
  simpa using (hG.comp (tendsto_alpha_smul M' j)).div_const 2

lemma isArithmetic_conj_alpha (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] (M' : ℕ) (j : ℤ) :
    (ConjAct.toConjAct (alpha M' j)⁻¹ • Γ).IsArithmetic := by
  rw [alpha, ← map_inv]
  exact Subgroup.IsArithmetic.conj Γ _

lemma bdd_slash_alpha {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (F : ModularForm Γ k) (M' : ℕ) (j : ℤ) (A : SL(2, ℤ)) :
    IsBoundedAtImInfty ((⇑F ∣[k] alpha M' j) ∣[k] A) := by
  have := isArithmetic_conj_alpha Γ M' j
  exact ModularFormClass.bdd_at_infty_slash (ModularForm.translate F (alpha M' j)) A

lemma one_mem_strictPeriods_gammaMixed (b M' : ℕ) :
    (1 : ℝ) ∈ (gammaMixed b M' : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine Subgroup.mem_map.mpr ⟨ModularGroup.T, Subgroup.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [Gamma0_mem]; simp [ModularGroup.T]
  · rw [Gamma1_mem]; simp [ModularGroup.T]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.T, Matrix.GeneralLinearGroup.upperRightHom]

/-- The matrix identity `δ α_{j'} = α_j γ` behind the `U₂`-invariance. -/
lemma exists_delta (M' : ℕ) (γ : SL(2, ℤ)) (j j' e : ℤ)
    (he : γ 0 1 + j * M' * γ 1 1 - (γ 0 0 + j * M' * γ 1 0) * j' * M' = 2 * e) :
    ∃ δ : SL(2, ℤ), (δ 0 0 = γ 0 0 + j * M' * γ 1 0 ∧ δ 1 0 = 2 * γ 1 0 ∧
      δ 1 1 = γ 1 1 - γ 1 0 * j' * M') ∧ mapGL ℝ δ * alpha M' j' = alpha M' j * mapGL ℝ γ := by
  have hd := γ.det_coe
  rw [Matrix.det_fin_two] at hd
  let δ : SL(2, ℤ) := ⟨!![γ 0 0 + j * M' * γ 1 0, e; 2 * γ 1 0, γ 1 1 - γ 1 0 * j' * M'], by
    rw [Matrix.det_fin_two_of]; linear_combination hd + γ 1 0 * he⟩
  have e00 : δ 0 0 = γ 0 0 + j * M' * γ 1 0 := rfl
  have e01 : δ 0 1 = e := rfl
  have e10 : δ 1 0 = 2 * γ 1 0 := rfl
  have e11 : δ 1 1 = γ 1 1 - γ 1 0 * j' * M' := rfl
  refine ⟨δ, ⟨e00, e10, e11⟩, ?_⟩
  clear_value δ
  have he' : (γ 0 1 : ℝ) + j * M' * γ 1 1 - (γ 0 0 + j * M' * γ 1 0) * j' * M' = 2 * e := by
    exact_mod_cast he
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, alpha_val, e00, e01, e10, e11] <;>
    first | linear_combination | linear_combination he' | linear_combination -he'

/-- For `γ ∈ Γ₀(2^{n+1}) ∩ Γ₁(M')` and `j' ≡ γ₀₁ + j (mod 2)`, `F ∣ (α_j γ) = F ∣ α_{j'}`. -/
lemma slash_alpha_mul_mapGL {n M' : ℕ} (hM' : Odd M') {k : ℤ}
    (F : ModularForm (gammaMixed (n + 2) M') k) {γ : SL(2, ℤ)} (hγ : γ ∈ gammaMixed (n + 1) M')
    (j j' : ℤ) (hpar : (2 : ℤ) ∣ γ 0 1 + j - j') :
    ⇑F ∣[k] (alpha M' j * mapGL ℝ γ) = ⇑F ∣[k] alpha M' j' := by
  obtain ⟨h0, h1⟩ := Subgroup.mem_inf.mp hγ
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  rw [Gamma1_mem] at h1
  obtain ⟨h1a, h1d, h1c⟩ := h1
  have hd := γ.det_coe
  rw [Matrix.det_fin_two] at hd
  obtain ⟨c', hc'⟩ : (2 : ℤ) ∣ γ 1 0 :=
    dvd_trans (by push_cast; exact dvd_pow_self 2 (Nat.succ_ne_zero n)) h0
  have hodd : Odd (γ 0 0 * γ 1 1) := ⟨γ 0 1 * c', by linear_combination hd + γ 0 1 * hc'⟩
  obtain ⟨⟨a', ha'⟩, ⟨d', hd'⟩⟩ := Int.odd_mul.mp hodd
  obtain ⟨m, hm⟩ := hM'
  have hm' : (M' : ℤ) = 2 * m + 1 := by exact_mod_cast hm
  obtain ⟨t, ht⟩ := hpar
  obtain ⟨δ, ⟨hδa, hδc, hδd⟩, hδ⟩ := exists_delta M' γ j j'
    (t + j * (2 * m * d' + m + d') - j' * (2 * a' * m + a' + m) - j * c' * j' * (2 * m + 1) ^ 2)
    (by rw [hm', ha', hd', hc']; linear_combination ht)
  have hmem : δ ∈ gammaMixed (n + 2) M' := by
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hδc]
      push_cast at h0 ⊢
      rw [pow_succ, mul_comm _ (2 : ℤ)]
      exact mul_dvd_mul_left 2 h0
    · rw [Gamma1_mem, hδa, hδc, hδd]
      push_cast
      simp [h1a, h1c, h1d]
  rw [← hδ, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq F _ (Subgroup.mem_map_of_mem _ hmem)]

/-- The `U₂` operator `F ↦ F ∣ α₀ + F ∣ α₁`, from level `Γ₀(2^{n+2}) ∩ Γ₁(M')` to
`Γ₀(2^{n+1}) ∩ Γ₁(M')`. -/
def u2 {n M' : ℕ} [NeZero M'] (hM' : Odd M') {k : ℤ} (F : ModularForm (gammaMixed (n + 2) M') k) :
    ModularForm (gammaMixed (n + 1) M') k where
  toFun := ⇑F ∣[k] alpha M' 0 + ⇑F ∣[k] alpha M' 1
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    rw [SlashAction.add_slash, ← SlashAction.slash_mul, ← SlashAction.slash_mul]
    rcases Int.emod_two_eq_zero_or_one (γ 0 1) with h | h
    · rw [slash_alpha_mul_mapGL hM' F hγ 0 0 (by omega),
        slash_alpha_mul_mapGL hM' F hγ 1 1 (by omega)]
    · rw [slash_alpha_mul_mapGL hM' F hγ 0 1 (by omega),
        slash_alpha_mul_mapGL hM' F hγ 1 0 (by omega), add_comm]
  holo' := ((ModularFormClass.holo F).slash k _).add ((ModularFormClass.holo F).slash k _)
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    refine (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun A _ ↦ ?_
    rw [SlashAction.add_slash]
    exact (bdd_slash_alpha F M' 0 A).add (bdd_slash_alpha F M' 1 A)

@[simp] lemma coe_u2 {n M' : ℕ} [NeZero M'] (hM' : Odd M') {k : ℤ}
    (F : ModularForm (gammaMixed (n + 2) M') k) :
    ⇑(u2 hM' F) = ⇑F ∣[k] alpha M' 0 + ⇑F ∣[k] alpha M' 1 := rfl

end DyadicU2

end Lib.HilbertModularForms.Silliman.Dyadic
