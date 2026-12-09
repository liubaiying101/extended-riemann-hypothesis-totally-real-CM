module

public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Dyadic `U₂`-descent, step 1: the norm from `Γ₁(2^b M')` to `Γ₀(2^b) ∩ Γ₁(M')`

* `DyadicU2.gammaMixed b M' = Γ₀(2^b) ∩ Γ₁(M')`, `DyadicU2.lowerTwoPow b = [[1,0],[2^b,1]]`.
* `DyadicU2.IsGood ιO ϖ h`: `qExpansion 1 h ∈ ιO(1 + ϖ O⟦q⟧)`.
* `DyadicU2.exists_norm_step`: the norm `∏_{Γ'/Γ₁} f ∣ γ` of a `Γ₁(2^b M')` form whose translates
  by `Γ'` are all `ϖ`-good and which vanishes at the cusp `γ_b · ∞` is a `ϖ`-good form on `Γ'`
  vanishing at the same cusp.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

namespace DyadicU2

open CongruenceSubgroup Filter ModularForm UpperHalfPlane Matrix.SpecialLinearGroup
  SlashInvariantForm
open scoped MatrixGroups ModularForm Topology

/-- The level `Γ₀(2^b) ∩ Γ₁(M')`. -/
def gammaMixed (b M' : ℕ) : Subgroup SL(2, ℤ) := Gamma0 (2 ^ b) ⊓ Gamma1 M'

instance (b M' : ℕ) [NeZero M'] : (gammaMixed b M').FiniteIndex := by
  unfold gammaMixed; infer_instance

/-- The lower-triangular matrix `[[1, 0], [2^b, 1]]`. -/
def lowerTwoPow (b : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (2 : ℤ) ^ b, 1], by simp [Matrix.det_fin_two]⟩

section Good

variable {O : Type*} [CommRing O] (ιO : O →+* ℂ) (ϖ : O)

/-- A complex power series is `ϖ`-good if it is the image of a series in `1 + ϖ O⟦q⟧`. -/
def GoodPS (P : PowerSeries ℂ) : Prop :=
  ∃ q : PowerSeries O, q - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧ P = PowerSeries.map ιO q

/-- A function `ℍ → ℂ` is `ϖ`-good if its `q`-expansion (period `1`) is `ϖ`-good. -/
def IsGood (h : ℍ → ℂ) : Prop := GoodPS ιO ϖ (qExpansion 1 h)

variable {ιO ϖ}

lemma goodPS_one : GoodPS ιO ϖ 1 := ⟨1, by simp, by simp⟩

lemma GoodPS.mul {P Q : PowerSeries ℂ} (hP : GoodPS ιO ϖ P) (hQ : GoodPS ιO ϖ Q) :
    GoodPS ιO ϖ (P * Q) := by
  obtain ⟨p, hp, rfl⟩ := hP
  obtain ⟨q, hq, rfl⟩ := hQ
  refine ⟨p * q, ?_, (map_mul _ _ _).symm⟩
  rw [show p * q - 1 = (p - 1) * q + (q - 1) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) hq

end Good

lemma one_mem_strictPeriods_gamma1 (N : ℕ) :
    (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine Subgroup.mem_map.mpr ⟨ModularGroup.T, ?_, ?_⟩
  · rw [Gamma1_mem]; simp [ModularGroup.T]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.T, Matrix.GeneralLinearGroup.upperRightHom]

/-- `Γ₀(N)` normalises `Γ₁(N)`. -/
lemma conj_mem_Gamma1 {N : ℕ} {γ g : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) (hg : g ∈ Gamma1 N) :
    γ * g * γ⁻¹ ∈ Gamma1 N := by
  rw [Gamma0_mem] at hγ
  rw [Gamma1_mem] at hg ⊢
  obtain ⟨hg0, hg1, hg2⟩ := hg
  have hdet : ((γ 0 0 : ℤ) : ZMod N) * (γ 1 1 : ZMod N) = 1 := by
    have h := congrArg (fun x : ℤ ↦ (x : ZMod N)) γ.det_coe
    simp only [Matrix.det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_one, hγ] at h
    simpa using h
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  push_cast
  rw [hγ, hg0, hg1, hg2]
  refine ⟨?_, ?_, ?_⟩ <;> first | linear_combination hdet | ring

lemma gammaMixed_le_Gamma0 {b M' : ℕ} (hM' : Odd M') :
    gammaMixed b M' ≤ Gamma0 (2 ^ b * M') := by
  intro γ hγ
  obtain ⟨h0, h1⟩ := Subgroup.mem_inf.mp hγ
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 ⊢
  rw [Gamma1_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  have hcop : IsCoprime ((2 ^ b : ℕ) : ℤ) (M' : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_left b (Nat.coprime_two_left.mpr hM'))
  exact_mod_cast hcop.mul_dvd (by exact_mod_cast h0) h1.2.2

/-- The translate `f ∣[k] γ` of a `Γ₁(N)`-form by `γ ∈ Γ₀(N)`, as a `Γ₁(N)`-form. -/
def slashForm {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 N) : ModularForm (Gamma1 N) k where
  toFun := ⇑f ∣[k] γ
  slash_action_eq' := by
    rintro _ ⟨g, hg, rfl⟩
    change (⇑f ∣[k] γ) ∣[k] g = ⇑f ∣[k] γ
    have hf : ⇑f ∣[k] (γ * g * γ⁻¹) = ⇑f := by
      rw [SL_slash]
      exact SlashInvariantFormClass.slash_action_eq f _
        (Subgroup.mem_map_of_mem _ (conj_mem_Gamma1 hγ hg))
    rw [← SlashAction.slash_mul, show γ * g = γ * g * γ⁻¹ * γ by group, SlashAction.slash_mul, hf]
  holo' := (ModularFormClass.holo f).slash k (mapGL ℝ γ)
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    refine (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun A _ ↦ ?_
    rw [← SlashAction.slash_mul]
    exact ModularFormClass.bdd_at_infty_slash f (γ * A)

@[simp] lemma coe_slashForm {N : ℕ} [NeZero N] {k : ℤ} (f : ModularForm (Gamma1 N) k)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) : ⇑(slashForm f γ hγ) = ⇑f ∣[k] γ := rfl

/-- A finite product of `ϖ`-good `Γ₁(N)`-forms is `ϖ`-good. -/
lemma isGood_prod {O : Type*} [CommRing O] {ιO : O →+* ℂ} {ϖ : O} {N : ℕ} [NeZero N]
    {ι : Type*} (s : Finset ι) (φ : ι → ℍ → ℂ)
    (hφ : ∀ i, ∃ (w : ℤ) (G : ModularForm (Gamma1 N) w), ⇑G = φ i ∧ IsGood ιO ϖ (φ i)) :
    IsGood ιO ϖ (∏ i ∈ s, φ i) := by
  classical
  have h1 := one_mem_strictPeriods_gamma1 N
  suffices ∃ (w : ℤ) (G : ModularForm (Gamma1 N) w), ⇑G = ∏ i ∈ s, φ i ∧
      IsGood ιO ϖ (∏ i ∈ s, φ i) from this.choose_spec.choose_spec.2
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, by simp, ?_⟩
    simpa [IsGood, qExpansion_one] using (goodPS_one : GoodPS ιO ϖ 1)
  | @insert a s ha ih =>
    obtain ⟨w, G, hG, hgood⟩ := ih
    obtain ⟨w', G', hG', hgood'⟩ := hφ a
    refine ⟨w' + w, G'.mul G, ?_, ?_⟩
    · rw [Finset.prod_insert ha, ModularForm.coe_mul, hG, hG']
    · have hq := ModularForm.qExpansion_mul one_pos h1 G' G
      rw [ModularForm.coe_mul, hG, hG'] at hq
      rw [Finset.prod_insert ha, IsGood, hq]
      exact hgood'.mul hgood

lemma boundedAtFilter_prod {ι : Type*} (s : Finset ι) (φ : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, BoundedAtFilter atImInfty (φ i)) :
    BoundedAtFilter atImInfty (∏ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_boundedAtFilter atImInfty (1 : ℂ)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Norm step**: from `Γ₁(2^b M')` to `Γ₀(2^b) ∩ Γ₁(M')`. -/
theorem exists_norm_step {O : Type*} [CommRing O] {ιO : O →+* ℂ} {ϖ : O}
    {b M' : ℕ} (hM'odd : Odd M') {k : ℕ} (hk : 1 ≤ k)
    (f : ModularForm (Gamma1 (2 ^ b * M')) (k : ℤ))
    (hgood : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 (2 ^ b) → γ ∈ Gamma1 M' →
      IsGood ιO ϖ (⇑f ∣[(k : ℤ)] γ))
    (htend : Tendsto (⇑f ∣[(k : ℤ)] mapGL ℝ (lowerTwoPow b)) atImInfty (𝓝 0)) :
    ∃ (k₁ : ℕ) (_ : 1 ≤ k₁) (F : ModularForm (gammaMixed b M') (k₁ : ℤ)),
      IsGood ιO ϖ ⇑F ∧ Tendsto (⇑F ∣[(k₁ : ℤ)] mapGL ℝ (lowerTwoPow b)) atImInfty (𝓝 0) := by
  classical
  have hM0 : M' ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hM'odd
  have : NeZero (2 ^ b * M') := ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) hM0⟩
  have : NeZero M' := ⟨hM0⟩
  let ℋ : Subgroup (GL (Fin 2) ℝ) := gammaMixed b M'
  let 𝒢 : Subgroup (GL (Fin 2) ℝ) := Gamma1 (2 ^ b * M')
  let Q := ℋ ⧸ 𝒢.subgroupOf ℋ
  let : Fintype Q := Fintype.ofFinite Q
  have hφ : ∀ q : Q, ∃ γ : SL(2, ℤ), γ ∈ gammaMixed b M' ∧
      quotientFunc f q = ⇑f ∣[(k : ℤ)] γ := by
    intro q
    induction q using Quotient.inductionOn with
    | h r =>
      obtain ⟨γ, hγ, hγr⟩ := Subgroup.mem_map.mp r.property
      refine ⟨γ⁻¹, inv_mem hγ, ?_⟩
      rw [quotientFunc_mk, ← hγr, ← map_inv]
      rfl
  have hcoe : ⇑(ModularForm.norm ℋ f) = ∏ q : Q, quotientFunc f q := rfl
  set n := Nat.card Q with hn_def
  have hn : n ≠ 0 := Nat.card_pos.ne'
  refine ⟨k * n, Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) hn),
    ModularForm.mcast (Nat.cast_mul k n).symm (ModularForm.norm ℋ f), ?_, ?_⟩
  · change IsGood ιO ϖ ⇑(ModularForm.norm ℋ f)
    rw [hcoe]
    refine isGood_prod (N := 2 ^ b * M') _ _ fun q ↦ ?_
    obtain ⟨γ, hγ, hq⟩ := hφ q
    refine ⟨k, slashForm f γ (gammaMixed_le_Gamma0 hM'odd hγ), by rw [coe_slashForm, hq], ?_⟩
    rw [hq]
    exact hgood γ (Subgroup.mem_inf.mp hγ).1 (Subgroup.mem_inf.mp hγ).2
  · change Tendsto (⇑(ModularForm.norm ℋ f) ∣[((k * n : ℕ) : ℤ)] _) _ _
    have hcard : ((k * n : ℕ) : ℤ) = (k : ℤ) * (Finset.univ : Finset Q).card := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; push_cast; rfl
    have hdet : |(mapGL ℝ (lowerTwoPow b)).det.val| = 1 := by simp
    rw [hcoe, hcard, ModularForm.prod_slash, hdet, one_zpow, one_smul,
      ← Finset.mul_prod_erase Finset.univ
        (fun q ↦ quotientFunc f q ∣[(k : ℤ)] mapGL ℝ (lowerTwoPow b)) (Finset.mem_univ ⟦1⟧)]
    refine Filter.ZeroAtFilter.mul_boundedAtFilter ?_ (boundedAtFilter_prod _ _ fun q _ ↦ ?_)
    · have h1 : quotientFunc f (⟦1⟧ : Q) ∣[(k : ℤ)] mapGL ℝ (lowerTwoPow b) =
          ⇑f ∣[(k : ℤ)] mapGL ℝ (lowerTwoPow b) := by simp [quotientFunc_mk]
      rw [h1]
      exact htend
    · obtain ⟨γ, -, hq⟩ := hφ q
      have h := ModularFormClass.bdd_at_infty_slash f (γ * lowerTwoPow b)
      rw [SlashAction.slash_mul] at h
      rw [hq]
      exact h

end DyadicU2

end Lib.HilbertModularForms.Silliman.Dyadic
