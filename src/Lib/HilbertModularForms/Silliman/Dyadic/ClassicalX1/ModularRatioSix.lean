module

public import Lib.HilbertModularForms.Geometry.Classical.X1.ModularRatioCusp
import Mathlib.Tactic.Lemma

/-!
# Weight-0 Ratios `f⁶ / E₆^g`, Cusp Expansions, and `ℂ[(J - 1728)⁻¹]` Integrality

Constructs `modularRatioSix N f = f⁶ / E₆^g : FunctionFieldX1 N`, computes its Laurent
`q`-expansion at every cusp `γ • ∞`, proves `orderTop ≥ 0` for all conjugates, and proves
`IsIntegral (ℂ[(J - 1728)⁻¹]) (modularRatioSix N f)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex CongruenceSubgroup Filter
  Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup ModularForm MulOpposite
  OnePoint PowerSeries Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
  TauCeti.RiemannSurface.MeromorphicFunction UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise Topology Manifold

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section E6Helpers

variable (N : ℕ) [NeZero N]

lemma qExpansion_E6_coeff_zero {m : ℕ} (hm : m ≠ 0) :
    (qExpansion (m : ℝ) ⇑E₆).coeff 0 = 1 := by
  have hm1 : qExpansion (m * (1 : ℝ)) ⇑E₆ =
      (PowerSeries.expand m hm) (qExpansion 1 ⇑E₆) :=
    TauCeti.qExpansion_nat_mul one_ne_zero (Nat.pos_of_ne_zero hm)
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
      (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL)
  rw [mul_one] at hm1
  rw [hm1, ← mul_zero m, PowerSeries.coeff_expand_mul, TauCeti.ModularForm.qExpansion_E₆_eq,
    PowerSeries.coeff_map]
  simp

lemma qExpansion_E6_ne_zero : (qExpansion N ⇑E₆ : LaurentSeries ℂ) ≠ 0 := by
  have hc0 : (qExpansion N ⇑E₆ : LaurentSeries ℂ).coeff 0 = 1 := by
    rw [PowerSeries.coeff_coe]; exact qExpansion_E6_coeff_zero (NeZero.ne N)
  intro h0; rw [h0, HahnSeries.coeff_zero] at hc0; exact zero_ne_one hc0

private lemma qExpansion_N_eq_expand {k : ℤ} (F : ModularForm 𝒮ℒ k) :
    qExpansion (N : ℝ) ⇑F = (PowerSeries.expand N (NeZero.ne N)) (qExpansion 1 ⇑F) := by
  have hm1 : qExpansion (N * (1 : ℝ)) ⇑F =
      (PowerSeries.expand N (NeZero.ne N)) (qExpansion 1 ⇑F) :=
    TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
      (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL)
  simpa using hm1

lemma qExpansion_E4_cube_sub_1728_discriminant :
    (qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ 3 -
        1728 * (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) =
      (qExpansion N ⇑E₆ : LaurentSeries ℂ) ^ 2 := by
  have h1 := TauCeti.ModularForm.qExpansion_discriminant_eq_E₄_cube_sub_E₆_sq
  have hrel : 1728 * qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      qExpansion 1 ⇑E₄ ^ 3 - qExpansion 1 ⇑E₆ ^ 2 := by
    rw [ModularFormClass.coe_modularForm, CuspForm.coe_discriminant, h1, Algebra.smul_def,
      ← mul_assoc, show (1728 : ℂ⟦X⟧) = algebraMap ℂ ℂ⟦X⟧ 1728 from rfl, ← map_mul]
    have hmul : (1728 : ℂ) * (1728 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    rw [hmul, map_one, one_mul]
  have hexp := congrArg (PowerSeries.expand N (NeZero.ne N)) hrel
  simp only [map_mul, map_ofNat, map_sub, map_pow, ← qExpansion_N_eq_expand N] at hexp
  have hexpL := congrArg (HahnSeries.ofPowerSeries ℤ ℂ : PowerSeries ℂ →+* LaurentSeries ℂ) hexp
  simp only [map_mul, map_ofNat, map_sub, map_pow] at hexpL
  linear_combination -hexpL

end E6Helpers

section ModularRatioSix

variable (N : ℕ) [NeZero N]

private lemma isWeakForm_modularForm_local {k : ℤ} (f : ModularForm (Gamma1 N) k) :
    IsWeakForm (CongruenceSubgroup.Gamma N) k f where
  mdifferentiable := f.holo'
  slash_eq γ hγ := f.slash_action_eq' _ (Subgroup.mem_map.mpr ⟨γ, Gamma_le_Gamma1 N hγ, rfl⟩)
  exists_isBigO_exp g := ⟨0, by
    have hb : ((f : ℍ → ℂ) ∣[k] mapGL ℝ g) =O[atImInfty] (1 : ℍ → ℝ) :=
      f.bdd_at_cusps' (isCusp_sl2z_smul_infty N g) (mapGL ℝ g) rfl
    exact hb.trans (Asymptotics.isBigO_of_le atImInfty fun τ ↦ by simp)⟩

omit [NeZero N] in
private lemma isWeakForm_SL_local {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    IsWeakForm (CongruenceSubgroup.Gamma N) k f where
  mdifferentiable := f.holo'
  slash_eq γ _ := f.slash_action_eq' _ ⟨γ, rfl⟩
  exists_isBigO_exp g := by
    have hcusp : IsCusp ((mapGL ℝ g) • (∞ : OnePoint ℝ)) 𝒮ℒ := by
      have h0 : IsCusp (∞ : OnePoint ℝ) (mapGL ℝ).range :=
        (mapGL ℝ).range.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL
      have h1 := h0.smul (mapGL ℝ g)
      have hG : ConjAct.toConjAct (mapGL ℝ g) • (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
        ext x; constructor
        · rintro ⟨y, ⟨sy, rfl⟩, rfl⟩
          exact ⟨g * sy * g⁻¹, by simp [ConjAct.smul_def, map_mul, map_inv]⟩
        · rintro ⟨sx, rfl⟩
          refine ⟨mapGL ℝ (g⁻¹ * sx * g), ⟨_, rfl⟩, ?_⟩
          simp [ConjAct.smul_def, map_mul, map_inv, mul_assoc]
      rwa [hG] at h1
    have hb : ((f : ℍ → ℂ) ∣[k] mapGL ℝ g) =O[atImInfty] (1 : ℍ → ℝ) :=
      f.bdd_at_cusps' hcusp (mapGL ℝ g) rfl
    exact ⟨0, hb.trans (Asymptotics.isBigO_of_le atImInfty fun τ ↦ by simp)⟩

private lemma mul_slash_SL_local {k₁ k₂ : ℤ} (f₁ f₂ : ℍ → ℂ) (g : SL(2, ℤ)) :
    (f₁ * f₂) ∣[k₁ + k₂] g = (f₁ ∣[k₁] g) * (f₂ ∣[k₂] g) := by
  rw [ModularForm.SL_slash, ModularForm.SL_slash, ModularForm.SL_slash, ModularForm.mul_slash]
  simp

private lemma isWeakForm_mul_local {Γ : Subgroup SL(2, ℤ)} {k₁ k₂ : ℤ} {f₁ f₂ : ℍ → ℂ}
    (h₁ : IsWeakForm Γ k₁ f₁) (h₂ : IsWeakForm Γ k₂ f₂) :
    IsWeakForm Γ (k₁ + k₂) (f₁ * f₂) where
  mdifferentiable := h₁.mdifferentiable.mul h₂.mdifferentiable
  slash_eq γ hγ := by rw [mul_slash_SL_local, h₁.slash_eq γ hγ, h₂.slash_eq γ hγ]
  exists_isBigO_exp g := by
    obtain ⟨C₁, hC₁⟩ := h₁.exists_isBigO_exp g
    obtain ⟨C₂, hC₂⟩ := h₂.exists_isBigO_exp g
    refine ⟨C₁ + C₂, ?_⟩
    rw [mul_slash_SL_local]
    exact (hC₁.mul hC₂).trans
      (Asymptotics.isBigO_of_le atImInfty fun τ ↦ by simp [← Real.exp_add, add_mul])

private lemma isWeakForm_pow_local {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
    (hf : IsWeakForm Γ k f) (n : ℕ) : IsWeakForm Γ (n * k) (f ^ n) := by
  induction n with
  | zero =>
    have h1 : IsWeakForm Γ 0 1 :=
      { mdifferentiable := fun _ ↦ mdifferentiableAt_const
        slash_eq := fun γ _ ↦ by
          ext τ; simp [ModularForm.SL_slash, ModularForm.slash_def, UpperHalfPlane.σ]
        exists_isBigO_exp := fun g ↦ ⟨0, by
          have heq : (1 : ℍ → ℂ) ∣[(0 : ℤ)] g = 1 := by
            ext τ; simp [ModularForm.SL_slash, ModularForm.slash_def, UpperHalfPlane.σ]
          rw [heq]; exact Asymptotics.isBigO_of_le atImInfty fun τ ↦ by simp⟩ }
    simpa using h1
  | succ n ih =>
    have hmul := isWeakForm_mul_local ih hf
    simpa [pow_succ, add_mul, one_mul] using hmul

lemma modularNumSixWf {g : ℕ} (f : ModularForm (Gamma1 N) (g : ℤ)) :
    IsWeakForm (CongruenceSubgroup.Gamma N) (12 * g : ℤ)
      (fun τ ↦ (f τ) ^ 6 * (E₆ τ) ^ g) := by
  have h6 : IsWeakForm (CongruenceSubgroup.Gamma N) (6 * g : ℤ) (⇑f ^ 6) := by
    have hpow := isWeakForm_pow_local (isWeakForm_modularForm_local N f) 6
    convert hpow using 1
  have hE6 : IsWeakForm (CongruenceSubgroup.Gamma N) (6 * g : ℤ) (⇑E₆ ^ g) := by
    have hpow := isWeakForm_pow_local (isWeakForm_SL_local N E₆) g
    rw [mul_comm]; exact hpow
  have hmul := isWeakForm_mul_local h6 hE6
  convert hmul using 1; ring

def modularNumSixMero {g : ℕ} (f : ModularForm (Gamma1 N) (g : ℤ)) :
    MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  (isWeakForm_zero_div (modularNumSixWf N f) (modularDenWf N g)
    (fun τ ↦ pow_ne_zero g (discriminant_ne_zero τ))).meromorphicFunction

lemma modularNumSixMero_mem_holomorphicSubalgebra {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) :
    modularNumSixMero N f ∈
      holomorphicSubalgebra (Set.range (ofQuotient (Γ := (CongruenceSubgroup.Gamma N).map sl2zToPSL2R))) := by
  rw [mem_holomorphicSubalgebra, Set.forall_mem_range]
  intro p
  induction p using Quotient.inductionOn with | h τ =>
  rw [modularNumSixMero, IsWeakForm.meromorphicFunction_ofQuotient_mk]
  exact WithTop.coe_ne_top

lemma modularNumSixMero_mem_X1 {g : ℕ} (f : ModularForm (Gamma1 N) (g : ℤ)) :
    modularNumSixMero N f ∈ FunctionFieldX1 N := by
  rintro ⟨_, ⟨γ, hγ, rfl⟩⟩
  refine meromorphicFunction_ext fun z ↦ ?_
  change (unop (modularFunctionAction N γ) (modularNumSixMero N f)) (ofQuotient ⟦z⟧) =
    (modularNumSixMero N f) (ofQuotient ⟦z⟧)
  rw [modularFunctionAction_apply_ofQuotient, modularNumSixMero,
    IsWeakForm.meromorphicFunction_ofQuotient_mk,
    IsWeakForm.meromorphicFunction_ofQuotient_mk]
  have hfγ := f.slash_action_eq' _ (Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩)
  have hEγ := E₆.slash_action_eq' _ ⟨γ, rfl⟩
  have hΔγ := (CuspForm.discriminant : ModularForm 𝒮ℒ 12).slash_action_eq' _ ⟨γ, rfl⟩
  have hden : denom (mapGL ℝ γ) z ≠ 0 := denom_ne_zero _ z
  have hf_eq : f (γ • z) = f z * denom (mapGL ℝ γ) z ^ (g : ℤ) := by
    rw [slash_eval_SL (k := (g : ℤ)) (F := f) (γ := γ) z]; exact congrArg (· * _) (congrFun hfγ z)
  have hE_eq : E₆ (γ • z) = E₆ z * denom (mapGL ℝ γ) z ^ (6 : ℤ) := by
    rw [slash_eval_SL (k := 6) (F := E₆) (γ := γ) z]; exact congrArg (· * _) (congrFun hEγ z)
  have hΔ_eq : discriminant (γ • z) = discriminant z * denom (mapGL ℝ γ) z ^ (12 : ℤ) := by
    rw [slash_eval_SL (k := 12) (F := discriminant) (γ := γ) z]
    exact congrArg (· * _)
      (congrFun ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).slash_action_eq' _ ⟨γ, rfl⟩) z)
  congr 1; simp only [hf_eq, hE_eq, hΔ_eq, mul_pow]
  have hpow : (denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 6 * (denom (mapGL ℝ γ) z ^ (6 : ℤ)) ^ g =
      (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hden]
    congr 1; push_cast; ring
  have hΔg : (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g ≠ 0 := pow_ne_zero g (zpow_ne_zero 12 hden)
  calc (f z ^ 6 * (denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 6) *
        (E₆ z ^ g * (denom (mapGL ℝ γ) z ^ (6 : ℤ)) ^ g) /
        (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g)
      = (f z ^ 6 * E₆ z ^ g) *
          ((denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 6 * (denom (mapGL ℝ γ) z ^ (6 : ℤ)) ^ g) /
          (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g) := by ring
    _ = f z ^ 6 * E₆ z ^ g / discriminant z ^ g := by rw [hpow, mul_div_mul_right _ _ hΔg]

abbrev JMeromorphic :
    MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  Subgroup.compactifiedQuotientComap
    (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    ModularGroup.jMeromorphicFunction

/-- Weight-0 meromorphic modular function `f⁶ / E₆^g ∈ ℂ(X₁(N))`. -/
def modularRatioSix {g : ℕ} (f : ModularForm (Gamma1 N) (g : ℤ)) : FunctionFieldX1 N :=
  ⟨modularNumSixMero N f / (JMeromorphic N - algebraMap ℂ _ 1728) ^ g,
    div_mem (modularNumSixMero_mem_X1 N f)
      (pow_mem (sub_mem (fun ⟨_, ⟨γ, _, rfl⟩⟩ ↦
          unop_modularFunctionAction_compactifiedQuotientComap γ ModularGroup.jMeromorphicFunction)
        (algebraMap_mem _ _)) g)⟩

lemma laurentQExpansion_JMeromorphic (_hN : 4 ≤ N)
    (D : ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CuspDatum) (hw : D.width = N)
    (h_J : ∀ z : ℍ, (JMeromorphic N).finitePart (ofQuotient ⟦D.scaling⁻¹ • z⟧) =
      E₄ z ^ 3 / discriminant z) :
    laurentQExpansion D (JMeromorphic N) =
      (qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ 3 /
        (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) := by
  have hperN : (N : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]; exact ⟨(N : ℤ), by simp⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hE := ModularFormClass.analyticAt_cuspFunction_zero E₄ hNp hperN
  have hΔ := ModularFormClass.analyticAt_cuspFunction_zero
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12) hNp hperN
  have hE3 : AnalyticAt ℂ (cuspFunction N ((⇑E₄ : ℍ → ℂ) ^ 3)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hE.continuousAt 3]; exact hE.pow 3
  rw [laurentQExpansion_apply, hw]; simp_rw [h_J]
  change UpperHalfPlane.laurentQExpansion N
      ((⇑E₄ : ℍ → ℂ) ^ 3 / ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12)) = _
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_div hE3.meromorphicAt hΔ.meromorphicAt,
    TauCeti.UpperHalfPlane.laurentQExpansion_pow hE.meromorphicAt 3,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hE,
    TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ]

lemma laurentQExpansion_cusp_ratioSix_aux (hN : 4 ≤ N) {g : ℕ}
    (M_num : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
    (D : ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CuspDatum) (hw : D.width = N)
    {F : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction N F) 0)
    (h_num : ∀ z : ℍ, M_num.finitePart (ofQuotient ⟦D.scaling⁻¹ • z⟧) =
      F z ^ 6 * E₆ z ^ g / discriminant z ^ g)
    (h_J : ∀ z : ℍ, (JMeromorphic N).finitePart (ofQuotient ⟦D.scaling⁻¹ • z⟧) =
      E₄ z ^ 3 / discriminant z) :
    laurentQExpansion D (M_num / (JMeromorphic N - algebraMap ℂ _ 1728) ^ g) =
      (qExpansion N F : LaurentSeries ℂ) ^ 6 / (qExpansion N ⇑E₆ : LaurentSeries ℂ) ^ g := by
  have hperN : (N : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]; exact ⟨(N : ℤ), by simp⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hE6 := ModularFormClass.analyticAt_cuspFunction_zero E₆ hNp hperN
  have hΔ := ModularFormClass.analyticAt_cuspFunction_zero
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12) hNp hperN
  have hE6_ne := qExpansion_E6_ne_zero N
  have hΔ_ne := qExpansion_discriminant_ne_zero N
  have hF6 : AnalyticAt ℂ (cuspFunction N (F ^ 6)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hF.continuousAt 6]; exact hF.pow 6
  have hE6g : AnalyticAt ℂ (cuspFunction N ((⇑E₆ : ℍ → ℂ) ^ g)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hE6.continuousAt g]; exact hE6.pow g
  have hΔg : AnalyticAt ℂ
      (cuspFunction N ((⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : ℍ → ℂ) ^ g)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hΔ.continuousAt g]; exact hΔ.pow g
  have hnum_an : AnalyticAt ℂ (cuspFunction N (F ^ 6 * (⇑E₆ : ℍ → ℂ) ^ g)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hF6.continuousAt hE6g.continuousAt]; exact hF6.mul hE6g
  have hnum_exp : laurentQExpansion D M_num =
      (qExpansion N F : LaurentSeries ℂ) ^ 6 * (qExpansion N ⇑E₆ : LaurentSeries ℂ) ^ g /
        (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) ^ g := by
    rw [laurentQExpansion_apply, hw]; simp_rw [h_num]
    change UpperHalfPlane.laurentQExpansion N
        ((F ^ 6 * (⇑E₆ : ℍ → ℂ) ^ g) /
          (⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : ℍ → ℂ) ^ g) = _
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_div hnum_an.meromorphicAt hΔg.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_mul hF6.meromorphicAt hE6g.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hF.meromorphicAt 6,
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hE6.meromorphicAt g,
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hΔ.meromorphicAt g,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hF,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hE6,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ]
  have hJ_exp := laurentQExpansion_JMeromorphic N hN D hw h_J
  have hJsub : laurentQExpansion D (JMeromorphic N - algebraMap ℂ _ 1728) =
      (qExpansion N ⇑E₆ : LaurentSeries ℂ) ^ 2 /
        (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) := by
    rw [map_sub, AlgHomClass.commutes, map_ofNat, hJ_exp,
      ← qExpansion_E4_cube_sub_1728_discriminant N]
    field_simp [hΔ_ne]
  rw [map_div₀, map_pow, hnum_exp, hJsub, div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero g hΔ_ne), ← pow_mul,
    show 2 * g = g + g by omega, pow_add, ← div_div,
    mul_div_cancel_right₀ _ (pow_ne_zero g hE6_ne)]

lemma modularNumSixMero_finitePart_slash {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) (γ : SL(2, ℤ)) (z : ℍ) :
    (modularNumSixMero N f).finitePart (ofQuotient ⟦γ • z⟧) =
      ((⇑f ∣[(g : ℤ)] mapGL ℝ γ) z) ^ 6 * E₆ z ^ g / discriminant z ^ g := by
  have hmk := congrArg (fun p : OnePoint ℂ ↦ (OnePoint.affineChart p : ℂ))
    (IsWeakForm.meromorphicFunction_ofQuotient_mk
      (isWeakForm_zero_div (modularNumSixWf N f) (modularDenWf N g)
        (fun τ ↦ pow_ne_zero g (discriminant_ne_zero τ))) (γ • z))
  have hmk' : (modularNumSixMero N f).finitePart (ofQuotient ⟦γ • z⟧) =
      f (γ • z) ^ 6 * E₆ (γ • z) ^ g / discriminant (γ • z) ^ g := by
    rw [MeromorphicFunction.finitePart_def]; exact hmk.trans (by simp)
  rw [hmk']
  have hf_eq := slash_eval_SL (k := (g : ℤ)) (F := f) (γ := γ) z
  have hE_eq : E₆ (γ • z) = E₆ z * denom (mapGL ℝ γ) z ^ (6 : ℤ) := by
    rw [slash_eval_SL (k := 6) (F := E₆) (γ := γ) z]
    exact congrArg (· * _) (congrFun (E₆.slash_action_eq' _ ⟨γ, rfl⟩) z)
  have hΔ_eq : discriminant (γ • z) = discriminant z * denom (mapGL ℝ γ) z ^ (12 : ℤ) := by
    rw [slash_eval_SL (k := 12) (F := discriminant) (γ := γ) z]
    exact congrArg (· * _)
      (congrFun ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).slash_action_eq' _ ⟨γ, rfl⟩) z)
  have hden : denom (mapGL ℝ γ) z ≠ 0 := denom_ne_zero _ z
  rw [hf_eq, hE_eq, hΔ_eq]; simp only [mul_pow]
  have hpow : (denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 6 * (denom (mapGL ℝ γ) z ^ (6 : ℤ)) ^ g =
      (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hden]
    congr 1; push_cast; ring
  have hΔg : (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g ≠ 0 := pow_ne_zero g (zpow_ne_zero 12 hden)
  calc ((⇑f ∣[(g : ℤ)] mapGL ℝ γ) z ^ 6 * (denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 6) *
        (E₆ z ^ g * (denom (mapGL ℝ γ) z ^ (6 : ℤ)) ^ g) /
        (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g)
      = ((⇑f ∣[(g : ℤ)] mapGL ℝ γ) z ^ 6 * E₆ z ^ g) *
          ((denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 6 * (denom (mapGL ℝ γ) z ^ (6 : ℤ)) ^ g) /
          (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g) := by ring
    _ = (⇑f ∣[(g : ℤ)] mapGL ℝ γ) z ^ 6 * E₆ z ^ g / discriminant z ^ g := by
        rw [hpow, mul_div_mul_right _ _ hΔg]

lemma JMeromorphic_finitePart_slash (hN : 4 ≤ N) (γ : SL(2, ℤ)) (z : ℍ) :
    (JMeromorphic N).finitePart (ofQuotient ⟦γ • z⟧) = E₄ z ^ 3 / discriminant z := by
  rw [finitePart_J_ofQuotient N hN (γ • z)]
  have hE_eq : E₄ (γ • z) = E₄ z * denom (mapGL ℝ γ) z ^ (4 : ℤ) := by
    rw [slash_eval_SL (k := 4) (F := E₄) (γ := γ) z]
    exact congrArg (· * _) (congrFun (E₄.slash_action_eq' _ ⟨γ, rfl⟩) z)
  have hΔ_eq : discriminant (γ • z) = discriminant z * denom (mapGL ℝ γ) z ^ (12 : ℤ) := by
    rw [slash_eval_SL (k := 12) (F := discriminant) (γ := γ) z]
    exact congrArg (· * _)
      (congrFun ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).slash_action_eq' _ ⟨γ, rfl⟩) z)
  have hden : denom (mapGL ℝ γ) z ≠ 0 := denom_ne_zero _ z
  rw [hE_eq, hΔ_eq, mul_pow]
  have hden12 : (denom (mapGL ℝ γ) z ^ (4 : ℤ)) ^ 3 = denom (mapGL ℝ γ) z ^ (12 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul]; norm_num
  rw [hden12, mul_div_mul_right _ _ (zpow_ne_zero 12 hden)]

omit [NeZero N] in
lemma conj_T_mem_Gamma1 (γ : SL(2, ℤ)) :
    γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹ ∈ Gamma1 N := by
  refine Gamma_le_Gamma1 N ?_
  refine (Gamma_normal N).conj_mem _ ?_ γ
  rw [Gamma_mem, ModularGroup.coe_T_zpow]; simp

/-- Exact `q`-expansion of `modularRatioSix N f` at `cuspDatumGamma N γ`. -/
theorem laurentQExpansion_cusp_modularRatioSix (hN : 4 ≤ N) {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) (γ : SL(2, ℤ)) :
    laurentQExpansion (cuspDatumGamma N γ) (modularRatioSix N f).1 =
      (qExpansion N (⇑f ∣[(g : ℤ)] mapGL ℝ γ) : LaurentSeries ℂ) ^ 6 /
        (qExpansion N ⇑E₆ : LaurentSeries ℂ) ^ g := by
  have hFN := analyticAt_cuspFunction_slash f γ ⟨N, NeZero.pos N⟩ (conj_T_mem_Gamma1 N γ)
  refine laurentQExpansion_cusp_ratioSix_aux N hN (modularNumSixMero N f) (cuspDatumGamma N γ)
    (cuspDatumGamma_width N γ) hFN (fun z ↦ ?_) (fun z ↦ ?_)
  · rw [cuspDatumGamma_scaling, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    exact modularNumSixMero_finitePart_slash N f γ z
  · rw [cuspDatumGamma_scaling, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    exact JMeromorphic_finitePart_slash N hN γ z

/-- Exact `q`-expansion of `modularRatioSix N f` at `∞`. -/
theorem laurentQExpansion_infty_modularRatioSix (hN : 4 ≤ N) {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) :
    laurentQExpansion (cuspDatumInftyGamma N) (modularRatioSix N f).1 =
      (qExpansion N ⇑f : LaurentSeries ℂ) ^ 6 / (qExpansion N ⇑E₆ : LaurentSeries ℂ) ^ g := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hper1 : (N : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff]
    refine Subgroup.mem_map.mpr ⟨ModularGroup.T ^ (N : ℤ), ?_, ?_⟩
    · rw [Gamma1_mem, ModularGroup.coe_T_zpow]; simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom]
  refine laurentQExpansion_cusp_ratioSix_aux N hN (modularNumSixMero N f) (cuspDatumInftyGamma N)
    (cuspDatumInftyGamma_width N) (ModularFormClass.analyticAt_cuspFunction_zero f hNp hper1)
    (fun z ↦ ?_) (fun z ↦ ?_)
  · rw [cuspDatumInftyGamma_scaling, inv_one, one_smul]
    have h1 := modularNumSixMero_finitePart_slash N f 1 z
    simpa [ModularForm.SL_slash] using h1
  · rw [cuspDatumInftyGamma_scaling, inv_one, one_smul]
    simpa using JMeromorphic_finitePart_slash N hN 1 z

end ModularRatioSix

end Lib.HilbertModularForms.Geometry.Classical.X1
