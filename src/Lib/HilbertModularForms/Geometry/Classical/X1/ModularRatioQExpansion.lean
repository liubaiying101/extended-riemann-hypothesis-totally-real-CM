module

public import Lib.HilbertModularForms.Geometry.Classical.X1.TateQExpansionBridge
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.QExpansion

/-!
# Weight-0 Ratios `f⁴ / E₄^g` and `q`-Expansion Compatibility at `∞`

Constructs:
- `modularRatio N f : FunctionFieldX1 N` (and `algebraicModularRatio` in `Frac(Γ(Y₁(N)_ℂ))`)
  representing `f⁴ / E₄^g` for any classical modular form `f ∈ M_g(Γ₁(N), ℂ)`.
- `laurentQExpansion_cusp_ratio_aux`: general `q`-expansion formula on any cusp datum of width `N`.
- `laurentQExpansion_infty_modularRatio`: exact `q`-expansion `(qExpansion_∞ f)⁴ / (qExpansion_∞ E₄)^g`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex CongruenceSubgroup Filter
  Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup ModularForm MulOpposite
  OnePoint PowerSeries Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
  TauCeti.RiemannSurface.MeromorphicFunction UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise Topology Manifold

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section WeakFormHelpers

lemma isCusp_sl2z_smul_infty (N : ℕ) [NeZero N] (g : SL(2, ℤ)) :
    IsCusp ((mapGL ℝ g) • (∞ : OnePoint ℝ)) (Gamma1 N) := by
  let Γ' : Subgroup (GL (Fin 2) ℝ) :=
    ConjAct.toConjAct ((mapGL ℝ g)⁻¹) • (Gamma1 N : Subgroup (GL (Fin 2) ℝ))
  have hmem : Matrix.GeneralLinearGroup.upperRightHom (N : ℝ) ∈ Γ' := by
    let a : SL(2, ℤ) := g * ModularGroup.T ^ (N : ℤ) * g⁻¹
    have haΓ : a ∈ CongruenceSubgroup.Gamma N := by
      refine (Gamma_normal N).conj_mem _ ?_ g
      rw [Gamma_mem, ModularGroup.coe_T_zpow]; simp
    refine ⟨mapGL ℝ a, Subgroup.mem_map.mpr ⟨a, Gamma_le_Gamma1 N haΓ, rfl⟩, ?_⟩
    change (mapGL ℝ g)⁻¹ * mapGL ℝ a * mapGL ℝ g = _
    have ha_eq : g⁻¹ * a * g = ModularGroup.T ^ (N : ℤ) := by dsimp only [a]; group
    rw [← map_inv, ← map_mul, ← map_mul, ha_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.upperRightHom]
  have hcusp : IsCusp (∞ : OnePoint ℝ) Γ' :=
    Γ'.isCusp_of_mem_strictPeriods (Nat.cast_pos.mpr (NeZero.pos N))
      (Subgroup.mem_strictPeriods_iff.mpr hmem)
  have hsmul := hcusp.smul (mapGL ℝ g)
  have hG : ConjAct.toConjAct (mapGL ℝ g) • Γ' = (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) := by
    dsimp only [Γ']
    rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  rwa [hG] at hsmul

private lemma isWeakForm_of_modularForm {N : ℕ} [NeZero N] {k : ℤ}
    (f : ModularForm (Gamma1 N) k) : IsWeakForm (CongruenceSubgroup.Gamma N) k f where
  mdifferentiable := f.holo'
  slash_eq γ hγ := f.slash_action_eq' _ (Subgroup.mem_map.mpr ⟨γ, Gamma_le_Gamma1 N hγ, rfl⟩)
  exists_isBigO_exp g := ⟨0, by
    have hb : ((f : ℍ → ℂ) ∣[k] mapGL ℝ g) =O[atImInfty] (1 : ℍ → ℝ) :=
      f.bdd_at_cusps' (isCusp_sl2z_smul_infty N g) (mapGL ℝ g) rfl
    exact hb.trans (Asymptotics.isBigO_of_le atImInfty fun τ ↦ by simp)⟩

private lemma isWeakForm_of_SL {N : ℕ} {k : ℤ} (f : ModularForm 𝒮ℒ k) :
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

private lemma mul_slash_SL' {k₁ k₂ : ℤ} (f₁ f₂ : ℍ → ℂ) (g : SL(2, ℤ)) :
    (f₁ * f₂) ∣[k₁ + k₂] g = (f₁ ∣[k₁] g) * (f₂ ∣[k₂] g) := by
  rw [ModularForm.SL_slash, ModularForm.SL_slash, ModularForm.SL_slash, ModularForm.mul_slash]
  simp

private lemma isWeakForm_mul {Γ : Subgroup SL(2, ℤ)} {k₁ k₂ : ℤ} {f₁ f₂ : ℍ → ℂ}
    (h₁ : IsWeakForm Γ k₁ f₁) (h₂ : IsWeakForm Γ k₂ f₂) :
    IsWeakForm Γ (k₁ + k₂) (f₁ * f₂) where
  mdifferentiable := h₁.mdifferentiable.mul h₂.mdifferentiable
  slash_eq γ hγ := by rw [mul_slash_SL', h₁.slash_eq γ hγ, h₂.slash_eq γ hγ]
  exists_isBigO_exp g := by
    obtain ⟨C₁, hC₁⟩ := h₁.exists_isBigO_exp g
    obtain ⟨C₂, hC₂⟩ := h₂.exists_isBigO_exp g
    refine ⟨C₁ + C₂, ?_⟩
    rw [mul_slash_SL']
    exact (hC₁.mul hC₂).trans
      (Asymptotics.isBigO_of_le atImInfty fun τ ↦ by simp [← Real.exp_add, add_mul])

private lemma isWeakForm_pow {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {f : ℍ → ℂ}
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
    have hmul := isWeakForm_mul ih hf
    simpa [pow_succ, add_mul, one_mul] using hmul

end WeakFormHelpers

section ModularRatio

variable (N : ℕ) [NeZero N]

lemma modularNumWf {g : ℕ} (f : ModularForm (Gamma1 N) (g : ℤ)) :
    IsWeakForm (CongruenceSubgroup.Gamma N) (12 * g : ℤ)
      (fun τ ↦ (f τ) ^ 4 * (E₄ τ) ^ (2 * g)) := by
  have hmul := isWeakForm_mul
    (isWeakForm_pow (isWeakForm_of_modularForm f) 4)
    (isWeakForm_pow (isWeakForm_of_SL (N := N) E₄) (2 * g))
  convert hmul using 1; push_cast; ring

omit [NeZero N] in
lemma modularDenWf (g : ℕ) :
    IsWeakForm (CongruenceSubgroup.Gamma N) (12 * g : ℤ) (fun τ ↦ (discriminant τ) ^ g) := by
  have hΔ := isWeakForm_pow (isWeakForm_of_SL (N := N)
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12)) g
  have hfn : (fun τ ↦ discriminant τ ^ g) = ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) ^ g := rfl
  rw [hfn]; convert hΔ using 1; ring

def modularNumMero {g : ℕ} (f : ModularForm (Gamma1 N) (g : ℤ)) :
    MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
  (isWeakForm_zero_div (modularNumWf N f) (modularDenWf N g)
    (fun τ ↦ pow_ne_zero g (discriminant_ne_zero τ))).meromorphicFunction

lemma slash_eval_SL {k : ℤ} {F : ℍ → ℂ} {γ : SL(2, ℤ)} (z : ℍ) :
    F (γ • z) = (F ∣[k] mapGL ℝ γ) z * denom (mapGL ℝ γ) z ^ k := by
  have hdet : ((mapGL ℝ γ).det : ℝ) = 1 := by simp
  have hden : denom (mapGL ℝ γ) z ≠ 0 := denom_ne_zero _ z
  rw [ModularForm.slash_def, hdet, abs_one, ofReal_one, one_zpow]
  simp only [UpperHalfPlane.σ, hdet, zero_lt_one, ↓reduceIte, mul_one]
  rw [mul_assoc, ← zpow_add₀ hden, neg_add_cancel, zpow_zero, mul_one]
  rfl

lemma modularNumMero_mem_X1 {g : ℕ} (f : ModularForm (Gamma1 N) (g : ℤ)) :
    modularNumMero N f ∈ FunctionFieldX1 N := by
  rintro ⟨_, ⟨γ, hγ, rfl⟩⟩
  refine meromorphicFunction_ext fun z ↦ ?_
  change (unop (modularFunctionAction N γ) (modularNumMero N f)) (ofQuotient ⟦z⟧) =
    (modularNumMero N f) (ofQuotient ⟦z⟧)
  rw [modularFunctionAction_apply_ofQuotient, modularNumMero,
    IsWeakForm.meromorphicFunction_ofQuotient_mk,
    IsWeakForm.meromorphicFunction_ofQuotient_mk]
  have hfγ := f.slash_action_eq' _ (Subgroup.mem_map.mpr ⟨γ, hγ, rfl⟩)
  have hEγ := E₄.slash_action_eq' _ ⟨γ, rfl⟩
  have hΔγ := (CuspForm.discriminant : ModularForm 𝒮ℒ 12).slash_action_eq' _ ⟨γ, rfl⟩
  have hden : denom (mapGL ℝ γ) z ≠ 0 := denom_ne_zero _ z
  have hf_eq : f (γ • z) = f z * denom (mapGL ℝ γ) z ^ (g : ℤ) := by
    rw [slash_eval_SL (k := (g : ℤ)) (F := f) (γ := γ) z]; exact congrArg (· * _) (congrFun hfγ z)
  have hE_eq : E₄ (γ • z) = E₄ z * denom (mapGL ℝ γ) z ^ (4 : ℤ) := by
    rw [slash_eval_SL (k := 4) (F := E₄) (γ := γ) z]; exact congrArg (· * _) (congrFun hEγ z)
  have hΔ_eq : discriminant (γ • z) = discriminant z * denom (mapGL ℝ γ) z ^ (12 : ℤ) := by
    rw [slash_eval_SL (k := 12) (F := discriminant) (γ := γ) z]
    exact congrArg (· * _) (congrFun hΔγ z)
  congr 1; simp only [hf_eq, hE_eq, hΔ_eq, mul_pow]
  have hpow : (denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 4 *
      (denom (mapGL ℝ γ) z ^ (4 : ℤ)) ^ (2 * g) =
      (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hden]
    congr 1; push_cast; ring
  have hΔg : (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g ≠ 0 := pow_ne_zero g (zpow_ne_zero 12 hden)
  calc (f z ^ 4 * (denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 4) *
        (E₄ z ^ (2 * g) * (denom (mapGL ℝ γ) z ^ (4 : ℤ)) ^ (2 * g)) /
        (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g)
      = ((f z ^ 4 * E₄ z ^ (2 * g)) *
          ((denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 4 *
            (denom (mapGL ℝ γ) z ^ (4 : ℤ)) ^ (2 * g))) /
          (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g) := by ring
    _ = ((f z ^ 4 * E₄ z ^ (2 * g)) * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g) /
          (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g) := by rw [hpow]
    _ = f z ^ 4 * E₄ z ^ (2 * g) / discriminant z ^ g := mul_div_mul_right _ _ hΔg

/-- Weight-0 meromorphic modular function `f⁴ / E₄^g ∈ ℂ(X₁(N))` attached to `f ∈ M_g(Γ₁(N), ℂ)`. -/
def modularRatio {g : ℕ} (f : ModularForm (Gamma1 N) (g : ℤ)) : FunctionFieldX1 N :=
  ⟨modularNumMero N f /
      (Subgroup.compactifiedQuotientComap
        (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        ModularGroup.jMeromorphicFunction) ^ g,
    div_mem (modularNumMero_mem_X1 N f)
      (pow_mem (fun ⟨_, ⟨γ, _, rfl⟩⟩ ↦
        unop_modularFunctionAction_compactifiedQuotientComap γ ModularGroup.jMeromorphicFunction) g)⟩

/-- Algebraic rational function `f⁴ / E₄^g ∈ ℂ(Y₁(N)_ℂ)` via `fracY1ComplexIso`. -/
def algebraicModularRatio (hN : 4 ≤ N) {g : ℕ} (f : ModularForm (Gamma1 N) (g : ℤ)) :
    letI := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
    FractionRing Γ(yOneComplexProd N, ⊤) :=
  let _ := ringAlgebraOfOver ℂ (Limits.prod.fst : yOneComplexProd N ⟶ Spec (.of ℂ))
  (fracY1ComplexIso N hN).symm (modularRatio N f)

end ModularRatio

section QExpansionBridge

variable (N : ℕ) [NeZero N]

lemma finitePart_J_ofQuotient (hN : 4 ≤ N) (z : ℍ) :
    (Subgroup.compactifiedQuotientComap
        (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        ModularGroup.jMeromorphicFunction).finitePart (ofQuotient ⟦z⟧) =
      E₄ z ^ 3 / discriminant z := by
  let elJ : holoY1Subalgebra N :=
    (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).c₄ ^ 3 * tateΔInvH N hN
  let val : holoY1Subalgebra N →+* MeromorphicFunction
      ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    (FunctionFieldX1 N).val.toRingHom.comp (holoY1Subalgebra N).val.toRingHom
  have helJ : val elJ = Subgroup.compactifiedQuotientComap
      (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      ModularGroup.jMeromorphicFunction := by
    dsimp only [elJ]
    rw [map_mul, map_pow, ← WeierstrassCurve.map_c₄
        (W := WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)) val,
      WeierstrassCurve.map_tateNormalForm]
    exact (jMeromorphicFunction_eq_poly hN).symm
  rw [← helJ]
  have hev : (val elJ).finitePart (ofQuotient ⟦z⟧) = holoY1Eval N z elJ := rfl
  rw [hev]
  dsimp only [elJ]
  rw [map_mul, map_pow]
  change (holoY1Eval N z).toRingHom
        (WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)).c₄ ^ 3 *
      holoY1Eval N z (tateΔInvH N hN) = _
  rw [← WeierstrassCurve.map_c₄
      (W := WeierstrassCurve.tateNormalForm (tateAH N hN) (tateBH N hN)) (holoY1Eval N z).toRingHom,
    WeierstrassCurve.map_tateNormalForm,
    show (holoY1Eval N z).toRingHom (tateAH N hN) = _ from holoEval_tateA hN z,
    show (holoY1Eval N z).toRingHom (tateBH N hN) = _ from holoEval_tateB hN z,
    show holoY1Eval N z (tateΔInvH N hN) = _ from holoEval_tateΔInv hN z,
    ← div_eq_mul_inv, ← j_eq_tateNormalForm hN z]
  exact TauCeti.ModularForm.j_apply z

lemma qExpansion_E4_coeff_zero {m : ℕ} (hm : m ≠ 0) :
    (qExpansion (m : ℝ) ⇑E₄).coeff 0 = 1 := by
  have hm1 : qExpansion (m * (1 : ℝ)) ⇑E₄ =
      (PowerSeries.expand m hm) (qExpansion 1 ⇑E₄) :=
    TauCeti.qExpansion_nat_mul one_ne_zero (Nat.pos_of_ne_zero hm)
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
      (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL)
  rw [mul_one] at hm1
  rw [hm1, ← mul_zero m, PowerSeries.coeff_expand_mul, TauCeti.ModularForm.qExpansion_E₄_eq,
    PowerSeries.coeff_map]
  simp

lemma qExpansion_E4_ne_zero : (qExpansion N ⇑E₄ : LaurentSeries ℂ) ≠ 0 := by
  have hc0 : (qExpansion N ⇑E₄ : LaurentSeries ℂ).coeff 0 = 1 := by
    rw [PowerSeries.coeff_coe]; exact qExpansion_E4_coeff_zero (NeZero.ne N)
  intro h0; rw [h0, HahnSeries.coeff_zero] at hc0; exact zero_ne_one hc0

lemma qExpansion_discriminant_ne_zero :
    (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) ≠ 0 := by
  have h1 : qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      TauCeti.tateCurve.Δ.map (Int.castRingHom ℂ) := by
    rw [ModularFormClass.coe_modularForm, CuspForm.coe_discriminant,
      TauCeti.map_tateCurve_Δ_eq_qExpansion_discriminant]
  have hN1 : qExpansion (N * (1 : ℝ)) ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      (PowerSeries.expand N (NeZero.ne N))
        (qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12)) :=
    TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
      (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL)
  rw [mul_one] at hN1
  have hc_nat : (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12)).coeff N = 1 := by
    rw [hN1]
    conv_lhs => arg 1; rw [← mul_one N]
    rw [PowerSeries.coeff_expand_mul, h1, PowerSeries.coeff_map]
    simp [TauCeti.coeff_one_tateCurve_Δ]
  have hc : (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : LaurentSeries ℂ).coeff N = 1 := by
    rw [PowerSeries.coeff_coe]
    exact hc_nat
  intro h0; rw [h0, HahnSeries.coeff_zero] at hc; exact zero_ne_one hc

lemma laurentQExpansion_cusp_ratio_aux {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ))
    (D : ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CuspDatum) (hw : D.width = N)
    {F : ℍ → ℂ} (hF : AnalyticAt ℂ (cuspFunction N F) 0)
    (h_num : ∀ z : ℍ, (modularNumMero N f).finitePart (ofQuotient ⟦D.scaling⁻¹ • z⟧) =
      F z ^ 4 * E₄ z ^ (2 * g) / discriminant z ^ g)
    (h_J : ∀ z : ℍ, (Subgroup.compactifiedQuotientComap
        (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        ModularGroup.jMeromorphicFunction).finitePart (ofQuotient ⟦D.scaling⁻¹ • z⟧) =
      E₄ z ^ 3 / discriminant z) :
    laurentQExpansion D (modularRatio N f).1 =
      (qExpansion N F : LaurentSeries ℂ) ^ 4 / (qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ g := by
  have hperN : (N : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact ⟨(N : ℤ), by simp⟩
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hE := ModularFormClass.analyticAt_cuspFunction_zero E₄ hNp hperN
  have hΔ := ModularFormClass.analyticAt_cuspFunction_zero
    (CuspForm.discriminant : ModularForm 𝒮ℒ 12) hNp hperN
  have hE_ne := qExpansion_E4_ne_zero N
  have hΔ_ne := qExpansion_discriminant_ne_zero N
  have hF4 : AnalyticAt ℂ (cuspFunction N (F ^ 4)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hF.continuousAt 4]
    exact hF.pow 4
  have hE2g : AnalyticAt ℂ (cuspFunction N ((⇑E₄ : ℍ → ℂ) ^ (2 * g))) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hE.continuousAt (2 * g)]
    exact hE.pow (2 * g)
  have hE3 : AnalyticAt ℂ (cuspFunction N ((⇑E₄ : ℍ → ℂ) ^ 3)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hE.continuousAt 3]
    exact hE.pow 3
  have hΔg : AnalyticAt ℂ
      (cuspFunction N ((⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : ℍ → ℂ) ^ g)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hΔ.continuousAt g]
    exact hΔ.pow g
  have hnum_an : AnalyticAt ℂ (cuspFunction N (F ^ 4 * (⇑E₄ : ℍ → ℂ) ^ (2 * g))) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hF4.continuousAt hE2g.continuousAt]
    exact hF4.mul hE2g
  have hnum_exp : laurentQExpansion D (modularNumMero N f) =
      (qExpansion N F : LaurentSeries ℂ) ^ 4 * (qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ (2 * g) /
        (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) ^ g := by
    rw [laurentQExpansion_apply, hw]; simp_rw [h_num]
    change UpperHalfPlane.laurentQExpansion N
        ((F ^ 4 * (⇑E₄ : ℍ → ℂ) ^ (2 * g)) /
          (⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : ℍ → ℂ) ^ g) = _
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_div hnum_an.meromorphicAt hΔg.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_mul hF4.meromorphicAt hE2g.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hF.meromorphicAt 4,
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hE.meromorphicAt (2 * g),
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hΔ.meromorphicAt g,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hF,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hE,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ]
  have hJ_exp : laurentQExpansion D (Subgroup.compactifiedQuotientComap
      (CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      ModularGroup.jMeromorphicFunction) =
      (qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ 3 /
        (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) := by
    rw [laurentQExpansion_apply, hw]; simp_rw [h_J]
    change UpperHalfPlane.laurentQExpansion N
        ((⇑E₄ : ℍ → ℂ) ^ 3 / ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12)) = _
    rw [TauCeti.UpperHalfPlane.laurentQExpansion_div hE3.meromorphicAt hΔ.meromorphicAt,
      TauCeti.UpperHalfPlane.laurentQExpansion_pow hE.meromorphicAt 3,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hE,
      TauCeti.UpperHalfPlane.laurentQExpansion_of_analyticAt hΔ]
  change laurentQExpansion D (modularNumMero N f / _ ^ g) = _
  rw [map_div₀, map_pow, hnum_exp, hJ_exp, div_pow,
    div_div_div_cancel_right₀ (pow_ne_zero g hΔ_ne), ← pow_mul,
    show 3 * g = 2 * g + g by omega, pow_add, ← div_div,
    mul_div_cancel_right₀ _ (pow_ne_zero (2 * g) hE_ne)]

/-- Exact `q`-expansion of `modularRatio N f = f⁴ / E₄^g` at the `∞`-cusp. -/
theorem laurentQExpansion_infty_modularRatio (hN : 4 ≤ N) {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) :
    laurentQExpansion (cuspDatumInftyGamma N) (modularRatio N f).1 =
      (qExpansion N ⇑f : LaurentSeries ℂ) ^ 4 / (qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ g := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hper1 : (N : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff]
    refine Subgroup.mem_map.mpr ⟨ModularGroup.T ^ (N : ℤ), ?_, ?_⟩
    · rw [Gamma1_mem, ModularGroup.coe_T_zpow]; simp
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.upperRightHom]
  refine laurentQExpansion_cusp_ratio_aux N f (cuspDatumInftyGamma N)
    (cuspDatumInftyGamma_width N) (ModularFormClass.analyticAt_cuspFunction_zero f hNp hper1) ?_ ?_
  · intro z
    rw [cuspDatumInftyGamma_scaling, inv_one, one_smul, MeromorphicFunction.finitePart_def]
    have hmk := congrArg (fun p : OnePoint ℂ ↦ (OnePoint.affineChart p : ℂ))
      (IsWeakForm.meromorphicFunction_ofQuotient_mk
        (isWeakForm_zero_div (modularNumWf N f) (modularDenWf N g)
          (fun τ ↦ pow_ne_zero g (discriminant_ne_zero τ))) z)
    refine hmk.trans ?_
    simp
  · intro z
    rw [cuspDatumInftyGamma_scaling, inv_one, one_smul]
    exact finitePart_J_ofQuotient N hN z

end QExpansionBridge

end Lib.HilbertModularForms.Geometry.Classical.X1
