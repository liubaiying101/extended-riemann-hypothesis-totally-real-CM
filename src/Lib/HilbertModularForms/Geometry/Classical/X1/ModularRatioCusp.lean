module

public import Lib.HilbertModularForms.Geometry.Classical.X1.ModularRatioQExpansion
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# General Cusp & Dyadic `γ · ∞` Compatibility for `modularRatio N f`

Proves for any classical modular form `f ∈ M_g(Γ₁(N), ℂ)`, matrix `γ ∈ SL₂(ℤ)`, and cusp width
`w ∣ N` satisfying `γ T^w γ⁻¹ ∈ Γ₁(N)`:
- `cuspDatumGamma N γ`: `CuspDatum` for `Γ(N)` at the cusp `γ • ∞` of width `N`.
- `analyticAt_cuspFunction_slash`: analyticity of `cuspFunction w (f ∣[g] mapGL ℝ γ)` at `0`.
- `laurentQExpansion_cusp_modularRatio`: `q`-expansion compatibility of `modularRatio N f` at
  `cuspDatumGamma N γ`.
- `modularRatio_cusp_value` & `modularRatio_dyadic_cusp_value`: finiteness and exact value
  `(qExpansion w (f ∣[g] mapGL ℝ γ)).coeff 0 ^ 4` at `γ • ∞`, specialized to
  `N = 2^b * M'` (`M'` odd, `5 ≤ M'`), `γ = !![1, 0; 2^b, 1]`, width `M'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex CongruenceSubgroup Filter
  Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup ModularForm MulOpposite
  OnePoint PowerSeries Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
  TauCeti.RiemannSurface.MeromorphicFunction UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise Topology Manifold

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section CuspDatumGamma

variable (N : ℕ) [NeZero N]

lemma sl2zToPSL2R_conj_T_mem_Gamma (N : ℕ) (γ : SL(2, ℤ)) :
    sl2zToPSL2R (γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹) ∈
      (CongruenceSubgroup.Gamma N).map sl2zToPSL2R := by
  refine Subgroup.mem_map.mpr ⟨_, ?_, rfl⟩
  refine (Gamma_normal N).conj_mem _ ?_ γ
  rw [Gamma_mem, ModularGroup.coe_T_zpow]
  simp

private lemma sl2zToPSL2R_conj_T_zpow (N : ℕ) (γ : SL(2, ℤ)) (k : ℤ) :
    (⟨sl2zToPSL2R (γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹),
      sl2zToPSL2R_conj_T_mem_Gamma N γ⟩ ^ k :
      ↥((CongruenceSubgroup.Gamma N).map sl2zToPSL2R)).1 =
      sl2zToPSL2R γ * sl2zToPSL2R (ModularGroup.T ^ (N : ℤ)) ^ k * (sl2zToPSL2R γ)⁻¹ := by
  simp only [Subgroup.coe_zpow, map_mul, map_inv]
  simpa [mul_assoc] using (conj_zpow (i := k) (a := sl2zToPSL2R γ)
    (b := sl2zToPSL2R (ModularGroup.T ^ (N : ℤ))))

/-- Cusp datum for `Γ(N)` at the cusp `γ • ∞` (`γ ∈ SL₂(ℤ)`), of width `N`. -/
def cuspDatumGamma (γ : SL(2, ℤ)) :
    ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CuspDatum where
  cusp := sl2zToPSL2R γ • (∞ : OnePoint ℝ)
  scaling := (sl2zToPSL2R γ)⁻¹
  generator := ⟨sl2zToPSL2R (γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹),
    sl2zToPSL2R_conj_T_mem_Gamma N γ⟩
  width := N
  width_pos := Nat.cast_pos.mpr (NeZero.pos N)
  zpowers_generator := by
    let ΓN := (CongruenceSubgroup.Gamma N).map sl2zToPSL2R
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨k, hk⟩
      rw [MulAction.mem_stabilizer_iff]
      change (⟨x, hx⟩ : ΓN).1 • (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) = _
      rw [← hk, sl2zToPSL2R_conj_T_zpow N γ k, mul_smul, mul_smul, inv_smul_smul,
        ← map_zpow, ← zpow_mul, _root_.TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow,
        Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
    · intro hstab
      change x • (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) = sl2zToPSL2R γ • (∞ : OnePoint ℝ) at hstab
      rcases Subgroup.mem_map.mp hx with ⟨a, haΓ, rfl⟩
      let a' : SL(2, ℤ) := γ⁻¹ * a * γ
      have ha'Γ : a' ∈ CongruenceSubgroup.Gamma N := by
        simpa [a', mul_assoc] using (Gamma_normal N).conj_mem' a haΓ γ
      let y : ↥((CongruenceSubgroup.Gamma N).map sl2zToPSL2R) :=
        ⟨sl2zToPSL2R a', Subgroup.mem_map.mpr ⟨a', ha'Γ, rfl⟩⟩
      have hy_stab : y ∈ MulAction.stabilizer ↥((CongruenceSubgroup.Gamma N).map sl2zToPSL2R)
          (cuspDatumInftyGamma N).cusp := by
        rw [MulAction.mem_stabilizer_iff, cuspDatumInftyGamma_cusp]
        change sl2zToPSL2R a' • (∞ : OnePoint ℝ) = ∞
        simp only [a', map_mul, map_inv, mul_smul]
        rw [hstab, inv_smul_smul]
      rw [← (cuspDatumInftyGamma N).zpowers_generator] at hy_stab
      rcases hy_stab with ⟨k, hk⟩
      refine ⟨k, Subtype.ext ?_⟩
      have hk' := congrArg Subtype.val hk
      simp only [Subgroup.coe_zpow, cuspDatumInftyGamma_generator] at hk'
      have hconj := congrArg (fun p ↦ sl2zToPSL2R γ * p * (sl2zToPSL2R γ)⁻¹) hk'
      simp only [y, a', map_mul, map_inv] at hconj
      change _ = sl2zToPSL2R a
      rw [sl2zToPSL2R_conj_T_zpow N γ k, hconj]
      group
  scaling_mul_generator_mul_inv := by
    simp only [map_mul, map_inv, inv_inv]
    rw [show (sl2zToPSL2R γ)⁻¹ * (sl2zToPSL2R γ * sl2zToPSL2R (ModularGroup.T ^ (N : ℤ)) *
        (sl2zToPSL2R γ)⁻¹) * sl2zToPSL2R γ = sl2zToPSL2R (ModularGroup.T ^ (N : ℤ)) by group]
    exact _root_.TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow N

@[simp] lemma cuspDatumGamma_cusp (γ : SL(2, ℤ)) :
    (cuspDatumGamma N γ).cusp = sl2zToPSL2R γ • (∞ : OnePoint ℝ) := rfl

@[simp] lemma cuspDatumGamma_scaling (γ : SL(2, ℤ)) :
    (cuspDatumGamma N γ).scaling = (sl2zToPSL2R γ)⁻¹ := rfl

@[simp] lemma cuspDatumGamma_width (γ : SL(2, ℤ)) :
    (cuspDatumGamma N γ).width = N := rfl

end CuspDatumGamma

section DyadicMatrix

/-- Explicit dyadic cusp representative `γ = [[1, 0], [2^b, 1]] ∈ SL₂(ℤ)`. -/
def dyadicMatrix (b : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (2 : ℤ) ^ b, 1], by simp [Matrix.det_fin_two]⟩

private lemma dyadicMatrix_inv (b : ℕ) :
    (dyadicMatrix b)⁻¹ = (⟨!![1, 0; -((2 : ℤ) ^ b), 1], by simp [Matrix.det_fin_two]⟩ : SL(2, ℤ)) := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext i j
  change ((!![1, 0; (2 : ℤ) ^ b, 1] * !![1, 0; -((2 : ℤ) ^ b), 1] :
      Matrix (Fin 2) (Fin 2) ℤ)) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma dyadicMatrix_conj_T_mem_Gamma1 (b M' : ℕ) :
    dyadicMatrix b * ModularGroup.T ^ (M' : ℤ) * (dyadicMatrix b)⁻¹ ∈
      Gamma1 (2 ^ b * M') := by
  rw [Gamma1_mem]
  have hmat : ((dyadicMatrix b * ModularGroup.T ^ (M' : ℤ) * (dyadicMatrix b)⁻¹ : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 - (2 : ℤ) ^ b * M', (M' : ℤ); -((2 : ℤ) ^ b * (2 ^ b * M')), 1 + (2 : ℤ) ^ b * M'] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, dyadicMatrix_inv,
      ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dyadicMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hmat]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.of_apply, Matrix.cons_val_zero]
    rw [Int.cast_sub, Int.cast_one, sub_eq_self, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨1, by push_cast; ring⟩
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Int.cast_add, Int.cast_one, add_eq_left, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨1, by push_cast; ring⟩
  · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Int.cast_neg, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨(2 : ℤ) ^ b, by push_cast; ring⟩

end DyadicMatrix

section GeneralCuspQExpansion

private lemma mapGL_T_zpow (w : ℤ) :
    mapGL ℝ (ModularGroup.T ^ w) = Matrix.GeneralLinearGroup.upperRightHom (w : ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom]

lemma mdiff_slash_SL {k : ℤ} {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff (f ∣[k] mapGL ℝ γ) := by
  have heq : (f ∣[k] mapGL ℝ γ) =
      fun τ ↦ f (mapGL ℝ γ • τ) * UpperHalfPlane.denom (mapGL ℝ γ) ↑τ ^ (-k) := by
    ext τ
    have hdet : ((mapGL ℝ γ).det : ℝ) = 1 := by simp
    simp [ModularForm.slash_def, UpperHalfPlane.σ]
  rw [heq]
  exact (hf.comp (UpperHalfPlane.mdifferentiable_smul (by simp))).mul
    (UpperHalfPlane.mdifferentiable_denom_zpow (mapGL ℝ γ) (-k))

lemma periodic_slash_of_conj_T_mem {N : ℕ} [NeZero N] {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) (γ : SL(2, ℤ)) (w : ℕ+)
    (hstab : γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹ ∈ Gamma1 N) :
    Function.Periodic ((f ∣[(g : ℤ)] mapGL ℝ γ) ∘ ↑ofComplex) (w : ℝ) := by
  let U : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.upperRightHom (w : ℝ)
  let F_sif : SlashInvariantForm (Subgroup.zpowers U) (g : ℤ) :=
    { toFun := ⇑f ∣[(g : ℤ)] mapGL ℝ γ
      slash_action_eq' := by
        intro A hA
        have hU : (⇑f ∣[(g : ℤ)] mapGL ℝ γ) ∣[(g : ℤ)] U = ⇑f ∣[(g : ℤ)] mapGL ℝ γ := by
          have hT : U = mapGL ℝ (ModularGroup.T ^ (w : ℤ)) := (mapGL_T_zpow (w : ℤ)).symm
          rw [hT, ← SlashAction.slash_mul, ← map_mul,
            show γ * ModularGroup.T ^ (w : ℤ) =
              (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹) * γ by group,
            map_mul, SlashAction.slash_mul]
          have hmem : (⇑f ∣[(g : ℤ)] mapGL ℝ (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹)) = ⇑f :=
            f.slash_action_eq' _ (Subgroup.mem_map.mpr ⟨_, hstab, rfl⟩)
          rw [hmem]
        rcases Subgroup.mem_zpowers_iff.mp hA with ⟨k, rfl⟩
        clear hA
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [zpow_add, zpow_one, SlashAction.slash_mul]
          change (SlashAction.map (g : ℤ) (U ^ (n : ℤ)) (⇑f ∣[(g : ℤ)] mapGL ℝ γ)) ∣[(g : ℤ)] U = _
          rw [ih]; exact hU
        | pred n ih =>
          have hUinv : (⇑f ∣[(g : ℤ)] mapGL ℝ γ) ∣[(g : ℤ)] U⁻¹ = ⇑f ∣[(g : ℤ)] mapGL ℝ γ := by
            calc (⇑f ∣[(g : ℤ)] mapGL ℝ γ) ∣[(g : ℤ)] U⁻¹
                = ((⇑f ∣[(g : ℤ)] mapGL ℝ γ) ∣[(g : ℤ)] U) ∣[(g : ℤ)] U⁻¹ := by rw [hU]
              _ = (⇑f ∣[(g : ℤ)] mapGL ℝ γ) ∣[(g : ℤ)] (U * U⁻¹) := by
                rw [← SlashAction.slash_mul]
              _ = ⇑f ∣[(g : ℤ)] mapGL ℝ γ := by simp
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, SlashAction.slash_mul]
          change (SlashAction.map (g : ℤ) (U ^ (-n : ℤ)) (⇑f ∣[(g : ℤ)] mapGL ℝ γ)) ∣[(g : ℤ)] U⁻¹ = _
          rw [ih]; exact hUinv }
  exact SlashInvariantFormClass.periodic_comp_ofComplex F_sif
    (Subgroup.mem_strictPeriods_iff.mpr (Subgroup.mem_zpowers U))

lemma analyticAt_cuspFunction_slash {N : ℕ} [NeZero N] {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) (γ : SL(2, ℤ)) (w : ℕ+)
    (hstab : γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹ ∈ Gamma1 N) :
    AnalyticAt ℂ (cuspFunction (w : ℝ) (f ∣[(g : ℤ)] mapGL ℝ γ)) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (Nat.cast_pos.mpr w.pos)
    (periodic_slash_of_conj_T_mem f γ w hstab)
    (mdiff_slash_SL (ModularFormClass.holo f) γ)
    (ModularFormClass.bdd_at_cusps f (isCusp_sl2z_smul_infty N γ) (mapGL ℝ γ) rfl)

theorem laurentQExpansion_cusp_modularRatio {N : ℕ} [NeZero N] (hN : 4 ≤ N) {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) (γ : SL(2, ℤ)) (w : ℕ+) (_hw : (w : ℕ) ∣ N)
    (_hstab : γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹ ∈ Gamma1 N) :
    laurentQExpansion (cuspDatumGamma N γ) (modularRatio N f).1 =
      (qExpansion N (f ∣[(g : ℤ)] mapGL ℝ γ) : LaurentSeries ℂ) ^ 4 /
        (qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ g := by
  have hstabN : γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹ ∈ Gamma1 N := by
    refine Gamma_le_Gamma1 N ?_
    refine (Gamma_normal N).conj_mem _ ?_ γ
    rw [Gamma_mem, ModularGroup.coe_T_zpow]; simp
  let wN : ℕ+ := ⟨N, NeZero.pos N⟩
  have hFN := analyticAt_cuspFunction_slash f γ wN hstabN
  refine laurentQExpansion_cusp_ratio_aux N f (cuspDatumGamma N γ) (cuspDatumGamma_width N γ) hFN ?_ ?_
  · intro z
    rw [cuspDatumGamma_scaling, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul]
    have hmk := congrArg (fun p : OnePoint ℂ ↦ (OnePoint.affineChart p : ℂ))
      (IsWeakForm.meromorphicFunction_ofQuotient_mk
        (isWeakForm_zero_div (modularNumWf N f) (modularDenWf N g)
          (fun τ ↦ pow_ne_zero g (discriminant_ne_zero τ))) (γ • z))
    have hmk' : (modularNumMero N f).finitePart (ofQuotient ⟦γ • z⟧) =
        f (γ • z) ^ 4 * E₄ (γ • z) ^ (2 * g) / discriminant (γ • z) ^ g := by
      rw [MeromorphicFunction.finitePart_def]
      exact hmk.trans (by simp)
    rw [hmk']
    have hf_eq := slash_eval_SL (k := (g : ℤ)) (F := f) (γ := γ) z
    have hE_eq : E₄ (γ • z) = E₄ z * denom (mapGL ℝ γ) z ^ (4 : ℤ) := by
      rw [slash_eval_SL (k := 4) (F := E₄) (γ := γ) z]
      exact congrArg (· * _) (congrFun (E₄.slash_action_eq' _ ⟨γ, rfl⟩) z)
    have hΔ_eq : discriminant (γ • z) = discriminant z * denom (mapGL ℝ γ) z ^ (12 : ℤ) := by
      rw [slash_eval_SL (k := 12) (F := discriminant) (γ := γ) z]
      exact congrArg (· * _)
        (congrFun ((CuspForm.discriminant : ModularForm 𝒮ℒ 12).slash_action_eq' _ ⟨γ, rfl⟩) z)
    have hden : denom (mapGL ℝ γ) z ≠ 0 := denom_ne_zero _ z
    rw [hf_eq, hE_eq, hΔ_eq]
    simp only [mul_pow]
    have hden4 : (denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 4 *
        (denom (mapGL ℝ γ) z ^ (4 : ℤ)) ^ (2 * g) =
        (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ hden]
      congr 1; push_cast; ring
    have hΔg : (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g ≠ 0 := pow_ne_zero g (zpow_ne_zero 12 hden)
    calc ((⇑f ∣[(g : ℤ)] mapGL ℝ γ) z ^ 4 * (denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 4) *
          (E₄ z ^ (2 * g) * (denom (mapGL ℝ γ) z ^ (4 : ℤ)) ^ (2 * g)) /
          (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g)
        = (((⇑f ∣[(g : ℤ)] mapGL ℝ γ) z ^ 4 * E₄ z ^ (2 * g)) *
            ((denom (mapGL ℝ γ) z ^ (g : ℤ)) ^ 4 * (denom (mapGL ℝ γ) z ^ (4 : ℤ)) ^ (2 * g))) /
            (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g) := by ring
      _ = (((⇑f ∣[(g : ℤ)] mapGL ℝ γ) z ^ 4 * E₄ z ^ (2 * g)) *
            (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g) /
            (discriminant z ^ g * (denom (mapGL ℝ γ) z ^ (12 : ℤ)) ^ g) := by rw [hden4]
      _ = (⇑f ∣[(g : ℤ)] mapGL ℝ γ) z ^ 4 * E₄ z ^ (2 * g) / discriminant z ^ g := by
          rw [mul_div_mul_right _ _ hΔg]
  · intro z
    rw [cuspDatumGamma_scaling, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul,
      finitePart_J_ofQuotient N hN (γ • z)]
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
      rw [← zpow_natCast, ← zpow_mul]
      norm_num
    rw [hden12, mul_div_mul_right _ _ (zpow_ne_zero 12 hden)]

private lemma powerSeries_quot_orderTop_nonneg_and_coeff_zero (S₁ S₂ : PowerSeries ℂ)
    (hS2 : S₂.coeff 0 ≠ 0) :
    (0 : WithTop ℤ) ≤ ((S₁ : LaurentSeries ℂ) / (S₂ : LaurentSeries ℂ)).orderTop ∧
      ((S₁ : LaurentSeries ℂ) / (S₂ : LaurentSeries ℂ)).coeff 0 = S₁.coeff 0 / S₂.coeff 0 := by
  have hu : IsUnit S₂ := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hS2)
  let u := hu.unit
  let Q : PowerSeries ℂ := S₁ * (↑u⁻¹ : PowerSeries ℂ)
  have hQ_eq : (S₁ : LaurentSeries ℂ) / (S₂ : LaurentSeries ℂ) = (Q : LaurentSeries ℂ) := by
    have hinv : (S₂ : LaurentSeries ℂ) * ((↑u⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) = 1 := by
      rw [← map_mul, show S₂ * (↑u⁻¹ : PowerSeries ℂ) = 1 from u.mul_inv, map_one]
    rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hinv, ← map_mul]
  rw [hQ_eq]
  constructor
  · by_contra! hlt
    rcases WithTop.lt_iff_exists_coe.mp hlt with ⟨n, hn_eq, hn_neg⟩
    rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at hn_neg
    have hne : ((Q : LaurentSeries ℂ).coeff n) ≠ 0 := HahnSeries.coeff_orderTop_ne hn_eq
    have hzero : ((Q : LaurentSeries ℂ).coeff n) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨k, hk⟩
      rw [Nat.castOrderEmbedding_apply] at hk
      omega
    exact hne hzero
  · simp only [PowerSeries.coeff_coe, lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
    have h0 : S₂.coeff 0 * (↑u⁻¹ : PowerSeries ℂ).coeff 0 = 1 := by
      have hmul : (S₂ * (↑u⁻¹ : PowerSeries ℂ)).coeff 0 = 1 := by
        rw [show S₂ * (↑u⁻¹ : PowerSeries ℂ) = 1 from u.mul_inv]
        simp
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul] using hmul
    have hinv0 : (↑u⁻¹ : PowerSeries ℂ).coeff 0 = (S₂.coeff 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right h0
    have hQ0 : Q.coeff 0 = S₁.coeff 0 * (↑u⁻¹ : PowerSeries ℂ).coeff 0 := by
      simp [Q, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hQ0, hinv0, div_eq_mul_inv]

/-- Finiteness and exact value of `modularRatio N f = f⁴ / E₄^g` at `γ • ∞`. -/
theorem modularRatio_cusp_value {N : ℕ} [NeZero N] (hN : 4 ≤ N) {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) (γ : SL(2, ℤ)) (w : ℕ+) (hw : (w : ℕ) ∣ N)
    (hstab : γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹ ∈ Gamma1 N) :
    (modularRatio N f).1 (ofCusp (cuspDatumGamma N γ).cuspOrbit) ≠ ∞ ∧
      (modularRatio N f).1.finitePart (ofCusp (cuspDatumGamma N γ).cuspOrbit) =
        (qExpansion w (f ∣[(g : ℤ)] mapGL ℝ γ)).coeff 0 ^ 4 := by
  have h_exp := laurentQExpansion_cusp_modularRatio hN f γ w hw hstab
  have hS2 : ((qExpansion N ⇑E₄) ^ g).coeff 0 ≠ 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, qExpansion_E4_coeff_zero (NeZero.ne N), one_pow]
    exact one_ne_zero
  have hpow1 : (qExpansion N (f ∣[(g : ℤ)] mapGL ℝ γ) : LaurentSeries ℂ) ^ 4 =
      ((qExpansion N (f ∣[(g : ℤ)] mapGL ℝ γ) ^ 4 : PowerSeries ℂ) : LaurentSeries ℂ) :=
    (PowerSeries.coe_pow _ 4).symm
  have hpow2 : (qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ g =
      ((qExpansion N ⇑E₄ ^ g : PowerSeries ℂ) : LaurentSeries ℂ) :=
    (PowerSeries.coe_pow _ g).symm
  rw [hpow1, hpow2] at h_exp
  obtain ⟨hord, hcoeff⟩ := powerSeries_quot_orderTop_nonneg_and_coeff_zero
    (qExpansion N (f ∣[(g : ℤ)] mapGL ℝ γ) ^ 4) (qExpansion N ⇑E₄ ^ g) hS2
  rw [← h_exp, Subgroup.CompactifiedQuotient.orderTop_laurentQExpansion,
    MeromorphicFunction.order_nonneg_iff] at hord
  refine ⟨hord, ?_⟩
  rw [← Subgroup.CompactifiedQuotient.laurentQExpansion_coeff_zero_eq_finitePart
      (cuspDatumGamma N γ) hord, h_exp, hcoeff]
  have hden : (qExpansion N ⇑E₄ ^ g).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, qExpansion_E4_coeff_zero (NeZero.ne N), one_pow]
  rw [hden, div_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  let m : ℕ := N / w
  have hm_ne : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hw) w.pos).ne'
  have hNmw : (N : ℝ) = (m : ℝ) * (w : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hw).symm
  have hper_w := periodic_slash_of_conj_T_mem f γ w hstab
  have han_w := analyticAt_cuspFunction_slash f γ w hstab
  have hexp_w : qExpansion N (f ∣[(g : ℤ)] mapGL ℝ γ) =
      PowerSeries.expand m hm_ne (qExpansion w (f ∣[(g : ℤ)] mapGL ℝ γ)) := by
    rw [hNmw]
    exact TauCeti.qExpansion_nat_mul (Nat.cast_ne_zero.mpr w.pos.ne') (Nat.pos_of_ne_zero hm_ne)
      hper_w han_w
  rw [hexp_w]
  have h0 : (PowerSeries.expand m hm_ne (qExpansion w (f ∣[(g : ℤ)] mapGL ℝ γ))).coeff (m * 0) =
      (qExpansion w (f ∣[(g : ℤ)] mapGL ℝ γ)).coeff 0 :=
    PowerSeries.coeff_expand_mul m hm_ne _ 0
  rw [mul_zero] at h0
  rw [h0]

/-- Dyadic specialization: for `N = 2^b * M'` (`M'` odd, `5 ≤ M'`), at `γ = [[1, 0], [2^b, 1]]`
the cusp width is `M'` and `modularRatio N f` evaluates to
`(qExpansion M' (f ∣[g] mapGL ℝ γ)).coeff 0 ^ 4`. -/
theorem modularRatio_dyadic_cusp_value {b M' : ℕ} (_hb : 1 ≤ b) (hM' : 5 ≤ M')
    [NeZero (2 ^ b * M')] {g : ℕ}
    (f : ModularForm (Gamma1 (2 ^ b * M')) (g : ℤ)) :
    let γ := dyadicMatrix b
    (modularRatio (2 ^ b * M') f).1 (ofCusp (cuspDatumGamma (2 ^ b * M') γ).cuspOrbit) ≠ ∞ ∧
      (modularRatio (2 ^ b * M') f).1.finitePart
          (ofCusp (cuspDatumGamma (2 ^ b * M') γ).cuspOrbit) =
        (qExpansion M' (f ∣[(g : ℤ)] mapGL ℝ γ)).coeff 0 ^ 4 :=
  modularRatio_cusp_value
    (by have := Nat.le_self_pow (by omega : b ≠ 0) 2; nlinarith)
    f (dyadicMatrix b) ⟨M', by omega⟩ ⟨2 ^ b, mul_comm _ _⟩
    (dyadicMatrix_conj_T_mem_Gamma1 b M')

end GeneralCuspQExpansion

end Lib.HilbertModularForms.Geometry.Classical.X1
