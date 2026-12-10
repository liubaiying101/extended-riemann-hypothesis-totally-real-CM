module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramEval
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSepMid
public import Lib.HilbertModularForms.Silliman.DegreeOne.ZetaTwoBound
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.QExpansion
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramAction
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSepBase
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Unramified Cusp Separation (`g = 1`)

Proves `cuspOrbitOfSL2Z_Gamma1_eq_of_cuspEvalHom_eq`: for `N = pe * m` with `3 ≤ N` and
`Nat.Coprime m pe`, if `cuspEvalHom C hcop_pe A₁ hA1 = cuspEvalHom C hcop_pe A₂ hA2` on the
infinity chart of `Y₀ = projectiveLineNormalization B.RLoc (jUnit hmN)`, then
`(Gamma1 N).cuspOrbitOfSL2Z A₁ = (Gamma1 N).cuspOrbitOfSL2Z A₂`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
  UpperHalfPlane Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CuspSeparation

private lemma summable_int_zpow_neg_two : Summable (fun d : ℤ ↦ (d : ℝ) ^ (-2 : ℤ)) := by
  have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have h2 : Summable (fun n : ℕ ↦ (-(n + 1 : ℕ) : ℝ) ^ (-2 : ℤ)) := by
    simpa only [show ∀ n : ℕ, (-(n + 1 : ℕ) : ℝ) ^ (-2 : ℤ) = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ from
      fun n ↦ by rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, neg_sq]]
      using (summable_nat_add_iff 1).mpr hnat
  exact (by simp [zpow_neg, hnat] : Summable (fun n : ℕ ↦ ((n : ℤ) : ℝ) ^ (-2 : ℤ))).of_nat_of_neg_add_one
    (by simpa using h2)

private lemma qExpansion_weightedG2MF_single_coeff_zero {N : ℕ} [NeZero N]
    (w : Fin 2 → ZMod N) :
    (UpperHalfPlane.qExpansion N
        (EisensteinSeries.weightedG2MF (Pi.single w (1 : ℂ)))).coeff 0 =
      ((if w 0 = 0 then S_zmod N (w 1) else 0 : ℝ) : ℂ) -
        ((N : ℂ) ^ 2)⁻¹ * ∑' d : ℤ, (d : ℂ) ^ (-2 : ℤ) := by
  rw [EisensteinSeries.qExpansion_weightedG2MF_coeff, ite_eq_left rfl]
  simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
  have hsC : Summable (fun d : ℤ ↦ (d : ℂ) ^ (-2 : ℤ)) := by
    simpa [Complex.ofReal_zpow] using Complex.summable_ofReal.mpr summable_int_zpow_neg_two
  have hs1 : Summable (fun d : ℤ ↦
      Pi.single (M := fun _ ↦ ℂ) w (1 : ℂ) ![0, (d : ZMod N)] * (d : ℂ) ^ (-2 : ℤ)) := by
    have hreal : Summable (fun d : ℤ ↦
        if ![0, (d : ZMod N)] = w then (d : ℝ) ^ (-2 : ℤ) else 0) :=
      summable_int_zpow_neg_two.of_nonneg_of_le (fun d ↦ by split_ifs <;> positivity)
        (fun d ↦ by split_ifs <;> [exact le_rfl; positivity])
    refine (Complex.summable_ofReal.mpr hreal).congr fun d ↦ ?_
    by_cases hw : ![0, (d : ZMod N)] = w
    · rw [ite_eq_left hw, hw, Pi.single_eq_same, one_mul, Complex.ofReal_zpow, Complex.ofReal_intCast]
    · rw [ite_eq_right hw, Pi.single_eq_of_ne hw, zero_mul, Complex.ofReal_zero]
  have hs2 : Summable (fun d : ℤ ↦ ((N : ℂ) ^ 2)⁻¹ * (d : ℂ) ^ (-2 : ℤ)) := hsC.mul_left _
  have hsub : (fun d : ℤ ↦ (Pi.single (M := fun _ ↦ ℂ) w (1 : ℂ) ![0, (d : ZMod N)] -
      ((N : ℂ) ^ 2)⁻¹) * (d : ℂ) ^ (-2 : ℤ)) = fun d : ℤ ↦
      Pi.single (M := fun _ ↦ ℂ) w (1 : ℂ) ![0, (d : ZMod N)] * (d : ℂ) ^ (-2 : ℤ) -
        ((N : ℂ) ^ 2)⁻¹ * (d : ℂ) ^ (-2 : ℤ) := funext fun _ ↦ sub_mul _ _ _
  rw [hsub, hs1.tsum_sub hs2, hsC.tsum_mul_left]
  congr 1
  have hif : (fun d : ℤ ↦
      Pi.single (M := fun _ ↦ ℂ) w (1 : ℂ) ![0, (d : ZMod N)] * (d : ℂ) ^ (-2 : ℤ)) =
      fun d : ℤ ↦ ((if ![0, (d : ZMod N)] = w then (d : ℝ) ^ (-2 : ℤ) else 0 : ℝ) : ℂ) :=
    funext fun d ↦ by simp [Pi.single_apply, apply_ite Complex.ofReal]
  rw [hif, ← Complex.ofReal_tsum]
  congr 1
  by_cases hw0 : w 0 = 0
  · rw [ite_eq_left hw0, S_zmod]
    refine tsum_congr fun d ↦ ?_
    simp [show (![0, (d : ZMod N)] = w) ↔ (d : ZMod N) = w 1 by
      simp [funext_iff, Fin.forall_fin_two, hw0]]
  · rw [ite_eq_right hw0]
    have heq : ∀ d : ℤ, ![0, (d : ZMod N)] ≠ w := fun d h ↦ hw0 (by simpa using (congrFun h 0).symm)
    simp [heq]

private lemma frickeDivJ_mem_sModRing {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (a : Fin 2 → ZMod N) : frickeModularFunction a / jMod N ∈ SModRing hmN := by
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
  change frickeModularFunction a / jMod N ∈ SMod hmN
  rw [show frickeModularFunction a = ⟨frickeMeromorphicFunction a,
      frickeMeromorphicFunction_mem_modularFunctionField a⟩ from
    Subtype.ext (coe_frickeModularFunction a)]
  exact fricke_div_j_isIntegral hmN a

private lemma stdAddChar_mem_sModRing {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    (modularFunctionFieldConst N ⟨ZMod.stdAddChar (1 : ZMod N),
      Subfield.subset_closure (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one⟩ :
        modularFunctionField N) ∈ SModRing hmN := by
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
  refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne N), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one,
    ← map_pow]
  rw [show (⟨ZMod.stdAddChar (1 : ZMod N),
      Subfield.subset_closure (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one⟩ :
        Subfield.closure {z : ℂ | z ^ N = 1}) ^ N = 1 from
    Subtype.ext (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one, map_one, sub_self]

private lemma evalCusp_frickeDivJ_glAction {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (A : SL(2, ℤ)) (γ : GL (Fin 2) (ZMod N)) (a : Fin 2 → ZMod N)
    (hmem : unop (modularFunctionFieldGLAction N γ) (frickeModularFunction a / jMod N) ∈
      SModRing hmN) :
    let gA : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
    evalCusp hmN A ⟨unop (modularFunctionFieldGLAction N γ) (frickeModularFunction a / jMod N),
        hmem⟩ =
      (UpperHalfPlane.qExpansion N (EisensteinSeries.weightedG2MF
          (Pi.single (a ᵥ* (((γ * (gA : GL (Fin 2) (ZMod N)) : GL (Fin 2) (ZMod N)) :
            Matrix (Fin 2) (Fin 2) (ZMod N)))) (1 : ℂ)))).coeff 0 /
        (2 * π * Complex.I) ^ 2 := by
  intro gA
  have hj_fix : unop (modularFunctionFieldGLAction N (γ * (gA : GL (Fin 2) (ZMod N)))) (jMod N) =
      jMod N :=
    unop_modularFunctionFieldGLAction_modularFunctionFieldMapOfLevelOne _ _
  have hact : unop (modularFunctionFieldActionZMod N gA)
      (unop (modularFunctionFieldGLAction N γ) (frickeModularFunction a / jMod N)) =
      frickeModularFunction (a ᵥ* (((γ * (gA : GL (Fin 2) (ZMod N)) : GL (Fin 2) (ZMod N)) :
        Matrix (Fin 2) (Fin 2) (ZMod N)))) / jMod N := by
    rw [← modularFunctionFieldGLAction_toGL, ← RingAut.mul_apply, ← unop_mul, ← map_mul,
      map_div₀, unop_modularFunctionFieldGLAction_frickeModularFunction, hj_fix]
  change (laurentQExpansion (cuspDatumInftyGamma N)
    ((unop (modularFunctionFieldActionZMod N gA)
      (unop (modularFunctionFieldGLAction N γ) (frickeModularFunction a / jMod N))).1)).coeff 0 = _
  rw [hact, Subfield.coe_div, coe_frickeModularFunction]
  exact laurentQExpansion_fricke_div_j_coeff_zero _

private lemma evalCusp_stdAddChar {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (A : SL(2, ℤ)) (h : HOneKSubgroup N m hmN) :
    evalCusp hmN A ⟨unop (modularFunctionFieldGLAction N h.1⁻¹)
        (modularFunctionFieldConst N ⟨ZMod.stdAddChar (1 : ZMod N),
          Subfield.subset_closure (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one⟩),
        hOneK_mem_sMod hmN h⁻¹ (stdAddChar_mem_sModRing hmN)⟩ =
      ZMod.stdAddChar (Matrix.GeneralLinearGroup.det h.1⁻¹ : ZMod N) := by
  let gA : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A
  let c : Subfield.closure {z : ℂ | z ^ N = 1} :=
    ⟨ZMod.stdAddChar (1 : ZMod N),
      Subfield.subset_closure (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one⟩
  let d := Matrix.GeneralLinearGroup.det h.1⁻¹
  have hact1 : unop (modularFunctionFieldGLAction N h.1⁻¹) (modularFunctionFieldConst N c) =
      modularFunctionFieldConst N (d.cyclotomicConjugate c) :=
    unop_modularFunctionFieldGLAction_modularFunctionFieldConst h.1⁻¹ c
  have hact2 : (unop (modularFunctionFieldActionZMod N gA)
      (modularFunctionFieldConst N (d.cyclotomicConjugate c))).1 =
      algebraMap ℂ (MeromorphicFunction _) ((d.cyclotomicConjugate c : Subfield.closure _) : ℂ) := by
    rw [coe_unop_modularFunctionFieldActionZMod_apply, coe_modularFunctionFieldConst_apply]
    exact AlgEquiv.commutes _ _
  change (laurentQExpansion (cuspDatumInftyGamma N)
    ((unop (modularFunctionFieldActionZMod N gA)
      (unop (modularFunctionFieldGLAction N h.1⁻¹) (modularFunctionFieldConst N c))).1)).coeff 0 = _
  rw [hact1, hact2, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single, ite_eq_left rfl]
  obtain ⟨σd, hσd⟩ := d.exists_ringEquiv_apply_stdAddChar_one
  rw [d.coe_cyclotomicConjugate (σ := (σd : ℂ →+* ℂ)) hσd]
  exact hσd

private lemma extract_d_of_sigma {pe m : ℕ} [NeZero pe] [NeZero m]
    (σ : let _ : Algebra (CyclotomicField m ℚ) ℂ := (cyclotomicFieldToComplex m).toAlgebra
      ℂ ≃ₐ[CyclotomicField m ℚ] ℂ) :
    let N := pe * m
    ∃ d' : (ZMod N)ˣ,
      (∀ j : ZMod N, σ (ZMod.stdAddChar j) = ZMod.stdAddChar ((d' : ZMod N) * j)) ∧
      Units.map (ZMod.castHom (dvd_mul_left m pe) (ZMod m)).toMonoidHom d' = 1 := by
  let _ : Algebra (CyclotomicField m ℚ) ℂ := (cyclotomicFieldToComplex m).toAlgebra
  set N := pe * m
  have : NeZero N := inferInstance
  let hmN : m ∣ N := dvd_mul_left m pe
  have hζ := ZMod.isPrimitiveRoot_stdAddChar_one N
  have hσζ : IsPrimitiveRoot (σ (ZMod.stdAddChar (1 : ZMod N))) N :=
    hζ.map_of_injective σ.injective
  obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hσζ.pow_eq_one
  have hk_cop : Nat.Coprime k N := (hζ.pow_iff_coprime (NeZero.pos N) k).mp (hk.symm ▸ hσζ)
  let d' : (ZMod N)ˣ := ZMod.unitOfCoprime k hk_cop
  have hσ1 : σ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (d' : ZMod N) := by
    rw [← hk, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
    simp [d', ZMod.coe_unitOfCoprime]
  have hstd (n : ℕ) : ZMod.stdAddChar (n : ZMod N) = ZMod.stdAddChar (1 : ZMod N) ^ n := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have hσj : ∀ j : ZMod N, σ (ZMod.stdAddChar j) = ZMod.stdAddChar ((d' : ZMod N) * j) := by
    intro j
    rw [← ZMod.natCast_zmod_val j, hstd, map_pow, hσ1, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    congr 1; simp [mul_comm]
  refine ⟨d', hσj, ?_⟩
  by_cases hm1 : m = 1
  · subst hm1; exact Subsingleton.elim _ _
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) := CyclotomicField.isCyclotomicExtension m ℚ
  let zm := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)
  have hzm : IsPrimitiveRoot (cyclotomicFieldToComplex m zm) m :=
    (IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)).map_of_injective
      (cyclotomicFieldToComplex m).injective
  obtain ⟨t, _, ht⟩ := hzm.eq_pow_of_pow_eq_one (by rw [← pow_mul, hζ.pow_eq_one])
  have hfix : (σ (ZMod.stdAddChar (1 : ZMod N))) ^ pe = (ZMod.stdAddChar (1 : ZMod N)) ^ pe := by
    rw [← map_pow, ← ht, map_pow]
    have hcomm : σ (cyclotomicFieldToComplex m zm) = cyclotomicFieldToComplex m zm := σ.commutes zm
    rw [hcomm]
  rw [hσ1, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, nsmul_eq_mul,
    mul_one] at hfix
  have heq : (pe : ZMod N) * (d' : ZMod N) = (pe : ZMod N) := ZMod.injective_stdAddChar hfix
  have hge : 1 ≤ (d' : ZMod N).val := Nat.pos_of_ne_zero fun h0 ↦ by
    have hval := ZMod.val_coe_unit_coprime d'; rw [h0, Nat.coprime_zero_left] at hval
    exact hm1 (Nat.eq_one_of_dvd_one (hval ▸ hmN))
  have hm_dvd : m ∣ (d' : ZMod N).val - 1 :=
    (Nat.mul_dvd_mul_iff_left (NeZero.pos pe)).mp ((ZMod.natCast_eq_zero_iff _ N).mp <| by
      push_cast [hge]; rw [mul_sub, mul_one, ZMod.natCast_zmod_val, heq, sub_self])
  exact Units.ext (by
    change ZMod.castHom hmN (ZMod m) (d' : ZMod N) = 1
    rw [← ZMod.natCast_zmod_val (d' : ZMod N), map_natCast, ← sub_eq_zero, ← Nat.cast_one,
      ← Nat.cast_sub hge, (ZMod.natCast_eq_zero_iff _ m).mpr hm_dvd])

/-- Cusp separation on `Y₀ = projectiveLineNormalization B.RLoc (jUnit hmN)` for `3 ≤ pe * m`. -/
theorem cuspOrbitOfSL2Z_Gamma1_eq_of_cuspEvalHom_eq {p : ℕ} [Fact p.Prime] {pe m : ℕ}
    [NeZero pe] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} {B : RLocCyclotomicBridge p hm hcop E}
    (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hN3 : 3 ≤ pe * m) (hcop_pe : Nat.Coprime m pe) (A₁ A₂ : SL(2, ℤ))
    (hA1 : (pe : ℤ) ∣ A₁ 1 0) (hA2 : (pe : ℤ) ∣ A₂ 1 0)
    (h_eq : ∀ F, cuspEvalHom C hcop_pe A₁ hA1 F = cuspEvalHom C hcop_pe A₂ hA2 F) :
    (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₁ = (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₂ := by
  let _ : Algebra (CyclotomicField m ℚ) ℂ := (cyclotomicFieldToComplex m).toAlgebra
  set N := pe * m
  have : NeZero N := inferInstance
  let hmN : m ∣ N := dvd_mul_left m pe
  obtain ⟨h, σ, hσ⟩ := exists_h_sigma_of_evalCusp_eq hmN A₁ A₂
    (evalCusp_eq_of_cuspEvalHom_eq C hcop_pe A₁ A₂ hA1 hA2 h_eq)
  obtain ⟨d', hσ_eq, hd'_m⟩ := extract_d_of_sigma (pe := pe) (m := m) σ
  have hdet_eq : d' * Matrix.GeneralLinearGroup.det h.1⁻¹ = 1 := by
    let ζ_N : SModRing hmN :=
      ⟨modularFunctionFieldConst N ⟨ZMod.stdAddChar (1 : ZMod N),
        Subfield.subset_closure (ZMod.isPrimitiveRoot_stdAddChar_one N).pow_eq_one⟩,
        stdAddChar_mem_sModRing hmN⟩
    have hζ := hσ ζ_N
    have hr : evalCusp hmN A₂ ζ_N = ZMod.stdAddChar (1 : ZMod N) := by
      simpa using evalCusp_stdAddChar hmN A₂ 1
    have hl : evalCusp hmN A₁ ⟨unop (modularFunctionFieldGLAction N h.1⁻¹) ζ_N.1,
        hOneK_mem_sMod hmN h⁻¹ ζ_N.2⟩ =
        ZMod.stdAddChar (Matrix.GeneralLinearGroup.det h.1⁻¹ : ZMod N) :=
      evalCusp_stdAddChar hmN A₁ h
    rw [hl, hr, hσ_eq] at hζ
    exact Units.ext (ZMod.injective_stdAddChar hζ)
  let gA₁ : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₁
  let gA₂ : SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A₂
  let D : GL (Fin 2) (ZMod N) := TauCeti.diagGL ![1, d']
  let M₁ : GL (Fin 2) (ZMod N) := h.1⁻¹ * (gA₁ : GL (Fin 2) (ZMod N)) * D
  let a : Fin 2 → ZMod N := ![0, 1] ᵥ* (M₁⁻¹ : Matrix (Fin 2) (Fin 2) (ZMod N))
  let F_a : SModRing hmN := ⟨frickeModularFunction a / jMod N, frickeDivJ_mem_sModRing hmN a⟩
  have hFa := hσ F_a
  have hl_eval := evalCusp_frickeDivJ_glAction hmN A₁ h.1⁻¹ a (hOneK_mem_sMod hmN h⁻¹ F_a.2)
  have h1_mem : unop (modularFunctionFieldGLAction N 1) (frickeModularFunction a / jMod N) ∈
      SModRing hmN := by
    rw [map_one, unop_one, RingAut.one_apply]; exact F_a.2
  have hr_eval := evalCusp_frickeDivJ_glAction hmN A₂ 1 a h1_mem
  dsimp only at hl_eval hr_eval
  rw [one_mul] at hr_eval
  have hFa_one : F_a = ⟨unop (modularFunctionFieldGLAction N 1) (frickeModularFunction a / jMod N),
      h1_mem⟩ :=
    Subtype.ext (show (F_a : modularFunctionField N) = _ from
      (by dsimp [F_a]; rw [map_one, unop_one, RingAut.one_apply]))
  have hr_eval' := (congrArg (evalCusp hmN A₂) hFa_one).trans hr_eval
  rw [hl_eval, hr_eval'] at hFa
  have hσ_rh : ∀ j : ZMod N, σ.toRingHom (ZMod.stdAddChar j) = ZMod.stdAddChar ((d' : ZMod N) * j) :=
    hσ_eq
  rw [show ∀ z, σ z = σ.toRingHom z from fun _ ↦ rfl,
    EisensteinSeries.map_qExpansion_weightedG2MF_single_coeff_div hσ_rh] at hFa
  have hπ : (2 * π * Complex.I : ℂ) ^ 2 ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hcoeff_eq : (UpperHalfPlane.qExpansion N (EisensteinSeries.weightedG2MF
      (Pi.single ![((a ᵥ* (((h.1⁻¹ * (gA₁ : GL (Fin 2) (ZMod N)) : GL (Fin 2) (ZMod N)) :
        Matrix (Fin 2) (Fin 2) (ZMod N)))) 0),
        (d' : ZMod N) * ((a ᵥ* (((h.1⁻¹ * (gA₁ : GL (Fin 2) (ZMod N)) : GL (Fin 2) (ZMod N)) :
          Matrix (Fin 2) (Fin 2) (ZMod N)))) 1)] (1 : ℂ)))).coeff 0 =
      (UpperHalfPlane.qExpansion N (EisensteinSeries.weightedG2MF
        (Pi.single (a ᵥ* (gA₂ : Matrix (Fin 2) (Fin 2) (ZMod N))) (1 : ℂ)))).coeff 0 := by
    rw [div_eq_mul_inv, div_eq_mul_inv] at hFa
    exact mul_right_cancel₀ (inv_ne_zero hπ) hFa
  let v_raw : Fin 2 → ZMod N :=
    a ᵥ* (((h.1⁻¹ * (gA₁ : GL (Fin 2) (ZMod N)) : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)))
  have hv1 : ![v_raw 0, (d' : ZMod N) * v_raw 1] = ![0, 1] := by
    have hdiag : (D : Matrix (Fin 2) (Fin 2) (ZMod N)) = Matrix.diagonal ![1, (d' : ZMod N)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D]
    have hmul : ![v_raw 0, (d' : ZMod N) * v_raw 1] = v_raw ᵥ* (D : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
      rw [hdiag]; ext i; fin_cases i <;> simp [Matrix.vecMul, Matrix.diagonal, mul_comm]
    have hinv : (M₁ : Matrix (Fin 2) (Fin 2) (ZMod N))⁻¹ *
        ((h.1⁻¹ * (gA₁ : GL (Fin 2) (ZMod N)) * D : GL (Fin 2) (ZMod N)) :
          Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 := by
      simp [M₁]
    rw [hmul]; dsimp only [v_raw, a]
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Units.val_mul, hinv, Matrix.vecMul_one]
  let w : Fin 2 → ZMod N := a ᵥ* (gA₂ : Matrix (Fin 2) (Fin 2) (ZMod N))
  rw [show ![((a ᵥ* (((h.1⁻¹ * (gA₁ : GL (Fin 2) (ZMod N)) : GL (Fin 2) (ZMod N)) :
        Matrix (Fin 2) (Fin 2) (ZMod N)))) 0),
        (d' : ZMod N) * ((a ᵥ* (((h.1⁻¹ * (gA₁ : GL (Fin 2) (ZMod N)) : GL (Fin 2) (ZMod N)) :
          Matrix (Fin 2) (Fin 2) (ZMod N)))) 1)] = ![0, 1] from hv1,
    show a ᵥ* (gA₂ : Matrix (Fin 2) (Fin 2) (ZMod N)) = w from rfl,
    qExpansion_weightedG2MF_single_coeff_zero, qExpansion_weightedG2MF_single_coeff_zero] at hcoeff_eq
  have hS_C := sub_left_inj.mp hcoeff_eq
  have hS_eq : (if ![0, (1 : ZMod N)] 0 = 0 then S_zmod N 1 else 0) =
      (if w 0 = 0 then S_zmod N (w 1) else 0) :=
    Complex.ofReal_injective hS_C
  simp only [Matrix.cons_val_zero, ↓reduceIte] at hS_eq
  have h1_le : 1 ≤ S_zmod N 1 := S_zmod_one_ge_one N
  have hw0 : w 0 = 0 := by
    by_contra hne
    rw [ite_eq_right hne] at hS_eq
    linarith
  rw [ite_eq_left hw0] at hS_eq
  let M : GL (Fin 2) (ZMod N) := M₁⁻¹ * (gA₂ : GL (Fin 2) (ZMod N))
  have hw_M : w = ![0, 1] ᵥ* (M : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
    dsimp only [w, a, M]
    rw [Matrix.vecMul_vecMul]
    congr 1
    simp
  have hM10 : M 1 0 = 0 := by
    have h := congrFun hw_M 0
    simpa [hw0, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h.symm
  have hM11 : M 1 1 = w 1 := by
    have h := congrFun hw_M 1
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h.symm
  have hdetM : Matrix.GeneralLinearGroup.det M = 1 := by
    have hdetD : Matrix.GeneralLinearGroup.det D = d' := by simp [D]
    have hdetM1 : Matrix.GeneralLinearGroup.det M₁ = 1 := by
      rw [show Matrix.GeneralLinearGroup.det M₁ = d' * Matrix.GeneralLinearGroup.det h.1⁻¹ from by
        simp [M₁, map_mul, hdetD, mul_comm], hdet_eq]
    simp [M, map_mul, map_inv, hdetM1]
  have hM_mul : M 0 0 * w 1 = 1 := by
    have h := congrArg Units.val hdetM
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at h
    simpa [hM10, hM11] using h
  let u1 : (ZMod N)ˣ := Units.mkOfMulEqOne (w 1) (M 0 0) (by rw [mul_comm, hM_mul])
  have hw1_pm : w 1 = 1 ∨ w 1 = -1 := by
    rcases lt_or_ge N 4 with hlt | hge
    · have hN3' : N = 3 := by omega
      have hunit : ∀ u : ZMod N, IsUnit u → u = 1 ∨ u = -1 := by rw [hN3']; decide
      exact hunit (w 1) ⟨u1, rfl⟩
    · by_contra hnot
      push Not at hnot
      have hlt1 : S_zmod N (w 1) < 1 := S_zmod_lt_one_of_ne_pm_one hge u1 hnot.1 hnot.2
      linarith
  have hM1_row1 : M₁ 1 0 = gA₁ 1 0 ∧ M₁ 1 1 = gA₁ 1 1 := by
    obtain ⟨hh10, hh00, hh_det⟩ := Subgroup.inv_mem (HOneKSubgroup N m hmN) h.2
    have hh11 : h.1⁻¹ 1 1 = (Matrix.GeneralLinearGroup.det h.1⁻¹ : ZMod N) := by
      have hdet_h := (Matrix.GeneralLinearGroup.val_det_apply h.1⁻¹).symm
      rw [Matrix.det_fin_two, hh10, hh00, one_mul, mul_zero, sub_zero] at hdet_h
      exact hdet_h
    have h10_eq : (Matrix.GeneralLinearGroup.det h.1⁻¹ : ZMod N) * gA₁ 1 0 = gA₁ 1 0 := by
      refine zmod_eq_of_castHom_eq hcop_pe ?_ ?_
      · have hg10 : ZMod.castHom (dvd_mul_right pe m) (ZMod pe) (gA₁ 1 0) = 0 := by
          change ZMod.castHom (dvd_mul_right pe m) (ZMod pe) ((A₁ 1 0 : ℤ) : ZMod (pe * m)) = 0
          rw [map_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd (A₁ 1 0) pe).mpr hA1
        rw [map_mul, hg10, mul_zero]
      · have hd_m : ZMod.castHom hmN (ZMod m) (Matrix.GeneralLinearGroup.det h.1⁻¹ : ZMod N) = 1 :=
          congrArg Units.val hh_det
        rw [map_mul, hd_m, one_mul]
    have h11_eq : (Matrix.GeneralLinearGroup.det h.1⁻¹ : ZMod N) * gA₁ 1 1 * (d' : ZMod N) = gA₁ 1 1 := by
      have hdet' : (d' : ZMod N) * (Matrix.GeneralLinearGroup.det h.1⁻¹ : ZMod N) = 1 := by
        rw [← Units.val_mul, hdet_eq, Units.val_one]
      calc (Matrix.GeneralLinearGroup.det h.1⁻¹ : ZMod N) * gA₁ 1 1 * (d' : ZMod N)
          = ((d' : ZMod N) * (Matrix.GeneralLinearGroup.det h.1⁻¹ : ZMod N)) * gA₁ 1 1 := by ring
        _ = gA₁ 1 1 := by rw [hdet', one_mul]
    have hD00 : (D : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 0 = 1 := by simp [D]
    have hD01 : (D : Matrix (Fin 2) (Fin 2) (ZMod N)) 0 1 = 0 := by simp [D]
    have hD10 : (D : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0 = 0 := by simp [D]
    have hD11 : (D : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 1 = d' := by simp [D]
    have htoGL : ∀ i j, ((gA₁ : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) i j =
        gA₁ i j := fun _ _ ↦ rfl
    exact ⟨by simp only [M₁, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hh10, hh11, hD00, hD10,
        htoGL, zero_mul, zero_add, mul_zero, add_zero, mul_one]; exact h10_eq,
      by simp only [M₁, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hh10, hh11, hD01, hD11,
        htoGL, zero_mul, zero_add, mul_zero]; exact h11_eq⟩
  have hgA2_eq : (gA₂ : GL (Fin 2) (ZMod N)) = M₁ * M := by
    dsimp only [M]; rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hrow10 : gA₂ 1 0 = M 0 0 * gA₁ 1 0 := by
    have h := congrArg (fun X : GL (Fin 2) (ZMod N) ↦ X 1 0) hgA2_eq
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at h
    change gA₂ 1 0 = M₁ 1 0 * M 0 0 + M₁ 1 1 * M 1 0 at h
    rw [h, hM10, mul_zero, add_zero, hM1_row1.1, mul_comm]
  have hrow11 : gA₂ 1 1 = M 0 1 * gA₁ 1 0 + w 1 * gA₁ 1 1 := by
    have h := congrArg (fun X : GL (Fin 2) (ZMod N) ↦ X 1 1) hgA2_eq
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] at h
    change gA₂ 1 1 = M₁ 1 0 * M 0 1 + M₁ 1 1 * M 1 1 at h
    rw [h, hM11, hM1_row1.1, hM1_row1.2, mul_comm (gA₁ 1 0), mul_comm (gA₁ 1 1)]
  rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff]
  let j0 : ℤ := (M 0 1).val
  have hj0 : (j0 : ZMod N) = M 0 1 := by simp [j0]
  rcases hw1_pm with hw1 | hw1
  · have hM00 : M 0 0 = 1 := by simpa [hw1] using hM_mul
    exact ⟨j0, Or.inl ⟨by simpa [gA₁, gA₂, hM00] using hrow10,
      by simpa [gA₁, gA₂, hw1, hj0, add_comm] using hrow11⟩⟩
  · have hM00 : M 0 0 = -1 := by rw [hw1, mul_neg_one, neg_eq_iff_eq_neg] at hM_mul; exact hM_mul
    exact ⟨-j0, Or.inr ⟨by simpa [gA₁, gA₂, hM00] using hrow10,
      by simpa [gA₁, gA₂, hw1, hj0, sub_eq_add_neg, add_comm] using hrow11⟩⟩
end CuspSeparation
end Lib.HilbertModularForms.Silliman.DegreeOne
