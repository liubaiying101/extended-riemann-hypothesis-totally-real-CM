module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Lib.HilbertModularForms.Newforms.ULevelLowerAux
import Mathlib.Tactic.TypeStar

/-!
# `U_𝔭` level-lowering on `CuspFormsChar` with pulled-back nebentypus
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- When `𝔭 ∣ 𝔫` and the nebentypus is pulled back from `𝔫`, `U_𝔭` lowers level from
`𝔫 * 𝔭^{m+1}` to `𝔫 * 𝔭^m`. -/
theorem heckeU_levelLower {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) (m : ℕ) {h : AdelicFn F}
    (hh : h ∈ CuspFormsChar k (𝔫 * primeIdeal0 𝔭 ^ (m + 1))
      (ψ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ (m + 1)).1)))) :
    heckeU k (𝔫 * primeIdeal0 𝔭 ^ (m + 1)) (primeIdeal0 𝔭) h ∈
      CuspFormsChar k (𝔫 * primeIdeal0 𝔭 ^ m)
        (ψ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ m).1))) := by
  classical
  let 𝔫ₘ := 𝔫 * primeIdeal0 𝔭 ^ m; let 𝔫ₘ₁ := 𝔫 * primeIdeal0 𝔭 ^ (m + 1)
  have hg_cusp := heckeU_mem_CuspFormsChar (𝔮 := primeIdeal0 𝔭) hh
  have : Finite (𝓞 F ⧸ (primeIdeal0 𝔭).1) := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔭.ne_bot
  let : Fintype (𝓞 F ⧸ (primeIdeal0 𝔭).1) := Fintype.ofFinite _
  have h𝔭_m1 : (primeIdeal0 𝔭).1 ∣ 𝔫ₘ₁.1 := dvd_trans h𝔭 (dvd_mul_right _ _)
  have hp0 : (primeIdeal0 𝔭).1.IsPrime := 𝔭.isPrime
  have hg_inv : heckeU k 𝔫ₘ₁ (primeIdeal0 𝔭) h ∈ invariantSubmodule (K1 𝔫ₘ) := by
    rw [heckeU, heckeT_eq_sum_of_dvd k hp0 h𝔭_m1 hh.1.1.1.1.2]
    refine Submodule.smul_mem _ _ ((Submodule.mem_iInf _).2 fun k₁ ↦
      (Submodule.mem_iInf _).2 fun hk₁ ↦ ?_)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, map_sum]
    obtain ⟨hk₁_int, _, hk₁_c, hk₁_d⟩ := mem_level1_iff.mp hk₁
    let M₁ := (k₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])
    let a_loc := M₁ 0 0 𝔭; let b_loc := M₁ 0 1 𝔭; let c_loc := M₁ 1 0 𝔭; let d_loc := M₁ 1 1 𝔭
    have hint_le (i j) : Valued.v (M₁ i j 𝔭) ≤ 1 :=
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mp (mem_integralAdeles.mp (hk₁_int i j) 𝔭)
    let e := FractionalIdeal.count F 𝔭 (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)
    have he_nonneg : 0 ≤ e := by
      dsimp only [e]; rw [FractionalIdeal.count_coeIdeal F 𝔭 (ne_zero_ideal0 𝔫)]; exact Int.natCast_nonneg _
    have he_pos : 1 ≤ e := by
      have h0 : e ≠ 0 := fun h0 ↦ ((FractionalIdeal.count_coeIdeal_eq_zero_iff (ne_zero_ideal0 𝔫)).mp h0) h𝔭
      omega
    have hcnt_m : FractionalIdeal.count F 𝔭 (𝔫ₘ.1 : FractionalIdeal (𝓞 F)⁰ F) = e + m := by
      rw [count_mul_ideal0, count_prime_pow]
    have hcnt_m1 : FractionalIdeal.count F 𝔭 (𝔫ₘ₁.1 : FractionalIdeal (𝓞 F)⁰ F) = e + (m + 1) := by
      rw [count_mul_ideal0, count_prime_pow]; push_cast; ring
    have hc_val : Valued.v c_loc ≤ WithZero.exp (-(e + m : ℤ)) := by
      simpa [c_loc, hcnt_m] using mem_completedIdeal_iff_forall_val.mp hk₁_c 𝔭
    have hd_val : Valued.v (d_loc - 1) ≤ WithZero.exp (-(e + m : ℤ)) := by
      simpa [d_loc, hcnt_m] using mem_completedIdeal_iff_forall_val.mp hk₁_d 𝔭
    have hval1_sub : ∀ {x : New.LocField 𝔭}, Valued.v (x - 1) < 1 → Valued.v x = 1 := fun {x} hlt ↦ by
      rw [← sub_add_cancel x 1,
        Valuation.map_add_of_distinct_val Valued.v (by rw [map_one]; exact hlt.ne),
        max_eq_right (by rw [map_one]; exact hlt.le), map_one]
    have hd_val1 : Valued.v d_loc = 1 :=
      hval1_sub (hd_val.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega)))
    have hdet1 : Valued.v ((k₁.det : 𝔸ᶠ[𝓞 F, F]) 𝔭) = 1 := by
      obtain ⟨hd1, hd2⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp (det_K1 𝔫ₘ ▸ Subgroup.mem_map_of_mem _ hk₁)
      have h1 := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mp (mem_integralAdeles.mp hd1 𝔭)
      have h2 := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mp (mem_integralAdeles.mp hd2 𝔭)
      rw [valued_coe_units_inv_apply] at h2
      have h3 := mul_le_mul' (le_refl (Valued.v ((k₁.det : 𝔸ᶠ[𝓞 F, F]) 𝔭))) h2
      rw [mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero k₁.det 𝔭))] at h3
      exact le_antisymm h1 (by simpa using h3)
    have ha_val1 : Valued.v a_loc = 1 := by
      have hbc_lt : Valued.v (b_loc * c_loc) < 1 := by
        rw [map_mul]; exact (mul_le_of_le_one_left' (hint_le 0 1)).trans_lt
          (hc_val.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega)))
      have had_eq : a_loc * d_loc = (k₁.det : 𝔸ᶠ[𝓞 F, F]) 𝔭 + b_loc * c_loc := by
        have h := show (k₁.det : 𝔸ᶠ[𝓞 F, F]) 𝔭 = a_loc * d_loc - b_loc * c_loc by
          simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, a_loc, b_loc, c_loc, d_loc, M₁]
        linear_combination -h
      have had1 := had_eq ▸ Valued.v.map_add_of_distinct_val (by rw [hdet1]; exact hbc_lt.ne') |>.trans
        ((max_eq_left (by rw [hdet1]; exact hbc_lt.le)).trans hdet1)
      rwa [map_mul, hd_val1, mul_one] at had1
    let r_loc (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : New.LocField 𝔭 := algebraMap (𝓞 F) (New.LocField 𝔭) r.out
    have hr_val (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : Valued.v (r_loc r) ≤ 1 := by
      dsimp only [r_loc]; rw [IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField 𝔭)]
      erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]
      exact 𝔭.intValuation_le_one _
    let u_val (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : New.LocField 𝔭 := c_loc * r_loc r + d_loc
    have hu_sub (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : Valued.v (u_val r - 1) ≤ WithZero.exp (-(e + m : ℤ)) := by
      rw [show u_val r - 1 = c_loc * r_loc r + (d_loc - 1) by dsimp [u_val]; ring]
      exact (Valued.v.map_add _ _).trans (max_le
        (by rw [map_mul]; exact (mul_le_of_le_one_right' (hr_val r)).trans hc_val) hd_val)
    have hu_val1 (r) : Valued.v (u_val r) = 1 :=
      hval1_sub ((hu_sub r).trans_lt (WithZero.exp_lt_one_iff.mpr (by omega)))
    let u_unit (r) : (New.LocField 𝔭)ˣ :=
      Units.mk0 (u_val r) (Valued.v.ne_zero_iff.mp (by rw [hu_val1 r]; exact one_ne_zero))
    let y_val (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : New.LocField 𝔭 := (u_val r)⁻¹ * (a_loc * r_loc r + b_loc)
    have hres (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : ∃ r' : 𝓞 F ⧸ (primeIdeal0 𝔭).1,
        Valued.v (y_val r - r_loc r') ≤ WithZero.exp (-1) := by
      have hy_mem : y_val r ∈ New.LocInt 𝔭 := by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, hu_val1 r, inv_one, one_mul]
        exact (Valued.v.map_add _ _).trans (max_le
          (by rw [map_mul]; exact mul_le_one' (hint_le 0 0) (hr_val r)) (hint_le 0 1))
      have hy_int : FiniteAdeleRing.single F 𝔭 (y_val r) ∈ integralAdeles (𝓞 F) F :=
        mem_integralAdeles.mpr ((single_mem_integralAdeles_iff _).mpr hy_mem)
      obtain ⟨s, hs⟩ := exists_sub_mem_completedIdeal 𝔭.ne_bot ⟨_, hy_int⟩
      let r' : 𝓞 F ⧸ (primeIdeal0 𝔭).1 := Ideal.Quotient.mk (primeIdeal0 𝔭).1 s
      have hrs : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (r'.out - s) ∈ completedIdeal F (primeIdeal0 𝔭).1 :=
        algebraMap_mem_completedIdeal (Ideal.Quotient.eq.mp (Quotient.out_eq r'))
      rw [map_sub] at hrs
      have hsub : ⟨_, hy_int⟩ - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) r'.out ∈
          completedIdeal F (primeIdeal0 𝔭).1 :=
        (sub_sub_sub_cancel_right (⟨_, hy_int⟩ : integralAdeles (𝓞 F) F) _ _ : _ = _) ▸ sub_mem hs hrs
      have hval := valued_le_of_mem_completedIdeal (v := 𝔭) (k := 1) (by simp) hsub
      rw [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, single_apply_self] at hval
      exact ⟨r', hval⟩
    choose φ hφ using hres
    have hφ_inj : Function.Injective φ := fun r₁ r₂ heq ↦ by
      have hy_diff : Valued.v (y_val r₁ - y_val r₂) ≤ WithZero.exp (-1) := by
        rw [show y_val r₁ - y_val r₂ = (y_val r₁ - r_loc (φ r₁)) - (y_val r₂ - r_loc (φ r₂)) by rw [heq]; ring]
        exact (Valued.v.map_sub _ _).trans (max_le (hφ r₁) (hφ r₂))
      have hy_approx (r) : Valued.v (y_val r - (a_loc * r_loc r + b_loc)) ≤ WithZero.exp (-1) := by
        rw [show y_val r - (a_loc * r_loc r + b_loc) = ((u_val r)⁻¹ * (1 - u_val r)) * (a_loc * r_loc r + b_loc) by
          dsimp [y_val]; rw [mul_sub, mul_one, inv_mul_cancel₀ (show u_val r ≠ 0 from (u_unit r).ne_zero)]; ring]
        rw [map_mul, map_mul, map_inv₀, hu_val1 r, inv_one, one_mul, Valuation.map_sub_swap]
        have h1 : Valued.v (a_loc * r_loc r + b_loc) ≤ 1 :=
          (Valued.v.map_add _ _).trans (max_le (by rw [map_mul]; exact mul_le_one' (hint_le 0 0) (hr_val r)) (hint_le 0 1))
        exact (mul_le_of_le_one_right' h1).trans ((hu_sub r).trans (WithZero.exp_le_exp.mpr (by omega)))
      have ha_diff : Valued.v (a_loc * (r_loc r₁ - r_loc r₂)) ≤ WithZero.exp (-1) := by
        rw [show a_loc * (r_loc r₁ - r_loc r₂) = (y_val r₁ - y_val r₂) -
            (y_val r₁ - (a_loc * r_loc r₁ + b_loc)) + (y_val r₂ - (a_loc * r_loc r₂ + b_loc)) by ring]
        exact (Valued.v.map_add _ _).trans (max_le ((Valued.v.map_sub _ _).trans (max_le hy_diff (hy_approx r₁))) (hy_approx r₂))
      rw [map_mul, ha_val1, one_mul] at ha_diff
      have hmem : r₁.out - r₂.out ∈ (primeIdeal0 𝔭).1 := by
        dsimp only [r_loc] at ha_diff
        rw [← map_sub, IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField 𝔭)] at ha_diff
        erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap] at ha_diff
        simpa [pow_one, primeIdeal0_val] using (𝔭.intValuation_le_pow_iff_mem (r₁.out - r₂.out) 1).mp ha_diff
      rw [← Quotient.out_eq r₁, ← Quotient.out_eq r₂]; exact Ideal.Quotient.eq.mpr hmem
    have hφ_bij := (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, rfl⟩
    let ϖ_id := primeUniformizer (primeIdeal0 𝔭) hp0
    let ϖ : New.LocField 𝔭 := (ϖ_id : 𝔸ᶠ[𝓞 F, F]) 𝔭
    have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := by
      have hord : adicOrd ϖ_id 𝔭 = 1 := by
        dsimp only [ϖ_id]; rw [← count_coe_toFractionalIdeal]; erw [toFractionalIdeal_primeUniformizer]
        exact FractionalIdeal.count_self F 𝔭
      rw [adicOrd_def, neg_eq_iff_eq_neg] at hord
      rw [← WithZero.exp_log (Valued.v.ne_zero_iff.mpr (coe_units_apply_ne_zero ϖ_id 𝔭)), hord]
    have hterm (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) :
        rightTranslate k₁ (rightTranslate (heckeCosetRep (primeIdeal0 𝔭) hp0 r) h) =
          rightTranslate (heckeCosetRep (primeIdeal0 𝔭) hp0 (φ r)) h := by
      let sc := singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) (u_unit r))
      let k'' := (heckeCosetRep (primeIdeal0 𝔭) hp0 (φ r))⁻¹ *
        (k₁ * sc⁻¹ * heckeCosetRep (primeIdeal0 𝔭) hp0 r)
      have hk''_mem : k'' ∈ K1 𝔫ₘ₁ := by
        have hp_eq : primePlace (primeIdeal0 𝔭) hp0 = 𝔭 := HeightOneSpectrum.ext rfl
        have hinv_rep (s : 𝓞 F ⧸ (primeIdeal0 𝔭).1) :
            (↑(heckeCosetRep (primeIdeal0 𝔭) hp0 s)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
              !![((ϖ_id⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]),
                -((ϖ_id⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * localAdele 𝔭 s.out; 0, 1] := by
          dsimp only [heckeCosetRep]
          rw [mul_inv_rev,
            show (diagGL ϖ_id 1)⁻¹ = diagGL ϖ_id⁻¹ 1 from inv_eq_of_mul_eq_one_left (by
              ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]),
            Units.val_mul]
          ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two, hp_eq]
        have hk''_ne : ∀ {v : HeightOneSpectrum (𝓞 F)}, v ≠ 𝔭 → ∀ i j,
            (k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = M₁ i j v := fun {v} hv i j ↦ by
          have hne' : v ≠ primePlace (primeIdeal0 𝔭) hp0 := fun e ↦ hv (e.trans hp_eq)
          have hr1 : ∀ i j, ((heckeCosetRep (primeIdeal0 𝔭) hp0 r : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = if i = j then 1 else 0 := fun i j ↦ by
            have h1 := heckeCosetRep_apply_ne (primeIdeal0 𝔭) hp0 r hne' i j
            fin_cases i <;> fin_cases j <;> simpa using h1
          have hr2 : ∀ i j, ((↑(heckeCosetRep (primeIdeal0 𝔭) hp0 (φ r))⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v = if i = j then 1 else 0 := fun i j ↦ by
            have hϖi : ((ϖ_id⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := by
              have h1 := congrArg (fun x : 𝔸ᶠ[𝓞 F, F] ↦ x v) (Units.inv_mul ϖ_id)
              rwa [FiniteAdeleRing.mul_apply, primeUniformizer_apply_ne (primeIdeal0 𝔭) hp0 hne', mul_one] at h1
            have hla : localAdele 𝔭 (φ r).out v = 0 := by rw [localAdele, single_apply_of_ne hv]
            rw [hinv_rep]; fin_cases i <;> fin_cases j <;> simp [hϖi, hla]
          have hsc : ∀ i j, ((↑sc⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
              if i = j then 1 else 0 :=
            fun i j ↦ by rw [← map_inv (singlePlaceGL 𝔭)]; exact singlePlaceGL_apply_ne 𝔭 _ i j hv
          dsimp only [k'']; simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
            FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, hr1, hr2, hsc]
          fin_cases i <;> fin_cases j <;> simp [M₁]
        have hk''_self :
            (k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 𝔭 = (u_val r)⁻¹ * a_loc - r_loc (φ r) * ((u_val r)⁻¹ * c_loc) ∧
            (k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 𝔭 = ϖ⁻¹ * (y_val r - r_loc (φ r)) ∧
            (k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔭 = (u_val r)⁻¹ * c_loc * ϖ ∧
            (k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔭 = 1 := by
          have hϖ_inv : ((ϖ_id⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭 = ϖ⁻¹ := eq_inv_of_mul_eq_one_left
            (by rw [show ϖ = (ϖ_id : 𝔸ᶠ[𝓞 F, F]) 𝔭 from rfl, ← FiniteAdeleRing.mul_apply,
              ← Units.val_mul, inv_mul_cancel]; rfl)
          have hsc_inv_self : ∀ i j, ((↑sc⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 =
              if i = j then (u_val r)⁻¹ else 0 := fun i j ↦ by
            rw [show sc⁻¹ = singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) (u_unit r)⁻¹) from
                (map_inv (singlePlaceGL 𝔭) _).symm.trans
                  (congrArg (singlePlaceGL 𝔭) (map_inv (Matrix.GeneralLinearGroup.scalar (Fin 2)) (u_unit r)).symm),
              singlePlaceGL_apply_self]
            fin_cases i <;> fin_cases j <;>
              simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
                Matrix.diagonal_apply, Units.val_inv_eq_inv_val, u_unit, Units.val_mk0,
                Fin.ext_iff, zero_ne_one, one_ne_zero, ↓reduceIte]
          have hϖ_ne : ϖ ≠ 0 := coe_units_apply_ne_zero ϖ_id 𝔭
          have hmul_self : ∀ i j, (k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j 𝔭 =
              (!![ϖ⁻¹, -ϖ⁻¹ * r_loc (φ r); 0, 1] *
                (!![a_loc, b_loc; c_loc, d_loc] * !![(u_val r)⁻¹, 0; 0, (u_val r)⁻¹]) *
                !![ϖ, r_loc r; 0, 1]) i j := fun i j ↦ by
            have hloc_s (s : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : localAdele 𝔭 s.out 𝔭 = r_loc s := by
              rw [localAdele, single_apply_self]
            dsimp only [k'']
            rw [Units.val_mul, Units.val_mul, Units.val_mul, hinv_rep]
            dsimp only [heckeCosetRep]
            simp only [Units.val_mul, diagGL, Matrix.mul_apply, Fin.sum_univ_two,
              FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, hsc_inv_self, hp_eq]
            fin_cases i <;> fin_cases j <;>
              simp [-mul_eq_mul_right_iff, a_loc, b_loc, c_loc, d_loc, M₁, hloc_s, hϖ_inv,
                show (primeUniformizer (primeIdeal0 𝔭) hp0 : 𝔸ᶠ[𝓞 F, F]) 𝔭 = ϖ from rfl] <;> ring
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [hmul_self 0 0]
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [hϖ_ne]; ring
          · rw [hmul_self 0 1]; simp [Matrix.mul_apply, Fin.sum_univ_two, y_val]
            field_simp [show u_val r ≠ 0 from (u_unit r).ne_zero]; dsimp only [u_val]; ring
          · rw [hmul_self 1 0]
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            ring
          · rw [hmul_self 1 1]; simp [Matrix.mul_apply, Fin.sum_univ_two]
            calc (c_loc * (u_val r)⁻¹ * r_loc r + d_loc * (u_val r)⁻¹)
                = (c_loc * r_loc r + d_loc) * (u_val r)⁻¹ := by ring
              _ = 1 := mul_inv_cancel₀ (show u_val r ≠ 0 from (u_unit r).ne_zero)
        have hk''_int : ∀ i j, (k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := fun i j ↦ by
          rw [mem_integralAdeles]; intro v; by_cases hv : v = 𝔭
          · subst hv; rw [HeightOneSpectrum.mem_adicCompletionIntegers]
            fin_cases i <;> fin_cases j
            · change Valued.v ((k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 v) ≤ 1
              rw [hk''_self.1]; exact (Valued.v.map_sub _ _).trans (max_le
                (by rw [map_mul, map_inv₀, hu_val1 r, inv_one, one_mul]; exact hint_le 0 0)
                (by rw [map_mul, map_mul, map_inv₀, hu_val1 r, inv_one, one_mul]; exact mul_le_one' (hr_val (φ r)) (hint_le 1 0)))
            · change Valued.v ((k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 v) ≤ 1
              rw [hk''_self.2.1, map_mul, map_inv₀, hϖ_val]
              exact (mul_le_mul_of_nonneg_left (hφ r) zero_le).trans_eq
                (by rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])
            · change Valued.v ((k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 v) ≤ 1
              rw [hk''_self.2.2.1, map_mul, map_mul, map_inv₀, hu_val1 r, inv_one, one_mul]
              exact mul_le_one' (hint_le 1 0) (by rw [hϖ_val]; exact WithZero.exp_le_one_iff.mpr (by omega))
            · change Valued.v ((k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v) ≤ 1
              rw [hk''_self.2.2.2, map_one]
          · rw [hk''_ne hv]; exact mem_integralAdeles.mp (hk₁_int i j) v
        have hdet_inv_int : (((k''.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
          have hd_rep (s : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : (heckeCosetRep (primeIdeal0 𝔭) hp0 s).det = ϖ_id := by
            dsimp only [heckeCosetRep]
            rw [map_mul,
              show (Matrix.GeneralLinearGroup.upperRightHom (localAdele (primePlace (primeIdeal0 𝔭) hp0) s.out)).det = 1 from Units.ext (by simp),
              one_mul]; exact Units.ext (by simp [diagGL]; rfl)
          have hdet_eq : k''.det = k₁.det * (sc⁻¹).det := by
            dsimp only [k'']; simp only [map_mul, map_inv, hd_rep]
            rw [mul_comm (k₁.det * _), ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
          have hk1_inv := (mem_integralUnits_iff_val_mem_and_inv_mem.mp (det_K1 𝔫ₘ ▸ Subgroup.mem_map_of_mem _ hk₁)).2
          have hsc_det : (((sc⁻¹).det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
            rw [map_inv, inv_inv, mem_integralAdeles]; intro v; rw [HeightOneSpectrum.mem_adicCompletionIntegers]
            by_cases hv : v = 𝔭
            · subst hv; simp [sc, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
                singlePlaceGL_apply_self, u_unit, hu_val1 r]
            · simp [sc, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
                singlePlaceGL_apply_ne 𝔭 _ _ _ hv]
          rw [hdet_eq, mul_inv, Units.val_mul]; exact mul_mem hk1_inv hsc_det
        have hk''_inv_int : ∀ i j, (↑k''⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
          have hinv_eq : (↑k''⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
              (((k''.det)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • Matrix.adjugate (k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
            rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_unit]
          intro i j; rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
          fin_cases i <;> fin_cases j <;> dsimp only <;>
            exact mul_mem hdet_inv_int (by first | exact hk''_int _ _ | exact neg_mem (hk''_int _ _))
        refine mem_level1_iff.mpr ⟨hk''_int, hk''_inv_int,
          mem_completedIdeal_iff_forall_val.mpr fun v ↦ ?_, mem_completedIdeal_iff_forall_val.mpr fun v ↦ ?_⟩
        · by_cases hv : v = 𝔭
          · subst hv; change Valued.v ((k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 v) ≤ _
            rw [hk''_self.2.2.1, hcnt_m1, map_mul, map_mul, map_inv₀, hu_val1 r, inv_one, one_mul, hϖ_val]
            exact (mul_le_mul_of_nonneg_right hc_val zero_le).trans_eq (by rw [← WithZero.exp_add]; congr 1; omega)
          · change Valued.v ((k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 v) ≤ _; rw [hk''_ne hv]
            rw [show FractionalIdeal.count F v (𝔫ₘ₁.1 : FractionalIdeal (𝓞 F)⁰ F) =
              FractionalIdeal.count F v (𝔫ₘ.1 : FractionalIdeal (𝓞 F)⁰ F) by
                rw [count_mul_ideal0, count_mul_ideal0, count_prime_pow_ne hv, count_prime_pow_ne hv]]
            exact mem_completedIdeal_iff_forall_val.mp hk₁_c v
        · by_cases hv : v = 𝔭
          · subst hv; change Valued.v ((k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v - 1) ≤ _
            rw [hk''_self.2.2.2, sub_self, map_zero]; exact zero_le
          · change Valued.v ((k'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v - 1) ≤ _; rw [hk''_ne hv]
            rw [show FractionalIdeal.count F v (𝔫ₘ₁.1 : FractionalIdeal (𝓞 F)⁰ F) =
              FractionalIdeal.count F v (𝔫ₘ.1 : FractionalIdeal (𝓞 F)⁰ F) by
                rw [count_mul_ideal0, count_mul_ideal0, count_prime_pow_ne hv, count_prime_pow_ne hv]]
            exact mem_completedIdeal_iff_forall_val.mp hk₁_d v
      have hsc_inv : rightTranslate sc h = h := by
        rw [rightTranslate_singlePlace_scalar_eq_localCentralChar 𝔭 hh (u_unit r),
          localCentralChar_comp_narrowClassMap_eq_one (dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ (m + 1)).1) ψ 𝔭
            (hu_val1 r) ((hu_sub r).trans (WithZero.exp_le_exp.mpr (by omega))),
          Units.val_one, one_smul]
      have hfac : k₁ * heckeCosetRep (primeIdeal0 𝔭) hp0 r =
          heckeCosetRep (primeIdeal0 𝔭) hp0 (φ r) * (sc * k'') := by
        have hcomm : sc * (k₁ * sc⁻¹) = k₁ := by
          dsimp only [sc]
          rw [← mul_assoc, singlePlaceGL_scalar_comm 𝔭 (u_unit r) k₁, mul_assoc, mul_inv_cancel, mul_one]
        calc k₁ * heckeCosetRep (primeIdeal0 𝔭) hp0 r
            = sc * (k₁ * sc⁻¹) * heckeCosetRep (primeIdeal0 𝔭) hp0 r := by rw [hcomm]
          _ = sc * (heckeCosetRep (primeIdeal0 𝔭) hp0 (φ r) * k'') := by dsimp only [k'']; group
          _ = heckeCosetRep (primeIdeal0 𝔭) hp0 (φ r) * (sc * k'') := by
              rw [← mul_assoc]; dsimp only [sc]; rw [singlePlaceGL_scalar_comm 𝔭 (u_unit r) _, mul_assoc]
      have hrt_mul : ∀ a b : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], ∀ f : AdelicFn F,
          rightTranslate (a * b) f = rightTranslate a (rightTranslate b f) := fun _ _ _ ↦ by ext _ _; simp [rightTranslate, mul_assoc]
      have hk''_fix : rightTranslate k'' h = h := by
        ext z x; exact mem_invariantSubmodule_iff.mp hh.1.1.1.1.2 k'' hk''_mem z x
      rw [← hrt_mul, hfac, hrt_mul, hrt_mul, hk''_fix, hsc_inv]
    calc ∑ r : 𝓞 F ⧸ (primeIdeal0 𝔭).1, rightTranslate k₁ (rightTranslate (heckeCosetRep (primeIdeal0 𝔭) hp0 r) h)
        = ∑ r : 𝓞 F ⧸ (primeIdeal0 𝔭).1, rightTranslate (heckeCosetRep (primeIdeal0 𝔭) hp0 (φ r)) h :=
          Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = ∑ r : 𝓞 F ⧸ (primeIdeal0 𝔭).1, rightTranslate (heckeCosetRep (primeIdeal0 𝔭) hp0 r) h :=
          Fintype.sum_bijective φ hφ_bij _ _ fun _ ↦ rfl
  have hg_mod : heckeU k 𝔫ₘ₁ (primeIdeal0 𝔭) h ∈ ModularForms k (K1 𝔫ₘ) :=
    ⟨⟨⟨hg_cusp.1.1.1.1.1, hg_inv⟩, hg_cusp.1.1.1.2⟩, hg_cusp.1.1.2⟩
  refine ⟨⟨hg_mod, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hg_cusp.2⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hsupp_sub : (narrowRayModulus 𝔫ₘ₁).support ⊆ (narrowRayModulus 𝔫ₘ).support := fun v hv ↦ by
    rw [Modulus.mem_support_iff, narrowRayModulus_finitePart] at hv ⊢
    exact (v.isPrime.mul_le.mp (Ideal.le_of_dvd hv)).elim (fun h ↦ dvd_mul_of_dvd_left (Ideal.dvd_iff_le.mpr h) _)
      fun h ↦ dvd_mul_of_dvd_left (dvd_trans (show v.asIdeal ∣ 𝔭.asIdeal by
        rw [dvd_prime_of_dvd_pow (Ideal.dvd_iff_le.mpr h)]) h𝔭) _
  let 𝔞₁ : idealsPrimeTo (narrowRayModulus 𝔫ₘ₁) :=
    TauCeti.NumberFieldArithmetic.idealsAwayInclusion F hsupp_sub 𝔞
  have hdiam_eq := (diamond_eq_rightTranslate_scalarGL 𝔞
    (by rw [toFractionalIdeal_primeToIdele 𝔫ₘ₁ 𝔞₁]; simp [𝔞₁, TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
    (fun v hv ↦ primeToIdele_apply_eq_one 𝔫ₘ₁ 𝔞₁ (dvd_trans hv (mul_dvd_mul_left 𝔫.1 (pow_dvd_pow _ (Nat.le_succ m)))))
    hg_mod).symm
  have hfa := (Submodule.mem_iInf _).1 hg_cusp.1.2 𝔞₁
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfa
  change rightTranslate (scalarGL (primeToIdele 𝔫ₘ₁ 𝔞₁)) _ = _ at hfa
  rw [hdiam_eq, hfa]
  congr 2; change (ψ (narrowClassMap _ (rayClassMk (narrowRayModulus 𝔫ₘ₁) 𝔞₁)) : ℂˣ) =
    ψ (narrowClassMap _ (rayClassMk (narrowRayModulus 𝔫ₘ) 𝔞))
  congr 1
  have hm_dvd : narrowRayModulus 𝔫ₘ ∣ narrowRayModulus 𝔫ₘ₁ :=
    Modulus.dvd_iff.mpr ⟨mul_dvd_mul_left 𝔫.1 (pow_dvd_pow _ (Nat.le_succ m)), Finset.Subset.refl _⟩
  have hn_dvd : narrowRayModulus 𝔫 ∣ narrowRayModulus 𝔫ₘ :=
    Modulus.dvd_iff.mpr ⟨dvd_mul_right 𝔫.1 (primeIdeal0 𝔭 ^ m).1, Finset.Subset.refl _⟩
  simp only [narrowClassMap]
  rw [show rayClassMk (narrowRayModulus 𝔫ₘ) 𝔞 = classMap hm_dvd (rayClassMk (narrowRayModulus 𝔫ₘ₁) 𝔞₁) from by
    rw [classMap_rayClassMk hm_dvd 𝔞₁]
    exact congrArg (rayClassMk _) (Subtype.ext (by simp [𝔞₁, TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])),
    ← DFunLike.congr_fun (classMap_comp_classMap hn_dvd hm_dvd) (rayClassMk (narrowRayModulus 𝔫ₘ₁) 𝔞₁)]
  rfl

end Lib.HilbertModularForms
