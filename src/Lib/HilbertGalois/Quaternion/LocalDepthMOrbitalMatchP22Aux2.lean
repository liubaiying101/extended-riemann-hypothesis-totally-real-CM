module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP22Aux1
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP19
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section OrbitalMatching

omit [IsTotallyReal F] in
lemma diagHConj_mem_iff (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀}
    (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0)
    (r : ℕ) (z : GL (Fin 2) (New.LocField v₀)) :
    z ∈ diagHConj v₀ hr₁0 hr₂0 (diagUr v₀ r) ↔
      z ∈ diagZ v₀ hr₁0 hr₂0 ∧ Valued.v (z.1 0 0) = Valued.v (z.1 1 1) ∧
        Valued.v (z.1 1 1 / z.1 0 0 - 1) ≤ WithZero.exp (-(r : ℤ)) := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  simp only [diagHConj, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨hzZ, t, htK, htz⟩
    have hzm := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 z).mp hzZ
    have hz00 : z.1 0 0 ≠ 0 := left_ne_zero_of_mul (by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.det.ne_zero)
    have ht_eq : t = (diagUr v₀ r)⁻¹ * z * diagUr v₀ r := by rw [← htz]; group
    rw [ht_eq] at htK
    obtain ⟨c, hc⟩ := (K_tree_mem_iff v₀ _).mp htK
    let k := Matrix.GeneralLinearGroup.scalar (Fin 2) c * ((diagUr v₀ r)⁻¹ * z * diagUr v₀ r)
    have hk_mem : k ∈ New.localIntGL (Fin 2) v₀ := hc
    have hk_mat : k.1 = !![c.1 * z.1 0 0, c.1 * (z.1 0 0 - z.1 1 1) * ϖ ^ (-(r : ℤ));
        0, c.1 * z.1 1 1] := by
      rw [scalar_gl_mul_eq, Units.val_mul, Units.val_mul, diagUr_inv v₀ r]
      refine mat_fin2_ext ?_ ?_ ?_ ?_
      · simp only [Matrix.smul_apply, smul_eq_mul, diagUr, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hzm.1, hzm.2, mul_zero, add_zero, zero_add, mul_one, one_mul]
      · simp only [Matrix.smul_apply, smul_eq_mul, diagUr, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hzm.1, hzm.2, mul_zero, add_zero, zero_add, mul_one, one_mul]; ring
      · simp only [Matrix.smul_apply, smul_eq_mul, diagUr, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hzm.2, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      · simp only [Matrix.smul_apply, smul_eq_mul, diagUr, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hzm.2, zero_mul, zero_add, mul_one, one_mul]
    have hdetk := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).2
    have hk00 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 0 0
    have hk11 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 1 1
    have hk01 := ((mem_localIntGL_iff_det v₀ k).mp hk_mem).1 0 1
    rw [Matrix.GeneralLinearGroup.val_det_apply, hk_mat] at hdetk
    rw [hk_mat] at hk00 hk11 hk01
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero] at hdetk hk00 hk11 hk01
    rw [map_mul] at hdetk
    have hcz00 : Valued.v (c.1 * z.1 0 0) = 1 :=
      le_antisymm hk00 (hdetk ▸ mul_le_of_le_one_right zero_le hk11)
    have hcz11 : Valued.v (c.1 * z.1 1 1) = 1 := by rwa [hcz00, one_mul] at hdetk
    refine ⟨hzZ, ?_, ?_⟩
    · have heqv : Valued.v c.1 * Valued.v (z.1 0 0) = Valued.v c.1 * Valued.v (z.1 1 1) := by
        rw [← map_mul, ← map_mul, hcz00, hcz11]
      exact mul_left_cancel₀ (Valued.v.zero_iff.not.mpr c.ne_zero) heqv
    · have hdiv_eq : z.1 1 1 / z.1 0 0 - 1 =
          -(ϖ ^ (r : ℤ) * (c.1 * (z.1 0 0 - z.1 1 1) * ϖ ^ (-(r : ℤ))) / (c.1 * z.1 0 0)) := by
        have hϖr : ϖ ^ (r : ℤ) ≠ 0 := zpow_ne_zero (r : ℤ) hϖ_ne
        have hϖnr : ϖ ^ (-(r : ℤ)) ≠ 0 := zpow_ne_zero (-(r : ℤ)) hϖ_ne
        field_simp [c.ne_zero, hz00, hϖr, hϖnr]
        calc z.1 1 1 - z.1 0 0 = -(z.1 0 0 - z.1 1 1) := by ring
          _ = -((z.1 0 0 - z.1 1 1) * (ϖ ^ (r : ℤ) * ϖ ^ (-(r : ℤ)))) := by
              rw [← zpow_add₀ hϖ_ne, add_neg_cancel, zpow_zero, mul_one]
          _ = -(ϖ ^ (r : ℤ) * (z.1 0 0 - z.1 1 1) * ϖ ^ (-(r : ℤ))) := by ring
      rw [hdiv_eq, Valuation.map_neg, map_div₀, map_mul, v_varpi_zpow, hcz00, div_one]
      calc WithZero.exp (-(r : ℤ)) * Valued.v (c.1 * (z.1 0 0 - z.1 1 1) * ϖ ^ (-(r : ℤ)))
          ≤ WithZero.exp (-(r : ℤ)) * 1 := mul_le_mul_of_nonneg_left hk01 zero_le
        _ = WithZero.exp (-(r : ℤ)) := mul_one _
  · rintro ⟨hzZ, hv_eq, hsub⟩
    have hzm := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 z).mp hzZ
    have hz00 : z.1 0 0 ≠ 0 := left_ne_zero_of_mul (by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.det.ne_zero)
    let c := (Units.mk0 (z.1 0 0) hz00)⁻¹
    have hvc : Valued.v c.1 * Valued.v (z.1 0 0) = 1 := by
      rw [← map_mul]; change Valued.v ((z.1 0 0)⁻¹ * z.1 0 0) = 1; simp [hz00]
    have hvc11 : Valued.v c.1 * Valued.v (z.1 1 1) = 1 := by rw [← hv_eq, hvc]
    refine ⟨hzZ, (diagUr v₀ r)⁻¹ * z * diagUr v₀ r, (K_tree_mem_iff v₀ _).mpr ⟨c, ?_⟩, by group⟩
    let k := Matrix.GeneralLinearGroup.scalar (Fin 2) c * ((diagUr v₀ r)⁻¹ * z * diagUr v₀ r)
    have hk_mat : k.1 = !![c.1 * z.1 0 0, c.1 * (z.1 0 0 - z.1 1 1) * ϖ ^ (-(r : ℤ));
        0, c.1 * z.1 1 1] := by
      rw [scalar_gl_mul_eq, Units.val_mul, Units.val_mul, diagUr_inv v₀ r]
      refine mat_fin2_ext ?_ ?_ ?_ ?_
      · simp only [Matrix.smul_apply, smul_eq_mul, diagUr, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hzm.1, hzm.2, mul_zero, add_zero, zero_add, mul_one, one_mul]
      · simp only [Matrix.smul_apply, smul_eq_mul, diagUr, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hzm.1, hzm.2, mul_zero, add_zero, zero_add, mul_one, one_mul]; ring
      · simp only [Matrix.smul_apply, smul_eq_mul, diagUr, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hzm.2, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      · simp only [Matrix.smul_apply, smul_eq_mul, diagUr, gl_mk''_val,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          hzm.2, zero_mul, zero_add, mul_one, one_mul]
    refine mem_localIntGL_of_entries v₀ ?_ ?_ ?_ ?_ ?_
    · rw [hk_mat]; simp [map_mul, hvc]
    · rw [hk_mat]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have heq01 : c.1 * (z.1 0 0 - z.1 1 1) * ϖ ^ (-(r : ℤ)) =
          -(z.1 1 1 / z.1 0 0 - 1) * ϖ ^ (-(r : ℤ)) := by
        change (z.1 0 0)⁻¹ * (z.1 0 0 - z.1 1 1) * ϖ ^ (-(r : ℤ)) = _
        field_simp [hz00]; ring
      rw [heq01, map_mul, Valuation.map_neg, v_varpi_zpow, neg_neg]
      calc Valued.v (z.1 1 1 / z.1 0 0 - 1) * WithZero.exp (r : ℤ)
          ≤ WithZero.exp (-(r : ℤ)) * WithZero.exp (r : ℤ) :=
            mul_le_mul_of_nonneg_right hsub zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · rw [hk_mat]; simp
    · rw [hk_mat]; simp [map_mul, hvc11]
    · rw [Matrix.GeneralLinearGroup.val_det_apply, hk_mat, Matrix.det_fin_two]
      simp [map_mul, hvc, hvc11]

omit [IsTotallyReal F] in
lemma diagHConj_le_H0 (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀}
    (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) (r : ℕ) :
    diagHConj v₀ hr₁0 hr₂0 (diagUr v₀ r) ≤ diagH0 v₀ hr₁0 hr₂0 := fun z hz ↦ by
  have hz' := (diagHConj_mem_iff v₀ hne hr₁0 hr₂0 r z).mp hz
  rw [diagH0_eq_HConj_zero v₀ hr₁0 hr₂0, diagHConj_mem_iff v₀ hne hr₁0 hr₂0 0 z]
  refine ⟨hz'.1, hz'.2.1, ?_⟩
  have hzm := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 z).mp hz'.1
  have hz11 : z.1 1 1 ≠ 0 := right_ne_zero_of_mul (by
    simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.det.ne_zero)
  have h1 : Valued.v (z.1 1 1 / z.1 0 0) = 1 := by
    rw [map_div₀, hz'.2.1, div_self (Valued.v.zero_iff.not.mpr hz11)]
  simpa using (Valuation.map_sub _ _ _).trans (max_le h1.le (map_one Valued.v).le)

omit [IsTotallyReal F] in
lemma diag_weight (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    {r₁ r₂ : New.LocField v₀} (hne : r₁ ≠ r₂) (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) (r : ℕ) :
    ((Nat.card (diagH0 v₀ hr₁0 hr₂0 ⧸
        (diagH0 v₀ hr₁0 hr₂0 ⊓ diagHConj v₀ hr₁0 hr₂0 (diagUr v₀ r)).subgroupOf
          (diagH0 v₀ hr₁0 hr₂0)) : ℂ) /
      (Nat.card (diagHConj v₀ hr₁0 hr₂0 (diagUr v₀ r) ⧸
        (diagH0 v₀ hr₁0 hr₂0 ⊓ diagHConj v₀ hr₁0 hr₂0 (diagUr v₀ r)).subgroupOf
          (diagHConj v₀ hr₁0 hr₂0 (diagUr v₀ r))) : ℂ)) =
    if r = 0 then 1 else ((v₀.q : ℂ) - 1) * (v₀.q : ℂ) ^ (r - 1) := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let Z := diagZ v₀ hr₁0 hr₂0
  let H0 := diagH0 v₀ hr₁0 hr₂0
  let Hr := diagHConj v₀ hr₁0 hr₂0 (diagUr v₀ r)
  have hinf_eq : H0 ⊓ Hr = Hr := inf_of_le_right (diagHConj_le_H0 v₀ hne hr₁0 hr₂0 r)
  rw [hinf_eq, Subgroup.subgroupOf_self]
  have hcard_top : Nat.card (Hr ⧸ (⊤ : Subgroup Hr)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ QuotientGroup.eq.mpr trivial⟩,
      ⟨QuotientGroup.mk 1⟩⟩
  rw [hcard_top, Nat.cast_one, div_one]
  by_cases hr0 : r = 0
  · subst hr0
    have hH0_eq : H0 = Hr := diagH0_eq_HConj_zero v₀ hr₁0 hr₂0
    rw [← hH0_eq, Subgroup.subgroupOf_self]
    simp only [↓reduceIte]
    have h1 : Nat.card (H0 ⧸ (⊤ : Subgroup H0)) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦ QuotientGroup.eq.mpr trivial⟩,
        ⟨QuotientGroup.mk 1⟩⟩
    rw [h1, Nat.cast_one]
  · simp only [hr0, ↓reduceIte]
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let φ : H0 →* (Rˣ ⧸ congUnitsSubgroup v₀ r) :=
      (QuotientGroup.mk' (congUnitsSubgroup v₀ r)).comp
        { toFun := fun z ↦
            have hzm := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 z.1).mp z.2.1
            have hdet_mul : z.1.1 0 0 * z.1.1 1 1 ≠ 0 := by
              simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hzm.1] using z.1.det.ne_zero
            have hz00 : z.1.1 0 0 ≠ 0 := left_ne_zero_of_mul hdet_mul
            have hz11 : z.1.1 1 1 ≠ 0 := right_ne_zero_of_mul hdet_mul
            have hv_eq : Valued.v (z.1.1 0 0) = Valued.v (z.1.1 1 1) :=
              ((diagHConj_mem_iff v₀ hne hr₁0 hr₂0 0 z.1).mp
                (diagH0_eq_HConj_zero v₀ hr₁0 hr₂0 ▸ z.2)).2.1
            have hv1 : Valued.v (z.1.1 1 1 / z.1.1 0 0) = 1 := by
              rw [map_div₀, hv_eq, div_self (Valued.v.zero_iff.not.mpr hz11)]
            have hv1' : Valued.v (z.1.1 0 0 / z.1.1 1 1) = 1 := by
              rw [map_div₀, hv_eq, div_self (Valued.v.zero_iff.not.mpr hz11)]
            ⟨⟨z.1.1 1 1 / z.1.1 0 0, New.mem_LocInt.mpr hv1.le⟩,
             ⟨z.1.1 0 0 / z.1.1 1 1, New.mem_LocInt.mpr hv1'.le⟩,
             Subtype.ext (by change (z.1.1 1 1 / z.1.1 0 0) * (z.1.1 0 0 / z.1.1 1 1) = 1
                             field_simp [hz00, hz11]),
             Subtype.ext (by change (z.1.1 0 0 / z.1.1 1 1) * (z.1.1 1 1 / z.1.1 0 0) = 1
                             field_simp [hz00, hz11])⟩
          map_one' := by apply Units.ext; apply Subtype.ext; simp
          map_mul' := fun a b ↦ by
            apply Units.ext; apply Subtype.ext
            have ham := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 a.1).mp a.2.1
            have hbm := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 b.1).mp b.2.1
            change (a.1 * b.1).1 1 1 / (a.1 * b.1).1 0 0 =
              (a.1.1 1 1 / a.1.1 0 0) * (b.1.1 1 1 / b.1.1 0 0)
            rw [Units.val_mul]
            simp only [Matrix.mul_apply, Fin.sum_univ_two, ham.1, ham.2, hbm.1, hbm.2,
              mul_zero, add_zero, zero_add]
            ring }
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      induction q using Quotient.inductionOn' with | _ u =>
      let z : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![1, 0; 0, (u.1 : K)]
        (by simp [Matrix.det_fin_two, u.ne_zero])
      have hzZ : z ∈ Z := (diagZ_mem_iff v₀ hne hr₁0 hr₂0 z).mpr ⟨rfl, rfl⟩
      have hzK : z ∈ K_tree v₀ := Subgroup.mem_sup_right <| mem_localIntGL_of_entries v₀
        (by simp [z]) (by simp [z]) (by simp [z]) (by simp [z, New.mem_LocInt.mp u.1.2])
        (by simp [z, Matrix.det_fin_two, v_unit_eq_one v₀ u])
      refine ⟨⟨z, hzZ, hzK⟩, ?_⟩
      change QuotientGroup.mk _ = QuotientGroup.mk u
      congr 1; apply Units.ext; apply Subtype.ext
      change (u.1 : K) / 1 = (u.1 : K); exact div_one _
    have hφ_ker : φ.ker = Hr.subgroupOf H0 := by
      ext z
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, diagHConj_mem_iff v₀ hne hr₁0 hr₂0 r z.1]
      change (QuotientGroup.mk _ : Rˣ ⧸ congUnitsSubgroup v₀ r) = 1 ↔ _
      rw [QuotientGroup.eq_one_iff]
      have hz0 := (diagHConj_mem_iff v₀ hne hr₁0 hr₂0 0 z.1).mp
        (diagH0_eq_HConj_zero v₀ hr₁0 hr₂0 ▸ z.2)
      refine ⟨fun hsub ↦ ⟨z.2.1, hz0.2.1, hsub⟩, fun h ↦ h.2.2⟩
    have heq_card : Nat.card (H0 ⧸ Hr.subgroupOf H0) =
        (v₀.q - 1) * v₀.q ^ (r - 1) := by
      rw [← hφ_ker]
      have := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
      rwa [(card_units_quot_congUnits v₀ r hr_pos).2] at this
    rw [heq_card]
    have hq1 : 1 ≤ v₀.q := le_of_lt v₀.one_lt_q
    push_cast [hq1]; rfl

omit [IsTotallyReal F] in
lemma diag_conj_val (v₀ : New.FinPlace F) {r₁ r₂ : New.LocField v₀}
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) (r : ℕ) :
    ((diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r).1 =
      !![r₁, (r₁ - r₂) * (New.uniformizer v₀ : New.LocField v₀) ^ (-(r : ℤ)); 0, r₂] := by
  rw [Units.val_mul, Units.val_mul, diagUr_inv v₀ r]
  refine mat_fin2_ext ?_ ?_ ?_ ?_
  · simp only [diagUr, diagγ₁, gl_mk''_val,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add,
      mul_one, one_mul]
  · simp only [diagUr, diagγ₁, gl_mk''_val,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add,
      mul_one, one_mul]; ring
  · simp only [diagUr, diagγ₁, gl_mk''_val,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, one_mul]
  · simp only [diagUr, diagγ₁, gl_mk''_val,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add,
      mul_one, one_mul]

omit [IsTotallyReal F] in
lemma diag_H_GL2_iff (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    {r₁ r₂ : New.LocField v₀} (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) (r : ℕ) :
    (diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r ∈ H_GL2 v₀ m ↔
      Valued.v r₁ = 1 ∧ Valued.v r₂ = 1 ∧
      Valued.v (r₁ - r₂) ≤ WithZero.exp (-((m + r : ℕ) : ℤ)) := by
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let ϖ : K := New.uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := Valued.v.zero_iff.not.mp (by rw [New.v_uniformizer]; simp)
  constructor
  · intro hmem
    obtain ⟨z, k, hzk⟩ := (mem_H_GL2_iff v₀ m _).mp hmem
    have hsub_m := fun a b ↦ k.2.2 a b
    have hmat := congrArg Units.val hzk
    rw [diag_conj_val v₀ hr₁0 hr₂0 r,
      show (scalarIntGL v₀ z * k.1).1 = (z.1 : K) • k.1.1 from scalar_gl_mul_eq _ _] at hmat
    have h00 : r₁ = (z.1 : K) * k.1.1 0 0 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hmat
    have h11 : r₂ = (z.1 : K) * k.1.1 1 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) hmat
    have h01 : (r₁ - r₂) * ϖ ^ (-(r : ℤ)) = (z.1 : K) * k.1.1 0 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hmat
    have hm_lt (a : Fin 2) : Valued.v (k.1.1 a a - 1) < 1 := by
      have h : Valued.v (k.1.1 a a - 1) ≤ WithZero.exp (-((m - 1).succ : ℤ)) := by
        simpa [Matrix.sub_apply, Matrix.one_apply] using hsub_m a a
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hm] at h
      exact h.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hv00 : Valued.v r₁ = 1 := by
      rw [h00, map_mul, v_unit_eq_one v₀ z, one_mul]
      exact v_eq_one_of_v_sub_one_lt_one (hm_lt 0)
    have hv11 : Valued.v r₂ = 1 := by
      rw [h11, map_mul, v_unit_eq_one v₀ z, one_mul]
      exact v_eq_one_of_v_sub_one_lt_one (hm_lt 1)
    have hsub : Valued.v (r₁ - r₂) ≤ WithZero.exp (-((m + r : ℕ) : ℤ)) := by
      have hk01 : Valued.v (k.1.1 0 1) ≤ WithZero.exp (-(m : ℤ)) := by
        have h : Valued.v (k.1.1 0 1) ≤ WithZero.exp (-((m - 1).succ : ℤ)) := by
          simpa [Matrix.sub_apply, Matrix.one_apply] using hsub_m 0 1
        rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hm] at h
      have heq : r₁ - r₂ = (z.1 : K) * k.1.1 0 1 * ϖ ^ (r : ℤ) := by
        calc r₁ - r₂ = (r₁ - r₂) * ϖ ^ (-(r : ℤ)) * ϖ ^ (r : ℤ) := by
              rw [mul_assoc, ← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero, mul_one]
          _ = (z.1 : K) * k.1.1 0 1 * ϖ ^ (r : ℤ) := by rw [h01]
      rw [heq, map_mul, map_mul, v_unit_eq_one v₀ z, one_mul, v_varpi_zpow]
      calc Valued.v (k.1.1 0 1) * WithZero.exp (-(r : ℤ))
          ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (-(r : ℤ)) :=
            mul_le_mul_of_nonneg_right hk01 zero_le
        _ = WithZero.exp (-((m + r : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
    exact ⟨hv00, hv11, hsub⟩
  · rintro ⟨hv1, hv2, hsub⟩
    let r₂u : Rˣ :=
      ⟨⟨r₂, New.mem_LocInt.mpr hv2.le⟩, ⟨r₂⁻¹, New.mem_LocInt.mpr (by rw [map_inv₀, hv2, inv_one])⟩,
       Subtype.ext (mul_inv_cancel₀ hr₂0), Subtype.ext (inv_mul_cancel₀ hr₂0)⟩
    let x00 : K := (r₁ - r₂) / (r₂ * ϖ ^ (m : ℤ))
    let x01 : K := ((r₁ - r₂) * ϖ ^ (-(r : ℤ))) / (r₂ * ϖ ^ (m : ℤ))
    have hx00 : Valued.v (1 + ϖ ^ (m : ℤ) * x00 - 1) ≤ WithZero.exp (-(m : ℤ)) := by
      rw [add_sub_cancel_left]
      rw [show ϖ ^ (m : ℤ) * x00 = (r₁ - r₂) / r₂ by dsimp [x00]; field_simp [hϖ_ne, hr₂0]]
      rw [map_div₀, hv2, div_one]
      exact hsub.trans (WithZero.exp_le_exp.mpr (by omega))
    have hx01 : Valued.v (ϖ ^ (m : ℤ) * x01) ≤ WithZero.exp (-(m : ℤ)) := by
      rw [show ϖ ^ (m : ℤ) * x01 = (r₁ - r₂) * ϖ ^ (-(r : ℤ)) / r₂ by
        dsimp [x01]; field_simp [hϖ_ne, hr₂0]]
      rw [map_div₀, map_mul, hv2, div_one, v_varpi_zpow, neg_neg]
      calc Valued.v (r₁ - r₂) * WithZero.exp (r : ℤ)
          ≤ WithZero.exp (-((m + r : ℕ) : ℤ)) * WithZero.exp (r : ℤ) :=
            mul_le_mul_of_nonneg_right hsub zero_le
        _ = WithZero.exp (-(m : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
    let km : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' !![r₁ / r₂, (r₁ - r₂) * ϖ ^ (-(r : ℤ)) / r₂; 0, 1]
      (by simp [Matrix.det_fin_two, hr₁0, hr₂0])
    have hkm_mem : km ∈ New.localCongruence (Fin 2) v₀ (m - 1) := by
      have hkm01 : Valued.v (km.1 0 1) ≤ WithZero.exp (-(m : ℤ)) := by
        have heq_ent : km.1 0 1 = ϖ ^ (m : ℤ) * x01 := by
          dsimp [km, x01]; rw [gl_mk''_val]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [hϖ_ne, hr₂0]
        rw [heq_ent]; exact hx01
      refine ⟨mem_localIntGL_of_entries v₀
        (by simp [km, map_div₀, hv1, hv2])
        (hkm01.trans (WithZero.exp_le_exp.mpr (by omega)))
        (by simp [km]) (by simp [km])
        (by simp [km, Matrix.det_fin_two, map_div₀, hv1, hv2]),
        fun i j ↦ ?_⟩
      change Valued.v ((km.1 - 1) i j) ≤ WithZero.exp (-((m - 1).succ : ℤ))
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
      fin_cases i <;> fin_cases j
      · change Valued.v (km.1 0 0 - 1) ≤ WithZero.exp (-(m : ℤ))
        rw [show km.1 0 0 - 1 = 1 + ϖ ^ (m : ℤ) * x00 - 1 from by
          simp [km, x00]; field_simp [hϖ_ne, hr₂0]]
        exact hx00
      · simpa [Matrix.sub_apply, Matrix.one_apply] using hkm01
      · simp [km]
      · simp [km]
    have heq_ur : (diagUr v₀ r)⁻¹ * diagγ₁ v₀ hr₁0 hr₂0 * diagUr v₀ r = scalarIntGL v₀ r₂u * km := by
      apply Units.ext
      rw [diag_conj_val v₀ hr₁0 hr₂0 r,
        show (New.uniformizer v₀ : K) = ϖ from rfl,
        show (scalarIntGL v₀ r₂u * km).1 = (r₂u.1 : K) • km.1 from scalar_gl_mul_eq _ _]
      refine mat_fin2_ext ?_ ?_ ?_ ?_ <;>
        simp only [km, gl_mk''_val, Matrix.smul_apply, smul_eq_mul, r₂u,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero, mul_one, mul_div_cancel₀ _ hr₂0]
    rw [heq_ur]
    exact (H_GL2 v₀ m).mul_mem (Subgroup.mem_sup_left ⟨r₂u, rfl⟩) (Subgroup.mem_sup_right hkm_mem)

end OrbitalMatching

end Lib.HilbertGalois.LDM
