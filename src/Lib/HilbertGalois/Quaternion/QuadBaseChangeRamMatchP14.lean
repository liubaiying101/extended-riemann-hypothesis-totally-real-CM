module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP13
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section IwahoriAlgebra
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma iwahoriR1_dc {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) :
    let d₁ : GL (Fin 2) (New.LocField v) :=
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
        (by simp [Matrix.det_diagonal])
    iwahoriR1 v c ∈ DoubleCoset.doubleCoset d₁ (localIwahori v) (localIwahori v) := by
  intro d₁
  refine (mem_dc_d1_iff v (iwahoriR1 v c)).mpr ⟨fun i j ↦ ?_, ?_, ?_, ?_⟩
  · match i, j with
    | 0, 0 =>
      change Valued.v (New.uniformizer v : New.LocField v) ≤ 1
      rw [New.v_uniformizer v]; exact WithZero.exp_le_one_iff.mpr (by omega)
    | 0, 1 => exact (repRes v c).2
    | 1, 0 => change Valued.v (0 : New.LocField v) ≤ 1; simp
    | 1, 1 => change Valued.v (1 : New.LocField v) ≤ 1; simp
  · rw [iwahoriR1_det, New.v_uniformizer v]
  · change Valued.v (0 : New.LocField v) < 1; simp
  · change Valued.v (1 : New.LocField v) = 1; simp

lemma iwahoriR2_det {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) : ((iwahoriR2 v c).det : New.LocField v) = (New.uniformizer v : New.LocField v) := by
  rw [show ((iwahoriR2 v c).det : New.LocField v) = (iwahoriR2 v c).1.det from rfl, Matrix.det_fin_two]
  simp [iwahoriR2]

lemma iwahoriR2_inv_entries {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) :
    (iwahoriR2 v c)⁻¹.1 0 0 = 1 ∧
    (iwahoriR2 v c)⁻¹.1 0 1 = 0 ∧
    (iwahoriR2 v c)⁻¹.1 1 0 = -((repRes v c : New.LocInt v) : New.LocField v) ∧
    (iwahoriR2 v c)⁻¹.1 1 1 = (New.uniformizer v : New.LocField v)⁻¹ := by
  have hdet := iwahoriR2_det v c
  rw [gl_fin_two_inv_entries]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (New.uniformizer v : New.LocField v) / ((iwahoriR2 v c).det : New.LocField v) = 1
    rw [hdet, div_self (New.uniformizer v).ne_zero]
  · change -(0 : New.LocField v) / ((iwahoriR2 v c).det : New.LocField v) = 0; simp
  · change -((New.uniformizer v : New.LocField v) * ((repRes v c : New.LocInt v) : New.LocField v)) /
        ((iwahoriR2 v c).det : New.LocField v) = -((repRes v c : New.LocInt v) : New.LocField v)
    rw [hdet, neg_div, mul_div_cancel_left₀ _ (New.uniformizer v).ne_zero]
  · change (1 : New.LocField v) / ((iwahoriR2 v c).det : New.LocField v) = _
    rw [hdet, one_div]

lemma mem_dc_d2_iff {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    let d₂ : GL (Fin 2) (New.LocField v) :=
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
        (by simp [Matrix.det_diagonal])
    g ∈ DoubleCoset.doubleCoset d₂ (localIwahori v) (localIwahori v) ↔
      (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
      Valued.v (g.det : New.LocField v) = WithZero.exp (-1) ∧
      Valued.v (g.1 1 0) < 1 ∧ Valued.v (g.1 0 0) = 1 := by
  intro d₂
  let I_v := localIwahori v
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  have hd2_int : ∀ i j : Fin 2, Valued.v (d₂.1 i j) ≤ 1 := fun i j ↦ by
    match i, j with
    | 0, 0 => change Valued.v (1 : New.LocField v) ≤ 1; simp
    | 0, 1 => change Valued.v (0 : New.LocField v) ≤ 1; simp
    | 1, 0 => change Valued.v (0 : New.LocField v) ≤ 1; simp
    | 1, 1 =>
      change Valued.v (ϖ : New.LocField v) ≤ 1
      rw [New.v_uniformizer v]; exact WithZero.exp_le_one_iff.mpr (by omega)
  have hϖ_lt : Valued.v (ϖ : New.LocField v) < 1 := by
    rw [New.v_uniformizer v]; exact WithZero.exp_lt_one_iff.mpr (by omega)
  constructor
  · intro hg
    rcases DoubleCoset.mem_doubleCoset.mp hg with ⟨a, ha, b, hb, rfl⟩
    have haI := localIwahori_diag_v_eq_one ha
    have hbI := localIwahori_diag_v_eq_one hb
    have ha_int := ((mem_localIntGL_iff_det v a).mp (localIwahori_le_localIntGL v ha)).1
    have hb_int := ((mem_localIntGL_iff_det v b).mp (localIwahori_le_localIntGL v hb)).1
    have ha_det := ((mem_localIntGL_iff_det v a).mp (localIwahori_le_localIntGL v ha)).2
    have hb_det := ((mem_localIntGL_iff_det v b).mp (localIwahori_le_localIntGL v hb)).2
    have hd2_det : Valued.v (d₂.det : New.LocField v) = WithZero.exp (-1) := by
      rw [show (d₂.det : New.LocField v) = d₂.1.det from rfl, Matrix.det_fin_two]
      simp [d₂, New.v_uniformizer v]
    refine ⟨fun i j ↦ v_mat_mul_le v (v_mat_mul_le v ha_int hd2_int) hb_int i j, ?_, ?_, ?_⟩
    · rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
        ha_det, hd2_det, hb_det, one_mul, mul_one]
    · have hmul : (a * d₂ * b).1 1 0 = a.1 1 0 * b.1 0 0 + a.1 1 1 * (ϖ : New.LocField v) * b.1 1 0 := by
        simp [d₂, ϖ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [map_mul, hbI.1, mul_one]; exact haI.2.2.1
      · rw [map_mul, map_mul, haI.2.1, one_mul]
        calc Valued.v (ϖ : New.LocField v) * Valued.v (b.1 1 0)
            ≤ Valued.v (ϖ : New.LocField v) * 1 := mul_le_mul_of_nonneg_left hbI.2.2.1.le zero_le
          _ = Valued.v (ϖ : New.LocField v) := mul_one _
          _ < 1 := hϖ_lt
    · have hmul : (a * d₂ * b).1 0 0 = a.1 0 0 * b.1 0 0 + a.1 0 1 * (ϖ : New.LocField v) * b.1 1 0 := by
        simp [d₂, ϖ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      have ht1 : Valued.v (a.1 0 0 * b.1 0 0) = 1 := by rw [map_mul, haI.1, hbI.1, mul_one]
      have ht2 : Valued.v (a.1 0 1 * (ϖ : New.LocField v) * b.1 1 0) < 1 := by
        rw [map_mul, map_mul]
        calc Valued.v (a.1 0 1) * Valued.v (ϖ : New.LocField v) * Valued.v (b.1 1 0)
            ≤ 1 * Valued.v (ϖ : New.LocField v) * 1 :=
              mul_le_mul' (mul_le_mul_of_nonneg_right (haI.2.2.2 0 1) zero_le) hbI.2.2.1.le
          _ = Valued.v (ϖ : New.LocField v) := by rw [one_mul, mul_one]
          _ < 1 := hϖ_lt
      rw [hmul, Valued.v.map_add_of_distinct_val (by rw [ht1]; exact ht2.ne'), ht1]
      exact max_eq_left ht2.le
  · rintro ⟨hint, hdet, h10, h00⟩
    have h10_le_varpi : Valued.v (g.1 1 0) ≤ WithZero.exp (-1) := val_le_exp_neg_one_of_lt_one v h10
    have hk10_le : Valued.v ((ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0) ≤ 1 := by
      rw [map_div₀, h00, div_one, map_mul, map_inv₀, New.v_uniformizer v]
      calc (WithZero.exp (-1))⁻¹ * Valued.v (g.1 1 0)
          ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) := mul_le_mul_of_nonneg_left h10_le_varpi zero_le
        _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
    let c := IsLocalRing.residue (New.LocInt v) ⟨(ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0, hk10_le⟩
    let r := iwahoriR2 v c
    have hr_dc : r ∈ DoubleCoset.doubleCoset d₂ I_v I_v := by
      let u : GL (Fin 2) (New.LocField v) :=
        Matrix.GeneralLinearGroup.mk''
          (Matrix.of ![![1, 0], ![(ϖ : New.LocField v) * ((repRes v c : New.LocInt v) : New.LocField v), 1]])
          (by rw [Matrix.det_fin_two]; simp)
      have hu_I : u ∈ I_v := by
        rw [mem_localIwahori_iff, mem_localIntGL_iff_det]
        refine ⟨⟨fun i j ↦ ?_, ?_⟩, ?_⟩
        · match i, j with
          | 0, 0 => change Valued.v (1 : New.LocField v) ≤ 1; simp
          | 0, 1 => change Valued.v (0 : New.LocField v) ≤ 1; simp
          | 1, 0 =>
            change Valued.v ((ϖ : New.LocField v) * (repRes v c : New.LocInt v)) ≤ 1
            rw [map_mul, New.v_uniformizer v]
            exact mul_le_one' (WithZero.exp_le_one_iff.mpr (by omega)) (repRes v c).2
          | 1, 1 => change Valued.v (1 : New.LocField v) ≤ 1; simp
        · rw [show (u.det : New.LocField v) = u.1.det from rfl, Matrix.det_fin_two]; simp [u]
        · change Valued.v ((ϖ : New.LocField v) * (repRes v c : New.LocInt v)) < 1
          rw [map_mul]
          calc Valued.v (ϖ : New.LocField v) * Valued.v ((repRes v c : New.LocInt v) : New.LocField v)
              ≤ Valued.v (ϖ : New.LocField v) * 1 := mul_le_mul_of_nonneg_left (repRes v c).2 zero_le
            _ = Valued.v (ϖ : New.LocField v) := mul_one _
            _ < 1 := hϖ_lt
      have hr_eq : r = u * d₂ * 1 := by
        apply Units.ext; ext i j
        rw [Units.val_mul, Units.val_mul, Units.val_one, Matrix.mul_one, Matrix.mul_apply,
          Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [r, iwahoriR2, u, d₂, ϖ]
      exact DoubleCoset.mem_doubleCoset.mpr ⟨u, hu_I, 1, I_v.one_mem, hr_eq⟩
    obtain ⟨hr00, hr01, hr10, hr11⟩ := iwahoriR2_inv_entries v c
    have hm00 : (r⁻¹ * g).1 0 0 = g.1 0 0 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
    have hm01 : (r⁻¹ * g).1 0 1 = g.1 0 1 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
    have hm10 : (r⁻¹ * g).1 1 0 =
        (ϖ : New.LocField v)⁻¹ * g.1 1 0 - (repRes v c : New.LocInt v) * g.1 0 0 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
    have hm11 : (r⁻¹ * g).1 1 1 =
        (ϖ : New.LocField v)⁻¹ * g.1 1 1 - (repRes v c : New.LocInt v) * g.1 0 1 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
    have hm10_lt : Valued.v ((r⁻¹ * g).1 1 0) < 1 := by
      have hg00_ne : g.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h00]; exact one_ne_zero)
      have hsub : Valued.v ((ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0 - (repRes v c : New.LocInt v)) < 1 := by
        change Valued.v (((⟨(ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0, hk10_le⟩ : New.LocInt v) :
          New.LocField v) - (repRes v c : New.LocInt v)) < 1
        rw [v_sub_lt_one_iff_residue_eq, residue_repRes]
      rw [hm10, show (ϖ : New.LocField v)⁻¹ * g.1 1 0 - (repRes v c : New.LocInt v) * g.1 0 0 =
          ((ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0 - (repRes v c : New.LocInt v)) * g.1 0 0 by
          field_simp [hg00_ne], map_mul, h00, mul_one]
      exact hsub
    have hm11_val : Valued.v ((r⁻¹ * g).1 1 1) = 1 := by
      have hrel : g.1 0 0 * (r⁻¹ * g).1 1 1 =
          (ϖ : New.LocField v)⁻¹ * (g.det : New.LocField v) + g.1 0 1 * (r⁻¹ * g).1 1 0 := by
        rw [hm10, hm11, show (g.det : New.LocField v) = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 from
          Matrix.det_fin_two g.1]
        ring
      have ht1_v : Valued.v ((ϖ : New.LocField v)⁻¹ * (g.det : New.LocField v)) = 1 := by
        rw [map_mul, map_inv₀, New.v_uniformizer v, hdet, inv_mul_cancel₀ WithZero.exp_ne_zero]
      have ht2_lt : Valued.v (g.1 0 1 * (r⁻¹ * g).1 1 0) < 1 := by
        rw [map_mul]
        calc Valued.v (g.1 0 1) * Valued.v ((r⁻¹ * g).1 1 0) ≤ 1 * Valued.v ((r⁻¹ * g).1 1 0) :=
              mul_le_mul_of_nonneg_right (hint 0 1) zero_le
          _ = Valued.v ((r⁻¹ * g).1 1 0) := one_mul _
          _ < 1 := hm10_lt
      have hprod := congrArg Valued.v hrel
      rw [map_mul, h00, one_mul, Valued.v.map_add_of_distinct_val (by rw [ht1_v]; exact ht2_lt.ne'),
        ht1_v, max_eq_left ht2_lt.le] at hprod
      exact hprod
    have hmdet : Valued.v ((r⁻¹ * g).det : New.LocField v) = 1 := by
      rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
        iwahoriR2_det, New.v_uniformizer v, hdet, inv_mul_cancel₀ WithZero.exp_ne_zero]
    have hmul_I : r⁻¹ * g ∈ I_v := by
      rw [mem_localIwahori_iff, mem_localIntGL_iff_det]
      refine ⟨⟨fun i j ↦ ?_, hmdet⟩, hm10_lt⟩
      match i, j with
      | 0, 0 => rw [hm00, h00]
      | 0, 1 => rw [hm01]; exact hint 0 1
      | 1, 0 => exact hm10_lt.le
      | 1, 1 => rw [hm11_val]
    rcases DoubleCoset.mem_doubleCoset.mp hr_dc with ⟨a, ha, b, hb, hr_eq⟩
    exact DoubleCoset.mem_doubleCoset.mpr ⟨a, ha, b * (r⁻¹ * g), I_v.mul_mem hb hmul_I, by
      calc g = r * (r⁻¹ * g) := by group
        _ = a * d₂ * b * (r⁻¹ * g) := by rw [hr_eq]
        _ = a * d₂ * (b * (r⁻¹ * g)) := by group⟩

lemma iwahoriR2_dc {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (c : New.ResField v) :
    let d₂ : GL (Fin 2) (New.LocField v) :=
      Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
        (by simp [Matrix.det_diagonal])
    iwahoriR2 v c ∈ DoubleCoset.doubleCoset d₂ (localIwahori v) (localIwahori v) := by
  intro d₂
  refine (mem_dc_d2_iff v (iwahoriR2 v c)).mpr ⟨fun i j ↦ ?_, ?_, ?_, ?_⟩
  · match i, j with
    | 0, 0 => change Valued.v (1 : New.LocField v) ≤ 1; simp
    | 0, 1 => change Valued.v (0 : New.LocField v) ≤ 1; simp
    | 1, 0 =>
      change Valued.v ((New.uniformizer v : New.LocField v) * (repRes v c : New.LocInt v)) ≤ 1
      rw [map_mul, New.v_uniformizer v]
      exact mul_le_one' (WithZero.exp_le_one_iff.mpr (by omega)) (repRes v c).2
    | 1, 1 =>
      change Valued.v (New.uniformizer v : New.LocField v) ≤ 1
      rw [New.v_uniformizer v]; exact WithZero.exp_le_one_iff.mpr (by omega)
  · rw [iwahoriR2_det, New.v_uniformizer v]
  · change Valued.v ((New.uniformizer v : New.LocField v) * (repRes v c : New.LocInt v)) < 1
    rw [map_mul, New.v_uniformizer v]
    calc WithZero.exp (-1) * Valued.v ((repRes v c : New.LocInt v) : New.LocField v)
        ≤ WithZero.exp (-1) * 1 := mul_le_mul_of_nonneg_left (repRes v c).2 zero_le
      _ = WithZero.exp (-1) := mul_one _
      _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
  · change Valued.v (1 : New.LocField v) = 1; simp

lemma iwahoriR1_coset_inj {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {c₁ c₂ : New.ResField v}
    (h : (QuotientGroup.mk (iwahoriR1 v c₁) : GL (Fin 2) (New.LocField v) ⧸ localIwahori v) =
      QuotientGroup.mk (iwahoriR1 v c₂)) : c₁ = c₂ := by
  have hmem := QuotientGroup.eq.mp h
  have hentry := ((mem_localIntGL_iff_det v _).mp (localIwahori_le_localIntGL v hmem)).1 0 1
  obtain ⟨hr00, hr01, _, _⟩ := iwahoriR1_inv_entries v c₁
  have h01 : ((iwahoriR1 v c₁)⁻¹ * iwahoriR1 v c₂).1 0 1 =
      (New.uniformizer v : New.LocField v)⁻¹ *
        ((repRes v c₂ : New.LocInt v) - (repRes v c₁ : New.LocInt v)) := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]
    change _ * ((repRes v c₂ : New.LocInt v) : New.LocField v) + _ * 1 = _
    ring
  rw [h01, map_mul, map_inv₀, New.v_uniformizer v] at hentry
  have hlt : Valued.v (((repRes v c₂ : New.LocInt v) : New.LocField v) -
      ((repRes v c₁ : New.LocInt v) : New.LocField v)) < 1 := by
    have hle : Valued.v (((repRes v c₂ : New.LocInt v) : New.LocField v) -
        ((repRes v c₁ : New.LocInt v) : New.LocField v)) ≤ WithZero.exp (-1) := by
      calc Valued.v _
          = WithZero.exp (-1) * ((WithZero.exp (-1))⁻¹ * Valued.v _) := by
              rw [← mul_assoc, mul_inv_cancel₀ WithZero.exp_ne_zero, one_mul]
        _ ≤ WithZero.exp (-1) * 1 := mul_le_mul_of_nonneg_left hentry zero_le
        _ = WithZero.exp (-1) := mul_one _
    exact hle.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))
  rw [v_sub_lt_one_iff_residue_eq, residue_repRes, residue_repRes] at hlt
  exact hlt.symm

lemma iwahoriR2_coset_inj {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {c₁ c₂ : New.ResField v}
    (h : (QuotientGroup.mk (iwahoriR2 v c₁) : GL (Fin 2) (New.LocField v) ⧸ localIwahori v) =
      QuotientGroup.mk (iwahoriR2 v c₂)) : c₁ = c₂ := by
  have hmem := QuotientGroup.eq.mp h
  have hentry := (mem_localIwahori_iff v _).mp hmem |>.2
  obtain ⟨_, _, hr10, hr11⟩ := iwahoriR2_inv_entries v c₁
  have h10 : ((iwahoriR2 v c₁)⁻¹ * iwahoriR2 v c₂).1 1 0 =
      (repRes v c₂ : New.LocInt v) - (repRes v c₁ : New.LocInt v) := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]
    change _ * 1 + _ * ((New.uniformizer v : New.LocField v) * (repRes v c₂ : New.LocInt v)) = _
    rw [← mul_assoc, inv_mul_cancel₀ (New.uniformizer v).ne_zero, one_mul]; ring
  rw [h10, v_sub_lt_one_iff_residue_eq, residue_repRes, residue_repRes] at hentry
  exact hentry.symm

end IwahoriAlgebra

end Lib.HilbertGalois.QBCR
