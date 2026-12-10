module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP14
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP19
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

lemma localIwahoriU1Pow_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) {a : ℕ} (ha : 1 ≤ a)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localIwahoriU1Pow F d w hwσ a g =
      if (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
          Valued.v (g.det : New.LocField (w.below F)) = WithZero.exp (-(a : ℤ)) ∧
          Valued.v (g.1 1 0) < 1 ∧ Valued.v (g.1 1 1) = 1
      then localQuadCharVal F d w hwσ ((g.det : New.LocField (w.below F)) / g.1 1 1)
      else 0 := by
  let v := w.below F
  let _ : Fintype (New.ResField v) := Fintype.ofFinite (New.ResField v)
  let I_v := localIwahori v
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  induction m generalizing g with
  | zero =>
    change localConv (w.below F) (localIwahori (w.below F)) (localIwahoriU1 F d w hwσ)
      (localIwahoriTPow F d w hwσ 0) g = _
    have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
    rw [localConv_iwahori_unit_right hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (hU_bi u x hu).2.1)]
    dsimp only [localIwahoriU1]
    have hdc := mem_dc_d1_iff (w.below F) g
    dsimp only at hdc
    simp only [hdc, Nat.zero_add, Nat.cast_one]
  | succ m ih =>
    let a' := m + 1
    have ha'1 : 1 ≤ a' := by omega
    have h_bi := localIwahoriU1Pow_biEquiv_support hd hd8 hσ w hwσ hram a'
    change localIwahoriU1Pow F d w hwσ (a' + 1) g = _
    rw [localIwahoriU1Pow, localConv_iwahoriU1 hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (h_bi.1 u x hu).1)]
    have hih : ∀ x, localIwahoriU1Pow F d w hwσ a' x =
        if (∀ i j : Fin 2, Valued.v (x.1 i j) ≤ 1) ∧
            Valued.v (x.det : New.LocField v) = WithZero.exp (-(a' : ℤ)) ∧
            Valued.v (x.1 1 0) < 1 ∧ Valued.v (x.1 1 1) = 1
        then localQuadCharVal F d w hwσ ((x.det : New.LocField v) / x.1 1 1) else 0 := fun x ↦ ih x ha'1
    by_cases hcond : (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
        Valued.v (g.det : New.LocField v) = WithZero.exp (-((m + 1 + 1 : ℕ) : ℤ)) ∧
        Valued.v (g.1 1 0) < 1 ∧ Valued.v (g.1 1 1) = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      obtain ⟨hint, hdet, h10, h11⟩ := hcond
      have hdiv_le : Valued.v (g.1 0 1 / g.1 1 1) ≤ 1 := by
        rw [map_div₀, h11, div_one]; exact hint 0 1
      let c₀ := IsLocalRing.residue (New.LocInt v) ⟨g.1 0 1 / g.1 1 1, hdiv_le⟩
      have hother : ∀ c : New.ResField v, c ≠ c₀ →
          localQuadCharVal F d w hwσ (ϖ : New.LocField v) *
            localIwahoriU1Pow F d w hwσ a' ((iwahoriR1 v c)⁻¹ * g) = 0 := by
        intro c hc
        rw [hih]
        have hnot : ¬((∀ i j : Fin 2, Valued.v (((iwahoriR1 v c)⁻¹ * g).1 i j) ≤ 1) ∧
            Valued.v (((iwahoriR1 v c)⁻¹ * g).det : New.LocField v) = WithZero.exp (-(a' : ℤ)) ∧
            Valued.v (((iwahoriR1 v c)⁻¹ * g).1 1 0) < 1 ∧
            Valued.v (((iwahoriR1 v c)⁻¹ * g).1 1 1) = 1) := by
          rintro ⟨h_int, -⟩
          obtain ⟨hr00, hr01, _, _⟩ := iwahoriR1_inv_entries v c
          have hm01 : ((iwahoriR1 v c)⁻¹ * g).1 0 1 =
              (ϖ : New.LocField v)⁻¹ * (g.1 0 1 - (repRes v c : New.LocInt v) * g.1 1 1) := by
            rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
          have h01_le := h_int 0 1
          rw [hm01, map_mul, map_inv₀, New.v_uniformizer v] at h01_le
          have hsub_le : Valued.v (g.1 0 1 - (repRes v c : New.LocInt v) * g.1 1 1) ≤
              WithZero.exp (-1) := by
            calc Valued.v _ = WithZero.exp (-1) * ((WithZero.exp (-1))⁻¹ * Valued.v _) := by
                  rw [← mul_assoc, mul_inv_cancel₀ WithZero.exp_ne_zero, one_mul]
              _ ≤ WithZero.exp (-1) * 1 := mul_le_mul_of_nonneg_left h01_le zero_le
              _ = WithZero.exp (-1) := mul_one _
          have h11ne : g.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h11]; exact one_ne_zero)
          have hdiv_lt : Valued.v (g.1 0 1 / g.1 1 1 - (repRes v c : New.LocInt v)) < 1 := by
            rw [show g.1 0 1 - (repRes v c : New.LocInt v) * g.1 1 1 =
                (g.1 0 1 / g.1 1 1 - (repRes v c : New.LocInt v)) * g.1 1 1 by
                field_simp [h11ne], map_mul, h11, mul_one] at hsub_le
            exact hsub_le.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))
          have hres_eq : c₀ = c := by
            change IsLocalRing.residue (New.LocInt v) ⟨g.1 0 1 / g.1 1 1, hdiv_le⟩ = c
            rw [← residue_repRes v c, ← v_sub_lt_one_iff_residue_eq v]
            exact hdiv_lt
          exact hc hres_eq.symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, mul_zero]
      have hsum := Finset.sum_eq_single c₀ (fun c _ hc ↦ hother c hc) (fun h ↦ absurd (Finset.mem_univ c₀) h)
      refine Eq.trans (by convert hsum using 1) ?_
      let h := (iwahoriR1 v c₀)⁻¹ * g
      obtain ⟨hr00, hr01, hr10, hr11⟩ := iwahoriR1_inv_entries v c₀
      have hm00 : h.1 0 0 = (ϖ : New.LocField v)⁻¹ * (g.1 0 0 - (repRes v c₀ : New.LocInt v) * g.1 1 0) := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
      have hm01 : h.1 0 1 = (ϖ : New.LocField v)⁻¹ * (g.1 0 1 - (repRes v c₀ : New.LocInt v) * g.1 1 1) := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
      have hm10 : h.1 1 0 = g.1 1 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
      have hm11 : h.1 1 1 = g.1 1 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
      have h01_lt : Valued.v (g.1 0 1 - (repRes v c₀ : New.LocInt v) * g.1 1 1) < 1 := by
        have h11ne : g.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h11]; exact one_ne_zero)
        rw [show g.1 0 1 - (repRes v c₀ : New.LocInt v) * g.1 1 1 =
            (g.1 0 1 / g.1 1 1 - (repRes v c₀ : New.LocInt v)) * g.1 1 1 by
            field_simp [h11ne], map_mul, h11, mul_one]
        change Valued.v (((⟨g.1 0 1 / g.1 1 1, hdiv_le⟩ : New.LocInt v) : New.LocField v) -
          (repRes v c₀ : New.LocInt v)) < 1
        rw [v_sub_lt_one_iff_residue_eq, residue_repRes]
      have h01_le := val_le_exp_neg_one_of_lt_one v h01_lt
      have hm01_le : Valued.v (h.1 0 1) ≤ 1 := by
        rw [hm01, map_mul, map_inv₀, New.v_uniformizer v]
        calc (WithZero.exp (-1))⁻¹ * Valued.v _ ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_left h01_le zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
      have h00_le : Valued.v (g.1 0 0 - (repRes v c₀ : New.LocInt v) * g.1 1 0) ≤ WithZero.exp (-1) := by
        have hrel : g.1 1 1 * (g.1 0 0 - (repRes v c₀ : New.LocInt v) * g.1 1 0) =
            (g.det : New.LocField v) + (g.1 0 1 - (repRes v c₀ : New.LocInt v) * g.1 1 1) * g.1 1 0 := by
          rw [show (g.det : New.LocField v) = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 from
            Matrix.det_fin_two g.1]; ring
        have hprod := congrArg Valued.v hrel
        rw [map_mul, h11, one_mul] at hprod
        rw [hprod]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [hdet]
          exact WithZero.exp_le_exp.mpr (by omega)
        · rw [map_mul]
          calc Valued.v _ * Valued.v (g.1 1 0) ≤ WithZero.exp (-1) * WithZero.exp (-1) :=
                mul_le_mul' h01_le (val_le_exp_neg_one_of_lt_one v h10)
            _ ≤ WithZero.exp (-1) := by
                rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (by omega)
      have hm00_le : Valued.v (h.1 0 0) ≤ 1 := by
        rw [hm00, map_mul, map_inv₀, New.v_uniformizer v]
        calc (WithZero.exp (-1))⁻¹ * Valued.v _ ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_left h00_le zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
      have hmdet_eq : (h.det : New.LocField v) = (ϖ : New.LocField v)⁻¹ * (g.det : New.LocField v) := by
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, iwahoriR1_det]
      have hmdet : Valued.v (h.det : New.LocField v) = WithZero.exp (-(a' : ℤ)) := by
        rw [hmdet_eq, map_mul, map_inv₀, New.v_uniformizer v, hdet, ← WithZero.exp_neg,
          ← WithZero.exp_add]
        exact congrArg WithZero.exp (by dsimp only [a']; omega)
      have h_mem : (∀ i j : Fin 2, Valued.v (h.1 i j) ≤ 1) ∧
          Valued.v (h.det : New.LocField v) = WithZero.exp (-(a' : ℤ)) ∧
          Valued.v (h.1 1 0) < 1 ∧ Valued.v (h.1 1 1) = 1 :=
        ⟨fun i j ↦ by
          match i, j with
          | 0, 0 => exact hm00_le
          | 0, 1 => exact hm01_le
          | 1, 0 => rw [hm10]; exact h10.le
          | 1, 1 => rw [hm11, h11],
        hmdet, by rw [hm10]; exact h10, by rw [hm11, h11]⟩
      rw [hih, ite_eq_left_iff.mpr fun hm ↦ absurd h_mem hm, hmdet_eq, hm11, mul_div_assoc,
        localQuadCharVal_mul hd hd8 hσ w hwσ hram, localQuadCharVal_inv hd hd8 hσ w hwσ hram,
        ← mul_assoc, ← pow_two, localQuadCharVal_sq w hwσ ϖ.ne_zero, one_mul]
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hcond]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [hih]
      have hnot : ¬((∀ i j : Fin 2, Valued.v (((iwahoriR1 v c)⁻¹ * g).1 i j) ≤ 1) ∧
          Valued.v (((iwahoriR1 v c)⁻¹ * g).det : New.LocField v) = WithZero.exp (-(a' : ℤ)) ∧
          Valued.v (((iwahoriR1 v c)⁻¹ * g).1 1 0) < 1 ∧
          Valued.v (((iwahoriR1 v c)⁻¹ * g).1 1 1) = 1) := by
        rintro ⟨hm_int, hm_det, hm_10, hm_11⟩
        apply hcond
        let h := (iwahoriR1 v c)⁻¹ * g
        have hg_eq : g = iwahoriR1 v c * h := by dsimp only [h]; group
        have hr_int : ∀ i j : Fin 2, Valued.v ((iwahoriR1 v c).1 i j) ≤ 1 := fun i j ↦ by
          match i, j with
          | 0, 0 => change Valued.v (ϖ : New.LocField v) ≤ 1; rw [New.v_uniformizer v]; exact WithZero.exp_le_one_iff.mpr (by omega)
          | 0, 1 => exact (repRes v c).2
          | 1, 0 => change Valued.v (0 : New.LocField v) ≤ 1; simp
          | 1, 1 => change Valued.v (1 : New.LocField v) ≤ 1; simp
        refine ⟨fun i j ↦ by rw [hg_eq, Units.val_mul]; exact v_mat_mul_le v hr_int hm_int i j, ?_, ?_, ?_⟩
        · rw [hg_eq, map_mul, Units.val_mul, map_mul, iwahoriR1_det, New.v_uniformizer v, hm_det,
            ← WithZero.exp_add]
          congr 1; omega
        · have hg10 : g.1 1 0 = h.1 1 0 := by
            rw [hg_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
            change (0 : New.LocField v) * h.1 0 0 + 1 * h.1 1 0 = _; ring
          rw [hg10]; exact hm_10
        · have hg11 : g.1 1 1 = h.1 1 1 := by
            rw [hg_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
            change (0 : New.LocField v) * h.1 0 1 + 1 * h.1 1 1 = _; ring
          rw [hg11]; exact hm_11
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot, mul_zero]

lemma localIwahoriU2Pow_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) {b : ℕ} (hb : 1 ≤ b)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localIwahoriU2Pow F d w hwσ b g =
      if (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
          Valued.v (g.det : New.LocField (w.below F)) = WithZero.exp (-(b : ℤ)) ∧
          Valued.v (g.1 1 0) < 1 ∧ Valued.v (g.1 0 0) = 1
      then localQuadCharVal F d w hwσ (g.1 0 0)
      else 0 := by
  let v := w.below F
  let _ : Fintype (New.ResField v) := Fintype.ofFinite (New.ResField v)
  let I_v := localIwahori v
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  induction m generalizing g with
  | zero =>
    change localConv (w.below F) (localIwahori (w.below F)) (localIwahoriU2 F d w hwσ)
      (localIwahoriTPow F d w hwσ 0) g = _
    have hU_bi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
    rw [localConv_iwahori_unit_right hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (hU_bi u x hu).2.2.2)]
    dsimp only [localIwahoriU2]
    have hdc := mem_dc_d2_iff (w.below F) g
    dsimp only at hdc
    simp only [hdc, Nat.zero_add, Nat.cast_one]
  | succ m ih =>
    let b' := m + 1
    have h_bi := localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram b'
    change localIwahoriU2Pow F d w hwσ (b' + 1) g = _
    rw [localIwahoriU2Pow, localConv_iwahoriU2 hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (h_bi.1 u x hu).1)]
    have hih : ∀ x, localIwahoriU2Pow F d w hwσ b' x =
        if (∀ i j : Fin 2, Valued.v (x.1 i j) ≤ 1) ∧
            Valued.v (x.det : New.LocField v) = WithZero.exp (-(b' : ℤ)) ∧
            Valued.v (x.1 1 0) < 1 ∧ Valued.v (x.1 0 0) = 1
        then localQuadCharVal F d w hwσ (x.1 0 0) else 0 := fun x ↦ ih x (by omega)
    by_cases hcond : (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
        Valued.v (g.det : New.LocField v) = WithZero.exp (-((m + 1 + 1 : ℕ) : ℤ)) ∧
        Valued.v (g.1 1 0) < 1 ∧ Valued.v (g.1 0 0) = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      obtain ⟨hint, hdet, h10, h00⟩ := hcond
      have h10_le := val_le_exp_neg_one_of_lt_one v h10
      have hdiv_le : Valued.v ((ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0) ≤ 1 := by
        rw [map_div₀, h00, div_one, map_mul, map_inv₀, New.v_uniformizer v]
        calc (WithZero.exp (-1))⁻¹ * Valued.v (g.1 1 0)
            ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) := mul_le_mul_of_nonneg_left h10_le zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
      let c₀ := IsLocalRing.residue (New.LocInt v) ⟨(ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0, hdiv_le⟩
      have hother : ∀ c : New.ResField v, c ≠ c₀ →
          localIwahoriU2Pow F d w hwσ b' ((iwahoriR2 v c)⁻¹ * g) = 0 := by
        intro c hc
        rw [hih]
        have hnot : ¬((∀ i j : Fin 2, Valued.v (((iwahoriR2 v c)⁻¹ * g).1 i j) ≤ 1) ∧
            Valued.v (((iwahoriR2 v c)⁻¹ * g).det : New.LocField v) = WithZero.exp (-(b' : ℤ)) ∧
            Valued.v (((iwahoriR2 v c)⁻¹ * g).1 1 0) < 1 ∧
            Valued.v (((iwahoriR2 v c)⁻¹ * g).1 0 0) = 1) := by
          rintro ⟨_, _, hm10_lt, _⟩
          obtain ⟨_, _, hr10, hr11⟩ := iwahoriR2_inv_entries v c
          have hm10 : ((iwahoriR2 v c)⁻¹ * g).1 1 0 =
              (ϖ : New.LocField v)⁻¹ * g.1 1 0 - (repRes v c : New.LocInt v) * g.1 0 0 := by
            rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
          have h00ne : g.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h00]; exact one_ne_zero)
          have hdiv_lt : Valued.v ((ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0 -
              (repRes v c : New.LocInt v)) < 1 := by
            rw [hm10, show (ϖ : New.LocField v)⁻¹ * g.1 1 0 - (repRes v c : New.LocInt v) * g.1 0 0 =
                ((ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0 - (repRes v c : New.LocInt v)) * g.1 0 0 by
                field_simp [h00ne], map_mul, h00, mul_one] at hm10_lt
            exact hm10_lt
          have hres_eq : c₀ = c := by
            change IsLocalRing.residue (New.LocInt v)
              ⟨(ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0, hdiv_le⟩ = c
            rw [← residue_repRes v c, ← v_sub_lt_one_iff_residue_eq v]
            exact hdiv_lt
          exact hc hres_eq.symm
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      have hsum := Finset.sum_eq_single c₀ (fun c _ hc ↦ hother c hc) (fun h ↦ absurd (Finset.mem_univ c₀) h)
      refine Eq.trans (by convert hsum using 1) ?_
      let h := (iwahoriR2 v c₀)⁻¹ * g
      obtain ⟨hr00, hr01, hr10, hr11⟩ := iwahoriR2_inv_entries v c₀
      have hm00 : h.1 0 0 = g.1 0 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
      have hm01 : h.1 0 1 = g.1 0 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
      have hm10 : h.1 1 0 = (ϖ : New.LocField v)⁻¹ * g.1 1 0 - (repRes v c₀ : New.LocInt v) * g.1 0 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
      have hm11 : h.1 1 1 = (ϖ : New.LocField v)⁻¹ * g.1 1 1 - (repRes v c₀ : New.LocInt v) * g.1 0 1 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
      have hm10_lt : Valued.v (h.1 1 0) < 1 := by
        have h00ne : g.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h00]; exact one_ne_zero)
        rw [hm10, show (ϖ : New.LocField v)⁻¹ * g.1 1 0 - (repRes v c₀ : New.LocInt v) * g.1 0 0 =
            ((ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0 - (repRes v c₀ : New.LocInt v)) * g.1 0 0 by
            field_simp [h00ne], map_mul, h00, mul_one]
        change Valued.v (((⟨(ϖ : New.LocField v)⁻¹ * g.1 1 0 / g.1 0 0, hdiv_le⟩ : New.LocInt v) :
          New.LocField v) - (repRes v c₀ : New.LocInt v)) < 1
        rw [v_sub_lt_one_iff_residue_eq, residue_repRes]
      have hm11_le : Valued.v (h.1 1 1) ≤ 1 := by
        have hrel : g.1 0 0 * h.1 1 1 =
            (ϖ : New.LocField v)⁻¹ * (g.det : New.LocField v) + g.1 0 1 * h.1 1 0 := by
          rw [hm10, hm11, show (g.det : New.LocField v) = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 from
            Matrix.det_fin_two g.1]; ring
        have hprod := congrArg Valued.v hrel
        rw [map_mul, h00, one_mul] at hprod
        rw [hprod]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
        · rw [map_mul, map_inv₀, New.v_uniformizer v, hdet, ← WithZero.exp_neg, ← WithZero.exp_add]
          exact WithZero.exp_le_one_iff.mpr (by omega)
        · rw [map_mul]
          exact mul_le_one' (hint 0 1) hm10_lt.le
      have hmdet : Valued.v (h.det : New.LocField v) = WithZero.exp (-(b' : ℤ)) := by
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
          iwahoriR2_det, New.v_uniformizer v, hdet, ← WithZero.exp_neg, ← WithZero.exp_add]
        exact congrArg WithZero.exp (by dsimp only [b']; omega)
      have h_mem : (∀ i j : Fin 2, Valued.v (h.1 i j) ≤ 1) ∧
          Valued.v (h.det : New.LocField v) = WithZero.exp (-(b' : ℤ)) ∧
          Valued.v (h.1 1 0) < 1 ∧ Valued.v (h.1 0 0) = 1 :=
        ⟨fun i j ↦ by
          match i, j with
          | 0, 0 => rw [hm00, h00]
          | 0, 1 => rw [hm01]; exact hint 0 1
          | 1, 0 => exact hm10_lt.le
          | 1, 1 => exact hm11_le,
        hmdet, hm10_lt, by rw [hm00, h00]⟩
      rw [hih, ite_eq_left_iff.mpr fun hm ↦ absurd h_mem hm, hm00]
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hcond]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [hih]
      have hnot : ¬((∀ i j : Fin 2, Valued.v (((iwahoriR2 v c)⁻¹ * g).1 i j) ≤ 1) ∧
          Valued.v (((iwahoriR2 v c)⁻¹ * g).det : New.LocField v) = WithZero.exp (-(b' : ℤ)) ∧
          Valued.v (((iwahoriR2 v c)⁻¹ * g).1 1 0) < 1 ∧
          Valued.v (((iwahoriR2 v c)⁻¹ * g).1 0 0) = 1) := by
        rintro ⟨hm_int, hm_det, hm_10, hm_00⟩
        apply hcond
        let h := (iwahoriR2 v c)⁻¹ * g
        have hg_eq : g = iwahoriR2 v c * h := by dsimp only [h]; group
        have hϖ_lt : Valued.v (ϖ : New.LocField v) < 1 := by
          rw [New.v_uniformizer v]; exact WithZero.exp_lt_one_iff.mpr (by omega)
        have hr_int : ∀ i j : Fin 2, Valued.v ((iwahoriR2 v c).1 i j) ≤ 1 := fun i j ↦ by
          match i, j with
          | 0, 0 => change Valued.v (1 : New.LocField v) ≤ 1; simp
          | 0, 1 => change Valued.v (0 : New.LocField v) ≤ 1; simp
          | 1, 0 =>
            change Valued.v ((ϖ : New.LocField v) * (repRes v c : New.LocInt v)) ≤ 1
            rw [map_mul]; exact mul_le_one' hϖ_lt.le (repRes v c).2
          | 1, 1 => change Valued.v (ϖ : New.LocField v) ≤ 1; exact hϖ_lt.le
        refine ⟨fun i j ↦ by rw [hg_eq, Units.val_mul]; exact v_mat_mul_le v hr_int hm_int i j, ?_, ?_, ?_⟩
        · rw [hg_eq, map_mul, Units.val_mul, map_mul, iwahoriR2_det, New.v_uniformizer v, hm_det,
            ← WithZero.exp_add]
          congr 1; omega
        · have hg10 : g.1 1 0 = (ϖ : New.LocField v) *
              ((repRes v c : New.LocInt v) * h.1 0 0 + h.1 1 0) := by
            rw [hg_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
            change ((ϖ : New.LocField v) * ((repRes v c : New.LocInt v) : New.LocField v)) * h.1 0 0 +
              (ϖ : New.LocField v) * h.1 1 0 = _; ring
          rw [hg10]
          refine val_mul_lt_one_of_lt_of_le Valued.v hϖ_lt ((Valuation.map_add _ _ _).trans (max_le ?_ (hm_int 1 0)))
          rw [map_mul]; exact mul_le_one' (repRes v c).2 (hm_int 0 0)
        · have hg00 : g.1 0 0 = h.1 0 0 := by
            rw [hg_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
            change (1 : New.LocField v) * h.1 0 0 + 0 * h.1 1 0 = _; ring
          rw [hg00]; exact hm_00
      exact ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot

end IwahoriAlgebra

end Lib.HilbertGalois.QBCR
