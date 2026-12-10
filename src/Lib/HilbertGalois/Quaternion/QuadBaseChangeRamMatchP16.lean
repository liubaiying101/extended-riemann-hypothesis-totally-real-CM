module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP06
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP13
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP14
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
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

lemma iwahoriU1_conv_U2 {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localConv (w.below F) (localIwahori (w.below F))
      (localIwahoriU1 F d w hwσ) (localIwahoriU2 F d w hwσ) g =
      (w.below F).q * shiftOp (w.below F)
        (localQuadCharVal F d w hwσ (New.uniformizer (w.below F) : New.LocField (w.below F)))
        (localIwahoriTPow F d w hwσ 0) g := by
  let v := w.below F
  let _ : Fintype (New.ResField v) := Fintype.ofFinite (New.ResField v)
  let I_v := localIwahori v
  let K_v := New.localIntGL (Fin 2) v
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  let s_v : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ
  let d₂ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (ϖ : New.LocField v)])
      (by simp [Matrix.det_diagonal])
  have hbi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  rw [localConv_iwahoriU1 hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (hbi u x hu).2.2.1)]
  by_cases hsK : s_v⁻¹ * g ∈ K_v
  · let s := s_v⁻¹ * g
    have hs_int := ((mem_localIntGL_iff_det v s).mp hsK).1
    have hs_det := ((mem_localIntGL_iff_det v s).mp hsK).2
    have hg_eq : g = s_v * s := by dsimp only [s]; group
    have hϖ_lt : Valued.v (ϖ : New.LocField v) < 1 := by
      rw [New.v_uniformizer v]; exact WithZero.exp_lt_one_iff.mpr (by omega)
    have hterm (c : New.ResField v) :
        localIwahoriU2 F d w hwσ ((iwahoriR1 v c)⁻¹ * g) =
          resQuadChar w hwσ (IsLocalRing.residue (New.LocInt v) ⟨s.1 0 0, hs_int 0 0⟩ -
            c * IsLocalRing.residue (New.LocInt v) ⟨s.1 1 0, hs_int 1 0⟩) := by
      let h := (iwahoriR1 v c)⁻¹ * g
      have hh_eq : h = ((iwahoriR1 v c)⁻¹ * s_v) * s := by dsimp only [h]; rw [hg_eq]; group
      obtain ⟨hr00, hr01, hr10, hr11⟩ := iwahoriR1_inv_entries v c
      have hs00 : s_v.1 0 0 = (ϖ : New.LocField v) := rfl
      have hs01 : s_v.1 0 1 = 0 := rfl
      have hs10 : s_v.1 1 0 = 0 := rfl
      have hs11 : s_v.1 1 1 = (ϖ : New.LocField v) := rfl
      have hmul_rs : ((iwahoriR1 v c)⁻¹ * s_v).1 0 0 = 1 ∧
          ((iwahoriR1 v c)⁻¹ * s_v).1 0 1 = -((repRes v c : New.LocInt v) : New.LocField v) ∧
          ((iwahoriR1 v c)⁻¹ * s_v).1 1 0 = 0 ∧
          ((iwahoriR1 v c)⁻¹ * s_v).1 1 1 = (ϖ : New.LocField v) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01, hs00, hs10]
          change (ϖ : New.LocField v)⁻¹ * (ϖ : New.LocField v) + _ = 1
          rw [inv_mul_cancel₀ ϖ.ne_zero]; ring
        · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01, hs01, hs11]
          change (ϖ : New.LocField v)⁻¹ * 0 + (-(ϖ : New.LocField v)⁻¹ * _) * (ϖ : New.LocField v) = _
          rw [mul_zero, zero_add]; field_simp [ϖ.ne_zero]
        · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11, hs00, hs10]; ring
        · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11, hs01, hs11]; ring
      have hh00 : h.1 0 0 = s.1 0 0 - (repRes v c : New.LocInt v) * s.1 1 0 := by
        rw [hh_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmul_rs.1, hmul_rs.2.1]; ring
      have hh01 : h.1 0 1 = s.1 0 1 - (repRes v c : New.LocInt v) * s.1 1 1 := by
        rw [hh_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmul_rs.1, hmul_rs.2.1]; ring
      have hh10 : h.1 1 0 = (ϖ : New.LocField v) * s.1 1 0 := by
        rw [hh_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmul_rs.2.2.1, hmul_rs.2.2.2]; ring
      have hh11 : h.1 1 1 = (ϖ : New.LocField v) * s.1 1 1 := by
        rw [hh_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmul_rs.2.2.1, hmul_rs.2.2.2]; ring
      have hh_int : ∀ i j : Fin 2, Valued.v (h.1 i j) ≤ 1 := fun i j ↦ by
        match i, j with
        | 0, 0 =>
          rw [hh00, sub_eq_add_neg]
          exact (Valuation.map_add _ _ _).trans (max_le (hs_int 0 0)
            (by rw [Valuation.map_neg, map_mul]; exact mul_le_one' (repRes v c).2 (hs_int 1 0)))
        | 0, 1 =>
          rw [hh01, sub_eq_add_neg]
          exact (Valuation.map_add _ _ _).trans (max_le (hs_int 0 1)
            (by rw [Valuation.map_neg, map_mul]; exact mul_le_one' (repRes v c).2 (hs_int 1 1)))
        | 1, 0 =>
          rw [hh10, map_mul]; exact mul_le_one' hϖ_lt.le (hs_int 1 0)
        | 1, 1 =>
          rw [hh11, map_mul]; exact mul_le_one' hϖ_lt.le (hs_int 1 1)
      have hh_det : Valued.v (h.det : New.LocField v) = WithZero.exp (-1) := by
        have hs_det_s_v : Valued.v (s_v.det : New.LocField v) = WithZero.exp (-2) := by
          rw [show (s_v.det : New.LocField v) = s_v.1.det from rfl, Matrix.det_fin_two,
            hs00, hs01, hs10, hs11, mul_zero, sub_zero, map_mul]
          dsimp only [ϖ]
          rw [New.v_uniformizer v, ← WithZero.exp_add]; rfl
        rw [hh_eq, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
          map_mul, map_mul, map_inv₀, iwahoriR1_det, New.v_uniformizer v, hs_det_s_v, hs_det, mul_one,
          ← WithZero.exp_neg, ← WithZero.exp_add]; rfl
      have hh10_lt : Valued.v (h.1 1 0) < 1 := by
        rw [hh10]; exact val_mul_lt_one_of_lt_of_le Valued.v hϖ_lt (hs_int 1 0)
      have hdc_iff : h ∈ DoubleCoset.doubleCoset d₂ I_v I_v ↔ Valued.v (h.1 0 0) = 1 := by
        rw [show h ∈ DoubleCoset.doubleCoset d₂ I_v I_v ↔ _ from mem_dc_d2_iff v h]
        exact ⟨fun hh ↦ hh.2.2.2, fun h00 ↦ ⟨hh_int, hh_det, hh10_lt, h00⟩⟩
      change (if h ∈ DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.mk''
          (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)]) _) I_v I_v then
          localQuadCharVal F d w hwσ (h.1 0 0) else 0) = _
      have hdc_iff' : h ∈ DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.mk''
            (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)]) (by simp [Matrix.det_diagonal]))
            I_v I_v ↔ Valued.v (h.1 0 0) = 1 := hdc_iff
      rw [show (if h ∈ DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.mk''
              (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)]) _) I_v I_v then
            localQuadCharVal F d w hwσ (h.1 0 0) else 0) =
          (if Valued.v (h.1 0 0) = 1 then localQuadCharVal F d w hwσ (h.1 0 0) else 0) by
          simp only [hdc_iff']]
      rw [resQuadChar_eq_of_val_le hd hd8 hσ w hwσ hram (hh_int 0 0)]
      congr 1
      have hres_eq : (⟨h.1 0 0, hh_int 0 0⟩ : New.LocInt v) =
          ⟨s.1 0 0, hs_int 0 0⟩ - repRes v c * ⟨s.1 1 0, hs_int 1 0⟩ :=
        Subtype.ext hh00
      rw [hres_eq, map_sub, map_mul, residue_repRes]
    have hsum_rew : ∑ c : New.ResField v,
        localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v) *
          localIwahoriU2 F d w hwσ ((iwahoriR1 v c)⁻¹ * g) =
        localQuadCharVal F d w hwσ (ϖ : New.LocField v) *
          ∑ c : New.ResField v,
            resQuadChar w hwσ (IsLocalRing.residue (New.LocInt v) ⟨s.1 0 0, hs_int 0 0⟩ -
              c * IsLocalRing.residue (New.LocInt v) ⟨s.1 1 0, hs_int 1 0⟩) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [hterm c]
    rw [hsum_rew]
    change localQuadCharVal F d w hwσ (ϖ : New.LocField v) * _ =
      (v.q : ℂ) * (localQuadCharVal F d w hwσ (ϖ : New.LocField v) *
        (if s ∈ I_v then localQuadCharVal F d w hwσ (s.1 0 0) else 0))
    by_cases hsI : s ∈ I_v
    · have hs10_lt : Valued.v (s.1 1 0) < 1 := (mem_localIwahori_iff v s).mp hsI |>.2
      have hres10 : IsLocalRing.residue (New.LocInt v) ⟨s.1 1 0, hs_int 1 0⟩ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff]
        exact (Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mpr hs10_lt
      have hs00_v : Valued.v (s.1 0 0) = 1 := (localIwahori_diag_v_eq_one hsI).1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsI h]
      simp_rw [hres10, mul_zero, sub_zero]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        New.card_ResField, ← resQuadChar_eq_of_val_le hd hd8 hσ w hwσ hram (hs_int 0 0),
        ite_eq_left_iff.mpr fun h ↦ absurd hs00_v h]
      ring
    · have hs10_eq : Valued.v (s.1 1 0) = 1 := by
        by_contra hne
        exact hsI ((mem_localIwahori_iff v s).mpr ⟨hsK, lt_of_le_of_ne (hs_int 1 0) hne⟩)
      have hres10 : IsLocalRing.residue (New.LocInt v) ⟨s.1 1 0, hs_int 1 0⟩ ≠ 0 := by
        rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
        intro hmax
        exact not_lt_of_ge hs10_eq.ge ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp hmax)
      rw [sum_resQuadChar_affine hd hd8 hσ w hwσ hram _ _ hres10,
        ite_eq_right_iff.mpr fun h ↦ absurd h hsI, mul_zero, mul_zero]
  · have hsI : s_v⁻¹ * g ∉ I_v := fun h ↦ hsK (localIwahori_le_localIntGL v h)
    have hzero (c : New.ResField v) : localIwahoriU2 F d w hwσ ((iwahoriR1 v c)⁻¹ * g) = 0 := by
      by_contra hne
      let h := (iwahoriR1 v c)⁻¹ * g
      have hdc : h ∈ DoubleCoset.doubleCoset d₂ I_v I_v := by
        dsimp only [localIwahoriU2] at hne
        split_ifs at hne with hm; exact hm; exact absurd rfl hne
      obtain ⟨hint, hdet, h10, h00⟩ := (mem_dc_d2_iff v h).mp hdc
      have hh11_le : Valued.v (h.1 1 1) ≤ WithZero.exp (-1) := by
        have hrel : h.1 0 0 * h.1 1 1 = (h.det : New.LocField v) + h.1 0 1 * h.1 1 0 := by
          rw [show (h.det : New.LocField v) = h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 from
            Matrix.det_fin_two h.1]; ring
        have hprod := congrArg Valued.v hrel
        rw [map_mul, h00, one_mul] at hprod
        rw [hprod]
        refine (Valuation.map_add _ _ _).trans (max_le hdet.le ?_)
        rw [map_mul]
        calc Valued.v (h.1 0 1) * Valued.v (h.1 1 0)
            ≤ 1 * Valued.v (h.1 1 0) := mul_le_mul_of_nonneg_right (hint 0 1) zero_le
          _ = Valued.v (h.1 1 0) := one_mul _
          _ ≤ WithZero.exp (-1) := val_le_exp_neg_one_of_lt_one v h10
      have hh10_le : Valued.v (h.1 1 0) ≤ WithZero.exp (-1) := val_le_exp_neg_one_of_lt_one v h10
      have hg_eq : g = iwahoriR1 v c * h := by dsimp only [h]; group
      obtain ⟨hsinv00, hsinv01, hsinv10, hsinv11⟩ := scalar_inv_entries v ϖ
      have hr00 : (iwahoriR1 v c).1 0 0 = (ϖ : New.LocField v) := rfl
      have hr01 : (iwahoriR1 v c).1 0 1 = ((repRes v c : New.LocInt v) : New.LocField v) := rfl
      have hr10 : (iwahoriR1 v c).1 1 0 = 0 := rfl
      have hr11 : (iwahoriR1 v c).1 1 1 = 1 := rfl
      have hs_v_inv : ∀ i j : Fin 2, Valued.v ((s_v⁻¹ * g).1 i j) ≤ 1 := by
        have hs_inv_entry : ∀ x : New.LocField v,
            Valued.v x ≤ WithZero.exp (-1) → Valued.v ((ϖ : New.LocField v)⁻¹ * x) ≤ 1 := by
          intro x hx
          rw [map_mul, map_inv₀, New.v_uniformizer v]
          calc (WithZero.exp (-1))⁻¹ * Valued.v x ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
                mul_le_mul_of_nonneg_left hx zero_le
            _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
        have hs00 : (s_v⁻¹ * g).1 0 0 = h.1 0 0 + (ϖ : New.LocField v)⁻¹ *
            ((repRes v c : New.LocInt v) * h.1 1 0) := by
          rw [hg_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hsinv00, hsinv01, zero_mul, add_zero,
            Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01, mul_add, ← mul_assoc,
            inv_mul_cancel₀ ϖ.ne_zero, one_mul]
        have hs01 : (s_v⁻¹ * g).1 0 1 = h.1 0 1 + (ϖ : New.LocField v)⁻¹ *
            ((repRes v c : New.LocInt v) * h.1 1 1) := by
          rw [hg_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hsinv00, hsinv01, zero_mul, add_zero,
            Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01, mul_add, ← mul_assoc,
            inv_mul_cancel₀ ϖ.ne_zero, one_mul]
        have hs10 : (s_v⁻¹ * g).1 1 0 = (ϖ : New.LocField v)⁻¹ * h.1 1 0 := by
          rw [hg_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hsinv10, hsinv11, zero_mul, zero_add,
            Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
        have hs11 : (s_v⁻¹ * g).1 1 1 = (ϖ : New.LocField v)⁻¹ * h.1 1 1 := by
          rw [hg_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hsinv10, hsinv11, zero_mul, zero_add,
            Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
        intro i j
        match i, j with
        | 0, 0 =>
          rw [hs00]
          refine (Valuation.map_add _ _ _).trans (max_le (hint 0 0) (hs_inv_entry _ ?_))
          rw [map_mul]
          calc Valued.v ((repRes v c : New.LocInt v) : New.LocField v) * Valued.v (h.1 1 0)
              ≤ 1 * Valued.v (h.1 1 0) := mul_le_mul_of_nonneg_right (repRes v c).2 zero_le
            _ = Valued.v (h.1 1 0) := one_mul _
            _ ≤ WithZero.exp (-1) := hh10_le
        | 0, 1 =>
          rw [hs01]
          refine (Valuation.map_add _ _ _).trans (max_le (hint 0 1) (hs_inv_entry _ ?_))
          rw [map_mul]
          calc Valued.v ((repRes v c : New.LocInt v) : New.LocField v) * Valued.v (h.1 1 1)
              ≤ 1 * Valued.v (h.1 1 1) := mul_le_mul_of_nonneg_right (repRes v c).2 zero_le
            _ = Valued.v (h.1 1 1) := one_mul _
            _ ≤ WithZero.exp (-1) := hh11_le
        | 1, 0 => rw [hs10]; exact hs_inv_entry _ hh10_le
        | 1, 1 => rw [hs11]; exact hs_inv_entry _ hh11_le
      have hs_det : Valued.v ((s_v⁻¹ * g).det : New.LocField v) = 1 := by
        have hsinv_det : Valued.v ((s_v⁻¹).det : New.LocField v) = WithZero.exp 2 := by
          rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀,
            show (s_v.det : New.LocField v) = s_v.1.det from rfl, Matrix.det_fin_two]
          have hs00 : s_v.1 0 0 = (ϖ : New.LocField v) := rfl
          have hs01 : s_v.1 0 1 = 0 := rfl
          have hs10 : s_v.1 1 0 = 0 := rfl
          have hs11 : s_v.1 1 1 = (ϖ : New.LocField v) := rfl
          rw [hs00, hs01, hs10, hs11, mul_zero, sub_zero, map_mul]
          dsimp only [ϖ]
          rw [New.v_uniformizer v, ← WithZero.exp_add, ← WithZero.exp_neg]; rfl
        rw [hg_eq, map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
          hsinv_det, iwahoriR1_det, New.v_uniformizer v, hdet, ← WithZero.exp_add, ← WithZero.exp_add]
        simp
      exact hsK ((mem_localIntGL_iff_det v (s_v⁻¹ * g)).mpr ⟨hs_v_inv, hs_det⟩)
    rw [Finset.sum_congr rfl fun c _ ↦ by rw [hzero c, mul_zero], Finset.sum_const_zero]
    change _ = (v.q : ℂ) * (localQuadCharVal F d w hwσ (ϖ : New.LocField v) *
      (if s_v⁻¹ * g ∈ I_v then _ else 0))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsI, mul_zero, mul_zero]

end IwahoriAlgebra

end Lib.HilbertGalois.QBCR
