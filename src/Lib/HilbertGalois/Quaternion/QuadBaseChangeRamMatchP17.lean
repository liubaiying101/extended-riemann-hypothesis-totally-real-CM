module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP06
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP11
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

lemma iwahoriU2_conv_U1 {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localConv (w.below F) (localIwahori (w.below F))
      (localIwahoriU2 F d w hwσ) (localIwahoriU1 F d w hwσ) g =
      (w.below F).q * shiftOp (w.below F)
        (localQuadCharVal F d w hwσ (New.uniformizer (w.below F) : New.LocField (w.below F)))
        (localIwahoriTPow F d w hwσ 0) g := by
  let v := w.below F
  let _ : Fintype (New.ResField v) := Fintype.ofFinite (New.ResField v)
  let I_v := localIwahori v
  let K_v := New.localIntGL (Fin 2) v
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  let s_v : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ
  let d₁ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(ϖ : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  have hbi := localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
  rw [localConv_iwahoriU2 hd hd8 hσ w hwσ hram _ (fun u hu x ↦ (hbi u x hu).1)]
  by_cases hsI : s_v⁻¹ * g ∈ I_v
  · let s := s_v⁻¹ * g
    have hsK : s ∈ K_v := localIwahori_le_localIntGL v hsI
    have hs_int := ((mem_localIntGL_iff_det v s).mp hsK).1
    have hs_det := ((mem_localIntGL_iff_det v s).mp hsK).2
    have hs10_lt : Valued.v (s.1 1 0) < 1 := (mem_localIwahori_iff v s).mp hsI |>.2
    have hsI_diag := localIwahori_diag_v_eq_one hsI
    have hg_eq : g = s_v * s := by dsimp only [s]; group
    have hϖ_lt : Valued.v (ϖ : New.LocField v) < 1 := by
      rw [New.v_uniformizer v]; exact WithZero.exp_lt_one_iff.mpr (by omega)
    have hterm (c : New.ResField v) :
        localIwahoriU1 F d w hwσ ((iwahoriR2 v c)⁻¹ * g) =
          localQuadCharVal F d w hwσ (ϖ : New.LocField v) *
            localQuadCharVal F d w hwσ (s.1 0 0) := by
      let h := (iwahoriR2 v c)⁻¹ * g
      have hh_eq : h = ((iwahoriR2 v c)⁻¹ * s_v) * s := by dsimp only [h]; rw [hg_eq]; group
      obtain ⟨hr00, hr01, hr10, hr11⟩ := iwahoriR2_inv_entries v c
      have hs00 : s_v.1 0 0 = (ϖ : New.LocField v) := rfl
      have hs01 : s_v.1 0 1 = 0 := rfl
      have hs10 : s_v.1 1 0 = 0 := rfl
      have hs11 : s_v.1 1 1 = (ϖ : New.LocField v) := rfl
      have hmul_rs : ((iwahoriR2 v c)⁻¹ * s_v).1 0 0 = (ϖ : New.LocField v) ∧
          ((iwahoriR2 v c)⁻¹ * s_v).1 0 1 = 0 ∧
          ((iwahoriR2 v c)⁻¹ * s_v).1 1 0 = -(ϖ : New.LocField v) *
            ((repRes v c : New.LocInt v) : New.LocField v) ∧
          ((iwahoriR2 v c)⁻¹ * s_v).1 1 1 = 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01, hs00, hs10]; ring
        · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01, hs01, hs11]; ring
        · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11, hs00, hs10]; ring
        · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11, hs01, hs11]
          change _ * 0 + (ϖ : New.LocField v)⁻¹ * (ϖ : New.LocField v) = 1
          rw [mul_zero, zero_add, inv_mul_cancel₀ ϖ.ne_zero]
      have hh00 : h.1 0 0 = (ϖ : New.LocField v) * s.1 0 0 := by
        rw [hh_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmul_rs.1, hmul_rs.2.1]; ring
      have hh01 : h.1 0 1 = (ϖ : New.LocField v) * s.1 0 1 := by
        rw [hh_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmul_rs.1, hmul_rs.2.1]; ring
      have hh10 : h.1 1 0 = s.1 1 0 - (ϖ : New.LocField v) * (repRes v c : New.LocInt v) * s.1 0 0 := by
        rw [hh_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmul_rs.2.2.1, hmul_rs.2.2.2]; ring
      have hh11 : h.1 1 1 = s.1 1 1 - (ϖ : New.LocField v) * (repRes v c : New.LocInt v) * s.1 0 1 := by
        rw [hh_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hmul_rs.2.2.1, hmul_rs.2.2.2]; ring
      have hsub_lt : Valued.v ((ϖ : New.LocField v) * (repRes v c : New.LocInt v) * s.1 0 1) < 1 :=
        val_mul_lt_one_of_lt_of_le Valued.v
          (val_mul_lt_one_of_lt_of_le Valued.v hϖ_lt (repRes v c).2) (hs_int 0 1)
      have hh11_val : Valued.v (h.1 1 1) = 1 := by
        rw [hh11, sub_eq_add_neg, Valued.v.map_add_of_distinct_val (by
            rw [Valuation.map_neg, hsI_diag.2.1]; exact hsub_lt.ne'),
          hsI_diag.2.1, Valuation.map_neg, max_eq_left hsub_lt.le]
      have hh10_lt : Valued.v (h.1 1 0) < 1 := by
        rw [hh10, sub_eq_add_neg]
        refine (Valuation.map_add _ _ _).trans_lt (max_lt hs10_lt ?_)
        rw [Valuation.map_neg]
        exact val_mul_lt_one_of_lt_of_le Valued.v
          (val_mul_lt_one_of_lt_of_le Valued.v hϖ_lt (repRes v c).2) (hs_int 0 0)
      have hh_det_eq : (h.det : New.LocField v) = (ϖ : New.LocField v) * (s.det : New.LocField v) := by
        rw [hh_eq, map_mul, Units.val_mul,
          show (((iwahoriR2 v c)⁻¹ * s_v).det : New.LocField v) = (ϖ : New.LocField v) by
            rw [show (((iwahoriR2 v c)⁻¹ * s_v).det : New.LocField v) = ((iwahoriR2 v c)⁻¹ * s_v).1.det from rfl,
              Matrix.det_fin_two, hmul_rs.1, hmul_rs.2.1, hmul_rs.2.2.2]; ring]
      have hh_det : Valued.v (h.det : New.LocField v) = WithZero.exp (-1) := by
        rw [hh_det_eq, map_mul, New.v_uniformizer v, hs_det, mul_one]
      have hh_int : ∀ i j : Fin 2, Valued.v (h.1 i j) ≤ 1 := fun i j ↦ by
        match i, j with
        | 0, 0 => rw [hh00, map_mul]; exact mul_le_one' hϖ_lt.le (hs_int 0 0)
        | 0, 1 => rw [hh01, map_mul]; exact mul_le_one' hϖ_lt.le (hs_int 0 1)
        | 1, 0 => exact hh10_lt.le
        | 1, 1 => exact hh11_val.le
      have hdc : h ∈ DoubleCoset.doubleCoset d₁ I_v I_v :=
        (mem_dc_d1_iff v h).mpr ⟨hh_int, hh_det, hh10_lt, hh11_val⟩
      change (if h ∈ DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.mk''
          (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1]) _) I_v I_v then
          localQuadCharVal F d w hwσ ((h.det : New.LocField v) / h.1 1 1) else 0) = _
      have hdc' : h ∈ DoubleCoset.doubleCoset (Matrix.GeneralLinearGroup.mk''
          (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1]) (by simp [Matrix.det_diagonal]))
          I_v I_v := hdc
      rw [ite_eq_left_iff.mpr fun hm ↦ absurd hdc' hm, hh_det_eq, mul_div_assoc,
        localQuadCharVal_mul hd hd8 hσ w hwσ hram]
      congr 1
      have hdiff : Valued.v ((s.det : New.LocField v) / h.1 1 1 - s.1 0 0 * 1) < 1 := by
        have hh11_ne : h.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [hh11_val]; exact one_ne_zero)
        have hmul_rel : ((s.det : New.LocField v) / h.1 1 1 - s.1 0 0 * 1) * h.1 1 1 =
            ((ϖ : New.LocField v) * (repRes v c : New.LocInt v) * s.1 0 1) * s.1 0 0 -
            s.1 0 1 * s.1 1 0 := by
          rw [mul_one, sub_mul, div_mul_cancel₀ _ hh11_ne, hh11,
            show (s.det : New.LocField v) = s.1 0 0 * s.1 1 1 - s.1 0 1 * s.1 1 0 from
              Matrix.det_fin_two s.1]
          ring
        have hlt_prod : Valued.v (((s.det : New.LocField v) / h.1 1 1 - s.1 0 0 * 1) * h.1 1 1) < 1 := by
          rw [hmul_rel, sub_eq_add_neg]
          refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
          · exact val_mul_lt_one_of_lt_of_le Valued.v hsub_lt (hs_int 0 0)
          · rw [Valuation.map_neg]
            exact val_mul_lt_one_of_le_of_lt Valued.v (hs_int 0 1) hs10_lt
        simpa [map_mul, hh11_val] using hlt_prod
      rw [localQuadCharVal_eq_mul_of_sub_lt hd hd8 hσ w hwσ hram hsI_diag.1
        (by simp : Valued.v (1 : New.LocField v) = 1) hdiff, localQuadCharVal_one w hwσ, mul_one]
    have hsum_rew : ∑ c : New.ResField v, localIwahoriU1 F d w hwσ ((iwahoriR2 v c)⁻¹ * g) =
        (v.q : ℂ) * (localQuadCharVal F d w hwσ (ϖ : New.LocField v) *
          localQuadCharVal F d w hwσ (s.1 0 0)) := by
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card, New.card_ResField]
    rw [hsum_rew]
    change _ = (v.q : ℂ) * (localQuadCharVal F d w hwσ (ϖ : New.LocField v) *
      (if s ∈ I_v then localQuadCharVal F d w hwσ (s.1 0 0) else 0))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsI h]
  · change _ = (v.q : ℂ) * (localQuadCharVal F d w hwσ (ϖ : New.LocField v) *
      (if s_v⁻¹ * g ∈ I_v then _ else 0))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsI, mul_zero, mul_zero]
    by_cases hex : ∃ c : New.ResField v, localIwahoriU1 F d w hwσ ((iwahoriR2 v c)⁻¹ * g) ≠ 0
    · obtain ⟨c₀, hc₀⟩ := hex
      let h₀ := (iwahoriR2 v c₀)⁻¹ * g
      have hdc₀ : h₀ ∈ DoubleCoset.doubleCoset d₁ I_v I_v := by
        dsimp only [localIwahoriU1] at hc₀
        split_ifs at hc₀ with hm; exact hm; exact absurd rfl hc₀
      obtain ⟨h0_int, h0_det, h0_10, h0_11⟩ := (mem_dc_d1_iff v h₀).mp hdc₀
      have hh0_00_le : Valued.v (h₀.1 0 0) ≤ WithZero.exp (-1) := by
        have hrel : h₀.1 0 0 * h₀.1 1 1 = (h₀.det : New.LocField v) + h₀.1 0 1 * h₀.1 1 0 := by
          rw [show (h₀.det : New.LocField v) = h₀.1 0 0 * h₀.1 1 1 - h₀.1 0 1 * h₀.1 1 0 from
            Matrix.det_fin_two h₀.1]; ring
        have hprod := congrArg Valued.v hrel
        rw [map_mul, h0_11, mul_one] at hprod
        rw [hprod]
        refine (Valuation.map_add _ _ _).trans (max_le h0_det.le ?_)
        rw [map_mul]
        calc Valued.v (h₀.1 0 1) * Valued.v (h₀.1 1 0)
            ≤ 1 * Valued.v (h₀.1 1 0) := mul_le_mul_of_nonneg_right (h0_int 0 1) zero_le
          _ = Valued.v (h₀.1 1 0) := one_mul _
          _ ≤ WithZero.exp (-1) := val_le_exp_neg_one_of_lt_one v h0_10
      have hg_eq0 : g = iwahoriR2 v c₀ * h₀ := by dsimp only [h₀]; group
      have hg00 : Valued.v (g.1 0 0) ≤ WithZero.exp (-1) := by
        have h : g.1 0 0 = h₀.1 0 0 := by
          rw [hg_eq0, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
          change (1 : New.LocField v) * h₀.1 0 0 + 0 * h₀.1 1 0 = _; ring
        rw [h]; exact hh0_00_le
      have hg01_le : Valued.v (g.1 0 1) ≤ 1 := by
        have h : g.1 0 1 = h₀.1 0 1 := by
          rw [hg_eq0, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
          change (1 : New.LocField v) * h₀.1 0 1 + 0 * h₀.1 1 1 = _; ring
        rw [h]; exact h0_int 0 1
      have hg10 : Valued.v (g.1 1 0) ≤ WithZero.exp (-2) := by
        have h : g.1 1 0 = (ϖ : New.LocField v) *
            ((repRes v c₀ : New.LocInt v) * h₀.1 0 0 + h₀.1 1 0) := by
          rw [hg_eq0, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
          change ((ϖ : New.LocField v) * ((repRes v c₀ : New.LocInt v) : New.LocField v)) * h₀.1 0 0 +
            (ϖ : New.LocField v) * h₀.1 1 0 = _; ring
        rw [h, map_mul, New.v_uniformizer v, show WithZero.exp (-2 : ℤ) = WithZero.exp (-1) * WithZero.exp (-1) from
          by rw [← WithZero.exp_add]; rfl]
        refine mul_le_mul_of_nonneg_left ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) zero_le
        · rw [map_mul]
          calc Valued.v ((repRes v c₀ : New.LocInt v) : New.LocField v) * Valued.v (h₀.1 0 0)
              ≤ 1 * Valued.v (h₀.1 0 0) := mul_le_mul_of_nonneg_right (repRes v c₀).2 zero_le
            _ = Valued.v (h₀.1 0 0) := one_mul _
            _ ≤ WithZero.exp (-1) := hh0_00_le
        · exact val_le_exp_neg_one_of_lt_one v h0_10
      have hg11 : Valued.v (g.1 1 1) ≤ WithZero.exp (-1) := by
        have h : g.1 1 1 = (ϖ : New.LocField v) *
            ((repRes v c₀ : New.LocInt v) * h₀.1 0 1 + h₀.1 1 1) := by
          rw [hg_eq0, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
          change ((ϖ : New.LocField v) * ((repRes v c₀ : New.LocInt v) : New.LocField v)) * h₀.1 0 1 +
            (ϖ : New.LocField v) * h₀.1 1 1 = _; ring
        rw [h, map_mul, New.v_uniformizer v]
        calc WithZero.exp (-1) * Valued.v _ ≤ WithZero.exp (-1) * 1 :=
              mul_le_mul_of_nonneg_left ((Valuation.map_add _ _ _).trans
                (max_le (by rw [map_mul]; exact mul_le_one' (repRes v c₀).2 (h0_int 0 1)) (h0_int 1 1))) zero_le
          _ = WithZero.exp (-1) := mul_one _
      have hgdet : Valued.v (g.det : New.LocField v) = WithZero.exp (-2) := by
        rw [hg_eq0, map_mul, Units.val_mul, map_mul, iwahoriR2_det, New.v_uniformizer v, h0_det,
          ← WithZero.exp_add]; rfl
      obtain ⟨hsinv00, hsinv01, hsinv10, hsinv11⟩ := scalar_inv_entries v ϖ
      have hs00_le : Valued.v ((s_v⁻¹ * g).1 0 0) ≤ 1 := by
        rw [show (s_v⁻¹ * g).1 0 0 = (ϖ : New.LocField v)⁻¹ * g.1 0 0 by
            rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hsinv00, hsinv01]; ring,
          map_mul, map_inv₀, New.v_uniformizer v]
        calc (WithZero.exp (-1))⁻¹ * Valued.v (g.1 0 0) ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_left hg00 zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
      have hs10_lt : Valued.v ((s_v⁻¹ * g).1 1 0) < 1 := by
        rw [show (s_v⁻¹ * g).1 1 0 = (ϖ : New.LocField v)⁻¹ * g.1 1 0 by
            rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hsinv10, hsinv11]; ring,
          map_mul, map_inv₀, New.v_uniformizer v]
        calc (WithZero.exp (-1))⁻¹ * Valued.v (g.1 1 0) ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-2) :=
              mul_le_mul_of_nonneg_left hg10 zero_le
          _ = WithZero.exp (-1) := by
              rw [← WithZero.exp_neg, ← WithZero.exp_add]; simp
          _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
      have hs11_le : Valued.v ((s_v⁻¹ * g).1 1 1) ≤ 1 := by
        rw [show (s_v⁻¹ * g).1 1 1 = (ϖ : New.LocField v)⁻¹ * g.1 1 1 by
            rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hsinv10, hsinv11]; ring,
          map_mul, map_inv₀, New.v_uniformizer v]
        calc (WithZero.exp (-1))⁻¹ * Valued.v (g.1 1 1) ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_left hg11 zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
      have hs_det : Valued.v ((s_v⁻¹ * g).det : New.LocField v) = 1 := by
        rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
          show (s_v.det : New.LocField v) = (ϖ : New.LocField v) * ϖ - 0 * 0 from by
            rw [show (s_v.det : New.LocField v) = s_v.1.det from rfl, Matrix.det_fin_two]; rfl,
          mul_zero, sub_zero, map_mul]
        dsimp only [ϖ]
        rw [New.v_uniformizer v, hgdet, ← WithZero.exp_add, ← WithZero.exp_neg, ← WithZero.exp_add]; simp
      have hg01_val : Valued.v (g.1 0 1) = 1 := by
        by_contra hne
        have hs01_le : Valued.v ((s_v⁻¹ * g).1 0 1) ≤ 1 := by
          rw [show (s_v⁻¹ * g).1 0 1 = (ϖ : New.LocField v)⁻¹ * g.1 0 1 by
              rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hsinv00, hsinv01]; ring,
            map_mul, map_inv₀, New.v_uniformizer v]
          calc (WithZero.exp (-1))⁻¹ * Valued.v (g.1 0 1) ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
                mul_le_mul_of_nonneg_left (val_le_exp_neg_one_of_lt_one v (lt_of_le_of_ne hg01_le hne)) zero_le
            _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
        exact hsI ((mem_localIwahori_iff v (s_v⁻¹ * g)).mpr
          ⟨(mem_localIntGL_iff_det v (s_v⁻¹ * g)).mpr ⟨fun i j ↦ by
            match i, j with
            | 0, 0 => exact hs00_le
            | 0, 1 => exact hs01_le
            | 1, 0 => exact hs10_lt.le
            | 1, 1 => exact hs11_le, hs_det⟩, hs10_lt⟩)
      have hϖg11_le : Valued.v ((ϖ : New.LocField v)⁻¹ * g.1 1 1) ≤ 1 := by
        rw [map_mul, map_inv₀, New.v_uniformizer v]
        calc (WithZero.exp (-1))⁻¹ * Valued.v (g.1 1 1) ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-1) :=
              mul_le_mul_of_nonneg_left hg11 zero_le
          _ = 1 := inv_mul_cancel₀ WithZero.exp_ne_zero
      have hterm (c : New.ResField v) :
          localIwahoriU1 F d w hwσ ((iwahoriR2 v c)⁻¹ * g) =
            localQuadCharVal F d w hwσ ((ϖ : New.LocField v)⁻¹ * (g.det : New.LocField v)) *
              resQuadChar w hwσ (IsLocalRing.residue (New.LocInt v) ⟨(ϖ : New.LocField v)⁻¹ * g.1 1 1, hϖg11_le⟩ -
                c * IsLocalRing.residue (New.LocInt v) ⟨g.1 0 1, hg01_le⟩) := by
        let h := (iwahoriR2 v c)⁻¹ * g
        obtain ⟨hr00, hr01, hr10, hr11⟩ := iwahoriR2_inv_entries v c
        have hh00 : h.1 0 0 = g.1 0 0 := by
          rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
        have hh01 : h.1 0 1 = g.1 0 1 := by
          rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr00, hr01]; ring
        have hh10 : h.1 1 0 = (ϖ : New.LocField v)⁻¹ * g.1 1 0 - (repRes v c : New.LocInt v) * g.1 0 0 := by
          rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
        have hh11 : h.1 1 1 = (ϖ : New.LocField v)⁻¹ * g.1 1 1 - (repRes v c : New.LocInt v) * g.1 0 1 := by
          rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hr10, hr11]; ring
        have hh10_lt : Valued.v (h.1 1 0) < 1 := by
          rw [hh10, sub_eq_add_neg]
          refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul, map_inv₀, New.v_uniformizer v]
            calc (WithZero.exp (-1))⁻¹ * Valued.v (g.1 1 0) ≤ (WithZero.exp (-1))⁻¹ * WithZero.exp (-2) :=
                  mul_le_mul_of_nonneg_left hg10 zero_le
              _ = WithZero.exp (-1) := by rw [← WithZero.exp_neg, ← WithZero.exp_add]; simp
              _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
          · rw [Valuation.map_neg, map_mul]
            calc Valued.v ((repRes v c : New.LocInt v) : New.LocField v) * Valued.v (g.1 0 0)
                ≤ 1 * WithZero.exp (-1) := mul_le_mul' (repRes v c).2 hg00
              _ = WithZero.exp (-1) := one_mul _
              _ < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
        have hh_int : ∀ i j : Fin 2, Valued.v (h.1 i j) ≤ 1 := fun i j ↦ by
          match i, j with
          | 0, 0 => rw [hh00]; exact hg00.trans (WithZero.exp_le_one_iff.mpr (by omega))
          | 0, 1 => rw [hh01]; exact hg01_le
          | 1, 0 => exact hh10_lt.le
          | 1, 1 =>
            rw [hh11, sub_eq_add_neg]
            exact (Valuation.map_add _ _ _).trans (max_le hϖg11_le
              (by rw [Valuation.map_neg, map_mul]; exact mul_le_one' (repRes v c).2 hg01_le))
        have hh_det_eq : (h.det : New.LocField v) = (ϖ : New.LocField v)⁻¹ * (g.det : New.LocField v) := by
          rw [show h = (iwahoriR2 v c)⁻¹ * g from rfl, map_mul, map_inv, Units.val_mul,
            Units.val_inv_eq_inv_val, iwahoriR2_det]
        have hh_det : Valued.v (h.det : New.LocField v) = WithZero.exp (-1) := by
          rw [hh_det_eq, map_mul, map_inv₀, New.v_uniformizer v, hgdet, ← WithZero.exp_neg,
            ← WithZero.exp_add]; simp
        have hdc_iff : h ∈ DoubleCoset.doubleCoset d₁ I_v I_v ↔ Valued.v (h.1 1 1) = 1 := by
          rw [show h ∈ DoubleCoset.doubleCoset d₁ I_v I_v ↔ _ from mem_dc_d1_iff v h]
          exact ⟨fun hh ↦ hh.2.2.2, fun h11 ↦ ⟨hh_int, hh_det, hh10_lt, h11⟩⟩
        change (if h ∈ DoubleCoset.doubleCoset d₁ I_v I_v then
            localQuadCharVal F d w hwσ ((h.det : New.LocField v) / h.1 1 1) else 0) = _
        have hsplit : (if h ∈ DoubleCoset.doubleCoset d₁ I_v I_v then
              localQuadCharVal F d w hwσ ((h.det : New.LocField v) / h.1 1 1) else 0) =
            localQuadCharVal F d w hwσ ((ϖ : New.LocField v)⁻¹ * (g.det : New.LocField v)) *
              (if Valued.v (h.1 1 1) = 1 then localQuadCharVal F d w hwσ (h.1 1 1) else 0) := by
          by_cases h11 : Valued.v (h.1 1 1) = 1
          · have h11' : h ∈ DoubleCoset.doubleCoset d₁ I_v I_v := hdc_iff.mpr h11
            rw [ite_eq_left_iff.mpr fun hm ↦ absurd h11' hm,
              ite_eq_left_iff.mpr fun hm ↦ absurd h11 hm,
              hh_det_eq, div_eq_mul_inv, localQuadCharVal_mul hd hd8 hσ w hwσ hram,
              localQuadCharVal_inv hd hd8 hσ w hwσ hram]
          · have h11' : h ∉ DoubleCoset.doubleCoset d₁ I_v I_v := by rwa [hdc_iff]
            rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h11',
              ite_eq_right_iff.mpr fun hm ↦ absurd hm h11, mul_zero]
        rw [hsplit, resQuadChar_eq_of_val_le hd hd8 hσ w hwσ hram (hh_int 1 1)]
        congr 2
        have hres_eq : (⟨h.1 1 1, hh_int 1 1⟩ : New.LocInt v) =
            ⟨(ϖ : New.LocField v)⁻¹ * g.1 1 1, hϖg11_le⟩ - repRes v c * ⟨g.1 0 1, hg01_le⟩ :=
          Subtype.ext hh11
        rw [hres_eq, map_sub, map_mul, residue_repRes]
      have hres01 : IsLocalRing.residue (New.LocInt v) ⟨g.1 0 1, hg01_le⟩ ≠ 0 := by
        rw [ne_eq, IsLocalRing.residue_eq_zero_iff]
        intro hmax
        exact not_lt_of_ge hg01_val.ge ((Valued.v (R := New.LocField v)).mem_maximalIdeal_iff.mp hmax)
      have hsum_rew : ∑ c : New.ResField v, localIwahoriU1 F d w hwσ ((iwahoriR2 v c)⁻¹ * g) =
          localQuadCharVal F d w hwσ ((ϖ : New.LocField v)⁻¹ * (g.det : New.LocField v)) *
            ∑ c : New.ResField v,
              resQuadChar w hwσ (IsLocalRing.residue (New.LocInt v) ⟨(ϖ : New.LocField v)⁻¹ * g.1 1 1, hϖg11_le⟩ -
                c * IsLocalRing.residue (New.LocInt v) ⟨g.1 0 1, hg01_le⟩) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ hterm c
      rw [hsum_rew, sum_resQuadChar_affine hd hd8 hσ w hwσ hram _ _ hres01, mul_zero]
    · push Not at hex
      exact Finset.sum_eq_zero fun c _ ↦ hex c

lemma localConv_iwahori_unit_left {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (φ : GL (Fin 2) (New.LocField (w.below F)) → ℂ)
    (hφ_left : ∀ u ∈ localIwahori (w.below F), ∀ g,
      φ (u * g) = localQuadCharVal F d w hwσ (u.1 0 0) * φ g)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    localConv (w.below F) (localIwahori (w.below F))
      (localIwahoriTPow F d w hwσ 0) φ g = φ g := by
  let v := w.below F
  let I_v := localIwahori v
  let oneQ : GL (Fin 2) (New.LocField v) ⧸ I_v := QuotientGroup.mk (1 : GL (Fin 2) (New.LocField v))
  rw [localConv, tsum_eq_single oneQ fun r hr ↦ ?_]
  · let u := oneQ.out
    have hu : u ∈ I_v := by
      have hq : (QuotientGroup.mk u : GL (Fin 2) (New.LocField v) ⧸ I_v) =
          QuotientGroup.mk (1 : GL (Fin 2) (New.LocField v)) := Quotient.out_eq' oneQ
      exact I_v.inv_mem (by simpa only [mul_one] using QuotientGroup.eq.mp hq)
    have h1 : localIwahoriTPow F d w hwσ 0 u = localQuadCharVal F d w hwσ (u.1 0 0) := by
      change (if u ∈ I_v then _ else 0) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
    have hu_sq : localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 = 1 :=
      localQuadCharVal_sq w hwσ (Valued.v.zero_iff.not.mp (by rw [(localIwahori_diag_v_eq_one hu).1]; exact one_ne_zero))
    have hu_inv : localQuadCharVal F d w hwσ ((u⁻¹).1 0 0) = localQuadCharVal F d w hwσ (u.1 0 0) :=
      localQuadCharVal_iwahori_inv hd hd8 hσ w hwσ hram hu
    rw [h1, hφ_left u⁻¹ (I_v.inv_mem hu) g, hu_inv]
    calc localQuadCharVal F d w hwσ (u.1 0 0) * (localQuadCharVal F d w hwσ (u.1 0 0) * φ g)
        = localQuadCharVal F d w hwσ (u.1 0 0) ^ 2 * φ g := by ring
      _ = φ g := by rw [hu_sq, one_mul]
  · have hr_not : r.out ∉ I_v := fun hmem ↦ hr (by
      have heq : QuotientGroup.mk r.out = oneQ :=
        QuotientGroup.eq.mpr (by simpa using I_v.inv_mem hmem)
      exact (Quotient.out_eq' r).symm.trans heq)
    have h0 : localIwahoriTPow F d w hwσ 0 r.out = 0 := by
      change (if r.out ∈ I_v then _ else 0) = 0
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hr_not
    rw [h0, zero_mul]

end IwahoriAlgebra

end Lib.HilbertGalois.QBCR
