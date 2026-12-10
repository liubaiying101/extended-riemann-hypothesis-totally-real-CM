module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP20
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP21
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP30
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section BaseCaseMatching
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma iwahoriPsi_summand_eq {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k a : ℕ) (ha : a ≤ k) (g : GL (Fin 2) (New.LocField (w.below F))) :
    let v := w.below F
    let m := min a (k - a)
    localConv v (localIwahori v)
        (localIwahoriU1Pow F d w hwσ a) (localIwahoriU2Pow F d w hwσ (k - a)) g =
      if (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (-(m : ℤ))) ∧
          Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ)) ∧
          Valued.v (g.1 1 0) < WithZero.exp (-(m : ℤ)) ∧
          (if k - a < a then Valued.v (g.1 1 1) = WithZero.exp (-(m : ℤ))
           else if a < k - a then Valued.v (g.1 0 0) = WithZero.exp (-(m : ℤ))
           else Valued.v (g.1 0 0) = WithZero.exp (-(m : ℤ)) ∧
                Valued.v (g.1 1 1) = WithZero.exp (-(m : ℤ)))
      then (v.q : ℂ) ^ m *
        (if k - a < a then localQuadCharVal F d w hwσ ((g.det : New.LocField v) / g.1 1 1)
         else localQuadCharVal F d w hwσ (g.1 0 0))
      else 0 := by
  intro v m
  let ϖ : (New.LocField v)ˣ := New.uniformizer v
  let s_m : GL (Fin 2) (New.LocField v) := Matrix.GeneralLinearGroup.scalar (Fin 2) (ϖ ^ (-(m : ℤ)))
  let h := s_m * g
  have hsm_entry (i j : Fin 2) : h.1 i j = (ϖ : New.LocField v) ^ (-(m : ℤ)) * g.1 i j := by
    change ((Matrix.scalar (Fin 2) ((ϖ ^ (-(m : ℤ)) : (New.LocField v)ˣ).1)) * g.1) i j = _
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, Units.val_zpow_eq_zpow_val]
  have hsm_det : (h.det : New.LocField v) =
      (ϖ : New.LocField v) ^ (-2 * (m : ℤ)) * (g.det : New.LocField v) := by
    rw [show h = s_m * g from rfl, map_mul, Units.val_mul]
    have hsdet : (s_m.det : New.LocField v) = (ϖ : New.LocField v) ^ (-2 * (m : ℤ)) := by
      change (Matrix.scalar (Fin 2) ((ϖ ^ (-(m : ℤ)) : (New.LocField v)ˣ).1)).det = _
      rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two,
        Units.val_zpow_eq_zpow_val, ← zpow_add₀ ϖ.ne_zero]
      congr 1; omega
    rw [hsdet]
  have hv_le (x : New.LocField v) :
      Valued.v ((ϖ : New.LocField v) ^ (-(m : ℤ)) * x) ≤ 1 ↔
        Valued.v x ≤ WithZero.exp (-(m : ℤ)) := by
    rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
      show (-(m : ℤ)) • (-1 : ℤ) = (m : ℤ) by simp]
    constructor <;> intro hle
    · calc Valued.v x = WithZero.exp (-(m : ℤ)) * (WithZero.exp (m : ℤ) * Valued.v x) := by
            rw [← mul_assoc, ← WithZero.exp_add]; simp
        _ ≤ WithZero.exp (-(m : ℤ)) * 1 := mul_le_mul_of_nonneg_left hle zero_le
        _ = WithZero.exp (-(m : ℤ)) := mul_one _
    · calc WithZero.exp (m : ℤ) * Valued.v x ≤ WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) :=
            mul_le_mul_of_nonneg_left hle zero_le
        _ = 1 := by rw [← WithZero.exp_add]; simp
  have hv_lt (x : New.LocField v) :
      Valued.v ((ϖ : New.LocField v) ^ (-(m : ℤ)) * x) < 1 ↔
        Valued.v x < WithZero.exp (-(m : ℤ)) := by
    rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
      show (-(m : ℤ)) • (-1 : ℤ) = (m : ℤ) by simp]
    constructor <;> intro hlt
    · calc Valued.v x = WithZero.exp (-(m : ℤ)) * (WithZero.exp (m : ℤ) * Valued.v x) := by
            rw [← mul_assoc, ← WithZero.exp_add]; simp
        _ < WithZero.exp (-(m : ℤ)) * 1 := mul_lt_mul_of_pos_left hlt WithZero.exp_pos
        _ = WithZero.exp (-(m : ℤ)) := mul_one _
    · calc WithZero.exp (m : ℤ) * Valued.v x < WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) :=
            mul_lt_mul_of_pos_left hlt WithZero.exp_pos
        _ = 1 := by rw [← WithZero.exp_add]; simp
  have hv_eq (x : New.LocField v) :
      Valued.v ((ϖ : New.LocField v) ^ (-(m : ℤ)) * x) = 1 ↔
        Valued.v x = WithZero.exp (-(m : ℤ)) := by
    rw [map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
      show (-(m : ℤ)) • (-1 : ℤ) = (m : ℤ) by simp]
    constructor <;> intro heq
    · calc Valued.v x = WithZero.exp (-(m : ℤ)) * (WithZero.exp (m : ℤ) * Valued.v x) := by
            rw [← mul_assoc, ← WithZero.exp_add]; simp
        _ = WithZero.exp (-(m : ℤ)) * 1 := by rw [heq]
        _ = WithZero.exp (-(m : ℤ)) := mul_one _
    · rw [heq, ← WithZero.exp_add]; simp
  have hv_det_iff (r : ℕ) (hr : 2 * m + r = k) :
      Valued.v (h.det : New.LocField v) = WithZero.exp (-(r : ℤ)) ↔
        Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
    rw [hsm_det, map_mul, map_zpow₀, New.v_uniformizer v, ← WithZero.exp_zsmul,
      show (-2 * (m : ℤ)) • (-1 : ℤ) = 2 * (m : ℤ) by simp]
    constructor <;> intro heq
    · calc Valued.v (g.det : New.LocField v)
          = WithZero.exp (-2 * (m : ℤ)) * (WithZero.exp (2 * (m : ℤ)) * Valued.v (g.det : New.LocField v)) := by
            rw [← mul_assoc, ← WithZero.exp_add]; simp
        _ = WithZero.exp (-2 * (m : ℤ)) * WithZero.exp (-(r : ℤ)) := by rw [heq]
        _ = WithZero.exp (-(k : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
    · rw [heq, ← WithZero.exp_add]; congr 1; omega
  have hχ_pow (x : New.LocField v) :
      localQuadCharVal F d w hwσ (ϖ : New.LocField v) ^ m *
          localQuadCharVal F d w hwσ ((ϖ : New.LocField v) ^ (-(m : ℤ)) * x) =
        localQuadCharVal F d w hwσ x := by
    have hp : localQuadCharVal F d w hwσ (ϖ : New.LocField v) ^ m =
        localQuadCharVal F d w hwσ ((ϖ : New.LocField v) ^ (m : ℤ)) := by
      rw [zpow_natCast]
      induction m with
      | zero => simp [localQuadCharVal_one]
      | succ j ihj => rw [pow_succ', pow_succ', ihj, localQuadCharVal_mul hd hd8 hσ w hwσ hram]
    rw [hp, ← localQuadCharVal_mul hd hd8 hσ w hwσ hram, ← mul_assoc,
      ← zpow_add₀ ϖ.ne_zero, add_neg_cancel, zpow_zero, one_mul]
  rw [localIwahoriU1Pow_conv_U2Pow hd hd8 hσ w hwσ hram a (k - a) g]
  by_cases hlt1 : k - a < a
  · have hm_eq : m = k - a := min_eq_right (le_of_lt hlt1)
    have hr1 : 1 ≤ a - (k - a) := by omega
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlt1.le h', shiftOp_iterate]
    change (v.q : ℂ) ^ m * (localQuadCharVal F d w hwσ (ϖ : New.LocField v) ^ m *
        localIwahoriU1Pow F d w hwσ (a - (k - a)) h) = _
    rw [localIwahoriU1Pow_eq hd hd8 hσ w hwσ hram hr1]
    simp only [hsm_entry, hv_le, hv_lt, hv_eq, hv_det_iff (a - (k - a)) (by omega), hlt1, ↓reduceIte]
    split_ifs with hcond
    · congr 1
      have hdiv_eq : (h.det : New.LocField v) / ((ϖ : New.LocField v) ^ (-(m : ℤ)) * g.1 1 1) =
          (ϖ : New.LocField v) ^ (-(m : ℤ)) * ((g.det : New.LocField v) / g.1 1 1) := by
        rw [hsm_det]
        have hm2 : (-2 * (m : ℤ)) = (-(m : ℤ)) + (-(m : ℤ)) := by omega
        rw [hm2, zpow_add₀ ϖ.ne_zero]
        field_simp [ϖ.ne_zero]
      rw [hdiv_eq, hχ_pow]
    · simp
  · by_cases hlt2 : a < k - a
    · have hm_eq : m = a := min_eq_left (le_of_lt hlt2)
      have hnot : ¬ (k - a ≤ a) := by omega
      have hr1 : 1 ≤ (k - a) - a := by omega
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnot, shiftOp_iterate]
      change (v.q : ℂ) ^ m * (localQuadCharVal F d w hwσ (ϖ : New.LocField v) ^ m *
          localIwahoriU2Pow F d w hwσ ((k - a) - a) h) = _
      rw [localIwahoriU2Pow_eq hd hd8 hσ w hwσ hram hr1]
      simp only [hsm_entry, hv_le, hv_lt, hv_eq, hv_det_iff ((k - a) - a) (by omega), hlt1, hlt2, ↓reduceIte]
      split_ifs with hcond
      · congr 1; exact hχ_pow (g.1 0 0)
      · simp
    · have heq : a = k - a := by omega
      have hle : k - a ≤ a := by omega
      have hm_eq : m = a := by omega
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hle h', show a - (k - a) = 0 by omega,
        shiftOp_iterate]
      change (v.q : ℂ) ^ m * (localQuadCharVal F d w hwσ (ϖ : New.LocField v) ^ m *
          localIwahoriTPow F d w hwσ 0 h) = _
      have h0_def : localIwahoriTPow F d w hwσ 0 h =
          if h ∈ localIwahori v then localQuadCharVal F d w hwσ (h.1 0 0) else 0 := rfl
      rw [h0_def, mem_localIwahori_iff, mem_localIntGL_iff_det]
      have hdet_eq : Valued.v (h.det : New.LocField v) = 1 ↔
          Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ)) := by
        simpa using hv_det_iff 0 (by omega)
      have hdiag_v : ((∀ i j : Fin 2, Valued.v (h.1 i j) ≤ 1) ∧
            Valued.v (h.det : New.LocField v) = 1 ∧ Valued.v (h.1 1 0) < 1) →
          (Valued.v (h.1 0 0) = 1 ∧ Valued.v (h.1 1 1) = 1) := by
        rintro ⟨hint, hdet, h10⟩
        have hmul_eq : h.1 0 0 * h.1 1 1 = (h.det : New.LocField v) + h.1 0 1 * h.1 1 0 := by
          rw [show (h.det : New.LocField v) = h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 from
            Matrix.det_fin_two h.1]; ring
        have h0110 : Valued.v (h.1 0 1 * h.1 1 0) < 1 :=
          val_mul_lt_one_of_le_of_lt Valued.v (hint 0 1) h10
        have hprod_eq : Valued.v (h.1 0 0) * Valued.v (h.1 1 1) = 1 := by
          rw [← map_mul, hmul_eq, Valued.v.map_add_of_distinct_val (by rw [hdet]; exact h0110.ne'), hdet]
          exact max_eq_left h0110.le
        exact ⟨le_antisymm (hint 0 0) (by
            by_contra! hlt
            have : Valued.v (h.1 0 0) * Valued.v (h.1 1 1) < 1 :=
              mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt (hint 1 1) zero_le zero_lt_one
            exact this.ne hprod_eq),
          le_antisymm (hint 1 1) (by
            by_contra! hlt
            have : Valued.v (h.1 0 0) * Valued.v (h.1 1 1) < 1 :=
              mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hint 0 0) hlt zero_le zero_lt_one
            exact this.ne hprod_eq)⟩
      have hcond_iff :
          (((∀ i j : Fin 2, Valued.v (h.1 i j) ≤ 1) ∧ Valued.v (h.det : New.LocField v) = 1) ∧
            Valued.v (h.1 1 0) < 1) ↔
          ((∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (-(m : ℤ))) ∧
            Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ)) ∧
            Valued.v (g.1 1 0) < WithZero.exp (-(m : ℤ)) ∧
            Valued.v (g.1 0 0) = WithZero.exp (-(m : ℤ)) ∧
            Valued.v (g.1 1 1) = WithZero.exp (-(m : ℤ))) := by
        constructor
        · rintro ⟨⟨hint, hdet⟩, h10⟩
          have hd := hdiag_v ⟨hint, hdet, h10⟩
          refine ⟨fun i j ↦ (hv_le (g.1 i j)).mp (by simpa [hsm_entry] using hint i j),
            hdet_eq.mp hdet, (hv_lt (g.1 1 0)).mp (by simpa [hsm_entry] using h10),
            (hv_eq (g.1 0 0)).mp (by simpa [hsm_entry] using hd.1),
            (hv_eq (g.1 1 1)).mp (by simpa [hsm_entry] using hd.2)⟩
        · rintro ⟨hint, hdet, h10, -, -⟩
          refine ⟨⟨fun i j ↦ by rw [hsm_entry]; exact (hv_le (g.1 i j)).mpr (hint i j),
            hdet_eq.mpr hdet⟩, by rw [hsm_entry]; exact (hv_lt (g.1 1 0)).mpr h10⟩
      simp only [hcond_iff, hlt1, hlt2, ↓reduceIte]
      split_ifs with hc
      · congr 1; rw [hsm_entry 0 0, hχ_pow]
      · simp

lemma iwahoriPsi_support_ball {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (g : GL (Fin 2) (New.LocField (w.below F)))
    (hg : iwahoriPsi F d w hwσ k g ≠ 0) :
    (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ 1) ∧
      Valued.v (g.det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)) := by
  dsimp only [iwahoriPsi] at hg
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  rw [iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))] at hne
  by_cases hcond : (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (-((min a (k - a) : ℕ) : ℤ))) ∧
      Valued.v (g.det : New.LocField (w.below F)) = WithZero.exp (-(k : ℤ)) ∧
      Valued.v (g.1 1 0) < WithZero.exp (-((min a (k - a) : ℕ) : ℤ)) ∧
      (if k - a < a then Valued.v (g.1 1 1) = WithZero.exp (-((min a (k - a) : ℕ) : ℤ))
       else if a < k - a then Valued.v (g.1 0 0) = WithZero.exp (-((min a (k - a) : ℕ) : ℤ))
       else Valued.v (g.1 0 0) = WithZero.exp (-((min a (k - a) : ℕ) : ℤ)) ∧
            Valued.v (g.1 1 1) = WithZero.exp (-((min a (k - a) : ℕ) : ℤ)))
  · exact ⟨fun i j ↦ (hcond.1 i j).trans (WithZero.exp_le_one_iff.mpr
      (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))), hcond.2.1⟩
  · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hcond) hne

lemma iwahoriPsi_eq_of_val {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (k : ℕ) (g : GL (Fin 2) (New.LocField (w.below F))) :
    let v := w.below F
    (∀ m : ℕ, 2 * m ≤ k →
      (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (-(m : ℤ))) →
      Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ)) →
      Valued.v (g.1 1 0) < WithZero.exp (-(m : ℤ)) →
      Valued.v (g.1 0 0) = WithZero.exp (-(m : ℤ)) →
      iwahoriPsi F d w hwσ k g = (v.q : ℂ) ^ m * localQuadCharVal F d w hwσ (g.1 0 0)) ∧
    (∀ m : ℕ, 2 * m < k →
      (∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (-(m : ℤ))) →
      Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ)) →
      Valued.v (g.1 1 0) < WithZero.exp (-(m : ℤ)) →
      Valued.v (g.1 1 1) = WithZero.exp (-(m : ℤ)) →
      iwahoriPsi F d w hwσ k g =
        (v.q : ℂ) ^ m * localQuadCharVal F d w hwσ ((g.det : New.LocField v) / g.1 1 1)) := by
  intro v
  have h_excl (m : ℕ) (hm : 2 * m < k)
      (hint : ∀ i j : Fin 2, Valued.v (g.1 i j) ≤ WithZero.exp (-(m : ℤ)))
      (hdet : Valued.v (g.det : New.LocField v) = WithZero.exp (-(k : ℤ)))
      (h10 : Valued.v (g.1 1 0) < WithZero.exp (-(m : ℤ)))
      (h00 : Valued.v (g.1 0 0) = WithZero.exp (-(m : ℤ)))
      (h11 : Valued.v (g.1 1 1) = WithZero.exp (-(m : ℤ))) : False := by
    have hrel : g.1 0 0 * g.1 1 1 = (g.det : New.LocField v) + g.1 0 1 * g.1 1 0 := by
      rw [show (g.det : New.LocField v) = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 from
        Matrix.det_fin_two g.1]; ring
    have hL : Valued.v (g.1 0 0 * g.1 1 1) = WithZero.exp (-2 * (m : ℤ)) := by
      rw [map_mul, h00, h11, ← WithZero.exp_add]; congr 1; omega
    have hR1 : Valued.v (g.det : New.LocField v) < WithZero.exp (-2 * (m : ℤ)) := by
      rw [hdet]; exact WithZero.exp_lt_exp.mpr (by omega)
    have hR2 : Valued.v (g.1 0 1 * g.1 1 0) < WithZero.exp (-2 * (m : ℤ)) := by
      rw [map_mul, show (-2 * (m : ℤ)) = -(m : ℤ) + -(m : ℤ) by omega, WithZero.exp_add]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hint 0 1) h10 zero_le WithZero.exp_pos
    have hR := (Valuation.map_add _ _ _).trans_lt (max_lt hR1 hR2)
    rw [← hrel, hL] at hR
    exact lt_irrefl _ hR
  refine ⟨fun m hm hint hdet h10 h00 ↦ ?_, fun m hm hint hdet h10 h11 ↦ ?_⟩
  · have hsum : iwahoriPsi F d w hwσ k g =
        localConv v (localIwahori v)
          (localIwahoriU1Pow F d w hwσ m) (localIwahoriU2Pow F d w hwσ (k - m)) g := by
      dsimp only [iwahoriPsi]
      refine Finset.sum_eq_single m (fun a ha hne ↦ ?_) (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k a ha_le g]
      refine ite_eq_right_iff.mpr fun hc ↦ ?_
      exfalso
      let m' := min a (k - a)
      rcases lt_trichotomy m' m with hlt | heq | hgt
      · have h0 : Valued.v (g.1 0 0) < WithZero.exp (-(m' : ℤ)) :=
          (hint 0 0).trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        have h1 : Valued.v (g.1 1 1) < WithZero.exp (-(m' : ℤ)) :=
          (hint 1 1).trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        have hc4 := hc.2.2.2
        split_ifs at hc4
        · exact h1.ne hc4
        · exact h0.ne hc4
        · exact h0.ne hc4.1
      · have hlt_m : 2 * m < k := by
          rcases lt_trichotomy a (k - a) with hlt' | heq' | hgt'
          · have : m' = a := min_eq_left hlt'.le; omega
          · omega
          · omega
        have hc4 := hc.2.2.2
        by_cases hca : k - a < a
        · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hca h'] at hc4
          have h11' : Valued.v (g.1 1 1) = WithZero.exp (-(m : ℤ)) := by rw [← heq]; exact hc4
          exact h_excl m hlt_m hint hdet h10 h00 h11'
        · by_cases hac : a < k - a
          · omega
          · omega
      · have h0 : Valued.v (g.1 0 0) ≤ WithZero.exp (-(m' : ℤ)) := hc.1 0 0
        have hlt' : Valued.v (g.1 0 0) < WithZero.exp (-(m : ℤ)) :=
          h0.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        exact hlt'.ne h00
    rw [hsum, iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k m (by omega) g]
    have hnot : ¬ (k - m < m) := by omega
    have hm_eq : min m (k - m) = m := min_eq_left (by omega)
    simp only [hm_eq, hnot, ↓reduceIte]
    by_cases hlt' : m < k - m
    · simp only [hlt', ↓reduceIte]
      exact ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hint, hdet, h10, h00⟩ h'
    · have heq : 2 * m = k := by omega
      have h11' : Valued.v (g.1 1 1) = WithZero.exp (-(m : ℤ)) := by
        have hrel : g.1 0 0 * g.1 1 1 = (g.det : New.LocField v) + g.1 0 1 * g.1 1 0 := by
          rw [show (g.det : New.LocField v) = g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 from
            Matrix.det_fin_two g.1]; ring
        have h0110 : Valued.v (g.1 0 1 * g.1 1 0) < WithZero.exp (-(k : ℤ)) := by
          rw [map_mul, show -(k : ℤ) = -(m : ℤ) + -(m : ℤ) by omega, WithZero.exp_add]
          exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hint 0 1) h10 zero_le WithZero.exp_pos
        have hprod : Valued.v (g.1 0 0) * Valued.v (g.1 1 1) = WithZero.exp (-(k : ℤ)) := by
          rw [← map_mul, hrel, Valued.v.map_add_of_distinct_val (by rw [hdet]; exact h0110.ne'), hdet]
          exact max_eq_left h0110.le
        rw [h00] at hprod
        calc Valued.v (g.1 1 1)
            = WithZero.exp (m : ℤ) * (WithZero.exp (-(m : ℤ)) * Valued.v (g.1 1 1)) := by
              rw [← mul_assoc, ← WithZero.exp_add]; simp
          _ = WithZero.exp (m : ℤ) * WithZero.exp (-(k : ℤ)) := by rw [hprod]
          _ = WithZero.exp (-(m : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
      simp only [hlt', ↓reduceIte]
      exact ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hint, hdet, h10, h00, h11'⟩ h'
  · have hsum : iwahoriPsi F d w hwσ k g =
        localConv v (localIwahori v)
          (localIwahoriU1Pow F d w hwσ (k - m)) (localIwahoriU2Pow F d w hwσ (k - (k - m))) g := by
      dsimp only [iwahoriPsi]
      refine Finset.sum_eq_single (k - m) (fun a ha hne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k a ha_le g]
      refine ite_eq_right_iff.mpr fun hc ↦ ?_
      exfalso
      let m' := min a (k - a)
      rcases lt_trichotomy m' m with hlt | heq | hgt
      · have h0 : Valued.v (g.1 0 0) < WithZero.exp (-(m' : ℤ)) :=
          (hint 0 0).trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        have h1 : Valued.v (g.1 1 1) < WithZero.exp (-(m' : ℤ)) :=
          (hint 1 1).trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        have hc4 := hc.2.2.2
        split_ifs at hc4
        · exact h1.ne hc4
        · exact h0.ne hc4
        · exact h0.ne hc4.1
      · have hlt_m : 2 * m < k := hm
        have hc4 := hc.2.2.2
        by_cases hca : k - a < a
        · omega
        · by_cases hac : a < k - a
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hca,
              ite_eq_left_iff.mpr fun h' ↦ absurd hac h'] at hc4
            have h00' : Valued.v (g.1 0 0) = WithZero.exp (-(m : ℤ)) := by rw [← heq]; exact hc4
            exact h_excl m hlt_m hint hdet h10 h00' h11
          · omega
      · have h1 : Valued.v (g.1 1 1) ≤ WithZero.exp (-(m' : ℤ)) := hc.1 1 1
        have hlt' : Valued.v (g.1 1 1) < WithZero.exp (-(m : ℤ)) :=
          h1.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
        exact hlt'.ne h11
    rw [hsum, iwahoriPsi_summand_eq hd hd8 hσ w hwσ hram k (k - m) (by omega) g]
    have hlt' : k - (k - m) < k - m := by omega
    have hm_eq : min (k - m) (k - (k - m)) = m := by omega
    simp only [hm_eq, hlt', ↓reduceIte]
    exact ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hint, hdet, h10, h11⟩ h'

end BaseCaseMatching

end Lib.HilbertGalois.QBCR
