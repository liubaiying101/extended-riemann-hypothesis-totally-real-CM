module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP06
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP03
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Atkin-Lehner Weyl conjugation for ramified `localIwahoriTPow`
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCNN

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

def wPi {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) :
    GL (Fin 2) (New.LocField v) :=
  Matrix.GeneralLinearGroup.mk'' !![0, 1; (New.uniformizer v : New.LocField v), 0] (by
    rw [Matrix.det_fin_two]
    simp [(New.uniformizer v).ne_zero])

lemma wPi_inv_mul_eq {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    (g : GL (Fin 2) (New.LocField v)) :
    ((wPi v)⁻¹ * g * wPi v).1 =
      !![g.1 1 1, (New.uniformizer v : New.LocField v)⁻¹ * g.1 1 0;
         (New.uniformizer v : New.LocField v) * g.1 0 1, g.1 0 0] ∧
    wPi v * g * (wPi v)⁻¹ = (wPi v)⁻¹ * g * wPi v := by
  let ϖ : New.LocField v := (New.uniformizer v : New.LocField v)
  have hϖ0 : ϖ ≠ 0 := (New.uniformizer v).ne_zero
  let winv : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' !![0, ϖ⁻¹; 1, 0] (by
      rw [Matrix.det_fin_two]; simp [inv_ne_zero hϖ0])
  have hinv_gl : (wPi v)⁻¹ = winv := by
    refine inv_eq_of_mul_eq_one_right (Units.ext (Matrix.ext fun i j ↦ ?_))
    fin_cases i <;> fin_cases j <;>
      simp [Units.val_mul, wPi, winv, ϖ, Matrix.mul_apply, Fin.sum_univ_two, hϖ0]
  have h1 : ((wPi v)⁻¹ * g * wPi v).1 = !![g.1 1 1, ϖ⁻¹ * g.1 1 0; ϖ * g.1 0 1, g.1 0 0] := by
    rw [hinv_gl]
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    all_goals simp [Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      winv, wPi, ϖ]
    all_goals field_simp [hϖ0]
  have h2 : (wPi v * g * (wPi v)⁻¹).1 = ((wPi v)⁻¹ * g * wPi v).1 := by
    rw [h1, hinv_gl]
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
    all_goals simp [Units.val_mul, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      winv, wPi, ϖ]
    all_goals field_simp [hϖ0, (New.uniformizer v).ne_zero]
  exact ⟨h1, Units.ext h2⟩

lemma wPi_norm_iwahori {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {u : GL (Fin 2) (New.LocField v)} (hu : u ∈ localIwahori v) :
    (wPi v)⁻¹ * u * wPi v ∈ localIwahori v ∧ wPi v * u * (wPi v)⁻¹ ∈ localIwahori v := by
  have hstep : ∀ x : GL (Fin 2) (New.LocField v), x ∈ localIwahori v →
      (∀ i j, Valued.v (((wPi v)⁻¹ * x * wPi v).1 i j) ≤ 1) ∧
        Valued.v (((wPi v)⁻¹ * x * wPi v).1 1 0) < 1 := fun x hx ↦ by
    have hxI := QBCR.localIwahori_diag_v_eq_one hx
    rw [(wPi_inv_mul_eq v x).1]
    have h01 : Valued.v ((New.uniformizer v : New.LocField v)⁻¹ * x.1 1 0) ≤ 1 := by
      rcases eq_or_ne (Valued.v (x.1 1 0)) 0 with h0 | hne0
      · rw [map_mul, h0, mul_zero]; exact zero_le
      · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne0
        have hk_lt : Multiplicative.toAdd k < 0 := by
          rw [← WithZero.exp_lt_one_iff]
          show (k : WithZero (Multiplicative ℤ)) < 1
          rw [hk]; exact hxI.2.2.1
        rw [map_mul, map_inv₀, New.v_uniformizer, ← hk, ← WithZero.exp_neg,
          show (k : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd k) from rfl,
          ← WithZero.exp_add, WithZero.exp_le_one_iff]
        omega
    have h10 : Valued.v ((New.uniformizer v : New.LocField v) * x.1 0 1) < 1 := by
      rw [map_mul, New.v_uniformizer]
      calc WithZero.exp (-1) * Valued.v (x.1 0 1) ≤ WithZero.exp (-1) * 1 :=
            mul_le_mul_of_nonneg_left (hxI.2.2.2 0 1) zero_le
        _ < 1 := by rw [mul_one, WithZero.exp_lt_one_iff]; omega
    refine ⟨fun i j ↦ ?_, h10⟩
    fin_cases i <;> fin_cases j
    · exact hxI.2.1.le
    · exact h01
    · exact h10.le
    · exact hxI.1.le
  have hfwd := hstep u hu
  have hinv := hstep u⁻¹ ((localIwahori v).inv_mem hu)
  have hconj_int : (wPi v)⁻¹ * u * wPi v ∈ New.localIntGL (Fin 2) v := by
    rw [New.mem_intGL]
    refine ⟨hfwd.1, ?_⟩
    rw [show ((wPi v)⁻¹ * u * wPi v)⁻¹ = (wPi v)⁻¹ * u⁻¹ * wPi v by group]
    exact hinv.1
  have hmem : (wPi v)⁻¹ * u * wPi v ∈ localIwahori v :=
    (QBCR.mem_localIwahori_iff v _).mpr ⟨hconj_int, hfwd.2⟩
  exact ⟨hmem, (wPi_inv_mul_eq v u).2 ▸ hmem⟩

private lemma localIwahoriU_conj_wPi {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    let v := w.below F
    QBCR.localIwahoriU1 F d w hwσ ((wPi v)⁻¹ * g * wPi v) =
      localQuadChar F d w hwσ g.det * QBCR.localIwahoriU2 F d w hwσ g ∧
    QBCR.localIwahoriU2 F d w hwσ ((wPi v)⁻¹ * g * wPi v) =
      localQuadChar F d w hwσ g.det * QBCR.localIwahoriU1 F d w hwσ g := by
  intro v
  let I_v := localIwahori v
  let d₁ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(New.uniformizer v : New.LocField v), 1])
      (by simp [Matrix.det_diagonal])
  let d₂ : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![1, (New.uniformizer v : New.LocField v)])
      (by simp [Matrix.det_diagonal])
  have hd12 : (wPi v)⁻¹ * d₁ * wPi v = d₂ ∧ (wPi v)⁻¹ * d₂ * wPi v = d₁ := by
    refine ⟨Units.ext ?_, Units.ext ?_⟩ <;>
    · rw [(wPi_inv_mul_eq v _).1]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [d₁, d₂]
  have hdc1 : (wPi v)⁻¹ * g * wPi v ∈ DoubleCoset.doubleCoset d₁ I_v I_v ↔
      g ∈ DoubleCoset.doubleCoset d₂ I_v I_v := by
    constructor <;> intro hmem
    · rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨a, ha, b, hb, heq⟩
      refine DoubleCoset.mem_doubleCoset.mpr ⟨wPi v * a * (wPi v)⁻¹, (wPi_norm_iwahori v ha).2,
        wPi v * b * (wPi v)⁻¹, (wPi_norm_iwahori v hb).2, ?_⟩
      have h1 : wPi v * ((wPi v)⁻¹ * g * wPi v) * (wPi v)⁻¹ = g := by group
      rw [← h1, heq, show wPi v * (a * d₁ * b) * (wPi v)⁻¹ =
        (wPi v * a * (wPi v)⁻¹) * (wPi v * d₁ * (wPi v)⁻¹) * (wPi v * b * (wPi v)⁻¹) by group,
        (wPi_inv_mul_eq v d₁).2, hd12.1]
    · rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨a, ha, b, hb, rfl⟩
      refine DoubleCoset.mem_doubleCoset.mpr ⟨(wPi v)⁻¹ * a * wPi v, (wPi_norm_iwahori v ha).1,
        (wPi v)⁻¹ * b * wPi v, (wPi_norm_iwahori v hb).1, ?_⟩
      rw [← hd12.2]; group
  have hdc2 : (wPi v)⁻¹ * g * wPi v ∈ DoubleCoset.doubleCoset d₂ I_v I_v ↔
      g ∈ DoubleCoset.doubleCoset d₁ I_v I_v := by
    constructor <;> intro hmem
    · rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨a, ha, b, hb, heq⟩
      refine DoubleCoset.mem_doubleCoset.mpr ⟨wPi v * a * (wPi v)⁻¹, (wPi_norm_iwahori v ha).2,
        wPi v * b * (wPi v)⁻¹, (wPi_norm_iwahori v hb).2, ?_⟩
      have h1 : wPi v * ((wPi v)⁻¹ * g * wPi v) * (wPi v)⁻¹ = g := by group
      rw [← h1, heq, show wPi v * (a * d₂ * b) * (wPi v)⁻¹ =
        (wPi v * a * (wPi v)⁻¹) * (wPi v * d₂ * (wPi v)⁻¹) * (wPi v * b * (wPi v)⁻¹) by group,
        (wPi_inv_mul_eq v d₂).2, hd12.2]
    · rcases DoubleCoset.mem_doubleCoset.mp hmem with ⟨a, ha, b, hb, rfl⟩
      refine DoubleCoset.mem_doubleCoset.mpr ⟨(wPi v)⁻¹ * a * wPi v, (wPi_norm_iwahori v ha).1,
        (wPi v)⁻¹ * b * wPi v, (wPi_norm_iwahori v hb).1, ?_⟩
      rw [← hd12.1]; group
  have hval_inv (x : New.LocField v) (hx : x ≠ 0) :
      localQuadCharVal F d w hwσ x⁻¹ = localQuadCharVal F d w hwσ x := by
    simp only [localQuadCharVal, inv_ne_zero hx, hx, ↓reduceDIte]
    rw [show Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ from Units.ext rfl]
    exact QBCR.localQuadChar_inv hd hd8 hσ w hwσ hram _
  have hval_det : localQuadCharVal F d w hwσ (g.det : New.LocField v) =
      localQuadChar F d w hwσ g.det := by
    simp only [localQuadCharVal, g.det.ne_zero, ↓reduceDIte]
    congr 1; exact Units.ext rfl
  have h11_v (hg : g ∈ DoubleCoset.doubleCoset d₁ I_v I_v) : Valued.v (g.1 1 1) = 1 := by
    rcases DoubleCoset.mem_doubleCoset.mp hg with ⟨a, ha, b, hb, rfl⟩
    have haI := QBCR.localIwahori_diag_v_eq_one ha
    have hbI := QBCR.localIwahori_diag_v_eq_one hb
    have hm : (a * d₁ * b).1 1 1 =
        a.1 1 0 * (New.uniformizer v : New.LocField v) * b.1 0 1 + a.1 1 1 * b.1 1 1 := by
      simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, d₁]
    have ht1 : Valued.v (a.1 1 0 * (New.uniformizer v : New.LocField v) * b.1 0 1) < 1 := by
      rw [map_mul, map_mul, New.v_uniformizer]
      calc Valued.v (a.1 1 0) * WithZero.exp (-1) * Valued.v (b.1 0 1)
          ≤ 1 * WithZero.exp (-1) * 1 := mul_le_mul' (mul_le_mul_of_nonneg_right haI.2.2.1.le zero_le)
            (hbI.2.2.2 0 1)
        _ < 1 := by rw [one_mul, mul_one, WithZero.exp_lt_one_iff]; omega
    have ht2 : Valued.v (a.1 1 1 * b.1 1 1) = 1 := by rw [map_mul, haI.2.1, hbI.2.1, mul_one]
    rw [hm, Valued.v.map_add_of_distinct_val (by rw [ht2]; exact ht1.ne), ht2, max_eq_right ht1.le]
  have h00_v (hg : g ∈ DoubleCoset.doubleCoset d₂ I_v I_v) : Valued.v (g.1 0 0) = 1 := by
    rcases DoubleCoset.mem_doubleCoset.mp hg with ⟨a, ha, b, hb, rfl⟩
    have haI := QBCR.localIwahori_diag_v_eq_one ha
    have hbI := QBCR.localIwahori_diag_v_eq_one hb
    have hm : (a * d₂ * b).1 0 0 =
        a.1 0 0 * b.1 0 0 + a.1 0 1 * (New.uniformizer v : New.LocField v) * b.1 1 0 := by
      simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, d₂]
    have ht1 : Valued.v (a.1 0 0 * b.1 0 0) = 1 := by rw [map_mul, haI.1, hbI.1, mul_one]
    have ht2 : Valued.v (a.1 0 1 * (New.uniformizer v : New.LocField v) * b.1 1 0) < 1 := by
      rw [map_mul, map_mul, New.v_uniformizer]
      calc Valued.v (a.1 0 1) * WithZero.exp (-1) * Valued.v (b.1 1 0)
          ≤ 1 * WithZero.exp (-1) * 1 := mul_le_mul' (mul_le_mul_of_nonneg_right (haI.2.2.2 0 1) zero_le)
            hbI.2.2.1.le
        _ < 1 := by rw [one_mul, mul_one, WithZero.exp_lt_one_iff]; omega
    rw [hm, Valued.v.map_add_of_distinct_val (by rw [ht1]; exact ht2.ne'), ht1, max_eq_left ht2.le]
  have hdet_conj : ((wPi v)⁻¹ * g * wPi v).det = g.det := by
    rw [map_mul, map_mul, map_inv, mul_comm (wPi v).det⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨?_, ?_⟩
  · change (if (wPi v)⁻¹ * g * wPi v ∈ DoubleCoset.doubleCoset d₁ I_v I_v then _ else 0) =
        localQuadChar F d w hwσ g.det * (if g ∈ DoubleCoset.doubleCoset d₂ I_v I_v then _ else 0)
    by_cases hg : g ∈ DoubleCoset.doubleCoset d₂ I_v I_v
    · simp only [hg, hdc1.mpr hg, ↓reduceIte]
      have h00_ne : g.1 0 0 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h00_v hg]; exact one_ne_zero)
      have h11_eq : ((wPi v)⁻¹ * g * wPi v).1 1 1 = g.1 0 0 := by rw [(wPi_inv_mul_eq v g).1]; rfl
      rw [h11_eq, hdet_conj, div_eq_mul_inv, QBCR.localQuadCharVal_mul hd hd8 hσ w hwσ hram,
        hval_det, hval_inv _ h00_ne]
    · simp [hg, hdc1.not.mpr hg]
  · change (if (wPi v)⁻¹ * g * wPi v ∈ DoubleCoset.doubleCoset d₂ I_v I_v then _ else 0) =
        localQuadChar F d w hwσ g.det * (if g ∈ DoubleCoset.doubleCoset d₁ I_v I_v then _ else 0)
    by_cases hg : g ∈ DoubleCoset.doubleCoset d₁ I_v I_v
    · simp only [hg, hdc2.mpr hg, ↓reduceIte]
      have h11_ne : g.1 1 1 ≠ 0 := Valued.v.zero_iff.not.mp (by rw [h11_v hg]; exact one_ne_zero)
      have h00_eq : ((wPi v)⁻¹ * g * wPi v).1 0 0 = g.1 1 1 := by rw [(wPi_inv_mul_eq v g).1]; rfl
      rw [h00_eq, div_eq_mul_inv, QBCR.localQuadCharVal_mul hd hd8 hσ w hwσ hram, hval_det,
        hval_inv _ h11_ne]
      have hsq : localQuadChar F d w hwσ g.det ^ 2 = 1 := by
        rcases QBCR.localQuadChar_sq w hwσ g.det with h | h <;> simp [h]
      calc localQuadCharVal F d w hwσ (g.1 1 1)
          = (localQuadChar F d w hwσ g.det ^ 2) * localQuadCharVal F d w hwσ (g.1 1 1) := by
              rw [hsq, one_mul]
        _ = localQuadChar F d w hwσ g.det *
              (localQuadChar F d w hwσ g.det * localQuadCharVal F d w hwσ (g.1 1 1)) := by ring
    · simp [hg, hdc2.not.mpr hg]

lemma localIwahoriTPow_conj_wPi {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) :
    ∀ (n : ℕ) (g : GL (Fin 2) (New.LocField (w.below F))),
      QBCR.localIwahoriTPow F d w hwσ n ((wPi (w.below F))⁻¹ * g * wPi (w.below F)) =
        localQuadChar F d w hwσ g.det * QBCR.localIwahoriTPow F d w hwσ n g := by
  let v := w.below F
  let I_v := localIwahori v
  let G := GL (Fin 2) (New.LocField v)
  let η := localQuadChar F d w hwσ
  let χ := fun u : G ↦ localQuadCharVal F d w hwσ (u.1 0 0)
  have hχ_sq (u : G) (hu : u ∈ I_v) : χ u * χ u⁻¹ = 1 := by
    dsimp only [χ]
    rw [← QBCR.localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram hu (I_v.inv_mem hu), mul_inv_cancel]
    simp only [Units.val_one, Matrix.one_apply_eq, localQuadCharVal, one_ne_zero, ↓reduceDIte,
      localQuadChar]
    split_ifs with h; rfl; exact (h ⟨1, by simp⟩).elim
  intro n
  induction n with
  | zero =>
    intro g
    have hmem : (wPi v)⁻¹ * g * wPi v ∈ I_v ↔ g ∈ I_v :=
      ⟨fun h ↦ (show wPi v * ((wPi v)⁻¹ * g * wPi v) * (wPi v)⁻¹ = g by group) ▸
          (wPi_norm_iwahori v h).2,
        fun h ↦ (wPi_norm_iwahori v h).1⟩
    change (if (wPi v)⁻¹ * g * wPi v ∈ I_v then _ else 0) =
      η g.det * (if g ∈ I_v then _ else 0)
    by_cases hg : g ∈ I_v
    · simp only [hg, hmem.mpr hg, ↓reduceIte]
      dsimp only [η]
      rw [show ((wPi v)⁻¹ * g * wPi v).1 0 0 = g.1 1 1 by rw [(wPi_inv_mul_eq v g).1]; rfl,
        QBCR.localQuadCharVal_iwahori_det hd hd8 hσ w hwσ hram hg]
      have h00_sq : localQuadCharVal F d w hwσ (g.1 0 0) ^ 2 = 1 := by
        have h00_ne : g.1 0 0 ≠ 0 :=
          Valued.v.zero_iff.not.mp (by rw [(QBCR.localIwahori_diag_v_eq_one hg).1]; exact one_ne_zero)
        simp only [localQuadCharVal, h00_ne, ↓reduceDIte]
        rcases QBCR.localQuadChar_sq w hwσ (Units.mk0 (g.1 0 0) h00_ne) with h | h <;> simp [h]
      calc localQuadCharVal F d w hwσ (g.1 1 1)
          = (localQuadCharVal F d w hwσ (g.1 0 0) ^ 2) * localQuadCharVal F d w hwσ (g.1 1 1) := by
              rw [h00_sq, one_mul]
        _ = (localQuadCharVal F d w hwσ (g.1 0 0) * localQuadCharVal F d w hwσ (g.1 1 1)) *
              localQuadCharVal F d w hwσ (g.1 0 0) := by ring
    · simp [hg, hmem.not.mpr hg]
  | succ n ih =>
    intro g
    let U : G → ℂ := fun x ↦ QBCR.localIwahoriU1 F d w hwσ x + QBCR.localIwahoriU2 F d w hwσ x
    have hU_bi := QBCR.localIwahoriU_biEquiv hd hd8 hσ w hwσ hram
    obtain ⟨hBI_bi, -, -, -⟩ := QBCR.localIwahoriTPow_biEquiv_support hd hd8 hσ w hwσ hram n
    have hU_w (x : G) : U ((wPi v)⁻¹ * x * wPi v) = η x.det * U x := by
      have ⟨h1, h2⟩ := localIwahoriU_conj_wPi hd hd8 hσ w hwσ hram x
      dsimp only [U, η]; rw [h1, h2]; ring
    let e : G ⧸ I_v ≃ G ⧸ I_v :=
      { toFun := Quotient.lift (fun x ↦ QuotientGroup.mk ((wPi v)⁻¹ * x * wPi v)) fun x₁ x₂ h ↦
          QuotientGroup.eq.mpr (by
            have h12 : x₁⁻¹ * x₂ ∈ I_v := QuotientGroup.leftRel_apply.mp h
            change ((wPi v)⁻¹ * x₁ * wPi v)⁻¹ * ((wPi v)⁻¹ * x₂ * wPi v) ∈ I_v
            rw [show ((wPi v)⁻¹ * x₁ * wPi v)⁻¹ * ((wPi v)⁻¹ * x₂ * wPi v) =
              (wPi v)⁻¹ * (x₁⁻¹ * x₂) * wPi v by group]
            exact (wPi_norm_iwahori v h12).1)
        invFun := Quotient.lift (fun x ↦ QuotientGroup.mk (wPi v * x * (wPi v)⁻¹)) fun x₁ x₂ h ↦
          QuotientGroup.eq.mpr (by
            have h12 : x₁⁻¹ * x₂ ∈ I_v := QuotientGroup.leftRel_apply.mp h
            change (wPi v * x₁ * (wPi v)⁻¹)⁻¹ * (wPi v * x₂ * (wPi v)⁻¹) ∈ I_v
            rw [show (wPi v * x₁ * (wPi v)⁻¹)⁻¹ * (wPi v * x₂ * (wPi v)⁻¹) =
              wPi v * (x₁⁻¹ * x₂) * (wPi v)⁻¹ by group]
            exact (wPi_norm_iwahori v h12).2)
        left_inv := Quotient.ind fun x ↦ by
          change QuotientGroup.mk (wPi v * ((wPi v)⁻¹ * x * wPi v) * (wPi v)⁻¹) = _
          rw [show wPi v * ((wPi v)⁻¹ * x * wPi v) * (wPi v)⁻¹ = x by group]
        right_inv := Quotient.ind fun x ↦ by
          change QuotientGroup.mk ((wPi v)⁻¹ * (wPi v * x * (wPi v)⁻¹) * wPi v) = _
          rw [show (wPi v)⁻¹ * (wPi v * x * (wPi v)⁻¹) * wPi v = x by group] }
    change localConv v I_v U (QBCR.localIwahoriTPow F d w hwσ n) ((wPi v)⁻¹ * g * wPi v) =
      η g.det * localConv v I_v U (QBCR.localIwahoriTPow F d w hwσ n) g
    calc localConv v I_v U (QBCR.localIwahoriTPow F d w hwσ n) ((wPi v)⁻¹ * g * wPi v)
        = ∑' r : G ⧸ I_v,
            U (e r).out * QBCR.localIwahoriTPow F d w hwσ n ((e r).out⁻¹ * ((wPi v)⁻¹ * g * wPi v)) :=
          (Equiv.tsum_eq e fun r ↦ U r.out * QBCR.localIwahoriTPow F d w hwσ n
            (r.out⁻¹ * ((wPi v)⁻¹ * g * wPi v))).symm
      _ = ∑' r : G ⧸ I_v, η g.det * (U r.out * QBCR.localIwahoriTPow F d w hwσ n (r.out⁻¹ * g)) := by
          refine tsum_congr fun r ↦ ?_
          have heq : e r = QuotientGroup.mk ((wPi v)⁻¹ * r.out * wPi v) := by
            conv_lhs => rw [← QuotientGroup.out_eq' r]
            rfl
          have hk : ((wPi v)⁻¹ * r.out * wPi v)⁻¹ * (e r).out ∈ I_v :=
            QuotientGroup.eq.mp (heq ▸ (Quotient.out_eq' (e r)).symm)
          let u := ((wPi v)⁻¹ * r.out * wPi v)⁻¹ * (e r).out
          have h1 : (e r).out = ((wPi v)⁻¹ * r.out * wPi v) * u := by dsimp only [u]; group
          have h2 : (e r).out⁻¹ * ((wPi v)⁻¹ * g * wPi v) =
              u⁻¹ * ((wPi v)⁻¹ * (r.out⁻¹ * g) * wPi v) * 1 := by dsimp only [u]; group
          have hU_r : U ((e r).out) = U ((wPi v)⁻¹ * r.out * wPi v) * χ u := by
            rw [h1]; dsimp only [U]
            rw [(hU_bi u ((wPi v)⁻¹ * r.out * wPi v) hk).2.1,
              (hU_bi u ((wPi v)⁻¹ * r.out * wPi v) hk).2.2.2]
            dsimp only [χ]; ring
          have hB_r : QBCR.localIwahoriTPow F d w hwσ n ((e r).out⁻¹ * ((wPi v)⁻¹ * g * wPi v)) =
              χ u⁻¹ * QBCR.localIwahoriTPow F d w hwσ n ((wPi v)⁻¹ * (r.out⁻¹ * g) * wPi v) := by
            rw [h2, mul_one]
            exact (hBI_bi u⁻¹ ((wPi v)⁻¹ * (r.out⁻¹ * g) * wPi v) (I_v.inv_mem hk)).1
          rw [hU_r, hB_r, hU_w r.out, ih (r.out⁻¹ * g)]
          have hdet : η r.out.det * η (r.out⁻¹ * g).det = η g.det := by
            rw [← QBCR.localQuadChar_mul hd hd8 hσ w hwσ hram, ← map_mul, mul_inv_cancel_left]
          calc (η r.out.det * U r.out * χ u) *
                  (χ u⁻¹ * (η (r.out⁻¹ * g).det * QBCR.localIwahoriTPow F d w hwσ n (r.out⁻¹ * g)))
              = (η r.out.det * η (r.out⁻¹ * g).det) * (χ u * χ u⁻¹) *
                  (U r.out * QBCR.localIwahoriTPow F d w hwσ n (r.out⁻¹ * g)) := by ring
            _ = η g.det * (U r.out * QBCR.localIwahoriTPow F d w hwσ n (r.out⁻¹ * g)) := by
                rw [hdet, hχ_sq _ hk, mul_one]
      _ = η g.det * localConv v I_v U (QBCR.localIwahoriTPow F d w hwσ n) g := tsum_mul_left

end Lib.HilbertGalois.QBCNN
