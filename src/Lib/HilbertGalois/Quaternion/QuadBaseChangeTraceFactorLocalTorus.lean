module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramMax
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Group.Basic
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Local torus package at an arbitrary finite place

* `localCent_comm`: the centralizer `Z_δ` of a regular `δ : GL₂(F_v)` is commutative.
* `v_det_eq_one_and_v_trace_le_one_of_compact_gen`: any element of a compact subgroup of `GL₂(F_v)`
  has `v(det t) = 1` and `v(tr t) ≤ 1`.
* `localTorusCompactSubgroup`: compact open subgroup `{t ∈ Z_δ | v(det t) = 1 ∧ v(tr t) ≤ 1}`
  of `Z_δ`, equal to `maxCompactSubgroup Z_δ`
  (`maxCompactSubgroup_centralizer_eq_localTorusCompact`).
* `isCompact_maxCompactSubgroup_centralizer`, `isOpen_maxCompactSubgroup_centralizer_sub`,
  `inf_conj_le_maxCompactSubgroup`, `finite_maxCompactSubgroup_quot_inf_conj`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {K : Type} [Field K] [NumberField K]

/-- The centralizer of a regular element `δ : GL₂(F_v)` is commutative. -/
lemma localCent_comm (v : New.FinPlace K) {δ : GL (Fin 2) (New.LocField v)}
    (hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v)) :
    ∀ a ∈ Subgroup.centralizer {δ}, ∀ b ∈ Subgroup.centralizer {δ}, a * b = b * a := by
  intro a ha b hb
  have hreg' : δ.1.trace ^ 2 ≠ 4 * δ.1.det := by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hreg
  obtain ⟨a₁, b₁, ha_eq⟩ := mat_centralizer_span_unram hreg' (congrArg Units.val (ha δ rfl).symm)
  obtain ⟨a₂, b₂, hb_eq⟩ := mat_centralizer_span_unram hreg' (congrArg Units.val (hb δ rfl).symm)
  exact Units.ext (by
    change a.1 * b.1 = b.1 * a.1; rw [ha_eq, hb_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

private lemma v_two_le_one (v : New.FinPlace K) : Valued.v (2 : New.LocField v) ≤ 1 := by
  rw [← one_add_one_eq_two]; exact (Valuation.map_add _ 1 1).trans (max_le (by simp) (by simp))

private lemma cayley_hamilton_fin_two {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private lemma continuous_gl_det (v : New.FinPlace K) :
    Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ (g.det : New.LocField v)) := by
  have h (i j : Fin 2) : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ g.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField v))))
  have : (fun g : GL (Fin 2) (New.LocField v) ↦ (g.det : New.LocField v)) =
      fun g ↦ g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 :=
    funext fun g ↦ by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  rw [this]; exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

private lemma continuous_gl_trace (v : New.FinPlace K) :
    Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ g.1.trace) := by
  have h (i j : Fin 2) : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ g.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField v))))
  have : (fun g : GL (Fin 2) (New.LocField v) ↦ g.1.trace) = fun g ↦ g.1 0 0 + g.1 1 1 :=
    funext fun g ↦ Matrix.trace_fin_two g.1
  rw [this]; exact (h 0 0).add (h 1 1)

private lemma exists_v_le_of_isCompact (v : New.FinPlace K) {S : Set (New.LocField v)}
    (hS : IsCompact S) : ∃ M : WithZero (Multiplicative ℤ), ∀ x ∈ S, Valued.v x ≤ M := by
  have hcov : S ⊆ ⋃ n : ℤ, {x : New.LocField v | Valued.v x < WithZero.exp n} := fun x _ ↦ by
    rcases eq_or_ne (Valued.v x) 0 with h0 | h0
    · exact Set.mem_iUnion.mpr ⟨0, by simp [h0]⟩
    · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
      refine Set.mem_iUnion.mpr ⟨k.toAdd + 1, ?_⟩; show Valued.v x < WithZero.exp (k.toAdd + 1)
      rw [← hk]; change WithZero.exp k.toAdd < WithZero.exp (k.toAdd + 1); exact WithZero.exp_lt_exp.mpr (by omega)
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover _ (fun n ↦ New.isOpen_v_lt v (WithZero.exp n)) hcov
  let B : ℕ := s.sup Int.natAbs
  refine ⟨WithZero.exp ((B : ℤ) + 1), fun x hx ↦ ?_⟩
  obtain ⟨n, hns, hxn⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact hxn.le.trans (WithZero.exp_le_exp.mpr (by
    have := Int.le_natAbs.trans (Int.ofNat_le.mpr (Finset.le_sup (f := Int.natAbs) hns)); omega))

private lemma exists_pow_gt_of_one_lt {x M : WithZero (Multiplicative ℤ)} (hx : 1 < x) :
    ∃ N : ℕ, M < x ^ (N + 1) := by
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (ne_of_gt (lt_trans zero_lt_one hx))
  have hk_pos : 0 < k.toAdd := by rw [← hk, ← WithZero.exp_zero] at hx; exact WithZero.exp_lt_exp.mp hx
  rcases eq_or_ne M 0 with rfl | hM0
  · exact ⟨0, by simp [lt_trans zero_lt_one hx]⟩
  · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hM0
    refine ⟨m.toAdd.natAbs, ?_⟩; rw [← hm, ← hk, ← WithZero.coe_pow]
    change WithZero.exp m.toAdd < WithZero.exp (((m.toAdd.natAbs + 1 : ℕ) : ℤ) * k.toAdd)
    exact WithZero.exp_lt_exp.mpr (by push_cast; nlinarith [le_abs_self m.toAdd, abs_nonneg m.toAdd])

private lemma v_trace_pow_of_gt_one (v : New.FinPlace K) {t : GL (Fin 2) (New.LocField v)}
    (hdet1 : Valued.v (t.det : New.LocField v) = 1) (hgt : 1 < Valued.v t.1.trace) (n : ℕ) :
    Valued.v (t ^ (n + 1)).1.trace = Valued.v t.1.trace ^ (n + 1) := by
  have htr_rec (m : ℕ) : (t ^ (m + 2)).1.trace =
      t.1.trace * (t ^ (m + 1)).1.trace - (t.det : New.LocField v) * (t ^ m).1.trace := by
    have hch : t.1 * t.1 = t.1.trace • t.1 - (t.det : New.LocField v) • (1 : Matrix (Fin 2) (Fin 2) _) := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using cayley_hamilton_fin_two t.1
    have hpow : (t ^ (m + 2)).1 = t.1.trace • (t ^ (m + 1)).1 - (t.det : New.LocField v) • (t ^ m).1 := by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_add, pow_two,
        ← mul_assoc, mul_assoc (t.1 ^ m) t.1 t.1, hch, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
    rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · simp
    · rw [htr_rec 0, pow_one, pow_zero, Units.val_one,
        show (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = 2 by simp]
      have hlt : Valued.v ((t.det : New.LocField v) * 2) < Valued.v (t.1.trace * t.1.trace) := by
        rw [map_mul, map_mul, hdet1, one_mul]; exact (v_two_le_one v).trans_lt (one_lt_mul'' hgt hgt)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_mul, pow_two]
    · rw [htr_rec (n + 1)]; have h1 := ih (n + 1) (by omega); have h2 := ih n (by omega)
      have hlt : Valued.v ((t.det : New.LocField v) * (t ^ (n + 1)).1.trace) <
          Valued.v (t.1.trace * (t ^ (n + 2)).1.trace) := by
        rw [map_mul, map_mul, hdet1, one_mul, h1, h2, ← pow_succ']; exact pow_lt_pow_right₀ hgt (by omega)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_mul, h1, ← pow_succ']

/-- Any element `t` of a compact subgroup `U ≤ GL₂(F_v)` satisfies `v(det t) = 1` and
`v(tr t) ≤ 1`, with no residue-characteristic restriction on `v`. -/
lemma v_det_eq_one_and_v_trace_le_one_of_compact_gen (v : New.FinPlace K)
    {U : Subgroup (GL (Fin 2) (New.LocField v))} (hU : IsCompact (U : Set (GL (Fin 2) (New.LocField v))))
    {t : GL (Fin 2) (New.LocField v)} (ht : t ∈ U) :
    Valued.v (t.det : New.LocField v) = 1 ∧ Valued.v t.1.trace ≤ 1 := by
  have hdet1 : Valued.v (t.det : New.LocField v) = 1 := by
    obtain ⟨M, hM⟩ := exists_v_le_of_isCompact v (hU.image (continuous_gl_det v))
    have hle1 (g : GL (Fin 2) (New.LocField v)) (hg : g ∈ U) : Valued.v (g.det : New.LocField v) ≤ 1 := by
      by_contra! hgt; obtain ⟨N, hN⟩ := exists_pow_gt_of_one_lt (M := M) hgt
      have hpow := hM _ ⟨g ^ (N + 1), U.pow_mem hg (N + 1), rfl⟩
      dsimp only at hpow; rw [map_pow, Units.val_pow_eq_pow_val, map_pow] at hpow
      exact not_lt_of_ge hpow hN
    refine le_antisymm (hle1 t ht) ?_
    have hinv := hle1 t⁻¹ (U.inv_mem ht); rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀] at hinv
    exact (inv_le_one₀ (pos_iff_ne_zero.mpr (Valued.v.zero_iff.not.mpr t.det.ne_zero))).mp hinv
  refine ⟨hdet1, ?_⟩
  by_contra! hgt
  obtain ⟨M, hM⟩ := exists_v_le_of_isCompact v (hU.image (continuous_gl_trace v))
  obtain ⟨N, hN⟩ := exists_pow_gt_of_one_lt (M := M) hgt
  have hbd := hM _ ⟨t ^ (N + 1), U.pow_mem ht (N + 1), rfl⟩
  rw [v_trace_pow_of_gt_one v hdet1 hgt N] at hbd; exact not_lt_of_ge hbd hN

/-- Compact open subgroup of `Z_δ` consisting of elements with `v(det t) = 1` and `v(tr t) ≤ 1`. -/
def localTorusCompactSubgroup (v : New.FinPlace K) (δ : GL (Fin 2) (New.LocField v))
    (hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v)) :
    Subgroup (GL (Fin 2) (New.LocField v)) where
  carrier := {t | t ∈ Subgroup.centralizer {δ} ∧
    Valued.v (t.det : New.LocField v) = 1 ∧ Valued.v t.1.trace ≤ 1}
  one_mem' := ⟨(Subgroup.centralizer {δ}).one_mem, by simp, by
    simpa [Matrix.trace_fin_two] using v_two_le_one v⟩
  mul_mem' {t₁ t₂} ht₁ ht₂ := by
    refine ⟨(Subgroup.centralizer {δ}).mul_mem ht₁.1 ht₂.1,
      by simp only [map_mul, Units.val_mul, ht₁.2.1, ht₂.2.1, mul_one], ?_⟩
    by_contra! hgt
    have hdet12 : Valued.v ((t₁ * t₂).det : New.LocField v) = 1 := by
      simp only [map_mul, Units.val_mul, ht₁.2.1, ht₂.2.1, mul_one]
    have hcomm : t₁.1 * t₂.1 = t₂.1 * t₁.1 := congrArg Units.val (localCent_comm v hreg t₁ ht₁.1 t₂ ht₂.1)
    let P : Matrix (Fin 2) (Fin 2) (New.LocField v) := (t₁ * t₂).1
    let O : Set (New.LocField v) := New.LocInt v
    let f : New.LocField v × New.LocField v × New.LocField v × New.LocField v →
        Matrix (Fin 2) (Fin 2) (New.LocField v) :=
      fun ⟨a, b, c, d⟩ ↦ a • 1 + b • t₁.1 + c • t₂.1 + d • P
    let R := f '' (O ×ˢ O ×ˢ O ×ˢ O)
    have hO : IsCompact O := New.isCompact_LocInt v
    have hR_cpt : IsCompact R := (hO.prod (hO.prod (hO.prod hO))).image (by fun_prop)
    have htr_cont : Continuous (Matrix.trace : Matrix (Fin 2) (Fin 2) (New.LocField v) → _) := by
      have : (Matrix.trace : Matrix (Fin 2) (Fin 2) (New.LocField v) → _) = fun M ↦ M 0 0 + M 1 1 :=
        funext Matrix.trace_fin_two
      rw [this]; fun_prop
    obtain ⟨M, hM⟩ := exists_v_le_of_isCompact v (hR_cpt.image htr_cont)
    let tr₁ := t₁.1.trace; let d₁ := (t₁.det : New.LocField v)
    let tr₂ := t₂.1.trace; let d₂ := (t₂.det : New.LocField v)
    have h11 : t₁.1 * t₁.1 = tr₁ • t₁.1 - d₁ • 1 := by
      simpa [tr₁, d₁, Matrix.GeneralLinearGroup.val_det_apply] using cayley_hamilton_fin_two t₁.1
    have h22 : t₂.1 * t₂.1 = tr₂ • t₂.1 - d₂ • 1 := by
      simpa [tr₂, d₂, Matrix.GeneralLinearGroup.val_det_apply] using cayley_hamilton_fin_two t₂.1
    have hPt1 : P * t₁.1 = tr₁ • P - d₁ • t₂.1 := by
      calc P * t₁.1 = (t₁.1 * t₂.1) * t₁.1 := by simp only [P, Units.val_mul]
        _ = (t₁.1 * t₁.1) * t₂.1 := by rw [mul_assoc, ← hcomm, mul_assoc]
        _ = tr₁ • P - d₁ • t₂.1 := by rw [h11]; simp [P, sub_mul, one_mul]
    have hPt2 : P * t₂.1 = tr₂ • P - d₂ • t₁.1 := by
      calc P * t₂.1 = t₁.1 * (t₂.1 * t₂.1) := by simp only [P, Units.val_mul, mul_assoc]
        _ = tr₂ • P - d₂ • t₁.1 := by rw [h22]; simp [P, mul_sub, mul_one]
    have hPP : P * P = (d₁ * d₂) • 1 - (tr₁ * d₂) • t₁.1 - (d₁ * tr₂) • t₂.1 + (tr₁ * tr₂) • P := by
      calc P * P = (t₁.1 * t₁.1) * (t₂.1 * t₂.1) := by
            simp only [P, Units.val_mul, mul_assoc]; rw [← mul_assoc t₂.1, ← hcomm, mul_assoc]
        _ = _ := by rw [h11, h22]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
            one_mul, mul_one, P, Units.val_mul]; module
    have hR_mul : ∀ A ∈ R, P * A ∈ R := by
      rintro _ ⟨⟨a, b, c, d⟩, ⟨ha, hb, hc, hd⟩, rfl⟩
      have htr₁O : tr₁ ∈ New.LocInt v := New.mem_LocInt.mpr ht₁.2.2
      have hd₁O : d₁ ∈ New.LocInt v := New.mem_LocInt.mpr ht₁.2.1.le
      have htr₂O : tr₂ ∈ New.LocInt v := New.mem_LocInt.mpr ht₂.2.2
      have hd₂O : d₂ ∈ New.LocInt v := New.mem_LocInt.mpr ht₂.2.1.le
      refine ⟨⟨d * d₁ * d₂, -c * d₂ - d * tr₁ * d₂, -b * d₁ - d * d₁ * tr₂, a + b * tr₁ + c * tr₂ + d * tr₁ * tr₂⟩,
        ⟨mul_mem (mul_mem hd hd₁O) hd₂O, sub_mem (mul_mem (neg_mem hc) hd₂O) (mul_mem (mul_mem hd htr₁O) hd₂O),
         sub_mem (mul_mem (neg_mem hb) hd₁O) (mul_mem (mul_mem hd hd₁O) htr₂O),
         add_mem (add_mem (add_mem ha (mul_mem hb htr₁O)) (mul_mem hc htr₂O)) (mul_mem (mul_mem hd htr₁O) htr₂O)⟩, by
        dsimp only [f]; simp only [mul_add, mul_smul_comm, mul_one, hPt1, hPt2, hPP]; module⟩
    have hpow_R : ∀ n : ℕ, ((t₁ * t₂) ^ n).1 ∈ R := fun n ↦ by
      induction n with
      | zero => exact ⟨⟨1, 0, 0, 0⟩, ⟨one_mem _, zero_mem _, zero_mem _, zero_mem _⟩, by simp [f]⟩
      | succ n ih => rw [pow_succ', Units.val_mul]; exact hR_mul _ ih
    obtain ⟨N, hN⟩ := exists_pow_gt_of_one_lt (M := M) hgt
    have hbd := hM _ ⟨_, hpow_R (N + 1), rfl⟩; rw [v_trace_pow_of_gt_one v hdet12 hgt N] at hbd; exact not_lt_of_ge hbd hN
  inv_mem' {t} ht := by
    refine ⟨(Subgroup.centralizer {δ}).inv_mem ht.1,
      by simp only [map_inv, Units.val_inv_eq_inv_val, map_inv₀, ht.2.1, inv_one], ?_⟩
    have hch : t.1 * t.1 = t.1.trace • t.1 - (t.det : New.LocField v) • (1 : Matrix (Fin 2) (Fin 2) _) := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using cayley_hamilton_fin_two t.1
    have hinv_eq : t⁻¹.1 = (t.det : New.LocField v)⁻¹ • (t.1.trace • (1 : Matrix (Fin 2) (Fin 2) _) - t.1) := by
      have hmul : t⁻¹.1 * (t.1 * (t.1.trace • 1 - t.1)) =
          t⁻¹.1 * ((t.det : New.LocField v) • (1 : Matrix (Fin 2) (Fin 2) _)) := by
        congr 1; rw [mul_sub, mul_smul_comm, mul_one, hch, sub_sub_cancel]
      rw [← mul_assoc, show t⁻¹.1 * t.1 = 1 from Units.inv_val t, one_mul, mul_smul_comm, mul_one] at hmul
      rw [hmul, smul_smul, inv_mul_cancel₀ t.det.ne_zero, one_smul]
    rw [hinv_eq, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      show (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = 2 by simp,
      show t.1.trace * 2 - t.1.trace = t.1.trace by ring, map_mul, map_inv₀, ht.2.1, inv_one, one_mul]
    exact ht.2.2

private lemma isClosed_centralizer_singleton_loc (v : New.FinPlace K) (δ : GL (Fin 2) (New.LocField v)) :
    IsClosed (Subgroup.centralizer {δ} : Set (GL (Fin 2) (New.LocField v))) := by
  have heq : (Subgroup.centralizer {δ} : Set (GL (Fin 2) (New.LocField v))) =
      (fun g ↦ (g * δ, δ * g)) ⁻¹' Set.diagonal _ := by
    ext g; simp [Subgroup.mem_centralizer_iff, Set.mem_diagonal_iff, eq_comm]
  rw [heq]; exact isClosed_diagonal.preimage
    ((continuous_id.mul continuous_const).prodMk (continuous_const.mul continuous_id))

private lemma isOpen_and_isClosed_det_trace_cond (v : New.FinPlace K) :
    let S : Set (GL (Fin 2) (New.LocField v)) :=
      {t | Valued.v (t.det : New.LocField v) = 1 ∧ Valued.v t.1.trace ≤ 1}
    IsOpen S ∧ IsClosed S := by
  intro S
  let fdet : GL (Fin 2) (New.LocField v) → New.LocField v := fun g ↦ (g.det : New.LocField v)
  let ftr : GL (Fin 2) (New.LocField v) → New.LocField v := fun g ↦ g.1.trace
  have hS_eq : S = fdet ⁻¹' (New.LocInt v : Set (New.LocField v)) ∩
      (fun g : GL (Fin 2) (New.LocField v) ↦ fdet g⁻¹) ⁻¹' (New.LocInt v : Set (New.LocField v)) ∩
      ftr ⁻¹' (New.LocInt v : Set (New.LocField v)) := by
    ext t; simp only [S, fdet, ftr, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      SetLike.mem_coe, New.mem_LocInt, map_inv, Units.val_inv_eq_inv_val, map_inv₀]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, by rw [h1, inv_one]⟩, h2⟩, fun ⟨⟨h1, h1i⟩, h2⟩ ↦
      ⟨le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.mpr (Valued.v.zero_iff.not.mpr t.det.ne_zero))).mp h1i), h2⟩⟩
  have hOo : IsOpen (New.LocInt v : Set (New.LocField v)) := Valued.isOpen_integer (New.LocField v)
  have hOc : IsClosed (New.LocInt v : Set (New.LocField v)) := (New.isCompact_LocInt v).isClosed
  rw [hS_eq]
  exact ⟨((hOo.preimage (continuous_gl_det v)).inter (hOo.preimage ((continuous_gl_det v).comp continuous_inv))).inter
      (hOo.preimage (continuous_gl_trace v)),
    ((hOc.preimage (continuous_gl_det v)).inter (hOc.preimage ((continuous_gl_det v).comp continuous_inv))).inter
      (hOc.preimage (continuous_gl_trace v))⟩

private lemma exists_exp_ge (x : WithZero (Multiplicative ℤ)) : ∃ n : ℤ, x ≤ WithZero.exp n := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hx0; exact ⟨k.toAdd, by rw [← hk]; rfl⟩

private lemma withZero_le_mul_inv {a b c : WithZero (Multiplicative ℤ)} (hc : c ≠ 0) (h : a * c ≤ b) :
    a ≤ b * c⁻¹ := by
  have hmul := mul_le_mul_of_nonneg_right h (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ c⁻¹)
  rwa [mul_assoc, mul_inv_cancel₀ hc, mul_one] at hmul

private lemma mem_uniformizer_mul_LocInt_of_v_le (v : New.FinPlace K) (n : ℤ) {x : New.LocField v}
    (hx : Valued.v x ≤ WithZero.exp n) :
    x ∈ (fun y ↦ (New.uniformizer v : New.LocField v) ^ (-n) * y) '' (New.LocInt v : Set (New.LocField v)) := by
  let c : New.LocField v := (New.uniformizer v : New.LocField v) ^ (-n)
  have hcv : Valued.v c = WithZero.exp n := by rw [map_zpow₀, New.v_uniformizer, ← WithZero.exp_zsmul]; congr 1; simp
  refine ⟨c⁻¹ * x, New.mem_LocInt.mpr ?_,
    by dsimp; rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ (New.uniformizer v).ne_zero), one_mul]⟩
  rw [map_mul, map_inv₀, hcv]
  exact (mul_le_mul_of_nonneg_left hx (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ (WithZero.exp n)⁻¹)).trans_eq
    (inv_mul_cancel₀ WithZero.exp_ne_zero)

/-- `localTorusCompactSubgroup` is compact in `GL₂(F_v)`. -/
lemma isCompact_localTorusCompactSubgroup (v : New.FinPlace K) (δ : GL (Fin 2) (New.LocField v))
    (hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v)) :
    IsCompact (localTorusCompactSubgroup v δ hreg : Set (GL (Fin 2) (New.LocField v))) := by
  let T := localTorusCompactSubgroup v δ hreg
  let Δ : New.LocField v := δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)
  obtain ⟨kΔ, hkΔ⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr (sub_ne_zero.mpr hreg))
  obtain ⟨k2, hk2⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr (two_ne_zero : (2 : New.LocField v) ≠ 0))
  obtain ⟨ktr, hktr⟩ := exists_exp_ge (Valued.v δ.1.trace)
  let nb : ℤ := ((-kΔ.toAdd).natAbs : ℤ); let na : ℤ := max 0 (nb + ktr) - k2.toAdd
  let KM : Set (Matrix (Fin 2) (Fin 2) (New.LocField v)) :=
    (fun p : New.LocField v × New.LocField v ↦ p.1 • 1 + p.2 • δ.1) ''
      (((fun x ↦ (New.uniformizer v : New.LocField v) ^ (-na) * x) '' (New.LocInt v : Set (New.LocField v))) ×ˢ
       ((fun x ↦ (New.uniformizer v : New.LocField v) ^ (-nb) * x) '' (New.LocInt v : Set (New.LocField v))))
  have hKM : IsCompact KM := (((New.isCompact_LocInt v).image (continuous_const.mul continuous_id)).prod
    ((New.isCompact_LocInt v).image (continuous_const.mul continuous_id))).image (by fun_prop)
  have hT_mem_KM : ∀ t ∈ T, t.1 ∈ KM := by
    intro t ⟨htZ, hdet1, htr1⟩
    obtain ⟨a, b, hab⟩ := mat_centralizer_span_unram
      (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using hreg) (congrArg Units.val (htZ δ rfl).symm)
    have htr_t : t.1.trace = 2 * a + b * δ.1.trace := by
      rw [hab, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        show (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = 2 by simp]; ring
    have hdet_t : (t.det : New.LocField v) = a ^ 2 + a * b * δ.1.trace + b ^ 2 * (δ.det : New.LocField v) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hab]
      simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply]; ring
    have hdisc_le : Valued.v (b ^ 2 * Δ) ≤ 1 := by
      rw [show b ^ 2 * Δ = t.1.trace ^ 2 - 4 * (t.det : New.LocField v) by simp only [Δ]; rw [htr_t, hdet_t]; ring]
      exact (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le htr1)
        (by rw [map_mul, hdet1, mul_one, show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow]
            exact pow_le_one₀ zero_le (v_two_le_one v)))
    have hb_le : Valued.v b ≤ WithZero.exp nb := by
      rw [map_mul, map_pow, ← hkΔ] at hdisc_le
      have h1 := withZero_le_mul_inv (c := (kΔ : WithZero (Multiplicative ℤ))) WithZero.coe_ne_zero hdisc_le
      change Valued.v b ^ 2 ≤ 1 * (WithZero.exp kΔ.toAdd)⁻¹ at h1; rw [one_mul, ← WithZero.exp_neg] at h1
      have hb2 : Valued.v b ^ 2 ≤ WithZero.exp (2 * nb) :=
        h1.trans (WithZero.exp_le_exp.mpr (by dsimp only [nb]; linarith [Int.le_natAbs (a := -kΔ.toAdd)]))
      by_contra! hgt
      exact not_lt_of_ge hb2 (by
        rw [show 2 * nb = nb + nb by ring, WithZero.exp_add, ← pow_two]; exact pow_lt_pow_left₀ hgt zero_le two_ne_zero)
    have ha_le : Valued.v a ≤ WithZero.exp na := by
      have h2a : Valued.v (2 * a) ≤ WithZero.exp (max 0 (nb + ktr)) := by
        rw [show (2 : New.LocField v) * a = t.1.trace - b * δ.1.trace by linear_combination -htr_t]
        refine (Valuation.map_sub _ _ _).trans (max_le (htr1.trans (WithZero.exp_le_exp.mpr (le_max_left _ _))) ?_)
        rw [map_mul]
        exact (mul_le_mul' hb_le hktr).trans (by rw [← WithZero.exp_add]; exact WithZero.exp_le_exp.mpr (le_max_right _ _))
      rw [map_mul, mul_comm, ← hk2] at h2a
      have h1 := withZero_le_mul_inv (c := (k2 : WithZero (Multiplicative ℤ))) WithZero.coe_ne_zero h2a
      change Valued.v a ≤ WithZero.exp (max 0 (nb + ktr)) * (WithZero.exp k2.toAdd)⁻¹ at h1
      rwa [← WithZero.exp_neg, ← WithZero.exp_add, ← sub_eq_add_neg] at h1
    exact ⟨(a, b), ⟨mem_uniformizer_mul_LocInt_of_v_le v na ha_le, mem_uniformizer_mul_LocInt_of_v_le v nb hb_le⟩, hab.symm⟩
  exact (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hKM.prod (hKM.image MulOpposite.continuous_op))).of_isClosed_subset
    ((isClosed_centralizer_singleton_loc v δ).inter (isOpen_and_isClosed_det_trace_cond v).2)
    fun t ht ↦ ⟨hT_mem_KM t ht, t⁻¹.1, hT_mem_KM t⁻¹ (T.inv_mem ht), rfl⟩

/-- `localTorusCompactSubgroup` is open inside `Subgroup.centralizer {δ}`. -/
lemma isOpen_localTorusCompactSubgroup_sub (v : New.FinPlace K) (δ : GL (Fin 2) (New.LocField v))
    (hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v)) :
    IsOpen (((localTorusCompactSubgroup v δ hreg).subgroupOf (Subgroup.centralizer {δ})) :
      Set (Subgroup.centralizer {δ})) := by
  have heq : (((localTorusCompactSubgroup v δ hreg).subgroupOf (Subgroup.centralizer {δ})) :
        Set (Subgroup.centralizer {δ})) =
      Subtype.val ⁻¹' {t : GL (Fin 2) (New.LocField v) | Valued.v (t.det : New.LocField v) = 1 ∧ Valued.v t.1.trace ≤ 1} := by
    ext ⟨t, htZ⟩; simp only [SetLike.mem_coe, Subgroup.mem_subgroupOf, Set.mem_preimage, Set.mem_ofPred_eq,
      localTorusCompactSubgroup]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨htZ, h⟩⟩
  rw [heq]; exact (isOpen_and_isClosed_det_trace_cond v).1.preimage continuous_subtypeVal

/-- For any finite place `v` and regular `δ : GL₂(F_v)`, `maxCompactSubgroup Z_δ = localTorusCompactSubgroup`. -/
theorem maxCompactSubgroup_centralizer_eq_localTorusCompact (v : New.FinPlace K)
    {δ : GL (Fin 2) (New.LocField v)} (hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v)) :
    maxCompactSubgroup (Subgroup.centralizer {δ}) = localTorusCompactSubgroup v δ hreg := by
  refine le_antisymm ?_ ?_
  · rw [maxCompactSubgroup, iSup_le_iff]; intro U; rw [iSup_le_iff]; intro hUZ; rw [iSup_le_iff]; intro hUcpt t ht
    exact ⟨hUZ ht, v_det_eq_one_and_v_trace_le_one_of_compact_gen v hUcpt ht⟩
  · exact le_iSup_of_le (localTorusCompactSubgroup v δ hreg)
      (le_iSup_of_le (fun _ h ↦ h.1) (le_iSup_of_le (isCompact_localTorusCompactSubgroup v δ hreg) le_rfl))

theorem isCompact_maxCompactSubgroup_centralizer (v : New.FinPlace K) {δ : GL (Fin 2) (New.LocField v)}
    (hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v)) :
    IsCompact (maxCompactSubgroup (Subgroup.centralizer {δ}) : Set (GL (Fin 2) (New.LocField v))) :=
  maxCompactSubgroup_centralizer_eq_localTorusCompact v hreg ▸ isCompact_localTorusCompactSubgroup v δ hreg

theorem isOpen_maxCompactSubgroup_centralizer_sub (v : New.FinPlace K) {δ : GL (Fin 2) (New.LocField v)}
    (hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v)) :
    IsOpen (((maxCompactSubgroup (Subgroup.centralizer {δ})).subgroupOf
      (Subgroup.centralizer {δ})) : Set (Subgroup.centralizer {δ})) :=
  maxCompactSubgroup_centralizer_eq_localTorusCompact v hreg ▸ isOpen_localTorusCompactSubgroup_sub v δ hreg

theorem inf_conj_le_maxCompactSubgroup (v : New.FinPlace K) (δ : GL (Fin 2) (New.LocField v))
    {K_v : Subgroup (GL (Fin 2) (New.LocField v))} (hKcpt : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v))))
    (g : GL (Fin 2) (New.LocField v)) :
    Subgroup.centralizer {δ} ⊓ K_v.map (MulAut.conj g).toMonoidHom ≤ maxCompactSubgroup (Subgroup.centralizer {δ}) := by
  let H := Subgroup.centralizer {δ} ⊓ K_v.map (MulAut.conj g).toMonoidHom
  have hKconj_cpt : IsCompact ((K_v.map (MulAut.conj g).toMonoidHom : Subgroup _) : Set (GL (Fin 2) (New.LocField v))) := by
    change IsCompact ((fun k ↦ g * k * g⁻¹) '' (K_v : Set _)); exact hKcpt.image (by fun_prop)
  exact le_iSup_of_le H (le_iSup_of_le inf_le_left
    (le_iSup_of_le (hKconj_cpt.inter_left (isClosed_centralizer_singleton_loc v δ)) le_rfl))

theorem finite_maxCompactSubgroup_quot_inf_conj (v : New.FinPlace K) {δ : GL (Fin 2) (New.LocField v)}
    (hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v))
    {K_v : Subgroup (GL (Fin 2) (New.LocField v))} (hKopen : IsOpen (K_v : Set (GL (Fin 2) (New.LocField v))))
    (_hKcpt : IsCompact (K_v : Set (GL (Fin 2) (New.LocField v)))) (g : GL (Fin 2) (New.LocField v)) :
    Finite (↥(maxCompactSubgroup (Subgroup.centralizer {δ})) ⧸
      (Subgroup.centralizer {δ} ⊓ K_v.map (MulAut.conj g).toMonoidHom).subgroupOf
        (maxCompactSubgroup (Subgroup.centralizer {δ}))) := by
  let M := maxCompactSubgroup (Subgroup.centralizer {δ})
  let H := Subgroup.centralizer {δ} ⊓ K_v.map (MulAut.conj g).toMonoidHom
  have hKg_open : IsOpen ((K_v.map (MulAut.conj g).toMonoidHom : Subgroup _) : Set (GL (Fin 2) (New.LocField v))) := by
    have heq : ((K_v.map (MulAut.conj g).toMonoidHom : Subgroup _) : Set (GL (Fin 2) (New.LocField v))) =
        (fun y ↦ g⁻¹ * y * g) ⁻¹' (K_v : Set _) := by
      ext y; simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Set.mem_preimage, MulAut.conj_apply]
      exact ⟨fun ⟨k, hk, h⟩ ↦ by rw [← h]; group; exact hk, fun hk ↦ ⟨g⁻¹ * y * g, hk, by group⟩⟩
    rw [heq]; exact hKopen.preimage (by fun_prop)
  have hHM_open : IsOpen ((H.subgroupOf M : Subgroup M) : Set M) := by
    have hMZ : M ≤ Subgroup.centralizer {δ} := iSup_le fun _ ↦ iSup_le fun hU ↦ iSup_le fun _ ↦ hU
    have heq : ((H.subgroupOf M : Subgroup M) : Set M) = Subtype.val ⁻¹' (K_v.map (MulAut.conj g).toMonoidHom : Set _) := by
      ext m; exact ⟨fun hm ↦ hm.2, fun hm ↦ ⟨hMZ m.2, hm⟩⟩
    rw [heq]; exact hKg_open.preimage continuous_subtypeVal
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_maxCompactSubgroup_centralizer v hreg)
  let _ : DiscreteTopology (M ⧸ H.subgroupOf M) := QuotientGroup.discreteTopology hHM_open
  exact finite_of_compact_of_discrete

end Lib.HilbertGalois
