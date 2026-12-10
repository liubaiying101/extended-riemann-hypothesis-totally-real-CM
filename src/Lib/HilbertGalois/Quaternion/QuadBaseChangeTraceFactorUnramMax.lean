module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Maximal compact subgroup of a local unramified torus

* `mat_centralizer_span_unram`: any `A` commuting with a regular `2 × 2` matrix `M` lies in
  `span {1, M}`.
* `mem_localIntGL_iff_det_factor`: `g ∈ GL₂(𝓞_v) ↔ (∀ i j, Valued.v (g i j) ≤ 1) ∧ Valued.v (det g) = 1`.
* `maxCompactSubgroup_centralizer_eq_inf_localIntGL`: for `δ ∈ GL₂(𝓞_v)` with `v(2) = 1` and
  `v(tr(δ)² - 4 det(δ)) = 1`, `maxCompactSubgroup (Subgroup.centralizer {δ}) = Z_δ ⊓ GL₂(𝓞_v)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {K : Type} [Field K] [NumberField K]

lemma mat_centralizer_span_unram {k : Type*} [Field k] {M : Matrix (Fin 2) (Fin 2) k}
    (hreg : M.trace ^ 2 ≠ 4 * M.det) {A : Matrix (Fin 2) (Fin 2) k} (hAM : A * M = M * A) :
    ∃ a b : k, A = a • (1 : Matrix (Fin 2) (Fin 2) k) + b • M := by
  have hns : ¬ (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) := by
    rintro ⟨h01, h10, h00⟩; apply hreg
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, h01, h10, h00]; ring
  obtain ⟨Q, hQ, hMQ⟩ := exists_conj_companion M hns
  let Q' : GL (Fin 2) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ
  let C : Matrix (Fin 2) (Fin 2) k := !![0, -M.det; 1, M.trace]
  have hQQ : Q'.1 * Q'⁻¹.1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hC : Q'⁻¹.1 * M * Q'.1 = C := by
    calc Q'⁻¹.1 * M * Q'.1 = Q'⁻¹.1 * (M * Q'.1) := mul_assoc _ _ _
      _ = Q'⁻¹.1 * (Q'.1 * C) := by rw [show Q'.1 = Q from rfl, hMQ]
      _ = (Q'⁻¹ * Q').1 * C := (mul_assoc _ _ _).symm
      _ = C := by simp
  let B := Q'⁻¹.1 * A * Q'.1
  have hBC : B * C = C * B := by
    calc B * C = (Q'⁻¹.1 * A * Q'.1) * (Q'⁻¹.1 * M * Q'.1) := by rw [hC]
      _ = Q'⁻¹.1 * A * (Q'.1 * Q'⁻¹.1) * M * Q'.1 := by simp only [mul_assoc]
      _ = Q'⁻¹.1 * (A * M) * Q'.1 := by rw [hQQ]; simp only [mul_one, mul_assoc]
      _ = Q'⁻¹.1 * (M * A) * Q'.1 := by rw [hAM]
      _ = Q'⁻¹.1 * M * (Q'.1 * Q'⁻¹.1) * A * Q'.1 := by rw [hQQ]; simp only [mul_one, mul_assoc]
      _ = C * B := by rw [← hC]; simp only [B, mul_assoc]
  have h10 : B 1 0 * (-M.det) = B 0 1 := by
    have hc := congrFun (congrFun hBC 0) 0
    simp [C, Matrix.mul_apply, Fin.sum_univ_two] at hc; rw [hc]; ring
  have h11 : B 1 1 = B 0 0 + B 1 0 * M.trace := by
    have hc := congrFun (congrFun hBC 1) 0
    simp [C, Matrix.mul_apply, Fin.sum_univ_two] at hc; rw [hc]; ring
  have hB_eq : B = B 0 0 • 1 + B 1 0 • C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, h10, h11]
  refine ⟨B 0 0, B 1 0, ?_⟩
  calc A = (Q'.1 * Q'⁻¹.1) * A * (Q'.1 * Q'⁻¹.1) := by rw [hQQ, one_mul, mul_one]
    _ = Q'.1 * B * Q'⁻¹.1 := by simp only [B, mul_assoc]
    _ = Q'.1 * (B 0 0 • 1 + B 1 0 • C) * Q'⁻¹.1 := by nth_rw 1 [hB_eq]
    _ = B 0 0 • (Q'.1 * Q'⁻¹.1) + B 1 0 • (Q'.1 * C * Q'⁻¹.1) := by
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    _ = B 0 0 • 1 + B 1 0 • M := by
        rw [hQQ, ← hC]; congr 2
        calc Q'.1 * (Q'⁻¹.1 * M * Q'.1) * Q'⁻¹.1 = (Q'.1 * Q'⁻¹.1) * M * (Q'.1 * Q'⁻¹.1) := by
              simp only [mul_assoc]
          _ = M := by rw [hQQ, one_mul, mul_one]

lemma mem_localIntGL_iff_det_factor (v : New.FinPlace K) (g : GL (Fin 2) (New.LocField v)) :
    g ∈ New.localIntGL (Fin 2) v ↔
      (∀ i j, Valued.v (g.1 i j) ≤ 1) ∧ Valued.v (g.det : New.LocField v) = 1 := by
  rw [New.mem_intGL]
  constructor
  · rintro ⟨hg, hginv⟩
    have hg' : ∀ i j, Valued.v (g.1 i j) ≤ 1 := fun i j ↦ New.mem_LocInt.mp (hg i j)
    have hginv' : ∀ i j, Valued.v (g⁻¹.1 i j) ≤ 1 := fun i j ↦ New.mem_LocInt.mp (hginv i j)
    refine ⟨hg', le_antisymm ?_ ?_⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact (Valuation.map_sub _ _ _).trans
        (max_le (by rw [map_mul]; exact mul_le_one' (hg' 0 0) (hg' 1 1))
          (by rw [map_mul]; exact mul_le_one' (hg' 0 1) (hg' 1 0)))
    · have hinv_le : Valued.v (g⁻¹.det : New.LocField v) ≤ 1 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        exact (Valuation.map_sub _ _ _).trans
          (max_le (by rw [map_mul]; exact mul_le_one' (hginv' 0 0) (hginv' 1 1))
            (by rw [map_mul]; exact mul_le_one' (hginv' 0 1) (hginv' 1 0)))
      rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀] at hinv_le
      exact (inv_le_one₀ (pos_iff_ne_zero.mpr (Valued.v.zero_iff.not.mpr g.det.ne_zero))).mp hinv_le
  · rintro ⟨hg, hdet1⟩
    refine ⟨fun i j ↦ New.mem_LocInt.mpr (hg i j), fun i j ↦ New.mem_LocInt.mpr ?_⟩
    have hinv_gen : ∀ {R : Type} [Field R] (A : GL (Fin 2) R),
        A⁻¹.1 = (A.det : R)⁻¹ • !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0] := by
      intro R _ A
      have hm : A.1 * ((A.det : R)⁻¹ • !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0]) = 1 := by
        ext a b
        have hd : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = A.1.det := by
          rw [Matrix.det_fin_two]
        have hd_ne : A.1.det ≠ 0 := by
          rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact A.det.ne_zero
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two]
        · rw [show A.1 0 0 * (A.1.det⁻¹ * A.1 1 1) + -(A.1 0 1 * (A.1.det⁻¹ * A.1 1 0)) =
              A.1.det⁻¹ * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) by ring,
            hd, inv_mul_cancel₀ hd_ne]
        · ring
        · ring
        · rw [show -(A.1 1 0 * (A.1.det⁻¹ * A.1 0 1)) + A.1 1 1 * (A.1.det⁻¹ * A.1 0 0) =
              A.1.det⁻¹ * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) by ring,
            hd, inv_mul_cancel₀ hd_ne]
      have h1 : A⁻¹.1 * (A.1 * ((A.det : R)⁻¹ • !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0])) = A⁻¹.1 := by
        rw [hm, mul_one]
      rw [← mul_assoc, show A⁻¹.1 * A.1 = 1 from Units.inv_val A, one_mul] at h1
      exact h1.symm
    rw [hinv_gen g, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hdet1, inv_one, one_mul]
    fin_cases i <;> fin_cases j <;> simp [hg]

private lemma v_det_eq_one_and_v_trace_le_one_of_compact (v : New.FinPlace K)
    (h2v : Valued.v (2 : New.LocField v) = 1)
    {U : Subgroup (GL (Fin 2) (New.LocField v))}
    (hU : IsCompact (U : Set (GL (Fin 2) (New.LocField v))))
    {t : GL (Fin 2) (New.LocField v)} (ht : t ∈ U) :
    Valued.v (t.det : New.LocField v) = 1 ∧ Valued.v (t.1.trace : New.LocField v) ≤ 1 := by
  have hcont_ent (i j : Fin 2) : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ g.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) (New.LocField v))))
  have hcont_det : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ (g.det : New.LocField v)) := by
    have : (fun g : GL (Fin 2) (New.LocField v) ↦ (g.det : New.LocField v)) =
        fun g ↦ g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 := funext fun g ↦ by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    rw [this]; exact ((hcont_ent 0 0).mul (hcont_ent 1 1)).sub ((hcont_ent 0 1).mul (hcont_ent 1 0))
  have hcont_tr : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ g.1.trace) := by
    have : (fun g : GL (Fin 2) (New.LocField v) ↦ g.1.trace) = fun g ↦ g.1 0 0 + g.1 1 1 :=
      funext fun g ↦ Matrix.trace_fin_two g.1
    rw [this]; exact (hcont_ent 0 0).add (hcont_ent 1 1)
  have hbdd {f : GL (Fin 2) (New.LocField v) → New.LocField v} (hf : Continuous f) :
      ∃ M : WithZero (Multiplicative ℤ), ∀ g ∈ U, Valued.v (f g) ≤ M := by
    have hcomp : IsCompact (f '' (U : Set (GL (Fin 2) (New.LocField v)))) := hU.image hf
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ x ∈ f '' (U : Set _), Valued.v x ≤ WithZero.exp m := by
      have hopen : ∀ n : ℤ, IsOpen {x : New.LocField v | Valued.v x < WithZero.exp n} :=
        fun n ↦ New.isOpen_v_lt v (WithZero.exp n)
      have hcov : f '' (U : Set _) ⊆ ⋃ n : ℤ, {x : New.LocField v | Valued.v x < WithZero.exp n} := by
        intro x _
        rcases eq_or_ne (Valued.v x) 0 with h0 | h0
        · exact Set.mem_iUnion.mpr ⟨0, by simp [h0]⟩
        · obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp h0
          refine Set.mem_iUnion.mpr ⟨k.toAdd + 1, ?_⟩
          show Valued.v x < WithZero.exp (k.toAdd + 1)
          rw [← hk]
          change WithZero.exp k.toAdd < WithZero.exp (k.toAdd + 1)
          exact WithZero.exp_lt_exp.mpr (by omega)
      obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover _ hopen hcov
      let B : ℕ := s.sup Int.natAbs
      refine ⟨(B : ℤ) + 1, fun x hx ↦ ?_⟩
      obtain ⟨n, hns, hxn⟩ := Set.mem_iUnion₂.mp (hs hx)
      have hle : n ≤ (B : ℤ) :=
        (Int.le_natAbs).trans (Int.ofNat_le.mpr (Finset.le_sup (f := Int.natAbs) hns))
      exact hxn.le.trans (WithZero.exp_le_exp.mpr (by omega))
    exact ⟨WithZero.exp m, fun g hg ↦ hm (f g) ⟨g, hg, rfl⟩⟩
  have hdet1 : Valued.v (t.det : New.LocField v) = 1 := by
    obtain ⟨M, hM⟩ := hbdd hcont_det
    have hle1 (g : GL (Fin 2) (New.LocField v)) (hg : g ∈ U) : Valued.v (g.det : New.LocField v) ≤ 1 := by
      by_contra! hgt
      obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.zero_iff.not.mpr g.det.ne_zero)
      have hk_pos : 0 < k.toAdd := by
        rw [← hk, ← WithZero.exp_zero] at hgt
        exact WithZero.exp_lt_exp.mp hgt
      obtain ⟨N, hN⟩ : ∃ N : ℕ, M < WithZero.exp ((N : ℤ) * k.toAdd) := by
        rcases eq_or_ne M 0 with rfl | hM0
        · exact ⟨0, by simp⟩
        · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hM0
          refine ⟨(m.toAdd.natAbs + 1), ?_⟩
          rw [← hm]; change WithZero.exp m.toAdd < WithZero.exp _
          refine WithZero.exp_lt_exp.mpr ?_
          push_cast; nlinarith [le_abs_self m.toAdd, abs_nonneg m.toAdd]
      have hpow := hM (g ^ N) (U.pow_mem hg N)
      rw [map_pow, Units.val_pow_eq_pow_val, map_pow, ← hk] at hpow
      change WithZero.exp k.toAdd ^ N ≤ M at hpow
      rw [← WithZero.exp_nsmul, nsmul_eq_mul] at hpow
      exact not_lt_of_ge hpow hN
    refine le_antisymm (hle1 t ht) ?_
    have hinv := hle1 t⁻¹ (U.inv_mem ht)
    rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀] at hinv
    exact (inv_le_one₀ (pos_iff_ne_zero.mpr (Valued.v.zero_iff.not.mpr t.det.ne_zero))).mp hinv
  refine ⟨hdet1, ?_⟩
  by_contra! hgt
  obtain ⟨M, hM⟩ := hbdd hcont_tr
  have hch_gen : ∀ {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R),
      A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
    intro R _ A; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  have htr_rec : ∀ n : ℕ, (t ^ (n + 2)).1.trace =
      t.1.trace * (t ^ (n + 1)).1.trace - (t.det : New.LocField v) * (t ^ n).1.trace := fun n ↦ by
    have hch : t.1 * t.1 = t.1.trace • t.1 - (t.det : New.LocField v) • (1 : Matrix (Fin 2) (Fin 2) _) := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using hch_gen t.1
    have hpow : (t ^ (n + 2)).1 = t.1.trace • (t ^ (n + 1)).1 - (t.det : New.LocField v) • (t ^ n).1 := by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        pow_add, pow_two, ← mul_assoc, mul_assoc (t.1 ^ n) t.1 t.1, hch, mul_sub,
        mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
    rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  have htr_pow : ∀ n : ℕ, Valued.v (t ^ (n + 1)).1.trace = Valued.v t.1.trace ^ (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | n
      · simp
      · rw [htr_rec 0, pow_one, pow_zero, Units.val_one,
          show (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = 2 by simp]
        have hlt : Valued.v ((t.det : New.LocField v) * 2) < Valued.v (t.1.trace * t.1.trace) := by
          rw [map_mul, map_mul, hdet1, h2v, mul_one]; exact one_lt_mul'' hgt hgt
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_mul, pow_two]
      · rw [htr_rec (n + 1)]
        have h1 := ih (n + 1) (by omega)
        have h2 := ih n (by omega)
        have hlt : Valued.v ((t.det : New.LocField v) * (t ^ (n + 1)).1.trace) <
            Valued.v (t.1.trace * (t ^ (n + 2)).1.trace) := by
          rw [map_mul, map_mul, hdet1, one_mul, h1, h2, ← pow_succ']
          exact pow_lt_pow_right₀ hgt (by omega)
        rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_mul, h1, ← pow_succ']
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp (ne_of_gt (lt_trans zero_lt_one hgt))
  have hk_pos : 0 < k.toAdd := by
    rw [← hk, ← WithZero.exp_zero] at hgt; exact WithZero.exp_lt_exp.mp hgt
  obtain ⟨N, hN⟩ : ∃ N : ℕ, M < WithZero.exp (((N + 1 : ℕ) : ℤ) * k.toAdd) := by
    rcases eq_or_ne M 0 with rfl | hM0
    · exact ⟨0, by simp⟩
    · obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hM0
      refine ⟨m.toAdd.natAbs, ?_⟩
      rw [← hm]; change WithZero.exp m.toAdd < WithZero.exp _
      refine WithZero.exp_lt_exp.mpr ?_
      push_cast; nlinarith [le_abs_self m.toAdd, abs_nonneg m.toAdd]
  have hbd := hM (t ^ (N + 1)) (U.pow_mem ht (N + 1))
  rw [htr_pow N, ← hk] at hbd
  change WithZero.exp k.toAdd ^ (N + 1) ≤ M at hbd
  rw [← WithZero.exp_nsmul, nsmul_eq_mul] at hbd
  exact not_lt_of_ge hbd hN

/-- At an unramified place (`δ ∈ GL₂(𝓞_v)`, `v(2) = 1`, `v(tr(δ)² - 4 det(δ)) = 1`), the maximal
compact subgroup of `Z_δ = centralizer {δ}` is `Z_δ ⊓ GL₂(𝓞_v)`. -/
theorem maxCompactSubgroup_centralizer_eq_inf_localIntGL (v : New.FinPlace K)
    {δ : GL (Fin 2) (New.LocField v)}
    (hδK : δ ∈ New.localIntGL (Fin 2) v)
    (h2v : Valued.v (2 : New.LocField v) = 1)
    (hΔ : Valued.v (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) = 1) :
    maxCompactSubgroup (Subgroup.centralizer {δ}) =
      Subgroup.centralizer {δ} ⊓ New.localIntGL (Fin 2) v := by
  let Z := Subgroup.centralizer {δ}
  let K_v := New.localIntGL (Fin 2) v
  have hreg : δ.1.trace ^ 2 ≠ 4 * (δ.det : New.LocField v) := fun heq ↦ by
    rw [heq, sub_self, map_zero] at hΔ; exact zero_ne_one hΔ
  have hZ_closed : IsClosed (Z : Set (GL (Fin 2) (New.LocField v))) := by
    have hcont : Continuous (fun g : GL (Fin 2) (New.LocField v) ↦ g * δ * g⁻¹) :=
      (continuous_id.mul continuous_const).mul continuous_inv
    have hset : (Z : Set (GL (Fin 2) (New.LocField v))) = (fun g ↦ g * δ * g⁻¹) ⁻¹' {δ} := by
      ext g; simp only [SetLike.mem_coe, Z, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
        forall_eq, Set.mem_preimage]
      exact ⟨fun h ↦ by rw [← h, mul_inv_cancel_right], fun h ↦ (mul_inv_eq_iff_eq_mul.mp h).symm⟩
    rw [hset]; exact isClosed_singleton.preimage hcont
  refine le_antisymm ?_ ?_
  · rw [maxCompactSubgroup, iSup_le_iff]; intro U
    rw [iSup_le_iff]; intro hUZ
    rw [iSup_le_iff]; intro hUcpt t ht
    refine ⟨hUZ ht, ?_⟩
    obtain ⟨hdet1, htr1⟩ := v_det_eq_one_and_v_trace_le_one_of_compact v h2v hUcpt ht
    have hcomm : t.1 * δ.1 = δ.1 * t.1 := congrArg Units.val ((hUZ ht δ rfl).symm)
    obtain ⟨a, b, hab⟩ := mat_centralizer_span_unram hreg hcomm
    have htr_t : t.1.trace = 2 * a + b * δ.1.trace := by
      rw [hab, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        show (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)).trace = 2 by simp]
      ring
    have hdet_t : (t.det : New.LocField v) = a ^ 2 + a * b * δ.1.trace + b ^ 2 * (δ.det : New.LocField v) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hab]
      simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply]
      ring
    have hdisc_t : t.1.trace ^ 2 - 4 * (t.det : New.LocField v) =
        b ^ 2 * (δ.1.trace ^ 2 - 4 * (δ.det : New.LocField v)) := by
      rw [htr_t, hdet_t]; ring
    have h4v : Valued.v (4 : New.LocField v) = 1 := by
      rw [show (4 : New.LocField v) = 2 ^ 2 by norm_num, map_pow, h2v, one_pow]
    have hb_le : Valued.v b ≤ 1 := by
      have hb2 : Valued.v b ^ 2 ≤ 1 := by
        conv_lhs => rw [← map_pow, ← mul_one (Valued.v (b ^ 2)), ← hΔ, ← map_mul, ← hdisc_t]
        exact (Valuation.map_sub _ _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le htr1)
          (by rw [map_mul, h4v, hdet1, mul_one]))
      by_contra! hgt
      exact not_lt_of_ge hb2 (one_lt_pow₀ hgt two_ne_zero)
    have hδ_ent : ∀ i j, Valued.v (δ.1 i j) ≤ 1 := fun i j ↦
      New.mem_LocInt.mp ((New.mem_intGL.mp hδK).1 i j)
    have hδ_tr : Valued.v δ.1.trace ≤ 1 := by
      rw [Matrix.trace_fin_two]; exact (Valuation.map_add _ _ _).trans (max_le (hδ_ent 0 0) (hδ_ent 1 1))
    have ha_le : Valued.v a ≤ 1 := by
      have h2a : Valued.v (2 * a) ≤ 1 := by
        rw [show 2 * a = t.1.trace - b * δ.1.trace by linear_combination -htr_t]
        exact (Valuation.map_sub _ _ _).trans (max_le htr1 (by rw [map_mul]; exact mul_le_one' hb_le hδ_tr))
      rwa [map_mul, h2v, one_mul] at h2a
    exact (mem_localIntGL_iff_det_factor v t).mpr ⟨fun i j ↦ by
      rw [hab, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (by rw [map_mul]; exact mul_le_one' hb_le (hδ_ent i j)))
      rw [map_mul]; refine mul_le_one' ha_le ?_
      fin_cases i <;> fin_cases j <;> simp, hdet1⟩
  · have hKcpt : IsCompact ((Z ⊓ K_v : Subgroup _) : Set (GL (Fin 2) (New.LocField v))) :=
      (New.isCompact_localIntGL v).inter_left hZ_closed
    exact le_iSup_of_le (Z ⊓ K_v) (le_iSup_of_le inf_le_left (le_iSup_of_le hKcpt le_rfl))

end Lib.HilbertGalois
