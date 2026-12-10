module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Tactic.Lemma

/-!
# Trace-unit and positive-determinant-order support semigroup at `v ∣ 𝔫`

Defines the multiplicative local subsemigroup `trUnitDetPosSet v` (`v(a) < 1`, `v(b) ≤ 1`,
`v(c) < 1`, `v(d - 1) < 1`), proves it is closed under multiplication, bi-invariant under
`localK1 𝔫 v` (for `v ∣ 𝔫`), preserved by isometric ring homs, has `Valued.v (trace M) = 1`,
and contains the support of `localConvPow v (localK1 𝔫 v) (localHeckeK1 𝔫 v) m` for `m ≥ 1`
with `Valued.v det = exp (-m)`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section TrUnitDetPosSemigroup

variable {K : Type} [Field K] [NumberField K]

/-- Local subsemigroup of matrices with `v(a) < 1`, `v(b) ≤ 1`, `v(c) < 1`, `v(d - 1) < 1`. -/
def trUnitDetPosSet (v : New.FinPlace K) : Set (GL (Fin 2) (New.LocField v)) :=
  {M | Valued.v (M.1 0 0) < 1 ∧ Valued.v (M.1 0 1) ≤ 1 ∧
       Valued.v (M.1 1 0) < 1 ∧ Valued.v (M.1 1 1 - 1) < 1}

lemma val_d_eq_one_of_mem_trUnitDetPosSet {v : New.FinPlace K}
    {M : GL (Fin 2) (New.LocField v)} (hM : M ∈ trUnitDetPosSet v) :
    Valued.v (M.1 1 1) = 1 := by
  have hlt : Valued.v (M.1 1 1 - 1) < Valued.v (1 : New.LocField v) := by
    rw [map_one]; exact hM.2.2.2
  rw [show M.1 1 1 = 1 + (M.1 1 1 - 1) by ring,
    Valued.v.map_add_of_distinct_val hlt.ne', map_one]
  exact max_eq_left hM.2.2.2.le

lemma val_trace_eq_one_of_mem_trUnitDetPosSet {v : New.FinPlace K}
    {M : GL (Fin 2) (New.LocField v)} (hM : M ∈ trUnitDetPosSet v) :
    Valued.v (M.1 0 0 + M.1 1 1) = 1 := by
  have hd := val_d_eq_one_of_mem_trUnitDetPosSet hM
  rw [add_comm, Valued.v.map_add_of_distinct_val (by rw [hd]; exact hM.1.ne'), hd]
  exact max_eq_left hM.1.le

lemma trUnitDetPosSet_mul {v : New.FinPlace K} {A B : GL (Fin 2) (New.LocField v)}
    (hA : A ∈ trUnitDetPosSet v) (hB : B ∈ trUnitDetPosSet v) :
    A * B ∈ trUnitDetPosSet v := by
  have hAd := val_d_eq_one_of_mem_trUnitDetPosSet hA
  have hBd := val_d_eq_one_of_mem_trUnitDetPosSet hB
  have hmul_lt_of_lt_le {x y : New.LocField v} (hx : Valued.v x < 1) (hy : Valued.v y ≤ 1) :
      Valued.v (x * y) < 1 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt (by simpa using hx)
  have hmul_lt_of_le_lt {x y : New.LocField v} (hx : Valued.v x ≤ 1) (hy : Valued.v y < 1) :
      Valued.v (x * y) < 1 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt (by simpa using hy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt
      (hmul_lt_of_lt_le hA.1 hB.1.le) (hmul_lt_of_le_lt hA.2.1 hB.2.2.1))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans (max_le
      (by rw [map_mul]; exact (mul_le_mul hA.1.le hB.2.1 zero_le zero_le).trans (by simp))
      (by rw [map_mul, hBd, mul_one]; exact hA.2.1))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt
      (hmul_lt_of_lt_le hA.2.2.1 hB.1.le) (hmul_lt_of_le_lt hAd.le hB.2.2.1))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      show A.1 1 0 * B.1 0 1 + A.1 1 1 * B.1 1 1 - 1 =
        A.1 1 0 * B.1 0 1 + (A.1 1 1 - 1) * B.1 1 1 + (B.1 1 1 - 1) by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt
      ((Valuation.map_add _ _ _).trans_lt (max_lt
        (hmul_lt_of_lt_le hA.2.2.1 hB.2.1) (hmul_lt_of_lt_le hA.2.2.2 hBd.le)))
      hB.2.2.2)

lemma localK1_entries_of_dvd {𝔫 : (Ideal (𝓞 K))⁰} {v : New.FinPlace K} (hv : v.asIdeal ∣ 𝔫.1)
    {u : GL (Fin 2) (New.LocField v)} (hu : u ∈ localK1 𝔫 v) :
    (∀ i j, Valued.v (u.1 i j) ≤ 1) ∧ Valued.v (u.1 1 0) < 1 ∧
      Valued.v (u.1 1 1 - 1) < 1 ∧ Valued.v (u.det : New.LocField v) = 1 := by
  obtain ⟨huK, h10, h11⟩ := (mem_localK1_iff 𝔫 v u).mp hu
  have hcnt : 1 ≤ FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have h0 := FractionalIdeal.count_coeIdeal_nonneg K v 𝔫.1
    have hne : FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := fun h ↦
      (FractionalIdeal.count_coeIdeal_eq_zero_iff (ne_zero_ideal0 𝔫)).mp h hv
    omega
  have hexp_lt : WithZero.exp (-FractionalIdeal.count K v (𝔫.1 : FractionalIdeal (𝓞 K)⁰ K)) < 1 := by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  have hent : ∀ i j, Valued.v (u.1 i j) ≤ 1 := ((mem_localIntGL_iff_val_le_one v u).mp huK).1
  have hdet : Valued.v (u.det : New.LocField v) = 1 := by
    obtain ⟨u₀, hu₀⟩ := huK
    have hdet_eq : (u.det : New.LocField v) = (u₀.det.1 : New.LocField v) := by
      rw [← hu₀]; change (Matrix.map u₀.1 (algebraMap (New.LocInt v) (New.LocField v))).det = _
      simp [Matrix.det_fin_two]
    have hmul : Valued.v (u₀.det.1 : New.LocField v) * Valued.v (u₀.det⁻¹.1 : New.LocField v) = 1 := by
      rw [← map_mul]
      change Valued.v (((u₀.det.1 * u₀.det⁻¹.1 : New.LocInt v) : New.LocField v)) = 1
      have h1 : (u₀.det.1 : New.LocInt v) * u₀.det⁻¹.1 = 1 := u₀.det.mul_inv
      rw [h1, OneMemClass.coe_one, map_one]
    have hle1 : Valued.v (u₀.det.1 : New.LocField v) ≤ 1 := u₀.det.1.2
    have hle2 : Valued.v (u₀.det⁻¹.1 : New.LocField v) ≤ 1 := u₀.det⁻¹.1.2
    rw [hdet_eq]; refine le_antisymm hle1 (not_lt.mp fun hlt ↦ ?_)
    have : Valued.v (u₀.det.1 : New.LocField v) * Valued.v (u₀.det⁻¹.1 : New.LocField v) < 1 :=
      (mul_le_mul_of_nonneg_left hle2 zero_le).trans_lt (by simpa using hlt)
    exact this.ne hmul
  exact ⟨hent, h10.trans_lt hexp_lt, h11.trans_lt hexp_lt, hdet⟩

lemma trUnitDetPosSet_mul_localK1_left {𝔫 : (Ideal (𝓞 K))⁰} {v : New.FinPlace K}
    (hv : v.asIdeal ∣ 𝔫.1) {u M : GL (Fin 2) (New.LocField v)}
    (hu : u ∈ localK1 𝔫 v) (hM : M ∈ trUnitDetPosSet v) :
    u * M ∈ trUnitDetPosSet v := by
  obtain ⟨hent, hu10, hu11, _⟩ := localK1_entries_of_dvd hv hu
  have hMd := val_d_eq_one_of_mem_trUnitDetPosSet hM
  have hmul_lt_le {x y : New.LocField v} (hx : Valued.v x < 1) (hy : Valued.v y ≤ 1) :
      Valued.v (x * y) < 1 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt (by simpa using hx)
  have hmul_le_lt {x y : New.LocField v} (hx : Valued.v x ≤ 1) (hy : Valued.v y < 1) :
      Valued.v (x * y) < 1 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt (by simpa using hy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt
      (hmul_le_lt (hent 0 0) hM.1) (hmul_le_lt (hent 0 1) hM.2.2.1))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans (max_le
      (by rw [map_mul]; exact (mul_le_mul (hent 0 0) hM.2.1 zero_le zero_le).trans (by simp))
      (by rw [map_mul, hMd, mul_one]; exact hent 0 1))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt
      (hmul_lt_le hu10 hM.1.le) (hmul_le_lt (hent 1 1) hM.2.2.1))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      show u.1 1 0 * M.1 0 1 + u.1 1 1 * M.1 1 1 - 1 =
        u.1 1 0 * M.1 0 1 + (u.1 1 1 - 1) * M.1 1 1 + (M.1 1 1 - 1) by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt
      ((Valuation.map_add _ _ _).trans_lt (max_lt
        (hmul_lt_le hu10 hM.2.1) (hmul_lt_le hu11 hMd.le)))
      hM.2.2.2)

lemma trUnitDetPosSet_mul_localK1_right {𝔫 : (Ideal (𝓞 K))⁰} {v : New.FinPlace K}
    (hv : v.asIdeal ∣ 𝔫.1) {M u : GL (Fin 2) (New.LocField v)}
    (hM : M ∈ trUnitDetPosSet v) (hu : u ∈ localK1 𝔫 v) :
    M * u ∈ trUnitDetPosSet v := by
  obtain ⟨hent, hu10, hu11, _⟩ := localK1_entries_of_dvd hv hu
  have hMd := val_d_eq_one_of_mem_trUnitDetPosSet hM
  have hmul_lt_le {x y : New.LocField v} (hx : Valued.v x < 1) (hy : Valued.v y ≤ 1) :
      Valued.v (x * y) < 1 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hy zero_le).trans_lt (by simpa using hx)
  have hmul_le_lt {x y : New.LocField v} (hx : Valued.v x ≤ 1) (hy : Valued.v y < 1) :
      Valued.v (x * y) < 1 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt (by simpa using hy)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt
      (hmul_lt_le hM.1 (hent 0 0)) (hmul_le_lt hM.2.1 hu10))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans (max_le
      (by rw [map_mul]; exact (mul_le_mul hM.1.le (hent 0 1) zero_le zero_le).trans (by simp))
      (by rw [map_mul]; exact (mul_le_mul hM.2.1 (hent 1 1) zero_le zero_le).trans (by simp)))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt
      (hmul_lt_le hM.2.2.1 (hent 0 0)) (hmul_le_lt hMd.le hu10))
  · rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      show M.1 1 0 * u.1 0 1 + M.1 1 1 * u.1 1 1 - 1 =
        M.1 1 0 * u.1 0 1 + (M.1 1 1 - 1) * u.1 1 1 + (u.1 1 1 - 1) by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt
      ((Valuation.map_add _ _ _).trans_lt (max_lt
        (hmul_lt_le hM.2.2.1 (hent 0 1)) (hmul_lt_le hM.2.2.2 (hent 1 1))))
      hu11)

lemma localHeckeDiag_mem_trUnitDetPosSet (v : New.FinPlace K) :
    localHeckeDiag v ∈ trUnitDetPosSet v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Valued.v (New.uniformizer v : New.LocField v) < 1
    rw [New.v_uniformizer, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega)
  · change Valued.v (0 : New.LocField v) ≤ 1; simp
  · change Valued.v (0 : New.LocField v) < 1; simp
  · change Valued.v ((1 : New.LocField v) - 1) < 1; simp

lemma localHeckeK1_support_trUnitDetPosSet {𝔫 : (Ideal (𝓞 K))⁰} {v : New.FinPlace K}
    (hv : v.asIdeal ∣ 𝔫.1) {g : GL (Fin 2) (New.LocField v)} (hg : localHeckeK1 𝔫 v g ≠ 0) :
    g ∈ trUnitDetPosSet v ∧ Valued.v (g.det : New.LocField v) = WithZero.exp (-1) := by
  have hmem : g ∈ DoubleCoset.doubleCoset (localHeckeDiag v) (localK1 𝔫 v : Set _) (localK1 𝔫 v) :=
    Classical.byContradiction fun h ↦ hg (ite_eq_right_iff.mpr fun hm ↦ absurd hm h)
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hmem
  refine ⟨trUnitDetPosSet_mul_localK1_right hv
      (trUnitDetPosSet_mul_localK1_left hv ha (localHeckeDiag_mem_trUnitDetPosSet v)) hb, ?_⟩
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_mul, map_mul,
    (localK1_entries_of_dvd hv ha).2.2.2, (localK1_entries_of_dvd hv hb).2.2.2, one_mul, mul_one]
  change Valued.v ((localHeckeDiag v).1.det) = WithZero.exp (-1)
  simp [localHeckeDiag, Matrix.det_diagonal]

lemma localConvPow_localHeckeK1_support {𝔫 : (Ideal (𝓞 K))⁰} {v : New.FinPlace K}
    (hv : v.asIdeal ∣ 𝔫.1) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {g : GL (Fin 2) (New.LocField v)},
      localConvPow v (localK1 𝔫 v) (localHeckeK1 𝔫 v) m g ≠ 0 →
      g ∈ trUnitDetPosSet v ∧ Valued.v (g.det : New.LocField v) = WithZero.exp (-(m : ℤ))
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, g, hg => by
    rw [localConvPow_one (isLocalTestFn_localHeckeK1 𝔫 v)] at hg
    simpa using localHeckeK1_support_trUnitDetPosSet hv hg
  | m + 2, _, g, hg => by
    have hex : ∃ r : GL (Fin 2) (New.LocField v) ⧸ localK1 𝔫 v,
        localHeckeK1 𝔫 v r.out *
          localConvPow v (localK1 𝔫 v) (localHeckeK1 𝔫 v) (m + 1) (r.out⁻¹ * g) ≠ 0 := by
      by_contra! h0
      exact hg (by rw [localConvPow, localConv]; simp [h0])
    obtain ⟨r, hr⟩ := hex
    obtain ⟨h1m, h1d⟩ := localHeckeK1_support_trUnitDetPosSet hv (left_ne_zero_of_mul hr)
    obtain ⟨h2m, h2d⟩ := localConvPow_localHeckeK1_support hv (m := m + 1) (by omega)
      (right_ne_zero_of_mul hr)
    have hmul_eq : r.out * (r.out⁻¹ * g) = g := mul_inv_cancel_left r.out g
    refine ⟨hmul_eq ▸ trUnitDetPosSet_mul h1m h2m, ?_⟩
    rw [← hmul_eq, map_mul, Units.val_mul, map_mul, h1d, h2d, ← WithZero.exp_add]
    congr 1; push_cast; omega

lemma trUnitDetPosSet_map_of_isometry {K₁ K₂ : Type} [Field K₁] [NumberField K₁]
    [Field K₂] [NumberField K₂] {u : New.FinPlace K₁} {w : New.FinPlace K₂}
    (φ : New.LocField u →+* New.LocField w)
    (hiso : ∀ x : New.LocField u, Valued.v (φ x) = Valued.v x)
    {M : GL (Fin 2) (New.LocField u)} (hM : M ∈ trUnitDetPosSet u) :
    Matrix.GeneralLinearGroup.map φ M ∈ trUnitDetPosSet w := by
  refine ⟨by simpa [hiso] using hM.1, by simpa [hiso] using hM.2.1,
    by simpa [hiso] using hM.2.2.1, ?_⟩
  change Valued.v (φ (M.1 1 1) - 1) < 1
  rw [← map_one φ, ← map_sub, hiso]; exact hM.2.2.2

end TrUnitDetPosSemigroup

end Lib.HilbertGalois
