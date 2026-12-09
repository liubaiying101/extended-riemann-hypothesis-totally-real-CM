module

public import Lib.Adelic.Adeles.Basic
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP04
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP19
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityElliptic

lemma hensel_quad_root {K : Type} [Field K] [NumberField K] (u : New.FinPlace K)
    {c : New.LocField u} (hc : Valued.v c < 1) :
    ∃ y : New.LocField u, Valued.v y ≤ Valued.v c ∧ y ^ 2 - y + c = 0 := by
  let E := New.LocField u
  have hc_le : Valued.v c ≤ WithZero.exp (-1) := v_lt_one_iff_le_exp_neg_one.mp hc
  let y : ℕ → E := Nat.rec 0 (fun _ prev ↦ c + prev ^ 2)
  have hy0 : y 0 = 0 := rfl
  have hy_succ (n : ℕ) : y (n + 1) = c + (y n) ^ 2 := rfl
  have hy_bound (n : ℕ) : Valued.v (y n) ≤ Valued.v c := by
    induction n with
    | zero => simp [hy0]
    | succ n ih =>
      rw [hy_succ]
      refine Valued.v.map_add_le (le_refl _) ?_
      rw [map_pow, sq]
      calc Valued.v (y n) * Valued.v (y n)
          ≤ Valued.v c * 1 := mul_le_mul ih (le_trans ih hc.le) zero_le zero_le
        _ = Valued.v c := mul_one _
  have hy_step (n : ℕ) : Valued.v (y (n + 1) - y n) ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by
    induction n with
    | zero =>
      rw [hy_succ, hy0, zero_pow two_ne_zero, add_zero, sub_zero]
      exact hc_le
    | succ n ih =>
      rw [hy_succ (n + 1), hy_succ n]
      have hdiff : c + (y (n + 1)) ^ 2 - (c + (y n) ^ 2) =
          (y (n + 1) - y n) * (y (n + 1) + y n) := by ring
      rw [hdiff, map_mul]
      have hsum : Valued.v (y (n + 1) + y n) ≤ WithZero.exp (-1) :=
        le_trans (Valued.v.map_add_le (hy_bound (n + 1)) (hy_bound n)) hc_le
      calc Valued.v (y (n + 1) - y n) * Valued.v (y (n + 1) + y n)
          ≤ WithZero.exp (-((n + 1 : ℕ) : ℤ)) * WithZero.exp (-1) :=
            mul_le_mul ih hsum zero_le zero_le
        _ = WithZero.exp (-((n + 2 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1
  have hy_diff (m k : ℕ) : Valued.v (y (m + k) - y m) ≤ WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : y (m + (k + 1)) - y m = (y (m + k + 1) - y (m + k)) + (y (m + k) - y m) := by
        ring_nf
      rw [hsplit]
      exact Valued.v.map_add_le
        (le_trans (hy_step (m + k)) (WithZero.exp_le_exp.mpr (by omega))) ih
  have hcauchy : CauchySeq y := by
    rw [Filter.HasBasis.cauchySeq_iff (u := y) (Valued.hasBasis_uniformity E (WithZero (Multiplicative ℤ)))]
    intro γ _
    let eγ : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hγ_ne : eγ ≠ 0 := by dsimp only [eγ]; rw [map_ne_zero]; exact Units.ne_zero γ
    obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hγ_ne
    let N : ℕ := (-Multiplicative.toAdd ea).toNat + 1
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    show Valued.v.restrict (y n - y m) < γ.1
    rw [← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.lt_iff_lt,
      show MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict (y n - y m)) =
        Valued.v (y n - y m) by simp]
    have hle : Valued.v (y n - y m) ≤ WithZero.exp (-((N + 1 : ℕ) : ℤ)) := by
      rcases le_total m n with hmn | hnm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        exact le_trans (hy_diff m k) (WithZero.exp_le_exp.mpr (by omega))
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
        rw [← Valuation.map_neg Valued.v, neg_sub]
        exact le_trans (hy_diff n k) (WithZero.exp_le_exp.mpr (by omega))
    refine lt_of_le_of_lt hle ?_
    change WithZero.exp (-((N + 1 : ℕ) : ℤ)) < eγ
    rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
      WithZero.exp_lt_exp]
    dsimp only [N]; omega
  obtain ⟨y_lim, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨y_lim, ?_, ?_⟩
  · by_contra hgt
    rw [not_le] at hgt
    have hy_ne : y_lim ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hgt; exact absurd hgt (not_lt_of_ge zero_le)
    have hnhds : {w : E | Valued.v (y_lim⁻¹ * w - 1) < 1} ∈ nhds y_lim := by
      have h0 : {t : E | Valued.v t < 1} ∈ nhds (0 : E) :=
        (Valued.mem_nhds (x := (0 : E))).mpr ⟨1, fun x hx ↦ by simpa using hx⟩
      have hcont : Filter.Tendsto (fun w : E ↦ y_lim⁻¹ * w - 1) (nhds y_lim) (nhds 0) := by
        have heq : y_lim⁻¹ * y_lim - 1 = 0 := by rw [inv_mul_cancel₀ hy_ne, sub_self]
        rw [← heq]
        exact ((continuous_const.mul continuous_id).sub continuous_const).continuousAt
      exact hcont h0
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hy_lim hnhds)
    have h1 : Valued.v (y_lim⁻¹ * y n) = 1 := by
      have hsub : Valued.v (y_lim⁻¹ * y n - 1) < 1 := hn n le_rfl
      refine le_antisymm ?_ ?_
      · rw [show y_lim⁻¹ * y n = 1 + (y_lim⁻¹ * y n - 1) by ring]
        exact Valued.v.map_add_le (by simp) hsub.le
      · by_contra hlt; rw [not_le] at hlt
        have hlt1 : (1 : WithZero (Multiplicative ℤ)) < 1 := by
          calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (1 : E) := by simp
            _ = Valued.v (y_lim⁻¹ * y n - (y_lim⁻¹ * y n - 1)) := by congr 1; ring
            _ ≤ max (Valued.v (y_lim⁻¹ * y n)) (Valued.v (y_lim⁻¹ * y n - 1)) :=
              Valued.v.map_sub_le (le_max_left _ _) (le_max_right _ _)
            _ < 1 := max_lt hlt hsub
        exact lt_irrefl 1 hlt1
    have hvy : Valued.v (y n) = Valued.v y_lim := by
      rw [map_mul, map_inv₀] at h1
      calc Valued.v (y n) = Valued.v y_lim * ((Valued.v y_lim)⁻¹ * Valued.v (y n)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr hy_ne), one_mul]
        _ = Valued.v y_lim * 1 := by rw [h1]
        _ = Valued.v y_lim := mul_one _
    exact absurd (hvy ▸ hy_bound n) (not_le.mpr hgt)
  · have h_shift : Filter.Tendsto (fun n ↦ y (n + 1)) Filter.atTop (nhds y_lim) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr hy_lim
    have h_rhs : Filter.Tendsto (fun n ↦ c + (y n) ^ 2) Filter.atTop (nhds (c + y_lim ^ 2)) :=
      tendsto_const_nhds.add (hy_lim.pow 2)
    have heq : y_lim = c + y_lim ^ 2 := tendsto_nhds_unique h_shift h_rhs
    linear_combination -heq

@[ext]
structure EllAlg {E : Type*} (t n : E) where
  re : E
  im : E

instance {E : Type*} [CommRing E] (t n : E) : Zero (EllAlg t n) := ⟨⟨0, 0⟩⟩
instance {E : Type*} [CommRing E] (t n : E) : One (EllAlg t n) := ⟨⟨1, 0⟩⟩
instance {E : Type*} [Add E] (t n : E) : Add (EllAlg t n) :=
  ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance {E : Type*} [Neg E] (t n : E) : Neg (EllAlg t n) :=
  ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance {E : Type*} [Sub E] (t n : E) : Sub (EllAlg t n) :=
  ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance {E : Type*} [CommRing E] (t n : E) : Mul (EllAlg t n) :=
  ⟨fun x y ↦ ⟨x.re * y.re - n * x.im * y.im, x.re * y.im + x.im * y.re + t * x.im * y.im⟩⟩

@[simp] lemma ell_zero_re {E : Type*} [CommRing E] (t n : E) : (0 : EllAlg t n).re = 0 := rfl
@[simp] lemma ell_zero_im {E : Type*} [CommRing E] (t n : E) : (0 : EllAlg t n).im = 0 := rfl
@[simp] lemma ell_one_re {E : Type*} [CommRing E] (t n : E) : (1 : EllAlg t n).re = 1 := rfl
@[simp] lemma ell_one_im {E : Type*} [CommRing E] (t n : E) : (1 : EllAlg t n).im = 0 := rfl
@[simp] lemma ell_add_re {E : Type*} [Add E] {t n : E} (x y : EllAlg t n) :
    (x + y).re = x.re + y.re := rfl
@[simp] lemma ell_add_im {E : Type*} [Add E] {t n : E} (x y : EllAlg t n) :
    (x + y).im = x.im + y.im := rfl
@[simp] lemma ell_neg_re {E : Type*} [Neg E] {t n : E} (x : EllAlg t n) :
    (-x).re = -x.re := rfl
@[simp] lemma ell_neg_im {E : Type*} [Neg E] {t n : E} (x : EllAlg t n) :
    (-x).im = -x.im := rfl
@[simp] lemma ell_sub_re {E : Type*} [Sub E] {t n : E} (x y : EllAlg t n) :
    (x - y).re = x.re - y.re := rfl
@[simp] lemma ell_sub_im {E : Type*} [Sub E] {t n : E} (x y : EllAlg t n) :
    (x - y).im = x.im - y.im := rfl
@[simp] lemma ell_mul_re {E : Type*} [CommRing E] {t n : E} (x y : EllAlg t n) :
    (x * y).re = x.re * y.re - n * x.im * y.im := rfl
@[simp] lemma ell_mul_im {E : Type*} [CommRing E] {t n : E} (x y : EllAlg t n) :
    (x * y).im = x.re * y.im + x.im * y.re + t * x.im * y.im := rfl

instance {E : Type*} [CommRing E] (t n : E) : CommRing (EllAlg t n) where
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

def ellCoe {E : Type*} [CommRing E] (t n : E) (a : E) : EllAlg t n := ⟨a, 0⟩

@[simp] lemma ellCoe_re {E : Type*} [CommRing E] (t n a : E) : (ellCoe t n a).re = a := rfl
@[simp] lemma ellCoe_im {E : Type*} [CommRing E] (t n a : E) : (ellCoe t n a).im = 0 := rfl

def ellConj {E : Type*} [CommRing E] {t n : E} (x : EllAlg t n) : EllAlg t n :=
  ⟨x.re + t * x.im, -x.im⟩

def ellTr {E : Type*} [CommRing E] {t n : E} (x : EllAlg t n) : E :=
  2 * x.re + t * x.im

def ellNm {E : Type*} [CommRing E] {t n : E} (x : EllAlg t n) : E :=
  x.re ^ 2 + t * x.re * x.im + n * x.im ^ 2

lemma ellCoe_add {E : Type*} [CommRing E] (t n a b : E) :
    ellCoe t n (a + b) = ellCoe t n a + ellCoe t n b := by
  ext <;> simp

lemma ellCoe_mul {E : Type*} [CommRing E] (t n a b : E) :
    ellCoe t n (a * b) = ellCoe t n a * ellCoe t n b := by
  ext <;> simp

lemma ellNm_coe {E : Type*} [CommRing E] (t n a : E) :
    ellNm (ellCoe t n a) = a ^ 2 := by
  simp [ellNm]

lemma ellNm_mul {E : Type*} [CommRing E] {t n : E} (x y : EllAlg t n) :
    ellNm (x * y) = ellNm x * ellNm y := by
  simp only [ellNm, ell_mul_re, ell_mul_im]; ring

lemma ellNm_conj {E : Type*} [CommRing E] {t n : E} (x : EllAlg t n) :
    ellNm (ellConj x) = ellNm x := by
  simp only [ellNm, ellConj]; ring

lemma ellNm_add {E : Type*} [CommRing E] {t n : E} (x y : EllAlg t n) :
    ellNm (x + y) = ellNm x + ellNm y + ellTr (x * ellConj y) := by
  simp only [ellNm, ellTr, ellConj, ell_add_re, ell_add_im, ell_mul_re, ell_mul_im]; ring

lemma ellNm_neg {E : Type*} [CommRing E] {t n : E} (x : EllAlg t n) :
    ellNm (-x) = ellNm x := by
  simp only [ellNm, ell_neg_re, ell_neg_im]; ring

lemma ellNm_ne_zero {E : Type*} [Field E] {t n : E}
    (hirred : ¬ ∃ α : E, α ^ 2 - t * α + n = 0) {x : EllAlg t n} (hx : x ≠ 0) :
    ellNm x ≠ 0 := by
  intro h0
  by_cases him : x.im = 0
  · have hre : x.re = 0 := by
      have h1 : x.re ^ 2 = 0 := by simpa [ellNm, him] using h0
      exact sq_eq_zero_iff.mp h1
    exact hx (EllAlg.ext hre him)
  · apply hirred
    refine ⟨-x.re / x.im, ?_⟩
    have h1 : (-x.re / x.im) ^ 2 - t * (-x.re / x.im) + n = ellNm x / x.im ^ 2 := by
      simp only [ellNm]; field_simp [him]; ring
    rw [h1, h0, zero_div]

lemma ellInv_exists {E : Type*} [Field E] {t n : E}
    (hirred : ¬ ∃ α : E, α ^ 2 - t * α + n = 0) {x : EllAlg t n} (hx : x ≠ 0) :
    ∃ y : EllAlg t n, y * x = 1 ∧ ellNm y = (ellNm x)⁻¹ := by
  have hnm := ellNm_ne_zero hirred hx
  simp only [ellNm] at hnm
  let y : EllAlg t n := ellCoe t n (ellNm x)⁻¹ * ellConj x
  have hy_re : y.re = (ellNm x)⁻¹ * (x.re + t * x.im) := by
    simp [y, ell_mul_re, ellCoe_re, ellCoe_im, ellConj]
  have hy_im : y.im = (ellNm x)⁻¹ * (-x.im) := by
    simp [y, ell_mul_im, ellCoe_re, ellCoe_im, ellConj]
  refine ⟨y, ?_, ?_⟩
  · ext
    · change y.re * x.re - n * y.im * x.im = 1
      rw [hy_re, hy_im]
      calc (ellNm x)⁻¹ * (x.re + t * x.im) * x.re - n * ((ellNm x)⁻¹ * (-x.im)) * x.im
          = (ellNm x)⁻¹ * (x.re ^ 2 + t * x.re * x.im + n * x.im ^ 2) := by ring
        _ = (ellNm x)⁻¹ * ellNm x := rfl
        _ = 1 := inv_mul_cancel₀ hnm
    · rw [ell_mul_im, ell_one_im, hy_re, hy_im]; ring
  · dsimp only [y]
    rw [ellNm_mul, ellNm_coe, ellNm_conj]
    simp only [ellNm]
    field_simp [hnm]

lemma v_natCast_le_one {K : Type} [Field K] [NumberField K] (v : New.FinPlace K) (k : ℕ) :
    Valued.v (k : New.LocField v) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Valued.v.map_add_le ih (by simp)

lemma v_ellTr_sq_le_v_ellNm {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {t n : New.LocField v} (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - t * α + n = 0)
    (x : EllAlg t n) :
    Valued.v (ellTr x) ^ 2 ≤ Valued.v (ellNm x) := by
  by_cases him : x.im = 0
  · simp only [ellTr, ellNm, him, mul_zero, add_zero, zero_pow two_ne_zero, map_mul]
    rw [mul_pow]
    have h2 : Valued.v (2 : New.LocField v) ≤ 1 := v_natCast_le_one v 2
    calc Valued.v (2 : New.LocField v) ^ 2 * Valued.v x.re ^ 2
        ≤ 1 ^ 2 * Valued.v x.re ^ 2 :=
          mul_le_mul_of_nonneg_right (by rw [sq, sq]; exact mul_le_mul h2 h2 zero_le zero_le) zero_le
      _ = Valued.v x.re ^ 2 := one_mul _
      _ = Valued.v (x.re ^ 2) := (map_pow Valued.v x.re 2).symm
  · by_cases htr : ellTr x = 0
    · simp [htr]
    · by_contra hlt
      rw [not_le] at hlt
      have htr_v : Valued.v (ellTr x) ≠ 0 := Valued.v.ne_zero_iff.mpr htr
      have htr_sq_ne : Valued.v (ellTr x) ^ 2 ≠ 0 := pow_ne_zero 2 htr_v
      have htr_sq_pos : 0 < Valued.v (ellTr x) ^ 2 := lt_of_le_of_ne zero_le htr_sq_ne.symm
      have hc : Valued.v (ellNm x / (ellTr x) ^ 2) < 1 := by
        rw [map_div₀, map_pow, div_eq_mul_inv]
        calc Valued.v (ellNm x) * (Valued.v (ellTr x) ^ 2)⁻¹
            < Valued.v (ellTr x) ^ 2 * (Valued.v (ellTr x) ^ 2)⁻¹ :=
              mul_lt_mul_of_pos_right hlt (inv_pos.mpr htr_sq_pos)
          _ = 1 := mul_inv_cancel₀ htr_sq_ne
      obtain ⟨y, _, hy⟩ := hensel_quad_root v hc
      apply hirred
      let r := ellTr x * y
      have hr : r ^ 2 - ellTr x * r + ellNm x = 0 := by
        have hmul : r ^ 2 - ellTr x * r + ellNm x = (ellTr x) ^ 2 * (y ^ 2 - y + ellNm x / (ellTr x) ^ 2) := by
          dsimp only [r]; field_simp [htr]
        rw [hmul, hy, mul_zero]
      refine ⟨(r - x.re) / x.im, ?_⟩
      have hid : ((r - x.re) / x.im) ^ 2 - t * ((r - x.re) / x.im) + n =
          (r ^ 2 - ellTr x * r + ellNm x) / x.im ^ 2 := by
        simp only [ellTr, ellNm]; field_simp [him]; ring
      rw [hid, hr, zero_div]

lemma v_ellNm_add_le {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {t n : New.LocField v} (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - t * α + n = 0)
    (x y : EllAlg t n) :
    Valued.v (ellNm (x + y)) ≤ max (Valued.v (ellNm x)) (Valued.v (ellNm y)) := by
  rw [ellNm_add]
  refine Valued.v.map_add_le (Valued.v.map_add_le (le_max_left _ _) (le_max_right _ _)) ?_
  refine le_of_sq_le_withZero ?_
  calc Valued.v (ellTr (x * ellConj y)) ^ 2
      ≤ Valued.v (ellNm (x * ellConj y)) := v_ellTr_sq_le_v_ellNm v hirred _
    _ = Valued.v (ellNm x) * Valued.v (ellNm y) := by rw [ellNm_mul, ellNm_conj, map_mul]
    _ ≤ max (Valued.v (ellNm x)) (Valued.v (ellNm y)) ^ 2 := by
        rw [sq]
        exact mul_le_mul (le_max_left _ _) (le_max_right _ _) zero_le zero_le

lemma v_ellNm_add_eq_of_ne {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {t n : New.LocField v} (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - t * α + n = 0)
    {x y : EllAlg t n} (hne : Valued.v (ellNm x) ≠ Valued.v (ellNm y)) :
    Valued.v (ellNm (x + y)) = max (Valued.v (ellNm x)) (Valued.v (ellNm y)) := by
  refine le_antisymm (v_ellNm_add_le v hirred x y) ?_
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · rw [max_eq_right hxy.le]
    by_contra hlt
    rw [not_le] at hlt
    have heq : (x + y) + (-x) = y := by ring
    have hle := v_ellNm_add_le v hirred (x + y) (-x)
    rw [heq, ellNm_neg] at hle
    exact absurd hle (not_le.mpr (max_lt hlt hxy))
  · rw [max_eq_left hyx.le]
    by_contra hlt
    rw [not_le] at hlt
    have heq : (x + y) + (-y) = x := by ring
    have hle := v_ellNm_add_le v hirred (x + y) (-y)
    rw [heq, ellNm_neg] at hle
    exact absurd hle (not_le.mpr (max_lt hlt hyx))

def ellCompanion {E : Type*} [CommRing E] (t n : E) : Matrix (Fin 2) (Fin 2) E :=
  !![0, -n; 1, t]

def ellToMat {E : Type*} [CommRing E] (t n : E) (x : EllAlg t n) : Matrix (Fin 2) (Fin 2) E :=
  !![x.re, -n * x.im; x.im, x.re + t * x.im]

lemma ellToMat_mul {E : Type*} [CommRing E] {t n : E} (x y : EllAlg t n) :
    ellToMat t n (x * y) = ellToMat t n x * ellToMat t n y := by
  refine Matrix.ext fun i j ↦ ?_
  have h00 : (x * y).re = x.re * y.re + (-n * x.im) * y.im := by simp; ring
  have h01 : -n * (x * y).im = x.re * (-n * y.im) + (-n * x.im) * (y.re + t * y.im) := by
    simp; ring
  have h10 : (x * y).im = x.im * y.re + (x.re + t * x.im) * y.im := by simp; ring
  have h11 : (x * y).re + t * (x * y).im =
      x.im * (-n * y.im) + (x.re + t * x.im) * (y.re + t * y.im) := by
    simp; ring
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simpa [ellToMat, Matrix.mul_apply, Fin.sum_univ_two] using h00
  · obtain rfl := Fin.eq_zero j'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simpa [ellToMat, Matrix.mul_apply, Fin.sum_univ_two] using h01
  · obtain rfl := Fin.eq_zero i'; rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simpa [ellToMat, Matrix.mul_apply, Fin.sum_univ_two] using h10
  · obtain rfl := Fin.eq_zero i'; obtain rfl := Fin.eq_zero j'
    rw [show (Fin.succ 0 : Fin 2) = 1 from rfl]
    simpa [ellToMat, Matrix.mul_apply, Fin.sum_univ_two] using h11

lemma ellToMat_det {E : Type*} [CommRing E] {t n : E} (x : EllAlg t n) :
    (ellToMat t n x).det = ellNm x := by
  simp [ellToMat, ellNm, Matrix.det_fin_two]; ring

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
