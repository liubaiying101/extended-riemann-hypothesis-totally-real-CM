module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP08
public import Lib.HilbertGalois.Quaternion.LocalGlobalMembership
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivAlgLocalOrder

omit [IsTotallyReal F] in
lemma quat_inv_mul (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) {q : D.atFinPlace v₀} (hq : q ≠ 0) :
    quatInv q * q = 1 := by
  have hn : quatNrd q ≠ 0 := quatNrd_ne_zero_of_ne_zero D v₀ hram hq
  dsimp [quatInv]
  have hsq : star q * q = ⟨quatNrd q, 0, 0, 0⟩ :=
    QuaternionAlgebra.ext (by simp [quatNrd]) (by simp; ring) (by simp; ring) (by simp; ring)
  calc (quatNrd q)⁻¹ • star q * q
      = (quatNrd q)⁻¹ • (star q * q) := Algebra.smul_mul_assoc _ _ _
    _ = (quatNrd q)⁻¹ • ⟨quatNrd q, 0, 0, 0⟩ := congrArg ((quatNrd q)⁻¹ • ·) hsq
    _ = 1 := QuaternionAlgebra.ext (by simp [inv_mul_cancel₀ hn]) (by simp) (by simp) (by simp)

omit [IsTotallyReal F] in
lemma quatTrd_star {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) :
    quatTrd (star x) = quatTrd x := by
  simp [quatTrd]

omit [IsTotallyReal F] in
lemma quatNrd_star {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) :
    quatNrd (star x) = quatNrd x := by
  simp [quatNrd]

omit [IsTotallyReal F] in
lemma quatTrd_mul_comm {R : Type*} [CommRing R] {a b : R} (x y : ℍ[R, a, b]) :
    quatTrd (x * y) = quatTrd (y * x) := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩; rcases y with ⟨y₀, y₁, y₂, y₃⟩
  simp [quatTrd]; ring

omit [IsTotallyReal F] in
lemma quat_charpoly_eval {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) :
    x ^ 2 - algebraMap R ℍ[R, a, b] (quatTrd x) * x +
      algebraMap R ℍ[R, a, b] (quatNrd x) = 0 := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  rw [coe_quat_eq, coe_quat_eq]
  apply QuaternionAlgebra.ext <;> simp [sq, quatTrd, quatNrd] <;> ring

omit [IsTotallyReal F] in
lemma quatNrd_add {R : Type*} [CommRing R] {a b : R} (x y : ℍ[R, a, b]) :
    quatNrd (x + y) = quatNrd x + quatNrd y + quatTrd (x * star y) := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩; rcases y with ⟨y₀, y₁, y₂, y₃⟩
  simp [quatNrd, quatTrd]; ring

omit [IsTotallyReal F] in
lemma quatNrd_sub_algebraMap {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) (c : R) :
    quatNrd (x - algebraMap R ℍ[R, a, b] c) = c ^ 2 - quatTrd x * c + quatNrd x := by
  rcases x with ⟨x₀, x₁, x₂, x₃⟩
  simp [quatNrd, quatTrd]; ring

omit [IsTotallyReal F] in
lemma quatTrd_algebraMap {R : Type*} [CommRing R] {a b : R} (c : R) :
    quatTrd (algebraMap R ℍ[R, a, b] c) = 2 * c := by
  simp [quatTrd]

omit [IsTotallyReal F] in
lemma quatNrd_algebraMap {R : Type*} [CommRing R] {a b : R} (c : R) :
    quatNrd (algebraMap R ℍ[R, a, b] c) = c ^ 2 := by
  simp [quatNrd, sq]

omit [IsTotallyReal F] in
lemma v_two_le_one (v₀ : New.FinPlace F) : Valued.v (2 : New.LocField v₀) ≤ 1 :=
  New.mem_LocInt.mp (2 : New.LocInt v₀).property

omit [IsTotallyReal F] in
lemma hensel_quad_monic (v₀ : New.FinPlace F) {t n : New.LocField v₀}
    (ht : 1 ≤ Valued.v t) (hn : Valued.v n < Valued.v t ^ 2) :
    ∃ x : New.LocField v₀, x ^ 2 - t * x + n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨0, by simp⟩
  have ht_ne : t ≠ 0 := Valued.v.zero_iff.not.mp (lt_of_lt_of_le zero_lt_one ht).ne'
  let r := Valued.v n / Valued.v t ^ 2
  have hvn_pos : 0 < Valued.v n := pos_iff_ne_zero.mpr (Valued.v.ne_zero_iff.mpr hn0)
  have hvt_pos : 0 < Valued.v t := lt_of_lt_of_le zero_lt_one ht
  have hvt2_pos : 0 < Valued.v t ^ 2 := pow_pos hvt_pos 2
  have hr_pos : 0 < r := pos_iff_ne_zero.mpr (div_ne_zero hvn_pos.ne' hvt2_pos.ne')
  have hr_lt : r < 1 := by
    dsimp [r]; rw [div_eq_mul_inv]
    calc Valued.v n * (Valued.v t ^ 2)⁻¹
        < Valued.v t ^ 2 * (Valued.v t ^ 2)⁻¹ := mul_lt_mul_of_pos_right hn (inv_pos.mpr hvt2_pos)
      _ = 1 := mul_inv_cancel₀ hvt2_pos.ne'
  let x : ℕ → New.LocField v₀ := Nat.rec 0 fun _ y ↦ (y ^ 2 + n) / t
  have hx_bound : ∀ k : ℕ, Valued.v (x k) ≤ Valued.v n / Valued.v t := by
    intro k
    induction k with
    | zero => simp [x]
    | succ k ih =>
      have hsq : Valued.v (x k ^ 2) < Valued.v n := by
        rw [map_pow]
        have heq_r : (Valued.v n / Valued.v t) ^ 2 = r * Valued.v n := by
          dsimp [r]; rw [div_eq_mul_inv, div_eq_mul_inv, sq, sq, mul_inv]
          ac_rfl
        calc Valued.v (x k) ^ 2 ≤ (Valued.v n / Valued.v t) ^ 2 := pow_le_pow_left₀ zero_le ih 2
          _ = r * Valued.v n := heq_r
          _ < 1 * Valued.v n := mul_lt_mul_of_pos_right hr_lt hvn_pos
          _ = Valued.v n := one_mul _
      change Valued.v ((x k ^ 2 + n) / t) ≤ Valued.v n / Valued.v t
      rw [map_div₀, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((Valuation.map_add _ _ _).trans (max_le hsq.le le_rfl)) zero_le
  have hstep : ∀ k : ℕ, Valued.v (x (k + 1) - x k) ≤ r ^ k * (Valued.v n / Valued.v t) := by
    intro k
    induction k with
    | zero => simp [x, map_div₀]
    | succ k ih =>
      have hdiff : x (k + 2) - x (k + 1) = (x (k + 1) - x k) * (x (k + 1) + x k) / t := by
        change (x (k + 1) ^ 2 + n) / t - (x k ^ 2 + n) / t = _
        field_simp [ht_ne]; ring
      rw [hdiff, map_div₀, map_mul]
      have hsum : Valued.v (x (k + 1) + x k) ≤ Valued.v n / Valued.v t :=
        (Valuation.map_add _ _ _).trans (max_le (hx_bound (k + 1)) (hx_bound k))
      have heq_r : (Valued.v n / Valued.v t) * (Valued.v n / Valued.v t) / Valued.v t =
          r * (Valued.v n / Valued.v t) := by
        dsimp [r]; simp only [div_eq_mul_inv, sq, mul_inv]; ac_rfl
      calc Valued.v (x (k + 1) - x k) * Valued.v (x (k + 1) + x k) / Valued.v t
          ≤ (r ^ k * (Valued.v n / Valued.v t)) * (Valued.v n / Valued.v t) / Valued.v t := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (mul_le_mul' ih hsum) zero_le
        _ = r ^ k * ((Valued.v n / Valued.v t) * (Valued.v n / Valued.v t) / Valued.v t) := by
            simp only [div_eq_mul_inv, mul_assoc]
        _ = r ^ k * (r * (Valued.v n / Valued.v t)) := by rw [heq_r]
        _ = r ^ (k + 1) * (Valued.v n / Valued.v t) := by rw [pow_succ, mul_assoc]
  have htail (N k : ℕ) : Valued.v (x (N + k) - x N) ≤ r ^ N * (Valued.v n / Valued.v t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega,
        ← sub_add_sub_cancel (x (N + k + 1)) (x (N + k)) (x N)]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      refine (hstep (N + k)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right_of_le_one' hr_lt.le (by omega)) zero_le
  have hr_tend (γ : (Valued.v (R := New.LocField v₀)).ValueGroup₀ˣ) :
      ∃ N : ℕ, r ^ N * (Valued.v n / Valued.v t) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
    have hnt_le : Valued.v n / Valued.v t ≤ Valued.v n := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_right zero_le (inv_le_one_of_one_le₀ ht)
    obtain ⟨kn, hkn⟩ := WithZero.ne_zero_iff_exists.mp hvn_pos.ne'
    obtain ⟨kr, hkr⟩ := WithZero.ne_zero_iff_exists.mp hr_pos.ne'
    obtain ⟨km, hkm⟩ := WithZero.ne_zero_iff_exists.mp
      (by simp : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0)
    have hkr_add : Multiplicative.toAdd kr ≤ -1 :=
      Int.le_sub_one_of_lt (WithZero.coe_lt_coe.mp (hkr ▸ hr_lt : (kr : WithZero (Multiplicative ℤ)) < 1))
    refine ⟨(Multiplicative.toAdd km).natAbs + (Multiplicative.toAdd kn).natAbs + 1, ?_⟩
    calc r ^ ((Multiplicative.toAdd km).natAbs + (Multiplicative.toAdd kn).natAbs + 1) *
          (Valued.v n / Valued.v t)
        ≤ r ^ ((Multiplicative.toAdd km).natAbs + (Multiplicative.toAdd kn).natAbs + 1) * Valued.v n :=
          mul_le_mul_of_nonneg_left hnt_le zero_le
      _ < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
          rw [← hkm, ← hkr, ← hkn, ← WithZero.coe_pow, ← WithZero.coe_mul, WithZero.coe_lt_coe]
          change Multiplicative.toAdd (kr ^ ((Multiplicative.toAdd km).natAbs +
            (Multiplicative.toAdd kn).natAbs + 1) * kn) < Multiplicative.toAdd km
          rw [toAdd_mul, toAdd_pow, nsmul_eq_mul]
          have h1 : -((Multiplicative.toAdd km).natAbs : ℤ) ≤ Multiplicative.toAdd km := by
            have := neg_abs_le (Multiplicative.toAdd km); rwa [Int.abs_eq_natAbs] at this
          have h2 : Multiplicative.toAdd kn ≤ ((Multiplicative.toAdd kn).natAbs : ℤ) := Int.le_natAbs
          have h3 : (((Multiplicative.toAdd km).natAbs + (Multiplicative.toAdd kn).natAbs + 1 : ℕ) : ℤ) *
              Multiplicative.toAdd kr ≤
              -(((Multiplicative.toAdd km).natAbs + (Multiplicative.toAdd kn).natAbs + 1 : ℕ) : ℤ) := by
            nlinarith
          have h1' : -((Multiplicative.toAdd km).natAbs : ℤ) ≤ Multiplicative.toAdd km := h1
          have h2' : Multiplicative.toAdd kn ≤ ((Multiplicative.toAdd kn).natAbs : ℤ) := h2
          omega
  have hcauchy : CauchySeq x := by
    rw [cauchySeq_iff]
    intro s hs
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_uniformity (New.LocField v₀) _).mem_iff.mp hs
    obtain ⟨N, hN⟩ := hr_tend γ
    refine ⟨N, fun m hm a ha ↦ hγ ?_⟩
    change Valued.v.restrict (x a - x m) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding, ← sub_add_sub_cancel (x a) (x N) (x m)]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha; exact (htail N k).trans_lt hN
    · rw [Valuation.map_sub_swap]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact (htail N k).trans_lt hN
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hstep_lim : Filter.Tendsto (fun k ↦ (x k ^ 2 + n) / t) Filter.atTop (nhds ((L ^ 2 + n) / t)) :=
    (((hL.pow 2).add tendsto_const_nhds).div_const t)
  have hL_shift : Filter.Tendsto (fun k ↦ x (k + 1)) Filter.atTop (nhds L) :=
    hL.comp (Filter.tendsto_add_atTop_nat 1)
  have hL_eq : L = (L ^ 2 + n) / t := tendsto_nhds_unique hL_shift hstep_lim
  refine ⟨L, ?_⟩
  have hLt : L * t = L ^ 2 + n := by
    calc L * t = ((L ^ 2 + n) / t) * t := by rw [← hL_eq]
      _ = L ^ 2 + n := div_mul_cancel₀ _ ht_ne
  linear_combination -hLt

omit [IsTotallyReal F] in
lemma v_quatTrd_le_of_v_quatNrd_le (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) {q : D.atFinPlace v₀} (hq : Valued.v (quatNrd q) ≤ 1) :
    Valued.v (quatTrd q) ≤ 1 := by
  by_contra! hgt
  have hn : Valued.v (quatNrd q) < Valued.v (quatTrd q) ^ 2 := by
    calc Valued.v (quatNrd q) ≤ 1 := hq
      _ < Valued.v (quatTrd q) := hgt
      _ = Valued.v (quatTrd q) * 1 := (mul_one _).symm
      _ ≤ Valued.v (quatTrd q) * Valued.v (quatTrd q) :=
          mul_le_mul_of_nonneg_left hgt.le zero_le
      _ = Valued.v (quatTrd q) ^ 2 := (sq _).symm
  obtain ⟨x, hx⟩ := hensel_quad_monic v₀ hgt.le hn
  by_cases hqx : q = algebraMap (New.LocField v₀) (D.atFinPlace v₀) x
  · subst hqx
    rw [quatNrd_algebraMap, map_pow] at hq
    have hx1 : Valued.v x ≤ 1 := by
      by_contra! hxgt
      have h1 : 1 < Valued.v x ^ 2 := by
        calc 1 < Valued.v x := hxgt
          _ ≤ Valued.v x * Valued.v x := le_mul_of_one_le_right zero_le hxgt.le
          _ = Valued.v x ^ 2 := (sq _).symm
      exact not_lt_of_ge hq h1
    rw [quatTrd_algebraMap, map_mul] at hgt
    have h2 : Valued.v (2 : New.LocField v₀) * Valued.v x ≤ 1 :=
      (mul_le_mul' (v_two_le_one v₀) hx1).trans (by norm_num)
    exact not_lt_of_ge h2 hgt
  · have hne : q - algebraMap (New.LocField v₀) (D.atFinPlace v₀) x ≠ 0 := sub_ne_zero.mpr hqx
    have hn0 : quatNrd (q - algebraMap (New.LocField v₀) (D.atFinPlace v₀) x) = 0 := by
      rw [quatNrd_sub_algebraMap]; linear_combination hx
    exact quatNrd_ne_zero_of_ne_zero D v₀ hram hne hn0

omit [IsTotallyReal F] in
lemma v_quatTrd_lt_of_v_quatNrd_lt (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) {q : D.atFinPlace v₀} (hq : Valued.v (quatNrd q) < 1) :
    Valued.v (quatTrd q) < 1 := by
  by_contra! hge
  have hn : Valued.v (quatNrd q) < Valued.v (quatTrd q) ^ 2 :=
    lt_of_lt_of_le hq (one_le_pow₀ hge)
  obtain ⟨x, hx⟩ := hensel_quad_monic v₀ hge hn
  by_cases hqx : q = algebraMap (New.LocField v₀) (D.atFinPlace v₀) x
  · subst hqx
    rw [quatNrd_algebraMap, map_pow] at hq
    have hx1 : Valued.v x < 1 := by
      by_contra! hxge
      exact not_le_of_gt hq (one_le_pow₀ hxge)
    rw [quatTrd_algebraMap, map_mul] at hge
    have h2 : Valued.v (2 : New.LocField v₀) * Valued.v x < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (v_two_le_one v₀) zero_le) (by simpa using hx1)
    exact not_lt_of_ge hge h2
  · have hne : q - algebraMap (New.LocField v₀) (D.atFinPlace v₀) x ≠ 0 := sub_ne_zero.mpr hqx
    have hn0 : quatNrd (q - algebraMap (New.LocField v₀) (D.atFinPlace v₀) x) = 0 := by
      rw [quatNrd_sub_algebraMap]; linear_combination hx
    exact quatNrd_ne_zero_of_ne_zero D v₀ hram hne hn0

def maxLocalOrder (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) :
    Subring (D.atFinPlace v₀) where
  carrier := {x | Valued.v (quatNrd x) ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    change Valued.v (quatNrd (x + y)) ≤ 1
    rw [quatNrd_add]
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le hx hy)) ?_)
    refine v_quatTrd_le_of_v_quatNrd_le D v₀ hram ?_
    rw [map_mul, quatNrd_star, map_mul]
    exact mul_le_one' hx hy
  neg_mem' {x} hx := by
    change Valued.v (quatNrd (-x)) ≤ 1
    simpa [quatNrd] using hx
  mul_mem' {x y} hx hy := by
    change Valued.v (quatNrd (x * y)) ≤ 1
    rw [map_mul, map_mul]
    exact mul_le_one' hx hy

omit [IsTotallyReal F] in
lemma maxLocalOrder_open (D : QuatAlg F) (v₀ : New.FinPlace F) (hram : ¬ D.IsSplitAtFinPlace v₀) :
    ∃ N : ℕ, ∀ u : D.atFinPlace v₀,
      (∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp (-(N : ℤ))) →
      u ∈ maxLocalOrder D v₀ hram := by
  let a := algebraMap F (New.LocField v₀) D.a
  let b := algebraMap F (New.LocField v₀) D.b
  obtain ⟨Na, hNa⟩ := exists_nat_v_le_exp v₀ a
  obtain ⟨Nb, hNb⟩ := exists_nat_v_le_exp v₀ b
  refine ⟨Na + Nb, fun u hu ↦ ?_⟩
  change Valued.v (quatNrd u) ≤ 1
  rcases u with ⟨u₀, u₁, u₂, u₃⟩
  have h0 : Valued.v u₀ ≤ WithZero.exp (-((Na + Nb : ℕ) : ℤ)) := hu 0
  have h1 : Valued.v u₁ ≤ WithZero.exp (-((Na + Nb : ℕ) : ℤ)) := hu 1
  have h2 : Valued.v u₂ ≤ WithZero.exp (-((Na + Nb : ℕ) : ℤ)) := hu 2
  have h3 : Valued.v u₃ ≤ WithZero.exp (-((Na + Nb : ℕ) : ℤ)) := hu 3
  have hnrd : quatNrd (⟨u₀, u₁, u₂, u₃⟩ : D.atFinPlace v₀) =
      u₀ ^ 2 - a * u₁ ^ 2 - b * u₂ ^ 2 + a * b * u₃ ^ 2 := by
    simp [quatNrd, a, b]; ring
  rw [hnrd]
  have ht0 : Valued.v (u₀ ^ 2) ≤ 1 := by
    rw [map_pow]
    exact pow_le_one₀ zero_le (h0.trans (WithZero.exp_le_exp.mpr (by omega)))
  have ht1 : Valued.v (a * u₁ ^ 2) ≤ 1 := by
    rw [map_mul, map_pow]
    calc Valued.v a * Valued.v u₁ ^ 2
        ≤ WithZero.exp (Na : ℤ) * (WithZero.exp (-((Na + Nb : ℕ) : ℤ))) ^ 2 :=
          mul_le_mul' hNa (pow_le_pow_left₀ zero_le h1 2)
      _ ≤ 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; simp; omega
  have ht2 : Valued.v (b * u₂ ^ 2) ≤ 1 := by
    rw [map_mul, map_pow]
    calc Valued.v b * Valued.v u₂ ^ 2
        ≤ WithZero.exp (Nb : ℤ) * (WithZero.exp (-((Na + Nb : ℕ) : ℤ))) ^ 2 :=
          mul_le_mul' hNb (pow_le_pow_left₀ zero_le h2 2)
      _ ≤ 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; simp; omega
  have ht3 : Valued.v (a * b * u₃ ^ 2) ≤ 1 := by
    rw [map_mul, map_mul, map_pow]
    calc Valued.v a * Valued.v b * Valued.v u₃ ^ 2
        ≤ WithZero.exp (Na : ℤ) * WithZero.exp (Nb : ℤ) * (WithZero.exp (-((Na + Nb : ℕ) : ℤ))) ^ 2 :=
          mul_le_mul' (mul_le_mul' hNa hNb) (pow_le_pow_left₀ zero_le h3 2)
      _ ≤ 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; simp; omega
  exact (Valuation.map_add _ _ _).trans (max_le
    ((Valuation.map_sub _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans (max_le ht0 ht1)) ht2)) ht3)

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
