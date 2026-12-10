module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
public import Lib.HilbertGalois.Quaternion.LocalGlobalMembership
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivMaxOrder

omit [NumberField.IsTotallyReal F] in
lemma hensel_quad_unit (v₀ : New.FinPlace F)
    (c : New.LocField v₀) (hc : Valued.v c < 1) :
    ∃ x : New.LocField v₀, Valued.v x < 1 ∧ x ^ 2 - x + c = 0 := by
  let K := New.LocField v₀
  let r := Valued.v c
  have hr_lt : r < 1 := hc
  by_cases hc0 : c = 0
  · exact ⟨0, by simp, by simp [hc0]⟩
  have hr0 : r ≠ 0 := fun h => hc0 (Valued.v.zero_iff.mp h)
  let x : ℕ → K := Nat.rec 0 (fun _ xn => xn ^ 2 + c)
  have hx_bound : ∀ n : ℕ, Valued.v (x n) ≤ r := by
    intro n
    induction n with
    | zero => simp [x]
    | succ n ih =>
      refine (Valuation.map_add _ _ _).trans (max_le ?_ le_rfl)
      rw [map_pow]
      exact (pow_le_pow_left₀ zero_le ih 2).trans (pow_le_of_le_one zero_le hr_lt.le two_ne_zero)
  have hx_step : ∀ n : ℕ, Valued.v (x (n + 1) - x n) ≤ r ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [x, r]
    | succ n ih =>
      have hdiff : x (n + 2) - x (n + 1) = (x (n + 1) - x n) * (x (n + 1) + x n) := by
        dsimp [x]; ring
      rw [hdiff, map_mul]
      have hsum : Valued.v (x (n + 1) + x n) ≤ r :=
        (Valuation.map_add _ _ _).trans (max_le (hx_bound (n + 1)) (hx_bound n))
      rw [pow_succ]
      exact mul_le_mul ih hsum zero_le zero_le
  have hdiff_tail (N k : ℕ) : Valued.v (x (N + k) - x N) ≤ r ^ (N + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show N + (k + 1) = (N + k) + 1 by omega,
        ← sub_add_sub_cancel (x (N + k + 1)) (x (N + k)) (x N)]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      exact (hx_step (N + k)).trans (pow_le_pow_right_of_le_one' hr_lt.le (by omega))
  have hr_tend (γ : (Valued.v (R := K)).ValueGroup₀ˣ) :
      ∃ N : ℕ, r ^ (N + 1) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hr0
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp
      (by simp : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0)
    have hk_add : Multiplicative.toAdd k ≤ -1 :=
      Int.le_sub_one_of_lt (WithZero.coe_lt_coe.mp (hk ▸ hr_lt : (k : WithZero (Multiplicative ℤ)) < 1))
    refine ⟨(Multiplicative.toAdd m).natAbs + 1, ?_⟩
    rw [← hm, ← hk, ← WithZero.coe_pow, WithZero.coe_lt_coe]
    change Multiplicative.toAdd (k ^ ((Multiplicative.toAdd m).natAbs + 1 + 1)) < Multiplicative.toAdd m
    rw [toAdd_pow, nsmul_eq_mul]
    have hm_le : -((Multiplicative.toAdd m).natAbs : ℤ) ≤ Multiplicative.toAdd m := by
      have := neg_abs_le (Multiplicative.toAdd m)
      rwa [Int.abs_eq_natAbs] at this
    have hmul_le : ((Multiplicative.toAdd m).natAbs + 1 + 1 : ℤ) * Multiplicative.toAdd k ≤
        -((Multiplicative.toAdd m).natAbs : ℤ) - 2 := by
      have := mul_le_mul_of_nonneg_left hk_add (by omega : (0 : ℤ) ≤ (Multiplicative.toAdd m).natAbs + 1 + 1)
      linarith
    have hmul_nat : ((Multiplicative.toAdd m).natAbs + 1 + 1 : ℕ) * Multiplicative.toAdd k ≤
        -((Multiplicative.toAdd m).natAbs : ℤ) - 2 := by
      convert hmul_le using 2
      push_cast; rfl
    linarith
  have hcauchy : CauchySeq x := by
    rw [cauchySeq_iff]
    intro s hs
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_uniformity K _).mem_iff.mp hs
    obtain ⟨N, hN⟩ := hr_tend γ
    refine ⟨N, fun m hm n hn => hγ ?_⟩
    change Valued.v.restrict (x n - x m) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding, ← sub_add_sub_cancel (x n) (x N) (x m)]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact (hdiff_tail N k).trans_lt hN
    · rw [Valuation.map_sub_swap]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact (hdiff_tail N k).trans_lt hN
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzero : Filter.Tendsto (fun n => x n ^ 2 - x n + c) Filter.atTop (nhds 0) := by
    rw [(Valued.hasBasis_nhds_zero K _).tendsto_right_iff]
    intro γ _
    obtain ⟨N, hN⟩ := hr_tend γ
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    change Valued.v.restrict (x n ^ 2 - x n + c) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hrel : x n ^ 2 - x n + c = x (n + 1) - x n := by dsimp [x]; ring
    rw [hrel]
    exact (hx_step n).trans (pow_le_pow_right_of_le_one' hr_lt.le (by omega)) |>.trans_lt hN
  have hL_eq : L ^ 2 - L + c = 0 :=
    sub_eq_zero.mp (by
      have hlim := ((hL.pow 2).sub hL).add (tendsto_const_nhds (x := c))
      simpa using tendsto_nhds_unique hlim hzero)
  have hL_lt : Valued.v L < 1 := by
    have hsub0 : Filter.Tendsto (fun n => x n - L) Filter.atTop (nhds 0) := by
      simpa using hL.sub (tendsto_const_nhds (x := L))
    have hnhds : {z : K | Valued.v.restrict z < 1} ∈ nhds (0 : K) :=
      (Valued.hasBasis_nhds_zero K _).mem_of_mem (i := 1) trivial
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsub0.eventually hnhds)
    have hLN : Valued.v (L - x N) < 1 := by
      have := hN N le_rfl
      change Valued.v.restrict (x N - L) < (1 : (Valued.v (R := K)).ValueGroup₀ˣ).val at this
      rw [Valuation.restrict_lt_iff_lt_embedding, Valuation.map_sub_swap] at this
      exact this
    rw [show L = (L - x N) + x N by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hLN ((hx_bound N).trans_lt hr_lt))
  exact ⟨L, hL_lt, hL_eq⟩

omit [NumberField.IsTotallyReal F] in
lemma quatTrd_sq_le_quatNrd (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (z : D.atFinPlace v₀) :
    Valued.v (quatTrd z) ^ 2 ≤ Valued.v (quatNrd z) := by
  by_contra! hlt
  have htrd0 : quatTrd z ≠ 0 := by
    intro h0
    simp [h0] at hlt
  let u : D.atFinPlace v₀ := (quatTrd z)⁻¹ • z
  have hu_trd : quatTrd u = 1 := by
    simp [u, quatTrd.map_smul, smul_eq_mul, inv_mul_cancel₀ htrd0]
  have hu_nrd : quatNrd u = (quatTrd z)⁻¹ ^ 2 * quatNrd z := by
    rcases z with ⟨z₀, z₁, z₂, z₃⟩
    simp [u, quatNrd]
    ring
  have hu_nrd_lt : Valued.v (quatNrd u) < 1 := by
    rw [hu_nrd, map_mul, map_pow, map_inv₀, inv_pow, ← div_eq_inv_mul]
    have hsq_pos : 0 < Valued.v (quatTrd z) ^ 2 :=
      pow_pos (pos_iff_ne_zero.mpr (mt Valued.v.zero_iff.mp htrd0)) 2
    rw [div_lt_iff₀ hsq_pos, one_mul]
    exact hlt
  obtain ⟨α, hα_lt, hα_eq⟩ := hensel_quad_unit v₀ (quatNrd u) hu_nrd_lt
  have hnrd0 : quatNrd (u - algebraMap (New.LocField v₀) (D.atFinPlace v₀) α) = 0 := by
    rw [quatNrd_sub_algebraMap, hu_trd, one_mul, hα_eq]
  have hu_eq : u = algebraMap (New.LocField v₀) (D.atFinPlace v₀) α :=
    sub_eq_zero.mp (quatNrd_eq_zero_of_ram D v₀ hram _ hnrd0)
  have h1_eq : (1 : New.LocField v₀) = 2 * α := by
    have := congrArg quatTrd hu_eq
    rw [hu_trd] at this
    simpa [quatTrd] using this
  have hv2 : Valued.v (2 : New.LocField v₀) ≤ 1 := by
    rw [show (2 : New.LocField v₀) = 1 + 1 by norm_num]
    exact (Valuation.map_add _ _ _).trans (by simp)
  have h1_lt : (1 : WithZero (Multiplicative ℤ)) < 1 := by
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (1 : New.LocField v₀) := by simp
      _ = Valued.v (2 * α) := by rw [← h1_eq]
      _ = Valued.v (2 : New.LocField v₀) * Valued.v α := map_mul _ _ _
      _ ≤ 1 * Valued.v α := mul_le_mul_of_nonneg_right hv2 zero_le
      _ < 1 := by simpa using hα_lt
  exact lt_irrefl 1 h1_lt

omit [NumberField.IsTotallyReal F] in
lemma quatNrd_le_one_imp_quatTrd_le_one (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) {z : D.atFinPlace v₀} (hz : Valued.v (quatNrd z) ≤ 1) :
    Valued.v (quatTrd z) ≤ 1 := by
  have hsq : Valued.v (quatTrd z) ^ 2 ≤ 1 := (quatTrd_sq_le_quatNrd D v₀ hram z).trans hz
  by_contra! hgt
  have : 1 < Valued.v (quatTrd z) ^ 2 := by
    rw [sq]; exact one_lt_mul_of_lt_of_le hgt hgt.le
  exact (not_le_of_gt this) hsq

omit [NumberField.IsTotallyReal F] in
lemma quatNrd_lt_one_imp_quatTrd_lt_one (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) {z : D.atFinPlace v₀} (hz : Valued.v (quatNrd z) < 1) :
    Valued.v (quatTrd z) < 1 := by
  have hsq : Valued.v (quatTrd z) ^ 2 < 1 := (quatTrd_sq_le_quatNrd D v₀ hram z).trans_lt hz
  by_contra! hle
  have : 1 ≤ Valued.v (quatTrd z) ^ 2 := by
    rw [sq]; exact one_le_mul_of_one_le_of_one_le hle hle
  exact (not_lt_of_ge this) hsq

omit [NumberField.IsTotallyReal F] in
def divMaxOrderSubring (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) : Subring (D.atFinPlace v₀) where
  carrier := {z | Valued.v (quatNrd z) ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {x y} hx hy := by
    change Valued.v (quatNrd x) ≤ 1 at hx
    change Valued.v (quatNrd y) ≤ 1 at hy
    change Valued.v (quatNrd (x + y)) ≤ 1
    rw [quatNrd_add]
    refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le hx hy)) ?_)
    refine quatNrd_le_one_imp_quatTrd_le_one D v₀ hram ?_
    rw [map_mul, quatNrd_star, map_mul]
    exact mul_le_one' hx hy
  neg_mem' {x} hx := by simpa [quatNrd] using hx
  mul_mem' {x y} hx hy := by
    change Valued.v (quatNrd x) ≤ 1 at hx
    change Valued.v (quatNrd y) ≤ 1 at hy
    change Valued.v (quatNrd (x * y)) ≤ 1
    rw [map_mul, map_mul]
    exact mul_le_one' hx hy

omit [NumberField.IsTotallyReal F] in
lemma exists_bdd_divMaxOrderSubring (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) :
    ∃ M : ℕ, ∀ u ∈ divMaxOrderSubring D v₀ hram,
      ∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp (M : ℤ) := by
  let R := New.LocInt v₀
  let K := New.LocField v₀
  have _ : CompactSpace (Fin 4 → R) := inferInstance
  have hclosed_eq1 : IsClosed {r : R | Valued.v (r : K) = 1} := by
    have hopen_lt : IsOpen {r : R | Valued.v (r : K) < 1} := by
      rw [isOpen_iff_mem_nhds]
      intro r hr
      have hnhds : {z : K | Valued.v.restrict z < 1} ∈ nhds (0 : K) :=
        (Valued.hasBasis_nhds_zero K _).mem_of_mem (i := 1) trivial
      have hcont : ContinuousAt (fun s : R => (s : K) - (r : K)) r :=
        continuous_subtypeVal.continuousAt.sub continuousAt_const
      filter_upwards [hcont.preimage_mem_nhds (by rw [sub_self]; exact hnhds)] with s hs
      have hs' : Valued.v ((s : K) - (r : K)) < 1 := by
        change ((s : K) - (r : K)) ∈ {z : K | Valued.v z < 1}
        simpa [Valuation.restrict_lt_iff_lt_embedding] using hs
      change Valued.v (s : K) < 1
      rw [show (s : K) = ((s : K) - (r : K)) + (r : K) by ring]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt hs' hr)
    have heq : {r : R | Valued.v (r : K) = 1} = ({r : R | Valued.v (r : K) < 1})ᶜ := by
      ext r
      exact ⟨fun h hlt => (ne_of_lt hlt) h,
        fun h => le_antisymm (New.mem_LocInt.mp r.property) (not_lt.mp h)⟩
    rw [heq]
    exact hopen_lt.isClosed_compl
  let S_sphere : Set (Fin 4 → R) := ⋃ i : Fin 4, (fun w : Fin 4 → R => w i) ⁻¹' {r : R | Valued.v (r : K) = 1}
  have hS_closed : IsClosed S_sphere :=
    isClosed_iUnion_of_finite fun i => hclosed_eq1.preimage (continuous_apply i)
  have hS_compact : IsCompact S_sphere := hS_closed.isCompact
  let g : (Fin 4 → R) → K := fun w =>
    (w 0 : K) ^ 2 - algebraMap F K D.a * (w 1 : K) ^ 2 -
      algebraMap F K D.b * (w 2 : K) ^ 2 +
      algebraMap F K D.a * algebraMap F K D.b * (w 3 : K) ^ 2
  have hg_eq (w : Fin 4 → R) :
      g w = quatNrd (⟨(w 0 : K), (w 1 : K), (w 2 : K), (w 3 : K)⟩ : D.atFinPlace v₀) := by
    simp [g, quatNrd]; ring
  have hg_cont : Continuous g := by
    have hc (i : Fin 4) : Continuous (fun w : Fin 4 → R => (w i : K)) :=
      continuous_subtypeVal.comp (continuous_apply i)
    dsimp only [g]
    fun_prop
  have hg_img_closed : IsClosed (g '' S_sphere) := (hS_compact.image hg_cont).isClosed
  have h0_nmem : (0 : K) ∉ g '' S_sphere := by
    rintro ⟨w, hw, hgw⟩
    rw [hg_eq] at hgw
    have hq0 : (⟨(w 0 : K), (w 1 : K), (w 2 : K), (w 3 : K)⟩ : D.atFinPlace v₀) = 0 :=
      quatNrd_eq_zero_of_ram D v₀ hram _ hgw
    rcases Set.mem_iUnion.mp hw with ⟨i, hi⟩
    have hwi0 : (w i : K) = 0 := by
      fin_cases i
      · exact congrArg QuaternionAlgebra.re hq0
      · exact congrArg QuaternionAlgebra.imI hq0
      · exact congrArg QuaternionAlgebra.imJ hq0
      · exact congrArg QuaternionAlgebra.imK hq0
    change Valued.v (w i : K) = 1 at hi
    rw [hwi0, map_zero] at hi
    exact zero_ne_one hi
  have hnhds0 : (g '' S_sphere)ᶜ ∈ nhds (0 : K) := hg_img_closed.isOpen_compl.mem_nhds h0_nmem
  obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero K _).mem_iff.mp hnhds0
  have hγ_le : ∀ w ∈ S_sphere, MonoidWithZeroHom.ValueGroup₀.embedding γ.val ≤ Valued.v (g w) := by
    intro w hw
    by_contra! hlt
    apply hγ _ ⟨w, hw, rfl⟩
    change Valued.v.restrict (g w) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact hlt
  obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp
    (by simp : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0)
  let M₀ : ℕ := (Multiplicative.toAdd m).natAbs
  have hM₀_le : WithZero.exp (-(M₀ : ℤ)) ≤ MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
    have hm_le : -((Multiplicative.toAdd m).natAbs : ℤ) ≤ Multiplicative.toAdd m := by
      have := neg_abs_le (Multiplicative.toAdd m)
      rwa [Int.abs_eq_natAbs] at this
    rw [← hm]
    exact WithZero.coe_le_coe.mpr hm_le
  refine ⟨M₀, fun u hu => ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; intro i; fin_cases i <;> simp [quatCoord]
  have hi_ex : ∃ i : Fin 4, quatCoord u i ≠ 0 := by
    by_contra! h0
    apply hu0
    exact QuaternionAlgebra.ext (h0 0) (h0 1) (h0 2) (h0 3)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun i => Valued.v (quatCoord u i)) Finset.univ_nonempty
  let c : K := quatCoord u i₀
  have hc0 : c ≠ 0 := by
    obtain ⟨j, hj⟩ := hi_ex
    intro hc0
    have hle : Valued.v (quatCoord u j) ≤ Valued.v c := hi₀_max j (Finset.mem_univ j)
    rw [hc0, map_zero, nonpos_iff_eq_zero, Valued.v.zero_iff] at hle
    exact hj hle
  let w : Fin 4 → R := fun i =>
    ⟨quatCoord u i / c, New.mem_LocInt.mpr (by
      rw [map_div₀]
      exact div_le_one_of_le₀ (hi₀_max i (Finset.mem_univ i)) zero_le)⟩
  have hw_sphere : w ∈ S_sphere := by
    refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
    change Valued.v (quatCoord u i₀ / c) = 1
    rw [div_self hc0, map_one]
  have hu_eq : u = c • (⟨(w 0 : K), (w 1 : K), (w 2 : K), (w 3 : K)⟩ : D.atFinPlace v₀) := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · change u.re = c * (quatCoord u 0 / c); rw [mul_div_cancel₀ _ hc0]; rfl
    · change u.imI = c * (quatCoord u 1 / c); rw [mul_div_cancel₀ _ hc0]; rfl
    · change u.imJ = c * (quatCoord u 2 / c); rw [mul_div_cancel₀ _ hc0]; rfl
    · change u.imK = c * (quatCoord u 3 / c); rw [mul_div_cancel₀ _ hc0]; rfl
  have hnrd_eq : quatNrd u = c ^ 2 * g w := by
    rw [hg_eq]
    conv_lhs => rw [hu_eq, show c • (⟨(w 0 : K), (w 1 : K), (w 2 : K), (w 3 : K)⟩ : D.atFinPlace v₀) =
      algebraMap K (D.atFinPlace v₀) c * ⟨(w 0 : K), (w 1 : K), (w 2 : K), (w 3 : K)⟩ from
      Algebra.smul_def _ _]
    rw [map_mul, show quatNrd (algebraMap K (D.atFinPlace v₀) c) = c ^ 2 by
      rw [show algebraMap K (D.atFinPlace v₀) c = ⟨c, 0, 0, 0⟩ from rfl]; simp [quatNrd, sq]]
  have hc_le : Valued.v c ≤ WithZero.exp (M₀ : ℤ) := by
    have hprod : Valued.v c ^ 2 * WithZero.exp (-(M₀ : ℤ)) ≤ 1 := by
      have h1 : Valued.v (quatNrd u) ≤ 1 := hu
      rw [hnrd_eq, map_mul, map_pow] at h1
      calc Valued.v c ^ 2 * WithZero.exp (-(M₀ : ℤ))
          ≤ Valued.v c ^ 2 * MonoidWithZeroHom.ValueGroup₀.embedding γ.val :=
            mul_le_mul_of_nonneg_left hM₀_le zero_le
        _ ≤ Valued.v c ^ 2 * Valued.v (g w) :=
            mul_le_mul_of_nonneg_left (hγ_le w hw_sphere) zero_le
        _ ≤ 1 := h1
    by_contra! hgt
    have hgt2 : WithZero.exp (2 * (M₀ : ℤ)) < Valued.v c ^ 2 := by
      have hexp2 : WithZero.exp (2 * (M₀ : ℤ)) = WithZero.exp (M₀ : ℤ) ^ 2 := by
        rw [sq, ← WithZero.exp_add, two_mul]
      rw [hexp2, sq, sq]
      calc WithZero.exp (M₀ : ℤ) * WithZero.exp (M₀ : ℤ)
          < WithZero.exp (M₀ : ℤ) * Valued.v c := mul_lt_mul_of_pos_left hgt (by simp)
        _ ≤ Valued.v c * Valued.v c := mul_le_mul_of_nonneg_right hgt.le zero_le
    have hmul_gt : WithZero.exp (M₀ : ℤ) < Valued.v c ^ 2 * WithZero.exp (-(M₀ : ℤ)) := by
      calc WithZero.exp (M₀ : ℤ)
          = WithZero.exp (2 * (M₀ : ℤ)) * WithZero.exp (-(M₀ : ℤ)) := by
            rw [← WithZero.exp_add]; congr 1; omega
        _ < Valued.v c ^ 2 * WithZero.exp (-(M₀ : ℤ)) :=
            mul_lt_mul_of_pos_right hgt2 (by simp)
    have h1_le : (1 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (M₀ : ℤ) :=
      WithZero.exp_le_exp.mpr (by omega)
    exact (not_le_of_gt (h1_le.trans_lt hmul_gt)) hprod
  intro i
  exact (hi₀_max i (Finset.mem_univ i)).trans hc_le

end DivMaxOrder

end Lib.HilbertGalois.LCO
