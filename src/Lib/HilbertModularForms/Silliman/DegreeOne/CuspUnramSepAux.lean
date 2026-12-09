module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramFieldEmb
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramFricke
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramSepBase
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramJUnit
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Auxiliary Tools for Unramified Cusp Separation (`g = 1`)

Defines `SMod` (the integral closure of `(CyclotomicField m ℚ)[j⁻¹]` in `modularFunctionField N`),
proves regularity at `∞`, constructs the `HOneKSubgroup`-action and cusp evaluation maps
`evalCusp : SMod →ₐ[CyclotomicField m ℚ] ℂ`, and establishes normality of `ℚ(ζ_N)` in `ℂ`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped IntermediateField Matrix MatrixGroups

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section SModRegularity

variable {N m : ℕ} [NeZero N] [NeZero m]

/-- Embedding `CyclotomicField m ℚ →+* modularFunctionField N` when `m ∣ N`. -/
def cycToMod (hmN : m ∣ N) : CyclotomicField m ℚ →+* modularFunctionField N :=
  (LOneK N m hmN).subtype.comp (cycFieldToLOneK hmN)

theorem cycToMod_injective (hmN : m ∣ N) : Function.Injective (cycToMod hmN) :=
  (LOneK N m hmN).subtype_injective.comp (cycFieldToLOneK hmN).injective

/-- Subalgebra `(CyclotomicField m ℚ)[(jMod N)⁻¹]` inside `modularFunctionField N`. -/
def RAdj (hmN : m ∣ N) :
    let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
    Subalgebra (CyclotomicField m ℚ) (modularFunctionField N) :=
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
  Algebra.adjoin (CyclotomicField m ℚ) {((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1}

/-- Integral closure of `(CyclotomicField m ℚ)[(jMod N)⁻¹]` in `modularFunctionField N`. -/
def SMod (hmN : m ∣ N) :
    let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
    Subalgebra (RAdj hmN) (modularFunctionField N) :=
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
  integralClosure (RAdj hmN) (modularFunctionField N)

/-- `SMod hmN` as a `Subring (modularFunctionField N)` (without `Algebra` binder in its type). -/
def SModRing (hmN : m ∣ N) : Subring (modularFunctionField N) :=
  (SMod hmN).toSubring

theorem cycToMod_mem_sModRing (hmN : m ∣ N) (r : CyclotomicField m ℚ) :
    cycToMod hmN r ∈ SModRing hmN := by
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
  exact Subalgebra.algebraMap_mem (SMod hmN)
    ⟨cycToMod hmN r, Subalgebra.algebraMap_mem (RAdj hmN) r⟩

private lemma laurentQExpansion_jModUnit_inv_neg_eq_zero (t : ℤ) (ht : t < 0) :
    (laurentQExpansion (cuspDatumInftyGamma N)
      ((((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 : modularFunctionField N) :
        MeromorphicFunction _)).coeff t = 0 := by
  let Qℂ : PowerSeries ℂ :=
    UpperHalfPlane.qExpansion 1 (fun τ : UpperHalfPlane ↦
      Function.Periodic.qParam 1 τ * TauCeti.ModularForm.j τ)
  let QN : PowerSeries ℂ := PowerSeries.expand N (NeZero.ne N) Qℂ
  have hQN0 : QN.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_expand]
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
    exact TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
  have huQN : IsUnit QN := PowerSeries.isUnit_iff_constantCoeff.mpr (hQN0 ▸ isUnit_one)
  let d : ℕ+ := ⟨N, NeZero.pos N⟩
  have hj_eq : laurentQExpansion (cuspDatumInftyGamma N) (jMod N : MeromorphicFunction _) =
      HahnSeries.single (-(N : ℤ)) (1 : ℂ) * (QN : LaurentSeries ℂ) := by
    have hcomp : laurentQExpansion (cuspDatumInftyGamma N) (jMod N : MeromorphicFunction _) =
        LaurentSeries.expand ℂ d (laurentQExpansion ModularGroup.cuspDatumInfty
          ModularGroup.jMeromorphicFunction) := by
      rw [coe_jMod]
      exact laurentQExpansion_compactifiedQuotientComap (D := cuspDatumInftyGamma N)
        (E := ModularGroup.cuspDatumInfty) (d := d) _
        (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
        (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl)
        ModularGroup.jMeromorphicFunction
    rw [hcomp, ModularGroup.laurentQExpansion_jMeromorphicFunction,
      TauCeti.ModularForm.laurentQExpansion_j, map_mul]
    congr 1
    · ext k
      by_cases hdiv : (N : ℤ) ∣ k
      · obtain ⟨s, rfl⟩ := hdiv
        rw [show (N : ℤ) * s = (d : ℤ) * s from rfl, LaurentSeries.coeff_expand_mul]
        simp only [HahnSeries.coeff_single, d]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (by subst h1; rw [show (d : ℤ) = (N : ℤ) from rfl, mul_neg_one])
        · exfalso; exact h1 (mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N))
            (h2.trans (mul_neg_one (N : ℤ)).symm))
        · rfl
      · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdiv, HahnSeries.coeff_single,
          ite_eq_right fun hk ↦ hdiv ⟨-1, by rw [hk]; ring⟩]
    · ext k
      cases k with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast]
        by_cases hdiv : N ∣ n
        · obtain ⟨s, rfl⟩ := hdiv
          rw [show ((N * s : ℕ) : ℤ) = (d : ℤ) * (s : ℤ) from by push_cast; rfl,
            LaurentSeries.coeff_expand_mul, HahnSeries.ofPowerSeries_apply_coeff,
            show (d : ℤ) * (s : ℤ) = ((N * s : ℕ) : ℤ) from by push_cast; rfl,
            HahnSeries.ofPowerSeries_apply_coeff, show QN = PowerSeries.expand N (NeZero.ne N) Qℂ from rfl,
            PowerSeries.coeff_expand_mul]
        · have hdivZ : ¬ (N : ℤ) ∣ (n : ℤ) := fun hd ↦ hdiv (Int.natCast_dvd_natCast.mp hd)
          rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdivZ, HahnSeries.ofPowerSeries_apply_coeff,
            show QN = PowerSeries.expand N (NeZero.ne N) Qℂ from rfl,
            PowerSeries.coeff_expand_of_not_dvd N (NeZero.ne N) Qℂ hdiv]
      | negSucc n =>
        rw [coeff_ofPowerSeries_neg]
        by_cases hdiv : (N : ℤ) ∣ Int.negSucc n
        · obtain ⟨s, hs⟩ := hdiv
          rw [hs, show (N : ℤ) * s = (d : ℤ) * s from rfl, LaurentSeries.coeff_expand_mul]
          have hs0 : s < 0 := by
            have hN0 : (0 : ℤ) < N := Int.natCast_pos.mpr (NeZero.pos N)
            nlinarith [Int.negSucc_lt_zero n]
          let u : ℕ := (-s - 1).toNat
          have hu : s = Int.negSucc u := by omega
          rw [hu, coeff_ofPowerSeries_neg]
        · exact LaurentSeries.coeff_expand_of_not_dvd d _ hdiv
  have hj_inv : laurentQExpansion (cuspDatumInftyGamma N)
      ((((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 : modularFunctionField N) :
        MeromorphicFunction _) =
      HahnSeries.single (N : ℤ) (1 : ℂ) *
        (((huQN.unit⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    have hmul : (jMod N : MeromorphicFunction _) *
        (((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1.1 : MeromorphicFunction _) = 1 := by
      rw [← Subfield.coe_mul, show jMod N * ((jModUnit (N := N))⁻¹ : _).1 = 1 from
        Units.mul_inv (jModUnit (N := N)), Subfield.coe_one]
    have hinv_eq : laurentQExpansion (cuspDatumInftyGamma N)
        (((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 : MeromorphicFunction _) =
        (laurentQExpansion (cuspDatumInftyGamma N) (jMod N : MeromorphicFunction _))⁻¹ :=
      inv_eq_of_mul_eq_one_right (by rw [← map_mul, hmul, map_one]) |>.symm
    rw [hinv_eq]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [hj_eq, mul_mul_mul_comm, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      ← map_mul (HahnSeries.ofPowerSeries ℤ ℂ), huQN.mul_val_inv,
      map_one (HahnSeries.ofPowerSeries ℤ ℂ), mul_one]
    ext k; simp [HahnSeries.coeff_one]
  rw [hj_inv, HahnSeries.coeff_single_mul, one_mul]
  let u : ℕ := (-(t - (N : ℤ)) - 1).toNat
  have hu : t - (N : ℤ) = Int.negSucc u := by omega
  rw [hu, coeff_ofPowerSeries_neg]

private lemma rAdj_coeff_neg_eq_zero (hmN : m ∣ N)
    {x : modularFunctionField N} (hx : x ∈ RAdj hmN) (t : ℤ) (ht : t < 0) :
    (laurentQExpansion (cuspDatumInftyGamma N) (x : MeromorphicFunction _)).coeff t = 0 := by
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
  induction hx using Algebra.adjoin_induction generalizing t with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact laurentQExpansion_jModUnit_inv_neg_eq_zero t ht
  | algebraMap r =>
    have hc : ((algebraMap (CyclotomicField m ℚ) (modularFunctionField N) r).1 :
        MeromorphicFunction _) =
        algebraMap ℂ (MeromorphicFunction _) (cyclotomicFieldToComplex m r) := by
      change ((cycToMod hmN r).1 : MeromorphicFunction _) = _
      rw [show (cycToMod hmN r : modularFunctionField N) =
          modularFunctionFieldConst N (cycFieldToCycN hmN r) from rfl,
        coe_modularFunctionFieldConst_apply]
      rfl
    rw [hc, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
      HahnSeries.coeff_single, ite_eq_right fun h0 ↦ absurd h0 ht.ne]
  | add x y _ _ hx hy =>
    rw [Subfield.coe_add, map_add, HahnSeries.coeff_add, hx t ht, hy t ht, add_zero]
  | mul x y _ _ hx hy =>
    rw [Subfield.coe_mul, map_mul, HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hsum : z.1 + z.2 = t := (Finset.mem_antidiagonal.mp hz).2.2
    by_cases hz1 : z.1 < 0
    · rw [hx z.1 hz1, zero_mul]
    · have hz2 : z.2 < 0 := by omega
      rw [hy z.2 hz2, mul_zero]

theorem sMod_coeff_neg_eq_zero (hmN : m ∣ N)
    {x : modularFunctionField N} (hx : x ∈ SMod hmN) (t : ℤ) (ht : t < 0) :
    (laurentQExpansion (cuspDatumInftyGamma N) (x : MeromorphicFunction _)).coeff t = 0 := by
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := (cycToMod hmN).toAlgebra
  set L : LaurentSeries ℂ := laurentQExpansion (cuspDatumInftyGamma N) (x : MeromorphicFunction _)
  by_contra hnz
  have hL_ne0 : L ≠ 0 := fun h0 ↦ hnz (by rw [h0, HahnSeries.coeff_zero])
  have hord_lt : L.orderTop < 0 := by
    by_contra hge
    exact hnz (HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ht)
      (not_lt.mp hge)))
  have hord_ne : L.orderTop ≠ ⊤ := HahnSeries.orderTop_ne_top.mpr hL_ne0
  let k : ℤ := L.order
  have hk_eq : (k : WithTop ℤ) = L.orderTop := HahnSeries.order_eq_orderTop_of_ne_zero hL_ne0
  have hk_lt : k < 0 := by
    rw [← WithTop.coe_lt_coe, hk_eq]
    exact hord_lt
  obtain ⟨P, hP_mon, hP_eval⟩ := hx
  let d := P.natDegree
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_zero : P.natDegree = 0 := by dsimp only [d] at hd0; omega
    rw [Polynomial.eval₂_eq_sum_range, hd_zero, Finset.range_one, Finset.sum_singleton] at hP_eval
    have hP0 : P.coeff 0 = 1 := by simpa [hd_zero] using hP_mon.coeff_natDegree
    rw [hP0, map_one, pow_zero, mul_one] at hP_eval
    exact one_ne_zero hP_eval
  have hL_eval : L ^ d + ∑ i ∈ Finset.range d,
      laurentQExpansion (cuspDatumInftyGamma N) (((P.coeff i : RAdj hmN) :
        modularFunctionField N) : MeromorphicFunction _) * L ^ i = 0 := by
    have h1 := congrArg (fun u : modularFunctionField N ↦
      laurentQExpansion (cuspDatumInftyGamma N) (u : MeromorphicFunction _)) hP_eval
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_mon.coeff_natDegree,
      map_one, one_mul, Subfield.coe_zero, map_zero, Subfield.coe_add, map_add,
      SubmonoidClass.coe_pow, map_pow, add_comm] at h1
    rw [← h1]
    congr 1
    have hsum_cast : ((∑ i ∈ Finset.range d,
        (algebraMap (RAdj hmN) (modularFunctionField N)) (P.coeff i) * x ^ i :
          modularFunctionField N) : MeromorphicFunction _) =
        ∑ i ∈ Finset.range d, ((algebraMap (RAdj hmN) (modularFunctionField N)) (P.coeff i) *
          x ^ i : modularFunctionField N).1 :=
      map_sum (modularFunctionField N).subtype _ _
    rw [hsum_cast, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Subfield.coe_mul, map_mul, SubmonoidClass.coe_pow, map_pow]
    rfl
  have hlead_nz : (L ^ d).coeff ((d : ℤ) * k) ≠ 0 := by
    have hL_lc : L.coeff k ≠ 0 := by
      have hlc : L.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hL_ne0
      rwa [HahnSeries.leadingCoeff_eq] at hlc
    have hord_pow : ∀ n : ℕ, (((n : ℤ) * k : ℤ) : WithTop ℤ) ≤ (L ^ n).orderTop := fun n ↦ by
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, HahnSeries.orderTop_mul]
        calc ((((m + 1 : ℕ) : ℤ) * k : ℤ) : WithTop ℤ)
            = (((m : ℤ) * k + k : ℤ) : WithTop ℤ) := by
                congr 1; push_cast; ring
          _ = (((m : ℤ) * k : ℤ) : WithTop ℤ) + (k : WithTop ℤ) := WithTop.coe_add _ _
          _ ≤ (L ^ m).orderTop + L.orderTop := add_le_add ihm hk_eq.le
    clear hL_eval hP_eval
    have key : ∀ n : ℕ, (L ^ n).coeff ((n : ℤ) * k) = (L.coeff k) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, HahnSeries.coeff_mul, Finset.sum_eq_single ((n : ℤ) * k, k)]
        · rw [ih, pow_succ]
        · rintro ⟨a, b⟩ hab hne
          have hab' := (Finset.mem_antidiagonal.mp hab).2.2
          by_cases ha : a < (n : ℤ) * k
          · rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
              (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ha) (hord_pow n)), zero_mul]
          · have hab'' : a + b = (n : ℤ) * k + k := hab'.trans (by push_cast; ring)
            rcases eq_or_lt_of_le (not_lt.mp ha) with rfl | hgt
            · exact False.elim (hne (Prod.ext rfl (add_left_cancel hab'')))
            · have hb : b < k := by linarith
              rw [HahnSeries.coeff_eq_zero_of_lt_orderTop
                (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hb) hk_eq.le), mul_zero]
        · intro hmem
          by_contra
          rw [Finset.mem_antidiagonal] at hmem
          apply hmem
          refine ⟨(HahnSeries.mem_support _ _).mpr (by rw [ih]; exact pow_ne_zero n hL_lc),
            (HahnSeries.mem_support _ _).mpr hL_lc, by push_cast; ring⟩
    rw [key d]
    exact pow_ne_zero d hL_lc
  have hsum_z : (∑ i ∈ Finset.range d,
      laurentQExpansion (cuspDatumInftyGamma N) (((P.coeff i : RAdj hmN) :
        modularFunctionField N) : MeromorphicFunction _) * L ^ i).coeff ((d : ℤ) * k) = 0 := by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < d := Finset.mem_range.mp hi
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hz_sum := (Finset.mem_antidiagonal.mp hz).2.2
    by_cases hz1 : z.1 < 0
    · rw [rAdj_coeff_neg_eq_zero hmN (P.coeff i).2 z.1 hz1, zero_mul]
    · have hlt_i : z.2 < (i : ℤ) * k := by nlinarith
      have hord_i : (((i : ℤ) * k : ℤ) : WithTop ℤ) ≤ (L ^ i).orderTop := by
        clear hL_eval hP_eval hi hi_lt hz hz_sum hz1 hlt_i
        induction i with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, HahnSeries.orderTop_mul]
          calc ((((m + 1 : ℕ) : ℤ) * k : ℤ) : WithTop ℤ)
              = (((m : ℤ) * k + k : ℤ) : WithTop ℤ) := by
                  congr 1; push_cast; ring
            _ = (((m : ℤ) * k : ℤ) : WithTop ℤ) + (k : WithTop ℤ) := WithTop.coe_add _ _
            _ ≤ (L ^ m).orderTop + L.orderTop := add_le_add ihm hk_eq.le
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt_i) hord_i), mul_zero]
  have hc0 := congrArg (fun S : LaurentSeries ℂ ↦ S.coeff ((d : ℤ) * k)) hL_eval
  rw [HahnSeries.coeff_add, HahnSeries.coeff_zero, hsum_z, add_zero] at hc0
  exact hlead_nz hc0

end SModRegularity

end Lib.HilbertModularForms.Silliman.DegreeOne
