module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKDVRValBase
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# DVR Laurent-Series Coefficient Descent for `j` and `j⁻¹` (`g = 1`)

Proves:
1. `poly_coeff_mem_rLoc_of_j`: if `Q ∈ K_m[X]` has `Q(j)` with all `q_N`-coefficients in
   `C.rNToComplex.range`, then `Q` has coefficients in `B.RLoc`.
2. `jInv_pow_coeff_info` and `poly_coeff_mem_rLoc_of_jInv`: the analogous result for `Q(j⁻¹)`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup IsLocalRing MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section DVRValuationMain

theorem poly_coeff_mem_rLoc_of_j {p : ℕ} [Fact p.Prime] {N m L : ℕ} [NeZero N] [NeZero m]
    [NeZero L] {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) (hmL : m ∣ L) (C : CuspLocalLiftBridge B hmL)
    (Q : Polynomial (CyclotomicField m ℚ))
    (hQ_mem : ∀ k : ℤ,
      (laurentQExpansion (cuspDatumInftyGamma N)
        (Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (Polynomial.aeval ModularGroup.jMeromorphicFunction
            (Q.map (cyclotomicFieldToComplex m))) :
          MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)).coeff k ∈
        Set.range C.rNToComplex) :
    ∀ t : ℕ, Q.coeff t ∈ Set.range B.toCyclotomicField := by
  let d : ℕ+ := ⟨N, NeZero.pos N⟩
  have hd : ((d : ℕ) : ℤ) = (N : ℤ) := rfl
  let J_N : LaurentSeries ℂ :=
    LaurentSeries.expand ℂ d (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)
  have hcomp : laurentQExpansion (cuspDatumInftyGamma N)
      (Subgroup.compactifiedQuotientComap
        (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        ModularGroup.jMeromorphicFunction) = J_N := by
    have h0 := Subgroup.CompactifiedQuotient.laurentQExpansion_compactifiedQuotientComap
      (D := cuspDatumInftyGamma N) (E := ModularGroup.cuspDatumInfty) (d := d)
      (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
      (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl)
      ModularGroup.jMeromorphicFunction
    rwa [ModularGroup.laurentQExpansion_jMeromorphicFunction] at h0
  refine poly_coeff_mem_rLoc_of_triangular B C (fun t ↦ J_N ^ t)
    (fun t ↦ -((t * N : ℕ) : ℤ)) (fun t k ↦ ?_) (fun t ↦ ?_) (fun S hS ↦ ?_) Q fun k ↦ ?_
  · rw [show J_N ^ t = LaurentSeries.expand ℂ d
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ t) from (map_pow _ _ _).symm]
    by_cases hdiv : (N : ℤ) ∣ k
    · obtain ⟨s, rfl⟩ := hdiv
      rw [← hd, LaurentSeries.coeff_expand_mul]
      obtain ⟨z, hz⟩ := (j_pow_coeff_info t).2.2 s
      exact ⟨(z : C.RLocN), by rw [← hz, map_intCast]⟩
    · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdiv]
      exact ⟨0, map_zero _⟩
  · rw [show J_N ^ t = LaurentSeries.expand ℂ d
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ t) from (map_pow _ _ _).symm,
      show -((t * N : ℕ) : ℤ) = (d : ℤ) * -(t : ℤ) from by rw [hd]; push_cast; ring,
      LaurentSeries.coeff_expand_mul]
    exact (j_pow_coeff_info t).1
  · refine ⟨S.max' hS, Finset.max'_mem S hS, fun t ht hne ↦ ?_⟩
    have hlt : t < S.max' hS := lt_of_le_of_ne (Finset.le_max' S t ht) hne
    rw [show J_N ^ t = LaurentSeries.expand ℂ d
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ t) from (map_pow _ _ _).symm]
    by_cases hdiv : (N : ℤ) ∣ -((S.max' hS * N : ℕ) : ℤ)
    · rw [show -((S.max' hS * N : ℕ) : ℤ) = (d : ℤ) * -((S.max' hS : ℕ) : ℤ) by
          rw [hd]; push_cast; ring,
        LaurentSeries.coeff_expand_mul]
      exact (j_pow_coeff_info t).2.1 _ (by omega)
    · exact LaurentSeries.coeff_expand_of_not_dvd d _ hdiv
  · have heval : laurentQExpansion (cuspDatumInftyGamma N)
        (Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (Polynomial.aeval ModularGroup.jMeromorphicFunction
            (Q.map (cyclotomicFieldToComplex m)))) =
        ∑ t ∈ Finset.range (Q.natDegree + 1),
          HahnSeries.C (cyclotomicFieldToComplex m (Q.coeff t)) * J_N ^ t := by
      let φ : MeromorphicFunction psl2zToPSL2R.range.CompactifiedQuotient →ₐ[ℂ] LaurentSeries ℂ :=
        (laurentQExpansion (cuspDatumInftyGamma N)).comp
          (Subgroup.compactifiedQuotientComap
            (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R)
      change φ (Polynomial.aeval ModularGroup.jMeromorphicFunction
          (Q.map (cyclotomicFieldToComplex m))) = _
      rw [← Polynomial.aeval_algHom_apply, show φ ModularGroup.jMeromorphicFunction = J_N from hcomp,
        Polynomial.aeval_eq_sum_range,
        Polynomial.natDegree_map_eq_of_injective (cyclotomicFieldToComplex m).injective]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Polynomial.coeff_map, Algebra.smul_def, LaurentSeries.algebraMap_apply]
    rw [← heval]
    exact hQ_mem k

theorem jInv_pow_coeff_info (t : ℕ) :
    ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ t).coeff (t : ℤ) = 1 ∧
      (∀ k < (t : ℤ),
        ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ t).coeff k = 0) ∧
      (∀ k : ℤ,
        ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ t).coeff k ∈
          Set.range (Int.cast : ℤ → ℂ)) := by
  let Q1 : PowerSeries ℂ :=
    UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ) * ModularForm.j τ)
  have hQ10 : Q1.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
  have hQ1u : IsUnit Q1 := PowerSeries.isUnit_iff_constantCoeff.mpr (hQ10 ▸ isUnit_one)
  let Q1_inv : PowerSeries ℂ := (hQ1u.unit⁻¹ : (PowerSeries ℂ)ˣ).1
  have hPQ : Q1 * Q1_inv = 1 := hQ1u.mul_val_inv
  have hQP : Q1_inv * Q1 = 1 := mul_comm Q1 Q1_inv ▸ hPQ
  have hQ1_mem : ∀ n : ℕ, Q1.coeff n ∈ (Int.castRingHom ℂ).range := fun n ↦ by
    obtain ⟨z, hz⟩ := TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast n
    exact ⟨z, hz.symm⟩
  have hQ1inv_mem (n : ℕ) : Q1_inv.coeff n ∈ (Int.castRingHom ℂ).range := by
    refine PowerSeries.coeff_mem_of_coeff_mul_mem (m := 0) (R := (Int.castRingHom ℂ).range)
      (F := Q1_inv) (D := Q1) (fun i hi ↦ by omega)
      TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero hQ1_mem (fun n ↦ ?_) n
    rw [hQP]; by_cases hn : n = 0
    · subst hn; simp
    · simp [PowerSeries.coeff_one, hn]
  have hQ1inv_pow_mem (k n : ℕ) : (Q1_inv ^ k).coeff n ∈ (Int.castRingHom ℂ).range := by
    induction k generalizing n with
    | zero =>
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs <;> [exact Subring.one_mem _; exact Subring.zero_mem _]
    | succ k ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      exact Subring.sum_mem _ fun x _ ↦ Subring.mul_mem _ (ih x.1) (hQ1inv_mem x.2)
  have hQ1inv0 : Q1_inv.coeff 0 = 1 := by
    have hmul := congrArg PowerSeries.constantCoeff hPQ
    rw [map_mul, hQ10, one_mul, map_one] at hmul
    rwa [PowerSeries.coeff_zero_eq_constantCoeff]
  have hj1 : TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j =
      HahnSeries.single (-1 : ℤ) 1 * (Q1 : LaurentSeries ℂ) := by
    simpa [Q1] using TauCeti.ModularForm.laurentQExpansion_j
  have hj1_inv : (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ =
      HahnSeries.single (1 : ℤ) 1 * (Q1_inv : LaurentSeries ℂ) := by
    have hs : (HahnSeries.single (-1 : ℤ) (1 : ℂ) : LaurentSeries ℂ) *
        HahnSeries.single (1 : ℤ) 1 = 1 := by
      ext k
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [HahnSeries.coeff_one, hk]
    have hmul : TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j *
        (HahnSeries.single (1 : ℤ) 1 * (Q1_inv : LaurentSeries ℂ)) = 1 := by
      rw [hj1, mul_mul_mul_comm, hs, ← map_mul, hPQ, map_one, one_mul]
    have hne : TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j ≠ 0 := by
      intro h0
      have h1 := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (-1)) h0
      rw [hj1, HahnSeries.coeff_single_mul, sub_self, one_mul,
        show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
        TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero, HahnSeries.coeff_zero] at h1
      exact one_ne_zero h1
    calc (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹
        = (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ * 1 := (mul_one _).symm
      _ = (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ *
            (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j *
              (HahnSeries.single (1 : ℤ) 1 * (Q1_inv : LaurentSeries ℂ))) := by rw [hmul]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hjt : (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ t =
      HahnSeries.single (t : ℤ) 1 * ((Q1_inv ^ t : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [hj1_inv, mul_pow, HahnSeries.single_pow, one_pow, ← map_pow]
    congr 2
    simp
  have hQt0 : (Q1_inv ^ t).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hQ1inv0, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [hjt, HahnSeries.coeff_single_mul, sub_self, one_mul,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, hQt0]
  · intro k hk
    rw [hjt, HahnSeries.coeff_single_mul, one_mul, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    change (n : ℤ) = k - (t : ℤ) at hn
    omega
  · intro k
    rw [hjt, HahnSeries.coeff_single_mul, one_mul]
    rcases lt_or_ge (k - (t : ℤ)) 0 with hlt | hge
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      · exact ⟨0, Int.cast_zero⟩
      · rintro ⟨n, hn⟩; change (n : ℤ) = k - (t : ℤ) at hn; omega
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hge
      rw [hn, HahnSeries.ofPowerSeries_apply_coeff]
      exact hQ1inv_pow_mem t n

theorem poly_coeff_mem_rLoc_of_jInv {p : ℕ} [Fact p.Prime] {N m L : ℕ} [NeZero N] [NeZero m]
    [NeZero L] {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) (hmL : m ∣ L) (C : CuspLocalLiftBridge B hmL)
    (Q : Polynomial (CyclotomicField m ℚ))
    (hQ_mem : ∀ k : ℤ,
      (laurentQExpansion (cuspDatumInftyGamma N)
        (Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (Polynomial.aeval (ModularGroup.jMeromorphicFunction⁻¹)
            (Q.map (cyclotomicFieldToComplex m))) :
          MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)).coeff k ∈
        Set.range C.rNToComplex) :
    ∀ t : ℕ, Q.coeff t ∈ Set.range B.toCyclotomicField := by
  let d : ℕ+ := ⟨N, NeZero.pos N⟩
  have hd : ((d : ℕ) : ℤ) = (N : ℤ) := rfl
  let J_N_inv : LaurentSeries ℂ :=
    LaurentSeries.expand ℂ d (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹
  have hcomp : laurentQExpansion (cuspDatumInftyGamma N)
      (Subgroup.compactifiedQuotientComap
        (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        (ModularGroup.jMeromorphicFunction⁻¹)) = J_N_inv := by
    have h0 := Subgroup.CompactifiedQuotient.laurentQExpansion_compactifiedQuotientComap
      (D := cuspDatumInftyGamma N) (E := ModularGroup.cuspDatumInfty) (d := d)
      (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
      (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl)
      ModularGroup.jMeromorphicFunction
    rw [ModularGroup.laurentQExpansion_jMeromorphicFunction] at h0
    rw [map_inv₀, map_inv₀, h0, ← map_inv₀]
  refine poly_coeff_mem_rLoc_of_triangular B C (fun t ↦ J_N_inv ^ t)
    (fun t ↦ ((t * N : ℕ) : ℤ)) (fun t k ↦ ?_) (fun t ↦ ?_) (fun S hS ↦ ?_) Q fun k ↦ ?_
  · rw [show J_N_inv ^ t = LaurentSeries.expand ℂ d
        ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ t) from (map_pow _ _ _).symm]
    by_cases hdiv : (N : ℤ) ∣ k
    · obtain ⟨s, rfl⟩ := hdiv
      rw [← hd, LaurentSeries.coeff_expand_mul]
      obtain ⟨z, hz⟩ := (jInv_pow_coeff_info t).2.2 s
      exact ⟨(z : C.RLocN), by rw [← hz, map_intCast]⟩
    · rw [LaurentSeries.coeff_expand_of_not_dvd d _ hdiv]
      exact ⟨0, map_zero _⟩
  · rw [show J_N_inv ^ t = LaurentSeries.expand ℂ d
        ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ t) from (map_pow _ _ _).symm,
      show ((t * N : ℕ) : ℤ) = (d : ℤ) * (t : ℤ) from by rw [hd]; push_cast; ring,
      LaurentSeries.coeff_expand_mul]
    exact (jInv_pow_coeff_info t).1
  · refine ⟨S.min' hS, Finset.min'_mem S hS, fun t ht hne ↦ ?_⟩
    have hlt : S.min' hS < t := lt_of_le_of_ne (Finset.min'_le S t ht) hne.symm
    rw [show J_N_inv ^ t = LaurentSeries.expand ℂ d
        ((TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j)⁻¹ ^ t) from (map_pow _ _ _).symm]
    by_cases hdiv : (N : ℤ) ∣ ((S.min' hS * N : ℕ) : ℤ)
    · rw [show ((S.min' hS * N : ℕ) : ℤ) = (d : ℤ) * ((S.min' hS : ℕ) : ℤ) by
          rw [hd]; push_cast; ring,
        LaurentSeries.coeff_expand_mul]
      exact (jInv_pow_coeff_info t).2.1 _ (by omega)
    · exact LaurentSeries.coeff_expand_of_not_dvd d _ hdiv
  · have heval : laurentQExpansion (cuspDatumInftyGamma N)
        (Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (Polynomial.aeval (ModularGroup.jMeromorphicFunction⁻¹)
            (Q.map (cyclotomicFieldToComplex m)))) =
        ∑ t ∈ Finset.range (Q.natDegree + 1),
          HahnSeries.C (cyclotomicFieldToComplex m (Q.coeff t)) * J_N_inv ^ t := by
      let φ : MeromorphicFunction psl2zToPSL2R.range.CompactifiedQuotient →ₐ[ℂ] LaurentSeries ℂ :=
        (laurentQExpansion (cuspDatumInftyGamma N)).comp
          (Subgroup.compactifiedQuotientComap
            (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R)
      change φ (Polynomial.aeval (ModularGroup.jMeromorphicFunction⁻¹)
          (Q.map (cyclotomicFieldToComplex m))) = _
      rw [← Polynomial.aeval_algHom_apply,
        show φ (ModularGroup.jMeromorphicFunction⁻¹) = J_N_inv from hcomp,
        Polynomial.aeval_eq_sum_range,
        Polynomial.natDegree_map_eq_of_injective (cyclotomicFieldToComplex m).injective]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Polynomial.coeff_map, Algebra.smul_def, LaurentSeries.algebraMap_apply]
    rw [← heval]
    exact hQ_mem k

end DVRValuationMain

end Lib.HilbertModularForms.Silliman.DegreeOne
