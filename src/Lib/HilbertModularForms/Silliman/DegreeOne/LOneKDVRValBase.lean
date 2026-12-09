module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKModularBridge
public import TauCeti.NumberTheory.ModularForms.LevelOne.WeaklyHolomorphic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# DVR Triangular Valuation Descent Base and `j`-Expansion Coefficients (`g = 1`)

Proves:
1. `poly_coeff_mem_rLoc_of_triangular`: general DVR triangular coefficient descent via `C : CuspLocalLiftBridge`.
2. `j_pow_coeff_info`: leading coefficient `1` at `-(t : ℤ)`, vanishing below `-(t : ℤ)`,
   and integer coefficients for `laurentQExpansion 1 j ^ t`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup IsLocalRing MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section DVRValuationBase

private lemma rNToKN_algebraMap {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m}
    {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {L : ℕ} [NeZero L] {hmL : m ∣ L}
    (C : CuspLocalLiftBridge B hmL) (a : 𝓞 (CyclotomicField L ℚ)) :
    C.rNToKN (algebraMap (𝓞 (CyclotomicField L ℚ)) C.RLocN a) = (a : CyclotomicField L ℚ) := by
  rw [CuspLocalLiftBridge.rNToKN, IsLocalization.lift_eq]

private lemma exists_pow_irreducible_mul_mem_rNToKN {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {L : ℕ} [NeZero L] {hmL : m ∣ L}
    (C : CuspLocalLiftBridge B hmL) {ϖ : C.RLocN} (hϖ : Irreducible ϖ)
    (x : CyclotomicField L ℚ) :
    ∃ (e : ℕ) (a : C.RLocN), C.rNToKN a = C.rNToKN (ϖ ^ e) * x := by
  obtain ⟨num, den, hden, hdiv⟩ :=
    IsFractionRing.div_surjective (A := 𝓞 (CyclotomicField L ℚ)) x
  let denR : C.RLocN := algebraMap (𝓞 (CyclotomicField L ℚ)) C.RLocN den
  have hdenR0 : denR ≠ 0 := fun h0 ↦ by
    have hc := congrArg C.rNToKN h0
    rw [rNToKN_algebraMap, map_zero] at hc
    exact nonZeroDivisors.ne_zero hden
      (IsFractionRing.injective (𝓞 (CyclotomicField L ℚ)) (CyclotomicField L ℚ)
        (hc.trans (map_zero _).symm))
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hdenR0 hϖ
  refine ⟨e, (u⁻¹ : (C.RLocN)ˣ).1 * algebraMap (𝓞 (CyclotomicField L ℚ)) C.RLocN num, ?_⟩
  have hx : x = C.rNToKN (algebraMap (𝓞 (CyclotomicField L ℚ)) C.RLocN num) /
      C.rNToKN denR := by
    rw [rNToKN_algebraMap, show C.rNToKN denR = (den : CyclotomicField L ℚ) from rNToKN_algebraMap C den,
      ← hdiv]
  have hden_eq : C.rNToKN denR = C.rNToKN (u : C.RLocN) * C.rNToKN (ϖ ^ e) := by
    rw [← map_mul, ← hu]
  have hu_mul : C.rNToKN (u⁻¹ : (C.RLocN)ˣ).1 * C.rNToKN (u : C.RLocN) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hϖe0 : C.rNToKN (ϖ ^ e) ≠ 0 :=
    fun h0 ↦ pow_ne_zero e hϖ.ne_zero (C.rNToKN_injective (h0.trans (map_zero _).symm))
  have huK0 : C.rNToKN (u : C.RLocN) ≠ 0 :=
    fun h0 ↦ u.ne_zero (C.rNToKN_injective (h0.trans (map_zero _).symm))
  rw [map_mul, hx, mul_div_assoc', hden_eq]
  rw [show C.rNToKN (ϖ ^ e) * C.rNToKN (algebraMap (𝓞 (CyclotomicField L ℚ)) C.RLocN num) /
      (C.rNToKN (u : C.RLocN) * C.rNToKN (ϖ ^ e)) =
      (C.rNToKN (u : C.RLocN))⁻¹ * C.rNToKN (algebraMap (𝓞 (CyclotomicField L ℚ)) C.RLocN num) by
    field_simp [hϖe0, huK0]]
  congr 1
  exact eq_inv_of_mul_eq_one_left hu_mul

theorem poly_coeff_mem_rLoc_of_triangular {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {L : ℕ} [NeZero L] {hmL : m ∣ L}
    (C : CuspLocalLiftBridge B hmL)
    (U : ℕ → LaurentSeries ℂ) (idx : ℕ → ℤ)
    (hU_mem : ∀ t (k : ℤ), (U t).coeff k ∈ Set.range C.rNToComplex)
    (hU_diag : ∀ t, (U t).coeff (idx t) = 1)
    (h_tri : ∀ S : Finset ℕ, S.Nonempty → ∃ t₀ ∈ S, ∀ t ∈ S, t ≠ t₀ → (U t).coeff (idx t₀) = 0)
    (Q : Polynomial (CyclotomicField m ℚ))
    (hQ_mem : ∀ k : ℤ,
      (∑ t ∈ Finset.range (Q.natDegree + 1),
        HahnSeries.C (cyclotomicFieldToComplex m (Q.coeff t)) * U t).coeff k ∈
        Set.range C.rNToComplex) :
    ∀ t : ℕ, Q.coeff t ∈ Set.range B.toCyclotomicField := by
  classical
  let d := Q.natDegree + 1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible C.RLocN
  have hclear : ∃ e : ℕ, ∀ t < d, ∃ a : C.RLocN,
      C.rNToKN a = C.rNToKN (ϖ ^ e) * cycFieldEmb hmL (Q.coeff t) := by
    have h_ind : ∀ n : ℕ, ∃ e : ℕ, ∀ t < n, ∃ a : C.RLocN,
        C.rNToKN a = C.rNToKN (ϖ ^ e) * cycFieldEmb hmL (Q.coeff t) := by
      intro n
      induction n with
      | zero => exact ⟨0, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
      | succ n ih =>
        obtain ⟨e₁, he₁⟩ := ih
        obtain ⟨e₂, a₂, ha₂⟩ :=
          exists_pow_irreducible_mul_mem_rNToKN C hϖ (cycFieldEmb hmL (Q.coeff n))
        refine ⟨e₁ + e₂, fun t ht ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htn | rfl
        · obtain ⟨a, ha⟩ := he₁ t htn
          refine ⟨ϖ ^ e₂ * a, ?_⟩
          rw [map_mul, ha, ← mul_assoc, ← map_mul, pow_add, mul_comm (ϖ ^ e₂)]
        · refine ⟨ϖ ^ e₁ * a₂, ?_⟩
          rw [map_mul, ha₂, ← mul_assoc, ← map_mul, pow_add]
    exact h_ind d
  let e := Nat.find hclear
  have he : ∀ t < d, ∃ a : C.RLocN,
      C.rNToKN a = C.rNToKN (ϖ ^ e) * cycFieldEmb hmL (Q.coeff t) :=
    Nat.find_spec hclear
  by_cases he0 : e = 0
  · intro t
    by_cases ht : t < d
    · obtain ⟨a, ha⟩ := he t ht
      rw [he0, pow_zero, map_one, one_mul] at ha
      exact C.inter_eq_rLoc (Q.coeff t) ⟨a, ha⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < t)]
      exact ⟨0, map_zero _⟩
  · exfalso
    obtain ⟨e', he_eq⟩ := Nat.exists_eq_succ_of_ne_zero he0
    let a' (t : ℕ) : C.RLocN := if ht : t < d then (he t ht).choose else 0
    have ha' (t : ℕ) (ht : t < d) :
        C.rNToKN (a' t) = C.rNToKN (ϖ ^ e) * cycFieldEmb hmL (Q.coeff t) := by
      simp only [a', dite_eq_left ht]
      exact (he t ht).choose_spec
    let S : Finset ℕ := (Finset.range d).filter fun t ↦ ¬ ϖ ∣ a' t
    by_cases hS : S.Nonempty
    · obtain ⟨t₀, ht₀_mem, ht₀_tri⟩ := h_tri S hS
      have ht₀_lt : t₀ < d := Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1
      have ht₀_ndvd : ¬ ϖ ∣ a' t₀ := (Finset.mem_filter.mp ht₀_mem).2
      obtain ⟨c_idx, hc_idx⟩ := hQ_mem (idx t₀)
      have hsum_coeff :
          (∑ t ∈ Finset.range d,
            HahnSeries.C (cyclotomicFieldToComplex m (Q.coeff t)) * U t).coeff (idx t₀) =
            ∑ t ∈ Finset.range d, cyclotomicFieldToComplex m (Q.coeff t) * (U t).coeff (idx t₀) := by
        let cHom : LaurentSeries ℂ →+ ℂ :=
          { toFun := fun f ↦ f.coeff (idx t₀)
            map_zero' := HahnSeries.coeff_zero
            map_add' := fun _ _ ↦ HahnSeries.coeff_add }
        change cHom (∑ t ∈ Finset.range d,
            HahnSeries.C (cyclotomicFieldToComplex m (Q.coeff t)) * U t) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by
          change (HahnSeries.C (cyclotomicFieldToComplex m (Q.coeff t)) * U t).coeff (idx t₀) = _
          rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
      have hc_mul : C.rNToComplex (ϖ ^ e * c_idx) =
          ∑ t ∈ Finset.range d, C.rNToComplex (a' t) * (U t).coeff (idx t₀) := by
        rw [map_mul, hc_idx, hsum_coeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [← mul_assoc]
        congr 1
        rw [← cyclotomicFieldToComplex_cycFieldEmb hmL (Q.coeff t),
          CuspLocalLiftBridge.rNToComplex, RingHom.comp_apply, RingHom.comp_apply,
          ← map_mul, ← ha' t (Finset.mem_range.mp ht)]
      have h_each : ∀ t : ℕ, ∃ r : C.RLocN, t ∈ (Finset.range d).erase t₀ →
          C.rNToComplex (a' t) * (U t).coeff (idx t₀) = C.rNToComplex (ϖ * r) := by
        intro t
        by_cases ht_mem : t ∈ (Finset.range d).erase t₀
        · have ht_ne : t ≠ t₀ := (Finset.mem_erase.mp ht_mem).1
          by_cases ht_S : t ∈ S
          · refine ⟨0, fun _ ↦ ?_⟩
            rw [ht₀_tri t ht_S ht_ne, mul_zero, mul_zero, map_zero]
          · have hdvd : ϖ ∣ a' t := by
              by_contra hnd
              exact ht_S (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp ht_mem).2, hnd⟩)
            obtain ⟨b, hb⟩ := hdvd
            obtain ⟨u, hu⟩ := hU_mem t (idx t₀)
            refine ⟨b * u, fun _ ↦ ?_⟩
            rw [hb, ← hu, ← map_mul, mul_assoc]
        · exact ⟨0, fun h ↦ absurd h ht_mem⟩
      let rest : C.RLocN := ∑ t ∈ (Finset.range d).erase t₀, (h_each t).choose
      have h_sum_rest :
          ∑ t ∈ (Finset.range d).erase t₀, C.rNToComplex (a' t) * (U t).coeff (idx t₀) =
            C.rNToComplex (ϖ * rest) := by
        rw [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun t ht ↦ (h_each t).choose_spec ht
      have hsplit := Finset.add_sum_erase (Finset.range d)
        (fun t ↦ C.rNToComplex (a' t) * (U t).coeff (idx t₀))
        (Finset.mem_range.mpr ht₀_lt)
      rw [hU_diag t₀, mul_one, h_sum_rest] at hsplit
      rw [← hsplit, he_eq, pow_succ', mul_assoc, ← sub_eq_iff_eq_add] at hc_mul
      rw [← map_sub] at hc_mul
      have ha_eq := C.rNToComplex_injective hc_mul.symm
      rw [← mul_sub] at ha_eq
      exact ht₀_ndvd ⟨ϖ ^ e' * c_idx - rest, ha_eq⟩
    · refine Nat.find_min hclear (show e' < e by omega) fun t ht ↦ ?_
      have hdvd : ϖ ∣ a' t := by
        by_contra hnd
        exact hS ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hnd⟩⟩
      obtain ⟨b, hb⟩ := hdvd
      refine ⟨b, ?_⟩
      have h1 := ha' t ht
      rw [hb, he_eq, pow_succ', map_mul, map_mul, mul_assoc] at h1
      have hϖ0 : C.rNToKN ϖ ≠ 0 :=
        fun h0 ↦ hϖ.ne_zero (C.rNToKN_injective (h0.trans (map_zero _).symm))
      exact mul_left_cancel₀ hϖ0 h1

private lemma qParam_mul_j_pow_coeff_mem (t n : ℕ) :
    ((UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ) * ModularForm.j τ)) ^ t).coeff n ∈
      (Int.castRingHom ℂ).range := by
  have hQ1 : ∀ k : ℕ,
      (UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ) * ModularForm.j τ)).coeff k ∈
        (Int.castRingHom ℂ).range := fun k ↦ by
    obtain ⟨z, hz⟩ := TauCeti.ModularForm.exists_qExpansion_qParam_mul_j_coeff_eq_intCast k
    exact ⟨z, hz.symm⟩
  induction t generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> [exact Subring.one_mem _; exact Subring.zero_mem _]
  | succ t ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Subring.sum_mem _ fun x _ ↦ Subring.mul_mem _ (ih x.1) (hQ1 x.2)

theorem j_pow_coeff_info (t : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ t).coeff (-(t : ℤ)) = 1 ∧
      (∀ k < -(t : ℤ),
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ t).coeff k = 0) ∧
      (∀ k : ℤ,
        (TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ t).coeff k ∈
          Set.range (Int.cast : ℤ → ℂ)) := by
  let Q1 : PowerSeries ℂ :=
    UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ Function.Periodic.qParam 1 (τ : ℂ) * ModularForm.j τ)
  have hj1 : TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j =
      HahnSeries.single (-1 : ℤ) 1 * (Q1 : LaurentSeries ℂ) := by
    simpa [Q1] using TauCeti.ModularForm.laurentQExpansion_j
  have hjt : TauCeti.UpperHalfPlane.laurentQExpansion 1 ModularForm.j ^ t =
      HahnSeries.single (-(t : ℤ)) 1 * ((Q1 ^ t : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [hj1, mul_pow, HahnSeries.single_pow, one_pow, ← map_pow]
    congr 2
    simp
  have hQ0 : (Q1 ^ t).coeff 0 = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    have hc : Q1.coeff 0 = 1 := TauCeti.ModularForm.qExpansion_qParam_mul_j_coeff_zero
    rw [hc, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [hjt, HahnSeries.coeff_single_mul, sub_self, one_mul,
      show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, hQ0]
  · intro k hk
    rw [hjt, HahnSeries.coeff_single_mul, one_mul, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    change (n : ℤ) = k - -(t : ℤ) at hn
    omega
  · intro k
    rw [hjt, HahnSeries.coeff_single_mul, one_mul]
    rcases lt_or_ge (k - -(t : ℤ)) 0 with hlt | hge
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      · exact ⟨0, Int.cast_zero⟩
      · rintro ⟨n, hn⟩; change (n : ℤ) = k - -(t : ℤ) at hn; omega
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hge
      rw [hn, HahnSeries.ofPowerSeries_apply_coeff]
      exact qParam_mul_j_pow_coeff_mem t n

end DVRValuationBase

end Lib.HilbertModularForms.Silliman.DegreeOne
