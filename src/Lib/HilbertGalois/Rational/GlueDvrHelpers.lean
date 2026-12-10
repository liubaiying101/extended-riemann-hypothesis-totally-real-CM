module

public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
public import Lib.General.Algebra.AdicCompletion
import Lib.General.NumberTheory.CoefficientRings
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.Padics.Cardinality

/-! # DVR and `p`-adic embedding helpers for `GlueHelpers` -/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Polynomial Lib.BrumerStark
open scoped NumberField Matrix Topology

namespace Lib.HilbertGalois.Rational

private lemma algebraMap_padicInt_padicAlgCl_injective (ℓ : ℕ) [New.ThePrime ℓ] :
    Function.Injective (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
  exact (RingHom.injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).comp (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])

private lemma algebraMap_padicInt_injective_of_charZero {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type*} [CommRing O'] [IsDomain O'] [Algebra ℤ_[ℓ] O']
    (hℓ0 : (ℓ : O') ≠ 0) :
    Function.Injective (algebraMap ℤ_[ℓ] O') := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hz0
  have hspec := PadicInt.unitCoeff_spec hz0
  have hpu : (algebraMap ℤ_[ℓ] O') ((PadicInt.unitCoeff hz0 : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ z.valuation) = 0 := by
    rw [← hspec]; exact hz
  rw [map_mul, map_pow, map_natCast] at hpu
  rcases mul_eq_zero.mp hpu with hu0 | hp0
  · have h1 : (1 : O') = 0 := by
      calc (1 : O') = algebraMap ℤ_[ℓ] O' ((PadicInt.unitCoeff hz0 : ℤ_[ℓ]) *
            (((PadicInt.unitCoeff hz0)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
        _ = algebraMap ℤ_[ℓ] O' (PadicInt.unitCoeff hz0 : ℤ_[ℓ]) *
            algebraMap ℤ_[ℓ] O' (((PadicInt.unitCoeff hz0)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := map_mul _ _ _
        _ = 0 := by rw [hu0, zero_mul]
    exact one_ne_zero h1
  · exact pow_ne_zero _ hℓ0 hp0

private lemma exists_poly_coeff_zero_ne_zero {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type*} [CommRing O'] [IsDomain O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {x : O'} (hx0 : x ≠ 0) : ∃ q : ℤ_[ℓ][X], q.coeff 0 ≠ 0 ∧ aeval x q = 0 := by
  classical
  obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) x
  have hex : ∃ d : ℕ, ∃ q : ℤ_[ℓ][X], q ≠ 0 ∧ q.natDegree = d ∧ aeval x q = 0 :=
    ⟨p.natDegree, p, hp_monic.ne_zero, rfl, hp_eval⟩
  obtain ⟨q, hq0, hqdeg, hqeval⟩ := Nat.find_spec hex
  refine ⟨q, fun h0 ↦ ?_, hqeval⟩
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr h0
  have hr0 : r ≠ 0 := fun h ↦ hq0 (by simp [hr, h])
  have hreval : aeval x r = 0 :=
    (mul_eq_zero.mp (by simpa [hr, map_mul, aeval_X] using hqeval : x * aeval x r = 0)).resolve_left hx0
  exact Nat.find_min hex (by rw [← hqdeg, hr, natDegree_X_mul hr0]; omega : r.natDegree < Nat.find hex)
    ⟨r, hr0, rfl, hreval⟩

/-- Every `ℤ_[ℓ]`-algebra homomorphism `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ` from a finite `ℤ_[ℓ]`-domain
is injective. -/
theorem padicAlgHom_injective {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type*} [CommRing O'] [IsDomain O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) : Function.Injective j := by
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
  obtain ⟨q, hc0, hqeval⟩ := exists_poly_coeff_zero_ne_zero hx0
  have hq_map : aeval (j x) q = 0 := by
    have := congrArg j hqeval; simpa [aeval_algHom_apply] using this
  rw [hx, aeval_def, Polynomial.eval₂_at_zero] at hq_map
  exact hc0 (algebraMap_padicInt_padicAlgCl_injective ℓ (by simpa using hq_map))

lemma norm_sum_le_of_forall {ℓ : ℕ} [New.ThePrime ℓ] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl ℓ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hC
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma norm_sum_lt_of_forall {ℓ : ℕ} [New.ThePrime ℓ] {ι : Type*} (s : Finset ι)
    (f : ι → PadicAlgCl ℓ) {C : ℝ} (hC : 0 < C) (hf : ∀ i ∈ s, ‖f i‖ < C) : ‖∑ i ∈ s, f i‖ < C := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hC
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Every element of a finite `ℤ_[ℓ]`-domain `O'` has norm `≤ 1` under `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ`. -/
theorem padicAlgHom_norm_le_one {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type*} [CommRing O'] [IsDomain O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) (x : O') : ‖j x‖ ≤ 1 := by
  by_contra hgt; push Not at hgt
  obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) x
  set d := p.natDegree
  have h0 : Polynomial.eval (j x) (p.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))) = 0 := by
    have h1 : Polynomial.aeval (j x) p = 0 := by
      rw [aeval_def, ← j.comp_algebraMap]
      simpa using (Polynomial.hom_eval₂ p (algebraMap ℤ_[ℓ] O') j.toRingHom x).symm.trans
        (by rw [hp_eval, map_zero])
    rwa [aeval_def, Polynomial.eval₂_eq_eval_map] at h1
  rw [Polynomial.eval_eq_sum_range, hp_monic.natDegree_map _, Finset.sum_range_succ,
    Polynomial.coeff_map, hp_monic.coeff_natDegree, map_one, one_mul] at h0
  have hdom : ‖(j x) ^ d‖ = ‖∑ i ∈ Finset.range d,
      (p.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).coeff i * (j x) ^ i‖ := by
    rw [show (j x) ^ d = -(∑ i ∈ Finset.range d,
      (p.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).coeff i * (j x) ^ i) from eq_neg_of_add_eq_zero_right h0,
      norm_neg]
  have hsum_lt : ‖∑ i ∈ Finset.range d,
      (p.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).coeff i * (j x) ^ i‖ < ‖j x‖ ^ d := by
    refine norm_sum_lt_of_forall _ _ (pow_pos (zero_lt_one.trans hgt) d) fun i hi ↦ ?_
    rw [Polynomial.coeff_map, norm_mul, norm_pow]
    have hc : ‖algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (p.coeff i)‖ ≤ 1 := by
      rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ), norm_algebraMap']
      exact PadicInt.norm_le_one _
    exact lt_of_le_of_lt (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) hc)
      (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hi))
  rw [norm_pow] at hdom
  exact hsum_lt.ne hdom.symm

/-- Canonical field embedding `FractionRing O' →+* PadicAlgCl ℓ` extending `j`. -/
def padicFracHom {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type*} [CommRing O'] [IsDomain O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) : FractionRing O' →+* PadicAlgCl ℓ :=
  IsFractionRing.lift (padicAlgHom_injective j)

private lemma padicAlgHom_unit_norm {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type*} [CommRing O'] [IsDomain O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) (u : O'ˣ) : ‖j u‖ = 1 := by
  have h1 := padicAlgHom_norm_le_one j u
  have h2 := padicAlgHom_norm_le_one j (u⁻¹ : O'ˣ)
  have hprod : ‖j u‖ * ‖j (u⁻¹ : O'ˣ)‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [norm_nonneg (j u), norm_nonneg (j (u⁻¹ : O'ˣ))]

/-- A uniformizer `π` of a finite DVR `O'` over `ℤ_[ℓ]` satisfies `0 < ‖j π‖ < 1`. -/
theorem exists_uniformizer_norm_lt_one {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type*} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) :
    ∃ π : O', Irreducible π ∧ 0 < ‖j π‖ ∧ ‖j π‖ < 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  refine ⟨π, hπ, norm_pos_iff.mpr fun h0 ↦ hπ.ne_zero (padicAlgHom_injective j (by simpa using h0)), ?_⟩
  have hℓ0 : (ℓ : O') ≠ 0 := fun h ↦ by
    have : ((ℓ : ℕ) : PadicAlgCl ℓ) = 0 := by simpa using congrArg j h
    exact (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) this
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hℓ0 hπ
  have hℓ_norm : ‖j (ℓ : O')‖ = (ℓ : ℝ)⁻¹ := by
    have : j (ℓ : O') = (ℓ : PadicAlgCl ℓ) := map_natCast j ℓ
    rw [this, New.norm_p_eq_inv]
  have hpow_norm : ‖j π‖ ^ e = (ℓ : ℝ)⁻¹ := by
    have := congrArg (fun z ↦ ‖j z‖) hu
    rw [hℓ_norm, map_mul, map_pow, norm_mul, norm_pow, padicAlgHom_unit_norm j u, one_mul] at this
    exact this.symm
  have hinv_lt : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)
  by_contra hge
  push Not at hge
  have : 1 ≤ ‖j π‖ ^ e := one_le_pow₀ hge
  linarith

/-- Membership in `maximalIdeal O' ^ n` is characterized by `‖j x‖ ≤ ‖j π‖ ^ n`. -/
theorem mem_maximalIdeal_pow_iff_norm_le {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type*} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {π : O'} (hπ : Irreducible π) (hπ_lt : ‖j π‖ < 1)
    (n : ℕ) (x : O') :
    x ∈ IsLocalRing.maximalIdeal O' ^ n ↔ ‖j x‖ ≤ ‖j π‖ ^ n := by
  have hπ_pos : 0 < ‖j π‖ := norm_pos_iff.mpr fun h0 ↦
    hπ.ne_zero (padicAlgHom_injective j (by simpa using h0))
  have hmax : IsLocalRing.maximalIdeal O' = Ideal.span {π} := le_antisymm
    (fun y hy ↦ by
      rw [Ideal.mem_span_singleton]
      by_cases hy0 : y = 0; · simp [hy0]
      obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hπ
      have hk0 : k ≠ 0 := fun hk ↦
        (IsLocalRing.mem_maximalIdeal _).mp (by rw [hk, pow_zero, mul_one] at hy; exact hy) u.isUnit
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      exact ⟨(u : O') * π ^ m, by rw [pow_succ]; ring⟩)
    (by rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal]; exact hπ.not_isUnit)
  rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hle ↦ ?_⟩
  · subst hr; rw [map_mul, map_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg hπ_pos.le _) (padicAlgHom_norm_le_one j r)
  · by_cases hx0 : x = 0; · simp [hx0]
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hπ
    rw [map_mul, map_pow, norm_mul, norm_pow, padicAlgHom_unit_norm j u, one_mul] at hle
    have hnk : n ≤ k := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hle (pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt hlt)
    exact ⟨(u : O') * π ^ (k - n), by rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hnk, mul_comm]⟩

/-- Integrality in `FractionRing O'` is characterized by `‖padicFracHom j y‖ ≤ 1`. -/
theorem mem_range_algebraMap_iff_norm_le_one {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type*} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) (y : FractionRing O') :
    (∃ a : O', algebraMap O' (FractionRing O') a = y) ↔ ‖padicFracHom j y‖ ≤ 1 := by
  obtain ⟨π, hπ, hπ_pos, hπ_lt⟩ := exists_uniformizer_norm_lt_one j
  refine ⟨fun ⟨a, ha⟩ ↦ by subst ha; simpa [padicFracHom, IsFractionRing.lift_algebraMap] using padicAlgHom_norm_le_one j a, fun hle ↦ ?_⟩
  obtain ⟨a, b, hb_mem, rfl⟩ := IsFractionRing.div_surjective (A := O') y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  by_cases ha0 : a = 0; · exact ⟨0, by simp [ha0]⟩
  obtain ⟨ka, ua, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hπ
  obtain ⟨kb, ub, hbeq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hπ
  have hdiv : ‖padicFracHom j (algebraMap O' (FractionRing O') ((ua : O') * π ^ ka) /
      algebraMap O' (FractionRing O') b)‖ = ‖j π‖ ^ ka / ‖j π‖ ^ kb := by
    rw [map_div₀, norm_div, padicFracHom, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
      hbeq, map_mul, map_mul, map_pow, map_pow, norm_mul, norm_mul, norm_pow, norm_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, padicAlgHom_unit_norm j ua, padicAlgHom_unit_norm j ub, one_mul]
  rw [hdiv, div_le_one (pow_pos hπ_pos kb)] at hle
  have hba : kb ≤ ka := by
    by_contra hlt; push Not at hlt; exact not_lt_of_ge hle (pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt hlt)
  refine ⟨(ua : O') * (ub⁻¹ : O'ˣ) * π ^ (ka - kb), ?_⟩
  rw [eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective O' (FractionRing O'))).mpr hb0), ← map_mul, hbeq]
  congr 1
  calc (ua : O') * (ub⁻¹ : O'ˣ) * π ^ (ka - kb) * ((ub : O') * π ^ kb)
      = (ua : O') * ((ub⁻¹ : O'ˣ) * (ub : O')) * (π ^ (ka - kb) * π ^ kb) := by ring
    _ = (ua : O') * π ^ ka := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, ← pow_add, Nat.sub_add_cancel hba]

/-- Compatible `ℤ_[ℓ]`-algebra embedding `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ` and `New.PadicIso ℓ`
matching `ι : O' →+* ℂ` on any countable subset `S ⊆ O'`. -/
theorem exists_padicIso_compatible_aux {ℓ : ℕ} [New.ThePrime ℓ]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ) (hι : Function.Injective ι) {S : Set O'} (hS : S.Countable) :
    ∃ (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) (ιp : New.PadicIso ℓ),
      ∀ x ∈ S, ιp.ιℓ (ι x) = j x := by
  have hℓ0 : (ℓ : O') ≠ 0 := fun h ↦ by
    have : ((ℓ : ℕ) : ℂ) = 0 := by simpa using congrArg ι h
    exact (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) this
  have hinjZ : Function.Injective (algebraMap ℤ_[ℓ] O') := algebraMap_padicInt_injective_of_charZero hℓ0
  let fQ : ℚ_[ℓ] →+* FractionRing O' :=
    IsFractionRing.lift (A := ℤ_[ℓ]) (K := ℚ_[ℓ])
      (g := (algebraMap O' (FractionRing O')).comp (algebraMap ℤ_[ℓ] O'))
      ((IsFractionRing.injective O' (FractionRing O')).comp hinjZ)
  let : Algebra ℚ_[ℓ] (FractionRing O') := fQ.toAlgebra
  have htower : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] (FractionRing O') := IsScalarTower.of_algebraMap_eq fun z ↦ by
    change algebraMap O' (FractionRing O') (algebraMap ℤ_[ℓ] O' z) = fQ (algebraMap ℤ_[ℓ] ℚ_[ℓ] z)
    exact (IsFractionRing.lift_algebraMap (A := ℤ_[ℓ]) (K := ℚ_[ℓ])
      (g := (algebraMap O' (FractionRing O')).comp (algebraMap ℤ_[ℓ] O'))
      ((IsFractionRing.injective O' (FractionRing O')).comp hinjZ) z).symm
  have : Algebra.IsAlgebraic ℚ_[ℓ] (FractionRing O') := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨a, b, hb_mem, rfl⟩ := IsFractionRing.div_surjective (A := O') y
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
    obtain ⟨q, hc0, hqeval⟩ := exists_poly_coeff_zero_ne_zero hb0
    obtain ⟨r, hr⟩ : X ∣ (q - C (q.coeff 0)) := Polynomial.X_dvd_iff.mpr (by simp)
    have hbr : b * aeval b r = -(algebraMap ℤ_[ℓ] O' (q.coeff 0)) := by
      have : aeval b (q - C (q.coeff 0)) = aeval b (X * r) := congrArg (aeval b) hr
      rw [map_sub, hqeval, zero_sub, aeval_C, map_mul, aeval_X] at this; exact this.symm
    have hc0Q : algebraMap ℤ_[ℓ] ℚ_[ℓ] (q.coeff 0) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])).mpr hc0
    have hinv : algebraMap O' (FractionRing O') a / algebraMap O' (FractionRing O') b =
        (-(algebraMap ℤ_[ℓ] ℚ_[ℓ] (q.coeff 0))⁻¹) •
          algebraMap O' (FractionRing O') (a * aeval b r) := by
      have hbnz : algebraMap O' (FractionRing O') b ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective O' (FractionRing O'))).mpr hb0
      rw [div_eq_iff hbnz, Algebra.smul_def, map_mul]
      calc algebraMap O' (FractionRing O') a
          = algebraMap ℚ_[ℓ] (FractionRing O') (-((algebraMap ℤ_[ℓ] ℚ_[ℓ] (q.coeff 0))⁻¹) *
              (-(algebraMap ℤ_[ℓ] ℚ_[ℓ] (q.coeff 0)))) * algebraMap O' (FractionRing O') a := by
            rw [neg_mul_neg, inv_mul_cancel₀ hc0Q, map_one, one_mul]
        _ = algebraMap ℚ_[ℓ] (FractionRing O') (-(algebraMap ℤ_[ℓ] ℚ_[ℓ] (q.coeff 0))⁻¹) *
            (algebraMap O' (FractionRing O') a *
              algebraMap O' (FractionRing O') (b * aeval b r)) := by
            have hq_eq : algebraMap ℚ_[ℓ] (FractionRing O') (-(algebraMap ℤ_[ℓ] ℚ_[ℓ] (q.coeff 0))) =
                algebraMap O' (FractionRing O') (b * aeval b r) := by
              rw [map_neg, ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (FractionRing O'),
                IsScalarTower.algebraMap_apply ℤ_[ℓ] O' (FractionRing O'), ← map_neg, ← hbr]
            rw [map_mul, hq_eq]; ring
        _ = _ := by rw [map_mul]; ring
    rw [hinv]
    have hInt : IsIntegral ℚ_[ℓ] (algebraMap O' (FractionRing O') (a * aeval b r)) :=
      ((Algebra.IsIntegral.isIntegral (R := ℤ_[ℓ]) (a * aeval b r)).map
        (IsScalarTower.toAlgHom ℤ_[ℓ] O' (FractionRing O'))).tower_top
    exact (IsIntegral.smul _ hInt).isAlgebraic
  let jK : FractionRing O' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := IsAlgClosed.lift
  let j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ :=
    { toRingHom := jK.toRingHom.comp (algebraMap O' (FractionRing O'))
      commutes' := fun z ↦ by
        change jK (algebraMap O' (FractionRing O') (algebraMap ℤ_[ℓ] O' z)) =
          algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) z
        rw [← IsScalarTower.algebraMap_apply ℤ_[ℓ] O' (FractionRing O'),
          IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (FractionRing O'), jK.commutes,
          ← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)] }
  let T : Set (FractionRing O') := algebraMap O' (FractionRing O') '' S
  let K₀ : Subfield (FractionRing O') := Subfield.closure T
  have : Countable K₀ := by
    let F : ℕ → Set (FractionRing O') := fun n ↦ Nat.rec (({0, 1} : Set _) ∪ T)
      (fun _ A ↦ A ∪ Set.image2 (· + ·) A A ∪ (Neg.neg '' A) ∪ Set.image2 (· * ·) A A ∪ (Inv.inv '' A)) n
    have hFc : ∀ n, (F n).Countable := fun n ↦ by
      induction n with
      | zero => exact ((Set.countable_singleton 0).union (Set.countable_singleton 1)).union (hS.image _)
      | succ n ih => exact (((ih.union (ih.image2 ih _)).union (ih.image _)).union (ih.image2 ih _)).union (ih.image _)
    have hFm : ∀ {m n}, m ≤ n → F m ⊆ F n := fun {m n} hmn ↦ by
      induction hmn with
      | refl => exact Set.Subset.rfl
      | @step k _ ih => exact ih.trans fun x hx ↦ Or.inl (Or.inl (Or.inl (Or.inl hx)))
    let U : Subfield (FractionRing O') :=
      { carrier := ⋃ n, F n
        zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl rfl)⟩
        one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inr rfl)⟩
        add_mem' := fun hx hy ↦ by
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
          exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hFm (le_max_left m n) hm, _, hFm (le_max_right m n) hn, rfl⟩)))⟩
        neg_mem' := fun hx ↦ by obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨m + 1, Or.inl (Or.inl (Or.inr ⟨_, hm, rfl⟩))⟩
        mul_mem' := fun hx hy ↦ by
          obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
          exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inr ⟨_, hFm (le_max_left m n) hm, _, hFm (le_max_right m n) hn, rfl⟩)⟩
        inv_mem' := fun {x} hx ↦ by obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx; exact Set.mem_iUnion.mpr ⟨m + 1, Or.inr ⟨_, hm, rfl⟩⟩ }
    have hle : (K₀ : Set (FractionRing O')) ⊆ (U : Set (FractionRing O')) :=
      Subfield.closure_le.mpr fun x hx ↦ Set.mem_iUnion.mpr ⟨0, Or.inr hx⟩
    exact ((Set.countable_iUnion hFc).mono hle).to_subtype
  let : Algebra K₀ (PadicAlgCl ℓ) := (jK.toRingHom.comp K₀.subtype).toAlgebra
  let σ : K₀ →+* ℂ := (IsFractionRing.lift hι).comp K₀.subtype
  obtain ⟨φ, hφ⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap ℓ (PadicAlgCl ℓ) σ
  refine ⟨j, ⟨φ.symm⟩, fun x hx ↦ ?_⟩
  have hxK : algebraMap O' (FractionRing O') x ∈ K₀ := Subfield.subset_closure ⟨x, hx, rfl⟩
  have h1 := hφ ⟨algebraMap O' (FractionRing O') x, hxK⟩
  have h2 : φ (j x) = ι x := by
    have h1' : φ (jK (algebraMap O' (FractionRing O') x)) =
        IsFractionRing.lift hι (algebraMap O' (FractionRing O') x) := h1
    rwa [IsFractionRing.lift_algebraMap] at h1'
  exact φ.symm_apply_eq.mpr h2.symm

/-- `IsAdicContinuousRep ρ` implies `Continuous (map j ∘ ρ)` for `j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ`. -/
theorem continuous_of_isAdicContinuousRep_aux {ℓ : ℕ} [New.ThePrime ℓ]
    {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hcont : IsAdicContinuousRep ρ) :
    Continuous ((Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ) := by
  obtain ⟨π, hπ, _, hπ_lt⟩ := exists_uniformizer_norm_lt_one j
  let r : Gal(New.Ω/F) →* GL (Fin 2) (PadicAlgCl ℓ) :=
    (Matrix.GeneralLinearGroup.map j.toRingHom).comp ρ
  have hval_cont : Continuous (fun g : Gal(New.Ω/F) ↦ (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) := by
    refine continuous_matrix fun i k ↦ ?_
    rw [continuous_iff_continuousAt]; intro g₀
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hπ_lt
    let U : Set Gal(New.Ω/F) :=
      {h | ∀ a b : Fin 2, (ρ h : Matrix (Fin 2) (Fin 2) O') a b -
        (1 : Matrix (Fin 2) (Fin 2) O') a b ∈ IsLocalRing.maximalIdeal O' ^ n}
    have hnhds : (fun g ↦ g₀⁻¹ * g) ⁻¹' U ∈ 𝓝 g₀ :=
      ((hcont n).preimage (continuous_const_mul g₀⁻¹)).mem_nhds (by simp)
    refine Filter.mem_of_superset hnhds fun g hg ↦ ?_
    change dist ((r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i k)
      ((r g₀ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i k) < ε
    rw [dist_eq_norm]
    let h := g₀⁻¹ * g
    have hmul : (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) -
        (r g₀ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) =
        (r g₀ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) *
          ((r h : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) - 1) := by
      rw [mul_sub, mul_one, ← Units.val_mul, ← map_mul]; simp [h]
    change ‖((r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) -
      (r g₀ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) i k‖ < ε
    rw [hmul, Matrix.mul_apply]
    refine (norm_sum_le_of_forall _ _ (pow_nonneg (norm_nonneg _) n) fun m _ ↦ ?_).trans_lt hn
    have hsub : ((r h : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) - 1) m k =
        j ((ρ h : Matrix (Fin 2) (Fin 2) O') m k - (1 : Matrix (Fin 2) (Fin 2) O') m k) := by
      simp only [r, MonoidHom.comp_apply, Matrix.sub_apply, Matrix.one_apply, map_sub]
      change j ((ρ h : Matrix (Fin 2) (Fin 2) O') m k) - _ = _; split_ifs <;> simp
    have h0 : (r g₀ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) i m =
        j ((ρ g₀ : Matrix (Fin 2) (Fin 2) O') i m) := rfl
    rw [h0, hsub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (padicAlgHom_norm_le_one j _)).trans
      ((mem_maximalIdeal_pow_iff_norm_le j hπ hπ_lt n _).mp (hg m k))
  rw [Units.continuous_iff]
  refine ⟨hval_cont, ?_⟩
  change Continuous fun g : Gal(New.Ω/F) ↦
    (((r g)⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))
  have hinv_eq : (fun g : Gal(New.Ω/F) ↦
      (((r g)⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) =
      (fun g : Gal(New.Ω/F) ↦ (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∘ Inv.inv := by
    ext g i k; simp [← map_inv]
  rw [hinv_eq]
  exact hval_cont.comp continuous_inv

end Lib.HilbertGalois.Rational
