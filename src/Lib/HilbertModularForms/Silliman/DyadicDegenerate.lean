module

public import Lib.BrumerStark.DyadicEq.InertiaNorm
public import Lib.BrumerStark.Interface.HilbertModularFormInterface
import Lib.BrumerStark.Core.TrivialZeroFree
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.LFunctions.Factorization
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Dyadic Degenerate Cases, Non-Zerodivisors, and `BS2 Lemma 5.1` Lifting Arithmetic

Proves degenerate `D.τ = 1` branches, the non-zerodivisor half of `DyadicPowerTwoProp`, and the
`p`-adic exponent lifting arithmetic of `BS2 Lemma 5.1`:

1. **Degenerate `D.τ = 1` branches:** `dyadicHiRingOver_subsingleton_of_tau_eq_one`,
   `dyadicPowerTwo_of_tau_eq_one`, and `dyadicEisCuspCongruence_of_tau_eq_one`.
2. **Non-zerodivisor half of `DyadicPowerTwoProp`:** for any `DyadicData` and `Θ_sharp` with
   `IsStickelbergerSharpT F H D.S D.T Θ_sharp`, `algebraMap Θ_sharp ∈ (dyadicHiRing F H D.τ)⁰`,
   hence every `x` satisfying `2^g * x = algebraMap Θ_sharp` automatically lies in
   `(dyadicHiRing F H D.τ)⁰` (and similarly in `dyadicHiRingOver F H O₀ D.τ`).
3. **`BS2 Lemma 5.1` `p`-adic lifting arithmetic:**
   `(1 + p^a y)^{p^M} ≡ 1 (mod p^{a + M})` for `a ≥ 1` in any commutative ring (covering `p = 2,
   a ≥ 2` and odd `p, a ≥ 1`), `∀ u : ℤ_[2]ˣ, u^{2^{m+1}} - 1 ∈ Ideal.span {2^m}`, and the
   odd-prime analogue `∀ u : ℤ_[p]ˣ, u^{(p-1)p^m} - 1 ∈ Ideal.span {p^{m+1}}`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory Lib.BrumerStark Lib.HilbertModularForms
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors IsMulCommutative

namespace Lib.HilbertModularForms.Silliman

/-! ### 1. Degenerate `D.τ = 1` branches -/

section Degenerate

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Edge case `D.τ = 1`: `dyadicHiRingOver F H O₀ D.τ` is a subsingleton for every `O₀`. -/
theorem dyadicHiRingOver_subsingleton_of_tau_eq_one (D : DyadicData F H) (O₀ : Type) [CommRing O₀]
    (hτ : D.τ = 1) : Subsingleton (dyadicHiRingOver F H O₀ D.τ) := by
  refine Ideal.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)
  simp [annihilatorIdeal, hτ, ← MonoidAlgebra.one_def]

/-- Degenerate `D.τ = 1` branch of Contract `#7(c)` (`DyadicPowerTwoProp`). -/
theorem dyadicPowerTwo_of_tau_eq_one (D : DyadicData F H) (hτ : D.τ = 1)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    ∃ x : dyadicHiRing F H D.τ,
      (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * x =
        algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp ∧
      x ∈ (dyadicHiRing F H D.τ)⁰ := by
  have : Subsingleton (dyadicHiRing F H D.τ) := D.dyadicHiRing_subsingleton_of_tau_eq_one hτ
  exact ⟨0, Subsingleton.elim _ _,
    mem_nonZeroDivisors_iff.mpr ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- Degenerate `D.τ = 1` branch of Contract `#7(b₂)` (`DyadicEisCuspCongruenceProp`). -/
theorem dyadicEisCuspCongruence_of_tau_eq_one (D : DyadicData F H) (hτ : D.τ = 1)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)) (P : PolarizationData F)
    (𝔠 : (Ideal (𝓞 F))⁰) (hadm : IsAdmissibleModulus F H (narrowRayModulus 𝔠)) :
    ∃ (O₀ : Type) (_ : CommRing O₀) (_ : IsDomain O₀) (_ : IsDiscreteValuationRing O₀)
      (_ : Algebra ℤ_[2] O₀), Module.Finite ℤ_[2] O₀ ∧
      ∀ x : dyadicHiRingOver F H O₀ D.τ,
        (2 : dyadicHiRingOver F H O₀ D.τ) ^ Module.finrank ℚ F * x =
          algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O₀ D.τ) Θ_sharp →
        ∃ k : ℕ, Odd k ∧ 3 ≤ k ∧
          (∀ u : ℤ_[2]ˣ, algebraMap ℤ_[2] (dyadicHiRingOver F H O₀ D.τ)
            ((u : ℤ_[2]) ^ (k - 1) - 1) ∈ Ideal.span {x}) ∧
          ∃ Fk ∈ cuspFormsOverChar P k (wkLevel 𝔠 D.T ∅ .one) (dyadicHiRingOver F H O₀ D.τ)
              (wkChar 𝔠 D.T ∅ .one (canonicalHMFChar hadm (dyadicHiRingOver F H O₀ D.τ))),
            QExpansion.CoeffModEq (Ideal.span {x}) Fk
              (coeffQExp (wkCoeff 1 𝔠 D.T ∅
                (canonicalHMFChar hadm (dyadicHiRingOver F H O₀ D.τ)) .one)) := by
  have : Subsingleton (dyadicHiRingOver F H ℤ_[2] D.τ) :=
    D.dyadicHiRing_subsingleton_of_tau_eq_one hτ
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x _ ↦ ⟨3, ⟨1, rfl⟩, le_rfl, fun u ↦ ?_, 0, Submodule.zero_mem _, fun 𝔪 ↦ ?_⟩⟩
  · rw [Subsingleton.elim (algebraMap ℤ_[2] (dyadicHiRingOver F H ℤ_[2] D.τ) _) (0 : dyadicHiRingOver F H ℤ_[2] D.τ)]
    exact Ideal.zero_mem _
  · rw [Subsingleton.elim ((0 : QExpansion F (dyadicHiRingOver F H ℤ_[2] D.τ)).coeff 𝔪 - _) 0]
    exact Ideal.zero_mem _

end Degenerate

/-! ### 2. Non-zerodivisor half of `DyadicPowerTwoProp` -/

section NonZeroDivisor

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Every odd character `χ` of `Gal(H/F)` with `χ(D.τ) ≠ 1` is ramified at every prime `v ∈ D.S`
(since `D.τ` lies in every inertia group above `2`), hence `L_{D.S, D.T}(χ, 0) ≠ 0`. -/
theorem smoothedLValueT_ne_zero_of_odd_of_tau_ne_one (D : DyadicData F H)
    {χ : (H ≃ₐ[F] H) →* ℂˣ} (hχ_odd : χ (cmConjAut F H) = -1) (hχ_τ : χ D.τ ≠ 1) :
    smoothedLValueT F H D.S D.T χ ≠ 0 := by
  classical
  rw [smoothedLValueT_ne_zero_iff_of_odd D.S D.T hχ_odd]
  intro v hv
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  let w : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQlo
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt F w.asIdeal w.ne_bot
  have heq : galCharToHecke F H χ = New.Tower.galCharToHecke F H χ := by ext c; rfl
  have hc : (if (galCharToHecke F H χ).IsUnramifiedAt v then
        (galCharToHecke F H χ).localValue v else 0) =
      if w.asIdeal.inertia (H ≃ₐ[F] H) ≤ χ.ker then (χ σ : ℂ) else 0 := by
    convert (New.Tower.alpogeCoeff_asIdeal_eq (New.Tower.galCharToHecke F H χ)
      (New.Tower.galCharToHecke_isFiniteOrder F H χ) v).symm.trans
      (New.Tower.galCharToHecke_coeff_eq χ v w hσ) using 2 <;> simp [heq]
  have hQ2 : (2 : 𝓞 H) ∈ Q := by
    rw [← map_ofNat (algebraMap (𝓞 F) (𝓞 H)) 2, ← Ideal.mem_comap, ← Ideal.under_def, ← hQlo.over]
    exact D.hS_two v hv
  have hτ_inert : D.τ ∈ w.asIdeal.inertia (H ≃ₐ[F] H) := Ideal.mem_inertia.mpr fun a ↦ by
    rw [show D.τ • a = RingOfIntegers.mapRingEquiv D.τ.toRingEquiv a from
      RingOfIntegers.coe_injective (NumberField.algebraMap_smul_eq_apply D.τ a)]
    exact D.hτ Q hQp hQ2 a
  have hnot : ¬ w.asIdeal.inertia (H ≃ₐ[F] H) ≤ χ.ker := fun hle ↦ hχ_τ (hle hτ_inert)
  simp [hc, hnot]

private lemma zpow_eq_pow_nat' {G : Type*} [Group G] [Finite G] (g : G) (k : ℤ) :
    ∃ m : ℕ, g ^ m = g ^ k := by
  refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
  have hpos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr (orderOf_pos g)
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hpos.ne')]
  conv_rhs => rw [← Int.mul_ediv_add_emod k (orderOf g : ℤ), zpow_add, zpow_mul, zpow_natCast,
    pow_orderOf_eq_one, one_zpow, one_mul]

/-- For every high-level cyclotomic component `j ∈ D.hiRange`, `D.compMonoidHom j hj D.τ ≠ 1`. -/
theorem dyadicData_compMonoidHom_tau_ne_one (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    D.compMonoidHom j hj D.τ ≠ 1 := by
  intro hτ_eq
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (D.zpowers_tau_eq_zpowers_gamma_pow ▸ Subgroup.mem_zpowers (D.γ ^ (2 ^ D.inertiaLevel)))
  obtain ⟨m, hm⟩ := zpow_eq_pow_nat' D.τ k
  have hpow_r : (AdjoinRoot.root (dyadicCyclotomicPoly j)) ^ (2 ^ D.inertiaLevel) = 1 := by
    rw [← D.compMonoidHom_gamma j hj, ← map_pow, ← hk, ← hm, map_pow, hτ_eq, one_pow]
  have hsplit : 2 ^ (j - 1) = 2 ^ D.inertiaLevel * 2 ^ (j - 1 - D.inertiaLevel) := by
    have := (Finset.mem_Ioc.mp hj).1; rw [← pow_add]; congr 1; omega
  have hneg1 : (-1 : dyadicCompRing j) = 1 := by
    rw [← root_pow_half_eq_neg_one j, hsplit, pow_mul, hpow_r, one_pow]
  have h2 : algebraMap ℤ_[2] (dyadicCompRing j) 2 = 0 := by
    rw [map_ofNat]; linear_combination -hneg1
  have : FaithfulSMul ℤ_[2] (dyadicCompRing j) :=
    AdjoinRoot.faithfulSMul_of_monic_of_degree_pos (dyadicCyclotomicPoly_monic j)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [dyadicCyclotomicPoly_natDegree]; positivity))
  exact (by norm_num : (2 : ℤ_[2]) ≠ 0)
    (FaithfulSMul.algebraMap_injective ℤ_[2] _ (h2.trans (map_zero _).symm))

/-- On every high-level component `j ∈ D.hiRange`, `Θ_sharp` has nonzero image in `R_{Φ_j}`. -/
theorem dyadicHiRingToComp_algebraMap_theta_ne_zero (D : DyadicData F H)
    {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)} (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    {j : ℕ} (hj : j ∈ D.hiRange) :
    D.dyadicHiRingToComp j hj
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp) ≠ 0 := by
  have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
  let _ : IsDomain (dyadicCompRing j) := isDomain_dyadicCompRing hj1
  let _ : IsDiscreteValuationRing (dyadicCompRing j) := isDiscreteValuationRing_dyadicCompRing hj1
  have : Module.Finite ℤ_[2] (dyadicCompRing j) := (dyadicCyclotomicPoly_monic j).finite_adjoinRoot
  obtain ⟨eℂ⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := 2) (dyadicCompRing j)
  let ι : dyadicCompRing j →+* ℂ :=
    eℂ.toRingHom.comp ((algebraMap (FractionRing (dyadicCompRing j)) _).comp
      (algebraMap (dyadicCompRing j) (FractionRing (dyadicCompRing j))))
  have hι_inj : Function.Injective ι :=
    eℂ.injective.comp ((algebraMap (FractionRing (dyadicCompRing j)) _).injective.comp
      (IsFractionRing.injective (dyadicCompRing j) (FractionRing (dyadicCompRing j))))
  let χ : (H ≃ₐ[F] H) →* ℂˣ := (ι.toMonoidHom.comp (D.compMonoidHom j hj)).toHomUnits
  have hχ_odd : χ (cmConjAut F H) = -1 := Units.ext <| by
    simp [χ, D.compMonoidHom_cmConjAut j hj]
  have hχ_τ : χ D.τ ≠ 1 := fun h1 ↦ dyadicData_compMonoidHom_tau_ne_one D hj <|
    hι_inj <| by simpa [χ] using congrArg Units.val h1
  have heval : ∀ θ : MonoidAlgebra ℤ (H ≃ₐ[F] H),
      ι (D.dyadicHiRingToComp j hj
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) θ)) =
        ∑ σ : H ≃ₐ[F] H, (θ.coeff σ : ℂ) * (χ σ : ℂ) := fun θ ↦ by
    induction θ using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, add_mul,
        Finset.sum_add_distrib, ha, hb]
    | single σ r =>
      have h1 : D.dyadicHiRingToComp j hj
          (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ)
            (MonoidAlgebra.single σ r)) = (r : dyadicCompRing j) * D.compMonoidHom j hj σ := by
        change D.dyadicHiRingToComp j hj (Ideal.Quotient.mk _ (Ideal.Quotient.mk _
          (MonoidAlgebra.mapRingHom _ (Int.castRingHom ℤ_[2]) (MonoidAlgebra.single σ r)))) = _
        rw [MonoidAlgebra.mapRingHom_single]
        change MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (H ≃ₐ[F] H) (D.compMonoidHom j hj)
          (MonoidAlgebra.single σ (r : ℤ_[2])) = _
        rw [MonoidAlgebra.lift_single, Algebra.smul_def, map_intCast]
      rw [h1, map_mul, map_intCast, Finset.sum_eq_single σ]
      · simp [χ]
      · intro τ _ hne; simp [MonoidAlgebra.coeff_single, hne]
      · intro hmem; exact absurd (Finset.mem_univ σ) hmem
  intro h0
  have hL0 : smoothedLValueT F H D.S D.T χ = 0 := by
    rw [← hΘ χ, ← heval Θ_sharp, h0, map_zero]
  exact smoothedLValueT_ne_zero_of_odd_of_tau_ne_one D hχ_odd hχ_τ hL0

/-- **Non-zerodivisor half of `(c)`:** `algebraMap Θ_sharp` is always a non-zerodivisor in
`dyadicHiRing F H D.τ` (vacuously for `D.τ = 1`, and via `dyadicHiRingPiMap_injective` for
`D.τ ≠ 1`). -/
theorem dyadicHiRing_algebraMap_theta_mem_nonZeroDivisors (D : DyadicData F H)
    {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)} (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp) :
    algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp ∈
      (dyadicHiRing F H D.τ)⁰ := by
  have hcomp : ∀ y : dyadicHiRing F H D.τ,
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp * y = 0 →
        y = 0 := fun y hy ↦ by
    apply D.dyadicHiRingPiMap_injective
    rw [map_zero]
    ext ⟨j, hj⟩
    have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
    let _ : IsDomain (dyadicCompRing j) := isDomain_dyadicCompRing hj1
    have hmul : D.dyadicHiRingToComp j hj
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp) *
        D.dyadicHiRingToComp j hj y = 0 := by
      rw [← map_mul, hy, map_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (dyadicHiRingToComp_algebraMap_theta_ne_zero D hΘ hj)
  exact mem_nonZeroDivisors_iff.mpr ⟨hcomp, fun y hy ↦ hcomp y (mul_comm y _ ▸ hy)⟩

/-- **Automatic non-zerodivisor criterion for `(c)`:** any `x : dyadicHiRing F H D.τ` with
`2 ^ [F : ℚ] * x = algebraMap Θ_sharp` is automatically a non-zerodivisor in
`dyadicHiRing F H D.τ`. -/
theorem dyadicHiRing_mem_nonZeroDivisors_of_two_pow_mul_eq (D : DyadicData F H)
    {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)} (hΘ : IsStickelbergerSharpT F H D.S D.T Θ_sharp)
    {x : dyadicHiRing F H D.τ}
    (hx : (2 : dyadicHiRing F H D.τ) ^ Module.finrank ℚ F * x =
      algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) Θ_sharp) :
    x ∈ (dyadicHiRing F H D.τ)⁰ := by
  have hθ := dyadicHiRing_algebraMap_theta_mem_nonZeroDivisors D hΘ
  rw [← hx] at hθ
  exact (mul_mem_nonZeroDivisors.mp hθ).2

end NonZeroDivisor

/-! ### 3. `p`-adic exponent lifting arithmetic (`BS2 Lemma 5.1`) -/

section PadicLifting

/-- One-step binomial lifting in any commutative ring: if `p^a ∣ x - 1` with `a ≥ 1`, then
`p^(a + 1) ∣ x^p - 1` (valid for all `p : ℕ`, including `p = 2`). -/
theorem pow_sub_one_dvd_of_dvd_sub_one {A : Type*} [CommRing A] {p a : ℕ} (ha : 1 ≤ a) {x : A}
    (hx : (p : A) ^ a ∣ x - 1) : (p : A) ^ (a + 1) ∣ x ^ p - 1 := by
  obtain ⟨y, hy⟩ := hx
  have hxeq : x = (p : A) ^ a * y + 1 := eq_add_of_sub_eq hy
  rw [hxeq, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun j _ ↦ ?_
  rcases j with _ | j
  · simp only [zero_add, Nat.choose_one_right, pow_succ]
    exact ⟨y, by ring⟩
  · have hle : a + 1 ≤ a * (j + 1 + 1) := by nlinarith
    have hdvd : (p : A) ^ (a + 1) ∣ (p : A) ^ (a * (j + 1 + 1)) := pow_dvd_pow (p : A) hle
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _

/-- Inductive `p`-adic exponent lifting in any commutative ring: if `p^a ∣ x - 1` with `a ≥ 1`,
then `p^(a + M) ∣ x^(p^M) - 1`. -/
theorem pow_prime_pow_sub_one_dvd {A : Type*} [CommRing A] {p a : ℕ} (ha : 1 ≤ a) (M : ℕ) {x : A}
    (hx : (p : A) ^ a ∣ x - 1) : (p : A) ^ (a + M) ∣ x ^ (p ^ M) - 1 := by
  induction M with
  | zero => simpa using hx
  | succ M ih =>
    rw [pow_succ, pow_mul, ← Nat.add_assoc]
    exact pow_sub_one_dvd_of_dvd_sub_one (by omega) ih

/-- Explicit `p = 2, a ≥ 2` specialization of `BS2 Lemma 5.1`:
`2^(a + M) ∣ (1 + 2^a * y)^(2^M) - 1`. -/
theorem one_add_two_pow_pow_two_pow_sub_one_dvd {A : Type*} [CommRing A] {a : ℕ} (ha : 2 ≤ a)
    (M : ℕ) (y : A) :
    (2 : A) ^ (a + M) ∣ (1 + (2 : A) ^ a * y) ^ (2 ^ M) - 1 :=
  pow_prime_pow_sub_one_dvd (by omega) M ⟨y, by ring⟩

/-- Explicit odd-`p, a ≥ 1` specialization: `p^(a + M) ∣ (1 + p^a * y)^(p^M) - 1`. -/
theorem one_add_pow_pow_prime_pow_sub_one_dvd {A : Type*} [CommRing A] {p a : ℕ} (ha : 1 ≤ a)
    (M : ℕ) (y : A) :
    (p : A) ^ (a + M) ∣ (1 + (p : A) ^ a * y) ^ (p ^ M) - 1 :=
  pow_prime_pow_sub_one_dvd ha M ⟨y, by ring⟩

/-- Every `2`-adic unit satisfies `2 ∣ u - 1` in `ℤ_[2]`. -/
theorem two_dvd_padicInt_unit_sub_one (u : ℤ_[2]ˣ) : (2 : ℤ_[2]) ∣ (u : ℤ_[2]) - 1 := by
  have hu_ne : PadicInt.toZMod (u : ℤ_[2]) ≠ 0 := by
    intro h0
    have hmem : (u : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      rwa [← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact (IsLocalRing.mem_maximalIdeal (u : ℤ_[2])).mp hmem u.isUnit
  have hu1 : PadicInt.toZMod (u : ℤ_[2]) = 1 :=
    (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ hu_ne
  have hker : (u : ℤ_[2]) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := 2)) := by
    rw [RingHom.mem_ker, map_sub, map_one, hu1, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
  simpa using hker

/-- For every `m : ℕ` and every `u : ℤ_[2]ˣ`, `u^(2^(m + 1)) - 1 ∈ Ideal.span {2^m}` in `ℤ_[2]`. -/
theorem padicInt_two_unit_pow_sub_one_mem_span (m : ℕ) (u : ℤ_[2]ˣ) :
    (u : ℤ_[2]) ^ (2 ^ (m + 1)) - 1 ∈ Ideal.span {(2 : ℤ_[2]) ^ m} := by
  rw [Ideal.mem_span_singleton]
  have h1 : (2 : ℤ_[2]) ^ 1 ∣ (u : ℤ_[2]) - 1 := by
    simpa using two_dvd_padicInt_unit_sub_one u
  have hlift : (2 : ℤ_[2]) ^ (1 + (m + 1)) ∣ (u : ℤ_[2]) ^ (2 ^ (m + 1)) - 1 :=
    pow_prime_pow_sub_one_dvd le_rfl (m + 1) h1
  exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (by omega)) hlift

/-- For any prime `p`, every `m : ℕ`, and every `u : ℤ_[p]ˣ`,
`u^((p - 1) * p^m) - 1 ∈ Ideal.span {p^(m + 1)}` in `ℤ_[p]`. -/
theorem padicInt_unit_pow_sub_one_mem_span {p : ℕ} [Fact p.Prime] (m : ℕ) (u : ℤ_[p]ˣ) :
    (u : ℤ_[p]) ^ ((p - 1) * p ^ m) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ (m + 1)} := by
  rw [Ideal.mem_span_singleton, pow_mul]
  have hu_ne : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 := by
    intro h0
    have hmem : (u : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rwa [← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact (IsLocalRing.mem_maximalIdeal (u : ℤ_[p])).mp hmem u.isUnit
  have hu_pow : PadicInt.toZMod ((u : ℤ_[p]) ^ (p - 1)) = 1 := by
    rw [map_pow]
    exact ZMod.pow_card_sub_one_eq_one hu_ne
  have hker : (u : ℤ_[p]) ^ (p - 1) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
    rw [RingHom.mem_ker, map_sub, map_one, hu_pow, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hker
  have h1 : (p : ℤ_[p]) ^ 1 ∣ (u : ℤ_[p]) ^ (p - 1) - 1 := by simpa using hker
  simpa [add_comm] using pow_prime_pow_sub_one_dvd le_rfl m h1

/-- Transfer helper for `BS2 Theorem 5.2` / `DyadicEisCuspCongruenceProp`: if `2^m ∈ Ideal.span {x}`
in a `ℤ_[2]`-algebra `R` and `2^(m + 1) ∣ d`, then `algebraMap ℤ_[2] R (u^d - 1) ∈ Ideal.span {x}`
for every `u : ℤ_[2]ˣ`. -/
theorem algebraMap_padicInt_two_unit_pow_sub_one_mem_span {R : Type*} [CommRing R]
    [Algebra ℤ_[2] R] {x : R} {m d : ℕ}
    (h2m : algebraMap ℤ_[2] R ((2 : ℤ_[2]) ^ m) ∈ Ideal.span {x})
    (hd : 2 ^ (m + 1) ∣ d) (u : ℤ_[2]ˣ) :
    algebraMap ℤ_[2] R ((u : ℤ_[2]) ^ d - 1) ∈ Ideal.span {x} := by
  obtain ⟨q, rfl⟩ := hd
  have hbase : (2 : ℤ_[2]) ^ m ∣ (u : ℤ_[2]) ^ (2 ^ (m + 1)) - 1 :=
    Ideal.mem_span_singleton.mp (padicInt_two_unit_pow_sub_one_mem_span m u)
  have hpow : (u : ℤ_[2]) ^ (2 ^ (m + 1)) - 1 ∣ ((u : ℤ_[2]) ^ (2 ^ (m + 1))) ^ q - 1 := by
    simpa using sub_dvd_pow_sub_pow ((u : ℤ_[2]) ^ (2 ^ (m + 1))) 1 q
  obtain ⟨c, hc⟩ := dvd_trans hbase hpow
  rw [pow_mul, hc, map_mul]
  exact Ideal.mul_mem_right _ _ h2m

end PadicLifting

end Lib.HilbertModularForms.Silliman
