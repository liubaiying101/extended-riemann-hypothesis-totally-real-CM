module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.Sheaves.Presheaf
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Normalized
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKBaseFormsAllCusps
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Galois Trace & `ZMod` Helpers for `p ≥ 5` Base Forms (`g = 1`)

Provides modular-form finite-sum `q`-expansion linearity, Galois trace integrality on
`CyclotomicField q ℚ`, character-power sums over `(ZMod p)ˣ`, and the cubic congruence bound
for `p ≥ 5`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField
  TauCeti UpperHalfPlane

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section GaloisTraceHelpers

lemma coe_sum_modularForm {N : ℕ} [NeZero N] {k : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    (⇑(∑ i ∈ s, f i) : ℍ → ℂ) = ∑ i ∈ s, (f i : ℍ → ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

lemma qExpansion_sum_modularForm {N : ℕ} [NeZero N] {k : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    qExpansion 1 (⇑(∑ i ∈ s, f i)) = ∑ i ∈ s, qExpansion 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [UpperHalfPlane.qExpansion_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map N) (f a)
      (∑ i ∈ s, f i)

lemma trace_cyclotomic_ringOfIntegers {q : ℕ} [NeZero q] (ιK : CyclotomicField q ℚ →+* ℂ)
    (x : 𝓞 (CyclotomicField q ℚ)) :
    ∃ z : ℤ,
      (∑ σ : CyclotomicField q ℚ ≃ₐ[ℚ] CyclotomicField q ℚ, ιK (σ (x : CyclotomicField q ℚ))) =
        (z : ℂ) ∧
      algebraMap ℤ (𝓞 (CyclotomicField q ℚ)) z =
        ∑ σ : CyclotomicField q ℚ ≃ₐ[ℚ] CyclotomicField q ℚ,
          NumberField.RingOfIntegers.mapAlgEquiv σ x := by
  let K := CyclotomicField q ℚ
  let O := 𝓞 K
  have : IsCyclotomicExtension {q} ℚ K := CyclotomicField.isCyclotomicExtension q ℚ
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {q} ℚ K
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {q} ℚ K
  have htr : algebraMap ℚ K (Algebra.trace ℚ K (x : K)) = ∑ σ : K ≃ₐ[ℚ] K, σ (x : K) :=
    trace_eq_sum_automorphisms (x : K)
  have hint_sum : IsIntegral ℤ (∑ σ : K ≃ₐ[ℚ] K, σ (x : K)) :=
    IsIntegral.sum _ fun σ _ ↦ (NumberField.RingOfIntegers.mapAlgEquiv σ x).2
  have hint_tr : IsIntegral ℤ (Algebra.trace ℚ K (x : K)) :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := K)).mp (htr ▸ hint_sum)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_tr
  have hz' : (z : ℚ) = Algebra.trace ℚ K (x : K) := hz
  have hsumK : ∑ σ : K ≃ₐ[ℚ] K, σ (x : K) = (z : K) := by
    rw [← htr, ← hz']; simp
  refine ⟨z, ?_, ?_⟩
  · have hmap := congrArg ιK hsumK
    rw [map_sum] at hmap
    simpa [map_intCast] using hmap
  · apply Subtype.ext
    calc ((algebraMap ℤ O z : O) : K) = (z : K) := rfl
      _ = ∑ σ : K ≃ₐ[ℚ] K, σ (x : K) := hsumK.symm
      _ = ((∑ σ : K ≃ₐ[ℚ] K, NumberField.RingOfIntegers.mapAlgEquiv σ x : O) : K) := by
            change _ = algebraMap O K (∑ σ : K ≃ₐ[ℚ] K, NumberField.RingOfIntegers.mapAlgEquiv σ x)
            rw [map_sum]; rfl

lemma zmod_prime_sum_eq_sum_units {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ZMod p → M) (hf0 : f 0 = 0) :
    ∑ a : ZMod p, f a = ∑ u : (ZMod p)ˣ, f (u : ZMod p) := by
  classical
  have hsplit : ∑ a : ZMod p, f a = f 0 + ∑ a ∈ Finset.univ.erase (0 : ZMod p), f a := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  rw [hsplit, hf0, zero_add]
  symm
  refine Finset.sum_bij (fun u _ ↦ (u : ZMod p))
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
    (fun _ _ _ _ hab ↦ Units.ext hab)
    (fun a ha ↦ ⟨(Ne.isUnit (Finset.mem_erase.mp ha).1).unit, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

lemma zmod_units_sum_zpow {p : ℕ} [Fact p.Prime] (k : ℤ) :
    ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ k : ZMod p) =
      if ((p - 1 : ℕ) : ℤ) ∣ k then (-1 : ZMod p) else 0 := by
  have hp : p.Prime := Fact.out
  split_ifs with hdiv
  · have h1 : ∀ u : (ZMod p)ˣ, (u : ZMod p) ^ k = 1 := fun u ↦ by
      obtain ⟨t, rfl⟩ := hdiv
      rw [zpow_mul, zpow_natCast, ZMod.pow_card_sub_one_eq_one u.ne_zero, one_zpow]
    rw [Finset.sum_congr rfl fun u _ ↦ h1 u, Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, Nat.totient_prime hp, nsmul_eq_mul, mul_one,
      Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
      rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hg_ne : (g : ZMod p) ^ k ≠ 1 := fun h1 ↦ by
      have hgu : g ^ k = 1 := Units.ext (by simpa [Units.val_zpow_eq_zpow_val] using h1)
      rw [← orderOf_dvd_iff_zpow_eq_one, hord] at hgu
      exact hdiv hgu
    let S : ZMod p := ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k
    have hmul : (g : ZMod p) ^ k * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      calc ∑ u : (ZMod p)ˣ, (g : ZMod p) ^ k * (u : ZMod p) ^ k
          = ∑ u : (ZMod p)ˣ, ((g * u : (ZMod p)ˣ) : ZMod p) ^ k := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Units.val_mul, mul_zpow]
        _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ k :=
              Equiv.sum_comp (Equiv.mulLeft g) (fun u : (ZMod p)ˣ ↦ (u : ZMod p) ^ k)
    have h0 : ((g : ZMod p) ^ k - 1) * S = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hg_ne)

lemma card_three_mul_sub_dvd_le_three {q : ℕ} (hq4 : 4 ≤ q) :
    (Finset.univ.filter fun s : Fin q ↦ (q : ℤ) ∣ 3 - 3 * (s.val : ℤ)).card ≤ 3 := by
  let S_cand : Finset (Fin q) := (Finset.univ : Finset (Fin 3)).image
    (fun j ↦ ⟨(1 + j.val * (q / 3)) % q, Nat.mod_lt _ (by omega)⟩)
  have hsub : (Finset.univ.filter fun s : Fin q ↦ (q : ℤ) ∣ 3 - 3 * (s.val : ℤ)) ⊆ S_cand := by
    intro s hs
    have hdiv : (q : ℤ) ∣ 3 - 3 * (s.val : ℤ) := (Finset.mem_filter.mp hs).2
    by_cases h3q : 3 ∣ q
    · obtain ⟨d, rfl⟩ := h3q
      have hd2 : 2 ≤ d := by omega
      have hdiv' : (d : ℤ) ∣ 1 - (s.val : ℤ) := by
        obtain ⟨t, ht⟩ := hdiv
        refine ⟨t, ?_⟩
        have h3 : (3 : ℤ) * ((d : ℤ) * t) = 3 * (1 - (s.val : ℤ)) := by
          calc (3 : ℤ) * ((d : ℤ) * t) = ((3 * d : ℕ) : ℤ) * t := by push_cast; ring
            _ = 3 - 3 * (s.val : ℤ) := ht.symm
            _ = 3 * (1 - (s.val : ℤ)) := by ring
        linarith
      obtain ⟨k, hk⟩ := hdiv'
      have hs_lt : (s.val : ℤ) < 3 * d := by exact_mod_cast s.isLt
      have hs_nn : (0 : ℤ) ≤ s.val := Int.natCast_nonneg _
      have hk_range : k = 0 ∨ k = -1 ∨ k = -2 := by
        have h1 : (d : ℤ) * k ≤ 1 := by linarith
        have h2 : -(3 * (d : ℤ)) + 2 ≤ (d : ℤ) * k := by linarith
        have hk_le : k ≤ 0 := by nlinarith
        have hk_ge : -2 ≤ k := by nlinarith
        omega
      have hdiv3 : (3 * d) / 3 = d := by omega
      rcases hk_range with rfl | rfl | rfl
      · refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, Fin.ext ?_⟩
        have hs1 : s.val = 1 := by omega
        simp [hs1, Nat.mod_eq_of_lt (by omega : 1 < 3 * d)]
      · refine Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, Fin.ext ?_⟩
        have hs1 : s.val = 1 + d := by omega
        simp [hs1, hdiv3, Nat.mod_eq_of_lt (by omega : 1 + d < 3 * d)]
      · refine Finset.mem_image.mpr ⟨2, Finset.mem_univ 2, Fin.ext ?_⟩
        have hs1 : s.val = 1 + 2 * d := by omega
        simp [hs1, hdiv3, Nat.mod_eq_of_lt (by omega : 1 + 2 * d < 3 * d)]
    · have hcop : IsCoprime (q : ℤ) 3 :=
        Int.isCoprime_iff_nat_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3q).symm
      have hdiv1 : (q : ℤ) ∣ 1 - (s.val : ℤ) :=
        hcop.dvd_of_dvd_mul_left (by simpa [mul_sub] using hdiv)
      obtain ⟨k, hk⟩ := hdiv1
      have hs_lt : (s.val : ℤ) < q := by exact_mod_cast s.isLt
      have hs_nn : (0 : ℤ) ≤ s.val := Int.natCast_nonneg _
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      have hs1 : s.val = 1 := by omega
      refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, Fin.ext ?_⟩
      simp [hs1, Nat.mod_eq_of_lt (by omega : 1 < q)]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

lemma cyclotomic_aut_pow_zeta {q : ℕ} [NeZero q]
    (ζu : (𝓞 (CyclotomicField q ℚ))ˣ)
    (hζ : IsPrimitiveRoot ((ζu : 𝓞 (CyclotomicField q ℚ)) : CyclotomicField q ℚ) q)
    (σ : CyclotomicField q ℚ ≃ₐ[ℚ] CyclotomicField q ℚ) :
    ∃ s : Fin q,
      NumberField.RingOfIntegers.mapAlgEquiv σ (ζu : 𝓞 (CyclotomicField q ℚ)) =
        (ζu : 𝓞 (CyclotomicField q ℚ)) ^ s.val := by
  have hpow1 : (σ ((ζu : 𝓞 (CyclotomicField q ℚ)) : CyclotomicField q ℚ)) ^ q = 1 := by
    rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨s, hslt, hs⟩ := hζ.eq_pow_of_pow_eq_one hpow1
  refine ⟨⟨s, hslt⟩, Subtype.ext ?_⟩
  calc ((NumberField.RingOfIntegers.mapAlgEquiv σ (ζu : 𝓞 (CyclotomicField q ℚ)) :
          𝓞 (CyclotomicField q ℚ)) : CyclotomicField q ℚ)
      = σ ((ζu : 𝓞 (CyclotomicField q ℚ)) : CyclotomicField q ℚ) := rfl
    _ = ((ζu : 𝓞 (CyclotomicField q ℚ)) : CyclotomicField q ℚ) ^ s := hs.symm
    _ = (((ζu : 𝓞 (CyclotomicField q ℚ)) ^ s : 𝓞 (CyclotomicField q ℚ)) :
          CyclotomicField q ℚ) := by push_cast; rfl

lemma zmod_units_pow_prime_sub_one {p : ℕ} (hp : p.Prime) (u : (ZMod p)ˣ) :
    u ^ (p - 1) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp] using
    pow_card_eq_one (x := u)

lemma largePrime_unit_img_mem {p : ℕ} (hp : p.Prime) {K : Type*} [Field K] [Algebra ℚ K]
    {O : Type*} [CommRing O] [Algebra O K] (ιK : K →+* ℂ) (σ : K ≃ₐ[ℚ] K)
    (f : (ZMod p)ˣ →* Oˣ) (u : (ZMod p)ˣ) {R : Subring ℂ}
    (hRq : ∀ ζ : ℂ, ζ ^ (p - 1) = 1 → ζ ∈ R) :
    ιK (σ (algebraMap O K ((f u : Oˣ) : O))) ∈ R := by
  refine hRq _ ?_
  have h1 : (f u : Oˣ) ^ (p - 1) = 1 := by
    rw [← map_pow, zmod_units_pow_prime_sub_one hp u, map_one]
  have h2 : algebraMap O K (((f u : Oˣ) : O) ^ (p - 1)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, h1, Units.val_one, map_one]
  simpa [← map_pow] using congrArg (fun x ↦ ιK (σ x)) h2

lemma largePrime_Gσ_mem_integralAtCusps {p N : ℕ} [Fact p.Prime] [NeZero N] (hpN : p ∣ N)
    {K : Type*} [Field K] [Algebra ℚ K] (ιK : K →+* ℂ)
    {O : Type*} [CommRing O] [Algebra O K] (φO : DirichletCharacter O p)
    (hφO_odd : φO (-1) = -1) (σ : K ≃ₐ[ℚ] K)
    (φσ : DirichletCharacter ℂ p) (hφσ_prim : φσ.IsPrimitive)
    (hφσ_def : ∀ a : ZMod p, φσ a = ιK (σ (algebraMap O K (φO a))))
    (G : ModularForm ((Gamma1 N).map (mapGL ℝ)) 3)
    (hG : G = ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hpN)
      (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := p)
        (1 : DirichletCharacter ℂ 1) φσ (le_refl 3) (by rw [one_mul])))
    (h0_mem : ∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (p - 1) = 1 → ζ ∈ R) →
      (6 * p : ℂ) * (qExpansion 1 G).coeff 0 ∈ R)
    {R : Subring ℂ} (hRp : ∀ ζ : ℂ, ζ ^ p = 1 → ζ ∈ R)
    (hRq : ∀ ζ : ℂ, ζ ^ (p - 1) = 1 → ζ ∈ R) :
    (6 * p : ℂ) • G ∈ TauCeti.ModularForm.integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) 3 := by
  have hp : p.Prime := Fact.out
  have hRφ (a : ZMod p) : φσ a ∈ R := by
    rw [hφσ_def a]
    by_cases hu : IsUnit a
    · obtain ⟨u, rfl⟩ := hu
      exact largePrime_unit_img_mem hp ιK σ φO.toUnitHom u hRq
    · rw [φO.map_nonunit hu, map_zero, map_zero, map_zero]; exact R.zero_mem
  have hdiv : ((6 * (p : ℤ) : ℤ) : ℂ) / (p : ℂ) ∈ R := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast; rw [mul_div_cancel_right₀ _ hp0]; exact natCast_mem R 6
  have hφ_odd : φσ (-1) = -1 := by
    rw [hφσ_def (-1), hφO_odd, map_neg, map_one, map_neg, map_one, map_neg, map_one]
  have h0 : (qExpansion 1 (((6 * (p : ℤ) : ℤ) : ℂ) •
      TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := p)
        (1 : DirichletCharacter ℂ 1) φσ (le_refl 3) (by rw [one_mul]))).coeff 0 ∈ R := by
    have heq : (qExpansion 1 (((6 * (p : ℤ) : ℤ) : ℂ) •
        TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := p)
          (1 : DirichletCharacter ℂ 1) φσ (le_refl 3) (by rw [one_mul]))).coeff 0 =
        (6 * p : ℂ) * (qExpansion 1 G).coeff 0 := by
      have hGcoe : (G : ℍ → ℂ) = (TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := p)
          (1 : DirichletCharacter ℂ 1) φσ (le_refl 3) (by rw [one_mul]) : ℍ → ℂ) := by
        rw [hG]; rfl
      rw [ModularForm.qExpansion_smul one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map p), PowerSeries.coeff_smul, smul_eq_mul, ← hGcoe]
      push_cast; rfl
    rw [heq]; exact h0_mem R hRq
  have hbase := normalizedCharEis_smul_mem_integralAtCusps (Or.inr hp) (le_refl 3) (by norm_num)
    hφ_odd hφσ_prim hRp hRφ (6 * (p : ℤ)) hdiv h0
  rw [show (6 * p : ℂ) • G = ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hpN)
      (((6 * (p : ℤ) : ℤ) : ℂ) •
        TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF (N := p)
          (1 : DirichletCharacter ℂ 1) φσ (le_refl 3) (by rw [one_mul])) from by
    ext τ; rw [hG]; simp [ModularForm.coe_restrict]]
  exact (TauCeti.ModularForm.restrict_mem_integralAtCusps_iff
    (Gamma1_map_le_Gamma1_map_of_dvd hpN)).mpr hbase

lemma largePrime_dvd_two_poly {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a : ZMod p) :
    (2 : ℤ) ∣ 2 * (a.val : ℤ) ^ 3 - 3 * (p : ℤ) * (a.val : ℤ) ^ 2 + (p : ℤ) ^ 2 * (a.val : ℤ) := by
  have hp_odd : (p : ℤ) % 2 = 1 := by have := hp.eq_two_or_odd; omega
  let x : ℤ := a.val
  have hfac : 2 * x ^ 3 - 3 * (p : ℤ) * x ^ 2 + (p : ℤ) ^ 2 * x =
      x * ((p : ℤ) - x) * (p : ℤ) + 2 * (x ^ 3 - (p : ℤ) * x ^ 2) := by ring
  change (2 : ℤ) ∣ 2 * x ^ 3 - 3 * (p : ℤ) * x ^ 2 + (p : ℤ) ^ 2 * x
  rw [hfac]
  refine dvd_add (dvd_mul_of_dvd_left ?_ _) (dvd_mul_right _ _)
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
    exact Int.dvd_of_emod_eq_zero (by rw [Int.mul_emod, Int.sub_emod, hx, hp_odd]; norm_num)

end GaloisTraceHelpers

end Lib.HilbertModularForms.Silliman.DegreeOne
