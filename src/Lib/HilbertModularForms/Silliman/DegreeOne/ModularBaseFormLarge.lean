module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramFieldEmb
import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseForm
import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormGalois
import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormTeich
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli

/-!
# Odd-Weight `p`-Integral Base Modular Forms for `p ≥ 5` (`g = 1`)

Constructs for any prime `p ≥ 5`, `p ∣ pe`, and `A ∈ SL₂(ℤ)` with `pe ∣ A₁₀`, weight-`3`
level-`pe * m` modular forms `F, Ftr` with `Ftr = F ∣[3] A`, integer `q`-expansions, and
`(qExpansion 1 Ftr).coeff 0 ∈ ℤ` not divisible by `p`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField
  TauCeti TauCeti.EisensteinSeries TauCeti.ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section LargePrimesBase

theorem baseForm_largePrime {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    (hp5 : 5 ≤ p) (hpe_p : p ∣ pe) :
    ∃ Ftr : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) 3,
      (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 Ftr).coeff n = z) ∧
      (∃ z0 : ℤ, ¬ (p : ℤ) ∣ z0 ∧ (qExpansion 1 Ftr).coeff 0 = (z0 : ℂ)) ∧
      (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ p = 1 → ζ ∈ R) →
        (∀ ζ : ℂ, ζ ^ (p - 1) = 1 → ζ ∈ R) →
        Ftr ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) 3) ∧
      ∀ (A : SL(2, ℤ)), (pe : ℤ) ∣ A 1 0 →
        ∃ F : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) 3,
          (Ftr : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(3 : ℤ)] mapGL ℝ A) ∧
          (∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 F).coeff n = z) ∧
          (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ p = 1 → ζ ∈ R) →
            (∀ ζ : ℂ, ζ ^ (p - 1) = 1 → ζ ∈ R) →
            F ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) 3) := by
  have hp : p.Prime := Fact.out
  let q := p - 1
  have hq4 : 4 ≤ q := by omega
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  let T := buildPrimeGeFiveTeichData p hp5
  let K := CyclotomicField q ℚ
  let O := 𝓞 K
  let φO : DirichletCharacter O p := teichCubicInvChar T
  have hφO_odd : φO (-1) = -1 := teichCubicInvChar_neg_one T
  have hφO_ne1 : φO ≠ 1 := teichCubicInvChar_ne_one T
  let ιK : K →+* ℂ := cyclotomicFieldToComplex q
  let φσ (σ : K ≃ₐ[ℚ] K) : DirichletCharacter ℂ p :=
    φO.ringHomComp (ιK.comp (σ.toRingHom.comp (algebraMap O K)))
  have hφσ_odd (σ : K ≃ₐ[ℚ] K) : φσ σ (-1) = -1 := by simp [φσ, hφO_odd]
  have hφσ_prim (σ : K ≃ₐ[ℚ] K) : (φσ σ).IsPrimitive := by
    refine DirichletCharacter.isPrimitive_of_ne_one_of_prime hp fun h1 ↦ hφO_ne1 ?_
    refine MulChar.ext fun x ↦ ?_
    have hfx := congrArg (fun (χ : DirichletCharacter ℂ p) ↦ χ (x : ZMod p)) h1
    have hinj : Function.Injective (ιK.comp (σ.toRingHom.comp (algebraMap O K))) :=
      ιK.injective.comp (σ.injective.comp Subtype.val_injective)
    exact hinj (by simpa [φσ] using hfx)
  have hpN : p ∣ pe * m := dvd_trans hpe_p (dvd_mul_right pe m)
  let Gσ (σ : K ≃ₐ[ℚ] K) : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) 3 :=
    ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hpN)
      (normalizedCharEisensteinSeriesMF (N := p) (1 : DirichletCharacter ℂ 1) (φσ σ)
        (le_refl 3) (by rw [one_mul]))
  have hpar (σ : K ≃ₐ[ℚ] K) : (1 : DirichletCharacter ℂ 1) (-1) * (φσ σ) (-1) = (-1) ^ (3 : ℤ) := by
    rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, one_mul, hφσ_odd]; norm_num
  let Ftr : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) 3 :=
    (6 * p : ℂ) • ∑ σ : K ≃ₐ[ℚ] K, Gσ σ
  let termInt (a : ZMod p) : ℤ :=
    (2 * (a.val : ℤ) ^ 3 - 3 * (p : ℤ) * (a.val : ℤ) ^ 2 + (p : ℤ) ^ 2 * (a.val : ℤ)) / 2
  have htermInt (a : ZMod p) :
      (2 : ℤ) * termInt a =
        2 * (a.val : ℤ) ^ 3 - 3 * (p : ℤ) * (a.val : ℤ) ^ 2 + (p : ℤ) ^ 2 * (a.val : ℤ) :=
    Int.mul_ediv_cancel' (largePrime_dvd_two_poly hp hp5 a)
  let B3O : O := - ∑ a : ZMod p, φO a * (termInt a : O)
  have hB3_eval (σ : K ≃ₐ[ℚ] K) :
      (6 * p : ℂ) * (qExpansion 1 (Gσ σ)).coeff 0 = ιK (σ (B3O : K)) := by
    have hq0 : (qExpansion 1 (Gσ σ)).coeff 0 = -(φσ σ).generalizedBernoulli 3 / (2 * (3 : ℂ)) := by
      change (qExpansion 1 (normalizedCharEisensteinSeriesMF (N := p)
        (1 : DirichletCharacter ℂ 1) (φσ σ) _ _)).coeff 0 = _
      rw [qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero _ _ _ _ (hpar σ) (hφσ_prim σ)]
      simp only [↓reduceIte]; norm_num
    rw [hq0, DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval _ (by decide)]
    have hcalc : (6 * p : ℂ) *
        (-((p : ℂ) ^ 2 * ∑ a : ZMod p, φσ σ a *
            algebraMap ℚ ℂ ((Polynomial.bernoulli 3).eval ((a.val : ℚ) / p))) /
          (2 * (3 : ℂ))) =
        -(∑ a : ZMod p, φσ σ a * ((termInt a : ℤ) : ℂ)) := by
      have hlhs : (6 * p : ℂ) *
          (-((p : ℂ) ^ 2 * ∑ a : ZMod p, φσ σ a *
              algebraMap ℚ ℂ ((Polynomial.bernoulli 3).eval ((a.val : ℚ) / p))) /
            (2 * (3 : ℂ))) =
          - ∑ a : ZMod p, φσ σ a *
              ((p : ℂ) ^ 3 * algebraMap ℚ ℂ ((Polynomial.bernoulli 3).eval ((a.val : ℚ) / p))) := by
        rw [neg_div, mul_neg]; congr 1
        rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hlhs]; congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
      rw [eval_bernoulli_three]
      have h2 := congrArg (Int.cast (R := ℂ)) (htermInt a)
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h2
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_sub,
        Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
      field_simp [hp0]
      linear_combination -h2
    have hp32 : (p : ℂ) ^ (3 - 1) = (p : ℂ) ^ 2 := by norm_num
    rw [hp32, hcalc]; simp [B3O, φσ]; rfl
  have hqn (σ : K ≃ₐ[ℚ] K) (n : ℕ) (hn : n ≠ 0) :
      (qExpansion 1 (Gσ σ)).coeff n =
        ∑ d ∈ n.divisors, ιK (σ ((φO (d : ZMod p) : O) : K)) * (d : ℂ) ^ 2 := by
    change (qExpansion 1 (normalizedCharEisensteinSeriesMF (N := p) _ _ _ _)).coeff n = _
    rw [qExpansion_normalizedCharEisensteinSeriesMF_coeff _ _ _ _ (hpar σ) (hφσ_prim σ) hn,
      DirichletCharacter.twistedDivisorSum_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show ((1 : DirichletCharacter ℂ 1) (n / d : ZMod 1)) = 1 from by
      rw [show ((n / d : ℕ) : ZMod 1) = 1 from Subsingleton.elim _ _, map_one], one_mul]
    congr 1
  obtain ⟨z0, hz0_C, hz0_O⟩ := trace_cyclotomic_ringOfIntegers ιK B3O
  have hFtr0 : (qExpansion 1 Ftr).coeff 0 = (z0 : ℂ) := by
    dsimp only [Ftr]
    rw [FunLike.coe_smul, coeff_qExpansion_smul (N := pe * m), qExpansion_sum_modularForm,
      map_sum, ← hz0_C, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ hB3_eval σ
  have hFtr_q (n : ℕ) : ∃ z : ℤ, (qExpansion 1 Ftr).coeff n = z := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨z0, hFtr0⟩
    · have hterm (d : ℕ) : ∃ zd : ℤ,
          (∑ σ : K ≃ₐ[ℚ] K, ιK (σ ((φO (d : ZMod p) : O) : K))) = zd := by
        obtain ⟨zd, hzd, _⟩ := trace_cyclotomic_ringOfIntegers ιK (φO (d : ZMod p))
        exact ⟨zd, hzd⟩
      choose zd hzd using hterm
      refine ⟨6 * (p : ℤ) * ∑ d ∈ n.divisors, zd d * (d : ℤ) ^ 2, ?_⟩
      dsimp only [Ftr]
      rw [FunLike.coe_smul, coeff_qExpansion_smul (N := pe * m), qExpansion_sum_modularForm, map_sum]
      simp_rw [hqn _ n hn]; rw [Finset.sum_comm]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← hzd d, Finset.sum_mul, Finset.mul_sum]
  have hp_ndvd_z0 : ¬ (p : ℤ) ∣ z0 := by
    intro hpdvd
    let κ := O ⧸ T.𝔭L
    let _ : Field κ := @Ideal.Quotient.field O _ T.𝔭L T.h𝔭L_max
    let π : O →+* κ := Ideal.Quotient.mk T.𝔭L
    have hpκ : (p : κ) = 0 := by simpa [π] using Ideal.Quotient.eq_zero_iff_mem.mpr T.hp_mem
    have hchar : CharP κ p := by
      have hne1 : ringChar κ ≠ 1 := fun h ↦ by
        have h1 := ringChar.spec κ 1; rw [h, Nat.cast_one] at h1; exact one_ne_zero (h1.mpr dvd_rfl)
      have hrc : ringChar κ = p := (hp.eq_one_or_self_of_dvd _ (ringChar.dvd hpκ)).resolve_left hne1
      simpa [hrc] using ringChar.charP κ
    let ικ : ZMod p →+* κ := ZMod.castHom (dvd_refl p) κ
    have hπ_z0 : π (z0 : O) = 0 := by obtain ⟨t, rfl⟩ := hpdvd; simp
    have hπ_sum := congrArg π hz0_O
    rw [show algebraMap ℤ O z0 = (z0 : O) from rfl, hπ_z0, map_sum] at hπ_sum
    have hπ_term (a : ZMod p) : π (termInt a : O) = (a.val : κ) ^ 3 := by
      have h2 := congrArg (fun t : ℤ ↦ π (t : O)) (htermInt a)
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
        Int.cast_natCast, map_sub, map_add, map_mul, map_pow, map_natCast, map_ofNat] at h2
      rw [hpκ] at h2
      have h2ne : (2 : κ) ≠ 0 := fun h20 ↦ by
        have : p ∣ 2 := (CharP.cast_eq_zero_iff κ p 2).mp h20
        have := Nat.le_of_dvd (by decide) this; omega
      apply mul_left_cancel₀ h2ne
      simpa [mul_zero, zero_pow] using h2
    let s_fn (σ : K ≃ₐ[ℚ] K) : Fin q :=
      (cyclotomic_aut_pow_zeta T.ζu T.hζu_prim σ).choose
    have hs_zeta (σ : K ≃ₐ[ℚ] K) :
        NumberField.RingOfIntegers.mapAlgEquiv σ (T.ζu : O) = (T.ζu : O) ^ (s_fn σ).val :=
      (cyclotomic_aut_pow_zeta T.ζu T.hζu_prim σ).choose_spec
    have hπ_φ_pow (σ : K ≃ₐ[ℚ] K) (u : (ZMod p)ˣ) :
        π (NumberField.RingOfIntegers.mapAlgEquiv σ (φO (u : ZMod p))) =
          ικ ((u : ZMod p) ^ (-3 * ((s_fn σ).val : ℤ))) := by
      obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.mp (T.hω_zpowers u⁻¹)
      let σO : O ≃+* O := (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
      let σOu : Oˣ →* Oˣ := Units.map σO.toMonoidHom
      have hσζ : σOu T.ζu = T.ζu ^ (s_fn σ).val := Units.ext (hs_zeta σ)
      have hω_pow : σOu (T.ωK u⁻¹ ^ 3) = T.ωK u⁻¹ ^ (3 * (s_fn σ).val) := by
        calc σOu (T.ωK u⁻¹ ^ 3) = (σOu (T.ζu ^ e)) ^ 3 := by rw [← he, map_pow]
          _ = ((T.ζu ^ ((s_fn σ).val : ℤ)) ^ e) ^ (3 : ℤ) := by
                rw [map_zpow, hσζ, zpow_natCast]
                exact (zpow_natCast _ 3).symm
          _ = T.ζu ^ (((s_fn σ).val : ℤ) * e * 3) := by rw [← zpow_mul, ← zpow_mul, mul_assoc]
          _ = T.ζu ^ (e * ((3 * (s_fn σ).val : ℕ) : ℤ)) := by congr 1; push_cast; ring
          _ = (T.ζu ^ e) ^ (3 * (s_fn σ).val) := by rw [zpow_mul, zpow_natCast]
          _ = T.ωK u⁻¹ ^ (3 * (s_fn σ).val) := by rw [he]
      have hφO_val : (φO (u : ZMod p) : O) = ((T.ωK u⁻¹ ^ 3 : Oˣ) : O) := by
        simp [φO, teichCubicInvChar]
      have hσ_val : σO (φO (u : ZMod p)) = ((T.ωK u⁻¹ : Oˣ) : O) ^ (3 * (s_fn σ).val) := by
        rw [hφO_val]
        simpa [σO, σOu] using congrArg Units.val hω_pow
      have hπ_ω : π (T.ωK u⁻¹ : O) = ικ ((u : ZMod p)⁻¹) := by
        rw [T.hω_red u⁻¹, ← map_natCast ικ, ZMod.natCast_zmod_val]
        exact congrArg ικ (Units.val_inv_eq_inv_val u)
      calc π (NumberField.RingOfIntegers.mapAlgEquiv σ (φO (u : ZMod p)))
          = π (((T.ωK u⁻¹ : Oˣ) : O) ^ (3 * (s_fn σ).val)) := by simpa [σO] using congrArg π hσ_val
        _ = (π (T.ωK u⁻¹ : O)) ^ (3 * (s_fn σ).val) := map_pow _ _ _
        _ = (ικ ((u : ZMod p)⁻¹)) ^ (3 * (s_fn σ).val) := by rw [hπ_ω]
        _ = ικ ((u : ZMod p) ^ (-3 * ((s_fn σ).val : ℤ))) := by
              rw [← map_pow, inv_pow, ← zpow_natCast, ← zpow_neg]
              congr 2
    have hs_eval (σ : K ≃ₐ[ℚ] K) :
        π (NumberField.RingOfIntegers.mapAlgEquiv σ B3O) =
          ικ (if (q : ℤ) ∣ 3 - 3 * ((s_fn σ).val : ℤ) then (1 : ZMod p) else 0) := by
      let σO : O ≃+* O := (NumberField.RingOfIntegers.mapAlgEquiv σ).toRingEquiv
      have hB3_map : σO B3O = - ∑ a : ZMod p, σO (φO a) * ((termInt a : ℤ) : O) := by
        simp [B3O, σO]
      have h0 : φO 0 = 0 := φO.map_zero' hp.ne_one
      have hπ_eval : π (σO B3O) =
          - ∑ u : (ZMod p)ˣ,
              ικ ((u : ZMod p) ^ (-3 * ((s_fn σ).val : ℤ))) * ικ ((u : ZMod p) ^ (3 : ℤ)) := by
        rw [hB3_map, map_neg, map_sum]; congr 1
        refine (zmod_prime_sum_eq_sum_units (fun a ↦ π (σO (φO a) * ((termInt a : ℤ) : O)))
          (by simp [h0])).trans ?_
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_mul, show π (σO (φO (u : ZMod p))) =
            ικ ((u : ZMod p) ^ (-3 * ((s_fn σ).val : ℤ))) from hπ_φ_pow σ u,
          hπ_term (u : ZMod p)]
        congr 1
        have hcast := congrArg ικ (ZMod.natCast_zmod_val (u : ZMod p))
        have hcast' : ((u : ZMod p).val : κ) = ικ (u : ZMod p) := by
          rw [← hcast]; simp [ικ, ZMod.castHom_apply]
        rw [hcast', ← map_pow]
        exact congrArg ικ (zpow_natCast (u : ZMod p) 3).symm
      change π (σO B3O) = _
      rw [hπ_eval]
      have hcalc : - ∑ u : (ZMod p)ˣ,
            ικ ((u : ZMod p) ^ (-3 * ((s_fn σ).val : ℤ))) * ικ ((u : ZMod p) ^ (3 : ℤ)) =
          ικ (- ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ (3 - 3 * ((s_fn σ).val : ℤ))) := by
        rw [map_neg, map_sum]; congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← map_mul, ← zpow_add₀ u.ne_zero]; congr 2; ring
      rw [hcalc, zmod_units_sum_zpow]
      split_ifs <;> simp
    have hs_inj : Function.Injective s_fn := fun σ₁ σ₂ hs_eq ↦ by
      have hζ1 : σ₁ ((T.ζu : O) : K) = σ₂ ((T.ζu : O) : K) := by
        have h1 : σ₁ ((T.ζu : O) : K) = ((T.ζu : O) : K) ^ (s_fn σ₁).val := by
          calc σ₁ ((T.ζu : O) : K)
              = (NumberField.RingOfIntegers.mapAlgEquiv σ₁ (T.ζu : O) : K) := rfl
            _ = (((T.ζu : O) ^ (s_fn σ₁).val : O) : K) := congrArg Subtype.val (hs_zeta σ₁)
            _ = ((T.ζu : O) : K) ^ (s_fn σ₁).val := by push_cast; rfl
        have h2 : σ₂ ((T.ζu : O) : K) = ((T.ζu : O) : K) ^ (s_fn σ₂).val := by
          calc σ₂ ((T.ζu : O) : K)
              = (NumberField.RingOfIntegers.mapAlgEquiv σ₂ (T.ζu : O) : K) := rfl
            _ = (((T.ζu : O) ^ (s_fn σ₂).val : O) : K) := congrArg Subtype.val (hs_zeta σ₂)
            _ = ((T.ζu : O) : K) ^ (s_fn σ₂).val := by push_cast; rfl
        rw [h1, h2, hs_eq]
      have hcyc := ((isCyclotomicExtension_iff {q} ℚ K).mp
        (CyclotomicField.isCyclotomicExtension q ℚ)).2
      refine AlgEquiv.ext fun x ↦ ?_
      refine Algebra.adjoin_induction ?_ ?_ (fun _ _ _ _ ha hb ↦ by simp [map_add, ha, hb])
        (fun _ _ _ _ ha hb ↦ by simp [map_mul, ha, hb]) (hcyc x)
      · intro y hy
        obtain ⟨r, hr, _, hyq⟩ := hy
        rw [Set.mem_singleton_iff] at hr
        rw [hr] at hyq
        obtain ⟨k, _, rfl⟩ := T.hζu_prim.eq_pow_of_pow_eq_one hyq
        simp [map_pow, hζ1]
      · intro r; simp
    let hits := Finset.univ.filter fun σ : K ≃ₐ[ℚ] K ↦ (q : ℤ) ∣ 3 - 3 * ((s_fn σ).val : ℤ)
    have hhit_le : hits.card ≤ 3 := by
      have him : hits.image s_fn ⊆ Finset.univ.filter fun s : Fin q ↦ (q : ℤ) ∣ 3 - 3 * (s.val : ℤ) := by
        intro s hs
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
      calc hits.card = (hits.image s_fn).card := (Finset.card_image_of_injective hits hs_inj).symm
        _ ≤ _ := Finset.card_le_card him
        _ ≤ 3 := card_three_mul_sub_dvd_le_three hq4
    have hhit_pos : 1 ≤ hits.card := by
      have hid_mem : (AlgEquiv.refl : K ≃ₐ[ℚ] K) ∈ hits := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have h1 : ((T.ζu : O) : K) ^ 1 =
            ((T.ζu : O) : K) ^ (s_fn (AlgEquiv.refl : K ≃ₐ[ℚ] K)).val := by
          calc ((T.ζu : O) : K) ^ 1
              = (AlgEquiv.refl : K ≃ₐ[ℚ] K) ((T.ζu : O) : K) := (pow_one _).trans rfl
            _ = (NumberField.RingOfIntegers.mapAlgEquiv (AlgEquiv.refl : K ≃ₐ[ℚ] K) (T.ζu : O) : K) := rfl
            _ = (((T.ζu : O) ^ (s_fn (AlgEquiv.refl : K ≃ₐ[ℚ] K)).val : O) : K) :=
                  congrArg Subtype.val (hs_zeta _)
            _ = ((T.ζu : O) : K) ^ (s_fn (AlgEquiv.refl : K ≃ₐ[ℚ] K)).val := by push_cast; rfl
        have heq1 : 1 = (s_fn (AlgEquiv.refl : K ≃ₐ[ℚ] K)).val :=
          T.hζu_prim.pow_inj (by omega) (s_fn _).isLt h1
        rw [← heq1]; simp
      exact Finset.card_pos.mpr ⟨(AlgEquiv.refl : K ≃ₐ[ℚ] K), hid_mem⟩
    have hsum_hits : ∑ σ : K ≃ₐ[ℚ] K, π (NumberField.RingOfIntegers.mapAlgEquiv σ B3O) =
        ικ (hits.card : ZMod p) := by
      simp_rw [hs_eval]
      rw [← map_sum]
      congr 1; simp [hits]
    rw [hsum_hits] at hπ_sum
    have hmodp : (hits.card : ZMod p) = 0 := RingHom.injective ικ (by simpa using hπ_sum.symm)
    have hp_dvd_hit : p ∣ hits.card := (ZMod.natCast_eq_zero_iff hits.card p).mp hmodp
    have hle := Nat.le_of_dvd hhit_pos hp_dvd_hit
    omega
  have hGσ_int (R : Subring ℂ) (hRp : ∀ ζ : ℂ, ζ ^ p = 1 → ζ ∈ R)
      (hRq : ∀ ζ : ℂ, ζ ^ (p - 1) = 1 → ζ ∈ R) (σ : K ≃ₐ[ℚ] K) :
      (6 * p : ℂ) • Gσ σ ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) 3 :=
    largePrime_Gσ_mem_integralAtCusps hpN ιK φO hφO_odd σ (φσ σ) (hφσ_prim σ)
      (fun a ↦ rfl) (Gσ σ) rfl (fun R' hRq' ↦ by
        rw [hB3_eval σ]; dsimp only [B3O]
        push_cast; simp only [map_neg, map_sum, map_mul, map_intCast]
        refine R'.neg_mem (R'.sum_mem fun a _ ↦ R'.mul_mem ?_ (intCast_mem R' _))
        by_cases hu : IsUnit a
        · obtain ⟨u, rfl⟩ := hu; exact largePrime_unit_img_mem hp ιK σ φO.toUnitHom u hRq'
        · simp [φO.map_nonunit hu, R'.zero_mem])
      hRp hRq
  have hFtr_int (R : Subring ℂ) (hRp : ∀ ζ : ℂ, ζ ^ p = 1 → ζ ∈ R)
      (hRq : ∀ ζ : ℂ, ζ ^ (p - 1) = 1 → ζ ∈ R) :
      Ftr ∈ integralAtCusps R ((Gamma1 (pe * m)).map (mapGL ℝ)) 3 := by
    rw [show Ftr = ∑ σ : K ≃ₐ[ℚ] K, (6 * p : ℂ) • Gσ σ from Finset.smul_sum]
    exact (integralAtCusps R _ _).sum_mem fun σ _ ↦ hGσ_int R hRp hRq σ
  refine ⟨Ftr, hFtr_q, ⟨z0, hp_ndvd_z0, hFtr0⟩, hFtr_int, fun A hA ↦ ?_⟩
  have hAv : (p : ℤ) ∣ A 1 0 := dvd_trans (by exact_mod_cast hpe_p) hA
  have huA : IsUnit (A 1 1 : ZMod p) := by
    have hdet : ((A 0 0 : ℤ) : ZMod p) * (A 1 1 : ZMod p) -
        (A 0 1 : ZMod p) * (A 1 0 : ZMod p) = 1 := by
      have h := congrArg (Int.castRingHom (ZMod p)) A.det_coe
      rw [Matrix.det_fin_two] at h; simpa using h
    have h10 : ((A 1 0 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hAv
    rw [h10, mul_zero, sub_zero] at hdet
    exact ⟨⟨A 1 1, A 0 0, by rw [mul_comm, hdet], hdet⟩, rfl⟩
  let uA : (ZMod p)ˣ := huA.unit
  let cA : O := ((T.ωK ^ 3) uA : Oˣ)
  have hcA_mul : cA * φO (A 1 1 : ZMod p) = 1 := by
    have hAu : (A 1 1 : ZMod p) = (uA : ZMod p) := rfl
    rw [hAu]
    change (((T.ωK ^ 3) uA : Oˣ) : O) * ((MulChar.ofUnitHom (T.ωK⁻¹ ^ 3)) (uA : ZMod p)) = 1
    rw [MulChar.ofUnitHom_coe]
    have hinv : (T.ωK ^ 3) uA * (T.ωK⁻¹ ^ 3) uA = 1 := by simp [inv_pow]
    exact (Units.val_mul _ _).symm.trans ((congrArg Units.val hinv).trans Units.val_one)
  let F : ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) 3 :=
    (6 * p : ℂ) • ∑ σ : K ≃ₐ[ℚ] K, (ιK (σ (cA : K))) • Gσ σ
  have hslash : (Ftr : ℍ → ℂ) = ((F : ℍ → ℂ) ∣[(3 : ℤ)] mapGL ℝ A) := by
    dsimp only [F, Ftr]
    rw [FunLike.coe_smul, FunLike.coe_smul, smul_slash_SL, coe_sum_modularForm,
      coe_sum_modularForm, SlashAction.sum_slash]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [FunLike.coe_smul, smul_slash_SL]
    have hGsl := slash_normalizedCharEis_of_gamma0 (le_refl 3) hpN (φσ σ) A hAv
    change (Gσ σ : ℍ → ℂ) = _
    rw [show ((Gσ σ : ℍ → ℂ) ∣[(3 : ℤ)] mapGL ℝ A) = φσ σ (A 1 1 : ZMod p) • (Gσ σ : ℍ → ℂ) from
      hGsl, smul_smul]
    have h1 : ιK (σ (cA : K)) * φσ σ (A 1 1 : ZMod p) = 1 := by
      have hm := congrArg (fun (y : O) ↦ ιK (σ (y : K))) hcA_mul
      simpa [φσ] using hm
    rw [h1, one_smul]
  refine ⟨F, hslash, (fun n ↦ ?_), fun R hRp hRq ↦ ?_⟩
  · dsimp only [F]
    rw [FunLike.coe_smul, coeff_qExpansion_smul (N := pe * m), qExpansion_sum_modularForm, map_sum]
    simp_rw [FunLike.coe_smul, coeff_qExpansion_smul (N := pe * m)]
    rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨z, hz, _⟩ := trace_cyclotomic_ringOfIntegers ιK (cA * B3O)
      refine ⟨z, ?_⟩
      rw [← hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      calc (6 * p : ℂ) * (ιK (σ (cA : K)) * (qExpansion 1 (Gσ σ)).coeff 0)
          = ιK (σ (cA : K)) * ((6 * p : ℂ) * (qExpansion 1 (Gσ σ)).coeff 0) := by ring
        _ = ιK (σ (cA : K)) * ιK (σ (B3O : K)) := by rw [hB3_eval σ]
        _ = ιK (σ ((cA * B3O : O) : K)) := by simp
    · have hterm (d : ℕ) : ∃ zd : ℤ,
          (∑ σ : K ≃ₐ[ℚ] K, ιK (σ ((cA * φO (d : ZMod p) : O) : K))) = zd := by
        obtain ⟨zd, hzd, _⟩ := trace_cyclotomic_ringOfIntegers ιK (cA * φO (d : ZMod p))
        exact ⟨zd, hzd⟩
      choose zd hzd using hterm
      refine ⟨6 * (p : ℤ) * ∑ d ∈ n.divisors, zd d * (d : ℤ) ^ 2, ?_⟩
      simp_rw [hqn _ n hn, Finset.mul_sum]
      rw [Finset.sum_comm]; push_cast
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      rw [← hzd d, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [show ((cA * φO (d : ZMod p) : O) : K) = (cA : K) * (φO (d : ZMod p) : K) from rfl,
        map_mul, map_mul]; ring
  · have hF_eq : F = ∑ σ : K ≃ₐ[ℚ] K, (ιK (σ (cA : K))) • ((6 * p : ℂ) • Gσ σ) := by
      ext τ; simp [F, Finset.smul_sum, smul_comm (6 * p : ℂ)]
    rw [hF_eq]
    refine (integralAtCusps R _ _).sum_mem fun σ _ ↦
      smul_mem_integralAtCusps (largePrime_unit_img_mem hp ιK σ (T.ωK ^ 3) uA hRq)
        (hGσ_int R hRp hRq σ)

end LargePrimesBase

end Lib.HilbertModularForms.Silliman.DegreeOne
