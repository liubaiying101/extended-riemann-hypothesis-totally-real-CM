module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylBase
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaStepA
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Weyl `E₂₁(c)` `q`-Series Reciprocity & Universal Moduli (`ThetaWeylReciprocity`)

1. `e21ThetaQSeries_gal_shift`: `(σ_ℂ, δ_b)` reciprocity for `e21ThetaQSeries`.
2. `extAllAFam`, `extAllBFam`, and `exists_universal_e21_moduli`: universal clearing integers
   `(M₀, M_W, D)` across all 4 branches of `ExtIndex ep`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section WeylReciprocity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma coeff_constHom_mul {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (r : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom r * f).coeff ν = r * f.coeff ν := by
  change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then r else 0) * f.coeff p.2 = r * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν) (fun p hp hne ↦ if h0 : p.1 = PosSupport.zero M then
      absurd (Prod.ext h0 (Subtype.ext (by
        have h := FormalQSeries.mem_posPairs.mp hp
        change p.2.1 = ν.1; rw [congrArg Subtype.val h0] at h
        change (0 : F) + p.2.1 = ν.1 at h; rw [zero_add] at h; exact h))) hne
    else by simp [h0]) (fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr (zero_add _)) h)]; simp

lemma mapFormalQSeries_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (r : R) :
    TateCuspData.mapFormalQSeries (M := M) φ (FormalQSeries.constHom r) = FormalQSeries.constHom (φ r) := by
  ext ν
  change φ (if ν = PosSupport.zero M then r else 0) = if ν = PosSupport.zero M then φ r else 0
  split_ifs <;> simp

lemma isConvergentQSeries_sub {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {f g : FormalQSeries F M ℂ} {Ffn Gfn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) (hg : IsConvergentQSeries g Gfn) :
    IsConvergentQSeries (f - g) (fun τ ↦ Ffn τ - Gfn τ) := fun τ ↦ by
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
      ((hf τ).1.add (hg τ).1), ?_⟩
  · change ‖(f.coeff ν - g.coeff ν) * eF ν.1 τ‖ ≤ _
    rw [sub_mul]; exact norm_sub_le _ _
  · exact ((hf τ).2.sub (hg τ).2).congr_fun fun ν ↦ by
      change (f.coeff ν - g.coeff ν) * eF ν.1 τ = _; rw [sub_mul]

private lemma prod_X_sub_C_coeff_eq_zero_of_lt {R ι : Type*} [CommRing R]
    (s : Finset ι) (a : ι → R) {k : ℕ} (hk : s.card < k) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).coeff k = 0 := by
  induction s using Finset.induction generalizing k with
  | empty =>
      simp only [Finset.card_empty] at hk
      simp [Finset.prod_empty, Polynomial.coeff_one, hk.ne']
  | @insert i s his ih =>
      rw [Finset.card_insert_of_notMem his] at hk
      rw [Finset.prod_insert his, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => omega
      | succ k' =>
          rw [Polynomial.coeff_X_mul, ih (by omega), ih (by omega), mul_zero, sub_self]

lemma coeff_prod_X_sub_C_scale {R ι : Type*} [CommRing R] (s : Finset ι) (u : R) (a : ι → R)
    (k : ℕ) (hk : k ≤ s.card) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (u * a i))).coeff k =
      u ^ (s.card - k) * (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))).coeff k := by
  induction s using Finset.induction generalizing k with
  | empty =>
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp
      · exfalso; simp only [Finset.card_empty] at hk; omega
  | @insert i s his ih =>
      rw [Finset.card_insert_of_notMem his] at hk ⊢
      rw [Finset.prod_insert his, Finset.prod_insert his, sub_mul, sub_mul,
        Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases k with
      | zero =>
          simp only [Polynomial.coeff_X_mul_zero, zero_sub, mul_neg]
          rw [ih 0 (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero, pow_succ']; ring
      | succ k' =>
          simp only [Polynomial.coeff_X_mul, Nat.succ_sub_succ_eq_sub]
          rw [ih k' (Nat.le_of_succ_le_succ hk)]
          by_cases hk1 : k' + 1 ≤ s.card
          · rw [ih (k' + 1) hk1]
            have hpow : u * u ^ (s.card - (k' + 1)) = u ^ (s.card - k') := by
              rw [← pow_succ']; congr 1; omega
            linear_combination -(a i * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j))).coeff (k' + 1)) * hpow
          · have hlt : s.card < k' + 1 := Nat.lt_of_not_le hk1
            rw [prod_X_sub_C_coeff_eq_zero_of_lt s (fun j ↦ u * a j) hlt,
              prod_X_sub_C_coeff_eq_zero_of_lt s a hlt, mul_zero, mul_zero, sub_zero, sub_zero]

omit [NumberField.IsTotallyReal F] in
lemma one_le_dual_one : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.dual ℤ ℚ 1 := by
  have hdiff : (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) =
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ :=
    coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F)
  have hle : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F) ≤
      FractionalIdeal.dual ℤ ℚ 1 * 1 :=
    FractionalIdeal.mul_le.mpr fun a ha b hb ↦ FractionalIdeal.mul_mem_mul ha (FractionalIdeal.coeIdeal_le_one hb)
  rwa [hdiff, mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one] at hle

omit [NumberField.IsTotallyReal F] in
private lemma exists_nat_clear_finset {ι : Type*} (s : Finset ι) (f : ι → F) :
    ∃ M : ℕ, 0 < M ∧ ∀ i ∈ s, (M : F) * f i ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  choose m hm_pos hm_mem using fun i : ι ↦ exists_pos_nat_mul_mem_one (f i)
  refine ⟨∏ i ∈ s, m i, Finset.prod_pos fun i _ ↦ hm_pos i, fun i hi ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem m hi
  rw [show ((∏ j ∈ s, m j : ℕ) : F) * f i = ((q : ℤ) : 𝓞 F) • ((m i : F) * f i) by
    rw [Algebra.smul_def]; push_cast [hq]; ring]
  exact Submodule.smul_mem _ _ (hm_mem i)

lemma e21ThetaQSeries_gal_shift {σ_ℂ : ℂ ≃+* ℂ} {D c_σ : ℕ} (hD : 0 < D) (hEven : Even D)
    (hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    (hcop : Nat.Coprime c_σ D) {e : F} (he : NumberField.IsTotallyPositive e)
    {n M₀ M_W : ℕ} (hn : n ≠ 0) (hMW : 0 < M_W) (hMW_D : M_W ∣ (D / 2))
    (hM0W_D : M₀ * M_W ∣ D) {a b b_σ δ_b c : F} (M_L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hbσ : b_σ = (c_σ : F) * b + δ_b)
    (hb_M0 : (M₀ : F) * ((n : F) * e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hδb : (n : F) * e * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha_MW : (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ * 1 ∈
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross_bσ : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * b_σ) * (M_W : F) * c * ((n : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hD_quad : ∀ r₀ : dualOneZ F, ((D / 2 : ℕ) : F) *
      (((r₀ : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * c) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    TateCuspData.mapFormalQSeries σ_ℂ (e21ThetaQSeries e he n M_W hn a b ((c_σ : F) * c) M_L) =
      FormalQSeries.constHom (Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w ((n : F) * e * a * δ_b) : ℂ))) *
        e21ThetaQSeries e he n M_W hn a b_σ c M_L := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he
  ext ν; rw [coeff_constHom_mul]
  change σ_ℂ ((e21ThetaQSeries e he n M_W hn a b ((c_σ : F) * c) M_L).coeff ν) = _
  dsimp only [e21ThetaQSeries]
  have hMW_rat : σ_ℂ ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) =
      (M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F) := by rw [map_pow, map_inv₀, map_natCast]
  let E_a : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
    (realEmb w ((n : F) * e * a * δ_b) : ℂ))
  change _ = E_a * ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F) * _)
  rw [map_mul, hMW_rat, map_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [mul_left_comm E_a ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F))]
  refine congrArg (((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) * ·) ?_
  rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [coeffE21Term]
  rw [map_mul, C_e21_gal_shift hD hEven hζσ hcop he0 hn hMW hMW_D hbσ hδb ha_MW hc1 hc_cross_bσ hD_quad x₀]
  change _ = E_a * _
  have hexp_shift : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w ((n : F) * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) * (-b)) : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w ((n : F) * e * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) * δ_b) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w ((n : F) * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) * (-b_σ)) : ℂ)) := by
    have hx_mem : (D : F) * ((n : F) * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) * (-b)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      obtain ⟨q, hq⟩ := hM0W_D; have hMWF : (M_W : F) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
      rw [show (D : F) * ((n : F) * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) * (-b)) =
          (-(q : 𝓞 F) * ((M_W : 𝓞 F) * m + Quotient.out x₀)) • ((M₀ : F) * ((n : F) * e * b)) by
        rw [Algebra.smul_def, hq]; simp only [map_neg, map_mul, map_add, map_natCast, Nat.cast_mul]
        field_simp [hMWF]]
      exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hb_M0
    rw [exp_two_pi_I_sigma hD hζσ hx_mem, ← Complex.exp_add]
    have htr_m : Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w ((n : F) * e * (m : F) * δ_b) : ℂ)) = 1 := exp_two_pi_I_trace_eq_one <| by
      rw [show (n : F) * e * (m : F) * δ_b = m • ((n : F) * e * δ_b) by rw [Algebra.smul_def]; ring]
      exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hδb
    conv_rhs => rw [← mul_one (Complex.exp _), ← htr_m, ← Complex.exp_add]
    congr 1; rw [← mul_add, ← mul_add]; congr 1; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [hbσ]
    simp only [map_add, map_neg, map_div₀, map_mul, map_natCast, Complex.ofReal_add,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  rw [hexp_shift]
  have hkill : Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w ((n : F) * e * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) * δ_b) : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w ((n : F) * e * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) * δ_b) : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -2 * Real.pi * Complex.I * _ + 2 * Real.pi * Complex.I * _ = 0 by ring,
      Complex.exp_zero]
  linear_combination (Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w ((n : F) * e * a * δ_b) : ℂ)) * C_e21 e n M_W a b_σ c x₀ *
    Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w ((n : F) * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) * (-b_σ)) : ℂ))) * hkill

section UniversalParameters

variable {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

def extAllAFam (ep : ExtParams P 𝔫 cl) : Finset F :=
  have := ep.instFiniteAug; have := finite_rmTwoTorsionIndex (P.t cl)
  have := ep.instFiniteEven; have := ep.instFiniteLevelPair
  (Set.finite_univ (α := RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))).toFinset.image
    (fun s ↦ (ep.r' : F) * rmLevelU0 (P.t cl) ep.e (ep.r' * ep.r' * 1) s) ∪
  (Set.finite_univ (α := RMTwoTorsionIndex (P.t cl))).toFinset.image
    (fun δ ↦ (ep.r' : F) * rmTwoTorsionLift0 (P.t cl) δ) ∪
  (Set.finite_univ (α := RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))).toFinset.image
    (fun s ↦ rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s) ∪
  (Set.finite_univ (α := ExtLevelPair ep)).toFinset.image
    (fun p ↦ rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p)

def extAllBFam (ep : ExtParams P 𝔫 cl) : Finset F :=
  have := ep.instFiniteAug; have := finite_rmTwoTorsionIndex (P.t cl)
  have := ep.instFiniteEven; have := ep.instFiniteLevelPair
  (Set.finite_univ (α := RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))).toFinset.image
    (fun s ↦ (ep.r' : F) * rmLevelU1 (P.t cl) ep.e (ep.r' * ep.r' * 1) s) ∪
  (Set.finite_univ (α := RMTwoTorsionIndex (P.t cl))).toFinset.image
    (fun δ ↦ (ep.r' : F) * rmTwoTorsionLift1 (P.t cl) δ) ∪
  (Set.finite_univ (α := RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))).toFinset.image
    (fun s ↦ rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) ∪
  (Set.finite_univ (α := ExtLevelPair ep)).toFinset.image
    (fun p ↦ rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p)

lemma mem_extAllAFam_aug (ep : ExtParams P 𝔫 cl) (s) :
    (ep.r' : F) * rmLevelU0 (P.t cl) ep.e (ep.r' * ep.r' * 1) s ∈ extAllAFam ep :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨s, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), rfl⟩)))

lemma mem_extAllBFam_aug (ep : ExtParams P 𝔫 cl) (s) :
    (ep.r' : F) * rmLevelU1 (P.t cl) ep.e (ep.r' * ep.r' * 1) s ∈ extAllBFam ep :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨s, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), rfl⟩)))

lemma mem_extAllAFam_tw (ep : ExtParams P 𝔫 cl) (δ) :
    (ep.r' : F) * rmTwoTorsionLift0 (P.t cl) δ ∈ extAllAFam ep :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨δ, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), rfl⟩)))

lemma mem_extAllBFam_tw (ep : ExtParams P 𝔫 cl) (δ) :
    (ep.r' : F) * rmTwoTorsionLift1 (P.t cl) δ ∈ extAllBFam ep :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨δ, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), rfl⟩)))

lemma mem_extAllAFam_ev (ep : ExtParams P 𝔫 cl) (s) : rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈ extAllAFam ep :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), rfl⟩))

lemma mem_extAllBFam_ev (ep : ExtParams P 𝔫 cl) (s) : rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈ extAllBFam ep :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), rfl⟩))

lemma mem_extAllAFam_sep (ep : ExtParams P 𝔫 cl) (p) : rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p ∈ extAllAFam ep :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), rfl⟩)

lemma mem_extAllBFam_sep (ep : ExtParams P 𝔫 cl) (p) : rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p ∈ extAllBFam ep :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), rfl⟩)

private lemma mem_insert_one_four_ne_zero {n : ℕ} (hn : n ∈ ({1, 4} : Finset ℕ)) : n ≠ 0 :=
  (Finset.mem_insert.mp hn).elim (fun h ↦ h ▸ one_ne_zero) fun h ↦ (Finset.mem_singleton.mp h) ▸ by norm_num

/-- Universal `(M₀, M_W, D)` satisfying all double-Poisson and `q`-reciprocity clearing bounds. -/
lemma exists_universal_e21_moduli (ep : ExtParams P 𝔫 cl) (c : F) :
    ∃ M₀ M_W D : ℕ, 0 < M₀ ∧ 0 < M_W ∧ 0 < D ∧ Even D ∧
      2 * m_glob P 𝔫 ∣ D ∧ M_W ∣ (D / 2) ∧ M₀ * M_W ∣ D ∧
      (∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ),
        (M₀ : F) * ((n : F) * ep.e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ a ∈ extAllAFam ep, (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ n ∈ ({1, 4} : Finset ℕ),
        (M_W : F) ^ 2 * c * (2 * (n : F) * ep.e)⁻¹ * 1 ∈
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) ∧
      (∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
        ((r₀ : F) - (n : F) * ep.e * b) * (M_W : F) * c * ((n : F) * ep.e)⁻¹ ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) ∧
      (∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
        ((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * ep.e * b) ^ 2 / ((n : F) * ep.e) * c) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
  obtain ⟨D_dual, hDd_pos, hDd⟩ := exists_pos_nat_mul_dual_le_one F
  obtain ⟨m_b, hm_b_pos, hm_b⟩ := exists_nat_clear_finset (extAllBFam ep) (fun b ↦ ep.e * b)
  obtain ⟨m_a, hm_a_pos, hm_a⟩ := exists_nat_clear_finset (extAllAFam ep) id
  obtain ⟨m_c, hm_c_pos, hm_c⟩ := exists_pos_nat_mul_mem_one (c * (8 * ep.e)⁻¹)
  obtain ⟨m_bc, hm_bc_pos, hm_bc⟩ := exists_nat_clear_finset (extAllBFam ep) (fun b ↦ b * c)
  obtain ⟨m_b2, hm_b2_pos, hm_b2⟩ := exists_nat_clear_finset (extAllBFam ep) (fun b ↦ ep.e * b ^ 2 * c)
  let M₀ := m_b; let M_W := D_dual * m_a * m_c * m_bc
  let K_q := D_dual ^ 2 * m_c * m_bc * m_b2
  let M_half := m_glob P 𝔫 * M₀ * M_W * K_q
  let D := 2 * M_half
  have hDd_inv : (D_dual : F) ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
    have hmul_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (D_dual : F) * FractionalIdeal.dual ℤ ℚ 1 ≤
        (1 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.mul_le.mpr fun x hx y hy ↦ by
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
      rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hDd y hy)
    have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ (D_dual : F) * FractionalIdeal.dual ℤ ℚ 1 *
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ ≤
        1 * (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ :=
      FractionalIdeal.mul_le.mpr fun a ha b hb ↦ FractionalIdeal.mul_mem_mul (hmul_le ha) hb
    rw [mul_assoc, mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one, one_mul] at hle
    exact hle (FractionalIdeal.mem_spanSingleton_self _ _)
  have h_inv_c (n : ℕ) (hn : n ∈ ({1, 4} : Finset ℕ)) :
      (m_c : F) * (c * (2 * (n : F) * ep.e)⁻¹) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rcases Finset.mem_insert.mp hn with rfl | hn4
    · rw [show (m_c : F) * (c * (2 * (1 : ℕ) * ep.e)⁻¹) = (4 : 𝓞 F) • ((m_c : F) * (c * (8 * ep.e)⁻¹)) by
        rw [Algebra.smul_def, map_ofNat]; push_cast; ring]
      exact Submodule.smul_mem _ _ hm_c
    · have rfl4 : n = 4 := Finset.mem_singleton.mp hn4; subst rfl4
      simpa [show 2 * (4 : F) * ep.e = 8 * ep.e by ring] using hm_c
  refine ⟨M₀, M_W, D, hm_b_pos, mul_pos (mul_pos (mul_pos hDd_pos hm_a_pos) hm_c_pos) hm_bc_pos,
    mul_pos two_pos (mul_pos (mul_pos (mul_pos (Nat.pos_of_ne_zero (m_glob_ne_zero P 𝔫)) hm_b_pos)
      (mul_pos (mul_pos (mul_pos hDd_pos hm_a_pos) hm_c_pos) hm_bc_pos))
      (mul_pos (mul_pos (mul_pos (pow_pos hDd_pos 2) hm_c_pos) hm_bc_pos) hm_b2_pos)),
    ⟨M_half, by ring⟩, ⟨M₀ * M_W * K_q, by dsimp [D, M_half]; ring⟩,
    ⟨m_glob P 𝔫 * M₀ * K_q, by dsimp [D, M_half]; rw [Nat.mul_div_right _ two_pos]; ring⟩,
    ⟨2 * m_glob P 𝔫 * K_q, by dsimp [D, M_half]; ring⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb n hn
    rw [show (M₀ : F) * ((n : F) * ep.e * b) = (n : 𝓞 F) • ((m_b : F) * (ep.e * b)) by
      rw [Algebra.smul_def]; push_cast [M₀]; ring]
    exact one_le_dual_one (Submodule.smul_mem _ _ (hm_b b hb))
  · intro a ha
    rw [show (M_W : F) * a = ((D_dual * m_c * m_bc : ℕ) : 𝓞 F) • ((m_a : F) * a) by
      rw [Algebra.smul_def]; push_cast [M_W]; ring]
    exact Submodule.smul_mem _ _ (hm_a a ha)
  · intro n hn
    rw [show (M_W : F) ^ 2 * c * (2 * (n : F) * ep.e)⁻¹ * 1 =
        (D_dual : F) * (((D_dual * m_a ^ 2 * m_c * m_bc ^ 2 : ℕ) : 𝓞 F) •
          ((m_c : F) * (c * (2 * (n : F) * ep.e)⁻¹))) by
      rw [Algebra.smul_def]; push_cast [M_W]; ring]
    have hm := FractionalIdeal.mul_mem_mul hDd_inv
      (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem
        ((D_dual * m_a ^ 2 * m_c * m_bc ^ 2 : ℕ) : 𝓞 F) (h_inv_c n hn))
    rwa [mul_one] at hm
  · intro b hb n hn r₀
    rw [mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]
    have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
    have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (mem_insert_one_four_ne_zero hn)
    have h1 : (r₀ : F) * (M_W : F) * c * ((n : F) * ep.e)⁻¹ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (r₀ : F) * (M_W : F) * c * ((n : F) * ep.e)⁻¹ =
          ((2 * m_a * m_bc : ℕ) : 𝓞 F) • (((D_dual : F) * (r₀ : F)) * ((m_c : F) * (c * (2 * (n : F) * ep.e)⁻¹))) by
        rw [Algebra.smul_def]; simp only [map_natCast]; push_cast [M_W]; field_simp [hnF, he0]]
      have hm := FractionalIdeal.mul_mem_mul (hDd r₀ r₀.2) (h_inv_c n hn); rw [one_mul] at hm
      exact Submodule.smul_mem _ _ hm
    have h2 : ((n : F) * ep.e * b) * (M_W : F) * c * ((n : F) * ep.e)⁻¹ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show ((n : F) * ep.e * b) * (M_W : F) * c * ((n : F) * ep.e)⁻¹ =
          ((D_dual * m_a * m_c : ℕ) : 𝓞 F) • ((m_bc : F) * (b * c)) by
        rw [Algebra.smul_def]; simp only [map_natCast]; push_cast [M_W]; field_simp [hnF, he0]]
      exact Submodule.smul_mem _ _ (hm_bc b hb)
    rw [sub_mul, sub_mul, sub_mul]; exact Submodule.sub_mem _ h1 h2
  · intro b hb n hn r₀
    have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
    have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (mem_insert_one_four_ne_zero hn)
    have hD2 : ((D / 2 : ℕ) : F) = ((m_glob P 𝔫 * M₀ * M_W : ℕ) : 𝓞 F) * (K_q : F) := by
      dsimp [D, M_half]; rw [Nat.mul_div_right _ two_pos]; simp only [map_natCast]; push_cast; ring
    have hK : (K_q : F) * (((r₀ : F) - (n : F) * ep.e * b) ^ 2 / ((n : F) * ep.e) * c) ∈
        (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have ht1 : (K_q : F) * ((r₀ : F) ^ 2 * (c * ((n : F) * ep.e)⁻¹)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show (K_q : F) * ((r₀ : F) ^ 2 * (c * ((n : F) * ep.e)⁻¹)) =
            ((2 * m_bc * m_b2 : ℕ) : 𝓞 F) • ((((D_dual : F) * r₀) * ((D_dual : F) * r₀)) *
              ((m_c : F) * (c * (2 * (n : F) * ep.e)⁻¹))) by
          rw [Algebra.smul_def]; simp only [map_natCast]; push_cast [K_q]; field_simp [hnF, he0]]
        have hm := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul (hDd r₀ r₀.2) (hDd r₀ r₀.2))
          (h_inv_c n hn)
        rw [one_mul, one_mul] at hm; exact Submodule.smul_mem _ _ hm
      have ht2 : (K_q : F) * (2 * (r₀ : F) * (b * c)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show (K_q : F) * (2 * (r₀ : F) * (b * c)) =
            ((2 * D_dual * m_c * m_b2 : ℕ) : 𝓞 F) • (((D_dual : F) * r₀) * ((m_bc : F) * (b * c))) by
          rw [Algebra.smul_def]; simp only [map_natCast]; push_cast [K_q]; ring]
        have hm := FractionalIdeal.mul_mem_mul (hDd r₀ r₀.2) (hm_bc b hb); rw [one_mul] at hm
        exact Submodule.smul_mem _ _ hm
      have ht3 : (K_q : F) * ((n : F) * (ep.e * b ^ 2 * c)) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show (K_q : F) * ((n : F) * (ep.e * b ^ 2 * c)) =
            ((n * D_dual ^ 2 * m_c * m_bc : ℕ) : 𝓞 F) • ((m_b2 : F) * (ep.e * b ^ 2 * c)) by
          rw [Algebra.smul_def]; push_cast [K_q]; ring]
        exact Submodule.smul_mem _ _ (hm_b2 b hb)
      rw [show (K_q : F) * (((r₀ : F) - (n : F) * ep.e * b) ^ 2 / ((n : F) * ep.e) * c) =
          (K_q : F) * ((r₀ : F) ^ 2 * (c * ((n : F) * ep.e)⁻¹)) -
          (K_q : F) * (2 * (r₀ : F) * (b * c)) + (K_q : F) * ((n : F) * (ep.e * b ^ 2 * c)) by
        field_simp [hnF, he0]; ring]
      exact Submodule.add_mem _ (Submodule.sub_mem _ ht1 ht2) ht3
    rw [hD2, mul_assoc, ← Algebra.smul_def]
    exact one_le_dual_one (Submodule.smul_mem _ _ hK)

end UniversalParameters

end WeylReciprocity

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
