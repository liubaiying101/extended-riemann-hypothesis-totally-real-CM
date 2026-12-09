module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Cusp-set partition, squarefree ideal, and powerset product helpers (`DK23Props` helpers)

Proves `isCoprime_prodIdeal`, `squarefree_prodIdeal`, trivial-modulus `deltaC0`/`deltaCInfty`/
`JSet`/`JSetCompl` evaluations, `cInftySet_iff_not_c0Set_primeIdeal0`, `cInftySet_mul_prodIdeal`,
`powerset_jSet_sum`, and character/norm nonvanishing helpers.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

theorem isCoprime_prodIdeal {F : Type} [Field F] [NumberField F] {𝔞 : (Ideal (𝓞 F))⁰}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔞.1) :
    IsCoprime 𝔞.1 (prodIdeal S).1 := by
  classical
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hnt
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hnt
  have hcoe : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (prodIdeal T).1 = ∏ v ∈ T, v.asIdeal := by
    intro T; induction T using Finset.induction_on with
    | empty => simp [prodIdeal]
    | @insert a s ha ih =>
      simp only [prodIdeal, Finset.prod_insert ha, Submonoid.coe_mul] at ih ⊢
      rw [ih]; rfl
  have hm_le_p : (∏ v ∈ S, v.asIdeal) ≤ m := hcoe S ▸ le_sup_right.trans hm_le
  have hex : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∏ v ∈ T, v.asIdeal) ≤ m →
      ∃ v ∈ T, v.asIdeal ≤ m := by
    intro T; induction T using Finset.induction_on with
    | empty => intro h; rw [Finset.prod_empty, Ideal.one_eq_top] at h; exact absurd (top_le_iff.mp h) hm_max.ne_top
    | @insert a s ha ih =>
      intro h; rw [Finset.prod_insert ha] at h
      rcases hm_max.isPrime.mul_le.mp h with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨v, hvs, hvm⟩ := ih h2
        exact ⟨v, Finset.mem_insert_of_mem hvs, hvm⟩
  obtain ⟨v, hvS, hvm⟩ := hex S hm_le_p
  exact hS v hvS (Ideal.dvd_iff_le.mpr ((v.isMaximal.eq_of_le hm_max.ne_top hvm) ▸ (le_sup_left.trans hm_le)))

theorem squarefree_prodIdeal {F : Type} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Squarefree (prodIdeal S).1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [prodIdeal]
  | @insert a s ha ih =>
    have hpeq : (prodIdeal (insert a s)).1 = a.asIdeal * (prodIdeal s).1 := by
      change (∏ v ∈ insert a s, primeIdeal0 v).1 = _
      rw [Finset.prod_insert ha, Submonoid.coe_mul]; rfl
    rw [hpeq]
    have hcop : IsCoprime a.asIdeal (prodIdeal s).1 :=
      isCoprime_prodIdeal (𝔞 := primeIdeal0 a) fun v hv hd ↦
        ha ((HeightOneSpectrum.ext (a.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hd))).symm ▸ hv)
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime, a.prime.squarefree, ih⟩

theorem idealDiv_one_one {F : Type} [Field F] [NumberField F] :
    idealDiv (1 : (Ideal (𝓞 F))⁰) (1 : (Ideal (𝓞 F))⁰) = 1 := by
  have h := idealDiv_mul_right (1 : (Ideal (𝓞 F))⁰) (1 : (Ideal (𝓞 F))⁰)
  rwa [one_mul] at h

theorem deltaC0_one {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) :
    deltaC0 P 1 𝔫 𝒜 = 1 := by
  have hmem : 𝒜.toCusp P 𝔫 ∈ C0Set 1 𝔫 := fun v hv _ ↦ by
    have hv' : v.asIdeal ∣ ((1 : (Ideal (𝓞 F))⁰).1) := hv
    rw [OneMemClass.coe_one, Ideal.one_eq_top] at hv'
    exact absurd (top_le_iff.mp (Ideal.le_of_dvd hv')) v.isPrime.ne_top
  simp [deltaC0, hmem]

theorem deltaCInfty_one {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) :
    deltaCInfty P 1 𝔫 𝒜 = 1 := by
  have hmem : 𝒜.toCusp P 𝔫 ∈ CInftySet 1 𝔫 := fun v ↦ by
    have he0 : (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)).exponent v = 0 := by
      refine not_not.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp fun hm ↦ ?_)
      have hv' : v.asIdeal ∣ ((1 : (Ideal (𝓞 F))⁰).1) := (Modulus.mem_support_iff _ v).mp hm
      rw [OneMemClass.coe_one, Ideal.one_eq_top] at hv'
      exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hv'))
    simp [he0]
  simp [deltaCInfty, hmem]

theorem jSet_one {F : Type} [Field F] [NumberField F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) : JSet P 𝔫 1 𝒜 = ∅ := by
  ext v; simp only [JSet, Finset.mem_filter, Modulus.mem_support_iff, Finset.notMem_empty,
    iff_false, not_and]
  intro hv
  have hv' : v.asIdeal ∣ (⊤ : Ideal (𝓞 F)) := by simpa [narrowRayModulus, Ideal.one_eq_top] using hv
  exact absurd (top_le_iff.mp (Ideal.le_of_dvd hv')) v.isPrime.ne_top

theorem jSetCompl_one {F : Type} [Field F] [NumberField F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) : JSetCompl P 𝔫 1 𝒜 = ∅ := by
  ext v; simp only [JSetCompl, Finset.mem_filter, Modulus.mem_support_iff, Finset.notMem_empty,
    iff_false, not_and]
  intro hv
  have hv' : v.asIdeal ∣ (⊤ : Ideal (𝓞 F)) := by simpa [narrowRayModulus, Ideal.one_eq_top] using hv
  exact absurd (top_le_iff.mp (Ideal.le_of_dvd hv')) v.isPrime.ne_top

theorem exponent_primeIdeal0_self {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (primeIdeal0 v)).exponent v = 1 := by
  apply le_antisymm
  · by_contra! hgt
    have h2 : v.asIdeal ^ 2 ∣ v.asIdeal :=
      (Modulus.pow_dvd_finitePart_iff_le_exponent (narrowRayModulus (primeIdeal0 v)) v).mpr hgt
    rw [pow_two] at h2
    have h2' : v.asIdeal * v.asIdeal ∣ v.asIdeal * (1 : Ideal (𝓞 F)) := by simpa using h2
    have h1 : v.asIdeal ∣ (1 : Ideal (𝓞 F)) := (mul_dvd_mul_iff_left v.ne_bot).mp h2'
    rw [Ideal.one_eq_top] at h1
    exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd h1))
  · exact (Modulus.pow_dvd_finitePart_iff_le_exponent _ v).mp (by rw [pow_one]; rfl)

theorem exponent_primeIdeal0_ne {F : Type} [Field F] [NumberField F]
    {v w : HeightOneSpectrum (𝓞 F)} (hvw : w ≠ v) :
    (narrowRayModulus (primeIdeal0 v)).exponent w = 0 := by
  refine not_not.mp ((Modulus.mem_support_iff_exponent_ne_zero _ w).not.mp fun hm ↦ ?_)
  have hd : w.asIdeal ∣ v.asIdeal := (Modulus.mem_support_iff _ w).mp hm
  exact hvw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hd)).symm)

theorem cInftySet_iff_not_c0Set_primeIdeal0 {F : Type} [Field F] [NumberField F]
    (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰} {v : HeightOneSpectrum (𝓞 F)}
    (hvn : v.asIdeal ∣ 𝔫.1) (𝒜 : CuspRep F) :
    𝒜.toCusp P 𝔫 ∈ CInftySet (primeIdeal0 v) 𝔫 ↔ 𝒜.toCusp P 𝔫 ∉ C0Set (primeIdeal0 v) 𝔫 := by
  have hn1 : 1 ≤ (narrowRayModulus 𝔫).exponent v :=
    (Modulus.pow_dvd_finitePart_iff_le_exponent _ v).mp (by simpa [narrowRayModulus] using hvn)
  have hmin1 : min ((narrowRayModulus (primeIdeal0 v)).exponent v) ((narrowRayModulus 𝔫).exponent v) = 1 := by
    rw [exponent_primeIdeal0_self]; exact min_eq_left hn1
  have h0_iff : 𝒜.toCusp P 𝔫 ∈ C0Set (primeIdeal0 v) 𝔫 ↔
      Valued.v (invCol (cuspRepToGL P 𝒜) 0 v) ≤ Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) := by
    refine ⟨fun h ↦ h v (dvd_refl _) hvn, fun h w hw _ ↦ ?_⟩
    have hweq : w = v := HeightOneSpectrum.ext
      (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hw)).symm
    exact hweq ▸ h
  have hinf_iff : 𝒜.toCusp P 𝔫 ∈ CInftySet (primeIdeal0 v) 𝔫 ↔
      Valued.v (invCol (cuspRepToGL P 𝒜) 1 v) ≤
        WithZero.exp (-1 : ℤ) *
          max (Valued.v (invCol (cuspRepToGL P 𝒜) 0 v)) (Valued.v (invCol (cuspRepToGL P 𝒜) 1 v)) := by
    refine ⟨fun h ↦ by have hv := h v; rwa [hmin1] at hv, fun h w ↦ ?_⟩
    by_cases hwv : w = v
    · subst hwv; rwa [hmin1]
    · simp [exponent_primeIdeal0_ne hwv]
  rw [h0_iff, hinf_iff]
  set x := Valued.v (invCol (cuspRepToGL P 𝒜) 0 v)
  set y := Valued.v (invCol (cuspRepToGL P 𝒜) 1 v)
  have hmax_ne : max x y ≠ 0 := by
    rcases invCol_ne_zero_pair (cuspRepToGL P 𝒜) v with h0 | h1
    · exact ne_of_gt (lt_of_lt_of_le (Valued.v.pos_iff.mpr h0) (le_max_left _ _))
    · exact ne_of_gt (lt_of_lt_of_le (Valued.v.pos_iff.mpr h1) (le_max_right _ _))
  by_cases hy0 : y = 0
  · have hx0 : x ≠ 0 := fun hx ↦ hmax_ne (by simp [hx, hy0])
    have _ : ¬ x ≤ y := by rw [hy0]; exact not_le_of_gt (pos_iff_ne_zero.mpr hx0)
    simp [hy0, hx0]
  · have hm_iff : y.log < (max x y).log ↔ ¬ x ≤ y := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log hy0, WithZero.exp_log hmax_ne]
      constructor
      · intro hlt hxy; rw [max_eq_right hxy] at hlt; exact lt_irrefl _ hlt
      · intro hnot; exact lt_of_le_of_ne (le_max_right _ _) fun heq ↦
          hnot (le_max_left x y |>.trans heq.symm.le)
    nth_rw 1 [← WithZero.exp_log hy0, ← WithZero.exp_log hmax_ne]
    rw [← WithZero.exp_add, WithZero.exp_le_exp, ← hm_iff]
    omega

theorem cInftySet_mul_prodIdeal {F : Type} [Field F] [NumberField F] (P : PolarizationData F)
    {𝔞 𝔫 : (Ideal (𝓞 F))⁰} (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT : ∀ v ∈ T, ¬ v.asIdeal ∣ 𝔞.1) (𝒜 : CuspRep F) :
    𝒜.toCusp P 𝔫 ∈ CInftySet (𝔞 * prodIdeal T) 𝔫 ↔
      𝒜.toCusp P 𝔫 ∈ CInftySet 𝔞 𝔫 ∧ ∀ v ∈ T, 𝒜.toCusp P 𝔫 ∈ CInftySet (primeIdeal0 v) 𝔫 := by
  classical
  have h1 : ∀ w, w ∈ T → (narrowRayModulus 𝔞).exponent w = 0 := fun w hw ↦
    not_not.mp ((Modulus.mem_support_iff_exponent_ne_zero _ w).not.mp
      (fun hm ↦ hT w hw ((Modulus.mem_support_iff _ w).mp hm)))
  have hexp_mem : ∀ w ∈ T, (narrowRayModulus (𝔞 * prodIdeal T)).exponent w = 1 := fun w hw ↦ by
    apply le_antisymm
    · by_contra! hgt
      have h2w : w.asIdeal ^ 2 ∣ 𝔞.1 * (prodIdeal T).1 :=
        (Modulus.pow_dvd_finitePart_iff_le_exponent _ w).mpr hgt
      have hwa : IsCoprime 𝔞.1 w.asIdeal := by
        have hs := isCoprime_prodIdeal (𝔞 := 𝔞) (S := {w}) fun v hv hd ↦
          hT w (Finset.mem_singleton.mp hv ▸ hw) (Finset.mem_singleton.mp hv ▸ hd)
        simp only [prodIdeal, Finset.prod_singleton, primeIdeal0_val] at hs
        exact hs
      have h2t : w.asIdeal * w.asIdeal ∣ (prodIdeal T).1 := by
        rw [← pow_two]
        exact hwa.symm.pow_left.dvd_of_dvd_mul_left h2w
      exact w.isPrime.ne_top (Ideal.isUnit_iff.mp (squarefree_prodIdeal T w.asIdeal h2t))
    · exact (Modulus.pow_dvd_finitePart_iff_le_exponent _ w).mp (by
        rw [pow_one]
        exact dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr hw) _)
  have hexp_nmem : ∀ w ∉ T,
      (narrowRayModulus (𝔞 * prodIdeal T)).exponent w = (narrowRayModulus 𝔞).exponent w := fun w hw ↦ by
    have hwt : IsCoprime w.asIdeal (prodIdeal T).1 := by
      have hs := isCoprime_prodIdeal (𝔞 := primeIdeal0 w) (S := T) fun v hv hd ↦ by
        have hveq : v = w := HeightOneSpectrum.ext
          (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.le_of_dvd hd)).symm
        exact hw (hveq ▸ hv)
      exact hs
    apply le_antisymm
    · have hd1 : w.asIdeal ^ (narrowRayModulus (𝔞 * prodIdeal T)).exponent w ∣ 𝔞.1 * (prodIdeal T).1 :=
        (Modulus.pow_dvd_finitePart_iff_le_exponent _ w).mpr le_rfl
      have hd2 : w.asIdeal ^ (narrowRayModulus (𝔞 * prodIdeal T)).exponent w ∣ 𝔞.1 :=
        (hwt.pow_left).dvd_of_dvd_mul_right hd1
      exact (Modulus.pow_dvd_finitePart_iff_le_exponent _ w).mp hd2
    · have hd1 : w.asIdeal ^ (narrowRayModulus 𝔞).exponent w ∣ 𝔞.1 :=
        (Modulus.pow_dvd_finitePart_iff_le_exponent _ w).mpr le_rfl
      exact (Modulus.pow_dvd_finitePart_iff_le_exponent _ w).mp (dvd_mul_of_dvd_left hd1 _)
  constructor
  · intro hm
    refine ⟨fun w ↦ ?_, fun v hv w ↦ ?_⟩
    · by_cases hw : w ∈ T
      · simp [h1 w hw]
      · have hmw := hm w; rwa [hexp_nmem w hw] at hmw
    · by_cases hwv : w = v
      · subst hwv
        have hmw := hm w
        rwa [hexp_mem w hv, ← exponent_primeIdeal0_self w] at hmw
      · simp [exponent_primeIdeal0_ne hwv]
  · rintro ⟨ha, hTs⟩ w
    by_cases hw : w ∈ T
    · rw [hexp_mem w hw, ← exponent_primeIdeal0_self w]; exact hTs w hw w
    · rw [hexp_nmem w hw]; exact ha w

theorem powerset_jSet_sum {F : Type} [Field F] [NumberField F] (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) (T : Finset (HeightOneSpectrum (𝓞 F))) (𝒜 : CuspRep F)
    (hpart : ∀ v ∈ T, v.asIdeal ∣ 𝔫.1)
    (w b c : HeightOneSpectrum (𝓞 F) → ℂ) :
    (∑ S ∈ T.powerset, (-1 : ℂ) ^ S.card * (∏ v ∈ S, w v) *
        (∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, b v) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, c v)) =
      (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - w v * b v)) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - w v * c v)) := by
  classical
  let J₀ := JSet P 𝔫 (prodIdeal T) 𝒜
  let Jinf := JSetCompl P 𝔫 (prodIdeal T) 𝒜
  have hJ₀_sub : J₀ ⊆ T := fun v hv ↦ by
    simp only [J₀, JSet, Finset.mem_filter, Modulus.mem_support_iff] at hv
    exact prime_dvd_prodIdeal_iff.mp hv.1
  have hJinf_eq : Jinf = T \ J₀ := by
    ext v
    simp only [Jinf, J₀, JSetCompl, JSet, Finset.mem_sdiff, Finset.mem_filter,
      Modulus.mem_support_iff]
    rw [show (narrowRayModulus (prodIdeal T)).finitePart = (prodIdeal T).1 from rfl,
      prime_dvd_prodIdeal_iff]
    constructor
    · rintro ⟨hvT, hinf⟩
      exact ⟨hvT, fun ⟨_, h0⟩ ↦ ((cInftySet_iff_not_c0Set_primeIdeal0 P (hpart v hvT) 𝒜).mp hinf) h0⟩
    · rintro ⟨hvT, hnot⟩
      refine ⟨hvT, (cInftySet_iff_not_c0Set_primeIdeal0 P (hpart v hvT) 𝒜).mpr fun h0 ↦ hnot ⟨hvT, h0⟩⟩
  have hJS₀ : ∀ S ∈ T.powerset, JSet P 𝔫 (prodIdeal S) 𝒜 = S ∩ J₀ := fun S hS ↦ by
    ext v; simp only [J₀, JSet, Finset.mem_inter, Finset.mem_filter, Modulus.mem_support_iff]
    rw [show (narrowRayModulus (prodIdeal S)).finitePart = (prodIdeal S).1 from rfl,
      show (narrowRayModulus (prodIdeal T)).finitePart = (prodIdeal T).1 from rfl,
      prime_dvd_prodIdeal_iff, prime_dvd_prodIdeal_iff]
    exact ⟨fun ⟨hvS, h0⟩ ↦ ⟨hvS, Finset.mem_powerset.mp hS hvS, h0⟩, fun ⟨hvS, _, h0⟩ ↦ ⟨hvS, h0⟩⟩
  have hJSinf : ∀ S ∈ T.powerset, JSetCompl P 𝔫 (prodIdeal S) 𝒜 = S \ J₀ := fun S hS ↦ by
    ext v; simp only [J₀, JSetCompl, JSet, Finset.mem_sdiff, Finset.mem_filter,
      Modulus.mem_support_iff]
    rw [show (narrowRayModulus (prodIdeal S)).finitePart = (prodIdeal S).1 from rfl,
      show (narrowRayModulus (prodIdeal T)).finitePart = (prodIdeal T).1 from rfl,
      prime_dvd_prodIdeal_iff, prime_dvd_prodIdeal_iff]
    constructor
    · rintro ⟨hvS, hinf⟩
      have hvT := Finset.mem_powerset.mp hS hvS
      exact ⟨hvS, fun ⟨_, h0⟩ ↦ ((cInftySet_iff_not_c0Set_primeIdeal0 P (hpart v hvT) 𝒜).mp hinf) h0⟩
    · rintro ⟨hvS, hnot⟩
      have hvT := Finset.mem_powerset.mp hS hvS
      exact ⟨hvS, (cInftySet_iff_not_c0Set_primeIdeal0 P (hpart v hvT) 𝒜).mpr fun h0 ↦ hnot ⟨hvT, h0⟩⟩
  let f : HeightOneSpectrum (𝓞 F) → ℂ := fun v ↦ -(w v * if v ∈ J₀ then b v else c v)
  have hsum : (∑ S ∈ T.powerset, (-1 : ℂ) ^ S.card * (∏ v ∈ S, w v) *
        (∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, b v) *
        (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, c v)) =
      ∑ S ∈ T.powerset, ∏ v ∈ S, f v := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hJS₀ S hS, hJSinf S hS]
    have hsplit : (∏ v ∈ S, f v) = (∏ v ∈ S ∩ J₀, f v) * (∏ v ∈ S \ J₀, f v) :=
      (Finset.prod_inter_mul_prod_sdiff S J₀ f).symm
    rw [hsplit]
    have hcard : S.card = (S ∩ J₀).card + (S \ J₀).card :=
      (Finset.card_inter_add_card_sdiff S J₀).symm
    have hSsplit : (∏ v ∈ S, w v) = (∏ v ∈ S ∩ J₀, w v) * (∏ v ∈ S \ J₀, w v) :=
      (Finset.prod_inter_mul_prod_sdiff S J₀ w).symm
    rw [hcard, pow_add, hSsplit]
    have h1 : (∏ v ∈ S ∩ J₀, f v) = (-1 : ℂ) ^ (S ∩ J₀).card * (∏ v ∈ S ∩ J₀, w v) * (∏ v ∈ S ∩ J₀, b v) := by
      have : (∏ v ∈ S ∩ J₀, f v) = ∏ v ∈ S ∩ J₀, ((-1 : ℂ) * (w v * b v)) :=
        Finset.prod_congr rfl fun v hv ↦ by simp [f, (Finset.mem_inter.mp hv).2]
      rw [this, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    have h2 : (∏ v ∈ S \ J₀, f v) = (-1 : ℂ) ^ (S \ J₀).card * (∏ v ∈ S \ J₀, w v) * (∏ v ∈ S \ J₀, c v) := by
      have : (∏ v ∈ S \ J₀, f v) = ∏ v ∈ S \ J₀, ((-1 : ℂ) * (w v * c v)) :=
        Finset.prod_congr rfl fun v hv ↦ by simp [f, (Finset.mem_sdiff.mp hv).2]
      rw [this, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    rw [h1, h2]; ring
  change _ = (∏ v ∈ J₀, _) * (∏ v ∈ Jinf, _)
  rw [hsum, ← Finset.prod_one_add, hJinf_eq, ← Finset.prod_sdiff hJ₀_sub, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    dsimp only [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h, sub_eq_add_neg]
  · refine Finset.prod_congr rfl fun v hv ↦ ?_
    dsimp only [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hv).2, sub_eq_add_neg]

theorem charOnIdeal_ne_zero {F : Type} [Field F] [NumberField F] {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) {v : HeightOneSpectrum (𝓞 F)} (hv : ¬ v.asIdeal ∣ 𝔠.1) :
    charOnIdeal ψ v.asIdeal ≠ 0 := by
  have hmem : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔠) :=
    Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, fun w hw hd ↦
      hv ((HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hd))).symm ▸
        ((Modulus.mem_support_iff _ w).mp hw))⟩)
  simp [charOnIdeal, hmem, Units.ne_zero]

theorem charOnIdeal_one_prime {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    charOnIdeal (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) v.asIdeal = 1 := by
  have hv : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)) :=
    Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, fun w hw _ ↦ by
      have hw1 : w.asIdeal ∣ ((1 : (Ideal (𝓞 F))⁰).1) := (Modulus.mem_support_iff _ w).mp hw
      rw [OneMemClass.coe_one, Ideal.one_eq_top] at hw1
      exact absurd (top_le_iff.mp (Ideal.le_of_dvd hw1)) w.isPrime.ne_top⟩)
  simp [charOnIdeal, hv]

theorem absNorm_ne_zero_C {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_of_ne_zero v.ne_bot))

end Lib.HilbertModularForms
