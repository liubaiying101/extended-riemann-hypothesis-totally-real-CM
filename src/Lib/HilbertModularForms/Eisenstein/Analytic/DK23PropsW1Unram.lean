module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsConstHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsPVal
import Lib.HilbertModularForms.Eisenstein.Analytic.HasEisenstein
import Lib.HilbertModularForms.Eisenstein.Analytic.LevelRaisedConst
import Lib.HilbertModularForms.Eisenstein.Analytic.NormConstTerm

/-!
# Constant Terms of `W_1` on `CuspPUnram` (Dasgupta–Kakde 2023, Proposition 8.12)

Computes the normalized constant term of `W_1(ψ, 1)` on `CuspPUnram p 𝔫` when the `p`-part
`pPartIdeal p 𝔫 ≠ 1` divides `𝔠`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

/-- Constant terms of `W_1(ψ, 1)` on `CuspPUnram p 𝔫` when `𝔓 ≠ 1` divides `𝔠`
(`DK23 Prop 8.12`, `BS2 Lemma 5.0`, `Change 74`). -/
theorem constTerm_W1_pUnram (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔠 : (Ideal (𝓞 F))⁰)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ)
    (hoddψ : IsTotallyOddChar ψ) (hsq : Squarefree (imprimitivePart ψ).1)
    (hcop : IsCoprime (finiteConductor0 ψ).1 (imprimitivePart ψ).1)
    (hT : ∀ v ∈ T, ¬ v.asIdeal ∣ 𝔠.1) :
    let 𝔫 := wkLevel 𝔠 T ∅ .one
    pPartIdeal p 𝔫 ≠ 1 → (pPartIdeal p 𝔫).1 ∣ 𝔠.1 →
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 →
        let 𝔠₀ := finiteConductor0 ψ
        let 𝔠₁ := imprimitivePart ψ
        normConstTerm P 1 𝔫 (analyticWk P 1 𝔠 T ∅ ψ .one) 𝒜 =
          deltaCInfty P (𝔠₀ * prodIdeal T) 𝔫 𝒜 *
            evalSignedChar (rayCharPrimFin ψ)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
            (rayCharLValueST ψ ∅ T 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
            (∏ v ∈ JSet P 𝔫 𝔠₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
            (∏ v ∈ JSetCompl P 𝔫 𝔠₁ 𝒜, ((1 : ℂ) - rayCharPrimEval ψ v)) := by
  classical
  intro 𝔫 hpne hpdvd 𝒜 h𝒜 𝔠₀ 𝔠₁
  have hsgn : HasCompatibleSign 1 ψ (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) :=
    fun w ↦ by rw [hoddψ w, charSign_one, add_zero]; rfl
  have hnotex : ¬ (Module.finrank ℚ F = 1 ∧ (1 : ℤ) = 2 ∧
      RayClassCharacter.conductor ψ = Modulus.one F ∧
      RayClassCharacter.conductor (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = Modulus.one F) := by
    rintro ⟨_, h12, _⟩; exact absurd h12 (by decide)
  have hE := hasEisenstein_all P 1 le_rfl 𝔠 1 ψ 1 hsgn hnotex
  have hEmem := eisensteinSeries_mem P 1 𝔠 1 ψ 1 hE
  have hlev : ∀ S ∈ T.powerset, levelRaise 1 (prodIdeal S)
      (eisensteinSeries P 1 𝔠 1 ψ 1) ∈ ModularForms 1 (K1 𝔫) := fun S hS ↦ by
    have hdvd : (𝔠 * 1 * prodIdeal S).1 ∣ 𝔫.1 := by
      rw [mul_one, show 𝔫 = 𝔠 * prodIdeal T from rfl]
      change 𝔠.1 * (prodIdeal S).1 ∣ 𝔠.1 * (prodIdeal T).1
      exact mul_dvd_mul_left _ (prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hS))
    exact ModularForms_antitone 1 (K1_antitone_of_dvd hdvd) (levelRaise_mem hEmem.1)
  have hmem : ∀ S ∈ T.powerset, smoothCoeff 1 ψ S • levelRaise 1 (prodIdeal S)
      (eisensteinSeries P 1 𝔠 1 ψ 1) ∈ ModularForms 1 (K1 𝔫) := fun S hS ↦
    Submodule.smul_mem _ _ (hlev S hS)
  have hsum : normConstTerm P 1 𝔫 (analyticWk P 1 𝔠 T ∅ ψ .one) 𝒜 =
      ∑ S ∈ T.powerset, smoothCoeff 1 ψ S * normConstTerm P 1 𝔫
        (levelRaise 1 (prodIdeal S) (eisensteinSeries P 1 𝔠 1 ψ 1)) 𝒜 := by
    simp only [analyticWk, eisensteinVariant, analyticW, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [normConstTerm_sum P T.powerset _ hmem 𝒜]
    exact Finset.sum_congr rfl fun S hS ↦ normConstTerm_smul P _ (hlev S hS) 𝒜
  have hdeltaC0 : deltaC0 P 𝔠 𝔫 𝒜 = 0 := by
    have hpnt : (pPartIdeal p 𝔫).1 ≠ ⊤ := fun ht ↦ hpne (Subtype.ext (ht.trans Ideal.one_eq_top.symm))
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hpnt
    let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm_max.isPrime, fun hbot ↦
      nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2 (bot_unique (hbot ▸ hm_le))⟩
    have hv_p : v.asIdeal ∣ (pPartIdeal p 𝔫).1 := Ideal.dvd_iff_le.mpr hm_le
    have hv_c : v.asIdeal ∣ 𝔠.1 := dvd_trans hv_p hpdvd
    have hv_n : v.asIdeal ∣ 𝔫.1 := dvd_mul_of_dvd_left hv_c _
    have hexp_p : 1 ≤ (narrowRayModulus (pPartIdeal p 𝔫)).exponent v :=
      (Modulus.pow_dvd_finitePart_iff_le_exponent _ v).mp (by simpa [narrowRayModulus] using hv_p)
    have hexp_n : 1 ≤ (narrowRayModulus 𝔫).exponent v :=
      (Modulus.pow_dvd_finitePart_iff_le_exponent _ v).mp (by simpa [narrowRayModulus] using hv_n)
    have he1 : 1 ≤ min ((narrowRayModulus (pPartIdeal p 𝔫)).exponent v) ((narrowRayModulus 𝔫).exponent v) :=
      le_min hexp_p hexp_n
    have hinf_v := h𝒜 v
    have hnot0 : ¬ 𝒜.toCusp P 𝔫 ∈ C0Set 𝔠 𝔫 := fun h0 ↦ by
      have hxy := h0 v hv_c hv_n
      set x := Valued.v (invCol (cuspRepToGL P 𝒜) 0 v)
      set y := Valued.v (invCol (cuspRepToGL P 𝒜) 1 v)
      have hy0 : y ≠ 0 := by
        intro hy
        have hx0 : x = 0 := le_antisymm (by simpa [hy] using hxy) zero_le
        rcases invCol_ne_zero_pair (cuspRepToGL P 𝒜) v with h00 | h10
        · exact h00 (Valued.v.zero_iff.mp hx0)
        · exact h10 (Valued.v.zero_iff.mp hy)
      have hm_le : max x y = y := max_eq_right hxy
      rw [hm_le] at hinf_v
      have hypos : 0 < y := pos_iff_ne_zero.mpr hy0
      have hexp_lt : WithZero.exp (-((min ((narrowRayModulus (pPartIdeal p 𝔫)).exponent v)
          ((narrowRayModulus 𝔫).exponent v) : ℕ) : ℤ)) < 1 := by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
      have hlt := mul_lt_of_lt_one_left hypos hexp_lt
      exact not_lt_of_ge hinf_v hlt
    simp [deltaC0, hnot0]
  have hcop_1 : ∀ x : Ideal (𝓞 F), IsCoprime x (1 : (Ideal (𝓞 F))⁰).1 := fun _ ↦
    isCoprime_one_right
  have hsq1 : Squarefree (1 : (Ideal (𝓞 F))⁰).1 := by
    rw [show (1 : (Ideal (𝓞 F))⁰).1 = (prodIdeal (F := F) ∅).1 from by simp [prodIdeal]]
    exact squarefree_prodIdeal ∅
  have hfc_1 : finiteConductor0 (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := finCond_one
  have himp_1 : imprimitivePart (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) = 1 := by
    rw [imprimitivePart, hfc_1]; exact idealDiv_one_one
  let T₂ := deltaCInfty P 𝔠₀ 𝔫 𝒜 * evalSignedChar (rayCharPrimFin ψ)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ *
    (rayCharLValue ψ 0 / (2 : ℂ) ^ Module.finrank ℚ F) *
    (∏ v ∈ JSet P 𝔫 𝔠₁ 𝒜, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
    (∏ v ∈ JSetCompl P 𝔫 𝔠₁ 𝒜, ((1 : ℂ) - rayCharPrimEval ψ v))
  have hterm : ∀ S ∈ T.powerset,
      smoothCoeff 1 ψ S * normConstTerm P 1 𝔫
        (levelRaise 1 (prodIdeal S) (eisensteinSeries P 1 𝔠 1 ψ 1)) 𝒜 =
      T₂ * ((-1 : ℂ) ^ S.card * (∏ v ∈ S, charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ)) *
          (∏ v ∈ JSet P 𝔫 (prodIdeal S) 𝒜, (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹) *
          (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, (1 : ℂ))) := fun S hS ↦ by
    have hct := constTerm_levelRaised_eq_one P 𝔠 1 (prodIdeal T) (prodIdeal S)
      ψ 1 hsgn (hcop_1 _) hsq hcop (by rw [himp_1]; exact hsq1)
      (by rw [hfc_1, himp_1]; exact hcop_1 _) (squarefree_prodIdeal T)
      (by rw [mul_one]; exact isCoprime_prodIdeal hT)
      (prodIdeal_dvd_prodIdeal (Finset.mem_powerset.mp hS)) 𝒜
    have hneq : 𝔠 * 1 * prodIdeal T = 𝔫 := by rw [mul_one]; rfl
    rw [hneq] at hct
    rw [hct, hdeltaC0, zero_mul, zero_mul, zero_mul, zero_mul, zero_mul, zero_add,
      deltaC0_one, mul_one, himp_1, jSet_one, eisPVal_triv_left]
    have hpow : smoothCoeff 1 ψ S = (-1 : ℂ) ^ S.card *
        ∏ v ∈ S, charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) := by
      simp [smoothCoeff]
    have h2b : (∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜,
        (charOnIdeal (1 : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) →* ℂˣ) v.asIdeal)⁻¹) =
        ∏ v ∈ JSetCompl P 𝔫 (prodIdeal S) 𝒜, (1 : ℂ) :=
      Finset.prod_congr rfl fun v _ ↦ by rw [charOnIdeal_one_prime, inv_one]
    rw [hpow, h2b]
    dsimp only [T₂, 𝔠₀, 𝔠₁]
    exact (fun w d e l pinf pj0 p2a p2b : ℂ ↦ by ring :
      ∀ w d e l pinf pj0 p2a p2b : ℂ,
        w * (d * (e * l * pinf) * pj0 * p2a * p2b) = (d * e * l * pj0 * pinf) * (w * p2a * p2b))
      _ _ _ _ _ _ _ _
  rw [hsum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hpart : ∀ v ∈ T, v.asIdeal ∣ 𝔫.1 := fun v hv ↦ by
    rw [show 𝔫 = 𝔠 * prodIdeal T from rfl]
    exact dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr hv) _
  rw [powerset_jSet_sum P 𝔫 T 𝒜 hpart
      (fun v ↦ charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))
      (fun v ↦ (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹)
      (fun _ ↦ (1 : ℂ))]
  have hT_c₀ : ∀ v ∈ T, ¬ v.asIdeal ∣ 𝔠₀.1 := fun v hv hd ↦
    hT v hv (dvd_trans hd (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd ψ)).1)
  by_cases hJ0 : JSet P 𝔫 (prodIdeal T) 𝒜 = ∅
  · have hJinf : JSetCompl P 𝔫 (prodIdeal T) 𝒜 = T := by
      ext v; simp only [JSetCompl, Finset.mem_filter, Modulus.mem_support_iff]
      rw [show (narrowRayModulus (prodIdeal T)).finitePart = (prodIdeal T).1 from rfl,
        prime_dvd_prodIdeal_iff]
      refine ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, (cInftySet_iff_not_c0Set_primeIdeal0 P (hpart v hv) 𝒜).mpr
        fun h0 ↦ Finset.notMem_empty v (hJ0 ▸ Finset.mem_filter.mpr
          ⟨(Modulus.mem_support_iff _ v).mpr (prime_dvd_prodIdeal_iff.mpr hv), h0⟩)⟩⟩
    have hdelta : deltaCInfty P 𝔠₀ 𝔫 𝒜 = deltaCInfty P (𝔠₀ * prodIdeal T) 𝔫 𝒜 := by
      have hc : 𝒜.toCusp P 𝔫 ∈ CInftySet (𝔠₀ * prodIdeal T) 𝔫 ↔ 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔠₀ 𝔫 := by
        rw [cInftySet_mul_prodIdeal P T hT_c₀ 𝒜]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v hv ↦ by
          have := Finset.mem_filter.mp (hJinf ▸ hv); exact this.2⟩⟩
      simp [deltaCInfty, hc]
    have hST : rayCharLValueST ψ ∅ T 0 = rayCharLValue ψ 0 *
        ∏ v ∈ T, ((1 : ℂ) - charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ)) := by
      simp only [rayCharLValueST, Finset.prod_empty, mul_one, sub_zero, Complex.cpow_one]
      congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [rayCharPrimEval_eq_charOnIdeal ψ (hT v hv)]
    rw [hJ0, Finset.prod_empty, one_mul, hJinf]
    dsimp only [T₂]; rw [hdelta, hST]
    simp only [mul_one]
    exact (fun a b l d x y p : ℂ ↦ by ring :
      ∀ a b l d x y p : ℂ, a * b * (l / d) * x * y * p = a * b * ((l * p) / d) * x * y)
      _ _ _ _ _ _ _
  · obtain ⟨v₀, hv₀⟩ := Finset.ne_empty_iff_nonempty.mp hJ0
    have hv₀T : v₀ ∈ T := prime_dvd_prodIdeal_iff.mp
      ((Modulus.mem_support_iff _ v₀).mp (Finset.mem_filter.mp hv₀).1)
    have hv₀_0 : 𝒜.toCusp P 𝔫 ∈ C0Set (primeIdeal0 v₀) 𝔫 := (Finset.mem_filter.mp hv₀).2
    have hnot_inf : 𝒜.toCusp P 𝔫 ∉ CInftySet (𝔠₀ * prodIdeal T) 𝔫 := fun hinf ↦
      ((cInftySet_iff_not_c0Set_primeIdeal0 P (hpart v₀ hv₀T) 𝒜).mp
        (((cInftySet_mul_prodIdeal P T hT_c₀ 𝒜).mp hinf).2 v₀ hv₀T)) hv₀_0
    have hdelta0 : deltaCInfty P (𝔠₀ * prodIdeal T) 𝔫 𝒜 = 0 := by simp [deltaCInfty, hnot_inf]
    have hne0 : charOnIdeal ψ v₀.asIdeal * (Ideal.absNorm v₀.asIdeal : ℂ) ≠ 0 :=
      mul_ne_zero (charOnIdeal_ne_zero ψ (hT v₀ hv₀T)) (absNorm_ne_zero_C v₀)
    have hzero : (∏ v ∈ JSet P 𝔫 (prodIdeal T) 𝒜, ((1 : ℂ) - charOnIdeal ψ v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) * (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ))⁻¹)) = 0 :=
      Finset.prod_eq_zero hv₀ (by rw [mul_inv_cancel₀ hne0, sub_self])
    rw [hzero, zero_mul, mul_zero, hdelta0, zero_mul, zero_mul, zero_mul, zero_mul]

end Lib.HilbertModularForms
