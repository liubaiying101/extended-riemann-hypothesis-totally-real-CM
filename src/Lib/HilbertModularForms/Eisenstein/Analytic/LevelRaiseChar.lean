module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Cusp-subset invariance and `eisPVal` transformation under the level-raising shift `𝒜 ↦ 𝒜'`

Proves that `deltaCInfty`, `deltaC0`, `JSet`, and `JSetCompl` at ideals dividing `𝔫₀` are
preserved under the shifted cusp `𝒜'` (`cuspSets_shiftedCusp`), and that `eisPVal P k χ₁ χ₂ 𝒜'`
acquires the exact character factor `(∏_{J_𝔪} χ₂(v)⁻¹) (∏_{J_𝔪^c} χ₁(v)⁻¹)` (`eisPVal_shiftedCusp`).
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

private lemma not_dvd_of_mem_jSet_or_compl {F : Type} [Field F] [NumberField F] {𝔫₀ 𝔩 𝔪 : (Ideal (𝓞 F))⁰}
    (hcopl : IsCoprime 𝔫₀.1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1) {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∈ (narrowRayModulus 𝔪).support) : ¬ v.asIdeal ∣ 𝔫₀.1 := fun hvn ↦ by
  have hvl : v.asIdeal ∣ 𝔩.1 := dvd_trans ((Modulus.mem_support_iff _ v).mp hv) hml
  exact v.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hcopl).symm.trans_le
    (sup_le (Ideal.le_of_dvd hvn) (Ideal.le_of_dvd hvl))))

private lemma cInftySet_iff_dvd_cuspC' (P : PolarizationData F) {𝔟 𝔫 : (Ideal (𝓞 F))⁰}
    (h : 𝔟.1 ∣ 𝔫.1) (𝒜 : CuspRep F) :
    𝒜.toCusp P 𝔫 ∈ CInftySet 𝔟 𝔫 ↔ 𝔟.1 ∣ cuspC P 𝒜 := by
  have hmul : idealDiv 𝔫 𝔟 * 𝔟 = 𝔫 := by rw [mul_comm]; exact (idealDiv_spec h).symm
  conv_lhs => rw [← hmul]
  exact cInftySet_iff_dvd_cuspC P (idealDiv 𝔫 𝔟) 𝔟 𝒜

private lemma c0Set_iff_not_dvd_cuspC (P : PolarizationData F) {𝔟 𝔫 : (Ideal (𝓞 F))⁰}
    (h : 𝔟.1 ∣ 𝔫.1) (𝒜 : CuspRep F) :
    𝒜.toCusp P 𝔫 ∈ C0Set 𝔟 𝔫 ↔
      ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔟.1 → ¬ v.asIdeal ∣ cuspC P 𝒜 := by
  constructor
  · intro h0 v hvb hdc
    have hle := h0 v hvb (dvd_trans hvb h)
    by_cases hc0 : 𝒜.c = 0
    · have h10 : invCol (cuspRepToGL P 𝒜) 1 v = 0 := by
        rw [(invCol_cuspRepToGL P 𝒜 v).2, hc0, map_zero]
      have h00 : invCol (cuspRepToGL P 𝒜) 0 v = 0 := by
        rw [h10, map_zero] at hle; exact Valued.v.zero_iff.mp (le_antisymm hle zero_le)
      exact (invCol_ne_zero_pair (cuspRepToGL P 𝒜) v).elim (· h00) (· h10)
    · exact not_le_of_gt ((cuspC_dvd_iff_val_lt P 𝒜 hc0 v).mp hdc) hle
  · intro hnd v hvb _
    have hnv := hnd v hvb
    have hc_ne : cuspC P 𝒜 ≠ ⊥ := fun hbot ↦ hnv (hbot ▸ dvd_zero _)
    have hc0 : 𝒜.c ≠ 0 := fun hc0_eq ↦ hc_ne <| by
      rw [← FractionalIdeal.coeIdeal_eq_zero (R := 𝓞 F) (K := F), cuspC_coe_eq, hc0_eq]
      simp
    exact not_lt.mp fun hlt ↦ hnv ((cuspC_dvd_iff_val_lt P 𝒜 hc0 v).mpr hlt)

/-- Preservation of `deltaCInfty`, `deltaC0`, `JSet`, and `JSetCompl` for ideals `𝔞 ∣ 𝔫₀` under
the level-raising cusp shift `𝒜 ↦ 𝒜'`. -/
theorem cuspSets_shiftedCusp (P : PolarizationData F) (𝔫₀ 𝔩 𝔪 𝔞 : (Ideal (𝓞 F))⁰)
    (hsql : Squarefree 𝔩.1) (hcopl : IsCoprime 𝔫₀.1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1) (ha : 𝔞.1 ∣ 𝔫₀.1)
    (𝒜 𝒜' : CuspRep F)
    (hC : (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) =
      (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) *
        ((FractionalIdeal.mk0 F (prodIdeal (JSetCompl P (𝔫₀ * 𝔩) 𝔪 𝒜)))⁻¹ :
          FractionalIdeal (𝓞 F)⁰ F)) :
    deltaCInfty P 𝔞 𝔫₀ 𝒜' = deltaCInfty P 𝔞 (𝔫₀ * 𝔩) 𝒜 ∧
    deltaC0 P 𝔞 𝔫₀ 𝒜' = deltaC0 P 𝔞 (𝔫₀ * 𝔩) 𝒜 ∧
    JSet P 𝔫₀ 𝔞 𝒜' = JSet P (𝔫₀ * 𝔩) 𝔞 𝒜 ∧
    JSetCompl P 𝔫₀ 𝔞 𝒜' = JSetCompl P (𝔫₀ * 𝔩) 𝔞 𝒜 := by
  classical
  let _ := hsql
  let 𝔪Inf := prodIdeal (JSetCompl P (𝔫₀ * 𝔩) 𝔪 𝒜)
  have hc_bot : cuspC P 𝒜 = ⊥ → cuspC P 𝒜' = ⊥ := fun hc ↦ by
    rw [← FractionalIdeal.coeIdeal_eq_zero (R := 𝓞 F) (K := F), hC, hc]; simp
  have hc_ne : cuspC P 𝒜 ≠ ⊥ → cuspC P 𝒜' ≠ ⊥ := fun hc hbot ↦
    (mul_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr hc)
      (inv_ne_zero (Units.ne_zero (FractionalIdeal.mk0 F 𝔪Inf)))) (by rw [← hC, hbot]; simp)
  have hcount_eq : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫₀.1 →
      FractionalIdeal.count F v (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.count F v (cuspC P 𝒜 : FractionalIdeal (𝓞 F)⁰ F) := fun v hvn ↦ by
    by_cases hc : cuspC P 𝒜 = ⊥
    · rw [hc, hc_bot hc]
    · have hnd : ¬ v.asIdeal ∣ 𝔪Inf.1 := fun hd ↦
        not_dvd_of_mem_jSet_or_compl hcopl hml (Finset.mem_filter.mp (prime_dvd_prodIdeal_iff.mp hd)).1 hvn
      have hcnt0 : FractionalIdeal.count F v (FractionalIdeal.mk0 F 𝔪Inf : FractionalIdeal (𝓞 F)⁰ F) = 0 :=
        (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔪Inf.2)).mpr hnd
      rw [hC, FractionalIdeal.count_mul F v (FractionalIdeal.coeIdeal_ne_zero.mpr hc)
          (inv_ne_zero (Units.ne_zero _)),
        FractionalIdeal.count_inv F v (FractionalIdeal.mk0 F 𝔪Inf : FractionalIdeal (𝓞 F)⁰ F),
        hcnt0, neg_zero, add_zero]
  have hdvd_v : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫₀.1 →
      (v.asIdeal ∣ cuspC P 𝒜' ↔ v.asIdeal ∣ cuspC P 𝒜) := fun v hvn ↦ by
    by_cases hc : cuspC P 𝒜 = ⊥
    · rw [hc, hc_bot hc]
    · rw [← not_iff_not, ← FractionalIdeal.count_coeIdeal_eq_zero_iff (K := F) (v := v) (hc_ne hc),
        ← FractionalIdeal.count_coeIdeal_eq_zero_iff (K := F) (v := v) hc, hcount_eq v hvn]
  have hdvd_a : 𝔞.1 ∣ cuspC P 𝒜' ↔ 𝔞.1 ∣ cuspC P 𝒜 := by
    by_cases hc : cuspC P 𝒜 = ⊥
    · rw [hc, hc_bot hc]
    · have hdvd_iff : ∀ (ℭ : Ideal (𝓞 F)) (hℭ : ℭ ≠ ⊥),
          𝔞.1 ∣ ℭ ↔ ∀ v, ((narrowRayModulus 𝔞).exponent v : ℤ) ≤
            FractionalIdeal.count F v (ℭ : FractionalIdeal (𝓞 F)⁰ F) := fun ℭ hℭ ↦ by
        let mc : Modulus F := narrowRayModulus ⟨ℭ, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hℭ)⟩
        have hcc : ∀ v, FractionalIdeal.count F v (ℭ : FractionalIdeal (𝓞 F)⁰ F) = (mc.exponent v : ℤ) := fun v ↦ by
          rw [FractionalIdeal.count_coeIdeal F v hℭ, Modulus.exponent_def]; rfl
        simp_rw [hcc, Int.ofNat_le]
        exact ⟨fun h v ↦ Modulus.exponent_mono ((Modulus.dvd_iff (𝔪 := narrowRayModulus 𝔞) (𝔫 := mc)).mpr
            ⟨h, Finset.Subset.refl _⟩) v,
          fun h ↦ Ideal.dvd_iff_le.mpr fun y hy ↦ (narrowRayModulus 𝔞).mem_finitePart_of_forall_mem_pow_exponent
            fun v _ ↦ (Ideal.pow_le_pow_right (h v)) (Ideal.dvd_iff_le.mp (mc.pow_exponent_dvd_finitePart v) hy)⟩
      rw [hdvd_iff (cuspC P 𝒜') (hc_ne hc), hdvd_iff (cuspC P 𝒜) hc]
      refine forall_congr' fun v ↦ ?_
      by_cases hva : v.asIdeal ∣ 𝔞.1
      · rw [hcount_eq v (dvd_trans hva ha)]
      · have hexp0 : (narrowRayModulus 𝔞).exponent v = 0 :=
          not_not.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp fun hm ↦
            hva ((Modulus.mem_support_iff _ v).mp hm))
        simp only [hexp0, Nat.cast_zero]
        exact ⟨fun _ ↦ FractionalIdeal.count_coeIdeal_nonneg F v (cuspC P 𝒜),
          fun _ ↦ FractionalIdeal.count_coeIdeal_nonneg F v (cuspC P 𝒜')⟩
  have ha_nl : 𝔞.1 ∣ (𝔫₀ * 𝔩).1 := dvd_trans ha (by rw [Submonoid.coe_mul]; exact dvd_mul_right _ _)
  have hc0_iff : 𝒜'.toCusp P 𝔫₀ ∈ C0Set 𝔞 𝔫₀ ↔ 𝒜.toCusp P (𝔫₀ * 𝔩) ∈ C0Set 𝔞 (𝔫₀ * 𝔩) := by
    rw [c0Set_iff_not_dvd_cuspC P ha, c0Set_iff_not_dvd_cuspC P ha_nl]
    exact forall₂_congr fun v hv ↦ not_congr (hdvd_v v (dvd_trans hv ha))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [deltaCInfty, cInftySet_iff_dvd_cuspC' P ha, cInftySet_iff_dvd_cuspC' P ha_nl, hdvd_a]
  · simp only [deltaC0, hc0_iff]
  · ext v
    simp only [JSet, Finset.mem_filter, Modulus.mem_support_iff, narrowRayModulus_finitePart]
    refine and_congr_right fun hv ↦ ?_
    have hvn0 : (primeIdeal0 v).1 ∣ 𝔫₀.1 := dvd_trans hv ha
    have hvn0_nl : (primeIdeal0 v).1 ∣ (𝔫₀ * 𝔩).1 :=
      dvd_trans hvn0 (by rw [Submonoid.coe_mul]; exact dvd_mul_right _ _)
    rw [c0Set_iff_not_dvd_cuspC P hvn0, c0Set_iff_not_dvd_cuspC P hvn0_nl]
    refine forall₂_congr fun w hw ↦ not_congr (hdvd_v w (dvd_trans hw hvn0))
  · ext v
    simp only [JSetCompl, Finset.mem_filter, Modulus.mem_support_iff, narrowRayModulus_finitePart]
    refine and_congr_right fun hv ↦ ?_
    have hvn0 : (primeIdeal0 v).1 ∣ 𝔫₀.1 := dvd_trans hv ha
    have hvn0_nl : (primeIdeal0 v).1 ∣ (𝔫₀ * 𝔩).1 :=
      dvd_trans hvn0 (by rw [Submonoid.coe_mul]; exact dvd_mul_right _ _)
    rw [cInftySet_iff_dvd_cuspC' P hvn0, cInftySet_iff_dvd_cuspC' P hvn0_nl]
    exact hdvd_v v hvn0

private lemma charOnFracIdeal_mul_primeTo {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (A : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJ : J ∈ idealsPrimeTo (narrowRayModulus 𝔫)) :
    charOnFracIdeal χ (A * J) = charOnFracIdeal χ J * charOnFracIdeal χ A := by
  classical
  by_cases hA : A ∈ idealsPrimeTo (narrowRayModulus 𝔫)
  · have hAJ : A * J ∈ idealsPrimeTo (narrowRayModulus 𝔫) := (idealsPrimeTo _).mul_mem hA hJ
    simp only [charOnFracIdeal, hA, hJ, hAJ, ↓reduceDIte]
    have hmk : rayClassMk (narrowRayModulus 𝔫) ⟨A * J, hAJ⟩ =
        rayClassMk (narrowRayModulus 𝔫) ⟨J, hJ⟩ * rayClassMk (narrowRayModulus 𝔫) ⟨A, hA⟩ := by
      rw [← map_mul]; exact congrArg (rayClassMk _) (Subtype.ext (mul_comm A J))
    rw [hmk, map_mul, Units.val_mul]
  · have hAJ : A * J ∉ idealsPrimeTo (narrowRayModulus 𝔫) := fun h ↦
      hA (by simpa using (idealsPrimeTo _).mul_mem h ((idealsPrimeTo _).inv_mem hJ))
    simp [charOnFracIdeal, hA, hAJ]

private lemma evalSignedChar_mul_primeTo [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (x : F) (K : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hJ : J ∈ idealsPrimeTo (narrowRayModulus 𝔫)) :
    evalSignedChar χ x (K * J) = charOnFracIdeal χ J * evalSignedChar χ x K := by
  classical
  by_cases hx : x = 0
  · subst hx; simp only [evalSignedChar, ↓reduceDIte]
    split_ifs
    · exact charOnFracIdeal_mul_primeTo χ K hJ
    · simp
  · simp only [evalSignedChar, hx, ↓reduceDIte]
    rw [← mul_assoc, charOnFracIdeal_mul_primeTo χ _ hJ]; ring

private lemma evalSignedChar_totPos_cancel [NumberField.IsTotallyReal F] {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {t : Fˣ} (ht : NumberField.IsTotallyPositive (t : F))
    (a : F) (K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    evalSignedChar ψ ((t⁻¹ : F) * a) (toPrincipalIdeal (𝓞 F) F t * K) =
      evalSignedChar ψ a K := by
  classical
  by_cases ha : a = 0
  · subst ha; simp only [mul_zero, evalSignedChar, ↓reduceDIte]
    split_ifs with hn1
    · subst hn1
      let 𝔪 := narrowRayModulus (1 : (Ideal (𝓞 F))⁰)
      have ht_mem : toPrincipalIdeal (𝓞 F) F t ∈ idealsPrimeTo 𝔪 := mem_idealsPrimeTo_one rfl _
      have ht_pt : t ∈ primeToSubgroup 𝔪 :=
        mem_primeToSubgroup.mpr fun v hv ↦
          absurd (top_le_iff.mp (Ideal.le_of_dvd (by simpa [𝔪, Ideal.one_eq_top] using hv))) v.isPrime.ne_top
      let qI : idealsPrimeTo 𝔪 := TauCeti.NumberFieldArithmetic.principalIdealAway F 𝔪.support ⟨t, ht_pt⟩
      have hqI : (qI : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = toPrincipalIdeal (𝓞 F) F t :=
        TauCeti.NumberFieldArithmetic.coe_principalIdealAway 𝔪.support ⟨t, ht_pt⟩
      have h1 : residueSignHom 𝔪 ⟨t, ht_pt⟩ = 1 := by
        let _ : Subsingleton (𝓞 F ⧸ 𝔪.finitePart) :=
          Ideal.Quotient.subsingleton_iff.mpr (by simp [𝔪, Ideal.one_eq_top])
        refine Prod.ext (Units.ext (Subsingleton.elim _ _)) (funext fun w ↦ ?_)
        rw [residueSignHom_snd, modulusSignHom_apply]
        exact (signHom_apply_eq_one_iff t w.1).mpr
          (NumberField.isTotallyPositive_iff.mp ht w.1.1 w.1.2)
      have hmk1 : rayClassMk 𝔪 ⟨toPrincipalIdeal (𝓞 F) F t, ht_mem⟩ = 1 := by
        rw [show (⟨toPrincipalIdeal (𝓞 F) F t, ht_mem⟩ : idealsPrimeTo 𝔪) = qI from Subtype.ext hqI.symm,
          ← principalRayClass_apply, ← residueSignRayClass_residueSignHom, h1, map_one]
      have hc1 : charOnFracIdeal ψ (toPrincipalIdeal (𝓞 F) F t) = 1 := by
        change (if h : toPrincipalIdeal (𝓞 F) F t ∈ idealsPrimeTo 𝔪 then
          (ψ (rayClassMk 𝔪 ⟨toPrincipalIdeal (𝓞 F) F t, h⟩) : ℂ) else 0) = 1
        simp only [ht_mem, ↓reduceDIte, hmk1, map_one, Units.val_one]
      rw [mul_comm, charOnFracIdeal_mul_primeTo ψ K ht_mem, hc1, one_mul]
    · rfl
  · have hta : (t⁻¹ : F) * a ≠ 0 := mul_ne_zero (inv_ne_zero t.ne_zero) ha
    have htinv_pos : ∀ w : {w : InfinitePlace F // w.IsReal}, 0 < realEmb w.1 ((t⁻¹ : Fˣ) : F) := fun w ↦ by
      rw [Units.val_inv_eq_inv_val, map_inv₀, inv_pos]
      exact NumberField.isTotallyPositive_iff.mp ht w.1 w.2
    have hprod : (∏ w : {w : InfinitePlace F // w.IsReal},
        if 0 < realEmb w.1 ((t⁻¹ : F) * a) then (1 : ℂ) else (-1 : ℂ) ^ (charSign ψ w).val) =
        ∏ w : {w : InfinitePlace F // w.IsReal},
          if 0 < realEmb w.1 a then (1 : ℂ) else (-1 : ℂ) ^ (charSign ψ w).val := by
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hiff : 0 < realEmb w.1 ((t⁻¹ : F) * a) ↔ 0 < realEmb w.1 a := by
        rw [← Units.val_inv_eq_inv_val, map_mul]
        exact mul_pos_iff_of_pos_left (htinv_pos w)
      simp only [hiff]
    have hideal : toPrincipalIdeal (𝓞 F) F (Units.mk0 ((t⁻¹ : F) * a) hta) *
        (toPrincipalIdeal (𝓞 F) F t * K) = toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha) * K := by
      have hu : Units.mk0 ((t⁻¹ : F) * a) hta = t⁻¹ * Units.mk0 a ha := Units.ext (by simp)
      rw [hu, map_mul, mul_assoc, ← mul_assoc (toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha)),
        mul_comm (toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha)) (toPrincipalIdeal (𝓞 F) F t),
        mul_assoc (toPrincipalIdeal (𝓞 F) F t), ← mul_assoc (toPrincipalIdeal (𝓞 F) F t⁻¹),
        ← map_mul, inv_mul_cancel, map_one, one_mul]
    simp only [evalSignedChar, hta, ha, ↓reduceDIte, hprod, hideal]

private lemma mem_idealsPrimeTo_prodIdeal {𝔠 : (Ideal (𝓞 F))⁰}
    {S : Finset (HeightOneSpectrum (𝓞 F))} (hS : ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔠.1) :
    FractionalIdeal.mk0 F (prodIdeal S) ∈ idealsPrimeTo (narrowRayModulus 𝔠) :=
  TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal_eq_zero_iff
      (nonZeroDivisors.ne_zero (prodIdeal S).2)]
    exact fun hd ↦ hS v (prime_dvd_prodIdeal_iff.mp hd) ((Modulus.mem_support_iff _ v).mp hv)

private lemma charOnFracIdeal_prodIdeal_inv {𝔠 : (Ideal (𝓞 F))⁰}
    (ψ : NarrowRayClassGroup 𝔠 →* ℂˣ) {S : Finset (HeightOneSpectrum (𝓞 F))}
    (hS : ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔠.1) :
    charOnFracIdeal ψ (FractionalIdeal.mk0 F (prodIdeal S))⁻¹ =
      ∏ v ∈ S, (charOnIdeal ψ v.asIdeal)⁻¹ := by
  classical
  have hpos : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∈ T, ¬ v.asIdeal ∣ 𝔠.1) →
      charOnFracIdeal ψ (FractionalIdeal.mk0 F (prodIdeal T)) = ∏ v ∈ T, charOnIdeal ψ v.asIdeal := by
    intro T; induction T using Finset.induction with
    | empty =>
      intro _; rw [prodIdeal_empty, Finset.prod_empty]
      have h1 : FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) = 1 := Units.ext (by simp)
      have hm1 : (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ∈ idealsPrimeTo (narrowRayModulus 𝔠) := one_mem _
      have h1eq : (⟨1, hm1⟩ : idealsPrimeTo (narrowRayModulus 𝔠)) = 1 := rfl
      simp [charOnFracIdeal, h1, hm1, h1eq]
    | @insert v s hv ih =>
      intro hT
      have hvs : ¬ v.asIdeal ∣ 𝔠.1 := hT v (Finset.mem_insert_self v s)
      have hs : ∀ w ∈ s, ¬ w.asIdeal ∣ 𝔠.1 := fun w hw ↦ hT w (Finset.mem_insert_of_mem hw)
      have hmul_mk : FractionalIdeal.mk0 F (prodIdeal (insert v s)) =
          FractionalIdeal.mk0 F (prodIdeal s) * FractionalIdeal.mk0 F (primeIdeal0 v) := by
        rw [prodIdeal_insert hv, mul_comm]; exact Units.ext (by simp)
      have hvm : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔠) :=
        Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, fun w hw hd ↦
          hvs ((HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hd))).symm ▸
            ((Modulus.mem_support_iff _ w).mp hw))⟩)
      have hfv : FractionalIdeal.mk0 F (primeIdeal0 v) ∈ idealsPrimeTo (narrowRayModulus 𝔠) := by
        simpa [prodIdeal] using mem_idealsPrimeTo_prodIdeal (S := {v}) fun w hw ↦ by
          simpa [Finset.mem_singleton.mp hw] using hvs
      have hcv : charOnFracIdeal ψ (FractionalIdeal.mk0 F (primeIdeal0 v)) = charOnIdeal ψ v.asIdeal := by
        simp only [charOnFracIdeal, charOnIdeal, hfv, hvm, ↓reduceDIte, idealClass_apply]
        congr 2; apply congrArg (rayClassMk (narrowRayModulus 𝔠)); apply Subtype.ext; apply Units.ext
        exact (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom
          (narrowRayModulus 𝔠).support ⟨v.asIdeal, hvm⟩).symm
      rw [hmul_mk, charOnFracIdeal_mul_primeTo ψ _ hfv, ih hs, hcv, Finset.prod_insert hv]
  have hmem := mem_idealsPrimeTo_prodIdeal hS
  have hprod1 : charOnFracIdeal ψ (FractionalIdeal.mk0 F (prodIdeal S))⁻¹ *
      charOnFracIdeal ψ (FractionalIdeal.mk0 F (prodIdeal S)) = 1 := by
    rw [mul_comm, ← charOnFracIdeal_mul_primeTo ψ _ hmem, inv_mul_cancel]
    have hm1 : (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ∈ idealsPrimeTo (narrowRayModulus 𝔠) := one_mem _
    have h1eq : (⟨1, hm1⟩ : idealsPrimeTo (narrowRayModulus 𝔠)) = 1 := rfl
    simp [charOnFracIdeal, hm1, h1eq]
  have hinv_eq : charOnFracIdeal ψ (FractionalIdeal.mk0 F (prodIdeal S))⁻¹ =
      (charOnFracIdeal ψ (FractionalIdeal.mk0 F (prodIdeal S)))⁻¹ :=
    eq_inv_of_mul_eq_one_left hprod1
  rw [hinv_eq, hpos S hS, Finset.prod_inv_distrib]

/-- Exact transformation of `eisPVal` under the level-raising cusp shift `𝒜 ↦ 𝒜'`. -/
theorem eisPVal_shiftedCusp [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ)
    (𝔫₁ 𝔫₂ 𝔩 𝔪 : (Ideal (𝓞 F))⁰) (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ)
    (hsql : Squarefree 𝔩.1) (hcopl : IsCoprime (𝔫₁ * 𝔫₂).1 𝔩.1) (hml : 𝔪.1 ∣ 𝔩.1)
    (𝒜 𝒜' : CuspRep F) (t : Fˣ) (ht : NumberField.IsTotallyPositive (t : F))
    (hmat : 𝒜'.mat = diagGLF t⁻¹ 1 * 𝒜.mat)
    (hper : periodIdeal P 𝒜'.cl =
      (toPrincipalIdeal (𝓞 F) F t)⁻¹ * periodIdeal P 𝒜.cl * (FractionalIdeal.mk0 F 𝔪)⁻¹)
    (hm : 𝔪 = prodIdeal (JSet P (𝔫₁ * 𝔫₂ * 𝔩) 𝔪 𝒜) * prodIdeal (JSetCompl P (𝔫₁ * 𝔫₂ * 𝔩) 𝔪 𝒜))
    (hB : cuspB P 𝒜' = (toPrincipalIdeal (𝓞 F) F t)⁻¹ * cuspB P 𝒜 *
      (FractionalIdeal.mk0 F (prodIdeal (JSet P (𝔫₁ * 𝔫₂ * 𝔩) 𝔪 𝒜)))⁻¹)
    (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    eisPVal P k χ₁ χ₂ 𝒜' S T =
      (∏ v ∈ JSet P (𝔫₁ * 𝔫₂ * 𝔩) 𝔪 𝒜, (charOnIdeal χ₂ v.asIdeal)⁻¹) *
      (∏ v ∈ JSetCompl P (𝔫₁ * 𝔫₂ * 𝔩) 𝔪 𝒜, (charOnIdeal χ₁ v.asIdeal)⁻¹) *
      eisPVal P k χ₁ χ₂ 𝒜 S T := by
  classical
  let _ := hsql
  let J₀ := JSet P (𝔫₁ * 𝔫₂ * 𝔩) 𝔪 𝒜
  let Jinf := JSetCompl P (𝔫₁ * 𝔫₂ * 𝔩) 𝔪 𝒜
  let 𝔪₀ := prodIdeal J₀
  let 𝔪Inf := prodIdeal Jinf
  have ha' : 𝒜'.a = (t⁻¹ : F) * 𝒜.a := by
    change (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0 = _
    rw [hmat]; simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.a]
  have hc' : -𝒜'.c = -𝒜.c := by
    congr 1; change (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0 = _
    rw [hmat]; simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two, CuspRep.c]
  have hBinv : (cuspB P 𝒜')⁻¹ =
      toPrincipalIdeal (𝓞 F) F t * ((cuspB P 𝒜)⁻¹ * FractionalIdeal.mk0 F 𝔪₀) := by
    rw [hB, mul_inv, mul_inv, inv_inv, inv_inv, mul_assoc]
  have hm_mk : FractionalIdeal.mk0 F 𝔪 = FractionalIdeal.mk0 F 𝔪₀ * FractionalIdeal.mk0 F 𝔪Inf :=
    Units.ext (by change (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) = _; rw [hm]; simp [𝔪₀, 𝔪Inf, J₀, Jinf])
  have hperB : periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (finiteConductor0 χ₂))⁻¹ =
      (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ * (FractionalIdeal.mk0 F (finiteConductor0 χ₂))⁻¹) *
        (FractionalIdeal.mk0 F 𝔪Inf)⁻¹ := by
    rw [hper, hBinv, hm_mk, mul_inv]
    refine Units.ext (by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      calc _ = ((toPrincipalIdeal (𝓞 F) F t : FractionalIdeal (𝓞 F)⁰ F) *
                (toPrincipalIdeal (𝓞 F) F t : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
              ((FractionalIdeal.mk0 F 𝔪₀ : FractionalIdeal (𝓞 F)⁰ F) *
                (FractionalIdeal.mk0 F 𝔪₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
              ((periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) *
                (cuspB P 𝒜 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
                (FractionalIdeal.mk0 F (finiteConductor0 χ₂) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
                (FractionalIdeal.mk0 F 𝔪Inf : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (Units.ne_zero _), mul_inv_cancel₀ (Units.ne_zero _), one_mul, one_mul])
  have hn1_ndvd : ∀ v ∈ Jinf, ¬ v.asIdeal ∣ 𝔫₁.1 := fun v hv hd ↦
    not_dvd_of_mem_jSet_or_compl hcopl hml (Finset.mem_filter.mp hv).1
      (by rw [Submonoid.coe_mul]; exact dvd_mul_of_dvd_left hd _)
  have hn2_ndvd : ∀ v ∈ J₀, ¬ v.asIdeal ∣ 𝔫₂.1 := fun v hv hd ↦
    not_dvd_of_mem_jSet_or_compl hcopl hml (Finset.mem_filter.mp hv).1
      (by rw [Submonoid.coe_mul]; exact dvd_mul_of_dvd_right hd _)
  have hb0_ndvd : ∀ v ∈ J₀, ¬ v.asIdeal ∣ (finiteConductor0 χ₂).1 := fun v hv hd ↦
    hn2_ndvd v hv (dvd_trans hd (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₂)).1)
  have hmInf_mem : (FractionalIdeal.mk0 F 𝔪Inf)⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔫₁) :=
    (idealsPrimeTo _).inv_mem (mem_idealsPrimeTo_prodIdeal hn1_ndvd)
  have hm0_mem : FractionalIdeal.mk0 F 𝔪₀ ∈ idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₂)) :=
    mem_idealsPrimeTo_prodIdeal hb0_ndvd
  have heval_c : evalSignedChar χ₁ (-𝒜'.c)
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (finiteConductor0 χ₂))⁻¹) =
      (∏ v ∈ Jinf, (charOnIdeal χ₁ v.asIdeal)⁻¹) *
        evalSignedChar χ₁ (-𝒜.c) (periodIdeal P 𝒜.cl * (cuspB P 𝒜)⁻¹ *
          (FractionalIdeal.mk0 F (finiteConductor0 χ₂))⁻¹) := by
    rw [hc', hperB, evalSignedChar_mul_primeTo χ₁ (-𝒜.c) _ hmInf_mem,
      charOnFracIdeal_prodIdeal_inv χ₁ hn1_ndvd]
  have hchar0 : charOnFracIdeal (rayCharPrimFin χ₂)⁻¹ (FractionalIdeal.mk0 F 𝔪₀) =
      ∏ v ∈ J₀, (charOnIdeal χ₂ v.asIdeal)⁻¹ := by
    have h1 := charOnFracIdeal_prodIdeal_inv (rayCharPrimFin χ₂)⁻¹ hb0_ndvd
    have hinv2 : charOnFracIdeal (rayCharPrimFin χ₂)⁻¹ (FractionalIdeal.mk0 F 𝔪₀) =
        (charOnFracIdeal (rayCharPrimFin χ₂)⁻¹ (FractionalIdeal.mk0 F 𝔪₀)⁻¹)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← charOnFracIdeal_mul_primeTo (rayCharPrimFin χ₂)⁻¹ _ hm0_mem, inv_mul_cancel]
      have hm1 : (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ∈
          idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₂)) := one_mem _
      have h1eq : (⟨1, hm1⟩ : idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₂))) = 1 := rfl
      simp [charOnFracIdeal, hm1, h1eq]
    rw [hinv2, h1, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hv2 : ¬ v.asIdeal ∣ 𝔫₂.1 := hn2_ndvd v hv
    have hvb0 : ¬ v.asIdeal ∣ (finiteConductor0 χ₂).1 := hb0_ndvd v hv
    have hvm0 : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus (finiteConductor0 χ₂)) :=
      Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, fun w hw hd ↦
        hvb0 ((HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hd))).symm ▸
          ((Modulus.mem_support_iff (narrowRayModulus (finiteConductor0 χ₂)) w).mp hw))⟩)
    have hcinv : charOnIdeal (rayCharPrimFin χ₂)⁻¹ v.asIdeal =
        (charOnIdeal (rayCharPrimFin χ₂) v.asIdeal)⁻¹ := by
      simp [charOnIdeal, hvm0]
    rw [hcinv, inv_inv, ← rayCharPrimEval_eq_charOnIdeal (rayCharPrimFin χ₂) hvb0,
      rayCharPrimEval_eq_of_hecke (hecke_primFin χ₂) v, rayCharPrimEval_eq_charOnIdeal χ₂ hv2]
  have heval_a : evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜'.a (cuspB P 𝒜')⁻¹ =
      (∏ v ∈ J₀, (charOnIdeal χ₂ v.asIdeal)⁻¹) *
        evalSignedChar (rayCharPrimFin χ₂)⁻¹ 𝒜.a (cuspB P 𝒜)⁻¹ := by
    rw [ha', hBinv, evalSignedChar_totPos_cancel (rayCharPrimFin χ₂)⁻¹ ht 𝒜.a _,
      evalSignedChar_mul_primeTo (rayCharPrimFin χ₂)⁻¹ 𝒜.a _ hm0_mem, hchar0]
  simp only [eisPVal]
  rw [heval_c, heval_a]
  ring

end Lib.HilbertModularForms
