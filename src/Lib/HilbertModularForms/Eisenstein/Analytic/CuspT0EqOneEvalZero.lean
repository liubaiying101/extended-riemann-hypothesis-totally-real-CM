module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspT0EqOneRewrite
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.GaussSumFE
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Evaluation of `cuspT0PreFactor * eulerDepletedL (cuspT0Char ...)` at `s = 0` (`DK21` L980–995)

Matches `cuspT0PreFactor P χ₁ χ₂ 𝒜' z 0 * eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜') 0` against the
exact `DK21 Theorem 4.2(2)` second constant-term formula using `rayCharGaussSum_coprime_mul`,
`rayCharGaussSum_mul_inv`, and the determinant congruence `α δ - β γ = 1`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma card_infinitePlace_eq_finrank : open Classical in Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
  classical
  have h1 := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
  have h2 : NumberField.InfinitePlace.nrComplexPlaces F = 0 := Fintype.card_eq_zero_iff.mpr
    ⟨fun w ↦ (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr w.2) (NumberField.IsTotallyReal.isReal w.1)⟩
  have h3 : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) := Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)
  omega

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma isCoprime_of_dvd_left {a b c : Ideal (𝓞 F)} (hac : a ∣ c) (hbc : IsCoprime c b) : IsCoprime a b :=
  Ideal.isCoprime_iff_sup_eq.mpr <| top_unique <| (Ideal.isCoprime_iff_sup_eq.mp hbc).symm.trans_le <| sup_le ((Ideal.le_of_dvd hac).trans le_sup_left) le_sup_right

omit [NumberField.IsTotallyReal F] in
private lemma ideal_coprime_mem_idealsPrimeTo {𝔫 𝔞 : (Ideal (𝓞 F))⁰} (hcop : IsCoprime 𝔫.1 𝔞.1) :
    𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) ∧ (FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ∈ idealsPrimeTo (narrowRayModulus 𝔫) ∧ (FractionalIdeal.mk0 F 𝔞)⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔫) := by
  have hnd : ∀ v ∈ (narrowRayModulus 𝔫).support, ¬ v.asIdeal ∣ 𝔞.1 := fun v hv hd ↦ v.isPrime.ne_top <|
    top_le_iff.mp <| (Ideal.isCoprime_iff_sup_eq.mp hcop).symm.trans_le <| sup_le (Ideal.le_of_dvd ((Modulus.mem_support_iff _ v).mp hv)) (Ideal.le_of_dvd hd)
  have h2 : (FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ∈ idealsPrimeTo (narrowRayModulus 𝔫) :=
    TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by rw [FractionalIdeal.coe_mk0, FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔞.2)]; exact hnd v hv
  exact ⟨Modulus.mem_integralIdealsPrimeTo.mpr <| Modulus.isCoprimeTo_iff.mpr ⟨nonZeroDivisors.ne_zero 𝔞.2, hnd⟩, h2, (idealsPrimeTo _).inv_mem h2⟩

omit [NumberField.IsTotallyReal F] in
private lemma charOnFracIdeal_mk0_inv {𝔫 𝔞 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hcop : IsCoprime 𝔫.1 𝔞.1) :
    charOnFracIdeal χ (FractionalIdeal.mk0 F 𝔞)⁻¹ = charOnIdeal χ⁻¹ 𝔞.1 ∧ charOnIdeal χ 𝔞.1 * charOnIdeal χ⁻¹ 𝔞.1 = 1 := by
  obtain ⟨h1, h2, h3⟩ := ideal_coprime_mem_idealsPrimeTo hcop
  have hcls : idealClass (narrowRayModulus 𝔫) ⟨𝔞.1, h1⟩ = rayClassMk (narrowRayModulus 𝔫) ⟨FractionalIdeal.mk0 F 𝔞, h2⟩ := by
    rw [idealClass_apply]; exact congrArg (rayClassMk (narrowRayModulus 𝔫)) <| Subtype.ext <| Units.ext <| by rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom, FractionalIdeal.coe_mk0]
  have hinv_eq : (⟨(FractionalIdeal.mk0 F 𝔞)⁻¹, h3⟩ : idealsPrimeTo (narrowRayModulus 𝔫)) = (⟨FractionalIdeal.mk0 F 𝔞, h2⟩ : idealsPrimeTo (narrowRayModulus 𝔫))⁻¹ := rfl
  exact ⟨by simp only [charOnFracIdeal, dite_eq_left h3, charOnIdeal, dite_eq_left h1, hinv_eq, map_inv, hcls, MonoidHom.inv_apply],
    by simp only [charOnIdeal, dite_eq_left h1, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]; exact mul_inv_cancel₀ (Units.ne_zero _)⟩

private lemma evalSignedChar_mul_primeTo {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hJ : J ∈ idealsPrimeTo (narrowRayModulus 𝔫)) (x : F) :
    evalSignedChar χ x (J * I) = evalSignedChar χ x I * charOnFracIdeal χ J := by
  classical
  by_cases hx : x = 0
  · subst hx; simp only [evalSignedChar, ↓reduceDIte]; split_ifs with h𝔫
    · have hI := mem_idealsPrimeTo_one h𝔫 I; have hJI := (idealsPrimeTo _).mul_mem hJ hI
      simp only [charOnFracIdeal, dite_eq_left hJI, dite_eq_left hI, dite_eq_left hJ]
      rw [show (⟨J * I, hJI⟩ : idealsPrimeTo (narrowRayModulus 𝔫)) = ⟨J, hJ⟩ * ⟨I, hI⟩ from rfl, map_mul, map_mul, Units.val_mul, mul_comm]
    · ring
  · have hAJ : toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * (J * I) = (toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I) * J := by ac_rfl
    have hiff : (toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I) * J ∈ idealsPrimeTo (narrowRayModulus 𝔫) ↔ toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I ∈ idealsPrimeTo (narrowRayModulus 𝔫) :=
      ⟨fun h ↦ by have hm := (idealsPrimeTo _).mul_mem h ((idealsPrimeTo _).inv_mem hJ); rwa [mul_assoc, mul_inv_cancel, mul_one] at hm, fun h ↦ (idealsPrimeTo _).mul_mem h hJ⟩
    by_cases hA : toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I ∈ idealsPrimeTo (narrowRayModulus 𝔫)
    · have hAJm := hiff.mpr hA
      simp only [evalSignedChar, hx, ↓reduceDIte, hAJ, charOnFracIdeal, dite_eq_left hA, dite_eq_left hAJm, dite_eq_left hJ]
      rw [show (⟨toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I * J, hAJm⟩ : idealsPrimeTo (narrowRayModulus 𝔫)) = ⟨toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I, hA⟩ * ⟨J, hJ⟩ from rfl, map_mul, map_mul, Units.val_mul]; ring
    · simp only [evalSignedChar, hx, ↓reduceDIte, hAJ, charOnFracIdeal, dite_eq_right hA, dite_eq_right (mt hiff.mp hA), mul_zero, zero_mul]

private lemma evalSignedChar_one_add_mk0_inv {𝔫 𝔞 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hcop : IsCoprime 𝔫.1 𝔞.1) {r : F} (hr : r ∈ (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F)) :
    evalSignedChar χ (1 + r) (FractionalIdeal.mk0 F 𝔞)⁻¹ = charOnIdeal χ⁻¹ 𝔞.1 := by
  classical
  have h11 : evalSignedChar χ 1 (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = 1 := by
    have hmem : (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) ∈ idealsPrimeTo (narrowRayModulus 𝔫) := (idealsPrimeTo _).one_mem
    have hpos : ∀ w : {w : InfinitePlace F // w.IsReal}, (0 : ℝ) < realEmb w.1 1 := fun _ ↦ by rw [map_one]; exact one_pos
    simp only [evalSignedChar, one_ne_zero, ↓reduceDIte, mul_one, show toPrincipalIdeal (𝓞 F) F (Units.mk0 (1 : F) one_ne_zero) = 1 from Units.ext (by simp),
      hpos, ↓reduceIte, Finset.prod_const_one, one_mul, charOnFracIdeal, dite_eq_left hmem]
    rw [show (⟨1, hmem⟩ : idealsPrimeTo (narrowRayModulus 𝔫)) = 1 from rfl, map_one, map_one, Units.val_one]
  have hadd := evalSignedChar_add_mem χ (I := 1) (FractionalIdeal.one_mem_one _) (by simpa using hr); rw [inv_one] at hadd
  rw [← mul_one (FractionalIdeal.mk0 F 𝔞)⁻¹, evalSignedChar_mul_primeTo χ (ideal_coprime_mem_idealsPrimeTo hcop).2.2, hadd, h11, one_mul, (charOnFracIdeal_mk0_inv χ hcop).1]

private lemma evalSignedChar_mul_inv_eq_one {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F}
    (hprime : ∀ hx : x ≠ 0, toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I ∈ idealsPrimeTo (narrowRayModulus 𝔫)) (hzero : x = 0 → 𝔫 = 1) :
    evalSignedChar χ x I * evalSignedChar χ⁻¹ x I = 1 := by
  classical
  by_cases hx : x = 0
  · subst hx; obtain rfl := hzero rfl; have hI := mem_idealsPrimeTo_one rfl I
    simp only [evalSignedChar, ↓reduceDIte, ↓reduceIte, charOnFracIdeal, dite_eq_left hI, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]; exact mul_inv_cancel₀ (Units.ne_zero _)
  · have hA := hprime hx; set A := toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I
    have hsgn : (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 x then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val) *
        (∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 x then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ⁻¹ w).val) = 1 := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun w _ ↦ ?_; rw [charSign_inv]; split_ifs <;> [simp; (rw [← mul_pow]; norm_num)]
    simp only [evalSignedChar, hx, ↓reduceDIte]; change _ * charOnFracIdeal χ A * (_ * charOnFracIdeal χ⁻¹ A) = 1
    rw [show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) from fun _ _ _ _ ↦ by ring, hsgn, one_mul]
    simp only [charOnFracIdeal, dite_eq_left hA, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]; exact mul_inv_cancel₀ (Units.ne_zero _)

omit [NumberField.IsTotallyReal F] in
private lemma rayCharPrimEval_eq_zero_of_dvd_finCond {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal ∣ (finiteConductor0 χ).1) : rayCharPrimEval χ v = 0 := by
  classical
  rw [rayCharPrimEval]; dsimp only; split_ifs with hram
  · exfalso; let 𝔪 := RayClassCharacter.conductor χ; let χtc := HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ
    have hfin := HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ
    obtain ⟨𝔪', hinf, hexp0, hne⟩ := 𝔪.exists_exponent_eq_and_forall_ne v 0
    have hdvd : 𝔪 ∣ 𝔪' := by
      dsimp only [𝔪]; rw [← HeckeCharacter.conductor_ofRayClassCharacter χ hfin, HeckeCharacter.conductor_dvd_iff hfin, HeckeCharacter.mem_range_ofRayClassCharacter_iff]
      rintro c hc; obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc; let u := v.ideleFiniteCoord x
      have hu1 : Valued.v (u : v.adicCompletion F) = 1 := ((HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff v).mp (ideleCongruenceSubgroup.ideleFiniteCoord_mem_unitFiltration hx v)).1
      let u₀ : (v.adicCompletionIntegers F)ˣ := ⟨⟨u, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr hu1.le⟩,
        ⟨(u⁻¹ : (v.adicCompletion F)ˣ), by rw [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hu1, inv_one]⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
      have hres := NumberField.HeckeCharacter.isUnramifiedAt_iff.mp hram u₀
      simp only [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom, NumberField.IdeleClassGroup.ofAdicCompletion, MonoidHom.comp_apply, MulChar.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hres
      have hxv : χtc (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) = 1 := by
        split_ifs at hres with hunit
        · have hueq : hunit.unit = u := Units.ext rfl; rw [hueq] at hres
          exact Units.ext (by dsimp only [χtc]; simpa [NumberField.IdeleClassGroup.ofAdicCompletion, rayCharToMathlibHecke] using hres)
        · exact absurd u.isUnit hunit
      let y := (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u)⁻¹ * x
      have hy1 : χtc (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) y) = 1 :=
        MonoidHom.mem_ker.mp (HeckeCharacter.mem_range_ofRayClassCharacter_iff.mp (HeckeCharacter.mem_range_ofRayClassCharacter_conductor hfin)
          (mem_raySubgroup_iff.mpr ⟨y, by rw [HeckeCharacter.conductor_ofRayClassCharacter χ hfin]; exact ideleCongruenceSubgroup.inv_ofAdicCompletion_mul_mem (fun w hwv ↦ (hne w hwv).symm.le) hinf.superset hx, rfl⟩))
      have hxy : QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) x =
          QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) (NumberField.IdeleGroup.ofAdicCompletion (𝓞 F) F v u) *
          QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) y := by dsimp only [y]; rw [← map_mul, mul_inv_cancel_left]
      rw [MonoidHom.mem_ker, hxy, map_mul]; change χtc (NumberField.IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u) * χtc _ = 1; rw [hxv, hy1, one_mul]
    have := Modulus.exponent_mono hdvd v; have := Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff 𝔪 v).mpr hv); omega
  · rfl

omit [NumberField.IsTotallyReal F] in
private lemma count_one_add_mem_ideal_eq_zero {v : HeightOneSpectrum (𝓞 F)} {I : Ideal (𝓞 F)}
    (hIne : I ≠ ⊥) (hvI : v.asIdeal ∣ I) {x : F} (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (h1x : 1 + x ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ (1 + x)) = 0 := by
  have hlt : v.valuation F x < 1 := by
    by_cases hx0 : x = 0; · simp [hx0]
    have hcnt_pos : 1 ≤ FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F) := by
      by_contra! hle; exact ((FractionalIdeal.count_coeIdeal_eq_zero_iff hIne).mp (le_antisymm (by omega) (FractionalIdeal.count_coeIdeal_nonneg F v I))) hvI
    have hcnt_r := FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0) (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx)
    rw [valuation_eq_exp_neg_count v hx0, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hval := (v.valuation F).map_add_of_distinct_val (by rw [map_one]; exact hlt.ne.symm : v.valuation F (1 : F) ≠ v.valuation F x)
  rw [map_one, max_eq_left hlt.le] at hval; have hv_eq := valuation_eq_exp_neg_count v h1x; rw [hval, ← WithZero.exp_zero, WithZero.exp_inj] at hv_eq; omega

omit [NumberField.IsTotallyReal F] in
private lemma count_mul_inv_eq_zero_of_prod {v : HeightOneSpectrum (𝓞 F)} {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {a b : F} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : a ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (hb : b ∈ ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (hcnt : FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ (a * b)) = 0) :
    FractionalIdeal.count F v ((toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
  have hnn1 : 0 ≤ FractionalIdeal.count F v ((toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    have hc := FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha0) (FractionalIdeal.spanSingleton_le_iff_mem.mpr ha)
    rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _), coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val, FractionalIdeal.count_inv]; linarith
  have hnn2 : 0 ≤ FractionalIdeal.count F v ((toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    have hc := FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hb0) (FractionalIdeal.spanSingleton_le_iff_mem.mpr hb)
    rw [Units.val_inv_eq_inv_val, FractionalIdeal.count_inv] at hc
    rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _), coe_toPrincipalIdeal, Units.val_mk0]; linarith
  have hpeq : ((toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹ * (toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * I) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a * b) := by
    rw [show toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹ * (toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * I) =
      toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0 * Units.mk0 b hb0) * (I⁻¹ * I) by rw [map_mul]; ac_rfl, inv_mul_cancel, mul_one, coe_toPrincipalIdeal, Units.val_mul, Units.val_mk0, Units.val_mk0]
  have hcm := FractionalIdeal.count_mul F v (Units.ne_zero (toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹)) (Units.ne_zero (toPrincipalIdeal (𝓞 F) F (Units.mk0 b hb0) * I))
  rw [← Units.val_mul, hpeq, hcnt] at hcm; linarith

omit [NumberField.IsTotallyReal F] in
private lemma cuspG_eq_one_of_C0Set {P : PolarizationData F} {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} {𝒜' : CuspRep F}
    (h0 : 𝒜'.toCusp P (𝔫₁ * 𝔫₂) ∈ C0Set 𝔫₂ (𝔫₁ * 𝔫₂)) : cuspG P 𝔫₂ 𝒜' = 1 ∧ (𝒜'.c = 0 → 𝔫₂ = 1) := by
  have hc0 : 𝒜'.c = 0 → 𝔫₂ = 1 := fun hcz ↦ by
    by_contra hne; obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal 𝔫₂.1 fun ht ↦ hne (Subtype.ext (ht.trans Ideal.one_eq_top.symm))
    let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm_max.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔫₂.2 (bot_unique (hb ▸ hm_le))⟩
    have hle := h0 v (Ideal.dvd_iff_le.mpr hm_le) (dvd_mul_of_dvd_right (Ideal.dvd_iff_le.mpr hm_le) 𝔫₁.1)
    have h10 : invCol (cuspRepToGL P 𝒜') 1 v = 0 := by rw [(invCol_cuspRepToGL P 𝒜' v).2, hcz, map_zero]
    have h00 : invCol (cuspRepToGL P 𝒜') 0 v = 0 := by rw [h10, map_zero] at hle; exact Valued.v.zero_iff.mp (le_antisymm hle zero_le)
    rcases invCol_ne_zero_pair (cuspRepToGL P 𝒜') v with h | h <;> exact h (by assumption)
  refine ⟨Subtype.ext ?_, hc0⟩; change 𝔫₂.1 ⊔ cuspC P 𝒜' = 1; rw [Ideal.one_eq_top]
  by_contra hnt; obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal _ hnt
  let v : HeightOneSpectrum (𝓞 F) := ⟨m, hm_max.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔫₂.2 (bot_unique (hb ▸ le_sup_left.trans hm_le))⟩
  by_cases hcz : 𝒜'.c = 0
  · exact hm_max.ne_top (top_le_iff.mp (by simpa [hc0 hcz, Ideal.one_eq_top] using le_sup_left.trans hm_le))
  · exact not_le_of_gt ((cuspC_dvd_iff_val_lt P 𝒜' hcz v).mp (Ideal.dvd_iff_le.mpr (le_sup_right.trans hm_le)))
      (h0 v (Ideal.dvd_iff_le.mpr (le_sup_left.trans hm_le)) (dvd_mul_of_dvd_right (Ideal.dvd_iff_le.mpr (le_sup_left.trans hm_le)) 𝔫₁.1))

omit [NumberField.IsTotallyReal F] in
private lemma dvd_cuspC_of_CInftySet {P : PolarizationData F} {𝔞 𝔫 : (Ideal (𝓞 F))⁰} (h𝔞𝔫 : 𝔞.1 ∣ 𝔫.1) {𝒜' : CuspRep F}
    (hinf : 𝒜'.toCusp P 𝔫 ∈ CInftySet 𝔞 𝔫) : 𝔞.1 ∣ cuspC P 𝒜' := by
  obtain ⟨𝔪, h𝔪⟩ := h𝔞𝔫
  have h𝔪0 : 𝔪 ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero 𝔫.2 (by rw [h𝔪, h, mul_zero, Ideal.zero_eq_bot])
  rw [← show (⟨𝔪, h𝔪0⟩ : (Ideal (𝓞 F))⁰) * 𝔞 = 𝔫 from Subtype.ext (by rw [Submonoid.coe_mul, mul_comm]; exact h𝔪.symm)] at hinf
  exact (cInftySet_iff_dvd_cuspC P ⟨𝔪, h𝔪0⟩ 𝔞 𝒜').mp hinf

omit [NumberField.IsTotallyReal F] in
private lemma cuspC_eq_one_of_a_zero {P : PolarizationData F} {𝒜' : CuspRep F} (ha0 : 𝒜'.a = 0) : cuspC P 𝒜' = 1 := by
  have hcb : (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) := by change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.a ⊔ _ = _; simp [ha0]
  have hne : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr fun hc0 ↦ 𝒜'.mat.det.ne_zero (by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; change 𝒜'.a * _ - _ * 𝒜'.c = 0; simp [ha0, hc0])) (Units.ne_zero _)
  rw [← FractionalIdeal.coeIdeal_inj (R := 𝓞 F) (K := F), cuspC_coe_eq, hcb, mul_inv_cancel₀ hne, Ideal.one_eq_top, FractionalIdeal.coeIdeal_top]

omit [NumberField.IsTotallyReal F] in
private lemma ord_cuspA_zero_of_dvd_cuspC {P : PolarizationData F} {𝒜' : CuspRep F} {v : HeightOneSpectrum (𝓞 F)} (hvc : v.asIdeal ∣ cuspC P 𝒜') :
    ∃ ha0 : 𝒜'.a ≠ 0, FractionalIdeal.count F v ((toPrincipalIdeal (𝓞 F) F (Units.mk0 𝒜'.a ha0) * (cuspB P 𝒜')⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
  have ha0 : 𝒜'.a ≠ 0 := fun haz ↦ by rw [cuspC_eq_one_of_a_zero haz, Ideal.one_eq_top] at hvc; exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hvc))
  refine ⟨ha0, ?_⟩; let Ia : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F (Units.mk0 𝒜'.a ha0) * (cuspB P 𝒜')⁻¹
  have hIa_le : (Ia : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val]
    exact (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr (FractionalIdeal.spanSingleton_le_iff_mem.mp (le_sup_left : _ ≤ (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F)))) (FractionalIdeal.zero_le _)).trans_eq
      (by rw [show (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.a ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F)) = (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) from rfl, ← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one])
  obtain ⟨A, hA⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hIa_le
  rw [← hA, FractionalIdeal.count_coeIdeal_eq_zero_iff (fun hb ↦ Units.ne_zero Ia (by rw [← hA, hb, Ideal.zero_eq_bot, FractionalIdeal.coeIdeal_bot]))]
  intro hvA
  have hsum1 : (Ia : FractionalIdeal (𝓞 F)⁰ F) ⊔ (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    change (Ia : FractionalIdeal (𝓞 F)⁰ F) + (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) = 1; dsimp only [Ia]; rw [cuspC_coe_eq, Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val, ← add_mul]; exact mul_inv_cancel₀ (Units.ne_zero (cuspB P 𝒜'))
  have hle_v : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← hsum1]; exact sup_le (fun _ hx ↦ (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr (by obtain ⟨r, hr, hreq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp (hA ▸ hx); exact ⟨r, Ideal.le_of_dvd hvA hr, hreq⟩))
      (fun _ hx ↦ (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr (by obtain ⟨r, hr, hreq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx; exact ⟨r, Ideal.le_of_dvd hvc hr, hreq⟩))
  obtain ⟨r, hr, hr1⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp (hle_v (FractionalIdeal.one_mem_one _))
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((IsFractionRing.injective (𝓞 F) F (by simpa using hr1)) ▸ hr) isUnit_one)

/-- Evaluation at `s = 0` of `cuspT0PreFactor * eulerDepletedL (cuspT0Char ...)` matching the
`DK21 Thm 4.2(2)` formula. -/
theorem cuspT0_eq_one_eval_zero (P : PolarizationData F)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hsgn : HasCompatibleSign 1 χ₁ χ₂)
    (hprim : IsFinitePrimitive χ₂) (hcop : IsCoprime 𝔫₁.1 𝔫₂.1)
    (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1)
    (hβ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (hδ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔞₁ := imprimitivePart χ₁
    cuspT0PreFactor P χ₁ χ₂ 𝒜' z 0 *
        eulerDepletedL (cuspT0Char P χ₁ χ₂ 𝒜') 0 =
      deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' *
        eisPVal P 1 χ₂ χ₁ 𝒜' (JSetCompl P 𝔫 𝔞₁ 𝒜') ∅ *
        (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        (normFactor P 1 𝒜'.cl)⁻¹ *
        (((FractionalIdeal.absNorm (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) := by
  classical
  let _ := hsgn; intro 𝔫 𝔞₀ 𝔞₁
  by_cases hinf : 𝒜'.toCusp P 𝔫 ∈ CInftySet 𝔞₀ 𝔫; swap
  · have h1 : deltaCInfty P (finiteConductor0 χ₁) (𝔫₁ * 𝔫₂) 𝒜' = 0 := ite_eq_right hinf; rw [cuspT0PreFactor]; dsimp only; rw [h1]; ring
  by_cases h0 : 𝒜'.toCusp P 𝔫 ∈ C0Set 𝔫₂ 𝔫; swap
  · have h1 : deltaC0 P 𝔫₂ (𝔫₁ * 𝔫₂) 𝒜' = 0 := ite_eq_right h0; rw [cuspT0PreFactor]; dsimp only; rw [h1]; ring
  have hd_inf : deltaCInfty P 𝔞₀ 𝔫 𝒜' = 1 := ite_eq_left hinf; have hd_0 : deltaC0 P 𝔫₂ 𝔫 𝒜' = 1 := ite_eq_left h0
  obtain ⟨hg_eq, hc0_imp⟩ := cuspG_eq_one_of_C0Set h0
  rw [hg_eq, show (FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = 1 from Units.ext (by simp), inv_one, Units.val_one, mul_one] at hβ hδ
  have ha0_dvd_n1 : 𝔞₀.1 ∣ 𝔫₁.1 := (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1
  have ha0_dvd_c : 𝔞₀.1 ∣ cuspC P 𝒜' := dvd_cuspC_of_CInftySet (dvd_mul_of_dvd_left ha0_dvd_n1 𝔫₂.1) hinf
  have hcop_a0_n2 : IsCoprime 𝔞₀.1 𝔫₂.1 := isCoprime_of_dvd_left ha0_dvd_n1 hcop
  have h𝔟₀ : finiteConductor0 χ₂ = 𝔫₂ := Subtype.ext hprim
  let β : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1; let δ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  have hdet_eq : 𝒜'.a * δ - β * 𝒜'.c = 1 := by have h1 := congrArg Units.val hdet; rwa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at h1
  have hbc_mem_c : β * 𝒜'.c ∈ (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) := by rw [cuspC_coe_eq]; simpa [mul_assoc, mul_comm] using FractionalIdeal.mul_mem_mul hβ (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ 𝒜'.c)
  have hbc_mem_a0 : β * 𝒜'.c ∈ (FractionalIdeal.mk0 F 𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coe_mk0]; obtain ⟨r, hr, hreq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hbc_mem_c; exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨r, Ideal.le_of_dvd ha0_dvd_c hr, hreq⟩
  have had_mem_n2 : 𝒜'.a * δ ∈ (FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul (FractionalIdeal.spanSingleton_le_iff_mem.mp (le_sup_left : _ ≤ (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F)) : 𝒜'.a ∈ (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F)) hδ
    rwa [show (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) * ((FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F) * ↑(cuspB P 𝒜')⁻¹) = ↑(FractionalIdeal.mk0 F 𝔫₂) by
      rw [Units.val_inv_eq_inv_val, mul_comm (FractionalIdeal.mk0 F 𝔫₂ : FractionalIdeal (𝓞 F)⁰ F), ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]] at hm
  let J_c := JSetCompl P 𝔫 𝔞₁ 𝒜'; let M := cuspB P 𝒜' * (FractionalIdeal.mk0 F 𝔫₂)⁻¹
  have hJ_c_dvd : ∀ v ∈ J_c, v.asIdeal ∣ cuspC P 𝒜' ∧ v.asIdeal ∣ 𝔫₁.1 := fun v hv ↦ by
    have hvf := Finset.mem_filter.mp hv
    have hvn1 : v.asIdeal ∣ 𝔫₁.1 := dvd_trans (by simpa using (Modulus.mem_support_iff _ v).mp hvf.1) ⟨𝔞₀.1, by rw [mul_comm, ← Submonoid.coe_mul]; exact congrArg Subtype.val (idealDiv_spec ha0_dvd_n1)⟩
    exact ⟨dvd_cuspC_of_CInftySet (dvd_mul_of_dvd_left hvn1 𝔫₂.1) hvf.2, hvn1⟩
  have heval_aux_eq : evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) δ M = evalSignedChar (rayCharPrimFin χ₁) δ M := by
    let 𝔭 := prodIdeal J_c
    by_cases hδ0 : δ = 0
    · obtain ⟨r, hr, hr1⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp ((show β * 𝒜'.c = -1 by linear_combination -hdet_eq + 𝒜'.a * hδ0) ▸ hbc_mem_c)
      have hc_top : cuspC P 𝒜' = ⊤ := Ideal.eq_top_of_isUnit_mem _ ((IsFractionRing.injective (𝓞 F) F (hr1.trans (by simp : (-1 : F) = algebraMap (𝓞 F) F (-1)))) ▸ hr) isUnit_neg_one
      have ha0_1 : 𝔞₀ = 1 := Subtype.ext (by rw [hc_top] at ha0_dvd_c; exact (top_le_iff.mp (Ideal.le_of_dvd ha0_dvd_c)).trans Ideal.one_eq_top.symm)
      have hJc_empty : J_c = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (hc_top ▸ (hJ_c_dvd v hv).1)))
      have hJp : prodIdeal J_c = 1 := by simp [hJc_empty, prodIdeal]
      have h1 : finiteConductor0 χ₁ = 1 := ha0_1
      simp only [evalSignedChar, hδ0, ↓reduceDIte, hJp, mul_one, h1, ↓reduceIte, charOnFracIdeal, inducedAuxChar, MonoidHom.comp_apply, classMap_rayClassMk, dite_eq_left (mem_idealsPrimeTo_one rfl M)]
      exact congrArg (fun x ↦ (rayCharPrimFin χ₁ (rayClassMk (narrowRayModulus 𝔞₀) x) : ℂ)) (Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ _))
    · let A := toPrincipalIdeal (𝓞 F) F (Units.mk0 δ hδ0) * M
      have hprime_iff : A ∈ idealsPrimeTo (narrowRayModulus (𝔞₀ * 𝔭)) ↔ A ∈ idealsPrimeTo (narrowRayModulus 𝔞₀) := by
        refine ⟨fun h ↦ TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp h v (Modulus.support_mono (narrowRayModulus_dvd_mul 𝔞₀ 𝔭) hv),
          fun h ↦ TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ ?_⟩
        by_cases hva0 : v ∈ (narrowRayModulus 𝔞₀).support
        · exact TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp h v hva0
        · have hvp : v.asIdeal ∣ 𝔭.1 := by
            have hvd := (Modulus.mem_support_iff _ v).mp hv; rw [narrowRayModulus_finitePart, Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le] at hvd
            exact hvd.elim (fun hd ↦ absurd (Ideal.dvd_iff_le.mpr hd) fun h2 ↦ hva0 ((Modulus.mem_support_iff _ v).mpr h2)) Ideal.dvd_iff_le.mpr
          obtain ⟨hvc, hvn1⟩ := hJ_c_dvd v (prime_dvd_prodIdeal_iff.mp hvp)
          have hvn2 : ¬ v.asIdeal ∣ 𝔫₂.1 := fun hd ↦ v.isPrime.ne_top <| top_le_iff.mp <| (Ideal.isCoprime_iff_sup_eq.mp hcop).symm.trans_le <| sup_le (Ideal.le_of_dvd hvn1) (Ideal.le_of_dvd hd)
          obtain ⟨ha0', _⟩ := ord_cuspA_zero_of_dvd_cuspC hvc
          have hcnt_ad : FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ (𝒜'.a * δ)) = 0 := by
            by_cases hc0 : 𝒜'.c = 0
            · rw [show 𝒜'.a * δ = 1 by linear_combination hdet_eq + β * hc0, map_one, FractionalIdeal.count_one]
            · have hc_ne : cuspC P 𝒜' ≠ ⊥ := fun hb ↦ by
                have h0' : (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) = 0 := by rw [hb, FractionalIdeal.coeIdeal_bot]
                have hsc : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c ≠ 0 :=
                  FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc0
                rw [cuspC_coe_eq] at h0'
                exact mul_ne_zero (mul_ne_zero hsc (Units.ne_zero _)) (inv_ne_zero (Units.ne_zero _)) h0'
              rw [show 𝒜'.a * δ = 1 + β * 𝒜'.c by linear_combination hdet_eq]; exact count_one_add_mem_ideal_eq_zero hc_ne hvc hbc_mem_c (by rw [← show 𝒜'.a * δ = 1 + β * 𝒜'.c by linear_combination hdet_eq]; exact mul_ne_zero ha0' hδ0)
          have hδ_Binv : δ ∈ (((cuspB P 𝒜')⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := (show (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ≤ ((cuspB P 𝒜')⁻¹ : FractionalIdeal (𝓞 F)⁰ F) by simpa using mul_le_mul_of_nonneg_right (FractionalIdeal.coeIdeal_le_one (I := 𝔫₂.1)) (FractionalIdeal.zero_le _)) hδ
          have hcnt_B : FractionalIdeal.count F v ((toPrincipalIdeal (𝓞 F) F (Units.mk0 δ hδ0) * cuspB P 𝒜' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
            rw [show toPrincipalIdeal (𝓞 F) F (Units.mk0 δ hδ0) * cuspB P 𝒜' = toPrincipalIdeal (𝓞 F) F (Units.mk0 δ hδ0) * ((cuspB P 𝒜')⁻¹)⁻¹ by rw [inv_inv]]
            exact count_mul_inv_eq_zero_of_prod hδ0 ha0' hδ_Binv (by simpa using (FractionalIdeal.spanSingleton_le_iff_mem.mp (le_sup_left : _ ≤ (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F)) : 𝒜'.a ∈ (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F))) (by rw [mul_comm]; exact hcnt_ad)
          rw [show A = (toPrincipalIdeal (𝓞 F) F (Units.mk0 δ hδ0) * cuspB P 𝒜') * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ from Units.ext (by simp [A, M]; ring), Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, FractionalIdeal.coe_mk0, (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫₂.2)).mpr hvn2, hcnt_B, neg_zero, add_zero]
      simp only [evalSignedChar, hδ0, ↓reduceDIte]; congr 1
      · refine Finset.prod_congr rfl fun w _ ↦ ?_; split_ifs <;> [rfl; rw [inducedAuxChar, charSign_comp_classMap]]
      · simp only [charOnFracIdeal, inducedAuxChar, MonoidHom.comp_apply, classMap_rayClassMk]
        by_cases hA : A ∈ idealsPrimeTo (narrowRayModulus 𝔞₀)
        · rw [dite_eq_left hA, dite_eq_left (hprime_iff.mpr hA)]; exact congrArg (fun x ↦ (rayCharPrimFin χ₁ (rayClassMk (narrowRayModulus 𝔞₀) x) : ℂ)) (Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ _))
        · rw [dite_eq_right hA, dite_eq_right (mt hprime_iff.mp hA)]
  have heval_δ : evalSignedChar (rayCharPrimFin χ₁) δ M = charOnIdeal (rayCharPrimFin χ₁)⁻¹ 𝔫₂.1 * evalSignedChar (rayCharPrimFin χ₁)⁻¹ 𝒜'.a (cuspB P 𝒜')⁻¹ := by
    have hδ_mem : δ ∈ ((M⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rwa [show M⁻¹ = FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ by dsimp [M]; rw [mul_inv, inv_inv, mul_comm]]
    have hmul := evalSignedChar_mul (rayCharPrimFin χ₁) (FractionalIdeal.spanSingleton_le_iff_mem.mp (le_sup_left : _ ≤ (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F)) : 𝒜'.a ∈ (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F)) hδ_mem
    rw [show (cuspB P 𝒜' * M⁻¹)⁻¹ = (FractionalIdeal.mk0 F 𝔫₂)⁻¹ by rw [mul_inv, inv_inv]; dsimp [M]; rw [← mul_assoc, inv_mul_cancel, one_mul], inv_inv] at hmul
    have hLHS : evalSignedChar (rayCharPrimFin χ₁) (𝒜'.a * δ) (FractionalIdeal.mk0 F 𝔫₂)⁻¹ = charOnIdeal (rayCharPrimFin χ₁)⁻¹ 𝔫₂.1 := by
      rw [show 𝒜'.a * δ = 1 + β * 𝒜'.c by linear_combination hdet_eq]; exact evalSignedChar_one_add_mk0_inv (rayCharPrimFin χ₁) hcop_a0_n2 (by simpa using hbc_mem_a0)
    have hA_inv : evalSignedChar (rayCharPrimFin χ₁) 𝒜'.a (cuspB P 𝒜')⁻¹ * evalSignedChar (rayCharPrimFin χ₁)⁻¹ 𝒜'.a (cuspB P 𝒜')⁻¹ = 1 :=
      evalSignedChar_mul_inv_eq_one (rayCharPrimFin χ₁) (fun ha0 ↦ TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
        obtain ⟨ha0', hcnt⟩ := ord_cuspA_zero_of_dvd_cuspC (dvd_trans ((Modulus.mem_support_iff _ v).mp hv) ha0_dvd_c); simpa [ha0'] using hcnt)
        (fun ha0 ↦ Subtype.ext <| (top_unique <| Ideal.le_of_dvd <| by have h := ha0_dvd_c; rwa [cuspC_eq_one_of_a_zero ha0, Ideal.one_eq_top] at h).trans Ideal.one_eq_top.symm)
    calc evalSignedChar (rayCharPrimFin χ₁) δ M = evalSignedChar (rayCharPrimFin χ₁)⁻¹ 𝒜'.a (cuspB P 𝒜')⁻¹ * (evalSignedChar (rayCharPrimFin χ₁) 𝒜'.a (cuspB P 𝒜')⁻¹ * evalSignedChar (rayCharPrimFin χ₁) δ M) := by rw [← mul_assoc, mul_comm (evalSignedChar (rayCharPrimFin χ₁)⁻¹ _ _), hA_inv, one_mul]
      _ = charOnIdeal (rayCharPrimFin χ₁)⁻¹ 𝔫₂.1 * evalSignedChar (rayCharPrimFin χ₁)⁻¹ 𝒜'.a (cuspB P 𝒜')⁻¹ := by rw [← hmul, hLHS, mul_comm]
  have heval_β : evalSignedChar χ₂⁻¹ β ((periodIdeal P 𝒜'.cl)⁻¹ * cuspB P 𝒜') = charOnIdeal (rayCharPrimFin χ₂) 𝔞₀.1 * evalSignedChar χ₂ (-𝒜'.c) (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F 𝔞₀)⁻¹) := by
    let K := periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹
    have hKinv : K⁻¹ = (periodIdeal P 𝒜'.cl)⁻¹ * cuspB P 𝒜' := by dsimp [K]; rw [mul_inv, inv_inv, mul_comm]
    have hKval : ((K : FractionalIdeal (𝓞 F)⁰ F)⁻¹) = (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) := by simpa [Units.val_inv_eq_inv_val] using congrArg Units.val hKinv
    have hβK : β ∈ (K : FractionalIdeal (𝓞 F)⁰ F) := by simpa [K] using hβ
    have hnc_mem : -𝒜'.c ∈ ((K⁻¹ * FractionalIdeal.mk0 F 𝔞₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := mul_le_mul_of_nonneg_right (fun _ hx ↦ (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr (by obtain ⟨r, hr, hreq⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx; exact ⟨r, Ideal.le_of_dvd ha0_dvd_c hr, hreq⟩)) (FractionalIdeal.zero_le (K⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
      rw [cuspC_coe_eq, ← spanSingleton_neg_eq, hKval, show FractionalIdeal.spanSingleton (𝓞 F)⁰ (-𝒜'.c) * ↑(periodIdeal P 𝒜'.cl) * (↑(cuspB P 𝒜'))⁻¹ * ((↑(periodIdeal P 𝒜'.cl))⁻¹ * ↑(cuspB P 𝒜')) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (-𝒜'.c) by
        calc _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (-𝒜'.c) * (↑(periodIdeal P 𝒜'.cl) * (↑(periodIdeal P 𝒜'.cl))⁻¹) * ((↑(cuspB P 𝒜'))⁻¹ * ↑(cuspB P 𝒜')) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (Units.ne_zero _), inv_mul_cancel₀ (Units.ne_zero _), mul_one, mul_one]] at hm
      rw [Units.val_mul, FractionalIdeal.coe_mk0, Units.val_inv_eq_inv_val, mul_comm, hKval]; exact FractionalIdeal.spanSingleton_le_iff_mem.mp hm
    have hmul := evalSignedChar_mul χ₂ hβK hnc_mem
    rw [show (K * (K⁻¹ * FractionalIdeal.mk0 F 𝔞₀))⁻¹ = (FractionalIdeal.mk0 F 𝔞₀)⁻¹ by rw [← mul_assoc, mul_inv_cancel, one_mul],
      show (K⁻¹ * FractionalIdeal.mk0 F 𝔞₀)⁻¹ = K * (FractionalIdeal.mk0 F 𝔞₀)⁻¹ by rw [mul_inv, inv_inv, mul_comm]] at hmul
    have hLHS : evalSignedChar χ₂ (β * (-𝒜'.c)) (FractionalIdeal.mk0 F 𝔞₀)⁻¹ = charOnIdeal χ₂⁻¹ 𝔞₀.1 := by
      rw [show β * (-𝒜'.c) = 1 + -(𝒜'.a * δ) by linear_combination hdet_eq]; exact evalSignedChar_one_add_mk0_inv χ₂ hcop_a0_n2.symm (Submodule.neg_mem _ had_mem_n2)
    have hB_inv : evalSignedChar χ₂ β K⁻¹ * evalSignedChar χ₂⁻¹ β K⁻¹ = 1 := by
      refine evalSignedChar_mul_inv_eq_one χ₂ (fun hβ0 ↦ TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ ?_) (fun hβ0 ↦ ?_)
      · have hv2 : v.asIdeal ∣ 𝔫₂.1 := (Modulus.mem_support_iff _ v).mp hv
        have hc_ne : 𝒜'.c ≠ 0 := fun hcz ↦ v.isPrime.ne_top <| top_le_iff.mp <| Ideal.le_of_dvd (by rw [hc0_imp hcz, Submonoid.coe_one, Ideal.one_eq_top] at hv2; exact hv2)
        have hnc_in : -𝒜'.c ∈ ((K⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [Units.val_inv_eq_inv_val]; exact (show ((K⁻¹ * FractionalIdeal.mk0 F 𝔞₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ (K⁻¹ : FractionalIdeal (𝓞 F)⁰ F) by simpa using mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔞₀.1)) (FractionalIdeal.zero_le _)) hnc_mem
        refine count_mul_inv_eq_zero_of_prod hβ0 (neg_ne_zero.mpr hc_ne) hβK (by simpa [Units.val_inv_eq_inv_val] using hnc_in) ?_
        have hneg : -(𝒜'.a * δ) ∈ (𝔫₂.1 : FractionalIdeal (𝓞 F)⁰ F) := by rw [← FractionalIdeal.coe_mk0]; exact Submodule.neg_mem _ had_mem_n2
        rw [show β * (-𝒜'.c) = 1 + -(𝒜'.a * δ) by linear_combination hdet_eq]
        exact count_one_add_mem_ideal_eq_zero (nonZeroDivisors.ne_zero 𝔫₂.2) hv2 hneg (by rw [← show β * (-𝒜'.c) = 1 + -(𝒜'.a * δ) by linear_combination hdet_eq]; exact mul_ne_zero hβ0 (neg_ne_zero.mpr hc_ne))
      · obtain ⟨r, hr, hr1⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp ((show 𝒜'.a * δ = 1 by linear_combination hdet_eq + 𝒜'.c * hβ0) ▸ had_mem_n2)
        exact Subtype.ext ((Ideal.eq_top_of_isUnit_mem _ ((IsFractionRing.injective (𝓞 F) F (by simpa using hr1)) ▸ hr) isUnit_one).trans Ideal.one_eq_top.symm)
    have hprim2 : charOnIdeal (rayCharPrimFin χ₂) 𝔞₀.1 = charOnIdeal χ₂ 𝔞₀.1 :=
      (show ∀ {c : (Ideal (𝓞 F))⁰}, c = 𝔫₂ → ∀ p : NarrowRayClassGroup c →* ℂˣ, rayCharToMathlibHecke p = rayCharToMathlibHecke χ₂ → charOnIdeal p 𝔞₀.1 = charOnIdeal χ₂ 𝔞₀.1 from
        fun hc p hp ↦ by subst hc; have hpeq : p = χ₂ := HeckeCharacter.ofRayClassCharacter_injective (narrowRayModulus _) (by ext y; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f y) hp); rw [hpeq]) h𝔟₀ (rayCharPrimFin χ₂) (hecke_primFin χ₂)
    rw [hprim2, ← hKinv]
    calc evalSignedChar χ₂⁻¹ β K⁻¹ = evalSignedChar χ₂⁻¹ β K⁻¹ * (charOnIdeal χ₂ 𝔞₀.1 * charOnIdeal χ₂⁻¹ 𝔞₀.1) := by rw [(charOnFracIdeal_mk0_inv χ₂ hcop_a0_n2.symm).2, mul_one]
      _ = charOnIdeal χ₂ 𝔞₀.1 * (evalSignedChar χ₂⁻¹ β K⁻¹ * (evalSignedChar χ₂ β K⁻¹ * evalSignedChar χ₂ (-𝒜'.c) (K * (FractionalIdeal.mk0 F 𝔞₀)⁻¹))) := by rw [← hmul, hLHS]; ring
      _ = charOnIdeal χ₂ 𝔞₀.1 * evalSignedChar χ₂ (-𝒜'.c) (K * (FractionalIdeal.mk0 F 𝔞₀)⁻¹) := by rw [← mul_assoc (evalSignedChar χ₂⁻¹ _ _), mul_comm (evalSignedChar χ₂⁻¹ _ _), hB_inv, one_mul]
  let χprod := inducedProdChar 𝔫₂ 𝔫₁ χ₂ χ₁⁻¹; let ψ := cuspT0Char P χ₁ χ₂ 𝒜'
  have hψ_hecke : rayCharToMathlibHecke ψ = rayCharToMathlibHecke (rayCharPrimFin χprod)⁻¹ := by
    rw [hecke_inv_congr (hecke_primFin χprod)]; ext c
    have hmul : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (f g : NarrowRayClassGroup 𝔪 →* ℂˣ), (rayCharToMathlibHecke (f * g) c : ℂ) = (rayCharToMathlibHecke f c : ℂ) * (rayCharToMathlibHecke g c : ℂ) := fun f g ↦ by change ((HeckeCharacter.ofRayClassCharacter _ (f * g) c : ℂˣ) : ℂ) = _; rw [map_mul, ContinuousMonoidHom.mul_apply, Units.val_mul]; rfl
    have hinv : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (f : NarrowRayClassGroup 𝔪 →* ℂˣ), (rayCharToMathlibHecke f⁻¹ c : ℂ) = (rayCharToMathlibHecke f c : ℂ)⁻¹ := fun f ↦ by change ((HeckeCharacter.ofRayClassCharacter _ f⁻¹ c : ℂˣ) : ℂ) = _; rw [map_inv, ContinuousMonoidHom.inv_apply, Units.val_inv_eq_inv_val]; rfl
    change (rayCharToMathlibHecke ψ c : ℂ) = (rayCharToMathlibHecke χprod⁻¹ c : ℂ); dsimp only [ψ, cuspT0Char, χprod, inducedProdChar, inducedAuxChar]
    rw [hmul, hinv, hmul, congrArg (fun h : NumberField.HeckeCharacter (𝓞 F) F ↦ h c) (hecke_comp_classMap _ _), congrArg (fun h : NumberField.HeckeCharacter (𝓞 F) F ↦ h c) (hecke_comp_classMap _ _), congrArg (fun h : NumberField.HeckeCharacter (𝓞 F) F ↦ h c) (hecke_primFin χ₁), congrArg (fun h : NumberField.HeckeCharacter (𝓞 F) F ↦ h c) (hecke_comp_classMap _ _), congrArg (fun h : NumberField.HeckeCharacter (𝓞 F) F ↦ h c) (hecke_comp_classMap _ _), congrArg (fun h : NumberField.HeckeCharacter (𝓞 F) F ↦ h c) (hecke_comp_classMap _ _), hinv, hinv, mul_inv, inv_inv, mul_comm]
  obtain ⟨hfc_prod, hgs_prod⟩ := rayCharGaussSum_coprime_mul χ₂ χ₁ (by rw [h𝔟₀]; exact hcop_a0_n2.symm)
  have hfc_prod' : finiteConductor0 χprod = 𝔫₂ * 𝔞₀ := by dsimp only [χprod]; rw [hfc_prod, h𝔟₀]
  have hfc_ψ : finiteConductor0 ψ = 𝔞₀ * 𝔫₂ := by rw [finCond_eq_of_hecke hψ_hecke, finCond_inv, finCond_eq_of_hecke (hecke_primFin χprod), hfc_prod', mul_comm]
  have hL_eq : rayCharLValue ψ 0 = rayCharLValue (rayCharPrimFin χprod)⁻¹ (1 - ((1 : ℤ) : ℂ)) := by rw [Int.cast_one, sub_self, rayCharLValue_eq_of_hecke hψ_hecke 0]
  have heuler_eq : (∏ v ∈ primesDivNotDiv ((𝔞₀ * prodIdeal J_c) * 𝔫₂) (finiteConductor0 ψ), ((1 : ℂ) - rayCharPrimEval ψ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-(0 : ℂ)))) =
      ∏ v ∈ J_c, ((1 : ℂ) - rayCharPrimEval (rayCharPrimFin χprod)⁻¹ v * (Ideal.absNorm v.asIdeal : ℂ) ^ ((1 : ℤ) - 1)) := by
    have hsub : primesDivNotDiv ((𝔞₀ * prodIdeal J_c) * 𝔫₂) (finiteConductor0 ψ) ⊆ J_c := fun v hv ↦ by
      simp only [primesDivNotDiv, Finset.mem_sdiff, Modulus.mem_support_iff, hfc_ψ, narrowRayModulus_finitePart] at hv
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le, v.isPrime.mul_le] at hv
      rcases hv.1 with (h1 | h1) | h1
      · exact absurd (dvd_mul_of_dvd_left (Ideal.dvd_iff_le.mpr h1) _) hv.2
      · exact prime_dvd_prodIdeal_iff.mp (Ideal.dvd_iff_le.mpr h1)
      · exact absurd (dvd_mul_of_dvd_right (Ideal.dvd_iff_le.mpr h1) _) hv.2
    rw [Finset.prod_subset hsub fun v hvJ hvn ↦ ?_]
    · refine Finset.prod_congr rfl fun v _ ↦ ?_; rw [neg_zero, cpow_zero, mul_one, sub_self, zpow_zero, mul_one, rayCharPrimEval_eq_of_hecke hψ_hecke v]
    · have hvs : v ∈ (narrowRayModulus ((𝔞₀ * prodIdeal J_c) * 𝔫₂)).support := (Modulus.mem_support_iff _ v).mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (prime_dvd_prodIdeal_iff.mpr hvJ) _) _)
      have hvc : v.asIdeal ∣ (finiteConductor0 ψ).1 := (Modulus.mem_support_iff (narrowRayModulus (finiteConductor0 ψ)) v).mp <| by by_contra hnc; exact hvn (Finset.mem_sdiff.mpr ⟨hvs, hnc⟩)
      rw [neg_zero, cpow_zero, mul_one, rayCharPrimEval_eq_zero_of_dvd_finCond ψ hvc, sub_zero]
  have hxi : (∏ w : InfinitePlace F, xiZeroCont 1 0 (z w).im) = (-(Real.pi : ℂ) * Complex.I) ^ Module.finrank ℚ F := by
    simp_rw [show ∀ w : InfinitePlace F, xiZeroCont 1 0 (z w).im = -(Real.pi : ℂ) * Complex.I from fun w ↦ by simp [xiZeroCont]; ring, Finset.prod_const, Finset.card_univ, card_infinitePlace_eq_finrank]
  have hpi : (-(Real.pi : ℂ) * Complex.I) ^ Module.finrank ℚ F ≠ 0 := pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
  have ht_pos : (0 : ℝ) < (FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) := by exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hnorm_t : ((((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (1 - (0 : ℂ))) = (normFactor P 1 𝒜'.cl)⁻¹ * (normFactor P 1 𝒜'.cl)⁻¹ := by
    rw [sub_zero, cpow_one]; simp only [normFactor, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
    rw [← Real.rpow_neg ht_pos.le, ← Real.rpow_add ht_pos]; nth_rw 1 [← Real.rpow_one ((FractionalIdeal.absNorm (P.t 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)]; congr 1; norm_num
  have hnorm_div : (((Ideal.absNorm 𝔞₀.1 : ℂ) / (Ideal.absNorm (finiteConductor0 χprod).1 : ℂ)) ^ (1 : ℤ)) = (Ideal.absNorm 𝔫₂.1 : ℂ)⁻¹ := by rw [hfc_prod', Submonoid.coe_mul, map_mul, Nat.cast_mul, zpow_one, mul_comm (Ideal.absNorm 𝔫₂.1 : ℂ), div_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔞₀.2))]
  have hgs_div : rayCharGaussSum χprod / rayCharGaussSum χ₁⁻¹ = charOnIdeal (rayCharPrimFin χ₂) 𝔞₀.1 * charOnIdeal (rayCharPrimFin χ₁)⁻¹ 𝔫₂.1 * rayCharGaussSum χ₂ := by rw [hgs_prod, mul_div_cancel_right₀ _ (rayCharGaussSum_ne_zero χ₁⁻¹), show (finiteConductor0 χ₂).1 = 𝔫₂.1 from hprim]
  rw [cuspT0PreFactor, eulerDepletedL, eisPVal]; dsimp only
  rw [hd_inf, hd_0, show (-2 * (0 : ℂ)) = 0 by ring, cpow_zero, Finset.prod_empty, mul_one, hL_eq, heuler_eq, heval_aux_eq, heval_δ, heval_β, hnorm_div, hgs_div, hxi, Complex.Gamma_one, one_pow, zpow_natCast, show (-2 * (Real.pi : ℂ) * Complex.I) = 2 * (-(Real.pi : ℂ) * Complex.I) by ring, mul_pow, hnorm_t]
  dsimp only [J_c, M, 𝔫, 𝔞₀, 𝔞₁, χprod]; field_simp [hpi]

end Lib.HilbertModularForms
