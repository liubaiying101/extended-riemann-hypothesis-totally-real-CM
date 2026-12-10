module

public import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaEulerHelper
public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.OrbitZetaConvergence
import Lib.HilbertModularForms.Eisenstein.Analytic.RayCharTateBridge
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Lib.LFunctions.Factorization
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Narrow ray class character expansion of coprime `orbitZetaSum`

Expresses `orbitZetaSum k (unitsCongruenceSubgroup (narrowRayModulus 𝔪)) (I * mk0 𝔪) v₀ s`
(when `v₀ ∈ I` is either `0` at `𝔪 = 1` or coprime to `𝔪` relative to `I`) as a character-weighted
finite sum of `eulerDepletedL χ (k + 2s)` with explicit trivial-character coefficient.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma char_norm_eq_one {𝔪 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔪 →* ℂˣ) (g : NarrowRayClassGroup 𝔪) : ‖(χ g : ℂ)‖ = 1 := by
  obtain ⟨c, rfl⟩ := rayClassQuotient_surjective (narrowRayModulus 𝔪) g
  obtain ⟨n, hn, hpow⟩ := (HeckeCharacter.isFiniteOrder_iff _).mp (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ)
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp (by rw [← norm_pow, ← HeckeCharacter.ofRayClassCharacter_apply, ← Units.val_pow_eq_pow_val, hpow c, Units.val_one, norm_one, one_pow])

omit [NumberField.IsTotallyReal F] in
private lemma idealPrimeTo_mem_iff {𝔪 : (Ideal (𝓞 F))⁰} (𝔞 : (Ideal (𝓞 F))⁰) :
    FractionalIdeal.mk0 F 𝔞 ∈ idealsPrimeTo (narrowRayModulus 𝔪) ↔ 𝔞.1 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔪) := by
  have hbot : 𝔞.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2
  rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff, Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
  simp only [hbot, ne_eq, not_false_eq_true, true_and, FractionalIdeal.coe_mk0]; exact forall₂_congr fun v _ ↦ FractionalIdeal.count_coeIdeal_eq_zero_iff hbot

omit [NumberField.IsTotallyReal F] in
private lemma idealClass_eq_rayClassMk {𝔪 : (Ideal (𝓞 F))⁰} (𝔞 : integralIdealsPrimeTo (narrowRayModulus 𝔪)) :
    let 𝔞₀ : (Ideal (𝓞 F))⁰ := ⟨𝔞.1, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.2)).1)⟩
    ∃ hpt : FractionalIdeal.mk0 F 𝔞₀ ∈ idealsPrimeTo (narrowRayModulus 𝔪), idealClass (narrowRayModulus 𝔪) 𝔞 = rayClassMk (narrowRayModulus 𝔪) ⟨FractionalIdeal.mk0 F 𝔞₀, hpt⟩ := by
  intro 𝔞₀; refine ⟨(idealPrimeTo_mem_iff 𝔞₀).mpr 𝔞.2, ?_⟩; rw [idealClass_apply]; congr 1
  exact Subtype.ext (Units.ext <| (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom (R := 𝓞 F) (K := F) (narrowRayModulus 𝔪).support 𝔞).trans (FractionalIdeal.coe_mk0 F 𝔞₀).symm)

omit [NumberField.IsTotallyReal F] in
private lemma eulerDepletedL_eq_tsum_idealPrimeTo {𝔪 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔪 →* ℂˣ) {z : ℂ} (hz : 1 < z.re) :
    eulerDepletedL χ z = ∑' 𝔞 : integralIdealsPrimeTo (narrowRayModulus 𝔪), (χ (idealClass (narrowRayModulus 𝔪) 𝔞) : ℂ) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-z) := by
  classical
  set χa := toAlpoge χ; set 𝔟 := finiteConductor0 χ; set T := primesDivNotDiv 𝔪 𝔟; have hcond : χa.conductor = 𝔟.1 := toAlpoge_conductor_eq χ
  let g₂ : Ideal (𝓞 F) →* ℂ :=
    { toFun := fun I ↦ if hI : I ≠ ⊥ then charOnFracIdeal χ (FractionalIdeal.mk0 F ⟨I, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hI)⟩) * (Ideal.absNorm I : ℂ) ^ (-z) else 0
      map_one' := by
        have h1 : (1 : Ideal (𝓞 F)) ≠ ⊥ := by rw [Ideal.one_eq_top]; exact top_ne_bot
        have hmk1 : FractionalIdeal.mk0 F ⟨(1 : Ideal (𝓞 F)), mem_nonZeroDivisors_of_ne_zero (by simp)⟩ = 1 := Units.ext (by simp)
        have hmem : _ ∈ idealsPrimeTo (narrowRayModulus 𝔪) := hmk1 ▸ (idealsPrimeTo _).one_mem
        rw [dite_eq_left h1, charOnFracIdeal, dite_eq_left hmem, show (⟨_, hmem⟩ : idealsPrimeTo (narrowRayModulus 𝔪)) = 1 from Subtype.ext hmk1, map_one, map_one, Units.val_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow, mul_one]
      map_mul' := fun I J ↦ by
        by_cases hI : I = ⊥; · subst hI; simp
        by_cases hJ : J = ⊥; · subst hJ; simp
        have hIJ : I * J ≠ ⊥ := by simpa [Submodule.zero_eq_bot] using mul_ne_zero hI hJ
        let I₀ : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hI)⟩; let J₀ : (Ideal (𝓞 F))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hJ)⟩
        have hmul_mk : FractionalIdeal.mk0 F (I₀ * J₀) = FractionalIdeal.mk0 F I₀ * FractionalIdeal.mk0 F J₀ := Units.ext (by simp [I₀, J₀])
        have hmem_iff : FractionalIdeal.mk0 F (I₀ * J₀) ∈ idealsPrimeTo (narrowRayModulus 𝔪) ↔ FractionalIdeal.mk0 F I₀ ∈ idealsPrimeTo (narrowRayModulus 𝔪) ∧ FractionalIdeal.mk0 F J₀ ∈ idealsPrimeTo (narrowRayModulus 𝔪) := by
          simp only [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff, hmul_mk, Units.val_mul, FractionalIdeal.coe_mk0]
          have hc := fun v ↦ FractionalIdeal.count_mul F v (FractionalIdeal.coeIdeal_ne_zero.mpr hI) (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)
          exact ⟨fun h ↦ ⟨fun v hv ↦ by dsimp only [I₀, J₀] at *; linarith [h v hv, hc v, FractionalIdeal.count_coeIdeal_nonneg F v I, FractionalIdeal.count_coeIdeal_nonneg F v J], fun v hv ↦ by dsimp only [I₀, J₀] at *; linarith [h v hv, hc v, FractionalIdeal.count_coeIdeal_nonneg F v I, FractionalIdeal.count_coeIdeal_nonneg F v J]⟩, fun ⟨ha, hb⟩ v hv ↦ by dsimp only [I₀, J₀] at *; rw [hc v, ha v hv, hb v hv, add_zero]⟩
        have hchar : charOnFracIdeal χ (FractionalIdeal.mk0 F (I₀ * J₀)) = charOnFracIdeal χ (FractionalIdeal.mk0 F I₀) * charOnFracIdeal χ (FractionalIdeal.mk0 F J₀) := by
          by_cases h1 : FractionalIdeal.mk0 F I₀ ∈ idealsPrimeTo (narrowRayModulus 𝔪) <;> by_cases h2 : FractionalIdeal.mk0 F J₀ ∈ idealsPrimeTo (narrowRayModulus 𝔪)
          · have h12 := hmem_iff.mpr ⟨h1, h2⟩; simp only [charOnFracIdeal, h1, h2, h12, ↓reduceDIte]
            rw [show rayClassMk (narrowRayModulus 𝔪) ⟨FractionalIdeal.mk0 F (I₀ * J₀), h12⟩ = rayClassMk (narrowRayModulus 𝔪) ⟨FractionalIdeal.mk0 F I₀, h1⟩ * rayClassMk (narrowRayModulus 𝔪) ⟨FractionalIdeal.mk0 F J₀, h2⟩ from (congrArg (rayClassMk _) (Subtype.ext hmul_mk)).trans (map_mul _ _ _), map_mul, Units.val_mul]
          all_goals simp only [charOnFracIdeal, h1, h2, show FractionalIdeal.mk0 F (I₀ * J₀) ∉ idealsPrimeTo (narrowRayModulus 𝔪) from fun h ↦ by have := hmem_iff.mp h; tauto, ↓reduceDIte, mul_zero, zero_mul]
        rw [dite_eq_left hIJ, dite_eq_left hI, dite_eq_left hJ, show (⟨I * J, _⟩ : (Ideal (𝓞 F))⁰) = I₀ * J₀ from rfl, hchar, map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]; ring }
  have hg₂_sum : Summable fun I : Ideal (𝓞 F) ↦ ‖g₂ I‖ := by
    refine (GroundTheory.Global.summable_absNorm_rpow_inv hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun I ↦ ?_
    by_cases hI : I = ⊥; · subst hI; simp [g₂, inv_nonneg, Real.rpow_nonneg]
    change ‖if h : I ≠ ⊥ then _ else 0‖ ≤ _; rw [dite_eq_left hI, norm_mul, Complex.cpow_neg, norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]))]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by unfold charOnFracIdeal; split_ifs <;> [exact (char_norm_eq_one χ _).le; norm_num])
  have hp₂ := GroundTheory.Global.hasProd_euler g₂ hg₂_sum (by simp [g₂]); have hp₁ := χa.LFunction_hasProd_all hz; rw [← χa.continuedLFunction_eq hz, show χa.continuedLFunction z = rayCharLValue χ z from rfl] at hp₁
  have hg2_dvd : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔪.1 → g₂ v.asIdeal = 0 := fun v hvN ↦ by
    have hnm : FractionalIdeal.mk0 F ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using v.ne_bot)⟩ ∉ idealsPrimeTo (narrowRayModulus 𝔪) := fun hmem ↦ absurd dvd_rfl ((FractionalIdeal.count_coeIdeal_eq_zero_iff v.ne_bot).mp (by simpa using TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem v ((Modulus.mem_support_iff _ v).mpr hvN)))
    change (if h : v.asIdeal ≠ ⊥ then _ else 0) = 0; rw [dite_eq_left v.ne_bot, charOnFracIdeal, dite_eq_right hnm, zero_mul]
  let f₁ : HeightOneSpectrum (𝓞 F) → ℂ := fun v ↦ (1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))⁻¹; let f₂ : HeightOneSpectrum (𝓞 F) → ℂ := fun v ↦ (1 - g₂ v.asIdeal)⁻¹
  let P : ℂ := ∏ v ∈ T, (1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z))
  have hP_eq : P = ∏ v ∈ T, ((1 : ℂ) - rayCharPrimEval χ v * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) := Finset.prod_congr rfl fun v _ ↦ by rw [New.Tower.alpogeCoeff_asIdeal_eq (rayCharToMathlibHecke χ) (rayCharToMathlibHecke_isFiniteOrder χ) v]; rfl
  have hev : ∀ᶠ S : Finset (HeightOneSpectrum (𝓞 F)) in atTop, (∏ v ∈ S, f₁ v) * P = ∏ v ∈ S, f₂ v := by
    refine eventually_atTop.mpr ⟨T, fun S hTS ↦ ?_⟩
    have hf_eq : ∀ v ∉ T, f₁ v = f₂ v := fun v hvT ↦ by
      by_cases hvN : v.asIdeal ∣ 𝔪.1
      · have hvb : v.asIdeal ∣ 𝔟.1 := by_contra fun hnb ↦ hvT (Finset.mem_sdiff.mpr ⟨(Modulus.mem_support_iff (narrowRayModulus 𝔪) v).mpr hvN, fun hmem ↦ hnb ((Modulus.mem_support_iff (narrowRayModulus 𝔟) v).mp hmem)⟩); simp [f₁, f₂, χa.coeff_asIdeal_of_dvd (hcond ▸ hvb), hg2_dvd v hvN]
      · have h1 := (New.Tower.alpogeCoeff_asIdeal_eq (rayCharToMathlibHecke χ) (rayCharToMathlibHecke_isFiniteOrder χ) v).trans (rayCharPrimEval_eq_charOnIdeal χ hvN)
        have hmem_int : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔪) := TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr (Ideal.isPrimeTo_asIdeal_iff.mpr fun hm ↦ hvN ((Modulus.mem_support_iff _ v).mp hm))
        have ⟨hpt, hcls⟩ := idealClass_eq_rayClassMk ⟨v.asIdeal, hmem_int⟩
        have h2 : charOnIdeal χ v.asIdeal = charOnFracIdeal χ (FractionalIdeal.mk0 F ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using v.ne_bot)⟩) := by rw [charOnIdeal, dite_eq_left hmem_int, charOnFracIdeal, dite_eq_left hpt, hcls]
        dsimp only [f₁, f₂]; rw [h1, show g₂ v.asIdeal = charOnIdeal χ v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z) from by change (if h : v.asIdeal ≠ ⊥ then _ else 0) = _; rw [dite_eq_left v.ne_bot, h2]]
    have hT_one : ∀ v ∈ T, f₁ v * (1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) = f₂ v := fun v hvT ↦ by
      have hlt := GroundTheory.Global.norm_lt_one_of_summable (χa.coeffTerm z) (χa.summable_norm_coeffTerm hz) v
      have hne : 1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z) ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [GroundTheory.Global.HeckeCharacter.coeffTerm_apply, div_eq_mul_inv, ← Complex.cpow_neg, ← h, norm_one] at hlt; exact lt_irrefl 1 hlt
      rw [show f₁ v * (1 - χa.coeff v.asIdeal * (Ideal.absNorm v.asIdeal : ℂ) ^ (-z)) = 1 from inv_mul_cancel₀ hne, show f₂ v = 1 from by simp [f₂, hg2_dvd v ((Modulus.mem_support_iff _ v).mp (Finset.mem_sdiff.mp hvT).1)]]
    rw [← Finset.prod_sdiff hTS, mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun v hv ↦ hf_eq v (Finset.mem_sdiff.mp hv).2), Finset.prod_congr rfl hT_one, Finset.prod_sdiff hTS]
  have htsum_eq : eulerDepletedL χ z = ∑' I : Ideal (𝓞 F), g₂ I := by rw [eulerDepletedL, ← hP_eq]; exact tendsto_nhds_unique ((hp₁.mul_const P).congr' hev) hp₂
  have hind : (∑' I : Ideal (𝓞 F), g₂ I) = ∑' I : Ideal (𝓞 F), (integralIdealsPrimeTo (narrowRayModulus 𝔪) : Set (Ideal (𝓞 F))).indicator g₂ I := tsum_congr fun 𝔞 ↦ by rw [Set.indicator_apply]; split_ifs with hmem <;> [rfl; (dsimp only [g₂]; change (if h : 𝔞 ≠ ⊥ then _ else 0) = 0; split_ifs with hbot <;> [rw [charOnFracIdeal, dite_eq_right (fun hfm ↦ hmem ((idealPrimeTo_mem_iff ⟨𝔞, _⟩).mp hfm)), zero_mul]; rfl])]
  rw [htsum_eq, hind, ← tsum_subtype (integralIdealsPrimeTo (narrowRayModulus 𝔪) : Set (Ideal (𝓞 F))) g₂]; refine tsum_congr fun 𝔞 ↦ ?_; have ⟨hpt, hcls⟩ := idealClass_eq_rayClassMk 𝔞; change (if h : 𝔞.1 ≠ ⊥ then _ else 0) = _; rw [dite_eq_left (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.2)).1, charOnFracIdeal, dite_eq_left hpt, hcls]

private lemma sum_inv_mul_char_eq_ite {G : Type*} [CommGroup G] [Finite G] [DecidableEq G] (c g : G) :
    have _ : Finite (G →* ℂˣ) := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.toEquiv.finite_iff.mpr inferInstance
    let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
    ∑ χ : G →* ℂˣ, (((χ c)⁻¹ : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) = if g = c then (Nat.card G : ℂ) else 0 := by
  classical
  simp_rw [show ∀ χ : G →* ℂˣ, (((χ c)⁻¹ : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) = ((χ (c⁻¹ * g) : ℂˣ) : ℂ) from fun χ ↦ by rw [map_mul, map_inv, Units.val_mul]]
  by_cases h : g = c
  · subst h; rw [ite_eq_left rfl]; simp only [inv_mul_cancel, map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_eq_nat_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  · rw [ite_eq_right h]; obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ (fun h1 ↦ h (inv_mul_eq_one.mp h1).symm)
    exact sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (MonoidHom.eval (c⁻¹ * g))) fun heq ↦ hχ₀ (Units.val_eq_one.mp (DFunLike.congr_fun heq χ₀))

private lemma unitsCongruenceSubgroup_mem_iff {𝔪 : (Ideal (𝓞 F))⁰} {ε : (𝓞 F)ˣ} :
    ε ∈ unitsCongruenceSubgroup (narrowRayModulus 𝔪) ↔ (ε : 𝓞 F) - 1 ∈ 𝔪.1 ∧ ∀ w : {w : InfinitePlace F // w.IsReal}, 0 < realEmb w.1 ((ε : 𝓞 F) : F) :=
  ⟨fun h ↦ ⟨sub_one_mem_of_isCongrOne rfl (mem_unitsCongruenceSubgroup.mp h), fun w ↦ (mem_unitsCongruenceSubgroup.mp h).pos (mem_narrowModulus_infinitePart w)⟩,
   fun ⟨h1, h2⟩ ↦ mem_unitsCongruenceSubgroup.mpr (isCongrOne_of_sub_one_mem rfl h1 fun w _ ↦ h2 w)⟩

omit [NumberField.IsTotallyReal F] in
private lemma orbit_coprime_ideal_mem_primeTo {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {𝔪 : (Ideal (𝓞 F))⁰} {v₀ : F} (hv₀ : v₀ ∈ (I : FractionalIdeal (𝓞 F)⁰ F))
    (hcop : (𝔪 = 1 ∧ v₀ = 0) ∨ ∀ v ∈ (narrowRayModulus 𝔪).support, v₀ ∉ (I * FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F))
    {x : F} (hx0 : x ≠ 0) (hxL : x - v₀ ∈ (I * FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ 𝔞 : integralIdealsPrimeTo (narrowRayModulus 𝔪), toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ = FractionalIdeal.mk0 F
      ⟨𝔞.1, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.2)).1)⟩ := by
  have hxI : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
    have hLle : (I * FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F) := mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one
    simpa using Submodule.add_mem _ (hLle hxL) hv₀
  have hle1 : ((toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
    rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0]; exact (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hxI) (FractionalIdeal.zero_le _)).trans_eq (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  obtain ⟨𝔞, h𝔞⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1; have h𝔞0 : 𝔞 ≠ ⊥ := fun hb ↦ Units.ne_zero (toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹) (by rw [← h𝔞, hb, FractionalIdeal.coeIdeal_bot])
  refine ⟨⟨𝔞, Modulus.mem_integralIdealsPrimeTo.mpr (Modulus.isCoprimeTo_iff.mpr ⟨h𝔞0, fun v hv hvd ↦ ?_⟩)⟩, Units.ext (by rw [← h𝔞, FractionalIdeal.coe_mk0])⟩
  rcases hcop with ⟨hm1, _⟩ | hcop
  · exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa [narrowRayModulus, hm1, Ideal.one_eq_top] using hv)))
  · refine hcop v hv ?_
    have hle_v : ((toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ (FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) := fun z hz ↦ by
      rw [← h𝔞] at hz; obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz; rw [FractionalIdeal.coe_mk0, primeIdeal0_val]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, Ideal.le_of_dvd hvd hy, rfl⟩
    have hx_v : x ∈ (I * FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 := mul_le_mul_of_nonneg_left hle_v (FractionalIdeal.zero_le (I : FractionalIdeal (𝓞 F)⁰ F)); rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, FractionalIdeal.spanSingleton_le_iff_mem] at h1; exact h1
    have hdiff_v : x - v₀ ∈ (I * FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) := (mul_le_mul_of_nonneg_left (fun z hz ↦ by obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz; rw [FractionalIdeal.coe_mk0, primeIdeal0_val]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, Ideal.le_of_dvd ((Modulus.mem_support_iff _ v).mp hv) hy, rfl⟩) (FractionalIdeal.zero_le _)) hxL
    show v₀ ∈ (I * FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F); rw [show v₀ = x - (x - v₀) by ring]; exact Submodule.sub_mem _ hx_v hdiff_v

omit [NumberField.IsTotallyReal F] in
private lemma residue_eq_one_of_sub_mem {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {𝔪 : (Ideal (𝓞 F))⁰} {v₀ x : F}
    (hv : v₀ ≠ 0) (hx0 : x ≠ 0) (hmem0 : toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔪))
    (hxL : x - v₀ ∈ (I * FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ hq_pt : Units.mk0 x hx0 * (Units.mk0 v₀ hv)⁻¹ ∈ primeToSubgroup (narrowRayModulus 𝔪), residueHom (narrowRayModulus 𝔪) ⟨_, hq_pt⟩ = 1 := by
  let M := narrowRayModulus 𝔪; let q_u : Fˣ := Units.mk0 x hx0 * (Units.mk0 v₀ hv)⁻¹
  have hval : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ M.finitePart → v.valuation F ((q_u : F) - 1) ≤ WithZero.exp (-(M.exponent v : ℤ)) := fun v hvd ↦ by
    by_cases hdiff : x - v₀ = 0; · simp [q_u, sub_eq_zero.mp hdiff]
    have hv0_cnt := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem0 v ((Modulus.mem_support_iff M v).mpr hvd)
    rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, coe_toPrincipalIdeal, Units.val_mk0] at hv0_cnt
    have hc := FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hdiff) (FractionalIdeal.spanSingleton_le_iff_mem.mpr hxL)
    rw [FractionalIdeal.count_mul F v (Units.ne_zero I) (Units.ne_zero _), show (FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F) = (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) from rfl, FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔪.2)] at hc
    rw [show (q_u : F) - 1 = (x - v₀) * v₀⁻¹ by simp [q_u]; field_simp, map_mul, map_inv₀, valuation_eq_exp_neg_count v hdiff, valuation_eq_exp_neg_count v hv, ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
    change _ ≤ -(M.exponent v : ℤ) at *; rw [Modulus.exponent_def, narrowRayModulus_finitePart] at *; omega
  have hq_pt : q_u ∈ primeToSubgroup M := mem_primeToSubgroup.mpr fun v hvd ↦ by
    have hlt : v.valuation F ((q_u : F) - 1) < v.valuation F (1 : F) := (hval v hvd).trans_lt <| by rw [map_one, ← WithZero.exp_zero, WithZero.exp_lt_exp]; have := Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff M v).mpr hvd); omega
    simpa using Valuation.map_add_eq_of_lt_left (v.valuation F) hlt
  exact ⟨hq_pt, Units.ext <| by rw [coe_residueHom, Units.val_one, residue_eq_one_iff]; exact hval⟩

omit [NumberField.IsTotallyReal F] in
private lemma exists_unit_of_rayClassMk_eq {𝔪 : (Ideal (𝓞 F))⁰} (J : idealsPrimeTo (narrowRayModulus 𝔪)) (σ : {w : InfinitePlace F // w.IsReal} → ℤˣ)
    (hJ : rayClassMk (narrowRayModulus 𝔪) J = residueSignRayClass (narrowRayModulus 𝔪) (1, fun w ↦ σ w.1)) :
    ∃ q : Fˣ, ∃ hq : q ∈ primeToSubgroup (narrowRayModulus 𝔪), residueHom (narrowRayModulus 𝔪) ⟨q, hq⟩ = 1 ∧
      (∀ w : {w : InfinitePlace F // w.IsReal}, TauCeti.GlobalNumberFields.signHom q w = σ w) ∧ toPrincipalIdeal (𝓞 F) F q = (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by
  let M := narrowRayModulus 𝔪; obtain ⟨y, hy⟩ := residueSignHom_surjective M (1, fun w ↦ σ w.1)
  obtain ⟨z, hz, hz_eq⟩ := mem_ray_iff.mp (show J * (TauCeti.NumberFieldArithmetic.principalIdealAway F M.support y)⁻¹ ∈ ray M by rw [← rayClassMk_eq_one_iff, map_mul, map_inv, hJ, ← principalRayClass_apply, ← residueSignRayClass_residueSignHom, hy, mul_inv_cancel])
  let q : Fˣ := (y : Fˣ) * z; have hq : q ∈ primeToSubgroup M := (primeToSubgroup M).mul_mem y.2 (congruenceSubgroup_le_primeToSubgroup M (mem_congruenceSubgroup.mpr hz))
  refine ⟨q, hq, ?_, fun w ↦ ?_, ?_⟩
  · have : (⟨q, hq⟩ : primeToSubgroup M) = y * ⟨z, congruenceSubgroup_le_primeToSubgroup M (mem_congruenceSubgroup.mpr hz)⟩ := rfl
    rw [this, map_mul, show residueHom M y = 1 by rw [← residueSignHom_fst, hy], residueHom_eq_one_of_mem_congruenceSubgroup (mem_congruenceSubgroup.mpr hz), mul_one]
  · have hzw : TauCeti.GlobalNumberFields.signHom z w = 1 := (signHom_apply_eq_one_iff z w).mpr (hz.pos (mem_narrowModulus_infinitePart w))
    have hyw := congrFun (congrArg Prod.snd hy) ⟨w, mem_narrowModulus_infinitePart w⟩; simp only [residueSignHom_snd, modulusSignHom_apply] at hyw; rw [map_mul, Pi.mul_apply, hyw, hzw, mul_one]
  · rw [map_mul, hz_eq, ← TauCeti.NumberFieldArithmetic.coe_principalIdealAway M.support y, Subgroup.coe_mul, Subgroup.coe_inv, mul_comm (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ), ← mul_assoc, mul_inv_cancel, one_mul]

omit [NumberField.IsTotallyReal F] in
private lemma exists_orbit_rep_of_target {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {𝔪 : (Ideal (𝓞 F))⁰} {v₀ : F}
    (hv₀ : v₀ ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (hv₀_ne : v₀ = 0 → 𝔪 = 1) (hmem0 : ∀ hv : v₀ ≠ 0, toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔪))
    (σ : {w : InfinitePlace F // w.IsReal} → ℤˣ) (𝔞 : integralIdealsPrimeTo (narrowRayModulus 𝔪))
    (hcls : idealClass (narrowRayModulus 𝔪) 𝔞 = open Classical in
      if hv : v₀ = 0 then residueSignRayClass (narrowRayModulus 𝔪) (1, fun w ↦ σ w.1) * rayClassMk (narrowRayModulus 𝔪) ⟨I⁻¹, mem_idealsPrimeTo_one (hv₀_ne hv) I⁻¹⟩
      else residueSignRayClass (narrowRayModulus 𝔪) (1, fun w ↦ σ w.1 * TauCeti.GlobalNumberFields.signHom (Units.mk0 v₀ hv) w.1) * rayClassMk (narrowRayModulus 𝔪) ⟨toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹, hmem0 hv⟩) :
    ∃ x : F, ∃ hx0 : x ≠ 0, x - v₀ ∈ (I * FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F) ∧ TauCeti.GlobalNumberFields.signHom (Units.mk0 x hx0) = σ ∧
      toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ = FractionalIdeal.mk0 F ⟨𝔞.1, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.2)).1)⟩ := by
  classical
  let M := narrowRayModulus 𝔪; let 𝔞₀ : (Ideal (𝓞 F))⁰ := ⟨𝔞.1, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.2)).1)⟩
  obtain ⟨h𝔞_pt, h𝔞_cls⟩ := idealClass_eq_rayClassMk 𝔞
  by_cases hv : v₀ = 0
  · subst hv; have hm1 := hv₀_ne rfl; rw [dite_eq_left rfl] at hcls
    let J : idealsPrimeTo M := ⟨FractionalIdeal.mk0 F 𝔞₀, h𝔞_pt⟩ * ⟨I, mem_idealsPrimeTo_one hm1 I⟩
    have hJ : rayClassMk M J = residueSignRayClass M (1, fun w ↦ σ w.1) := by rw [map_mul, ← h𝔞_cls, hcls, mul_assoc, ← map_mul, show (⟨I⁻¹, mem_idealsPrimeTo_one hm1 I⁻¹⟩ * ⟨I, mem_idealsPrimeTo_one hm1 I⟩ : idealsPrimeTo M) = 1 from Subtype.ext (inv_mul_cancel I), map_one, mul_one]
    obtain ⟨x_u, _, _, hx_sgn, hx_princ⟩ := exists_unit_of_rayClassMk_eq J σ hJ
    have hx_mem : (x_u : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by rw [← FractionalIdeal.spanSingleton_le_iff_mem, ← coe_toPrincipalIdeal, hx_princ, Subgroup.coe_mul, Units.val_mul, FractionalIdeal.coe_mk0]; exact (mul_le_mul_of_nonneg_right FractionalIdeal.coeIdeal_le_one (FractionalIdeal.zero_le _)).trans_eq (one_mul _)
    exact ⟨x_u, Units.ne_zero x_u, by simpa [hm1] using hx_mem, funext fun w ↦ by simpa using hx_sgn w, Units.ext (by rw [Units.mk0_val, Units.val_mul, hx_princ, Subgroup.coe_mul, Units.val_mul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one])⟩
  · rw [dite_eq_right hv] at hcls
    let J : idealsPrimeTo M := ⟨FractionalIdeal.mk0 F 𝔞₀, h𝔞_pt⟩ * ⟨toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹, hmem0 hv⟩⁻¹
    have hJ : rayClassMk M J = residueSignRayClass M (1, fun w ↦ σ w.1 * TauCeti.GlobalNumberFields.signHom (Units.mk0 v₀ hv) w.1) := by rw [map_mul, map_inv, ← h𝔞_cls, hcls, mul_assoc, mul_inv_cancel, mul_one]
    obtain ⟨q_u, hq_pt, hq_res, hq_sgn, hq_princ⟩ := exists_unit_of_rayClassMk_eq J (fun w ↦ σ w * TauCeti.GlobalNumberFields.signHom (Units.mk0 v₀ hv) w) hJ
    let x_u : Fˣ := q_u * Units.mk0 v₀ hv
    have hx_princ : toPrincipalIdeal (𝓞 F) F x_u * I⁻¹ = FractionalIdeal.mk0 F 𝔞₀ := by rw [map_mul, hq_princ, mul_assoc]; change (FractionalIdeal.mk0 F 𝔞₀ * _⁻¹) * _ = _; rw [inv_mul_cancel_right]
    have hx_mem : (x_u : F) ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
      have h1 := mul_le_mul_of_nonneg_right (show (FractionalIdeal.mk0 F 𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from FractionalIdeal.coeIdeal_le_one) (FractionalIdeal.zero_le (I : FractionalIdeal (𝓞 F)⁰ F))
      rw [← hx_princ, Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, one_mul, coe_toPrincipalIdeal, FractionalIdeal.spanSingleton_le_iff_mem] at h1; exact h1
    refine ⟨x_u, Units.ne_zero x_u, ?_, funext fun w ↦ ?_, by rw [Units.mk0_val]; exact hx_princ⟩
    · by_cases hdiff : (x_u : F) - v₀ = 0; · rw [hdiff]; exact Submodule.zero_mem _
      obtain ⟨B, hB⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp <| (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr (Submodule.sub_mem _ hx_mem hv₀)) (FractionalIdeal.zero_le (I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ))).trans_eq (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
      suffices hBm : B ≤ 𝔪.1 by
        have hBm' : (B : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by rw [FractionalIdeal.coeIdeal_le_coeIdeal]; exact hBm
        have h1 := mul_le_mul_of_nonneg_left (hB ▸ hBm') (FractionalIdeal.zero_le (I : FractionalIdeal (𝓞 F)⁰ F))
        rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, ← FractionalIdeal.coe_mk0 F 𝔪, ← Units.val_mul, FractionalIdeal.spanSingleton_le_iff_mem] at h1; exact h1
      intro y hyB; refine M.mem_finitePart_of_forall_mem_pow_exponent fun v hvd ↦ ?_
      by_cases hy0 : y = 0; · subst hy0; exact Ideal.zero_mem _
      have hcnt_y := FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hy0)) (FractionalIdeal.spanSingleton_le_iff_mem.mpr ((FractionalIdeal.mem_coeIdeal _).mpr ⟨y, hyB, rfl⟩))
      rw [hB, FractionalIdeal.count_mul F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hdiff) (Units.ne_zero I⁻¹), Units.val_inv_eq_inv_val, FractionalIdeal.count_inv] at hcnt_y
      have hq_r1 : residue M ⟨q_u, hq_pt⟩ = 1 := by rw [← coe_residueHom, hq_res, Units.val_one]
      have hdiff_val : v.valuation F ((x_u : F) - v₀) ≤ WithZero.exp (-((M.exponent v : ℤ) + FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F))) := by
        rw [show (x_u : F) - v₀ = ((q_u : F) - 1) * v₀ by simp [x_u]; ring, map_mul, neg_add, WithZero.exp_add]
        exact mul_le_mul' ((residue_eq_one_iff ⟨q_u, hq_pt⟩).mp hq_r1 v hvd) (by rw [valuation_eq_exp_neg_count v hv, WithZero.exp_le_exp, neg_le_neg_iff]; exact FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hv) (FractionalIdeal.spanSingleton_le_iff_mem.mpr hv₀))
      rw [valuation_eq_exp_neg_count v hdiff, WithZero.exp_le_exp] at hdiff_val; rw [← v.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := F), valuation_eq_exp_neg_count v ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr hy0), WithZero.exp_le_exp]; omega
    · rw [Units.mk0_val, map_mul, Pi.mul_apply, hq_sgn w, mul_assoc, Int.units_mul_self, mul_one]

/-- Character orthogonality expansion of `orbitZetaSum` for `U = unitsCongruenceSubgroup (narrowRayModulus 𝔪)`
and a coset shift `v₀ ∈ I` either equal to `0` (with `𝔪 = 1`) or coprime to `𝔪` relative to `I`. -/
theorem orbitZetaSum_coprime_eq_charSum {k : ℤ} (hk : 1 ≤ k)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔪 : (Ideal (𝓞 F))⁰) {v₀ : F}
    (hv₀ : v₀ ∈ (I : FractionalIdeal (𝓞 F)⁰ F))
    (hcop : (𝔪 = 1 ∧ v₀ = 0) ∨
      ∀ v ∈ (narrowRayModulus 𝔪).support,
        v₀ ∉ (I * FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ coeff : (NarrowRayClassGroup 𝔪 →* ℂˣ) → ℂ,
      coeff 1 =
        (open Classical in if Even k then (2 : ℂ) ^ Fintype.card (InfinitePlace F) else 0) /
          (Nat.card (NarrowRayClassGroup 𝔪) : ℂ) ∧
      ∀ s : ℂ, 1 < 2 * s.re + (k : ℝ) →
        orbitZetaSum k (unitsCongruenceSubgroup (narrowRayModulus 𝔪))
            (I * FractionalIdeal.mk0 F 𝔪) v₀ s =
          ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^
              (-((k : ℂ) + 2 * s))) *
            ∑ᶠ χ : NarrowRayClassGroup 𝔪 →* ℂˣ,
              coeff χ * eulerDepletedL χ ((k : ℂ) + 2 * s) := by
  classical
  have _ := hk; let M := narrowRayModulus 𝔪; let U := unitsCongruenceSubgroup M; let L := I * FractionalIdeal.mk0 F 𝔪; let SignVec := {w : InfinitePlace F // w.IsReal} → ℤˣ
  have hv0_one : v₀ = 0 → 𝔪 = 1 := fun hv0 ↦ by rcases hcop with ⟨hm1, _⟩ | hcop <;> [exact hm1; (by_contra hm1; obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal 𝔪.1 (fun h ↦ hm1 (Subtype.ext (h.trans Ideal.one_eq_top.symm))); exact hcop ⟨P, hP.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔪.2 (bot_unique (hb ▸ hle))⟩ ((Modulus.mem_support_iff M _).mpr (Ideal.dvd_iff_le.mpr hle)) (hv0 ▸ Submodule.zero_mem _))]
  have hmem0 : ∀ hv : v₀ ≠ 0, toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹ ∈ idealsPrimeTo M := fun hv ↦ by
    rcases hcop with ⟨_, hv0⟩ | hcop; · exact absurd hv0 hv
    have hle1 : ((toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0]; exact (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hv₀) (FractionalIdeal.zero_le _)).trans_eq (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    obtain ⟨𝔞₀, h𝔞₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1; have h𝔞₀_ne : 𝔞₀ ≠ ⊥ := fun hb ↦ Units.ne_zero (toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹) (by rw [← h𝔞₀, hb, FractionalIdeal.coeIdeal_bot])
    refine TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hvs ↦ ?_; rw [← h𝔞₀]; by_contra hne
    have hvd : v.asIdeal ∣ 𝔞₀ := by_contra fun hnd ↦ hne ((FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔞₀_ne).mpr hnd)
    have hle_v : (𝔞₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ (FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) := fun z hz ↦ by obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hz; rw [FractionalIdeal.coe_mk0, primeIdeal0_val]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨y, Ideal.le_of_dvd hvd hy, rfl⟩
    rw [h𝔞₀] at hle_v; have h1 := mul_le_mul_of_nonneg_left hle_v (FractionalIdeal.zero_le (I : FractionalIdeal (𝓞 F)⁰ F)); rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, FractionalIdeal.spanSingleton_le_iff_mem] at h1; exact hcop v hvs h1
  let c_target : SignVec → NarrowRayClassGroup 𝔪 := fun σ ↦
    if hv : v₀ = 0 then residueSignRayClass M (1, fun w ↦ σ w.1) * rayClassMk M ⟨I⁻¹, mem_idealsPrimeTo_one (hv0_one hv) I⁻¹⟩
    else residueSignRayClass M (1, fun w ↦ σ w.1 * TauCeti.GlobalNumberFields.signHom (Units.mk0 v₀ hv) w.1) * rayClassMk M ⟨toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹, hmem0 hv⟩
  let signProd : SignVec → ℂ := fun σ ↦ ∏ w : {w : InfinitePlace F // w.IsReal}, ((σ w : ℤ) : ℂ)
  have _ : Finite (NarrowRayClassGroup 𝔪 →* ℂˣ) := (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (NarrowRayClassGroup 𝔪) ℂ).some.toEquiv.finite_iff.mpr inferInstance; let _ : Fintype (NarrowRayClassGroup 𝔪 →* ℂˣ) := Fintype.ofFinite _
  let coeff : (NarrowRayClassGroup 𝔪 →* ℂˣ) → ℂ := fun χ ↦ (∑ σ : SignVec, signProd σ ^ k * (((χ (c_target σ))⁻¹ : ℂˣ) : ℂ)) / (Nat.card (NarrowRayClassGroup 𝔪) : ℂ)
  refine ⟨coeff, ?_, fun s hs ↦ ?_⟩
  · have hsum_one : ∑ σ : SignVec, signProd σ ^ k = if Even k then (2 : ℂ) ^ Fintype.card (InfinitePlace F) else 0 := by
      have hpow : ∀ σ : SignVec, signProd σ ^ k = ∏ w : {w : InfinitePlace F // w.IsReal}, ((σ w : ℤ) : ℂ) ^ k := fun σ ↦ map_prod ({ toFun := (· ^ k), map_one' := one_zpow _, map_mul' := fun a b ↦ mul_zpow a b k } : ℂ →* ℂ) (fun w ↦ ((σ w : ℤ) : ℂ)) Finset.univ
      simp_rw [hpow]; rw [← Fintype.prod_sum (fun (w : {w : InfinitePlace F // w.IsReal}) (u : ℤˣ) ↦ ((u : ℤ) : ℂ) ^ k)]; simp_rw [show (∑ u : ℤˣ, ((u : ℤ) : ℂ) ^ k) = 1 + (-1 : ℂ) ^ k from by rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by decide, Finset.sum_pair (by decide)]; simp [one_zpow]]
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm1 : (-1 : ℂ) ^ k = 1 := by rw [hm, show m + m = 2 * m by ring, zpow_mul, zpow_two]; norm_num
        rw [ite_eq_left ⟨m, hm⟩, hm1, show (1 : ℂ) + 1 = 2 by ring, Finset.prod_const, Finset.card_univ, Fintype.card_congr (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal)]
      · have hm1 : (-1 : ℂ) ^ k = -1 := by rw [hm, zpow_add₀ (by norm_num), zpow_mul, zpow_two]; norm_num
        rw [ite_eq_right (Int.not_even_iff_odd.mpr ⟨m, hm⟩)]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨Classical.arbitrary (InfinitePlace F), NumberField.IsTotallyReal.isReal _⟩) (by rw [hm1, add_neg_cancel])
    simp only [coeff, MonoidHom.one_apply, inv_one, Units.val_one, mul_one, hsum_one]
  · let _ : MulAction U F := diagUnitActionF U; let Q := Quotient (MulAction.orbitRel U F); let S := { q : Q | Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) }
    let T := { p : SignVec × integralIdealsPrimeTo M | idealClass M p.2 = c_target p.1 }; let z : ℂ := (k : ℂ) + 2 * s; have hz : 1 < z.re := by simpa [z, add_comm] using hs
    have hU : U.FiniteIndex := unitsCongruenceSubgroup_finiteIndex M
    have hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1 := fun ε hε ↦ by
      have hnorm_pos : (0 : ℝ) < Algebra.norm ℚ ((ε : 𝓞 F) : F) := by rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun w _ ↦ (unitsCongruenceSubgroup_mem_iff.mp hε).2 ⟨w, NumberField.IsTotallyReal.isReal w⟩
      rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h1 | h1
      · rw [← Algebra.coe_norm_int (K := F) (ε : 𝓞 F), h1]; simp
      · exfalso; have h2 : (Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ) = -1 := by rw [← Algebra.coe_norm_int (K := F) (ε : 𝓞 F), h1]; norm_num
        linarith
    have hsum_orb : Summable fun q : Q ↦ if Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) then ∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) * ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) else 0 :=
      (summable_norm_orbitZetaSum hU hUk L v₀ hs).congr (fun q ↦ by split_ifs <;> simp [norm_prod]) |>.of_norm
    let toTarget : S → T := fun q ↦
      let x := Quotient.out q.1; let hx0 := q.2.1; let hxL := q.2.2; let w_pair := orbit_coprime_ideal_mem_primeTo hv₀ hcop hx0 hxL; let 𝔞 := w_pair.choose; let h𝔞 := w_pair.choose_spec
      ⟨(TauCeti.GlobalNumberFields.signHom (Units.mk0 x hx0), 𝔞), by
        let 𝔞₀ : (Ideal (𝓞 F))⁰ := ⟨𝔞.1, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.2)).1)⟩
        obtain ⟨h𝔞_pt, h𝔞_cls⟩ := idealClass_eq_rayClassMk 𝔞; change idealClass M 𝔞 = c_target _; dsimp only [c_target]
        by_cases hv : v₀ = 0
        · have hm1 := hv0_one hv; rw [dite_eq_left hv]
          have hx_pt : Units.mk0 x hx0 ∈ primeToSubgroup M := mem_primeToSubgroup.mpr fun v hvd ↦ False.elim (v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa [M, narrowRayModulus, hm1, Ideal.one_eq_top] using hvd))))
          have htp_pt : toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) ∈ idealsPrimeTo M := mem_idealsPrimeTo_one hm1 _
          rw [h𝔞_cls, show (⟨FractionalIdeal.mk0 F 𝔞₀, h𝔞_pt⟩ : idealsPrimeTo M) = ⟨_, htp_pt⟩ * ⟨I⁻¹, mem_idealsPrimeTo_one hm1 _⟩ from Subtype.ext h𝔞.symm, map_mul,
            show rayClassMk M ⟨_, htp_pt⟩ = principalRayClass M ⟨_, hx_pt⟩ from by rw [principalRayClass_apply]; congr 1; exact Subtype.ext (TauCeti.NumberFieldArithmetic.coe_principalIdealAway M.support ⟨Units.mk0 x hx0, hx_pt⟩).symm, ← residueSignRayClass_residueSignHom]
          congr 2; refine Prod.ext ?_ (funext fun w ↦ by simp [modulusSignHom_apply]); let _ : Subsingleton (𝓞 F ⧸ M.finitePart) := Ideal.Quotient.subsingleton_iff.mpr (by simp [M, hm1, Ideal.one_eq_top]); exact Subsingleton.elim _ _
        · rw [dite_eq_right hv]; obtain ⟨hq_pt, hq_res⟩ := residue_eq_one_of_sub_mem hv hx0 (hmem0 hv) hxL; let q_u : Fˣ := Units.mk0 x hx0 * (Units.mk0 v₀ hv)⁻¹
          have hq_princ : toPrincipalIdeal (𝓞 F) F q_u ∈ idealsPrimeTo M := TauCeti.NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff.mpr hq_pt
          have hsub : (⟨FractionalIdeal.mk0 F 𝔞₀, h𝔞_pt⟩ : idealsPrimeTo M) = ⟨_, hq_princ⟩ * ⟨toPrincipalIdeal (𝓞 F) F (Units.mk0 v₀ hv) * I⁻¹, hmem0 hv⟩ := Subtype.ext <| Units.ext <| by dsimp only [q_u, x]; rw [Subgroup.coe_mul, ← congrArg Units.val h𝔞]; simp [coe_toPrincipalIdeal, mul_assoc]
          rw [h𝔞_cls, hsub, map_mul, show rayClassMk M ⟨_, hq_princ⟩ = principalRayClass M ⟨_, hq_pt⟩ from by rw [principalRayClass_apply]; congr 1; exact Subtype.ext (TauCeti.NumberFieldArithmetic.coe_principalIdealAway M.support ⟨q_u, hq_pt⟩).symm, ← residueSignRayClass_residueSignHom]
          congr 2; refine Prod.ext (by rw [residueSignHom_fst]; exact hq_res) (funext fun w ↦ ?_)
          simp only [residueSignHom_snd, modulusSignHom_apply, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, show (TauCeti.GlobalNumberFields.signHom (Units.mk0 v₀ hv) w.1)⁻¹ = TauCeti.GlobalNumberFields.signHom (Units.mk0 v₀ hv) w.1 from inv_eq_of_mul_eq_one_left (Int.units_mul_self _)]; rfl⟩
    have hbij : Function.Bijective toTarget := by
      refine ⟨fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq ↦ Subtype.ext ?_, fun ⟨⟨σ, 𝔞⟩, hcls⟩ ↦ ?_⟩
      · set w₁ := orbit_coprime_ideal_mem_primeTo hv₀ hcop hq₁.1 hq₁.2; set w₂ := orbit_coprime_ideal_mem_primeTo hv₀ hcop hq₂.1 hq₂.2
        have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (Quotient.out q₁) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (Quotient.out q₂) := by
          have ha_eq : w₁.choose = w₂.choose := congrArg (fun p : T ↦ p.1.2) heq
          have hmul := congrArg (· * I) (w₁.choose_spec.trans (ha_eq ▸ w₂.choose_spec.symm)); simp only [mul_assoc, inv_mul_cancel, mul_one] at hmul
          simpa [coe_toPrincipalIdeal] using congrArg (fun K : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦ (K : FractionalIdeal (𝓞 F)⁰ F)) hmul
        obtain ⟨ε, hε⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp hsp.symm; have hε_eq : ((ε : 𝓞 F) : F) * Quotient.out q₂ = Quotient.out q₁ := by simpa [Units.smul_def, Algebra.smul_def] using hε
        have hε_pos : ∀ w : {w : InfinitePlace F // w.IsReal}, 0 < realEmb w.1 ((ε : 𝓞 F) : F) := fun w ↦ by
          change 0 < InfinitePlace.embedding_of_isReal w.2 ((Units.map (algebraMap (𝓞 F) F).toMonoidHom ε : Fˣ) : F); rw [← signHom_apply_eq_one_iff (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) w]
          have hsw := congrFun (congrArg (fun p : T ↦ p.1.1) heq) w; dsimp only [toTarget] at hsw
          rw [show Units.mk0 (Quotient.out q₁) hq₁.1 = Units.map (algebraMap (𝓞 F) F).toMonoidHom ε * Units.mk0 (Quotient.out q₂) hq₂.1 from Units.ext hε_eq.symm, map_mul, Pi.mul_apply] at hsw
          exact mul_right_cancel (b := TauCeti.GlobalNumberFields.signHom (Units.mk0 (Quotient.out q₂) hq₂.1) w) (hsw.trans (one_mul _).symm)
        have hε_sub : (ε : 𝓞 F) - 1 ∈ 𝔪.1 := by
          have hdiff : ((ε : 𝓞 F) : F) * Quotient.out q₂ - Quotient.out q₂ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by rw [hε_eq, show Quotient.out q₁ - Quotient.out q₂ = (Quotient.out q₁ - v₀) - (Quotient.out q₂ - v₀) by ring]; exact Submodule.sub_mem _ hq₁.2 hq₂.2
          let w₂₀ : (Ideal (𝓞 F))⁰ := ⟨w₂.choose.1, mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp w₂.choose.2)).1)⟩
          have hle_m : FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F ((ε : 𝓞 F) - 1)) * (w₂.choose.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by
            have h1 := mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hdiff) (FractionalIdeal.zero_le (I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ))
            have h2 : (w₂.choose.1 : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (Quotient.out q₂) * ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [← FractionalIdeal.coe_mk0 F w₂₀, ← w₂.choose_spec, Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0]
            rw [show ((ε : 𝓞 F) : F) * Quotient.out q₂ - Quotient.out q₂ = algebraMap (𝓞 F) F ((ε : 𝓞 F) - 1) * Quotient.out q₂ by push_cast; ring, map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰), mul_assoc, ← h2] at h1
            exact h1.trans_eq (by rw [Units.val_mul, mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, FractionalIdeal.coe_mk0])
          rw [← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_le_coeIdeal] at hle_m
          have hcop_a : IsCoprime w₂.choose.1 𝔪.1 := Ideal.isCoprime_iff_sup_eq.mpr (by
            by_contra hnt; obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hnt
            exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp w₂.choose.2)).2 ⟨P, hP.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔪.2 (bot_unique (hb ▸ le_sup_right.trans hle))⟩ ((Modulus.mem_support_iff M _).mpr (Ideal.dvd_iff_le.mpr (le_sup_right.trans hle))) (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)))
          exact Ideal.dvd_iff_le.mp (hcop_a.symm.dvd_of_dvd_mul_right (Ideal.dvd_iff_le.mpr hle_m)) (Ideal.subset_span (Set.mem_singleton _))
        dsimp only; rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]; exact Quotient.sound ⟨⟨ε, unitsCongruenceSubgroup_mem_iff.mpr ⟨hε_sub, hε_pos⟩⟩, hε_eq⟩
      · obtain ⟨x, hx0, hxL, hxsgn, hx_princ⟩ := exists_orbit_rep_of_target hv₀ hv0_one hmem0 σ 𝔞 hcls
        let q : Q := ⟦x⟧; obtain ⟨ε, hε⟩ := Quotient.exact (Quotient.out_eq q); change ((ε.1 : 𝓞 F) : F) * x = Quotient.out q at hε
        have hq0 : Quotient.out q ≠ 0 := hε ▸ mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr ε.1.ne_zero) hx0
        have hxI : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by have hLle : (L : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F) := mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one; simpa using Submodule.add_mem _ (hLle hxL) hv₀
        have hqL : Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by
          have hdiff : Quotient.out q - x ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by rw [← hε, show ((ε.1 : 𝓞 F) : F) * x - x = algebraMap (𝓞 F) F ((ε.1 : 𝓞 F) - 1) * x by push_cast; ring, mul_comm, Units.val_mul, FractionalIdeal.coe_mk0]; exact FractionalIdeal.mul_mem_mul hxI ((FractionalIdeal.mem_coeIdeal _).mpr ⟨_, (unitsCongruenceSubgroup_mem_iff.mp ε.2).1, rfl⟩)
          simpa using Submodule.add_mem _ hdiff hxL
        refine ⟨⟨q, hq0, hqL⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
        · ext w; change (TauCeti.GlobalNumberFields.signHom (Units.mk0 (Quotient.out q) hq0) w : ℤ) = (σ w : ℤ)
          rw [show Units.mk0 (Quotient.out q) hq0 = Units.map (algebraMap (𝓞 F) F).toMonoidHom ε.1 * Units.mk0 x hx0 from Units.ext hε.symm, map_mul, Pi.mul_apply, (signHom_apply_eq_one_iff (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε.1) w).mpr ((unitsCongruenceSubgroup_mem_iff.mp ε.2).2 w), one_mul, congrFun hxsgn w]
        · set w := orbit_coprime_ideal_mem_primeTo hv₀ hcop hq0 hqL
          have hq_princ : toPrincipalIdeal (𝓞 F) F (Units.mk0 (Quotient.out q) hq0) * I⁻¹ = toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ := Units.ext <| by simp [coe_toPrincipalIdeal, FractionalIdeal.spanSingleton_eq_spanSingleton.mpr ⟨ε.1, by simpa [Units.smul_def, Algebra.smul_def] using hε⟩]
          have hval := congrArg (fun K : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦ (K : FractionalIdeal (𝓞 F)⁰ F)) (w.choose_spec.symm.trans (hq_princ.trans hx_princ)); rw [FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_inj] at hval; exact Subtype.ext hval
    let e := Equiv.ofBijective toTarget hbij
    have hterm_eq : ∀ q : S, (∏ w : InfinitePlace F, (realEmb w (Quotient.out q.1) : ℂ) ^ (-k) * ((|realEmb w (Quotient.out q.1)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) =
        ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-z)) * (signProd (e q).1.1 ^ k * (Ideal.absNorm (e q).1.2.1 : ℂ) ^ (-z)) := fun q ↦ by
      let σ := (e q).1.1; let 𝔞 := (e q).1.2
      have hterm_w : ∀ w : InfinitePlace F, (realEmb w (Quotient.out q.1) : ℂ) ^ (-k) * ((|realEmb w (Quotient.out q.1)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) = ((σ ⟨w, NumberField.IsTotallyReal.isReal w⟩ : ℤ) : ℂ) ^ k * ((|realEmb w (Quotient.out q.1)| : ℝ) : ℂ) ^ (-z) := fun w ↦ by
        have hr0 : realEmb w (Quotient.out q.1) ≠ 0 := (map_ne_zero (realEmb w)).mpr q.2.1; have ha_ne : ((|realEmb w (Quotient.out q.1)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr hr0).ne'
        have hsq : ((|realEmb w (Quotient.out q.1)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) = ((|realEmb w (Quotient.out q.1)| : ℝ) : ℂ) ^ (-(2 * s)) := by rw [pow_two, Complex.ofReal_mul, Complex.ofReal_mul_cpow (abs_nonneg _), ← Complex.cpow_add _ _ ha_ne]; congr 1; ring
        have hsign_k : (realEmb w (Quotient.out q.1) : ℂ) ^ (-k) = ((σ ⟨w, NumberField.IsTotallyReal.isReal w⟩ : ℤ) : ℂ) ^ k * ((|realEmb w (Quotient.out q.1)| : ℝ) : ℂ) ^ (-(k : ℂ)) := by
          rcases lt_or_gt_of_ne hr0 with hlt | hgt
          · have hs1 : σ ⟨w, NumberField.IsTotallyReal.isReal w⟩ = -1 := (signHom_apply_eq_neg_one_iff (Units.mk0 (Quotient.out q.1) q.2.1) ⟨w, NumberField.IsTotallyReal.isReal w⟩).mpr hlt
            have hnegk : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
            rw [hs1, show (realEmb w (Quotient.out q.1) : ℂ) = (-1 : ℂ) * ((|realEmb w (Quotient.out q.1)| : ℝ) : ℂ) by rw [abs_of_neg hlt]; push_cast; ring, mul_zpow, hnegk, ← Complex.cpow_intCast ((|realEmb w (Quotient.out q.1)| : ℝ) : ℂ) (-k), Int.cast_neg]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
          · have hs1 : σ ⟨w, NumberField.IsTotallyReal.isReal w⟩ = 1 := (signHom_apply_eq_one_iff (Units.mk0 (Quotient.out q.1) q.2.1) ⟨w, NumberField.IsTotallyReal.isReal w⟩).mpr hgt
            rw [hs1, Units.val_one, Int.cast_one, one_zpow, one_mul, abs_of_pos hgt, ← Complex.cpow_intCast, Int.cast_neg]
        rw [hsign_k, hsq, mul_assoc, ← Complex.cpow_add _ _ ha_ne]; congr 2; ring
      simp_rw [hterm_w, Finset.prod_mul_distrib, prod_ofReal_cpow Finset.univ _ (fun _ _ ↦ abs_nonneg _), prod_abs_realEmb]
      have hsp_prod : ∏ w : InfinitePlace F, ((σ ⟨w, NumberField.IsTotallyReal.isReal w⟩ : ℤ) : ℂ) ^ k = signProd σ ^ k := by
        let pHom : ℂ →* ℂ := { toFun := (· ^ k), map_one' := one_zpow _, map_mul' := fun a b ↦ mul_zpow a b k }; change ∏ w, pHom _ = pHom (signProd σ); rw [← map_prod pHom _ Finset.univ]; exact congrArg pHom (Fintype.prod_equiv (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal).symm _ _ fun _ ↦ rfl)
      have hnorm_eq : (Ideal.absNorm 𝔞.1 : ℝ) * ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) = (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (Quotient.out q.1)) : ℚ) := by
        have hval := congrArg (fun K : (FractionalIdeal (𝓞 F)⁰ F)ˣ ↦ FractionalIdeal.absNorm (K : FractionalIdeal (𝓞 F)⁰ F)) (congrArg (· * I) (orbit_coprime_ideal_mem_primeTo hv₀ hcop q.2.1 q.2.2).choose_spec)
        simp only [mul_assoc, inv_mul_cancel, mul_one, Units.val_mul, FractionalIdeal.coe_mk0, map_mul, FractionalIdeal.coeIdeal_absNorm, coe_toPrincipalIdeal, Units.val_mk0] at hval; exact_mod_cast hval.symm
      have hnorm_x : |(Algebra.norm ℚ (Quotient.out q.1) : ℝ)| = ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (Quotient.out q.1)) : ℚ) : ℝ) := by exact_mod_cast (absNorm_spanSingleton_eq (Quotient.out q.1)).symm
      rw [hsp_prod, hnorm_x, ← hnorm_eq, Complex.ofReal_mul, Complex.ofReal_mul_cpow (Nat.cast_nonneg _)]; simp only [Complex.ofReal_natCast]; ring
    have hS_eq : orbitZetaSum k U L v₀ s = ((((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) : ℂ) ^ (-z)) * ∑' p : T, signProd p.1.1 ^ k * (Ideal.absNorm p.1.2.1 : ℂ) ^ (-z) := by
      have hind : orbitZetaSum k U L v₀ s = ∑' q : Q, S.indicator (fun q ↦ ∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) * ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) q := tsum_congr fun q ↦ by change (if q ∈ S then _ else 0) = S.indicator _ q; rw [Set.indicator_apply]
      rw [hind, ← tsum_subtype S, tsum_congr hterm_eq, tsum_mul_left, e.tsum_eq (fun p : T ↦ signProd p.1.1 ^ k * (Ideal.absNorm p.1.2.1 : ℂ) ^ (-z))]
    have hsum_ideal : ∀ (χ : NarrowRayClassGroup 𝔪 →* ℂˣ), Summable fun 𝔞 : integralIdealsPrimeTo M ↦ (χ (idealClass M 𝔞) : ℂ) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-z) := fun χ ↦
      Summable.of_norm <| (GroundTheory.Global.summable_absNorm_rpow_inv hz).comp_injective (fun a b h ↦ Subtype.ext h) |>.congr fun 𝔞 ↦ by rw [Function.comp_apply, norm_mul, char_norm_eq_one, one_mul, Complex.cpow_neg, norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.2)).1))]
    have hT_eq : (∑' p : T, signProd p.1.1 ^ k * (Ideal.absNorm p.1.2.1 : ℂ) ^ (-z)) = ∑ᶠ χ : NarrowRayClassGroup 𝔪 →* ℂˣ, coeff χ * eulerDepletedL χ z := by
      have hcard_ne : (Nat.card (NarrowRayClassGroup 𝔪) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Finite.card_pos.ne'
      have hσ_sum : ∀ σ : SignVec, (∑' 𝔞 : integralIdealsPrimeTo M, if idealClass M 𝔞 = c_target σ then (Ideal.absNorm 𝔞.1 : ℂ) ^ (-z) else 0) = ∑ χ : NarrowRayClassGroup 𝔪 →* ℂˣ, ((Nat.card (NarrowRayClassGroup 𝔪) : ℂ)⁻¹ * (((χ (c_target σ))⁻¹ : ℂˣ) : ℂ)) * eulerDepletedL χ z := fun σ ↦ by
        have hcongr : (fun 𝔞 : integralIdealsPrimeTo M ↦ if idealClass M 𝔞 = c_target σ then (Ideal.absNorm 𝔞.1 : ℂ) ^ (-z) else 0) = fun 𝔞 : integralIdealsPrimeTo M ↦ ∑ χ : NarrowRayClassGroup 𝔪 →* ℂˣ, ((Nat.card (NarrowRayClassGroup 𝔪) : ℂ)⁻¹ * (((χ (c_target σ))⁻¹ : ℂˣ) : ℂ)) * ((χ (idealClass M 𝔞) : ℂ) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-z)) := funext fun 𝔞 ↦ by
          simp_rw [show ∀ χ : NarrowRayClassGroup 𝔪 →* ℂˣ, ((Nat.card (NarrowRayClassGroup 𝔪) : ℂ)⁻¹ * (((χ (c_target σ))⁻¹ : ℂˣ) : ℂ)) * ((χ (idealClass M 𝔞) : ℂ) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-z)) = ((Nat.card (NarrowRayClassGroup 𝔪) : ℂ)⁻¹ * ((((χ (c_target σ))⁻¹ : ℂˣ) : ℂ) * (χ (idealClass M 𝔞) : ℂ))) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-z) from fun _ ↦ by ring, ← Finset.sum_mul, ← Finset.mul_sum, sum_inv_mul_char_eq_ite]; split_ifs <;> simp [hcard_ne]
        rw [hcongr, Summable.tsum_finsetSum (fun χ _ ↦ (hsum_ideal χ).mul_left _)]; refine Finset.sum_congr rfl fun χ _ ↦ ?_; rw [tsum_mul_left, eulerDepletedL_eq_tsum_idealPrimeTo χ hz]
      let G₀ : SignVec × integralIdealsPrimeTo M → ℂ := fun p ↦ if idealClass M p.2 = c_target p.1 then signProd p.1 ^ k * (Ideal.absNorm p.2.1 : ℂ) ^ (-z) else 0
      have hsig_norm : ∀ σ : SignVec, Summable fun 𝔞 : integralIdealsPrimeTo M ↦ ‖G₀ (σ, 𝔞)‖ := fun σ ↦ (hsum_ideal 1).norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun 𝔞 ↦ by
        dsimp only [G₀]; split_ifs
        · have hsp1 : ‖signProd σ ^ k‖ = 1 := by rw [norm_zpow, show ‖signProd σ‖ = 1 from by dsimp only [signProd]; rw [norm_prod]; exact Finset.prod_eq_one fun w _ ↦ by rcases Int.units_eq_one_or (σ w) with h | h <;> simp [h], one_zpow]
          rw [norm_mul, hsp1, one_mul]; simp
        · simp
      have hS1 : Summable G₀ := Summable.of_norm <| (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨hsig_norm, (hasSum_fintype _).summable⟩
      have hG_sub : (∑' p : T, signProd p.1.1 ^ k * (Ideal.absNorm p.1.2.1 : ℂ) ^ (-z)) = ∑' p : SignVec × integralIdealsPrimeTo M, G₀ p := (tsum_subtype T (fun p ↦ signProd p.1 ^ k * (Ideal.absNorm p.2.1 : ℂ) ^ (-z))).trans <| tsum_congr fun p ↦ by change T.indicator _ p = G₀ p; rw [Set.indicator_apply]; dsimp only [G₀]; rfl
      have hprod_sum : (∑' p : T, signProd p.1.1 ^ k * (Ideal.absNorm p.1.2.1 : ℂ) ^ (-z)) = ∑ σ : SignVec, signProd σ ^ k * ∑' 𝔞 : integralIdealsPrimeTo M, if idealClass M 𝔞 = c_target σ then (Ideal.absNorm 𝔞.1 : ℂ) ^ (-z) else 0 := by
        rw [hG_sub, ← (Equiv.sigmaEquivProd SignVec (integralIdealsPrimeTo M)).tsum_eq G₀, show (∑' c : (_ : SignVec) × integralIdealsPrimeTo M, G₀ (Equiv.sigmaEquivProd SignVec (integralIdealsPrimeTo M) c)) = ∑' c : (_ : SignVec) × integralIdealsPrimeTo M, (G₀ ∘ Equiv.sigmaEquivProd SignVec (integralIdealsPrimeTo M)) c from rfl,
          (hS1.comp_injective (Equiv.sigmaEquivProd _ _).injective).tsum_sigma' (fun σ ↦ hS1.comp_injective (Prod.mk_right_injective σ)), tsum_fintype]
        exact Finset.sum_congr rfl fun σ _ ↦ (tsum_congr fun 𝔞 ↦ by change G₀ (σ, 𝔞) = _; dsimp only [G₀]; split_ifs <;> simp).trans (tsum_mul_left (a := signProd σ ^ k))
      rw [hprod_sum]; simp_rw [hσ_sum, Finset.mul_sum]; rw [Finset.sum_comm, finsum_eq_sum_of_fintype]; refine Finset.sum_congr rfl fun χ _ ↦ ?_; simp_rw [← mul_assoc]; rw [← Finset.sum_mul]; congr 1; simp only [coeff, div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
    exact hS_eq.trans (congrArg _ hT_eq)

end Lib.HilbertModularForms