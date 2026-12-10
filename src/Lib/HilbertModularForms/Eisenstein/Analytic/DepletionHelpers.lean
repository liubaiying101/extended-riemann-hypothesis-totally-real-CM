module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Mathlib.Tactic.TypeStar

/-!
# Combinatorial and character helpers for Eisenstein depletion identities

Proves `sum_powerset_neg_one_pow`, `prodIdeal_dvd_iff`, `conductor_rayCharPrimFin`,
`charSign_rayCharPrimFin`, `narrowRayModulus_dvd_finiteConductor0`, `rayCharPrimFin_comp_classMap`,
`qExp_coeff_linearComb`, `idealDiv` identities, `eisSum_swap`, and `sum_powerset_eisSum_left`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

theorem sum_powerset_neg_one_pow {ι : Type*} [DecidableEq ι] (U : Finset ι) :
    ∑ T ∈ U.powerset, (-1 : ℂ) ^ T.card = if U = ∅ then 1 else 0 := by
  have h := (Finset.prod_one_add (s := U) (f := fun _ ↦ (-1 : ℂ))).symm
  simp only [Finset.prod_const, add_neg_cancel] at h
  rw [h]; split_ifs with hU
  · simp [hU]
  · exact zero_pow (Finset.card_ne_zero.mpr (Finset.ne_empty_iff_nonempty.mp hU))

theorem prodIdeal_dvd_iff {T : Finset (HeightOneSpectrum (𝓞 F))} {𝔞 : Ideal (𝓞 F)} :
    (prodIdeal T).1 ∣ 𝔞 ↔ ∀ v ∈ T, v.asIdeal ∣ 𝔞 := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert v s hv ih =>
    have hcop : IsCoprime v.asIdeal (prodIdeal s).1 := Ideal.isCoprime_iff_sup_eq.mpr <| by
      by_contra hnt
      exact hv (prime_dvd_prodIdeal_iff.mp (Ideal.dvd_iff_le.mpr
        (le_sup_right.trans (v.isMaximal.eq_of_le hnt le_sup_left).symm.le)))
    rw [prodIdeal_insert hv, Submonoid.coe_mul, primeIdeal0_val]
    exact ⟨fun h w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hws
        · exact (dvd_mul_right _ _).trans h
        · exact ih.mp ((dvd_mul_left _ _).trans h) w hws,
      fun h ↦ hcop.mul_dvd (h v (Finset.mem_insert_self v s))
        (ih.mpr fun w hw ↦ h w (Finset.mem_insert_of_mem hw))⟩

theorem conductor_rayCharPrimFin {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    RayClassCharacter.conductor (rayCharPrimFin χ) = RayClassCharacter.conductor χ := by
  rw [rayCharPrimFin, show (RayClassCharacter.primitiveCharacter χ).induced _ =
    RayClassCharacter.induced _ (RayClassCharacter.primitiveCharacter χ) from rfl,
    RayClassCharacter.conductor_induced]
  conv_rhs => rw [← RayClassCharacter.induced_primitiveCharacter χ, RayClassCharacter.conductor_induced]

theorem charSign_rayCharPrimFin {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) :
    charSign (rayCharPrimFin χ) w = charSign χ w := by
  simp only [charSign, rayCharPrimFin, HeckeCharacter.ofRayClassCharacter_induced]
  conv_rhs => rw [← RayClassCharacter.induced_primitiveCharacter χ, HeckeCharacter.ofRayClassCharacter_induced]

theorem narrowRayModulus_dvd_finiteConductor0 {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    narrowRayModulus (finiteConductor0 χ) ∣ narrowRayModulus 𝔫 :=
  Modulus.dvd_iff.mpr ⟨(Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ)).1, Finset.Subset.rfl⟩

theorem rayCharPrimFin_comp_classMap {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    (rayCharPrimFin χ).comp (classMap (narrowRayModulus_dvd_finiteConductor0 χ)) = χ := by
  ext x
  have h := congrArg (fun f : NarrowRayClassGroup 𝔫 →* ℂˣ ↦
    f (idealClass (narrowRayModulus 𝔫) x)) (RayClassCharacter.induced_primitiveCharacter χ)
  simp only [RayClassCharacter.onIdeals_apply, MonoidHom.comp_apply, rayCharPrimFin,
    classMap_idealClass, RayClassCharacter.induced_apply] at h ⊢
  rw [← h]
  exact congrArg (fun y ↦ ((RayClassCharacter.primitiveCharacter χ) (idealClass _ y) : ℂ))
    (Subtype.ext (by simp only [coe_integralIdealsPrimeToInclusion]))

open Classical in
theorem qExp_coeff_linearComb [NumberField.IsTotallyReal F] {P : PolarizationData F} {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {ι : Type*} (s : Finset ι) (c : ι → ℂ) (d : ι → (Ideal (𝓞 F))⁰)
    {E : AdelicFn F} (hE : E ∈ ModularForms k (K1 𝔫)) (𝔪 : (Ideal (𝓞 F))⁰) :
    (qExp P k (∑ i ∈ s, c i • levelRaise k (d i) E)).coeff 𝔪 =
      ∑ i ∈ s, if (d i).1 ∣ 𝔪.1 then c i * (qExp P k E).coeff (idealDiv 𝔪 (d i)) else 0 := by
  let g : ι → holomorphicSubmodule (F := F) := fun i ↦
    ⟨levelRaise k (d i) E, ModularForms_le_holomorphic k _ (levelRaise_mem hE)⟩
  rw [show (∑ i ∈ s, c i • levelRaise k (d i) E) = (∑ i ∈ s, c i • g i).1 by simp [g]]
  change (qExpLinear P k (∑ i ∈ s, c i • g i)).coeff 𝔪 = _
  simp only [map_sum, map_smul, QExpansion.coeff, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ * (qExp P k (levelRaise k (d i) E)).coeff 𝔪 = _
  rw [qExp_levelRaise P hE]; simp only [levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]
  split_ifs <;> simp

theorem idealDiv_idealDiv_comm {𝔪 t 𝔯 : (Ideal (𝓞 F))⁰} (h : (t * 𝔯).1 ∣ 𝔪.1) :
    idealDiv (idealDiv 𝔪 t) 𝔯 = idealDiv (idealDiv 𝔪 𝔯) t := by
  refine Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero (t * 𝔯).2) ?_)
  have ht : t.1 ∣ 𝔪.1 := (dvd_mul_right t.1 𝔯.1).trans h
  have hr : 𝔯.1 ∣ 𝔪.1 := (dvd_mul_left 𝔯.1 t.1).trans h
  have htr : 𝔯.1 ∣ (idealDiv 𝔪 t).1 := by
    rw [← mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero t.2)]
    simp_rw [← Submonoid.coe_mul]
    rw [← congrArg Subtype.val (idealDiv_spec ht)]; exact h
  have hrt : t.1 ∣ (idealDiv 𝔪 𝔯).1 := by
    rw [← mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero 𝔯.2), mul_comm 𝔯.1 t.1]
    simp_rw [← Submonoid.coe_mul]
    rw [← congrArg Subtype.val (idealDiv_spec hr)]; exact h
  calc (t * 𝔯).1 * (idealDiv (idealDiv 𝔪 t) 𝔯).1
      = t.1 * (𝔯.1 * (idealDiv (idealDiv 𝔪 t) 𝔯).1) := by rw [Submonoid.coe_mul]; ring
    _ = t.1 * (idealDiv 𝔪 t).1 := by rw [← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec htr)]
    _ = 𝔪.1 := congrArg Subtype.val (idealDiv_spec ht).symm
    _ = 𝔯.1 * (idealDiv 𝔪 𝔯).1 := congrArg Subtype.val (idealDiv_spec hr)
    _ = 𝔯.1 * (t.1 * (idealDiv (idealDiv 𝔪 𝔯) t).1) := by
        conv_rhs => rw [← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec hrt)]
    _ = (t * 𝔯).1 * (idealDiv (idealDiv 𝔪 𝔯) t).1 := by rw [Submonoid.coe_mul]; ring

theorem dvd_idealDiv_iff {𝔪 t 𝔯 : (Ideal (𝓞 F))⁰} (h : 𝔯.1 ∣ 𝔪.1) :
    t.1 ∣ (idealDiv 𝔪 𝔯).1 ↔ (t * 𝔯).1 ∣ 𝔪.1 := by
  rw [← mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero 𝔯.2), mul_comm 𝔯.1 t.1,
    ← Submonoid.coe_mul, ← Submonoid.coe_mul, ← congrArg Subtype.val (idealDiv_spec h)]

theorem idealDiv_invol {𝔪 𝔯 : (Ideal (𝓞 F))⁰} (h : 𝔯.1 ∣ 𝔪.1) :
    idealDiv 𝔪 (idealDiv 𝔪 𝔯) = 𝔯 :=
  Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero (idealDiv 𝔪 𝔯).2) <| by
    have h' : (idealDiv 𝔪 𝔯).1 ∣ 𝔪.1 :=
      ⟨𝔯.1, by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec h)⟩
    calc (idealDiv 𝔪 𝔯).1 * (idealDiv 𝔪 (idealDiv 𝔪 𝔯)).1 = 𝔪.1 :=
          congrArg Subtype.val (idealDiv_spec h').symm
      _ = (idealDiv 𝔪 𝔯).1 * 𝔯.1 := by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec h))

theorem eisSum_swap (k : ℤ) (f₁ f₂ : Ideal (𝓞 F) → ℂ) (𝔪 : (Ideal (𝓞 F))⁰) :
    eisSum k f₁ f₂ 𝔪 =
      eisSum 1 (fun 𝔞 ↦ f₂ 𝔞 * (Ideal.absNorm 𝔞 : ℂ) ^ (k - 1).toNat) f₁ 𝔪 := by
  classical
  simp only [eisSum, sub_self, Int.toNat_zero, pow_zero, mul_one]
  refine Finset.sum_bij (fun 𝔯 _ ↦ idealDiv 𝔪 𝔯)
    (fun 𝔯 h𝔯 ↦ mem_idealDivisors_iff.mpr
      ⟨𝔯.1, by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec (mem_idealDivisors_iff.mp h𝔯))⟩)
    (fun a ha b hb h ↦ by
      rw [← idealDiv_invol (mem_idealDivisors_iff.mp ha),
        ← idealDiv_invol (mem_idealDivisors_iff.mp hb), h])
    (fun b hb ↦ ⟨idealDiv 𝔪 b, mem_idealDivisors_iff.mpr
        ⟨b.1, by rw [mul_comm]; exact congrArg Subtype.val (idealDiv_spec (mem_idealDivisors_iff.mp hb))⟩,
      idealDiv_invol (mem_idealDivisors_iff.mp hb)⟩)
    (fun 𝔯 h𝔯 ↦ by rw [idealDiv_invol (mem_idealDivisors_iff.mp h𝔯)]; ring)

open Classical in
theorem sum_powerset_eisSum_left (k : ℤ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (f₁ f₂ : Ideal (𝓞 F) → ℂ) (hf₁ : ∀ a b, f₁ (a * b) = f₁ a * f₁ b) (𝔪 : (Ideal (𝓞 F))⁰) :
    (∑ T ∈ S.powerset, if (prodIdeal T).1 ∣ 𝔪.1 then
      (-1 : ℂ) ^ T.card * f₁ (prodIdeal T).1 * eisSum k f₁ f₂ (idealDiv 𝔪 (prodIdeal T)) else 0) =
      eisSum k (charDeplete S f₁) f₂ 𝔪 := by
  have hrw : ∀ T ∈ S.powerset,
      (if (prodIdeal T).1 ∣ 𝔪.1 then (-1 : ℂ) ^ T.card * f₁ (prodIdeal T).1 *
        eisSum k f₁ f₂ (idealDiv 𝔪 (prodIdeal T)) else 0) =
      ∑ 𝔯 ∈ idealDivisors 𝔪,
        if (prodIdeal T).1 ∣ (idealDiv 𝔪 𝔯).1 then
          (-1 : ℂ) ^ T.card * f₁ (idealDiv 𝔪 𝔯).1 * f₂ 𝔯.1 *
            (Ideal.absNorm 𝔯.1 : ℂ) ^ (k - 1).toNat else 0 := fun T _ ↦ by
    by_cases htm : (prodIdeal T).1 ∣ 𝔪.1
    · simp only [htm, ↓reduceIte, eisSum, Finset.mul_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun 𝔯 _ ↦ 𝔯) (fun 𝔯 h𝔯 ↦ Finset.mem_filter.mpr ?_)
        (fun _ _ _ _ h ↦ h) (fun 𝔯 h𝔯 ↦ ?_) (fun 𝔯 h𝔯 ↦ ?_)
      · have htrm : (prodIdeal T * 𝔯).1 ∣ 𝔪.1 := by
          rw [Submonoid.coe_mul, congrArg Subtype.val (idealDiv_spec htm)]
          exact mul_dvd_mul_left _ (mem_idealDivisors_iff.mp h𝔯)
        have hr : 𝔯.1 ∣ 𝔪.1 := (dvd_mul_left 𝔯.1 _).trans htrm
        exact ⟨mem_idealDivisors_iff.mpr hr, (dvd_idealDiv_iff hr).mpr htrm⟩
      · obtain ⟨hr, htr⟩ := Finset.mem_filter.mp h𝔯
        have htrm := (dvd_idealDiv_iff (mem_idealDivisors_iff.mp hr)).mp htr
        rw [Submonoid.coe_mul, congrArg Subtype.val (idealDiv_spec htm), Submonoid.coe_mul,
          mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero (prodIdeal T).2)] at htrm
        exact ⟨𝔯, mem_idealDivisors_iff.mpr htrm, rfl⟩
      · have htrm : (prodIdeal T * 𝔯).1 ∣ 𝔪.1 := by
          rw [Submonoid.coe_mul, congrArg Subtype.val (idealDiv_spec htm)]
          exact mul_dvd_mul_left _ (mem_idealDivisors_iff.mp h𝔯)
        have htr := (dvd_idealDiv_iff ((dvd_mul_left 𝔯.1 _).trans htrm)).mpr htrm
        rw [idealDiv_idealDiv_comm htrm]
        conv_rhs => rw [congrArg Subtype.val (idealDiv_spec htr), Submonoid.coe_mul, hf₁]
        ring
    · simp only [htm, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun 𝔯 h𝔯 ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ absurd (htm ((dvd_mul_right _ 𝔯.1).trans
        ((dvd_idealDiv_iff (mem_idealDivisors_iff.mp h𝔯)).mp h))) id
  calc (∑ T ∈ S.powerset, _) = ∑ T ∈ S.powerset, ∑ 𝔯 ∈ idealDivisors 𝔪, _ := Finset.sum_congr rfl hrw
    _ = ∑ 𝔯 ∈ idealDivisors 𝔪, ∑ T ∈ S.powerset, _ := Finset.sum_comm
    _ = eisSum k (charDeplete S f₁) f₂ 𝔪 := by
      refine Finset.sum_congr rfl fun 𝔯 _ ↦ ?_
      have hfilt : S.powerset.filter (fun T ↦ (prodIdeal T).1 ∣ (idealDiv 𝔪 𝔯).1) =
          (S.filter (fun v ↦ v.asIdeal ∣ (idealDiv 𝔪 𝔯).1)).powerset := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, prodIdeal_dvd_iff]
        exact ⟨fun ⟨h1, h2⟩ v hv ↦ ⟨h1 hv, h2 v hv⟩,
          fun h ↦ ⟨fun v hv ↦ (h hv).1, fun v hv ↦ (h hv).2⟩⟩
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        sum_powerset_neg_one_pow]
      by_cases hdiv : ∀ v ∈ S, ¬ v.asIdeal ∣ (idealDiv 𝔪 𝔯).1
      · rw [Finset.filter_eq_empty_iff.mpr hdiv]
        simp only [↓reduceIte, one_mul, charDeplete]
        split_ifs with h'
        · rfl
        · exact absurd hdiv h'
      · have hNE : S.filter (fun v ↦ v.asIdeal ∣ (idealDiv 𝔪 𝔯).1) ≠ ∅ := by
          push Not at hdiv; obtain ⟨v, hv, hva⟩ := hdiv
          exact Finset.ne_empty_of_mem (Finset.mem_filter.mpr ⟨hv, hva⟩)
        simp only [hNE, ↓reduceIte, zero_mul, charDeplete]
        split_ifs with h'
        · exact absurd h' hdiv
        · simp

end Lib.HilbertModularForms
