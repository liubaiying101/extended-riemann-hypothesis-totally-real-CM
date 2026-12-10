module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
import Lib.Adelic.Adeles.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Fractional-ideal norm, `fracQuot` cardinality, and primitive character-witness helpers

Proves `absNorm_spanSingleton_eq`, `absNorm_periodIdeal`, `card_fracQuot_mul`, and
`exists_totallyPositive_sub_one_mem_and_char_ne_one` (shared across `HeckeEisFourierEval`,
`CuspT0EvalEqOne`, `HeckeEisConstDecomp`, and `HeckeEisDiamond`).
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

theorem absNorm_spanSingleton_eq (x : F) :
    (FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ x) : ℚ) =
      |Algebra.norm ℚ x| := by
  by_cases hx : x = 0
  · subst hx; simp
  obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b) =
      ((Ideal.span {a} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) *
        ((Ideal.span {(b : 𝓞 F)} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    rw [div_eq_mul_inv, map_mul, map_inv₀, ← FractionalIdeal.coeIdeal_span_singleton,
      ← FractionalIdeal.coeIdeal_span_singleton]
  have hbne : (algebraMap (𝓞 F) F (b : 𝓞 F)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (nonZeroDivisors.ne_zero hb0)
  have hinv : Algebra.norm ℚ ((algebraMap (𝓞 F) F (b : 𝓞 F))⁻¹) =
      (Algebra.norm ℚ (algebraMap (𝓞 F) F (b : 𝓞 F)))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ hbne, map_one])
  rw [hsp, map_mul, map_inv₀, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm,
    Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton, div_eq_mul_inv, map_mul,
    hinv, abs_mul, abs_inv, ← Algebra.coe_norm_int (K := F) a,
    ← Algebra.coe_norm_int (K := F) (b : 𝓞 F)]
  simp

theorem absNorm_periodIdeal (P : PolarizationData F) (cl : NarrowClassGroup F) :
    (FractionalIdeal.absNorm (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) =
      (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
        (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ)⁻¹ := by
  have hd1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) =
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    rw [← inv_inv (FractionalIdeal.dual ℤ ℚ 1), ← coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F)]
  rw [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, hd1, map_mul,
    map_inv₀, map_inv₀, FractionalIdeal.coeIdeal_absNorm]

theorem card_fracQuot_mul (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔞 : (Ideal (𝓞 F))⁰) :
    Nat.card (fracQuot I (I * FractionalIdeal.mk0 F 𝔞)) = Ideal.absNorm 𝔞.1 := by
  classical
  obtain ⟨d, hd0, hdmem⟩ := I.val.2
  have hdne : (d : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd0
  have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) * (I : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    FractionalIdeal.mul_le.mpr fun a ha b hb ↦ by
      rw [FractionalIdeal.mem_spanSingleton] at ha
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨y, hy⟩ := hdmem b hb
      rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def d b, ← hy, ← map_mul]
      exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨r * y, rfl⟩
  obtain ⟨M, hM⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hM0 : M ≠ ⊥ := fun hbot ↦ by
    have h0 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) * (I : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
      rw [← hM, hbot, FractionalIdeal.coeIdeal_bot]
    exact (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hdne) (Units.ne_zero I)) h0
  have hMa0 : M * 𝔞.1 ≠ ⊥ := mul_ne_zero hM0 (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔞.2)
  let Q : AddSubgroup (𝓞 F) := M.toAddSubgroup
  let N : AddSubgroup (𝓞 F) := (M * 𝔞.1).toAddSubgroup
  have hNQ : N ≤ Q := fun _ hx ↦ Ideal.mul_le_left hx
  let f_val : ↥(I : Submodule (𝓞 F) F) → 𝓞 F := fun x ↦ Classical.choose (hdmem x.1 x.2)
  have hf_val_spec : ∀ x : (I : Submodule (𝓞 F) F), algebraMap (𝓞 F) F (f_val x) = (d : F) * x.1 :=
    fun x ↦ (Classical.choose_spec (hdmem x.1 x.2)).trans (Algebra.smul_def _ _)
  have hf_mem : ∀ x : (I : Submodule (𝓞 F) F), f_val x ∈ M := fun x ↦ by
    have hx : algebraMap (𝓞 F) F (f_val x) ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hf_val_spec x, hM]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) x.2
    obtain ⟨y, hy, hy'⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx
    exact IsFractionRing.injective (𝓞 F) F hy' ▸ hy
  let f : (I : Submodule (𝓞 F) F) →+ Q :=
    { toFun := fun x ↦ ⟨f_val x, hf_mem x⟩
      map_zero' := Subtype.ext (IsFractionRing.injective (𝓞 F) F (by
        change algebraMap (𝓞 F) F (f_val 0) = algebraMap (𝓞 F) F 0
        rw [hf_val_spec, ZeroMemClass.coe_zero, mul_zero, map_zero]))
      map_add' := fun x y ↦ Subtype.ext (IsFractionRing.injective (𝓞 F) F (by
        change algebraMap (𝓞 F) F (f_val (x + y)) = algebraMap (𝓞 F) F (f_val x + f_val y)
        rw [map_add, hf_val_spec, hf_val_spec, hf_val_spec, Submodule.coe_add]; ring)) }
  have hf_spec : ∀ x : (I : Submodule (𝓞 F) F), algebraMap (𝓞 F) F (f x).1 = (d : F) * x.1 :=
    hf_val_spec
  have hker : ∀ x : (I : Submodule (𝓞 F) F),
      (f x).1 ∈ M * 𝔞.1 ↔ x.1 ∈ ((I * FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    intro x
    have hiff : algebraMap (𝓞 F) F (f x).1 ∈ ((M * 𝔞.1 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ↔
        (f x).1 ∈ M * 𝔞.1 := by
      rw [FractionalIdeal.mem_coeIdeal]
      exact ⟨fun ⟨r, hr, hr'⟩ ↦ IsFractionRing.injective (𝓞 F) F hr' ▸ hr, fun hr ↦ ⟨_, hr, rfl⟩⟩
    rw [← hiff, hf_spec, FractionalIdeal.coeIdeal_mul, hM, Units.val_mul, FractionalIdeal.coe_mk0, mul_assoc]
    refine ⟨fun hx ↦ ?_, fun hx ↦ FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hx⟩
    have hinv := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (d : F)⁻¹) hx
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdne, map_one, one_mul, inv_mul_cancel_left₀ hdne] at hinv
    exact hinv
  let L_sub : AddSubgroup (I : Submodule (𝓞 F) F) :=
    (((I * FractionalIdeal.mk0 F 𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F).comap ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).subtype |>.toAddSubgroup
  let e : (↥(I : Submodule (𝓞 F) F) ⧸ L_sub) ≃+ Q ⧸ N.addSubgroupOf Q :=
    AddEquiv.ofBijective
      (QuotientAddGroup.map L_sub (N.addSubgroupOf Q) f
        (fun x hx ↦ AddSubgroup.mem_comap.mpr (show (f x).1 ∈ M * 𝔞.1 from (hker x).mpr hx)))
      ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      rw [QuotientAddGroup.map_mk, QuotientAddGroup.map_mk, QuotientAddGroup.eq] at hq
      rw [QuotientAddGroup.eq]
      have hq' : (f (-x₁ + x₂)).1 ∈ M * 𝔞.1 := by
        rw [map_add, map_neg]; exact hq
      exact (hker (-x₁ + x₂)).mp hq',
    fun q ↦ by
      obtain ⟨⟨m, hm⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
      have hmF : algebraMap (𝓞 F) F m ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) * (I : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [← hM, FractionalIdeal.mem_coeIdeal]; exact ⟨m, hm, rfl⟩
      have hx_mem : (d : F)⁻¹ * algebraMap (𝓞 F) F m ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
        have h1 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (d : F)⁻¹) hmF
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hdne, map_one, one_mul] at h1
      let x : (I : Submodule (𝓞 F) F) := ⟨(d : F)⁻¹ * algebraMap (𝓞 F) F m, hx_mem⟩
      refine ⟨QuotientAddGroup.mk x, ?_⟩
      rw [QuotientAddGroup.map_mk, QuotientAddGroup.eq]
      have hdiff : -(f x).1 + m = 0 := IsFractionRing.injective (𝓞 F) F (by
        simp only [map_add, map_neg, map_zero, hf_spec, x, mul_inv_cancel_left₀ hdne]; ring)
      change -(f x).1 + m ∈ M * 𝔞.1; rw [hdiff]; exact Ideal.zero_mem _⟩
  have hcard1 : Nat.card (𝓞 F ⧸ N) = Ideal.absNorm (M * 𝔞.1) := by
    rw [Ideal.absNorm_of_ne_bot hMa0, Submodule.cardQuot_apply]; rfl
  have hcard2 : Nat.card (𝓞 F ⧸ Q) = Ideal.absNorm M := by
    rw [Ideal.absNorm_of_ne_bot hM0, Submodule.cardQuot_apply]; rfl
  have he1 := QuotientAddGroup.quotientQuotientEquivQuotient N Q hNQ
  have hcard_q := AddSubgroup.card_mul_index (AddSubgroup.map (QuotientAddGroup.mk' N) Q)
  have he2 : Q ⧸ N.addSubgroupOf Q ≃+ AddSubgroup.map (QuotientAddGroup.mk' N) Q :=
    AddEquiv.ofBijective
      (QuotientAddGroup.lift (N.addSubgroupOf Q)
        (((QuotientAddGroup.mk' N).comp Q.subtype).codRestrict
          (AddSubgroup.map (QuotientAddGroup.mk' N) Q) fun x ↦ ⟨x.1, x.2, rfl⟩)
        fun x hx ↦ by ext1; exact (QuotientAddGroup.eq_zero_iff x.1).mpr hx)
      ⟨fun a b hab ↦ by
        obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective a
        obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective b
        have hab' : (QuotientAddGroup.mk x₁.1 : 𝓞 F ⧸ N) = QuotientAddGroup.mk x₂.1 :=
          congrArg Subtype.val hab
        exact QuotientAddGroup.eq.mpr (show (-x₁ + x₂).1 ∈ N from QuotientAddGroup.eq.mp hab')
      , fun ⟨y, hy⟩ ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact ⟨QuotientAddGroup.mk ⟨x, hx⟩, rfl⟩⟩
  rw [AddSubgroup.index_eq_card, Nat.card_congr he2.symm.toEquiv, Nat.card_congr he1.toEquiv,
    ← Nat.card_congr e.toEquiv, hcard1, hcard2, map_mul, mul_comm (Ideal.absNorm M)] at hcard_q
  exact mul_right_cancel₀ (Ideal.absNorm_eq_zero_iff.not.mpr hM0) hcard_q

theorem exists_totallyPositive_sub_one_mem_and_char_ne_one
    {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (hprim : IsFinitePrimitive χ)
    {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) :
    ∃ u : 𝓞 F, u ≠ 0 ∧ NumberField.IsTotallyPositive (u : F) ∧
      u - 1 ∈ (idealDiv 𝔫 (primeIdeal0 𝔭)).1 ∧
      Ideal.span {u} ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) ∧
      charOnIdeal χ (Ideal.span {u}) ≠ 1 := by
  let 𝔫' := idealDiv 𝔫 (primeIdeal0 𝔭)
  let 𝔪 := narrowRayModulus 𝔫
  have hm_fin : 𝔪.finitePart = 𝔫.1 := rfl
  let 𝔪' : Modulus F := ⟨𝔫'.1, nonZeroDivisors.ne_zero 𝔫'.2, 𝔪.infinitePart⟩
  have hdiv : 𝔪' ∣ 𝔪 := Modulus.dvd_iff.mpr
    ⟨⟨𝔭.asIdeal, by
      rw [hm_fin, mul_comm, ← primeIdeal0_val 𝔭, ← Submonoid.coe_mul,
        ← congrArg Subtype.val (idealDiv_spec (𝔪 := 𝔫) (𝔮 := primeIdeal0 𝔭) h𝔭)]⟩,
      Finset.Subset.refl _⟩
  have hnot_dvd : ¬ RayClassCharacter.conductor χ ∣ 𝔪' := fun hd ↦ by
    have hf : 𝔫.1 ∣ 𝔫'.1 := by
      have h1 := (Modulus.dvd_iff.mp hd).1
      rwa [show (RayClassCharacter.conductor χ).finitePart = 𝔫.1 from hprim] at h1
    have hmul : 𝔫'.1 * 𝔭.asIdeal ∣ 𝔫'.1 * 1 := by
      rw [mul_one, mul_comm, ← primeIdeal0_val 𝔭, ← Submonoid.coe_mul,
        ← congrArg Subtype.val (idealDiv_spec (𝔪 := 𝔫) (𝔮 := primeIdeal0 𝔭) h𝔭)]
      exact hf
    have h1 := (mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero 𝔫'.2)).mp hmul
    exact 𝔭.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa [Ideal.one_eq_top] using h1)))
  have hnot_ind : ¬ ∃ ψ : RayClassCharacter 𝔪', ψ.induced hdiv = χ :=
    (RayClassCharacter.conductor_dvd_iff hdiv).not.mp hnot_dvd
  have hker : ¬ (classMap hdiv).ker ≤ χ.ker := fun hle ↦ hnot_ind <| by
    let eQ := QuotientGroup.quotientKerEquivOfSurjective (classMap hdiv) (classMap_surjective hdiv)
    refine ⟨(QuotientGroup.lift (classMap hdiv).ker χ hle).comp eQ.symm.toMonoidHom,
      MonoidHom.ext fun x ↦ ?_⟩
    rw [RayClassCharacter.induced_apply]
    change QuotientGroup.lift (classMap hdiv).ker χ hle (eQ.symm (classMap hdiv x)) = χ x
    have hmk : eQ.symm (classMap hdiv x) = QuotientGroup.mk x := eQ.symm_apply_eq.mpr rfl
    rw [hmk]; rfl
  obtain ⟨c, hcker, hcne⟩ := Set.not_subset.mp hker
  change classMap hdiv c = 1 at hcker
  change χ c ≠ 1 at hcne
  have h1c : classMap (Modulus.one_dvd 𝔪) c = 1 := by
    rw [← classMap_comp_classMap (Modulus.one_dvd 𝔪') hdiv, MonoidHom.comp_apply, hcker, map_one]
  have hcr : c ∈ (residueSignRayClass 𝔪).range := by
    rw [range_residueSignRayClass, ker_rayClassToClassGroup_eq_ker_classMap_one_dvd]; exact h1c
  obtain ⟨⟨a, s⟩, has⟩ := hcr
  have hker' : (finiteUnitsMap (Modulus.dvd_iff.mp hdiv).1 a, s) ∈ (residueSignRayClass 𝔪').ker := by
    rw [MonoidHom.mem_ker]
    have hc1 : classMap hdiv (residueSignRayClass 𝔪 (a, s)) = 1 := by rw [has, hcker]
    rw [classMap_residueSignRayClass hdiv] at hc1
    exact hc1
  rw [ker_residueSignRayClass] at hker'
  obtain ⟨ε, hε⟩ := hker'
  let b : (𝓞 F ⧸ 𝔪.finitePart)ˣ := a * (Units.map (Ideal.Quotient.mk 𝔪.finitePart).toMonoidHom ε)⁻¹
  have hb1 : finiteUnitsMap (Modulus.dvd_iff.mp hdiv).1 b = 1 := by
    have hε1 : (unitsResidueSignHom 𝔪' ε).1 =
        finiteUnitsMap (Modulus.dvd_iff.mp hdiv).1
          (Units.map (Ideal.Quotient.mk 𝔪.finitePart).toMonoidHom ε) := by
      ext1; simp only [unitsResidueSignHom_fst, coe_finiteUnitsMap, Units.coe_map,
        MonoidHom.coe_ofClass]; rfl
    have h1 := congrArg Prod.fst hε
    simp only [hε1] at h1
    rw [map_mul, map_inv, h1, mul_inv_cancel]
  have hbc : residueRayClass 𝔪 b = c := by
    have hε_eq : (a, s) * (unitsResidueSignHom 𝔪 ε)⁻¹ = (b, 1) := by
      refine Prod.ext ?_ ?_
      · change a * ((unitsResidueSignHom 𝔪 ε).1)⁻¹ = b
        rw [unitsResidueSignHom_fst]; rfl
      · funext w
        have h2 : (unitsResidueSignHom 𝔪' ε).2 w = s w := congrFun (congrArg Prod.snd hε) w
        have h2' : (unitsResidueSignHom 𝔪 ε).2 w = s w := by
          rw [unitsResidueSignHom_apply, residueSignHom_snd, modulusSignHom_apply,
            coe_unitsToPrimeToSubgroup]
          rw [unitsResidueSignHom_apply, residueSignHom_snd, modulusSignHom_apply,
            coe_unitsToPrimeToSubgroup] at h2
          exact h2
        change (s w * ((unitsResidueSignHom 𝔪 ε).2 w)⁻¹ : ℤˣ) = (1 : ℤˣ)
        rw [h2', mul_inv_cancel]
    have hker_m : unitsResidueSignHom 𝔪 ε ∈ (residueSignRayClass 𝔪).ker := by
      rw [ker_residueSignRayClass]; exact ⟨ε, rfl⟩
    rw [residueRayClass_apply, ← hε_eq, map_mul, map_inv, MonoidHom.mem_ker.mp hker_m, inv_one, mul_one, has]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (b : 𝓞 F ⧸ 𝔪.finitePart)
  obtain ⟨u, hu0, hur, hupos⟩ := NumberField.exists_isTotallyPositive_sub_mem
    (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2) r
  have humk : Ideal.Quotient.mk 𝔪.finitePart u = b :=
    (Ideal.Quotient.eq.mpr (by rwa [hm_fin])).trans hr
  have humk' : Ideal.Quotient.mk 𝔫'.1 u = 1 := by
    let uq : (𝓞 F ⧸ 𝔪.finitePart)ˣ := ⟨Ideal.Quotient.mk 𝔪.finitePart u, (b⁻¹ : (𝓞 F ⧸ 𝔪.finitePart)ˣ),
      by rw [humk, Units.mul_inv], by rw [humk, Units.inv_mul]⟩
    have h := congrArg (fun x : (𝓞 F ⧸ 𝔪.finitePart)ˣ ↦
      (finiteUnitsMap (Modulus.dvd_iff.mp hdiv).1 x : 𝓞 F ⧸ 𝔫'.1)) (show uq = b from Units.ext humk)
    rw [coe_finiteUnitsMap, Ideal.Quotient.factor_mk] at h
    rw [hb1, Units.val_one] at h
    exact h
  have hu_mem : Ideal.span {u} ∈ integralIdealsPrimeTo 𝔪 := by
    rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff]
    refine ⟨Ideal.span_singleton_eq_bot.not.mpr hu0, fun v hv hvd ↦ ?_⟩
    have hv' : v.asIdeal ∣ 𝔪.finitePart := (Modulus.mem_support_iff _ v).mp hv
    have hvn : 𝔪.finitePart ≤ v.asIdeal := Ideal.le_of_dvd hv'
    have hvu : Ideal.span {u} ≤ v.asIdeal := Ideal.le_of_dvd hvd
    have hu_mem_v : Ideal.Quotient.mk v.asIdeal u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hvu (Ideal.subset_span (Set.mem_singleton u)))
    have h1_mem_v : Ideal.Quotient.mk v.asIdeal 1 = 0 := by
      let f := Ideal.Quotient.factor hvn
      have h1 : f (b⁻¹ : (𝓞 F ⧸ 𝔪.finitePart)ˣ).1 * f (Ideal.Quotient.mk 𝔪.finitePart u) = 1 := by
        rw [humk, ← map_mul, Units.inv_mul, map_one]
      have hfu : f (Ideal.Quotient.mk 𝔪.finitePart u) = 0 := by
        simpa [f, Ideal.Quotient.factor_mk] using hu_mem_v
      rw [hfu, mul_zero] at h1
      simpa [f] using h1.symm
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h1_mem_v))
  obtain ⟨x, hx, hcls⟩ := exists_idealClass_eq_principalRayClass (𝔪 := 𝔪)
    (J := ⟨Ideal.span {u}, hu_mem⟩) rfl
  have hres : residueSignHom 𝔪 x = (b, 1) := by
    refine Prod.ext ?_ ?_
    · rw [residueSignHom_fst]; apply Units.ext
      rw [coe_residueHom, residue_eq x (a := u) (b := 1) (by simp) (by simpa using hx.symm), humk]
    · funext w
      change (residueSignHom 𝔪 x).2 w = 1
      rw [residueSignHom_snd, modulusSignHom_apply,
        TauCeti.GlobalNumberFields.signHom_apply_eq_one_iff, hx]
      exact NumberField.isTotallyPositive_iff.mp hupos w.1.1 w.1.2
  have hchar : charOnIdeal χ (Ideal.span {u}) = (χ c : ℂ) := by
    rw [charOnIdeal, dite_eq_left hu_mem, hcls, ← residueSignRayClass_residueSignHom, hres,
      ← residueRayClass_apply, hbc]
  refine ⟨u, hu0, hupos, Ideal.Quotient.eq.mp (by simpa using humk'), hu_mem, ?_⟩
  rw [hchar]; exact fun h ↦ hcne (Units.ext h)

end Lib.HilbertModularForms
