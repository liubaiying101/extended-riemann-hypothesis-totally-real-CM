module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Fractional ideal quotients, `orbitZetaSum`, and modulus invariance of `evalSignedChar`

Defines `wideClassRep`, `fracQuot`, `fracQuotRep`, and `orbitZetaSum`, and proves that
`evalSignedChar χ a I⁻¹` depends only on `a mod I 𝔫` (`evalSignedChar_add_mem`).
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

/-- Chosen integral ideal representative for a wide ideal class `c ∈ Cl(F)`. -/
def wideClassRep (c : ClassGroup (𝓞 F)) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  FractionalIdeal.mk0 F (Classical.epsilon fun 𝔯 : (Ideal (𝓞 F))⁰ ↦ ClassGroup.mk0 𝔯 = c)

/-- Quotient `I / J` of a fractional ideal `I` by a sub-ideal `J ⊆ I`, as an `𝓞_F`-module. -/
abbrev fracQuot (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Type _ :=
  ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ⧸
    (((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap
      ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).subtype)

/-- Canonical `F`-representative of a coset in `fracQuot I J`. -/
def fracQuotRep {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (q : fracQuot I J) : F :=
  (Quotient.out q).1

private lemma count_mul_inv_nonneg_of_mem {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {y : F}
    (hy0 : y ≠ 0) (hy : y ∈ (I : FractionalIdeal (𝓞 F)⁰ F))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    0 ≤ FractionalIdeal.count F v
      ((toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * I⁻¹ :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  have hc := FractionalIdeal.count_mono F v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy0)
    (FractionalIdeal.spanSingleton_le_iff_mem.mpr hy)
  rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _),
    Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, coe_toPrincipalIdeal, Units.val_mk0]
  linarith

private lemma count_mul_inv_ge_exponent_of_mem {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {𝔫 : (Ideal (𝓞 F))⁰} {x : F} (hx0 : x ≠ 0)
    (hx : x ∈ (I * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F))
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    ((narrowRayModulus 𝔫).exponent v : ℤ) ≤ FractionalIdeal.count F v
      ((toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  have hc := FractionalIdeal.count_mono F v
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0)
    (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx)
  have h𝔫0 : (𝔫 : Ideal (𝓞 F)) ≠ 0 := nonZeroDivisors.ne_zero 𝔫.2
  rw [FractionalIdeal.count_mul F v (Units.ne_zero I) (Units.ne_zero _),
    show (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) =
      (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) from rfl,
    FractionalIdeal.count_coeIdeal F v h𝔫0] at hc
  rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _),
    Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, coe_toPrincipalIdeal, Units.val_mk0]
  change ((narrowRayModulus 𝔫).exponent v : ℤ) ≤ _
  rw [Modulus.exponent_def, narrowRayModulus_finitePart]
  linarith

private lemma not_mem_idealsPrimeTo_of_mem_mul {𝔫 : (Ideal (𝓞 F))⁰} (h𝔫 : 𝔫 ≠ 1)
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F} (hx0 : x ≠ 0)
    (hx : x ∈ (I * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F)) :
    toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ ∉ idealsPrimeTo (narrowRayModulus 𝔫) := by
  have htop : 𝔫.1 ≠ ⊤ := fun h ↦ h𝔫 (Subtype.ext (h.trans Ideal.one_eq_top.symm))
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal 𝔫.1 htop
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) :=
    ⟨M, hM.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔫.2 (bot_unique (hb ▸ hle))⟩
  have hvd : v.asIdeal ∣ 𝔫.1 := Ideal.dvd_iff_le.mpr hle
  have hvs : v ∈ (narrowRayModulus 𝔫).support := (Modulus.mem_support_iff _ v).mpr hvd
  have hpos : 0 < (narrowRayModulus 𝔫).exponent v := Modulus.exponent_pos_of_mem_support hvs
  have hge := count_mul_inv_ge_exponent_of_mem hx0 hx v
  intro hmem
  have h0 := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem v hvs
  omega

private lemma add_not_mem_idealsPrimeTo {𝔫 : (Ideal (𝓞 F))⁰}
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {a x : F}
    (ha0 : a ≠ 0) (hx0 : x ≠ 0) (hax0 : a + x ≠ 0)
    (ha : a ∈ (I : FractionalIdeal (𝓞 F)⁰ F))
    (hx : x ∈ (I * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F))
    (hnot : toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹ ∉
      idealsPrimeTo (narrowRayModulus 𝔫)) :
    toPrincipalIdeal (𝓞 F) F (Units.mk0 (a + x) hax0) * I⁻¹ ∉
      idealsPrimeTo (narrowRayModulus 𝔫) := by
  classical
  by_contra hmem
  have hall : ∀ v ∈ (narrowRayModulus 𝔫).support,
      FractionalIdeal.count F v ((toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹ :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
    intro v hvs
    have hax_cnt := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem v hvs
    have ha_nn := count_mul_inv_nonneg_of_mem ha0 ha v
    by_contra hne
    have ha_pos : 1 ≤ FractionalIdeal.count F v
        ((toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹ :
          (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by omega
    have hpos_exp : 0 < (narrowRayModulus 𝔫).exponent v := Modulus.exponent_pos_of_mem_support hvs
    have hx_ge := count_mul_inv_ge_exponent_of_mem hx0 hx v
    rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, coe_toPrincipalIdeal,
      Units.val_mk0] at ha_pos hx_ge hax_cnt
    have hva : v.valuation F a ≤
        WithZero.exp (-(FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F) + 1)) := by
      rw [valuation_eq_exp_neg_count v ha0, WithZero.exp_le_exp]; omega
    have hvx : v.valuation F x ≤
        WithZero.exp (-(FractionalIdeal.count F v (I : FractionalIdeal (𝓞 F)⁰ F) + 1)) := by
      rw [valuation_eq_exp_neg_count v hx0, WithZero.exp_le_exp]; omega
    have hvax := ((v.valuation F).map_add a x).trans (max_le hva hvx)
    rw [valuation_eq_exp_neg_count v hax0, WithZero.exp_le_exp] at hvax
    omega
  exact hnot (TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr hall)

section TotallyReal

variable [NumberField.IsTotallyReal F]

private def realSignFactor {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (x : F) : ℂ :=
  open Classical in
  ∏ w : {w : InfinitePlace F // w.IsReal},
    if 0 < realEmb w.1 x then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w).val

private lemma evalSignedChar_ne_zero {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {x : F} (hx : x ≠ 0) (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    evalSignedChar χ x J =
      realSignFactor χ x * charOnFracIdeal χ (toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * J) := by
  rw [evalSignedChar, dite_eq_right hx, realSignFactor]

private lemma realSignFactor_mul_self {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (x : F) :
    realSignFactor χ x * realSignFactor χ x = 1 := by
  classical
  rw [realSignFactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  split_ifs
  · simp
  · rw [← mul_pow]; norm_num

private lemma realSignFactor_mul {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    realSignFactor χ (x * y) = realSignFactor χ x * realSignFactor χ y := by
  classical
  rw [realSignFactor, realSignFactor, realSignFactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hx0 : realEmb w.1 x ≠ 0 := (map_ne_zero (realEmb w.1)).mpr hx
  have hy0 : realEmb w.1 y ≠ 0 := (map_ne_zero (realEmb w.1)).mpr hy
  rw [map_mul (realEmb w.1) x y]
  rcases lt_or_gt_of_ne hx0 with hxl | hxg <;> rcases lt_or_gt_of_ne hy0 with hyl | hyg
  · simp [mul_pos_of_neg_of_neg hxl hyl, not_lt.mpr hxl.le, not_lt.mpr hyl.le, ← mul_pow]
  · simp [not_lt.mpr hxl.le, hyg]
  · simp [hxg, not_lt.mpr hyl.le]
  · simp [mul_pos hxg hyg, hxg, hyg]

omit [NumberField.IsTotallyReal F] in
private lemma char_residueSignRayClass_one {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (s : (narrowRayModulus 𝔫).infinitePart → ℤˣ) :
    open Classical in
    (χ (residueSignRayClass (narrowRayModulus 𝔫) (1, s)) : ℂ) =
      ∏ w : {w : InfinitePlace F // w.IsReal},
        if s ⟨w, mem_narrowModulus_infinitePart w⟩ = 1 then (1 : ℂ)
        else (-1 : ℂ) ^ (charSign χ w).val := by
  classical
  let 𝔪 := narrowRayModulus 𝔫
  have hs : ((1 : (𝓞 F ⧸ 𝔪.finitePart)ˣ), s) =
      ∏ w : 𝔪.infinitePart, ((1 : (𝓞 F ⧸ 𝔪.finitePart)ˣ), Pi.mulSingle w (s w)) := by
    refine Prod.ext (by rw [Prod.fst_prod]; simp) (funext fun w' ↦ ?_)
    rw [Prod.snd_prod, Finset.prod_apply]
    rw [Finset.prod_eq_single w' (fun b _ hb ↦ by simp [hb.symm])
      (fun h ↦ absurd (Finset.mem_univ w') h)]
    simp
  rw [hs, map_prod (residueSignRayClass 𝔪), map_prod χ,
    show ((∏ w : 𝔪.infinitePart, χ (residueSignRayClass 𝔪 (1, Pi.mulSingle w (s w))) : ℂˣ) : ℂ) =
      ∏ w : 𝔪.infinitePart, (χ (residueSignRayClass 𝔪 (1, Pi.mulSingle w (s w))) : ℂ) from
      map_prod (Units.coeHom ℂ) _ Finset.univ]
  have hterm : ∀ w : 𝔪.infinitePart,
      (χ (residueSignRayClass 𝔪 (1, Pi.mulSingle w (s w))) : ℂ) =
        if s w = 1 then (1 : ℂ) else (-1 : ℂ) ^ (charSign χ w.1).val := by
    intro w
    rcases Int.units_eq_one_or (s w) with h1 | hm1
    · rw [ite_eq_left h1, h1]
      have h1' : (Pi.mulSingle w (1 : ℤˣ) : 𝔪.infinitePart → ℤˣ) = 1 := by
        ext w'; by_cases h : w' = w <;> simp [h]
      rw [h1', show ((1 : (𝓞 F ⧸ 𝔪.finitePart)ˣ), (1 : 𝔪.infinitePart → ℤˣ)) = 1 from rfl,
        map_one, map_one, Units.val_one]
    · rw [ite_eq_right (by rw [hm1]; decide), hm1, ← rayClassQuotient_ofCompletion_neg_one 𝔪 w,
        ← HeckeCharacter.ofRayClassCharacter_apply, ← HeckeCharacter.infiniteComponent_apply,
        HeckeCharacter.coe_infiniteComponent_neg_one]
      rfl
  simp_rw [hterm]
  let e : 𝔪.infinitePart ≃ {w : InfinitePlace F // w.IsReal} :=
    { toFun := fun w ↦ w.1
      invFun := fun w ↦ ⟨w, mem_narrowModulus_infinitePart w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

private lemma char_principalRayClass_of_residue_eq_one {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {q : primeToSubgroup (narrowRayModulus 𝔫)}
    (hq : residue (narrowRayModulus 𝔫) q = 1) :
    (χ (principalRayClass (narrowRayModulus 𝔫) q) : ℂ) = realSignFactor χ ((q : Fˣ) : F) := by
  classical
  let 𝔪 := narrowRayModulus 𝔫
  have h1 : residueHom 𝔪 q = 1 := Units.ext (by rw [coe_residueHom, hq, Units.val_one])
  have h_eq : residueSignHom 𝔪 q = (1, modulusSignHom 𝔪 (q : Fˣ)) :=
    Prod.ext (by rw [residueSignHom_fst, h1]) (by rw [residueSignHom_snd])
  rw [← residueSignRayClass_residueSignHom, h_eq, char_residueSignRayClass_one, realSignFactor]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  simp only [modulusSignHom_apply]
  by_cases hpos : 0 < realEmb w.1 ((q : Fˣ) : F)
  · rw [ite_eq_left ((signHom_apply_eq_one_iff (q : Fˣ) w).mpr hpos), ite_eq_left hpos]
  · have hneg : realEmb w.1 ((q : Fˣ) : F) < 0 :=
      lt_of_le_of_ne (not_lt.mp hpos) ((map_ne_zero (realEmb w.1)).mpr (Units.ne_zero _))
    rw [ite_eq_right (by rw [(signHom_apply_eq_neg_one_iff (q : Fˣ) w).mpr hneg]; decide),
      ite_eq_right hpos]

private lemma charOnFracIdeal_mul_principal {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {q : primeToSubgroup (narrowRayModulus 𝔫)}
    (hq : residue (narrowRayModulus 𝔫) q = 1) {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hJ : J ∈ idealsPrimeTo (narrowRayModulus 𝔫)) :
    charOnFracIdeal χ (toPrincipalIdeal (𝓞 F) F (q : Fˣ) * J) =
      realSignFactor χ ((q : Fˣ) : F) * charOnFracIdeal χ J := by
  classical
  let 𝔪 := narrowRayModulus 𝔫
  let qI : idealsPrimeTo 𝔪 := TauCeti.NumberFieldArithmetic.principalIdealAway F 𝔪.support q
  have hqI : (qI : (FractionalIdeal (𝓞 F)⁰ F)ˣ) = toPrincipalIdeal (𝓞 F) F (q : Fˣ) :=
    TauCeti.NumberFieldArithmetic.coe_principalIdealAway 𝔪.support q
  have hmem : toPrincipalIdeal (𝓞 F) F (q : Fˣ) * J ∈ idealsPrimeTo 𝔪 := by
    rw [← hqI]; exact (qI * ⟨J, hJ⟩).property
  rw [charOnFracIdeal, dite_eq_left hmem, charOnFracIdeal, dite_eq_left hJ]
  have hsub : (⟨toPrincipalIdeal (𝓞 F) F (q : Fˣ) * J, hmem⟩ : idealsPrimeTo 𝔪) =
      qI * ⟨J, hJ⟩ := Subtype.ext (by simp [hqI])
  rw [hsub, map_mul, map_mul, Units.val_mul, ← principalRayClass_apply,
    char_principalRayClass_of_residue_eq_one χ hq]

private lemma evalSignedChar_zero_add {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {y : F}
    (hy0 : y ≠ 0) (hy : y ∈ (I * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F)) :
    evalSignedChar χ y I⁻¹ = evalSignedChar χ 0 I⁻¹ := by
  classical
  rw [evalSignedChar_ne_zero χ hy0, evalSignedChar, dite_eq_left rfl]
  by_cases h𝔫1 : 𝔫 = 1
  · rw [ite_eq_left h𝔫1]
    have hI : I⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔫) := mem_idealsPrimeTo_one h𝔫1 I⁻¹
    have hy_pt : Units.mk0 y hy0 ∈ primeToSubgroup (narrowRayModulus 𝔫) :=
      mem_primeToSubgroup.mpr fun v hv ↦ absurd (top_le_iff.mp (Ideal.le_of_dvd
        (by simpa [narrowRayModulus, h𝔫1, Ideal.one_eq_top] using hv))) v.isPrime.ne_top
    let _ : Subsingleton (𝓞 F ⧸ (narrowRayModulus 𝔫).finitePart) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp [narrowRayModulus, h𝔫1, Ideal.one_eq_top])
    have hres : residue (narrowRayModulus 𝔫) ⟨Units.mk0 y hy0, hy_pt⟩ = 1 := Subsingleton.elim _ _
    rw [charOnFracIdeal_mul_principal χ hres hI]
    simp only [Units.val_mk0, ← mul_assoc, realSignFactor_mul_self, one_mul]
  · rw [ite_eq_right h𝔫1, charOnFracIdeal,
      dite_eq_right (not_mem_idealsPrimeTo_of_mem_mul h𝔫1 hy0 hy), mul_zero]

/-- Partial zeta sum over nonzero elements of `v₀ + L` modulo `U`:
`∑_{v ∈ (v₀ + L) \ {0} / U} ∏_w v_w^{-k} |v_w|^{-2s}`. -/
def orbitZetaSum (k : ℤ) (U : Subgroup (𝓞 F)ˣ) (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (v₀ : F) (s : ℂ) : ℂ :=
  letI : MulAction U F := diagUnitActionF U
  open Classical in
  ∑' q : Quotient (MulAction.orbitRel U F),
    if Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) then
      ∏ w : InfinitePlace F,
        (realEmb w (Quotient.out q) : ℂ) ^ (-k) *
          ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)
    else 0

/-- Signed ray-class evaluation `evalSignedChar χ a I⁻¹` depends only on `a mod I 𝔫`. -/
theorem evalSignedChar_add_mem {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {a x : F}
    (ha : a ∈ (I : FractionalIdeal (𝓞 F)⁰ F))
    (hx : x ∈ (I * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F)) :
    evalSignedChar χ (a + x) I⁻¹ = evalSignedChar χ a I⁻¹ := by
  classical
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_add]; exact evalSignedChar_zero_add χ hx0 hx
  by_cases hax0 : a + x = 0
  · have hnx : -x ∈ (I * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) := Submodule.neg_mem _ hx
    have hax' : a = -x := eq_neg_of_add_eq_zero_left hax0
    rw [hax0, hax']
    exact (evalSignedChar_zero_add χ (neg_ne_zero.mpr hx0) hnx).symm
  rw [evalSignedChar_ne_zero χ hax0, evalSignedChar_ne_zero χ ha0]
  by_cases hmem : toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹ ∈
      idealsPrimeTo (narrowRayModulus 𝔫)
  · let 𝔪 := narrowRayModulus 𝔫
    let q : Fˣ := Units.mk0 (a + x) hax0 * (Units.mk0 a ha0)⁻¹
    have hq_val : (q : F) = (a + x) * a⁻¹ := by simp [q]
    have hq_sub : (q : F) - 1 = x * a⁻¹ := by rw [hq_val]; field_simp; ring
    have hq_congr : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 →
        v.valuation F ((q : F) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ)) := by
      intro v hv
      have hvs : v ∈ 𝔪.support := (Modulus.mem_support_iff 𝔪 v).mpr hv
      have ha_cnt := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hmem v hvs
      have hx_ge : ((𝔪.exponent v : ℤ)) ≤ FractionalIdeal.count F v
          ((toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx0) * I⁻¹ :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) :=
        count_mul_inv_ge_exponent_of_mem hx0 hx v
      rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _),
        Units.val_inv_eq_inv_val, FractionalIdeal.count_inv, coe_toPrincipalIdeal,
        Units.val_mk0] at ha_cnt hx_ge
      rw [hq_sub, map_mul, map_inv₀, valuation_eq_exp_neg_count v hx0,
        valuation_eq_exp_neg_count v ha0, ← WithZero.exp_neg, ← WithZero.exp_add,
        WithZero.exp_le_exp]
      omega
    have hq_pt : q ∈ primeToSubgroup 𝔪 := mem_primeToSubgroup.mpr fun v hv ↦ by
      have hlt : v.valuation F ((q : F) - 1) < v.valuation F (1 : F) := by
        rw [map_one]
        exact (hq_congr v hv).trans_lt (WithZero.exp_lt_one_iff.mpr (neg_neg_iff_pos.mpr
          (Int.natCast_pos.mpr (Modulus.exponent_pos_of_mem_support
            ((Modulus.mem_support_iff 𝔪 v).mpr hv)))))
      simpa using Valuation.map_add_eq_of_lt_left (v.valuation F) hlt
    have hq_res : residue 𝔪 ⟨q, hq_pt⟩ = 1 := (residue_eq_one_iff ⟨q, hq_pt⟩).mpr hq_congr
    have hax_eq : a + x = (q : F) * a := by rw [hq_val]; field_simp
    have hax_u : Units.mk0 (a + x) hax0 = q * Units.mk0 a ha0 := Units.ext hax_eq
    rw [hax_u, map_mul, mul_assoc, charOnFracIdeal_mul_principal χ hq_res hmem, hax_eq,
      realSignFactor_mul χ (Units.ne_zero q) ha0]
    calc realSignFactor χ (q : F) * realSignFactor χ a *
          (realSignFactor χ (q : F) * charOnFracIdeal χ (toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹))
        = (realSignFactor χ (q : F) * realSignFactor χ (q : F)) *
            (realSignFactor χ a * charOnFracIdeal χ (toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹)) := by ring
      _ = realSignFactor χ a * charOnFracIdeal χ (toPrincipalIdeal (𝓞 F) F (Units.mk0 a ha0) * I⁻¹) := by
            rw [realSignFactor_mul_self, one_mul]
  · have hmem' := add_not_mem_idealsPrimeTo ha0 hx0 hax0 ha hx hmem
    rw [charOnFracIdeal, dite_eq_right hmem', charOnFracIdeal, dite_eq_right hmem, mul_zero, mul_zero]

end TotallyReal

end Lib.HilbertModularForms
