module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.TateThesis.EulerFactorsInverse
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Bridge between narrow ray class characters and Tate-thesis Hecke characters

Converts `NarrowRayClassGroup 𝔫 →* ℂˣ` to `GroundTheory.Global.HeckeCharacter F` (`toAlpoge`),
identifies infinite parameters and finite conductor, and links `evalSignedChar` to the adelic
test function `finiteTestFun`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open GroundTheory.Global (finiteAdelicChar finiteFourier finiteAdeleMeasure idealFiniteAdeles
  idealUnit differentUnit cosetIndicator differentExp mem_idealFiniteAdeles finiteInvDifferent
  mem_localInvDifferent_iff_valued)
open GroundTheory.Global.IdeleGroup (ofFinite ofInfinite toFinite toInfinite diagonal)
open NumberField.InfinitePlace.Completion (extensionEmbeddingOfIsReal
  extensionEmbeddingOfIsReal_apply isometry_extensionEmbeddingOfIsReal)
open scoped nonZeroDivisors NumberField NumberField.AdeleRing Classical

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F]

abbrev toAlpoge {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    GroundTheory.Global.HeckeCharacter F :=
  New.Tower.toAlpogeHecke (rayCharToMathlibHecke χ) (rayCharToMathlibHecke_isFiniteOrder χ)

theorem charSign_inv {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (w : {w : InfinitePlace F // w.IsReal}) : charSign χ⁻¹ w = charSign χ w := by
  have hinv : HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ⁻¹ =
      (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ)⁻¹ :=
    map_inv (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫)) χ
  simp only [charSign, hinv, HeckeCharacter.infinityType_inv]
  change -(HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ).infinityType.realParity w = _
  generalize (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ).infinityType.realParity w = ε
  fin_cases ε <;> rfl

theorem toAlpoge_inv {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    toAlpoge χ⁻¹ = (toAlpoge χ)⁻¹ := by
  ext c
  change ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ⁻¹
      (New.Tower.alpogeIdeleClassEquiv F c) : ℂˣ) : ℂ) =
    ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ
      (New.Tower.alpogeIdeleClassEquiv F c) : ℂˣ) : ℂ)⁻¹
  rw [map_inv, ContinuousMonoidHom.inv_apply, Units.val_inv_eq_inv_val]

theorem toAlpoge_conductor_eq {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    (toAlpoge χ).conductor = (finiteConductor0 χ).1 := by
  set χa := toAlpoge χ; set 𝔪₀ := RayClassCharacter.conductor χ
  set χtc := HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ
  have hker₀ : raySubgroup 𝔪₀ ≤ (χtc : NumberField.IdeleClassGroup (𝓞 F) F →* ℂˣ).ker := by
    have hmem : χtc ∈ (HeckeCharacter.ofRayClassCharacter 𝔪₀).range := by
      rw [show 𝔪₀ = χtc.conductor (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ) from
        (HeckeCharacter.conductor_ofRayClassCharacter (χ : RayClassCharacter (narrowRayModulus 𝔫))
          (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ)).symm]
      exact HeckeCharacter.mem_range_ofRayClassCharacter_conductor _
    exact HeckeCharacter.mem_range_ofRayClassCharacter_iff.mp hmem
  have hexp_eq : ∀ (𝔪 : Modulus F) (v : HeightOneSpectrum (𝓞 F)),
      𝔪.exponent v = multiplicity v.asIdeal 𝔪.finitePart := fun 𝔪 v ↦ by
    rw [Modulus.exponent_def, ← Int.natCast_inj, ← FractionalIdeal.count_coeIdeal F v 𝔪.finitePart_ne_bot,
      GroundTheory.Global.count_coeIdeal_eq_multiplicity v 𝔪.finitePart_ne_bot]
  have h1 : χa.conductor ∣ 𝔪₀.finitePart := (χa.map_idealLevel_le_ker_iff 𝔪₀.finitePart_ne_bot).mp <| by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ofFinite u ∈ ideleCongruenceSubgroup 𝔪₀ := mem_ideleCongruenceSubgroup_iff.mpr ⟨fun v _ ↦ by
      rw [HeightOneSpectrum.coe_ideleFiniteCoord]
      exact (GroundTheory.Global.IdeleGroup.mem_finiteLevel.mp hu v).1, fun v _ ↦ by
      rw [hexp_eq, HeightOneSpectrum.coe_ideleFiniteCoord]
      exact (GroundTheory.Global.IdeleGroup.mem_finiteLevel.mp hu v).2, fun w _ ↦ by
      rw [show (w.1.ideleInfiniteCoord (ofFinite u) : w.1.Completion) = 1 from by rw [InfinitePlace.coe_ideleInfiniteCoord]; rfl, map_one]
      exact one_pos⟩
    have h1' : χtc (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) (ofFinite u)) = 1 :=
      hker₀ (mem_raySubgroup_iff.mpr ⟨ofFinite u, hu', rfl⟩)
    apply Subtype.ext
    change ((χtc (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) (ofFinite u)) : ℂˣ) : ℂ) = 1
    rw [h1', Units.val_one]
  let 𝔪' : Modulus F := ⟨χa.conductor, χa.conductor_ne_bot, 𝔪₀.infinitePart⟩
  have h2 : 𝔪₀.finitePart ∣ χa.conductor := by
    have h2' := (Modulus.dvd_iff.mp ((HeckeCharacter.conductor_dvd_iff
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ)).mpr (HeckeCharacter.mem_range_ofRayClassCharacter_iff.mpr fun c hc ↦ by
      obtain ⟨y, hy, rfl⟩ := mem_raySubgroup_iff.mp hc
      have hfin : ofFinite (toFinite F y) ∈ (GroundTheory.Global.IdeleGroup.idealLevel χa.conductor).map ofFinite :=
        ⟨toFinite F y, GroundTheory.Global.IdeleGroup.mem_finiteLevel.mpr fun v ↦
          ⟨by change Valued.v ((y : 𝔸[F]).2 v) = 1
              simpa [HeightOneSpectrum.coe_ideleFiniteCoord] using ideleCongruenceSubgroup.valued_ideleFiniteCoord_eq_one hy v,
           by change Valued.v ((y : 𝔸[F]).2 v - 1) ≤ WithZero.exp (-(multiplicity v.asIdeal χa.conductor : ℤ))
              have hle := ideleCongruenceSubgroup.valued_ideleFiniteCoord_sub_one_le (v := v) hy
              rw [HeightOneSpectrum.coe_ideleFiniteCoord, hexp_eq 𝔪' v] at hle; exact hle⟩, rfl⟩
      have hfin1 : χtc (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) (ofFinite (toFinite F y))) = 1 :=
        Units.ext (congrArg Subtype.val (χa.map_idealLevel_conductor_le_ker hfin))
      have hinf : ofInfinite (toInfinite F y) ∈ ideleCongruenceSubgroup 𝔪₀ := mem_ideleCongruenceSubgroup_iff.mpr
        ⟨fun v _ ↦ by rw [HeightOneSpectrum.coe_ideleFiniteCoord]; change Valued.v (1 : v.adicCompletion F) = 1; simp,
         fun v _ ↦ by rw [HeightOneSpectrum.coe_ideleFiniteCoord]; change Valued.v ((1 : v.adicCompletion F) - 1) ≤ _; simp,
         fun w hw ↦ by
           have hpos := (mem_ideleCongruenceSubgroup_iff.mp hy).2.2 w hw
           rw [InfinitePlace.coe_ideleInfiniteCoord] at hpos ⊢; exact hpos⟩
      have hinf1 : χtc (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) (ofInfinite (toInfinite F y))) = 1 :=
        hker₀ (mem_raySubgroup_iff.mpr ⟨ofInfinite (toInfinite F y), hinf, rfl⟩)
      change χtc (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) y) = 1
      rw [← GroundTheory.Global.IdeleGroup.ofFinite_mul_ofInfinite y, map_mul, map_mul, hfin1, hinf1, mul_one]))).1
    rwa [HeckeCharacter.conductor_ofRayClassCharacter (χ : RayClassCharacter (narrowRayModulus 𝔫))
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ)] at h2'
  exact le_antisymm (Ideal.le_of_dvd h2) (Ideal.le_of_dvd h1)

theorem algebraMap_mem_idealFiniteAdeles_iff (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : F) :
    algebraMap F 𝔸ᶠ[F] x ∈ idealFiniteAdeles M ↔ x ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
  by_cases hx : x = 0
  · subst hx; exact ⟨fun _ ↦ FractionalIdeal.zero_mem _, fun _ v ↦ by simp⟩
  have hsp : FractionalIdeal.spanSingleton (𝓞 F)⁰ x ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
  have hval : ∀ v : HeightOneSpectrum (𝓞 F), Valued.v ((algebraMap F 𝔸ᶠ[F] x) v) =
      WithZero.exp (-FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ x)) := fun v ↦ by
    change Valued.v (x : v.adicCompletion F) = _
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', GroundTheory.Global.count_spanSingleton v hx,
      neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)]
  simp_rw [mem_idealFiniteAdeles, hval, WithZero.exp_le_exp, neg_le_neg_iff]
  refine ⟨fun hc ↦ FractionalIdeal.spanSingleton_le_iff_mem.mp ?_,
    fun hxm v ↦ FractionalIdeal.count_mono F v hsp (FractionalIdeal.spanSingleton_le_iff_mem.mpr hxm)⟩
  set J := FractionalIdeal.spanSingleton (𝓞 F)⁰ x * (M : FractionalIdeal (𝓞 F)⁰ F)⁻¹
  have hJne : J ≠ 0 := mul_ne_zero hsp (inv_ne_zero M.ne_zero)
  have hle : J ≤ 1 := by
    rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := F) hJne]
    refine finprod_induction (· ≤ (1 : FractionalIdeal (𝓞 F)⁰ F)) le_rfl
      (fun a b ha hb ↦ (mul_le_mul_of_nonneg_left hb (FractionalIdeal.zero_le a)).trans (by simpa using ha)) fun v ↦ ?_
    have hcv : 0 ≤ FractionalIdeal.count F v J := by
      rw [FractionalIdeal.count_mul F v hsp (inv_ne_zero M.ne_zero), FractionalIdeal.count_inv]; linarith [hc v]
    lift FractionalIdeal.count F v J to ℕ using hcv with n
    rw [zpow_natCast]
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ]; exact (mul_le_mul_of_nonneg_left FractionalIdeal.coeIdeal_le_one (FractionalIdeal.zero_le _)).trans (by simpa using ih)
  simpa [J, mul_assoc, inv_mul_cancel₀ M.ne_zero] using
    mul_le_mul_of_nonneg_right hle (FractionalIdeal.zero_le (M : FractionalIdeal (𝓞 F)⁰ F))

theorem polarization_one_eq_inv_differentUnit :
    TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) =
      differentUnit⁻¹ := Units.ext <| by
  rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul,
    ← Units.val_one (α := FractionalIdeal (𝓞 F)⁰ F), ← GroundTheory.Global.coe_traceDualIdeal F 1,
    GroundTheory.Global.traceDualIdeal_eq, Units.val_one, one_mul]; rfl

section TotallyReal

variable [NumberField.IsTotallyReal F]

theorem toAlpoge_infiniteParams_eq {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (w : InfinitePlace F) :
    (toAlpoge χ).infiniteParams w =
      (((charSign χ ⟨w, NumberField.IsTotallyReal.isReal w⟩).val : ℤ), 0) := by
  set χa := toAlpoge χ; set hw := NumberField.IsTotallyReal.isReal w
  set χtc := HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ
  symm
  refine χa.infiniteParams_unique w (fun _ ↦ ⟨Nat.cast_nonneg _, by
      dsimp only; exact_mod_cast ZMod.val_lt (charSign χ ⟨w, hw⟩)⟩) fun a ↦ ?_
  have hinfEmb : GroundTheory.Global.IdeleGroup.infiniteEmbedding w a =
      NumberField.IdeleGroup.ofCompletion (𝓞 F) F w a := by
    refine Units.ext (Prod.ext (funext fun u ↦ ?_) rfl)
    change Pi.mulSingle w (a : w.Completion) u = _
    by_cases hu : u = w <;> simp [hu, Pi.mulSingle_eq_of_ne]
  have hcomp : (χa.infiniteComponent w a : ℂ) = (χtc.infiniteComponent w a : ℂ) := by
    change ((χtc (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F)
      (GroundTheory.Global.IdeleGroup.infiniteEmbedding w a)) : ℂˣ) : ℂ) = _
    rw [hinfEmb, HeckeCharacter.infiniteComponent_apply,
      NumberField.IdeleClassGroup.ofCompletion_apply, QuotientGroup.mk'_apply]
  have hreal : χtc.realComponent ⟨w, hw⟩ = TauCeti.realUnitsCharacter 0 (charSign χ ⟨w, hw⟩) := by
    rw [HeckeCharacter.realComponent_eq, HeckeCharacter.infinityType_eq_toContinuous_realParity
      (HeckeCharacter.isFiniteOrder_ofRayClassCharacter χ),
      FiniteOrderInfinityType.toContinuous_realExponent, FiniteOrderInfinityType.toContinuous_realParity]; rfl
  let x : ℝ := extensionEmbeddingOfIsReal hw (a : w.Completion)
  have hx0 : x ≠ 0 := (map_ne_zero_iff _ (extensionEmbeddingOfIsReal hw).injective).2 a.ne_zero
  have hval : (χtc.infiniteComponent w a : ℂ) = (SignType.sign x : ℂ) ^ (charSign χ ⟨w, hw⟩).val := by
    have h1 := DFunLike.congr_fun hreal
      (Units.mapContinuousMulEquiv (InfinitePlace.Completion.continuousMulEquivRealOfIsReal hw) a)
    rw [HeckeCharacter.realComponent_apply, ContinuousMulEquiv.symm_apply_apply] at h1
    simpa [TauCeti.coe_realUnitsCharacter_apply, x] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) h1
  have hn : ‖(a : w.Completion)‖ = |x| := by
    rw [← Real.norm_eq_abs]; exact ((isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero (map_zero _) _).symm
  rw [hcomp, hval, ← extensionEmbeddingOfIsReal_apply hw, hn, ofReal_zero, zero_mul, cpow_zero,
    mul_one, zpow_natCast]
  congr 1
  rcases lt_or_gt_of_ne hx0 with h | h
  · rw [sign_neg h, SignType.coe_neg_one, abs_of_neg h, ofReal_neg, div_neg, div_self (ofReal_ne_zero.mpr h.ne)]
  · rw [sign_pos h, SignType.coe_one, abs_of_pos h, div_self (ofReal_ne_zero.mpr h.ne')]

theorem evalSignedChar_eq_finiteTestFun_mul_toIdele {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {α : F}
    (hα : α ∈ (((FractionalIdeal.mk0 F (finiteConductor0 χ))⁻¹ *
        TauCeti.HilbertModular.polarizationCoordinateIdeal 1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
        FractionalIdeal (𝓞 F)⁰ F)) :
    (toAlpoge χ).finiteTestFun (((toAlpoge χ).conductorDifferentIdele : 𝔸ᶠ[F]) * algebraMap F 𝔸ᶠ[F] α) *
      ((toAlpoge χ).toIdele (ofFinite (toAlpoge χ).conductorDifferentIdele) : ℂ) =
      evalSignedChar (rayCharPrimFin χ) α
        (FractionalIdeal.mk0 F (finiteConductor0 χ) *
          (TauCeti.HilbertModular.polarizationCoordinateIdeal 1)⁻¹) := by
  set χa := toAlpoge χ; set δ := χa.conductorDifferentIdele; set 𝔣 := finiteConductor0 χ
  set 𝔡Inv := TauCeti.HilbertModular.polarizationCoordinateIdeal (1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  have hcond : χa.conductor = 𝔣.1 := toAlpoge_conductor_eq χ
  have hfd : FractionalIdeal.mk0 F 𝔣 * 𝔡Inv⁻¹ = GroundTheory.Global.IdeleGroup.toFractionalIdeal (ofFinite δ) := by
    rw [χa.toFractionalIdeal_conductorDifferentIdele, show 𝔡Inv = differentUnit⁻¹ from polarization_one_eq_inv_differentUnit, inv_inv]
    congr 1; exact Units.ext (by simp [idealUnit, hcond])
  have hχp : ∀ y : GroundTheory.Global.IdeleGroup F, (χa.toIdele y : ℂ) =
      ((HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔣) (rayCharPrimFin χ)
        (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) y) : ℂˣ) : ℂ) :=
    fun y ↦ congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦
      f (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 F) F) y)) (hecke_primFin χ).symm
  have htoF : ∀ y : GroundTheory.Global.IdeleGroup F, GroundTheory.Global.IdeleGroup.toFractionalIdeal y =
      IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal (NumberField.IdeleGroup.toFiniteIdele (𝓞 F) F y) := fun y ↦
    GroundTheory.Global.fractionalIdealUnits_eq_iff.mpr fun v ↦ by
      rw [GroundTheory.Global.IdeleGroup.count_toFractionalIdeal,
        IsDedekindDomain.FiniteAdeleRing.count_coe_toFractionalIdeal,
        IsDedekindDomain.FiniteAdeleRing.adicOrd_def, GroundTheory.Global.IdeleGroup.ord,
        NumberField.IdeleGroup.coe_toFiniteIdele]
  by_cases hα0 : α = 0
  · subst hα0; rw [map_zero, mul_zero, evalSignedChar, dite_eq_left rfl]
    by_cases h𝔣1 : 𝔣 = 1
    · rw [ite_eq_left h𝔣1]
      have htop : χa.conductor = ⊤ := hcond.trans (h𝔣1 ▸ Ideal.one_eq_top)
      have hft0 : χa.finiteTestFun 0 = 1 := finprod_eq_one_of_forall_eq_one fun v ↦
        χa.finiteTest_eq_one (fun hd ↦ v.isPrime.ne_top (top_le_iff.mp (htop ▸ Ideal.le_of_dvd hd))) (by simp)
      have hmem : ofFinite δ ∈ ideleCongrOneSubgroup (narrowRayModulus 𝔣) :=
        mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v hv ↦ absurd (top_le_iff.mp (Ideal.le_of_dvd
            (by change v.asIdeal ∣ 𝔣.1 at hv; rwa [h𝔣1, OneMemClass.coe_one, Ideal.one_eq_top] at hv))) v.isPrime.ne_top,
          fun w _ ↦ by rw [show (w.1.ideleInfiniteCoord (ofFinite δ) : w.1.Completion) = 1 from by rw [InfinitePlace.coe_ideleInfiniteCoord]; rfl, map_one]; exact one_pos⟩
      have hI : FractionalIdeal.mk0 F 𝔣 * 𝔡Inv⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔣) := by
        rw [hfd, htoF]; exact toFractionalIdeal_toFiniteIdele_mem_idealsPrimeTo hmem
      rw [hft0, one_mul, hχp, charOnFracIdeal, dite_eq_left hI, HeckeCharacter.ofRayClassCharacter_apply,
        QuotientGroup.mk'_apply, rayClassQuotient_mk_of_mem hmem]
      exact congrArg (fun x ↦ ((rayCharPrimFin χ) (rayClassMk (narrowRayModulus 𝔣) x) : ℂ))
        (Subtype.ext ((htoF _).symm.trans hfd.symm))
    · rw [ite_eq_right h𝔣1]
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ fun ht ↦ h𝔣1 (Subtype.ext ((hcond.symm.trans ht).trans Ideal.one_eq_top.symm))
      rw [χa.finiteTestFun_eq_zero_of_dvd (v := ⟨M, hM.isPrime, fun hb ↦ χa.conductor_ne_bot (bot_unique (hb ▸ hle))⟩) (Ideal.dvd_iff_le.mpr hle) (by simp), zero_mul]
  · set αu : Fˣ := Units.mk0 α hα0; set αf := toFinite F (diagonal F αu); set b := δ * αf
    have hsplit : (χa.toIdele (ofFinite δ) : ℂ) = (χa.toIdele (ofFinite b) : ℂ) *
        (χa.toIdele (ofInfinite (toInfinite F (diagonal F αu))) : ℂ) := by
      rw [← Circle.coe_mul]; congr 1
      have hdiag := χa.toIdele_diagonal αu
      rw [← GroundTheory.Global.IdeleGroup.ofFinite_mul_ofInfinite (diagonal F αu), map_mul] at hdiag
      have hmul := congrArg (χa.toIdele (ofFinite δ) * ·) hdiag.symm
      rw [mul_one, ← mul_assoc, ← map_mul χa.toIdele, ← map_mul ofFinite] at hmul; exact hmul
    set J : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toPrincipalIdeal (𝓞 F) F αu * (FractionalIdeal.mk0 F 𝔣 * 𝔡Inv⁻¹)
    have hJb : GroundTheory.Global.IdeleGroup.toFractionalIdeal (ofFinite b) = J := by
      have hdiagf : GroundTheory.Global.IdeleGroup.toFractionalIdeal (ofFinite αf) = toPrincipalIdeal (𝓞 F) F αu := by
        rw [← GroundTheory.Global.IdeleGroup.toFractionalIdeal_diagonal αu]
        exact GroundTheory.Global.IdeleGroup.toFractionalIdeal_eq_iff.mpr fun v ↦ by rw [GroundTheory.Global.IdeleGroup.count_toFractionalIdeal]; rfl
      rw [map_mul, map_mul, hdiagf, ← hfd, mul_comm]
    have hpos : ∀ v, 0 ≤ GroundTheory.Global.IdeleGroup.ord v (ofFinite b) := fun v ↦ by
      rw [← GroundTheory.Global.IdeleGroup.count_toFractionalIdeal, hJb]
      have hv := FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hα0)
        (FractionalIdeal.spanSingleton_le_iff_mem.mpr hα)
      rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _),
        Units.val_inv_eq_inv_val, FractionalIdeal.count_inv] at hv
      rw [Units.val_mul, Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)),
        FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val, FractionalIdeal.count_inv,
        coe_toPrincipalIdeal, Units.val_mk0]; linarith
    have hftb := χa.finiteTestFun_mul_toIdele b; rw [ite_eq_left hpos] at hftb
    set J₀ := GroundTheory.Global.idealOfExponents (GroundTheory.Global.IdeleGroup.ordFinsupp F (ofFinite b))
    have hJ₀_ne : J₀ ≠ ⊥ := GroundTheory.Global.HeckeCharacter.idealOfExponents_ne_bot hpos
    have hJ₀_coe : (J₀ : FractionalIdeal (𝓞 F)⁰ F) = (J : FractionalIdeal (𝓞 F)⁰ F) := by
      have : idealUnit J₀ hJ₀_ne = J := GroundTheory.Global.fractionalIdealUnits_eq_iff.mpr fun v ↦ by
        rw [show (idealUnit J₀ hJ₀_ne : FractionalIdeal (𝓞 F)⁰ F) = J₀ from rfl,
          GroundTheory.Global.HeckeCharacter.count_idealOfExponents hpos v, ← hJb,
          GroundTheory.Global.IdeleGroup.count_toFractionalIdeal]; rfl
      exact congrArg Units.val this
    have hcoeff : χa.coeff J₀ = charOnFracIdeal (rayCharPrimFin χ) J := by
      by_cases hJmem : J ∈ idealsPrimeTo (narrowRayModulus 𝔣)
      · have hJprime : J ∈ GroundTheory.Global.idealsPrimeTo χa.conductor := fun v hv ↦
          TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hJmem v ((Modulus.mem_support_iff (narrowRayModulus 𝔣) v).mpr (show v.asIdeal ∣ 𝔣.1 from hcond ▸ hv))
        have hcop : IsCoprime J₀ χa.conductor := GroundTheory.Global.HeckeCharacter.isCoprime_of_count_eq_zero χa.conductor_ne_bot hJ₀_ne fun v hv ↦ hJ₀_coe ▸ hJprime v hv
        obtain ⟨y, hy_ptl, hy_frac⟩ := GroundTheory.Global.IdeleGroup.exists_mem_primeToLevel hJprime
        have hymem : y ∈ ideleCongrOneSubgroup (narrowRayModulus 𝔣) := by
          obtain ⟨hyinf, hyfin⟩ := GroundTheory.Global.IdeleGroup.mem_primeToLevel.mp hy_ptl
          refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v hv ↦ ?_, fun w _ ↦ ?_⟩
          · have hexp : (narrowRayModulus 𝔣).exponent v = multiplicity v.asIdeal χa.conductor := by
              rw [Modulus.exponent_def, hcond, ← Int.natCast_inj]
              change ((Associates.mk v.asIdeal).count (Associates.mk 𝔣.1).factors : ℤ) = _
              rw [← FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔣.2),
                GroundTheory.Global.count_coeIdeal_eq_multiplicity v (nonZeroDivisors.ne_zero 𝔣.2)]
            rw [hexp, HeightOneSpectrum.coe_ideleFiniteCoord]; exact (hyfin v (hcond.symm ▸ hv)).2
          · rw [show (w.1.ideleInfiniteCoord y : w.1.Completion) = 1 from by
              rw [InfinitePlace.coe_ideleInfiniteCoord]; exact congrArg (fun u : (InfiniteAdeleRing F)ˣ ↦ (u : InfiniteAdeleRing F) w.1) hyinf, map_one]; exact one_pos
        rw [χa.coeff_of_mem ⟨hJ₀_ne, hcop⟩, show (⟨idealUnit J₀ hJ₀_ne, _⟩ : GroundTheory.Global.idealsPrimeTo χa.conductor) = ⟨J, hJprime⟩ from Subtype.ext (Units.ext hJ₀_coe),
          χa.idealCharacter_apply hy_ptl ⟨J, hJprime⟩ hy_frac, hχp y, charOnFracIdeal, dite_eq_left hJmem,
          HeckeCharacter.ofRayClassCharacter_apply, QuotientGroup.mk'_apply, rayClassQuotient_mk_of_mem hymem]
        exact congrArg (fun x ↦ ((rayCharPrimFin χ) (rayClassMk (narrowRayModulus 𝔣) x) : ℂ)) (Subtype.ext ((htoF y).symm.trans hy_frac))
      · rw [charOnFracIdeal, dite_eq_right hJmem]
        exact χa.coeff_of_not fun h ↦ hJmem (TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
          rw [← hJ₀_coe]; exact (FractionalIdeal.count_coeIdeal_eq_zero_iff hJ₀_ne).mpr fun hd ↦
            v.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp h.2) ▸
              sup_le (Ideal.le_of_dvd hd) (Ideal.le_of_dvd (hcond.symm ▸ (Modulus.mem_support_iff (narrowRayModulus 𝔣) v).mp hv)))))
    have hinf : (χa.toIdele (ofInfinite (toInfinite F (diagonal F αu))) : ℂ) =
        ∏ w : {w : InfinitePlace F // w.IsReal}, if 0 < realEmb w.1 α then (1 : ℂ) else (-1 : ℂ) ^ (charSign (rayCharPrimFin χ) w).val := by
      rw [χa.toIdele_ofInfinite]; change Circle.coeHom (∏ w : InfinitePlace F, _) = _; rw [map_prod]
      refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv NumberField.IsTotallyReal.isReal).symm _ _ fun w ↦ ?_
      have hp := toAlpoge_infiniteParams_eq χ w; have hw := NumberField.IsTotallyReal.isReal w
      change (χa.infiniteComponent w _ : ℂ) = _
      rw [χa.infiniteComponent_eq, show χa.infiniteWeight w = ((charSign χ ⟨w, hw⟩).val : ℤ) from congrArg Prod.fst hp,
        show χa.infiniteTau w = 0 from congrArg Prod.snd hp, ofReal_zero, zero_mul, cpow_zero, mul_one, zpow_natCast,
        ← extensionEmbeddingOfIsReal_apply hw]
      have hre : extensionEmbeddingOfIsReal hw ((GroundTheory.Global.IdeleGroup.infiniteComponent w (toInfinite F (diagonal F αu)) : w.Completion)) = realEmb w α :=
        Complex.ofReal_injective (by
          change (extensionEmbeddingOfIsReal hw (algebraMap F w.Completion α) : ℂ) = (realEmb w α : ℂ)
          rw [InfinitePlace.Completion.algebraMap_apply_eq_coe, extensionEmbeddingOfIsReal_apply,
            InfinitePlace.Completion.extensionEmbedding_coe, realEmb, InfinitePlace.embedding_of_isReal_apply]
          rfl)
      have hn : ‖(GroundTheory.Global.IdeleGroup.infiniteComponent w (toInfinite F (diagonal F αu)) : w.Completion)‖ = |realEmb w α| := by
        rw [← Real.norm_eq_abs, ← hre]; exact ((isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero (map_zero _) _).symm
      rw [hre, hn]
      change _ = if 0 < realEmb w α then (1 : ℂ) else (-1 : ℂ) ^ (charSign (rayCharPrimFin χ) ⟨w, hw⟩).val
      have hsp : charSign (rayCharPrimFin χ) ⟨w, hw⟩ = charSign χ ⟨w, hw⟩ := by
        have hof : HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔣) (rayCharPrimFin χ) = HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔫) χ := by
          ext c; exact congrArg (fun f : NumberField.HeckeCharacter (𝓞 F) F ↦ f c) (hecke_primFin χ)
        change (HeckeCharacter.ofRayClassCharacter (narrowRayModulus 𝔣) (rayCharPrimFin χ)).infinityType.realParity ⟨w, hw⟩ = _
        rw [hof]; rfl
      rw [hsp]
      rcases lt_or_gt_of_ne ((map_ne_zero (realEmb w)).mpr hα0) with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le), abs_of_neg hlt, ofReal_neg, div_neg, div_self (ofReal_ne_zero.mpr hlt.ne)]
      · rw [ite_eq_left hgt, abs_of_pos hgt, div_self (ofReal_ne_zero.mpr hgt.ne'), one_pow]
    rw [evalSignedChar, dite_eq_right hα0, show (δ : 𝔸ᶠ[F]) * algebraMap F 𝔸ᶠ[F] α = b from rfl,
      hsplit, ← mul_assoc, hftb, hcoeff, hinf, mul_comm]

end TotallyReal

end Lib.HilbertModularForms
