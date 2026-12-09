module

public import Lib.HilbertModularForms.Analytic.Adelic
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
import Lib.HilbertModularForms.Analytic.HalfSpace
import Lib.TateThesis.Adele.Approximation
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IdealExtension

/-! # Finite adele and ideal bridge for number fields `[F : ℚ] = 1` -/
@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open TauCeti TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

lemma idealMapNeZero {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B]
    [IsDedekindDomain B] (e : A ≃+* B) {I : Ideal A} (hI : I ∈ (Ideal A)⁰) :
    I.map e.toRingHom ∈ (Ideal B)⁰ :=
  mem_nonZeroDivisors_iff_ne_zero.mpr fun h ↦
    nonZeroDivisors.ne_zero hI <| Ideal.ext fun x ↦
      ⟨fun hx ↦ by
        have h0 : e x = 0 := Ideal.mem_bot.mp
          (by rw [← Ideal.zero_eq_bot, ← h]; exact Ideal.mem_map_of_mem e.toRingHom hx)
        rw [Ideal.zero_eq_bot, Ideal.mem_bot]
        exact e.injective (h0.trans (map_zero e).symm),
       fun hx ↦ by rw [Ideal.zero_eq_bot, Ideal.mem_bot] at hx; rw [hx]; exact zero_mem _⟩

private lemma adeleFromRat (F : Type) [Field F] [NumberField F] (eO : 𝓞 F ≃+* 𝓞 ℚ)
    (heO : ∀ a : 𝓞 ℚ, ((eO.symm a : 𝓞 F) : F) = algebraMap ℚ F (a : ℚ)) :
    ∃ fA : 𝔸ᶠ[𝓞 ℚ, ℚ] →+* 𝔸ᶠ[𝓞 F, F],
      Continuous fA ∧
      (∀ q : ℚ, fA (algebraMap ℚ _ q) = algebraMap F _ (algebraMap ℚ F q)) ∧
      (∀ {a}, a ∈ integralAdeles (𝓞 ℚ) ℚ → fA a ∈ integralAdeles (𝓞 F) F) := by
  let : Algebra (𝓞 ℚ) (𝓞 F) := eO.symm.toRingHom.toAlgebra
  let : Algebra (𝓞 ℚ) F := ((algebraMap ℚ F).comp (algebraMap (𝓞 ℚ) ℚ)).toAlgebra
  have : Algebra.IsIntegral (𝓞 ℚ) (𝓞 F) :=
    ⟨fun x ↦ ⟨Polynomial.X - Polynomial.C (eO x), Polynomial.monic_X_sub_C _,
      by simp [RingHom.algebraMap_toAlgebra]⟩⟩
  have : IsScalarTower (𝓞 ℚ) ℚ F :=
    ⟨fun r q x ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_assoc]⟩
  have : IsScalarTower (𝓞 ℚ) (𝓞 F) F :=
    ⟨fun r x y ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, heO r, mul_assoc]⟩
  refine ⟨finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F,
    continuous_finiteAdeleExtension (𝓞 ℚ) ℚ (𝓞 F) F,
    finiteAdeleExtension_algebraMap (𝓞 ℚ) ℚ (𝓞 F) F, fun {a} ha ↦ ?_⟩
  refine FiniteAdeleRing.mem_integralAdeles.mpr fun w ↦ ?_
  rw [IsDedekindDomain.finiteAdeleExtension_apply]
  exact HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers ℚ F
    (w.under (𝓞 ℚ)) w ⟨a (w.under (𝓞 ℚ)), FiniteAdeleRing.mem_integralAdeles.mp ha (w.under (𝓞 ℚ))⟩

private lemma adeleToRat (F : Type) [Field F] [NumberField F] (e : F ≃+* ℚ) (eO : 𝓞 F ≃+* 𝓞 ℚ)
    (heO : ∀ a : 𝓞 F, (eO a : ℚ) = e (a : F)) :
    ∃ (gA : 𝔸ᶠ[𝓞 F, F] →+* 𝔸ᶠ[𝓞 ℚ, ℚ]) (ext : FractionalIdeal (𝓞 F)⁰ F →+* FractionalIdeal (𝓞 ℚ)⁰ ℚ),
      Continuous gA ∧
      (∀ x : F, gA (algebraMap F _ x) = algebraMap ℚ _ (e x)) ∧
      (∀ {a}, a ∈ integralAdeles (𝓞 F) F → gA a ∈ integralAdeles (𝓞 ℚ) ℚ) ∧
      (∀ u : (𝔸ᶠ[𝓞 F, F])ˣ,
        toFractionalIdeal (Units.map gA.toMonoidHom u) = Units.map ext.toMonoidHom (toFractionalIdeal u)) ∧
      (∀ (I : FractionalIdeal (𝓞 F)⁰ F) (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 F)),
        w.asIdeal = v.asIdeal.comap eO.toRingHom →
          ∃ m : ℤ, FractionalIdeal.count ℚ v (ext I) = m * FractionalIdeal.count F w I) ∧
      (∀ (v : HeightOneSpectrum (𝓞 ℚ)) (x : 𝔸ᶠ[𝓞 F, F]),
        (∀ w : HeightOneSpectrum (𝓞 F), w.asIdeal = v.asIdeal.comap eO.toRingHom → x w = 1) →
          gA x v = 1) := by
  let : Algebra (𝓞 F) (𝓞 ℚ) := eO.toRingHom.toAlgebra
  let : Algebra F ℚ := e.toRingHom.toAlgebra
  let : Algebra (𝓞 F) ℚ := (e.toRingHom.comp (algebraMap (𝓞 F) F)).toAlgebra
  have : Algebra.IsIntegral (𝓞 F) (𝓞 ℚ) :=
    ⟨fun x ↦ ⟨Polynomial.X - Polynomial.C (eO.symm x), Polynomial.monic_X_sub_C _,
      by simp [RingHom.algebraMap_toAlgebra]⟩⟩
  have : IsScalarTower (𝓞 F) F ℚ :=
    ⟨fun r x y ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_assoc]⟩
  have : IsScalarTower (𝓞 F) (𝓞 ℚ) ℚ :=
    ⟨fun r x y ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, heO r, mul_assoc]⟩
  have : Module.IsTorsionFree (𝓞 F) (𝓞 ℚ) :=
    eO.symm.injective.moduleIsTorsionFree eO.symm.toAddMonoidHom
      fun c x ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  have hw_under (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 F))
      (hw : w.asIdeal = v.asIdeal.comap eO.toRingHom) : w = v.under (𝓞 F) :=
    HeightOneSpectrum.asIdeal_injective
      (by simp [HeightOneSpectrum.under_asIdeal, Ideal.under_def, RingHom.algebraMap_toAlgebra, hw])
  refine ⟨finiteAdeleExtension (𝓞 F) F (𝓞 ℚ) ℚ, FractionalIdeal.extendedHom ℚ (𝓞 ℚ),
    continuous_finiteAdeleExtension (𝓞 F) F (𝓞 ℚ) ℚ,
    finiteAdeleExtension_algebraMap (𝓞 F) F (𝓞 ℚ) ℚ, fun {a} ha ↦ ?_,
    fun u ↦ toFractionalIdeal_unitsMap_finiteAdeleExtension u, fun I v w hw ↦ ?_, fun v x hx ↦ ?_⟩
  · refine FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_
    rw [IsDedekindDomain.finiteAdeleExtension_apply]
    exact HeightOneSpectrum.adicCompletionExtension_mem_adicCompletionIntegers F ℚ
      (v.under (𝓞 F)) v ⟨a (v.under (𝓞 F)), FiniteAdeleRing.mem_integralAdeles.mp ha (v.under (𝓞 F))⟩
  · obtain rfl := hw_under v w hw
    exact ⟨_, by rw [FractionalIdeal.extendedHom'_apply, FractionalIdeal.count_extended]⟩
  · rw [IsDedekindDomain.finiteAdeleExtension_apply,
      hx (v.under (𝓞 F)) (by simp [HeightOneSpectrum.under_asIdeal, Ideal.under_def,
        RingHom.algebraMap_toAlgebra]), map_one]

lemma exists_finrank_one_adeles (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (e : F ≃+* ℚ) (eO : 𝓞 F ≃+* 𝓞 ℚ) (heO : ∀ a : 𝓞 F, (eO a : ℚ) = e (a : F)) :
    ∃ (eA : 𝔸ᶠ[𝓞 F, F] ≃+* 𝔸ᶠ[𝓞 ℚ, ℚ]),
      (∀ x : F, eA (algebraMap F _ x) = algebraMap ℚ _ (e x)) ∧
      (∀ x : 𝔸ᶠ[𝓞 F, F], eA x ∈ integralAdeles (𝓞 ℚ) ℚ ↔ x ∈ integralAdeles (𝓞 F) F) ∧
      Subsingleton (NarrowClassGroup F) ∧
      (∀ (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)),
        let 𝔫ℚ : (Ideal (𝓞 ℚ))⁰ := ⟨𝔫.1.map eO.toRingHom, idealMapNeZero eO 𝔫.2⟩
        ∃ (𝔞ℚ : idealsPrimeTo (narrowRayModulus 𝔫ℚ)),
          (scalarGL (Units.map eA.toMonoidHom (primeToIdele 𝔫 𝔞) *
            (primeToIdele 𝔫ℚ 𝔞ℚ)⁻¹) : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) ∈ K1 𝔫ℚ) := by
  have he_symm (q : ℚ) : e.symm q = algebraMap ℚ F q := e.injective (by simp [map_ratCast])
  have heO_symm (a : 𝓞 ℚ) : ((eO.symm a : 𝓞 F) : F) = algebraMap ℚ F (a : ℚ) := by
    rw [← he_symm]
    exact e.injective (by rw [← heO (eO.symm a), eO.apply_symm_apply, e.apply_symm_apply])
  obtain ⟨fA, hfA_cont, hfA_alg, hfA_int⟩ := adeleFromRat F eO heO_symm
  obtain ⟨gA, extI, hgA_cont, hgA_alg, hgA_int, hfrac, hcount, hone⟩ := adeleToRat F e eO heO
  have hgf : gA.comp fA = RingHom.id _ := DFunLike.coe_injective <|
    (FiniteAdeleRing.denseRange_algebraMap (𝓞 ℚ) ℚ).equalizer (hgA_cont.comp hfA_cont)
      continuous_id (funext fun q ↦ by simp [hfA_alg, hgA_alg, ← he_symm])
  have hfg : fA.comp gA = RingHom.id _ := DFunLike.coe_injective <|
    (FiniteAdeleRing.denseRange_algebraMap (𝓞 F) F).equalizer (hfA_cont.comp hgA_cont)
      continuous_id (funext fun x ↦ by simp [hfA_alg, hgA_alg, ← he_symm, e.symm_apply_apply])
  let eA : 𝔸ᶠ[𝓞 F, F] ≃+* 𝔸ᶠ[𝓞 ℚ, ℚ] :=
    { gA with
      invFun := fA
      left_inv := fun x ↦ DFunLike.congr_fun hfg x
      right_inv := fun q ↦ DFunLike.congr_fun hgf q }
  let : Subsingleton (ClassGroup (𝓞 ℚ)) :=
    Fintype.card_le_one_iff_subsingleton.mp (by change NumberField.classNumber ℚ ≤ 1; rw [Rat.classNumber_eq])
  have hclass : Subsingleton (ClassGroup (𝓞 F)) := (ClassGroup.mulEquiv eO).injective.subsingleton
  have hsub_nc : Subsingleton (NarrowClassGroup F) := ⟨fun a b ↦ by
    have hone_nc (c : NarrowClassGroup F) : c = 1 := by
      have hker : c ∈ MonoidHom.ker (NarrowClassGroup.toClassGroup (K := F)) := by
        rw [MonoidHom.mem_ker]
        exact Subsingleton.elim _ _
      rw [NarrowClassGroup.toClassGroup_ker] at hker
      obtain ⟨x, rfl⟩ := hker
      rcases lt_trichotomy (e (x : F)) 0 with hneg | h0 | hpos
      · rw [← NarrowClassGroup.mkPrincipal_neg]
        refine NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive
          (NumberField.isTotallyPositive_iff.mpr fun w hw ↦ ?_)
        have hrw : realEmb w (-(x : F)) = (-(e (x : F)) : ℝ) := by
          rw [map_neg, show (x : F) = algebraMap ℚ F (e (x : F)) from
            (he_symm _ ▸ e.symm_apply_apply _).symm]
          simp [realEmb, map_ratCast]
        change 0 < realEmb w (↑(-x))
        rw [Units.val_neg, hrw]
        exact_mod_cast neg_pos.mpr hneg
      · exact absurd (e.injective (h0.trans (map_zero _).symm)) x.ne_zero
      · refine NarrowClassGroup.mkPrincipal_eq_one_of_isTotallyPositive
          (NumberField.isTotallyPositive_iff.mpr fun w hw ↦ ?_)
        have hrw : realEmb w (x : F) = (e (x : F) : ℝ) := by
          rw [show (x : F) = algebraMap ℚ F (e (x : F)) from
            (he_symm _ ▸ e.symm_apply_apply _).symm]
          simp [realEmb, map_ratCast]
        change 0 < realEmb w (x : F)
        rw [hrw]
        exact_mod_cast hpos
    rw [hone_nc a, hone_nc b]⟩
  refine ⟨eA, hgA_alg, fun x ↦ ⟨fun hx ↦ by
    have h1 := hfA_int hx
    rwa [show fA (eA x) = x from DFunLike.congr_fun hfg x] at h1, fun hx ↦ hgA_int hx⟩,
    hsub_nc, fun 𝔫 𝔞 ↦ ?_⟩
  let 𝔫ℚ : (Ideal (𝓞 ℚ))⁰ := ⟨𝔫.1.map eO.toRingHom, idealMapNeZero eO 𝔫.2⟩
  let 𝔞ℚ_u : (FractionalIdeal (𝓞 ℚ)⁰ ℚ)ˣ := Units.map extI.toMonoidHom 𝔞.1
  have hw_ex (v : HeightOneSpectrum (𝓞 ℚ)) :
      ∃ w : HeightOneSpectrum (𝓞 F), w.asIdeal = v.asIdeal.comap eO.toRingHom :=
    ⟨⟨v.asIdeal.comap eO.toRingHom, v.isPrime.comap _, fun h ↦
      v.ne_bot (Ideal.ext fun y ↦
        ⟨fun hy ↦ by
          have h0 : eO.symm y = 0 := Ideal.mem_bot.mp
            (h ▸ Ideal.mem_comap.mpr (show eO.toRingHom (eO.symm y) ∈ v.asIdeal from
              (eO.apply_symm_apply y).symm ▸ hy))
          rw [Ideal.mem_bot]
          exact eO.symm.injective (h0.trans (map_zero eO.symm).symm),
         fun hy ↦ by rw [Ideal.mem_bot] at hy; rw [hy]; exact zero_mem _⟩)⟩, rfl⟩
  have h𝔞ℚ : 𝔞ℚ_u ∈ idealsPrimeTo (narrowRayModulus 𝔫ℚ) :=
    TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ by
      obtain ⟨w, hw⟩ := hw_ex v
      obtain ⟨m, hm⟩ := hcount 𝔞.1 v w hw
      have hv_dvd : w.asIdeal ∣ 𝔫.1 := Ideal.dvd_iff_le.mpr
        (hw ▸ fun x hx ↦ (Ideal.dvd_iff_le.mp ((Modulus.mem_support_iff (narrowRayModulus 𝔫ℚ) v).mp hv))
          (Ideal.mem_map_of_mem _ hx))
      rw [show (𝔞ℚ_u : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = extI 𝔞.1 from rfl, hm,
        TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp 𝔞.property w
          ((Modulus.mem_support_iff (narrowRayModulus 𝔫) w).mpr hv_dvd), mul_zero]
  let 𝔞ℚ : idealsPrimeTo (narrowRayModulus 𝔫ℚ) := ⟨𝔞ℚ_u, h𝔞ℚ⟩
  let u := Units.map eA.toMonoidHom (primeToIdele 𝔫 𝔞) * (primeToIdele 𝔫ℚ 𝔞ℚ)⁻¹
  have hu_unit : u ∈ integralUnits (𝓞 ℚ) ℚ := (ker_toFractionalIdeal (R := 𝓞 ℚ) (K := ℚ)) ▸
    MonoidHom.mem_ker.mpr (by
      rw [map_mul, map_inv, show eA.toMonoidHom = gA.toMonoidHom from rfl, hfrac (primeToIdele 𝔫 𝔞),
        toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele]
      exact mul_inv_cancel _)
  have hu_int : (u : 𝔸ᶠ[𝓞 ℚ, ℚ]) ∈ integralAdeles (𝓞 ℚ) ℚ :=
    FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers]
      exact (mem_integralUnits_iff.mp hu_unit v).le
  have hu_one : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.asIdeal ∣ 𝔫ℚ.1 → (u : 𝔸ᶠ[𝓞 ℚ, ℚ]) v = 1 :=
    fun v hv ↦ by
      have h1 := hone v (primeToIdele 𝔫 𝔞 : 𝔸ᶠ[𝓞 F, F]) fun w hw ↦
        primeToIdele_apply_eq_one 𝔫 𝔞 (Ideal.dvd_iff_le.mpr
          (hw ▸ fun x hx ↦ (Ideal.dvd_iff_le.mp hv) (Ideal.mem_map_of_mem _ hx)))
      simp [u, eA, h1, primeToIdele_apply_eq_one 𝔫ℚ 𝔞ℚ hv]
  refine ⟨𝔞ℚ, scalarGL_mem_K1_of_sub_one_mem 𝔫ℚ hu_unit ?_⟩
  have h𝔫0 : 𝔫ℚ.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫ℚ.2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫0,
    mem_finiteAdelicIdeal_iff (idealIdele (FractionalIdeal.mk0 ℚ 𝔫ℚ)) (toFractionalIdeal_idealIdele _),
    FiniteAdeleRing.mem_integralAdeles]
  intro v
  rw [FiniteAdeleRing.mul_apply]
  by_cases hv : v.asIdeal ∣ 𝔫ℚ.1
  · have hsub1 : ((u : 𝔸ᶠ[𝓞 ℚ, ℚ]) - 1) v = 0 := by
      rw [FiniteAdeleRing.sub_apply, hu_one v hv, FiniteAdeleRing.one_apply, sub_self]
    change ((↑((idealIdele (FractionalIdeal.mk0 ℚ 𝔫ℚ))⁻¹) : 𝔸ᶠ[𝓞 ℚ, ℚ]) v) *
      (((u : 𝔸ᶠ[𝓞 ℚ, ℚ]) - 1) v) ∈ _
    rw [hsub1, mul_zero]
    exact zero_mem _
  · have hord0 : adicOrd (idealIdele (FractionalIdeal.mk0 ℚ 𝔫ℚ)) v = 0 := by
      rw [← count_coe_toFractionalIdeal, toFractionalIdeal_idealIdele, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff h𝔫0).mpr hv
    have hval1 : Valued.v ((idealIdele (FractionalIdeal.mk0 ℚ 𝔫ℚ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) v) = 1 := by
      rw [← WithZero.exp_log (valued_coe_units_apply_ne_zero _ v), ← neg_neg (WithZero.log _),
        ← adicOrd_def, hord0, neg_zero, WithZero.exp_zero]
    have hmulv : Valued.v ((idealIdele (FractionalIdeal.mk0 ℚ 𝔫ℚ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) v) *
        Valued.v ((↑((idealIdele (FractionalIdeal.mk0 ℚ 𝔫ℚ))⁻¹) : 𝔸ᶠ[𝓞 ℚ, ℚ]) v) = 1 := by
      rw [← Valuation.map_mul, ← FiniteAdeleRing.mul_apply, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, FiniteAdeleRing.one_apply, Valuation.map_one]
    have hvis : Valued.v ((↑((idealIdele (FractionalIdeal.mk0 ℚ 𝔫ℚ))⁻¹) : 𝔸ᶠ[𝓞 ℚ, ℚ]) v) = 1 := by
      rwa [hval1, one_mul] at hmulv
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, Valuation.map_mul, hvis, one_mul,
      ← HeightOneSpectrum.mem_adicCompletionIntegers]
    exact FiniteAdeleRing.mem_integralAdeles.mp (sub_mem hu_int (one_mem _)) v

end Lib.HilbertModularForms.Geometry.Engine
