module

public import Lib.HilbertModularForms.Silliman.PIDRetraction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# General Galois Trace Descent for `formsOverChar` and `cuspFormsOverChar` (`FT4`)

Provides:
1. `exists_complex_extension_of_finite_injective`: extends any `φ : R →+* ℂ` along a finite
   injective ring extension `R →+* R'` via Lying-Over and `IsAlgClosed.lift`.
2. `QExpansion_mapLinear_mem_cuspFormsOverChar_of_trace_general` and
   `QExpansion_mapLinear_mem_formsOverChar_of_trace_general`: trace descent of `cuspFormsOverChar`
   and `formsOverChar` with ZERO `diamondIntegralCuspStable` and ZERO `ω`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Lib.HilbertModularForms Lib.BrumerStark Lib.HilbertModularForms.Silliman
open scoped nonZeroDivisors NumberField

section TraceDescentGeneral

/-- Lying-Over + `IsAlgClosed.lift`: extends any `φ : R →+* ℂ` along an injective finite
ring extension `R →+* R'` to `φ̃ : R' →+* ℂ` satisfying `φ̃.comp (algebraMap R R') = φ`. -/
theorem exists_complex_extension_of_finite_injective
    {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    (hinj : Function.Injective (algebraMap R R')) (hfin : Module.Finite R R')
    (φ : R →+* ℂ) :
    ∃ φtilde : R' →+* ℂ, φtilde.comp (algebraMap R R') = φ := by
  classical
  have hint_R : Algebra.IsIntegral R R' := Algebra.IsIntegral.of_finite R R'
  let P0 : Ideal R := RingHom.ker φ
  have hP0 : P0.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨P1, _, hP1_prime, hP1_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P0 (⊥ : Ideal R')
      (by simp [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj])
  have hP1_over : P1.comap (algebraMap R R') = P0 := hP1_under
  let A := R ⧸ P0
  let B := R' ⧸ P1
  have : IsDomain A := Ideal.Quotient.isDomain P0
  have : IsDomain B := Ideal.Quotient.isDomain P1
  let ιAB : A →+* B := Ideal.quotientMap P1 (algebraMap R R') (le_of_eq hP1_over.symm)
  have hιAB_inj : Function.Injective ιAB := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk P1 (algebraMap R R' r) = 0 at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, hP1_over] at ha
    exact ha
  let φA : A →+* ℂ := RingHom.kerLift φ
  have hφA_inj : Function.Injective φA := RingHom.kerLift_injective φ
  let KA := FractionRing A
  let KB := FractionRing B
  let φKA : KA →+* ℂ := IsFractionRing.lift hφA_inj
  let fKAB : KA →+* KB := IsFractionRing.map (A := A) (B := B) hιAB_inj
  let : Algebra A B := RingHom.toAlgebra ιAB
  let : Algebra KA KB := RingHom.toAlgebra fKAB
  let : Algebra KA ℂ := RingHom.toAlgebra φKA
  have hcomp_AB : fKAB.comp (algebraMap A KA) = (algebraMap B KB).comp ιAB :=
    RingHom.ext fun x ↦ IsLocalization.map_eq (M := A⁰) (T := B⁰)
      (fun a ha ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
        nonZeroDivisors.ne_zero ha (hιAB_inj (by simpa using h0))) x
  have : Module.IsTorsionFree KA KB := ⟨fun r hr m₁ m₂ hm ↦ by
    change fKAB r * m₁ = fKAB r * m₂ at hm
    rcases eq_or_ne (fKAB r) 0 with hr0 | hr0
    · have r0 : r = 0 := fKAB.injective (hr0.trans (map_zero fKAB).symm)
      have h01 : (0 : KA) = 1 := hr.left (by simp [r0])
      have h01' : (0 : KB) = 1 := by simpa using congrArg fKAB h01
      calc m₁ = 1 * m₁ := (one_mul m₁).symm
        _ = 0 * m₁ := by rw [← h01']
        _ = 0 * m₂ := by simp
        _ = 1 * m₂ := by rw [← h01']
        _ = m₂ := one_mul m₂
    · exact mul_left_cancel₀ hr0 hm⟩
  have : Module.IsTorsionFree KA ℂ := ⟨fun r hr m₁ m₂ hm ↦ by
    change φKA r * m₁ = φKA r * m₂ at hm
    rcases eq_or_ne (φKA r) 0 with hr0 | hr0
    · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) r
      have hb0 : φA b ≠ 0 := fun h ↦ nonZeroDivisors.ne_zero hb (hφA_inj (h.trans (map_zero φA).symm))
      have ha0 : φA a = 0 := by
        have hdiv : φKA (algebraMap A KA a) / φKA (algebraMap A KA b) = 0 := by
          simpa [map_div₀] using hr0
        rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, div_eq_zero_iff] at hdiv
        exact hdiv.resolve_right hb0
      have r0 : algebraMap A KA a / algebraMap A KA b = 0 := by
        rw [hφA_inj (ha0.trans (map_zero φA).symm), map_zero, zero_div]
      have h01 : (0 : KA) = 1 := hr.left (by simp [r0])
      have h01' : (0 : ℂ) = 1 := by simpa using congrArg φKA h01
      exact absurd h01' zero_ne_one
    · exact mul_left_cancel₀ hr0 hm⟩
  have hIsInt_AB : Algebra.IsIntegral A B := by
    refine ⟨fun b ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨q, hqmon, hqx⟩ := hint_R.isIntegral x
    refine ⟨q.map (Ideal.Quotient.mk P0), hqmon.map _, ?_⟩
    have hcompP : (algebraMap A B).comp (Ideal.Quotient.mk P0) =
        (Ideal.Quotient.mk P1).comp (algebraMap R R') := rfl
    rw [Polynomial.eval₂_map, hcompP]
    simpa [Polynomial.hom_eval₂] using congrArg (Ideal.Quotient.mk P1) hqx
  have : Algebra.IsAlgebraic KA KB := by
    rw [Algebra.isAlgebraic_def]
    intro y
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    have halg : ∀ d : B, IsAlgebraic KA (algebraMap B KB d) := fun d ↦ by
      obtain ⟨q, hqmon, hqd⟩ := hIsInt_AB.isIntegral (R := A) d
      refine ⟨q.map (algebraMap A KA), (hqmon.map _).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      change Polynomial.eval₂ (fKAB.comp (algebraMap A KA)) (algebraMap B KB d) q = 0
      rw [hcomp_AB, ← Polynomial.hom_eval₂]
      change algebraMap B KB (Polynomial.eval₂ (algebraMap A B) d q) = 0
      rw [hqd, map_zero]
    exact (halg a).mul (halg b).inv
  let embKB : KB →ₐ[KA] ℂ := IsAlgClosed.lift (R := KA) (S := KB) (M := ℂ)
  let φtilde : R' →+* ℂ := embKB.toRingHom.comp ((algebraMap B KB).comp (Ideal.Quotient.mk P1))
  refine ⟨φtilde, RingHom.ext fun r ↦ ?_⟩
  dsimp only [φtilde, RingHom.comp_apply, AlgHom.toRingHom_eq_coe]
  have h1 : Ideal.Quotient.mk P1 (algebraMap R R' r) = ιAB (Ideal.Quotient.mk P0 r) := rfl
  rw [h1, ← RingHom.comp_apply (algebraMap B KB) ιAB, ← hcomp_AB, RingHom.comp_apply]
  change embKB (algebraMap KA KB (algebraMap A KA (Ideal.Quotient.mk P0 r))) = φ r
  rw [embKB.commutes]
  change φKA (algebraMap A KA (Ideal.Quotient.mk P0 r)) = φ r
  rw [IsFractionRing.lift_algebraMap]
  rfl

private lemma map_mapLinear_eq_sum_of_trace
    {F : Type} [Field F] [NumberField F] {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    {Gal : Type*} [Fintype Gal] (act : Gal → (R' ≃+* R'))
    (πL : R' →ₗ[R] R) (tR : R')
    (htrace : ∀ x : R', algebraMap R R' (πL x) = ∑ σ : Gal, act σ (tR * x))
    (φ : R →+* ℂ) (φtilde : R' →+* ℂ) (hφtilde : φtilde.comp (algebraMap R R') = φ)
    (Fk' : QExpansion F R') :
    QExpansion.map φ (QExpansion.mapLinear πL Fk') =
      ∑ σ : Gal, (φtilde (act σ tR)) • QExpansion.map (φtilde.comp (act σ).toRingHom) Fk' := by
  have hcoeff_eq : ∀ x : R', φ (πL x) =
      ∑ σ : Gal, φtilde (act σ tR) * (φtilde.comp (act σ).toRingHom) x := fun x ↦ by
    rw [← hφtilde, RingHom.comp_apply, htrace x]
    change φtilde.toAddMonoidHom (∑ σ : Gal, act σ (tR * x)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change φtilde (act σ (tR * x)) = φtilde (act σ tR) * φtilde (act σ x)
    rw [map_mul, map_mul]
  ext 𝔪
  · change φ (πL (Fk'.1 𝔪)) =
      (∑ σ : Gal, φtilde (act σ tR) •
        QExpansion.map (φtilde.comp (act σ).toRingHom) Fk').1 𝔪
    rw [Prod.fst_sum, Finset.sum_apply, hcoeff_eq]
    rfl
  · change φ (πL (Fk'.2 𝔪)) =
      (∑ σ : Gal, φtilde (act σ tR) •
        QExpansion.map (φtilde.comp (act σ).toRingHom) Fk').2 𝔪
    rw [Prod.snd_sum, Finset.sum_apply, hcoeff_eq]
    rfl

/-- General trace descent for `cuspFormsOverChar` along any finite injective `R →+* R'` with
Galois trace retraction `πL : R' →ₗ[R] R`. Zero `diamondIntegralCuspStable`. -/
theorem QExpansion_mapLinear_mem_cuspFormsOverChar_of_trace_general
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    (hinj : Function.Injective (algebraMap R R')) (hfin : Module.Finite R R')
    {Gal : Type*} [Fintype Gal] (act : Gal → (R' ≃+* R'))
    (hact_comm : ∀ (σ : Gal) (r : R), act σ (algebraMap R R' r) = algebraMap R R' r)
    (πL : R' →ₗ[R] R) (tR : R')
    (htrace : ∀ x : R', algebraMap R R' (πL x) = ∑ σ : Gal, act σ (tR * x))
    {ψ : NarrowRayClassGroup 𝔫 →* Rˣ} {Fk' : QExpansion F R'}
    (hFk' : Fk' ∈ cuspFormsOverChar P k 𝔫 R'
      ((Units.map (algebraMap R R').toMonoidHom).comp ψ)) :
    QExpansion.mapLinear πL Fk' ∈ cuspFormsOverChar P k 𝔫 R ψ := by
  classical
  refine ⟨QExpansion_mapLinear_mem_cuspFormsOver P k (K1 𝔫) πL hFk'.1, ?_⟩
  change QExpansion.mapLinear πL Fk' ∈ ⨅ φ : R →+* ℂ,
    Submodule.comap (QExpansion.mapSemilinear φ)
      (qExpImage P k (CuspFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ)))
  rw [Submodule.mem_iInf]
  intro φ
  obtain ⟨φtilde, hφtilde⟩ := exists_complex_extension_of_finite_injective hinj hfin φ
  rw [Submodule.mem_comap]
  change QExpansion.map φ (QExpansion.mapLinear πL Fk') ∈ _
  rw [map_mapLinear_eq_sum_of_trace act πL tR htrace φ φtilde hφtilde Fk']
  refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
  let φσ : R' →+* ℂ := φtilde.comp (act σ).toRingHom
  have hchar_eq : (Units.map φσ.toMonoidHom).comp
      ((Units.map (algebraMap R R').toMonoidHom).comp ψ) =
      (Units.map φ.toMonoidHom).comp ψ := by
    refine MonoidHom.ext fun a ↦ Units.ext ?_
    dsimp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, φσ]
    change φtilde (act σ (algebraMap R R' (ψ a : R))) = φ (ψ a : R)
    rw [hact_comm σ (ψ a : R), ← RingHom.comp_apply φtilde (algebraMap R R'), hφtilde]
  rw [← hchar_eq]
  have hinf : Fk' ∈ ⨅ φ : R' →+* ℂ,
      Submodule.comap (QExpansion.mapSemilinear φ)
        (qExpImage P k (CuspFormsChar k 𝔫
          ((Units.map φ.toMonoidHom).comp
            ((Units.map (algebraMap R R').toMonoidHom).comp ψ)))) := hFk'.2
  rw [Submodule.mem_iInf] at hinf
  exact Submodule.mem_comap.mp (hinf φσ)

/-- General trace descent for `formsOverChar` along any finite injective `R →+* R'` with
Galois trace retraction `πL : R' →ₗ[R] R`. -/
theorem QExpansion_mapLinear_mem_formsOverChar_of_trace_general
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    (hinj : Function.Injective (algebraMap R R')) (hfin : Module.Finite R R')
    {Gal : Type*} [Fintype Gal] (act : Gal → (R' ≃+* R'))
    (hact_comm : ∀ (σ : Gal) (r : R), act σ (algebraMap R R' r) = algebraMap R R' r)
    (πL : R' →ₗ[R] R) (tR : R')
    (htrace : ∀ x : R', algebraMap R R' (πL x) = ∑ σ : Gal, act σ (tR * x))
    {ψ : NarrowRayClassGroup 𝔫 →* Rˣ} {Fk' : QExpansion F R'}
    (hFk' : Fk' ∈ formsOverChar P k 𝔫 R'
      ((Units.map (algebraMap R R').toMonoidHom).comp ψ)) :
    QExpansion.mapLinear πL Fk' ∈ formsOverChar P k 𝔫 R ψ := by
  classical
  refine ⟨QExpansion_mapLinear_mem_formsOver P k (K1 𝔫) πL hFk'.1, ?_⟩
  change QExpansion.mapLinear πL Fk' ∈ ⨅ φ : R →+* ℂ,
    Submodule.comap (QExpansion.mapSemilinear φ)
      (qExpImage P k (ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ)))
  rw [Submodule.mem_iInf]
  intro φ
  obtain ⟨φtilde, hφtilde⟩ := exists_complex_extension_of_finite_injective hinj hfin φ
  rw [Submodule.mem_comap]
  change QExpansion.map φ (QExpansion.mapLinear πL Fk') ∈ _
  rw [map_mapLinear_eq_sum_of_trace act πL tR htrace φ φtilde hφtilde Fk']
  refine Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _ ?_
  let φσ : R' →+* ℂ := φtilde.comp (act σ).toRingHom
  have hchar_eq : (Units.map φσ.toMonoidHom).comp
      ((Units.map (algebraMap R R').toMonoidHom).comp ψ) =
      (Units.map φ.toMonoidHom).comp ψ := by
    refine MonoidHom.ext fun a ↦ Units.ext ?_
    dsimp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe, φσ]
    change φtilde (act σ (algebraMap R R' (ψ a : R))) = φ (ψ a : R)
    rw [hact_comm σ (ψ a : R), ← RingHom.comp_apply φtilde (algebraMap R R'), hφtilde]
  rw [← hchar_eq]
  have hinf : Fk' ∈ ⨅ φ : R' →+* ℂ,
      Submodule.comap (QExpansion.mapSemilinear φ)
        (qExpImage P k (ModularFormsChar k 𝔫
          ((Units.map φ.toMonoidHom).comp
            ((Units.map (algebraMap R R').toMonoidHom).comp ψ)))) := hFk'.2
  rw [Submodule.mem_iInf] at hinf
  exact Submodule.mem_comap.mp (hinf φσ)

end TraceDescentGeneral

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
