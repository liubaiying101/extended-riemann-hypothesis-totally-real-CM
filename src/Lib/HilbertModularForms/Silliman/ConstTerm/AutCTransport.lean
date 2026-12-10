module

public import Lib.HilbertModularForms.Analytic.GroupRing
public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.Adelic.Adeles.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FieldSimp

/-!
# `Aut(ℂ)` Transport Input (`S7AutCTransportInput`) and `HPosProp`

Defines the interfaces for `Aut(ℂ)`-equivariant transport of Hilbert modular forms:
1. `HPosProp F p 𝔫`: the positive-norm unit condition
   `∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)`.
2. `ComplexAutExtendProp`: extending algebraic-domain embeddings `A →+* ℂ` to `τ : ℂ ≃+* ℂ`.
3. `S7AutCTransportInput p F P 𝔫`: bundles the three transport fields (`exists_complexAut_extend`,
   `exists_autC_form`, `constTermMap_autC`) transporting canonical-`φO` analytic frames to arbitrary
   complex embeddings `φ' : extRing E R →+* ℂ`.
4. `exists_complexAut_cycAway`: unconditionally specializes `ComplexAutExtendProp` to
   `A = CycAway N D`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Polynomial
  TauCeti TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

/-- Positive-norm unit condition at the `p`-part of `𝔫`, required for odd-weight cusp
constant-term signs and stabilizer invariants. -/
abbrev HPosProp (F : Type) [Field F] [NumberField F] (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Prop :=
  ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)

/-- **A1 (`exists_complexAut_extend`):** any two embeddings of an algebraic-over-`ℚ` domain
`A` into `ℂ` (with the first injective and the second having algebraic image) are conjugate
by an automorphism `τ : ℂ ≃+* ℂ`. -/
def ComplexAutExtendProp : Prop :=
  ∀ {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ (FractionRing A)]
    [Algebra.IsAlgebraic ℚ (FractionRing A)]
    (φ₁ φ₂ : A →+* ℂ), Function.Injective φ₁ → (∀ a : A, IsAlgebraic ℚ (φ₂ a)) →
    ∃ τ : ℂ ≃+* ℂ, τ.toRingHom.comp φ₁ = φ₂

/-- **`Aut(ℂ)` Transport Contract (`S7` C1 / R-a):** bundles the exact 3 complex-automorphism
transport properties (A1 `exists_complexAut_extend`, A2 `exists_autC_form`, A3 `constTermMap_autC`)
used to upgrade a canonical-`φO` `S7OLevelAnalyticFrameInput` to all `φ' : extRing E R →+* ℂ`. -/
structure S7AutCTransportInput (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) : Prop where
  exists_complexAut_extend : ComplexAutExtendProp
  exists_autC_form : ∀ (τ : ℂ ≃+* ℂ) {k : ℤ} (_hk : 2 ≤ k)
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F},
    f ∈ ModularFormsChar k 𝔫 χ →
    ∃ fτ ∈ ModularFormsChar k 𝔫 ((Units.map τ.toMonoidHom).comp χ),
      qExp P k fτ = QExpansion.map τ.toRingHom (qExp P k f)
  constTermMap_autC : PrimeToPSquarefreeProp F p 𝔫 →
    ∀ (τ : ℂ ≃+* ℂ) {k : ℤ} (_hk : 3 ≤ k) (_hodd : Odd k)
      (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* ℂˣ) {f fτ : AdelicFn F},
      f ∈ ModularFormsChar k 𝔫
        (ψ₀.comp (TauCeti.GlobalNumberFields.classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) →
      fτ ∈ ModularForms k (K1 𝔫) →
      qExp P k fτ = QExpansion.map τ.toRingHom (qExp P k f) →
      constTermMap P p k 𝔫 fτ = τ ∘ constTermMap P p k 𝔫 f

section CycAwayAut

private theorem isAlgebraic_map_cycAway (N D : ℕ) [NeZero N] [NeZero D]
    (φ : CycAway N D →+* ℂ) (a : CycAway N D) : IsAlgebraic ℚ (φ a) := by
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have : FiniteDimensional ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ (CyclotomicField N ℚ)
  let y : CyclotomicField N ℚ := awayLift D (NeZero.ne D) a
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ ↦ (p.coeff i).pos
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let q : ℤ[X] := ∑ i ∈ p.support, Polynomial.monomial i ((p.coeff i).num * (d / (p.coeff i).den : ℕ))
  have hq_map : q.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * p := by
    conv_rhs => rw [p.as_sum_support]
    rw [Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    congr 1
    have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
    have hdiv : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff i).den_nz
    change (((p.coeff i).num * (d / (p.coeff i).den : ℕ) : ℤ) : ℚ) = (d : ℚ) * p.coeff i
    push_cast
    calc ((p.coeff i).num : ℚ) * ((d / (p.coeff i).den : ℕ) : ℚ)
        = (((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ)) *
            (((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ)) := by
            field_simp
      _ = p.coeff i * (d : ℚ) := by rw [Rat.num_div_den, hdiv]
      _ = (d : ℚ) * p.coeff i := mul_comm _ _
  have hq_map_ne : q.map (Int.castRingHom ℚ) ≠ 0 := by
    rw [hq_map]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hd0) hp0
  have hqa_zero : Polynomial.eval₂ (Int.castRingHom (CycAway N D)) a q = 0 := by
    apply awayLift_injective D (NeZero.ne D)
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (awayLift D (NeZero.ne D)).comp (Int.castRingHom (CycAway N D)) =
        (algebraMap ℚ (CyclotomicField N ℚ)).comp (Int.castRingHom ℚ) :=
      RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.eval₂_map, ← Polynomial.aeval_def, hq_map, map_mul, hp, mul_zero]
  refine ⟨q.map (Int.castRingHom ℚ), hq_map_ne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = φ.comp (Int.castRingHom (CycAway N D)) :=
    RingHom.ext_int _ _
  rw [hcomp, ← Polynomial.hom_eval₂, hqa_zero, map_zero]

/-- Specializes `ComplexAutExtendProp` (A1) unconditionally to `A = CycAway N D` and any
injective `φ₁ : CycAway N D →+* ℂ` (in particular `U.G.ιO`). -/
theorem exists_complexAut_cycAway (hA1 : ComplexAutExtendProp) (N D : ℕ) [NeZero N] [NeZero D]
    (φ₁ φ₂ : CycAway N D →+* ℂ) (hφ₁ : Function.Injective φ₁) :
    ∃ τ : ℂ ≃+* ℂ, τ.toRingHom.comp φ₁ = φ₂ := by
  let : IsDomain (CycAway N D) := isDomain_cycAway N D
  have : CharZero (CycAway N D) := charZero_cycAway N D (NeZero.ne D)
  have : CharZero (FractionRing (CycAway N D)) :=
    ⟨fun a b hab ↦ Nat.cast_injective (R := CycAway N D)
      (IsFractionRing.injective (CycAway N D) (FractionRing (CycAway N D))
        (by simpa only [map_natCast] using hab))⟩
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have : FiniteDimensional ℚ (CyclotomicField N ℚ) :=
    IsCyclotomicExtension.finiteDimensional {N} ℚ (CyclotomicField N ℚ)
  let f : FractionRing (CycAway N D) →+* CyclotomicField N ℚ :=
    IsFractionRing.lift (awayLift_injective D (NeZero.ne D))
  have : Algebra.IsAlgebraic ℚ (FractionRing (CycAway N D)) :=
    Algebra.IsAlgebraic.of_injective f.toRatAlgHom f.injective
  exact hA1 φ₁ φ₂ hφ₁ (isAlgebraic_map_cycAway N D φ₂)

end CycAwayAut

end Lib.HilbertModularForms.Silliman.ConstTerm
