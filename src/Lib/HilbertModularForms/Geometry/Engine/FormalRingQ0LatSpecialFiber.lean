module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartCriterion
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalFunctionsIdempotent
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import Lib.HilbertModularForms.Geometry.Engine.SpecialFiberConnectedBridge
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme

/-!
# Unconditional Special-Fiber Bridge for `FormalRingQ0Lat`

Removes the unramifiedness hypothesis `¬ (2 : ℤ) ∣ NumberField.discr F` from the special-fiber
cusp-chart and normality/integrality bridges by working directly with `FormalRingQ0Lat`:

- `formalRingQ0LatMap`, `formalRingQ0LatMap_surjective`, `ker_formalRingQ0LatMap_eq_span`
- `formalRingQ0Lat_quot_equiv`, `formalRingQ0Lat_quot_span_equiv`
- `nonempty_ringEquiv_adicCompletion_specialFiber_stalk_of_ringEquiv_formalRingQ0Lat`
- `isNormalScheme_specialFiber_of_open_and_cusp_formalRingQ0Lat`
- `isIntegral_specialFiber_of_normal_open_and_cusp_charts_lat`
- `isIntegral_specialFiber_of_projSym_normal_open_and_cusp_charts_lat`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField Ideal
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section FormalRingQ0LatMap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma formalQSeries_constHom_mul_coeff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] (a : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom a * f).coeff ν = a * f.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then a else 0) * f.coeff p.2 =
    a * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)]
  · simp
  · rintro ⟨x, y⟩ hxy hne
    by_cases hx : x = PosSupport.zero M
    · exfalso; apply hne
      have hsum : x.1 + y.1 = ν.1 := FormalQSeries.mem_posPairs.mp hxy
      rw [hx] at hsum
      exact Prod.ext hx (Subtype.ext (by simpa [PosSupport.zero] using hsum))
    · simp [hx]
  · intro hnot
    exact (hnot (FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero]))).elim

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma latSmulUnit_cancel {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u v : (𝓞 F)ˣ}
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hv : v ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (huv : u * v = 1) (ν : PosSupport M) :
    PosSupport.smulUnit u hu (PosSupport.smulUnit v hv ν) = ν := Subtype.ext <| by
  change ((u : 𝓞 F) : F) * (((v : 𝓞 F) : F) * ν.1) = ν.1
  rw [← mul_assoc, ← map_mul, ← Units.val_mul, huv, Units.val_one, map_one, one_mul]

private def latPosSupportSetoid (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) : Setoid (PosSupport M) where
  r ν₁ ν₂ := ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν₁ = ν₂
  iseqv :=
    { refl := fun ν ↦ ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩
      symm := fun ⟨u, hu⟩ ↦
        ⟨u⁻¹, by rw [← hu]; exact latSmulUnit_cancel _ _ (inv_mul_cancel u.1) _⟩
      trans := fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ ⟨u₂ * u₁, Subtype.ext (by
        rw [← h₂, ← h₁]
        change (((u₂ * u₁ : (𝓞 F)ˣ) : 𝓞 F) : F) * _ = _
        simp [PosSupport.smulUnit, mul_assoc])⟩ }

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma lat_mem_of_rel {L : Submodule ℤ F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    {ν₁ ν₂ : PosSupport M} (h : (latPosSupportSetoid M U hU).r ν₁ ν₂) :
    ν₁.1 ∈ L ↔ ν₂.1 ∈ L := by
  obtain ⟨u, rfl⟩ := h
  refine ⟨fun h1 ↦ hUL u.1 u.2 ν₁.1 h1, fun h2 ↦ ?_⟩
  have hinv : (((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((((u.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * ν₁.1) ∈ L :=
    hUL u.1⁻¹ (U.inv_mem u.2) _ h2
  rwa [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
    at hinv

private lemma latCoeff_eq_of_rel {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R : Type*} [CommRing R] (f : FormalRingQ0Lat L M_hi hL_hi U hU hUL R)
    {ν₁ ν₂ : PosSupport M_hi} (h : (latPosSupportSetoid M_hi U hU).r ν₁ ν₂) :
    f.1.1.coeff ν₁ = f.1.1.coeff ν₂ := by
  obtain ⟨u, rfl⟩ := h
  have hf := congrArg
    (fun s : FormalQSeries F M_hi R ↦ s.coeff (PosSupport.smulUnit u.1 (hU u.2) ν₁)) (f.1.2 u)
  change f.1.1.coeff
      (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) (PosSupport.smulUnit u.1 (hU u.2) ν₁)) = _ at hf
  rwa [latSmulUnit_cancel _ _ (inv_mul_cancel u.1)] at hf

private lemma latOrbit_lift_mem {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R : Type*} [CommRing R] (c : Quotient (latPosSupportSetoid M_hi U hU) → R)
    (hc0 : ∀ q : Quotient (latPosSupportSetoid M_hi U hU), q.out.1 ∉ L → c q = 0) :
    (⟨⟨fun ν ↦ c ⟦ν⟧⟩, fun u ↦ by
      ext ν
      exact congrArg c
        (Quotient.sound ⟨u, latSmulUnit_cancel _ _ (mul_inv_cancel u.1) ν⟩)⟩ :
      FormalRingQ0 M_hi U hU R) ∈ FormalRingQ0Lat L M_hi hL_hi U hU hUL R := fun ν hν ↦ by
  apply hc0 ⟦ν⟧
  intro hout
  exact hν ((lat_mem_of_rel hUL (Quotient.exact (Quotient.out_eq ⟦ν⟧))).mp hout)

/-- Functorial ring homomorphism `FormalRingQ0Lat L ... O →+* FormalRingQ0Lat L ... k` induced by
`π : O →+* k`. -/
def formalRingQ0LatMap (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    {O k : Type*} [CommRing O] [CommRing k] (π : O →+* k) :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL O →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL k where
  toFun f := ⟨formalRingQ0Map M_hi U hU π f.1, fun ν hν ↦ by
    change π (f.1.1.coeff ν) = 0
    rw [f.2 ν hν, map_zero]⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' f g := Subtype.ext (map_add _ f.1 g.1)
  map_mul' f g := Subtype.ext (map_mul _ f.1 g.1)

@[simp]
theorem formalRingQ0LatMap_coeff (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    {O k : Type*} [CommRing O] [CommRing k] (π : O →+* k)
    (f : FormalRingQ0Lat L M_hi hL_hi U hU hUL O) (ν : PosSupport M_hi) :
    (formalRingQ0LatMap L M_hi hL_hi U hU hUL π f).1.1.coeff ν = π (f.1.1.coeff ν) := rfl

/-- `formalRingQ0LatMap` is surjective whenever `π : O →+* k` is surjective. -/
theorem formalRingQ0LatMap_surjective (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    {O k : Type*} [CommRing O] [CommRing k] {π : O →+* k} (hπ : Function.Surjective π) :
    Function.Surjective (formalRingQ0LatMap L M_hi hL_hi U hU hUL π) := fun g ↦ by
  classical
  choose s hs using fun q : Quotient (latPosSupportSetoid M_hi U hU) ↦ hπ (g.1.1.coeff q.out)
  let c : Quotient (latPosSupportSetoid M_hi U hU) → O :=
    fun q ↦ if q.out.1 ∈ L then s q else 0
  refine ⟨⟨_, latOrbit_lift_mem c fun q hq ↦ by simp [c, hq]⟩,
    Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))⟩
  rw [formalRingQ0LatMap_coeff]
  change π (if ⟦ν⟧.out.1 ∈ L then s ⟦ν⟧ else 0) = g.1.1.coeff ν
  split_ifs with hL
  · rw [hs ⟦ν⟧]
    exact latCoeff_eq_of_rel g (Quotient.exact (Quotient.out_eq ⟦ν⟧))
  · rw [map_zero]
    have hν : ν.1 ∉ L := fun hνL ↦
      hL ((lat_mem_of_rel hUL (Quotient.exact (Quotient.out_eq ⟦ν⟧))).mpr hνL)
    exact (g.2 ν hν).symm

/-- If `RingHom.ker π = Ideal.span {ϖ}`, then
`ker (formalRingQ0LatMap π) = Ideal.span {constHom ϖ}`. -/
theorem ker_formalRingQ0LatMap_eq_span (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    {O k : Type*} [CommRing O] [CommRing k] {π : O →+* k} {ϖ : O}
    (hker : RingHom.ker π = Ideal.span {ϖ}) :
    RingHom.ker (formalRingQ0LatMap L M_hi hL_hi U hU hUL π) =
      Ideal.span {FormalRingQ0Lat.constHom O ϖ} := by
  classical
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · rw [RingHom.mem_ker] at hf
    choose q hq using fun c : Quotient (latPosSupportSetoid M_hi U hU) ↦
      Ideal.mem_span_singleton.mp (hker ▸ RingHom.mem_ker.mpr
        (congrArg (fun s : FormalRingQ0Lat L M_hi hL_hi U hU hUL k ↦ s.1.1.coeff c.out) hf))
    let q' : Quotient (latPosSupportSetoid M_hi U hU) → O :=
      fun c ↦ if c.out.1 ∈ L then q c else 0
    let g : FormalRingQ0Lat L M_hi hL_hi U hU hUL O :=
      ⟨_, latOrbit_lift_mem q' fun c hc ↦ by simp [q', hc]⟩
    refine Ideal.mem_span_singleton.mpr
      ⟨g, Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))⟩
    change f.1.1.coeff ν = (FormalQSeries.constHom ϖ * g.1.1).coeff ν
    rw [formalQSeries_constHom_mul_coeff]
    change f.1.1.coeff ν = ϖ * q' ⟦ν⟧
    dsimp only [q']
    split_ifs with hL
    · rw [← hq ⟦ν⟧]
      exact (latCoeff_eq_of_rel f (Quotient.exact (Quotient.out_eq ⟦ν⟧))).symm
    · have hν : ν.1 ∉ L := fun hνL ↦
        hL ((lat_mem_of_rel hUL (Quotient.exact (Quotient.out_eq ⟦ν⟧))).mpr hνL)
      rw [f.2 ν hν, mul_zero]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))
    rw [formalRingQ0LatMap_coeff]
    have hπϖ : π ϖ = 0 := RingHom.mem_ker.mp (hker ▸ Ideal.mem_span_singleton_self ϖ)
    change π (if ν = PosSupport.zero M_hi then ϖ else 0) = 0
    split_ifs <;> simp [hπϖ]

/-- Quotient isomorphism `FormalRingQ0Lat O ⧸ Ideal.span {constHom O ϖ} ≃+* FormalRingQ0Lat k`
for surjective `π : O →+* k` with `ker π = Ideal.span {ϖ}`. -/
def formalRingQ0Lat_quot_equiv (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    {O k : Type*} [CommRing O] [CommRing k] (π : O →+* k) (hπ : Function.Surjective π)
    {ϖ : O} (hker : RingHom.ker π = Ideal.span {ϖ}) :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL O ⧸
        Ideal.span {FormalRingQ0Lat.constHom O ϖ} ≃+*
      FormalRingQ0Lat L M_hi hL_hi U hU hUL k :=
  (Ideal.quotEquivOfEq (ker_formalRingQ0LatMap_eq_span L M_hi hL_hi U hU hUL hker).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (formalRingQ0LatMap_surjective L M_hi hL_hi U hU hUL hπ))

end FormalRingQ0LatMap

section UnconditionalSpecialFiber

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def adicCompletionEquivOfRingEquiv' {A B : Type} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (e : A ≃+* B) :
    AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B :=
  have hmax : (maximalIdeal A).map (e : A →+* B) ≤ maximalIdeal B :=
    (map_maximalIdeal_of_surjective (e : A →+* B) e.surjective).le
  have hmax' : (maximalIdeal B).map (e.symm : B →+* A) ≤ maximalIdeal A :=
    (map_maximalIdeal_of_surjective (e.symm : B →+* A) e.symm.surjective).le
  { toFun := adicCompletionLiftQuotHom (maximalIdeal A) (maximalIdeal B) e hmax
    invFun := adicCompletionLiftQuotHom (maximalIdeal B) (maximalIdeal A) e.symm hmax'
    left_inv := fun x ↦ by
      ext n
      induction h : x.val n using Submodule.Quotient.induction_on with | H a =>
        exact (adicCompletionLiftQuotHom_val _ _ _ _ _ n (e a)
          (adicCompletionLiftQuotHom_val _ _ _ _ x n a h)).trans
            (congrArg Submodule.Quotient.mk (e.symm_apply_apply a))
    right_inv := fun y ↦ by
      ext n
      induction h : y.val n using Submodule.Quotient.induction_on with | H b =>
        exact (adicCompletionLiftQuotHom_val _ _ _ _ _ n (e.symm b)
          (adicCompletionLiftQuotHom_val _ _ _ _ y n b h)).trans
            (congrArg Submodule.Quotient.mk (e.apply_symm_apply b))
    map_add' := fun _ _ ↦ map_add _ _ _
    map_mul' := fun _ _ ↦ map_mul _ _ _ }

/-- **Unconditional special-fiber completed cusp chart** for `FormalRingQ0Lat` (valid for ALL
totally real fields `F`, including ramified `2 ∣ discr F`): if `𝒪̂_{Y, x}` is isomorphic to
`FormalRingQ0Lat L M_hi hL_hi U hU hUL O` sending `ϖ ↦ constHom O ϖ`, then `𝒪̂_{Y_k, x_k}` is
isomorphic to `FormalRingQ0Lat L M_hi hL_hi U hU hUL k`. -/
theorem nonempty_ringEquiv_adicCompletion_specialFiber_stalk_of_ringEquiv_formalRingQ0Lat
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ)
    {k : Type} [Field k] (π : O →+* k) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {ϖ})
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] (toBase : Y ⟶ Spec (.of O))
    (x_k : (specialFiber O toBase).left)
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk (specialFiberι O toBase x_k)))
      (Y.presheaf.stalk (specialFiberι O toBase x_k)) ≃+*
      FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (hϖ_hat : e (AdicCompletion.of _ _ (Y.presheaf.germ ⊤ (specialFiberι O toBase x_k) trivial
      (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ)))) =
      FormalRingQ0Lat.constHom O ϖ) :
    Nonempty (AdicCompletion (maximalIdeal ((specialFiber O toBase).left.presheaf.stalk x_k))
      ((specialFiber O toBase).left.presheaf.stalk x_k) ≃+*
      FormalRingQ0Lat L M_hi hL_hi U hU hUL k) := by
  let x := specialFiberι O toBase x_k
  let R := Y.presheaf.stalk x
  let ϖ_x : R :=
    Y.presheaf.germ ⊤ x trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ))
  have : IsClosedImmersion (specialFiberι O toBase) := isClosedImmersion_specialFiberι O toBase
  have hker_stalk : RingHom.ker ((specialFiberι O toBase).stalkMap x_k).hom = Ideal.span {ϖ_x} := by
    rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion,
      ker_specialFiberι_eq_ofIdealTop_span toBase hϖ.maximalIdeal_eq]
    obtain ⟨U₀, hU₀, hxU₀, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := Y) (TopologicalSpace.Opens.mem_top x)
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U₀, hU₀⟩ x hxU₀,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, ← CommRingCat.hom_comp,
      Y.presheaf.germ_res (homOfLE le_top) x hxU₀, Ideal.map_span, Set.image_singleton]
  have he_stalk : R ⧸ Ideal.span {ϖ_x} ≃+* (specialFiber O toBase).left.presheaf.stalk x_k :=
    (Ideal.quotEquivOfEq hker_stalk.symm).trans
      (RingHom.quotientKerEquivOfSurjective ((specialFiberι O toBase).stalkMap_surjective x_k))
  have hϖ_mem : ϖ_x ∈ maximalIdeal R := by
    rw [← Ideal.span_singleton_le_iff_mem, ← hker_stalk]
    exact le_maximalIdeal (RingHom.ker_ne_top _)
  have : Nontrivial (R ⧸ Ideal.span {ϖ_x}) := Ideal.Quotient.nontrivial_iff.mpr
    ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖ_mem)).trans_lt
      (maximalIdeal.isMaximal R).lt_top).ne
  let : IsLocalRing (R ⧸ Ideal.span {ϖ_x}) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let e_hat : AdicCompletion (maximalIdeal R) R ⧸
      Ideal.span {AdicCompletion.of (maximalIdeal R) R ϖ_x} ≃+*
      FormalRingQ0Lat L M_hi hL_hi U hU hUL k :=
    (Ideal.quotientEquiv _ _ e (by
      rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, hϖ_hat,
        ker_formalRingQ0LatMap_eq_span L M_hi hL_hi U hU hUL hker])).trans
      (RingHom.quotientKerEquivOfSurjective
        (formalRingQ0LatMap_surjective L M_hi hL_hi U hU hUL hπ))
  exact ⟨((adicCompletionEquivOfRingEquiv' he_stalk.symm).trans
    (adicCompletion_quot_span_equiv ϖ_x hϖ_mem).symm).trans e_hat⟩

/-- Special-fiber normality gluing directly for `FormalRingQ0Lat` charts over a field `k`
(valid unconditionally for ALL totally real fields `F`). -/
theorem isNormalScheme_specialFiber_of_open_and_cusp_formalRingQ0Lat
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] (U : Y.Opens) [IsNormalScheme U.toScheme]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] (k : Type) [Field k]
    (hcusp : ∀ x ∉ U, ∃ (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
      (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
      (U_sub : Subgroup (𝓞 F)ˣ) (hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F))
      (hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L),
      Nonempty (AdicCompletion (maximalIdeal (Y.presheaf.stalk x)) (Y.presheaf.stalk x) ≃+*
        FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL k)) :
    IsNormalScheme Y := by
  refine isNormalScheme_of_open_and_completed_stalks U fun x hx ↦ ?_
  obtain ⟨L, M_hi, hL_hi, U_sub, hU, hUL, ⟨e⟩⟩ := hcusp x hx
  have : IsDomain (FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL k) := isDomain_formalRingQ0Lat
  have : IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL k) :=
    isIntegrallyClosed_formalRingQ0Lat_of_field
  exact ⟨e.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv e.symm⟩

/-- **Unconditional special-fiber normality, connectedness, and integrality** via
`FormalRingQ0Lat` cusp charts (valid for ALL totally real fields `F`) and idempotent lifting. -/
theorem isIntegral_specialFiber_of_normal_open_and_cusp_charts_lat
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [Nonempty Y] [IsLocallyNoetherian Y]
    (toBase : Y ⟶ Spec (.of O)) [IsProper toBase]
    (U_k : (specialFiber O toBase).left.Opens) [IsNormalScheme U_k.toScheme]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcusp : ∀ x ∉ U_k, ∃ (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
      (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
      (U_sub : Subgroup (𝓞 F)ˣ) (hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F))
      (hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L),
      Nonempty (AdicCompletion (maximalIdeal ((specialFiber O toBase).left.presheaf.stalk x))
        ((specialFiber O toBase).left.presheaf.stalk x) ≃+*
        FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL (ResidueField O)))
    (hlift : ∀ e : Γ((specialFiber O toBase).left, ⊤), e * e = e →
      ∃ E : Γ(Y, ⊤), E * E = E ∧ (specialFiberι O toBase).appTop E = e) :
    IsNormalScheme (specialFiber O toBase).left ∧
      ConnectedSpace (specialFiber O toBase).left ∧
      AlgebraicGeometry.IsIntegral (specialFiber O toBase).left := by
  let S := (specialFiber O toBase).left
  have : IsLocallyNoetherian S :=
    LocallyOfFiniteType.isLocallyNoetherian (specialFiber O toBase).hom
  have hnorm : IsNormalScheme S :=
    isNormalScheme_specialFiber_of_open_and_cusp_formalRingQ0Lat U_k F (ResidueField O) hcusp
  have : IsDomain Γ(Y, ⊤) := inferInstance
  have hconn : ConnectedSpace S := connectedSpace_specialFiber_of_idempotent_lift O toBase hlift
  exact ⟨hnorm, hconn, (isIntegral_of_connected_normal_over_field (specialFiber O toBase).hom).1⟩

/-- **Unconditional special-fiber normality, connectedness, and integrality** over a complete DVR
for `Proj (Sym_O M)` schemes with `FormalRingQ0Lat` cusp charts (all totally real `F`). -/
theorem isIntegral_specialFiber_of_projSym_normal_open_and_cusp_charts_lat
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (toBase : Y ⟶ Spec (.of O)) [IsDominant toBase]
    {M : Type} [AddCommMonoid M] [Module O M] [Module.Finite O M]
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O M))
    [IsClosedImmersion j] (hj : j ≫ TauCeti.SymmetricAlgebra.projToSpec O M = toBase)
    (U_k : (specialFiber O toBase).left.Opens) [IsNormalScheme U_k.toScheme]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcusp : ∀ x ∉ U_k, ∃ (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
      (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
      (U_sub : Subgroup (𝓞 F)ˣ) (hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F))
      (hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L),
      Nonempty (AdicCompletion (maximalIdeal ((specialFiber O toBase).left.presheaf.stalk x))
        ((specialFiber O toBase).left.presheaf.stalk x) ≃+*
        FormalRingQ0Lat L M_hi hL_hi U_sub hU hUL (ResidueField O))) :
    IsNormalScheme (specialFiber O toBase).left ∧
      ConnectedSpace (specialFiber O toBase).left ∧
      AlgebraicGeometry.IsIntegral (specialFiber O toBase).left := by
  let S := (specialFiber O toBase).left
  let : Y.Over (Spec (.of O)) := ⟨toBase⟩
  have : j.IsOver (Spec (.of O)) := ⟨hj⟩
  have : Y.IsProjectiveOver O := Scheme.IsProjectiveOver.of_isClosedImmersion O j
  have : IsProper toBase := Scheme.IsProjectiveOver.isProper (R := O) (X := Y)
  have : IsLocallyNoetherian S :=
    LocallyOfFiniteType.isLocallyNoetherian (specialFiber O toBase).hom
  have hnorm : IsNormalScheme S :=
    isNormalScheme_specialFiber_of_open_and_cusp_formalRingQ0Lat U_k F (ResidueField O) hcusp
  have hconn : ConnectedSpace S :=
    connectedSpace_specialFiber_of_closedImmersion_projSym_completeDVR O toBase j hj
  exact ⟨hnorm, hconn, (isIntegral_of_connected_normal_over_field (specialFiber O toBase).hom).1⟩

end UnconditionalSpecialFiber

end Lib.HilbertModularForms.Geometry.Engine
