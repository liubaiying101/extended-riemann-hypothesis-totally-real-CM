module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FormalPunctured
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FormalRing.Codim
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatSpecialFiber
import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.TypeStar

/-!
# Special Fiber Prime Ideal `(ϖ)` in `FormalRingQ0Lat`

For a totally real field `F`, a `U`-stable `ℤ`-lattice `L ≤ M_hi`, a commutative ring `R`, and an
element `ϖ ∈ R`, this file studies the reduction modulo `ϖ` of `T = FormalRingQ0Lat L M_hi … R`
and the special-fiber prime ideal `Ideal.span {FormalRingQ0Lat.constHom R ϖ}`:

* `formalRingQ0LatRedMod`, `formalRingQ0LatRedMod_surjective`, `ker_formalRingQ0LatRedMod`,
  `formalRingQ0LatQuotSpanEquiv`: coefficientwise reduction modulo `ϖ` is surjective onto
  `FormalRingQ0Lat … (R ⧸ Ideal.span {ϖ})` with kernel `Ideal.span {constHom R ϖ}`.
* `isPrime_span_constHom_of_isDomain_quotient`, `isPrime_span_constHom_of_isPrime`,
  `isPrime_span_constHom_of_irreducible`: whenever `R ⧸ (ϖ)` is a domain (in particular for a
  uniformiser `ϖ` of a DVR `O`), `Ideal.span {constHom ϖ}` is prime in `T`.
* `orbitIndicator`, `not_augIdeal_le_span_ϖ`, `specialFiberPoint_mem_formalPunctured`,
  `specialFiberPointOfDVR_mem_formalPunctured`: if `ϖ` is not a unit and `L` contains a totally
  positive element (automatic whenever `L` contains a nonzero fractional ideal,
  `exists_totallyPositive_mem_of_fractionalIdeal_le`), then `¬ augIdeal ≤ Ideal.span {constHom ϖ}`,
  so the special-fiber point `(ϖ)` lies in `formalPunctured T augIdeal`.
* `height_span_constHom_eq_one`, `isDiscreteValuationRing_localization_span_constHom`,
  `height_span_constHom_eq_one_of_dvr`, `isDiscreteValuationRing_localization_span_constHom_of_dvr`,
  `coheight_specialFiberPointOfDVR`, `isDiscreteValuationRing_stalk_specialFiberPointOfDVR`:
  assuming `[IsNoetherianRing T]` (and normality, automatic over a DVR `O`),
  `Ideal.span {constHom ϖ}` has height `1` and its localisation / stalk is a DVR.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry NumberField Ideal
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [IsTotallyReal F] in
/-- Any `ℤ`-lattice `L` containing a nonzero fractional ideal contains a totally positive element. -/
theorem exists_totallyPositive_mem_of_fractionalIdeal_le {L : Submodule ℤ F}
    (M_lo : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hM_lo : ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ ≤ L) :
    ∃ ν ∈ L, NumberField.IsTotallyPositive ν := by
  have hne : (M_lo : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := M_lo.ne_zero
  obtain ⟨x, hxM, hx0⟩ : ∃ x ∈ (M_lo : FractionalIdeal (𝓞 F)⁰ F), x ≠ 0 := by
    by_contra! h
    exact hne (by ext y; simp only [FractionalIdeal.mem_zero_iff]; exact ⟨h y, fun hy ↦ hy ▸ FractionalIdeal.zero_mem _⟩)
  obtain ⟨d, hd0, hdmem⟩ := M_lo.val.2
  obtain ⟨a, ha⟩ := hdmem x hxM
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have hdF : (d : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd0
    have hdx : (d : F) * x = 0 := by rw [← Algebra.smul_def, ← ha, h0, map_zero]
    exact hx0 ((mul_eq_zero.mp hdx).resolve_left hdF)
  have haM : (a : F) ∈ (M_lo : FractionalIdeal (𝓞 F)⁰ F) := by
    change algebraMap (𝓞 F) F a ∈ _; rw [ha]; exact Submodule.smul_mem _ d hxM
  have ha2M : (a : F) ^ 2 ∈ (M_lo : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [sq, ← Algebra.smul_def]; exact Submodule.smul_mem _ a haM
  refine ⟨(a : F) ^ 2, hM_lo ha2M, NumberField.isTotallyPositive_iff.mpr fun w hw ↦ ?_⟩
  rw [map_pow]
  have haF : (a : F) ≠ 0 := fun h ↦ ha0 (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h)
  exact sq_pos_of_ne_zero ((map_ne_zero_iff _ (RingHom.injective _)).mpr haF)

section ExplicitParams

variable (L : Submodule ℤ F) (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  (hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
  (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
  (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)

/-- Coefficientwise reduction modulo `ϖ`:
`FormalRingQ0Lat L … R →+* FormalRingQ0Lat L … (R ⧸ Ideal.span {ϖ})`. -/
def formalRingQ0LatRedMod (R : Type*) [CommRing R] (ϖ : R) :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL R →+*
      FormalRingQ0Lat L M_hi hL_hi U hU hUL (R ⧸ Ideal.span {ϖ}) :=
  formalRingQ0LatMap L M_hi hL_hi U hU hUL (Ideal.Quotient.mk (Ideal.span {ϖ}))

@[simp]
theorem formalRingQ0LatRedMod_coeff {R : Type*} [CommRing R] (ϖ : R)
    (f : FormalRingQ0Lat L M_hi hL_hi U hU hUL R) (ν : PosSupport M_hi) :
    (formalRingQ0LatRedMod L M_hi hL_hi U hU hUL R ϖ f).1.1.coeff ν =
      Ideal.Quotient.mk (Ideal.span {ϖ}) (f.1.1.coeff ν) := rfl

/-- Coefficientwise reduction modulo `ϖ` is surjective. -/
theorem formalRingQ0LatRedMod_surjective {R : Type*} [CommRing R] (ϖ : R) :
    Function.Surjective (formalRingQ0LatRedMod L M_hi hL_hi U hU hUL R ϖ) :=
  formalRingQ0LatMap_surjective L M_hi hL_hi U hU hUL Ideal.Quotient.mk_surjective

/-- The kernel of coefficientwise reduction modulo `ϖ` is `Ideal.span {constHom R ϖ}` (valid for
any commutative ring `R` and any `ϖ ∈ R`). -/
theorem ker_formalRingQ0LatRedMod {R : Type*} [CommRing R] (ϖ : R) :
    RingHom.ker (formalRingQ0LatRedMod L M_hi hL_hi U hU hUL R ϖ) =
      Ideal.span {FormalRingQ0Lat.constHom R ϖ} :=
  ker_formalRingQ0LatMap_eq_span L M_hi hL_hi U hU hUL Ideal.mk_ker

/-- Quotient isomorphism
`FormalRingQ0Lat L … R ⧸ Ideal.span {constHom R ϖ} ≃+* FormalRingQ0Lat L … (R ⧸ Ideal.span {ϖ})`. -/
def formalRingQ0LatQuotSpanEquiv (R : Type*) [CommRing R] (ϖ : R) :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL R ⧸
        Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
          (U := U) (hU := hU) (hUL := hUL) R ϖ)} ≃+*
      FormalRingQ0Lat L M_hi hL_hi U hU hUL (R ⧸ Ideal.span {ϖ}) :=
  formalRingQ0Lat_quot_equiv L M_hi hL_hi U hU hUL (Ideal.Quotient.mk (Ideal.span {ϖ}))
    Ideal.Quotient.mk_surjective Ideal.mk_ker

/-- If `R ⧸ Ideal.span {ϖ}` is a domain, then `Ideal.span {constHom R ϖ}` is prime in
`FormalRingQ0Lat L … R`. -/
theorem isPrime_span_constHom_of_isDomain_quotient {R : Type*} [CommRing R] (ϖ : R)
    [IsDomain (R ⧸ Ideal.span {ϖ})] :
    (Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) R ϖ)}).IsPrime := by
  have : IsDomain (FormalRingQ0Lat L M_hi hL_hi U hU hUL (R ⧸ Ideal.span {ϖ})) :=
    isDomain_formalRingQ0Lat
  have : IsDomain (FormalRingQ0Lat L M_hi hL_hi U hU hUL R ⧸
      Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
        (U := U) (hU := hU) (hUL := hUL) R ϖ)}) :=
    (formalRingQ0LatQuotSpanEquiv L M_hi hL_hi U hU hUL R ϖ).toMulEquiv.isDomain _
  exact (Ideal.Quotient.isDomain_iff_prime _).mp this

/-- If `Ideal.span {ϖ}` is prime in `R`, then `Ideal.span {constHom R ϖ}` is prime in
`FormalRingQ0Lat L … R`. -/
theorem isPrime_span_constHom_of_isPrime {R : Type*} [CommRing R] (ϖ : R)
    (hϖ : (Ideal.span {ϖ}).IsPrime) :
    (Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) R ϖ)}).IsPrime := by
  have : IsDomain (R ⧸ Ideal.span {ϖ}) := Ideal.Quotient.isDomain (Ideal.span {ϖ})
  exact isPrime_span_constHom_of_isDomain_quotient L M_hi hL_hi U hU hUL ϖ

/-- For a uniformiser `ϖ` of a DVR `O`, `Ideal.span {constHom O ϖ}` is prime in
`FormalRingQ0Lat L … O`. -/
theorem isPrime_span_constHom_of_irreducible {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ) :
    (Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) O ϖ)}).IsPrime := by
  have hprime : (Ideal.span {ϖ}).IsPrime := by
    rw [← hϖ.maximalIdeal_eq]; exact (IsLocalRing.maximalIdeal.isMaximal O).isPrime
  exact isPrime_span_constHom_of_isPrime L M_hi hL_hi U hU hUL ϖ hprime

/-- The `U`-orbit indicator series `∑_{ν ∈ U · ν₀} q^ν` in `FormalRingQ0Lat L … R`. -/
def orbitIndicator (R : Type*) [CommRing R] (ν₀ : PosSupport M_hi) (hν₀L : ν₀.1 ∈ L) :
    FormalRingQ0Lat L M_hi hL_hi U hU hUL R := by
  classical
  refine ⟨⟨⟨fun ν ↦ if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν₀ = ν then (1 : R) else 0⟩,
    fun u ↦ ?_⟩, fun ν hν ↦ ?_⟩
  · ext ν
    change (if ∃ v : U, PosSupport.smulUnit v.1 (hU v.2) ν₀ =
        PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν then (1 : R) else 0) =
      if ∃ v : U, PosSupport.smulUnit v.1 (hU v.2) ν₀ = ν then 1 else 0
    congr 1; apply propext
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨u * v, Subtype.ext ?_⟩
      change (((u.1 * v.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * ν₀.1 = ν.1
      calc (((u.1 * v.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * ν₀.1
          = ((u.1 : 𝓞 F) : F) * (((v.1 : 𝓞 F) : F) * ν₀.1) := by simp [mul_assoc]
        _ = ((u.1 : 𝓞 F) : F) * ((((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1) := by
              rw [show ((v.1 : 𝓞 F) : F) * ν₀.1 = (((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 from
                congrArg Subtype.val hv]
        _ = (((u.1 * u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 := by simp
        _ = ν.1 := by simp
    · rintro ⟨v, rfl⟩
      refine ⟨u⁻¹ * v, Subtype.ext ?_⟩
      change (((u.1⁻¹ * v.1 : (𝓞 F)ˣ) : 𝓞 F) : F) * ν₀.1 =
        (((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (((v.1 : 𝓞 F) : F) * ν₀.1)
      simp [mul_assoc]
  · change (if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν₀ = ν then (1 : R) else 0) = 0
    exact ite_eq_right fun ⟨u, hu⟩ ↦ False.elim (hν (hu ▸ hUL u.1 u.2 ν₀.1 hν₀L))

/-- The special-fiber point `⟨Ideal.span {constHom R ϖ}, _⟩` of `Spec (FormalRingQ0Lat … R)`. -/
def specialFiberPoint (R : Type) [CommRing R] (ϖ : R) [IsDomain (R ⧸ Ideal.span {ϖ})] :
    Spec (.of (FormalRingQ0Lat L M_hi hL_hi U hU hUL R)) :=
  (⟨Ideal.span {FormalRingQ0Lat.constHom R ϖ},
    isPrime_span_constHom_of_isDomain_quotient L M_hi hL_hi U hU hUL ϖ⟩ :
    PrimeSpectrum (FormalRingQ0Lat L M_hi hL_hi U hU hUL R))

/-- The special-fiber point `(ϖ)` for a uniformiser `ϖ` of a DVR `O`. -/
def specialFiberPointOfDVR (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (ϖ : O) (hϖ : Irreducible ϖ) :
    Spec (.of (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)) :=
  (⟨Ideal.span {FormalRingQ0Lat.constHom O ϖ},
    isPrime_span_constHom_of_irreducible L M_hi hL_hi U hU hUL ϖ hϖ⟩ :
    PrimeSpectrum (FormalRingQ0Lat L M_hi hL_hi U hU hUL O))

end ExplicitParams

section ImplicitParams

attribute [local instance] isDomain_formalRingQ0Lat

variable {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

theorem orbitIndicator_coeff_self {R : Type*} [CommRing R] (ν₀ : PosSupport M_hi) (hν₀L : ν₀.1 ∈ L) :
    (orbitIndicator L M_hi hL_hi U hU hUL R ν₀ hν₀L).1.1.coeff ν₀ = 1 := by
  classical
  change (if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν₀ = ν₀ then (1 : R) else 0) = 1
  exact ite_eq_left ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩

theorem orbitIndicator_mem_augIdeal {R : Type*} [CommRing R] {ν₀ : PosSupport M_hi}
    (hν₀L : ν₀.1 ∈ L) (hν₀ : ν₀ ≠ PosSupport.zero M_hi) :
    orbitIndicator L M_hi hL_hi U hU hUL R ν₀ hν₀L ∈
      FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
        (U := U) (hU := hU) (hUL := hUL) R := by
  classical
  change (if ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) ν₀ = PosSupport.zero M_hi
    then (1 : R) else 0) = 0
  refine ite_eq_right fun ⟨u, hu⟩ ↦ False.elim (hν₀ ?_)
  have hval : ((u.1 : 𝓞 F) : F) * ν₀.1 = 0 := congrArg Subtype.val hu
  have hu0 : ((u.1 : 𝓞 F) : F) ≠ 0 := fun h ↦
    u.1.ne_zero (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h)
  exact Subtype.ext ((mul_eq_zero.mp hval).resolve_left hu0)

/-- When `ϖ` is not a unit and `L` contains a totally positive element, the augmentation ideal is
not contained in `Ideal.span {constHom R ϖ}`. -/
theorem not_augIdeal_le_span_ϖ {R : Type*} [CommRing R] {ϖ : R} (hϖ : ¬ IsUnit ϖ)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν) :
    ¬ FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
        (U := U) (hU := hU) (hUL := hUL) R ≤
      Ideal.span {FormalRingQ0Lat.constHom R ϖ} := by
  intro hle
  obtain ⟨ν, hνL, hνpos⟩ := hL_pos
  let ν₀ : PosSupport M_hi := ⟨ν, hL_hi hνL, Or.inr hνpos⟩
  have hν₀_ne : ν₀ ≠ PosSupport.zero M_hi := fun h0 ↦ by
    have hval : ν = 0 := congrArg Subtype.val h0
    have w : InfinitePlace F :=
      (Fintype.card_pos_iff.mp (by rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos)).some
    have hgt := NumberField.isTotallyPositive_iff.mp hνpos w (IsTotallyReal.isReal w)
    rw [hval, map_zero] at hgt
    exact lt_irrefl 0 hgt
  let f := orbitIndicator L M_hi hL_hi U hU hUL R ν₀ hνL
  have hf_span : f ∈ Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) R ϖ)} :=
    hle (orbitIndicator_mem_augIdeal hνL hν₀_ne)
  rw [← ker_formalRingQ0LatRedMod L M_hi hL_hi U hU hUL ϖ, RingHom.mem_ker] at hf_span
  have hcoeff : Ideal.Quotient.mk (Ideal.span {ϖ}) (f.1.1.coeff ν₀) = 0 :=
    congrArg (fun g : FormalRingQ0Lat L M_hi hL_hi U hU hUL (R ⧸ Ideal.span {ϖ}) ↦
      g.1.1.coeff ν₀) hf_span
  rw [orbitIndicator_coeff_self ν₀ hνL, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hcoeff
  exact hϖ (isUnit_iff_dvd_one.mpr hcoeff)

@[simp]
theorem specialFiberPoint_asIdeal {R : Type} [CommRing R] (ϖ : R) [IsDomain (R ⧸ Ideal.span {ϖ})] :
    (specialFiberPoint L M_hi hL_hi U hU hUL R ϖ).asIdeal =
      Ideal.span {FormalRingQ0Lat.constHom R ϖ} := rfl

@[simp]
theorem specialFiberPointOfDVR_asIdeal {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ) :
    (specialFiberPointOfDVR L M_hi hL_hi U hU hUL O ϖ hϖ).asIdeal =
      Ideal.span {FormalRingQ0Lat.constHom O ϖ} := rfl

/-- The special-fiber point `(ϖ)` lies in `formalPunctured (FormalRingQ0Lat … R) augIdeal`. -/
theorem specialFiberPoint_mem_formalPunctured {R : Type} [CommRing R] (ϖ : R)
    [IsDomain (R ⧸ Ideal.span {ϖ})] (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν) :
    specialFiberPoint L M_hi hL_hi U hU hUL R ϖ ∈
      formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL R)
        (FormalRingQ0Lat.augIdeal R) := by
  have hϖ : ¬ IsUnit ϖ := fun hu ↦
    ((Ideal.Quotient.isDomain_iff_prime _).mp ‹_›).ne_top (Ideal.span_singleton_eq_top.mpr hu)
  exact (mem_formalPunctured_iff _).mpr (not_augIdeal_le_span_ϖ hϖ hL_pos)

/-- For a uniformiser `ϖ` of a DVR `O`, the special-fiber point `(ϖ)` lies in
`formalPunctured (FormalRingQ0Lat … O) augIdeal`. -/
theorem specialFiberPointOfDVR_mem_formalPunctured {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    (hL_pos : ∃ ν ∈ L, NumberField.IsTotallyPositive ν) :
    specialFiberPointOfDVR L M_hi hL_hi U hU hUL O ϖ hϖ ∈
      formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
        (FormalRingQ0Lat.augIdeal O) :=
  (mem_formalPunctured_iff _).mpr (not_augIdeal_le_span_ϖ hϖ.not_isUnit hL_pos)

@[simp]
theorem constCoeffHom_constHom {R : Type*} [CommRing R] (r : R) :
    FormalRingQ0Lat.constCoeffHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
        (U := U) (hU := hU) (hUL := hUL) R
      (FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
        (U := U) (hU := hU) (hUL := hUL) R r) = r := by
  classical
  change (if PosSupport.zero M_hi = PosSupport.zero M_hi then r else 0) = r
  exact ite_eq_left rfl

theorem constHom_ne_zero {R : Type*} [CommRing R] {ϖ : R} (hϖ0 : ϖ ≠ 0) :
    FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) R ϖ ≠ 0 := fun h ↦ by
  have h0 := congrArg (FormalRingQ0Lat.constCoeffHom R) h
  rw [constCoeffHom_constHom, map_zero] at h0
  exact hϖ0 h0

theorem not_isUnit_constHom {R : Type*} [CommRing R] {ϖ : R} (hϖu : ¬ IsUnit ϖ) :
    ¬ IsUnit (FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) R ϖ) := by
  rw [isUnit_iff_constCoeff_formalRingQ0Lat]
  have h0 : (FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) R ϖ).1.1.coeff (PosSupport.zero M_hi) = ϖ :=
    constCoeffHom_constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) ϖ
  rwa [h0]

/-- In a Noetherian `FormalRingQ0Lat … R` over a domain `R`, `Ideal.span {constHom R ϖ}` has
height `1` for every nonzero nonunit `ϖ ∈ R`. -/
theorem height_span_constHom_eq_one {R : Type*} [CommRing R] [IsDomain R] {ϖ : R}
    (hϖ0 : ϖ ≠ 0) (hϖu : ¬ IsUnit ϖ)
    [IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL R)] :
    (Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) R ϖ)}).height = 1 :=
  height_span_singleton_eq_one_of_isDomain (constHom_ne_zero hϖ0) (not_isUnit_constHom hϖu)

/-- When `T = FormalRingQ0Lat … R` is Noetherian and integrally closed over a domain `R`, and
`R ⧸ (ϖ)` is a domain with `ϖ ≠ 0`, `Localization.AtPrime (Ideal.span {constHom R ϖ})` is a DVR. -/
theorem isDiscreteValuationRing_localization_span_constHom {R : Type*} [CommRing R] [IsDomain R]
    (ϖ : R) (hϖ0 : ϖ ≠ 0) [IsDomain (R ⧸ Ideal.span {ϖ})]
    [IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL R)]
    [IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL R)] :
    IsDiscreteValuationRing
      (@Localization.AtPrime _ _
        (Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
          (U := U) (hU := hU) (hUL := hUL) R ϖ)})
        (isPrime_span_constHom_of_isDomain_quotient L M_hi hL_hi U hU hUL ϖ)) := by
  have : (Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) R ϖ)}).IsPrime :=
    isPrime_span_constHom_of_isDomain_quotient L M_hi hL_hi U hU hUL ϖ
  exact isDiscreteValuationRing_localization_atPrime_span_singleton (constHom_ne_zero hϖ0)

/-- Over a DVR `O` with uniformiser `ϖ`, assuming `FormalRingQ0Lat … O` is Noetherian,
`Ideal.span {constHom O ϖ}` has height `1`. -/
theorem height_span_constHom_eq_one_of_dvr {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    [IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)] :
    (Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) O ϖ)}).height = 1 :=
  height_span_constHom_eq_one hϖ.ne_zero hϖ.not_isUnit

/-- Over a DVR `O` with uniformiser `ϖ`, assuming `T = FormalRingQ0Lat … O` is Noetherian,
`Localization.AtPrime (Ideal.span {constHom O ϖ})` is a DVR (normality of `T` is supplied by
`isIntegrallyClosed_formalRingQ0Lat_of_dvr`). -/
theorem isDiscreteValuationRing_localization_span_constHom_of_dvr {O : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    [IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)] :
    IsDiscreteValuationRing
      (@Localization.AtPrime _ _
        (Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
          (U := U) (hU := hU) (hUL := hUL) O ϖ)})
        (isPrime_span_constHom_of_irreducible L M_hi hL_hi U hU hUL ϖ hϖ)) := by
  have : IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  have : (Ideal.span {(FormalRingQ0Lat.constHom (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
      (U := U) (hU := hU) (hUL := hUL) O ϖ)}).IsPrime :=
    isPrime_span_constHom_of_irreducible L M_hi hL_hi U hU hUL ϖ hϖ
  exact isDiscreteValuationRing_localization_atPrime_span_singleton (constHom_ne_zero hϖ.ne_zero)

/-- Over a DVR `O` with uniformiser `ϖ`, assuming `T = FormalRingQ0Lat … O` is Noetherian,
the special-fiber point `(ϖ)` has coheight `1` in `Spec T`. -/
theorem coheight_specialFiberPointOfDVR {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    [IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)] :
    Order.coheight (specialFiberPointOfDVR L M_hi hL_hi U hU hUL O ϖ hϖ) = 1 := by
  rw [coheight_eq_height, specialFiberPointOfDVR_asIdeal]
  exact height_span_constHom_eq_one_of_dvr hϖ

/-- Over a DVR `O` with uniformiser `ϖ`, assuming `T = FormalRingQ0Lat … O` is Noetherian, the
stalk of `Spec T` at the special-fiber point `(ϖ)` is a DVR. -/
theorem isDiscreteValuationRing_stalk_specialFiberPointOfDVR {O : Type} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    [IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)] :
    IsDiscreteValuationRing
      ((Spec (.of (FormalRingQ0Lat L M_hi hL_hi U hU hUL O))).presheaf.stalk
        (specialFiberPointOfDVR L M_hi hL_hi U hU hUL O ϖ hϖ)) := by
  have : IsIntegrallyClosed (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  exact isDiscreteValuationRing_stalk_of_height_eq_one
    (specialFiberPointOfDVR L M_hi hL_hi U hU hUL O ϖ hϖ)
    (height_span_constHom_eq_one_of_dvr hϖ)

end ImplicitParams

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
