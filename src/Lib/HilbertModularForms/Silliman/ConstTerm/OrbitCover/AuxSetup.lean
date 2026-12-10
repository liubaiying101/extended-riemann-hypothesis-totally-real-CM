module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamondPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup

/-!
# Enlarged Auxiliary Level `mAuxTrue` and Unramified Setup

Fixes, depending only on `(F, p, 𝔫)` (not on `M_glob`), nonzero integral ideal representatives
`diaRep p 𝔫 d` prime to `p * 𝔫` of every narrow ray class `d : NarrowRayClassGroup 𝔫`, and the
enlarged auxiliary level
`mAuxTrue p 𝔫 := primeToPNorm p 𝔫 * ∏ d, Ideal.absNorm (diaRep p 𝔫 d)` (still prime to `p`).

Over `TrueSetup P p 𝔫 := S7CommonUnramifiedSetup P p (mAuxTrue p 𝔫) _`:
1. `finiteType_int_OGlob`: `U.G.OGlob` is a finite-type `ℤ`-algebra (hence Jacobson);
2. `isUnit_natCast_OGlob_of_dvd`, `isUnit_absNorm_diaRep_OGlob`: every `Ideal.absNorm (diaRep d)`
   and `primeToPNorm p 𝔫` is a unit in `U.G.OGlob`;
3. `isUnit_natCast_OUnr`: every natural number prime to `p` is a unit in `U.S.OUnr`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section DiaRep

variable {F : Type} [Field F] [NumberField F]

/-- `p ≠ 0` as a natural number. -/
theorem prime_ne_zero (p : ℕ) [Fact p.Prime] : p ≠ 0 := (Fact.out : p.Prime).ne_zero

instance instFintype_narrowRayClassGroup (𝔫 : (Ideal (𝓞 F))⁰) :
    Fintype (NarrowRayClassGroup 𝔫) :=
  @Fintype.ofFinite _ (finite_rayClassGroup (narrowRayModulus 𝔫))

/-- Chosen integral ideal representative `𝔞_d` of `d`, prime to `p * 𝔫`. -/
def diaRepData (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (d : NarrowRayClassGroup 𝔫) :
    integralIdealsPrimeTo (narrowRayModulus (levelMulNat (F := F) (prime_ne_zero p) 𝔫)) :=
  (exists_primeTo_integralIdeal_in_rayClass (prime_ne_zero p) 𝔫 d).choose

/-- Underlying integral ideal `𝔞_d ⊆ 𝓞 F`. -/
def diaRep (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (d : NarrowRayClassGroup 𝔫) :
    Ideal (𝓞 F) :=
  (diaRepData p 𝔫 d).1

theorem diaRep_ne_bot (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (d : NarrowRayClassGroup 𝔫) :
    diaRep p 𝔫 d ≠ ⊥ :=
  (exists_primeTo_integralIdeal_in_rayClass (prime_ne_zero p) 𝔫 d).choose_spec.1

theorem coprime_absNorm_diaRep (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) : (Ideal.absNorm (diaRep p 𝔫 d)).Coprime p :=
  (exists_primeTo_integralIdeal_in_rayClass (prime_ne_zero p) 𝔫 d).choose_spec.2.1

theorem idealClass_diaRep (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) :
    idealClass (narrowRayModulus 𝔫)
      (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat (prime_ne_zero p) 𝔫)
        (diaRepData p 𝔫 d)) = d :=
  (exists_primeTo_integralIdeal_in_rayClass (prime_ne_zero p) 𝔫 d).choose_spec.2.2

theorem not_dvd_absNorm_diaRep (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) : ¬ p ∣ Ideal.absNorm (diaRep p 𝔫 d) := fun h ↦
  (Fact.out : p.Prime).one_lt.ne'
    (Nat.Coprime.eq_one_of_dvd (coprime_absNorm_diaRep p 𝔫 d).symm h)

theorem absNorm_diaRep_ne_zero (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) : Ideal.absNorm (diaRep p 𝔫 d) ≠ 0 := fun h ↦
  diaRep_ne_bot p 𝔫 d (Ideal.absNorm_eq_zero_iff.mp h)

/-- Product of the norms of all chosen representatives. -/
def diaRepNormProd (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  ∏ d : NarrowRayClassGroup 𝔫, Ideal.absNorm (diaRep p 𝔫 d)

theorem diaRepNormProd_ne_zero (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    diaRepNormProd p 𝔫 ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun d _ ↦ absNorm_diaRep_ne_zero p 𝔫 d

theorem not_dvd_diaRepNormProd (p : ℕ) [hp : Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    ¬ p ∣ diaRepNormProd p 𝔫 := by
  intro h
  obtain ⟨d, -, hd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp.out) _).mp h
  exact not_dvd_absNorm_diaRep p 𝔫 d hd

theorem absNorm_diaRep_dvd_diaRepNormProd (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) : Ideal.absNorm (diaRep p 𝔫 d) ∣ diaRepNormProd p 𝔫 :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ d)

/-- Enlarged auxiliary level `m_aux' := primeToPNorm p 𝔫 * ∏ d, N(𝔞_d)`. -/
def mAuxTrue (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  primeToPNorm p 𝔫 * diaRepNormProd p 𝔫

instance instNeZero_mAuxTrue (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    NeZero (mAuxTrue p 𝔫) :=
  ⟨mul_ne_zero (primeToPNorm_ne_zero p 𝔫) (diaRepNormProd_ne_zero p 𝔫)⟩

theorem not_dvd_mAuxTrue (p : ℕ) [hp : Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    ¬ p ∣ mAuxTrue p 𝔫 := fun h ↦
  ((hp.out.prime.dvd_or_dvd h).elim (not_dvd_primeToPNorm p 𝔫) (not_dvd_diaRepNormProd p 𝔫))

theorem primeToPNorm_dvd_mAuxTrue (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    primeToPNorm p 𝔫 ∣ mAuxTrue p 𝔫 :=
  dvd_mul_right _ _

theorem absNorm_diaRep_dvd_mAuxTrue (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (d : NarrowRayClassGroup 𝔫) : Ideal.absNorm (diaRep p 𝔫 d) ∣ mAuxTrue p 𝔫 :=
  (absNorm_diaRep_dvd_diaRepNormProd p 𝔫 d).trans (dvd_mul_left _ _)

end DiaRep

section TrueSetupDef

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- True-cover unramified setup over `O_unr` with enlarged auxiliary level `mAuxTrue p 𝔫`. -/
abbrev TrueSetup (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    Type 2 :=
  S7CommonUnramifiedSetup P p (mAuxTrue p 𝔫) (not_dvd_mAuxTrue p 𝔫)

/-- Unconditional constructor of `TrueSetup P p 𝔫`. -/
def mkTrueSetup (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    TrueSetup P p 𝔫 :=
  mkS7CommonUnramifiedSetup P p (mAuxTrue p 𝔫) (not_dvd_mAuxTrue p 𝔫)

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem finiteType_int_OGlob (M : S7CommonGlobalModels P p m_aux hpm) :
    Algebra.FiniteType ℤ M.OGlob :=
  finiteType_int_cycAway _ _

/-- Any divisor of `m_aux` is a unit in `M.OGlob = CycAway (M_glob * m_aux) (M_glob * m_aux)`. -/
theorem isUnit_natCast_OGlob_of_dvd (M : S7CommonGlobalModels P p m_aux hpm) {N : ℕ}
    (hN : N ∣ m_aux) : IsUnit (N : M.OGlob) := by
  have hD := IsLocalization.Away.algebraMap_isUnit (S := M.OGlob)
    ((M.M_glob * m_aux : ℕ) : 𝓞 (CyclotomicField (M.M_glob * m_aux) ℚ))
  have hD' : IsUnit ((M.M_glob * m_aux : ℕ) : M.OGlob) := by
    rwa [map_natCast] at hD
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (hN.trans (dvd_mul_left _ _))) hD'

/-- Every natural number prime to `p` is a unit in `U.S.OUnr`. -/
theorem isUnit_natCast_OUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) {N : ℕ} (hpN : ¬ p ∣ N) :
    IsUnit (N : U.S.OUnr) := by
  have hZp : IsUnit (N : ℤ_[p]) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast,
      ZMod.natCast_eq_zero_iff]
    exact hpN
  let : Algebra ℤ_[p] U.S.OUnr := U.E.algPadic
  simpa [map_natCast] using hZp.map (algebraMap ℤ_[p] U.S.OUnr)

variable {𝔫 : (Ideal (𝓞 F))⁰}

/-- Every `N(𝔞_d)` is a unit in `U.G.OGlob` for `U : TrueSetup P p 𝔫`. -/
theorem isUnit_absNorm_diaRep_OGlob (U : TrueSetup P p 𝔫) (d : NarrowRayClassGroup 𝔫) :
    IsUnit ((Ideal.absNorm (diaRep p 𝔫 d) : ℕ) : U.G.OGlob) :=
  isUnit_natCast_OGlob_of_dvd U.G (absNorm_diaRep_dvd_mAuxTrue p 𝔫 d)

/-- `primeToPNorm p 𝔫` is a unit in `U.G.OGlob` for `U : TrueSetup P p 𝔫`. -/
theorem isUnit_primeToPNorm_OGlob (U : TrueSetup P p 𝔫) :
    IsUnit ((primeToPNorm p 𝔫 : ℕ) : U.G.OGlob) :=
  isUnit_natCast_OGlob_of_dvd U.G (primeToPNorm_dvd_mAuxTrue p 𝔫)

end TrueSetupDef

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
