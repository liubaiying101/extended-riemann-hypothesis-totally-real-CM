module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
public import Lib.HilbertModularForms.Silliman.DegreeOne.OddCoverageTrace
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Positivity

/-!
# Global-to-Local Cyclotomic Ring Extensions `CycAway m m → R_loc → E.O' → R'`

For any `m > 0` coprime to `p` and `E : UnramifiedCyclotomicExt p ℤ_[p] m`:
1. Constructs the injective homomorphism `cycAwayToUnrO' : CycAway m m →+* E.O'`.
2. Pulls back `maximalIdeal E.O'` to a height-one prime `𝔭` of `CycAway m m`, forming the DVR
   `R_loc := Localization.AtPrime 𝔭` (`FractionRing R_loc ≃+* CyclotomicField m ℚ`).
3. Proves `Module.Flat R_loc E.O'` and `Module.Flat R_loc (extRing (unrExtDataOfCyclotomic E) R)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsLocalRing NumberField
open Lib.BrumerStark Lib.HilbertModularForms.Geometry.DelignePappas
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

theorem charZero_unrO' {p : ℕ} [Fact p.Prime] {m : ℕ}
    (E : UnramifiedCyclotomicExt p ℤ_[p] m) : CharZero E.O' :=
  ⟨fun a b hab ↦ Nat.cast_injective (R := ℤ_[p]) <|
    (@Ribet.algebraMap_padicInt_injective_of_dvr p _ E.O' _ _ _ E.algO E.finO) (by
      simpa only [map_natCast] using hab)⟩

/-- Embedding `CyclotomicField m ℚ →+* FractionRing E.O'` for `E : UnramifiedCyclotomicExt p ℤ_[p] m`. -/
def cyclotomicFieldToFractionRing {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    (E : UnramifiedCyclotomicExt p ℤ_[p] m) :
    CyclotomicField m ℚ →+* FractionRing E.O' := by
  classical
  let K' := FractionRing E.O'
  have : CharZero E.O' := charZero_unrO' E
  have : CharZero K' := IsFractionRing.charZero (R := E.O')
  letI : Algebra ℚ K' := RingHom.toAlgebra (Rat.castHom K')
  have : NeZero m := ⟨hm.ne'⟩
  let ζK' : K' := algebraMap E.O' K' E.ζ
  have hζK' : IsPrimitiveRoot ζK' m :=
    E.hζ.map_of_injective (IsFractionRing.injective E.O' K')
  have hpoly0 : (Polynomial.X ^ m - 1 : Polynomial K') ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero hm (1 : K')
  have hsplitsX : (Polynomial.X ^ m - 1 : Polynomial K').Splits := by
    rw [Polynomial.splits_iff_card_roots]
    have hsub : (Finset.image (fun i : ℕ ↦ ζK' ^ i) (Finset.range m)).val ≤
        (Polynomial.X ^ m - 1 : Polynomial K').roots := by
      rw [Multiset.le_iff_subset (Finset.image _ _).nodup]
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
      rw [Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm i m,
        pow_mul, hζK'.pow_eq_one, one_pow, sub_self]
    have hcard_img : (Finset.image (fun i : ℕ ↦ ζK' ^ i) (Finset.range m)).card = m := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range m
      · intro i hi j hj hij
        exact hζK'.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
    have hle := Multiset.card_le_card hsub
    have hdeg_le : (Polynomial.X ^ m - 1 : Polynomial K').roots.card ≤
        (Polynomial.X ^ m - 1 : Polynomial K').natDegree := Polynomial.card_roots' _
    have hdeg : (Polynomial.X ^ m - 1 : Polynomial K').natDegree = m := by
      simpa using Polynomial.natDegree_X_pow_sub_C (n := m) (1 : K')
    rw [Finset.card_val, hcard_img] at hle
    omega
  have hdvd : Polynomial.cyclotomic m K' ∣ Polynomial.X ^ m - 1 :=
    Polynomial.cyclotomic.dvd_X_pow_sub_one m K'
  have hsplit : ((Polynomial.cyclotomic m ℚ).map (algebraMap ℚ K')).Splits := by
    have hsp : (Polynomial.cyclotomic m K').Splits := hsplitsX.of_dvd hpoly0 hdvd
    simpa [Polynomial.map_cyclotomic] using hsp
  exact (Polynomial.SplittingField.lift (Polynomial.cyclotomic m ℚ) hsplit).toRingHom

theorem cyclotomic_int_mem_unrO' {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    (E : UnramifiedCyclotomicExt p ℤ_[p] m) (a : 𝓞 (CyclotomicField m ℚ)) :
    ∃ b : E.O', algebraMap E.O' (FractionRing E.O') b =
      cyclotomicFieldToFractionRing hm E (a : CyclotomicField m ℚ) := by
  let Kglob := CyclotomicField m ℚ
  let K' := FractionRing E.O'
  have : CharZero E.O' := charZero_unrO' E
  have : CharZero K' := IsFractionRing.charZero (R := E.O')
  let fK := cyclotomicFieldToFractionRing hm E
  obtain ⟨q, hqmon, hq0⟩ := a.2
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨q.map (algebraMap ℤ E.O'), hqmon.map _, ?_⟩
  have hcomp : ((algebraMap E.O' K').comp (algebraMap ℤ E.O')) =
      fK.comp (algebraMap ℤ Kglob) := by
    ext z; simp
  have hq_a : Polynomial.eval₂ (algebraMap ℤ Kglob) (a : Kglob) q = 0 := hq0
  rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂]
  change fK (Polynomial.eval₂ (algebraMap ℤ Kglob) (a : Kglob) q) = 0
  rw [hq_a, map_zero]

def ringOfIntegersToUnrO' {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    (E : UnramifiedCyclotomicExt p ℤ_[p] m) : 𝓞 (CyclotomicField m ℚ) →+* E.O' :=
  have hinj : Function.Injective (algebraMap E.O' (FractionRing E.O')) :=
    IsFractionRing.injective E.O' (FractionRing E.O')
  { toFun := fun a ↦ (cyclotomic_int_mem_unrO' hm E a).choose
    map_one' := hinj ((cyclotomic_int_mem_unrO' hm E 1).choose_spec.trans (by simp))
    map_mul' := fun a b ↦ hinj <| by
      rw [map_mul, (cyclotomic_int_mem_unrO' hm E (a * b)).choose_spec,
        (cyclotomic_int_mem_unrO' hm E a).choose_spec,
        (cyclotomic_int_mem_unrO' hm E b).choose_spec]
      push_cast; rw [map_mul]
    map_zero' := hinj ((cyclotomic_int_mem_unrO' hm E 0).choose_spec.trans (by simp))
    map_add' := fun a b ↦ hinj <| by
      rw [map_add, (cyclotomic_int_mem_unrO' hm E (a + b)).choose_spec,
        (cyclotomic_int_mem_unrO' hm E a).choose_spec,
        (cyclotomic_int_mem_unrO' hm E b).choose_spec]
      push_cast; rw [map_add] }

theorem ringOfIntegersToUnrO'_m_isUnit {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m p) (E : UnramifiedCyclotomicExt p ℤ_[p] m) :
    IsUnit (ringOfIntegersToUnrO' hm E (m : 𝓞 (CyclotomicField m ℚ))) := by
  have hm_unit_padic : IsUnit (m : ℤ_[p]) := by
    rw [← not_not (a := IsUnit (m : ℤ_[p])), PadicInt.not_isUnit_iff,
      show ((m : ℤ_[p])) = ((m : ℤ) : ℤ_[p]) from by norm_cast,
      PadicInt.norm_intCast_lt_one_iff]
    intro hp
    exact (Fact.out : p.Prime).ne_one
      (Nat.eq_one_of_dvd_coprimes hcop.symm (dvd_refl p) (Int.natCast_dvd_natCast.mp hp))
  have heq : ringOfIntegersToUnrO' hm E (m : 𝓞 (CyclotomicField m ℚ)) =
      (@algebraMap ℤ_[p] E.O' _ _ E.algO) (m : ℤ_[p]) := by
    simp only [map_natCast]
  rw [heq]
  exact hm_unit_padic.map (@algebraMap ℤ_[p] E.O' _ _ E.algO)

/-- Embedding `CycAway m m →+* E.O'` for `E : UnramifiedCyclotomicExt p ℤ_[p] m`. -/
def cycAwayToUnrO' {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m p)
    (E : UnramifiedCyclotomicExt p ℤ_[p] m) : CycAway m m →+* E.O' :=
  IsLocalization.Away.lift (m : 𝓞 (CyclotomicField m ℚ)) (ringOfIntegersToUnrO'_m_isUnit hm hcop E)

theorem cycAwayToUnrO'_injective {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m p) (E : UnramifiedCyclotomicExt p ℤ_[p] m) :
    Function.Injective (cycAwayToUnrO' hm hcop E) := by
  let Kglob := CyclotomicField m ℚ
  let K' := FractionRing E.O'
  have hcomp : (algebraMap E.O' K').comp (cycAwayToUnrO' hm hcop E) =
      (cyclotomicFieldToFractionRing hm E).comp (awayLift m hm.ne') := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (m : 𝓞 Kglob))
    ext a
    simp only [RingHom.comp_apply, cycAwayToUnrO']
    change algebraMap E.O' K'
        ((IsLocalization.Away.lift (m : 𝓞 Kglob) (ringOfIntegersToUnrO'_m_isUnit hm hcop E))
          (algebraMap (𝓞 Kglob) (CycAway m m) a)) =
      cyclotomicFieldToFractionRing hm E (awayLift m hm.ne' (algebraMap (𝓞 Kglob) (CycAway m m) a))
    rw [IsLocalization.Away.lift_eq, awayLift_algebraMap]
    exact (cyclotomic_int_mem_unrO' hm E a).choose_spec
  intro x y hxy
  have h1 := congrArg (algebraMap E.O' K') hxy
  rw [← RingHom.comp_apply, ← RingHom.comp_apply, hcomp] at h1
  exact awayLift_injective m hm.ne' ((cyclotomicFieldToFractionRing hm E).injective h1)

/-- Local DVR `R_loc := Localization.AtPrime 𝔭` of `CycAway m m` embedding flatly into `E.O'`,
with `FractionRing R_loc ≃+* CyclotomicField m ℚ` and `Module.Flat R_loc (extRing E R)`. -/
structure RLocCyclotomicBridge (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m p) (E : UnramifiedCyclotomicExt p ℤ_[p] m) : Type where
  𝔭 : Ideal (CycAway m m)
  h𝔭_prime : 𝔭.IsPrime
  h𝔭_ne_bot : 𝔭 ≠ ⊥
  hp_mem : (p : CycAway m m) ∈ 𝔭
  rLocToO' : Localization.AtPrime 𝔭 →+* E.O'
  hrLocToO'_inj : Function.Injective rLocToO'
  hmaximal_comap : maximalIdeal (Localization.AtPrime 𝔭) ≤ (maximalIdeal E.O').comap rLocToO'

attribute [instance] RLocCyclotomicBridge.h𝔭_prime

theorem prime_mem_maximalIdeal_unrO' {p : ℕ} [Fact p.Prime] {m : ℕ}
    (E : UnramifiedCyclotomicExt p ℤ_[p] m) : (p : E.O') ∈ maximalIdeal E.O' := by
  let : Algebra ℤ_[p] E.O' := E.algO
  have : Module.Finite ℤ_[p] E.O' := E.finO
  rw [mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  have hp_mem : (p : ℤ_[p]) ∈ Ring.jacobson ℤ_[p] := by
    rw [Ring.mem_jacobson_iff]
    intro x
    rw [add_comm, PadicInt.isUnit_iff]
    have hxp : ‖(p : ℤ_[p]) * x‖ < 1 := by
      rw [norm_mul, PadicInt.norm_p]
      refine (mul_le_of_le_one_right (inv_nonneg.mpr (by positivity))
        (PadicInt.norm_le_one _)).trans_lt ?_
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : ℤ_[p]))
      (by rw [norm_one]; exact hxp.ne')).trans (by rw [norm_one, max_eq_left hxp.le])
  have hle : (⊤ : Submodule ℤ_[p] E.O') ≤
      Ideal.span {(p : ℤ_[p])} • (⊤ : Submodule ℤ_[p] E.O') := fun x _ ↦ by
    have hsm : (p : ℤ_[p]) • (((u⁻¹ : (E.O')ˣ) : E.O') * x) = x := by
      rw [Algebra.smul_def, map_natCast, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
    rw [← hsm]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  have hbot : (⊤ : Submodule ℤ_[p] E.O') = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ Module.Finite.fg_top hle
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem))
  have h1 : (1 : E.O') ∈ (⊥ : Submodule ℤ_[p] E.O') := hbot ▸ Submodule.mem_top
  simp at h1

/-- Construct `RLocCyclotomicBridge` from any `E : UnramifiedCyclotomicExt p ℤ_[p] m`. -/
def mkRLocCyclotomicBridge {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m p) (E : UnramifiedCyclotomicExt p ℤ_[p] m) :
    RLocCyclotomicBridge p hm hcop E := by
  let f := cycAwayToUnrO' hm hcop E
  let 𝔭 : Ideal (CycAway m m) := (maximalIdeal E.O').comap f
  have h𝔭_prime : 𝔭.IsPrime := Ideal.IsPrime.comap f
  have hp_mem : (p : CycAway m m) ∈ 𝔭 := by
    simpa [𝔭, Ideal.mem_comap] using prime_mem_maximalIdeal_unrO' E
  have : NeZero m := ⟨hm.ne'⟩
  have h_charZero : CharZero (CycAway m m) := charZero_cycAway m m hm.ne'
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp_mem
  let rLocToO' : Localization.AtPrime 𝔭 →+* E.O' :=
    IsLocalization.lift (M := 𝔭.primeCompl) (g := f) fun ⟨s, hs⟩ ↦
      IsLocalRing.notMem_maximalIdeal.mp hs
  have hrLocToO'_inj : Function.Injective rLocToO' := by
    intro x y hxy
    obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl x
    obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl y
    have hmul : rLocToO' (IsLocalization.mk' _ a₁ s₁ * algebraMap _ _ s₁.1 * algebraMap _ _ s₂.1) =
        rLocToO' (IsLocalization.mk' _ a₂ s₂ * algebraMap _ _ s₁.1 * algebraMap _ _ s₂.1) := by
      rw [map_mul, map_mul, map_mul, map_mul, hxy]
    have h1 : IsLocalization.mk' (Localization.AtPrime 𝔭) a₁ s₁ *
          algebraMap (CycAway m m) _ s₁.1 * algebraMap (CycAway m m) _ s₂.1 =
        algebraMap (CycAway m m) _ (a₁ * s₂.1) := by
      rw [IsLocalization.mk'_spec, map_mul]
    have h2 : IsLocalization.mk' (Localization.AtPrime 𝔭) a₂ s₂ *
          algebraMap (CycAway m m) _ s₁.1 * algebraMap (CycAway m m) _ s₂.1 =
        algebraMap (CycAway m m) _ (a₂ * s₁.1) := by
      rw [mul_right_comm, IsLocalization.mk'_spec, map_mul]
    rw [h1, h2] at hmul
    have hmul' : f (a₁ * s₂.1) = f (a₂ * s₁.1) := by
      simpa only [rLocToO', IsLocalization.lift_eq] using hmul
    have heq := cycAwayToUnrO'_injective hm hcop E hmul'
    exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap (CycAway m m) _)
      (by simpa [mul_comm] using heq))
  have hmax : maximalIdeal (Localization.AtPrime 𝔭) ≤ (maximalIdeal E.O').comap rLocToO' := by
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl x
    have ha : a ∈ 𝔭 := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ 𝔭 a s).mp hx
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hmul : rLocToO' (IsLocalization.mk' _ a s) * f s.1 = f a := by
      have hs_eq : rLocToO' (algebraMap _ _ s.1) = f s.1 := IsLocalization.lift_eq _ s.1
      have ha_eq : rLocToO' (algebraMap _ _ a) = f a := IsLocalization.lift_eq _ a
      rw [← hs_eq, ← map_mul, IsLocalization.mk'_spec, ha_eq]
    exact ((mem_maximalIdeal _).mp ha) (hmul ▸ hu.mul (IsLocalRing.notMem_maximalIdeal.mp s.2))
  exact ⟨𝔭, h𝔭_prime, h𝔭_ne_bot, hp_mem, rLocToO', hrLocToO'_inj, hmax⟩

section BridgeInstances

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m} (B : RLocCyclotomicBridge p hm hcop E)

abbrev RLocCyclotomicBridge.RLoc : Type := Localization.AtPrime B.𝔭

instance : IsDomain B.RLoc :=
  have : NeZero m := ⟨hm.ne'⟩
  have : IsDomain (CycAway m m) := isDomain_cycAway m m
  IsLocalization.isDomain_localization B.𝔭.primeCompl_le_nonZeroDivisors

instance : IsDiscreteValuationRing B.RLoc :=
  have : NeZero m := ⟨hm.ne'⟩
  have : IsDomain (CycAway m m) := isDomain_cycAway m m
  have : IsDedekindDomain (CycAway m m) := isDedekindDomain_cycAway m m
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (CycAway m m)
    B.h𝔭_ne_bot B.RLoc

instance : CharZero B.RLoc :=
  have : NeZero m := ⟨hm.ne'⟩
  have : CharZero (CycAway m m) := charZero_cycAway m m hm.ne'
  have : IsDomain (CycAway m m) := isDomain_cycAway m m
  charZero_of_injective_ringHom
    (IsLocalization.injective B.RLoc B.𝔭.primeCompl_le_nonZeroDivisors)

/-- `E.O'` is flat over `B.RLoc` (`IsDiscreteValuationRing` + torsion-free). -/
theorem RLocCyclotomicBridge.moduleFlat_O' :
    letI : Algebra B.RLoc E.O' := B.rLocToO'.toAlgebra
    Module.Flat B.RLoc E.O' := by
  let : Algebra B.RLoc E.O' := B.rLocToO'.toAlgebra
  have : Module.IsTorsionFree B.RLoc E.O' :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr B.hrLocToO'_inj
  infer_instance

/-- `extRing (unrExtDataOfCyclotomic E) R = R ⊗[ℤ_[p]] E.O'` is flat over `B.RLoc`. -/
theorem RLocCyclotomicBridge.moduleFlat_extRing
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] :
    let E₀ := unrExtDataOfCyclotomic E
    letI : Algebra E₀.O' (extRing E₀ R) := instAlgebra_O'_extRing E₀ R
    letI : Algebra B.RLoc (extRing E₀ R) :=
      ((algebraMap E₀.O' (extRing E₀ R)).comp B.rLocToO').toAlgebra
    Module.Flat B.RLoc (extRing E₀ R) := by
  intro E₀
  let f : B.RLoc →+* E₀.O' := B.rLocToO'
  let : Algebra B.RLoc E₀.O' := f.toAlgebra
  let : Algebra E₀.O' (extRing E₀ R) := instAlgebra_O'_extRing E₀ R
  let g : E₀.O' →+* extRing E₀ R := algebraMap E₀.O' (extRing E₀ R)
  let : Algebra B.RLoc (extRing E₀ R) := (g.comp f).toAlgebra
  have : IsScalarTower B.RLoc E₀.O' (extRing E₀ R) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat B.RLoc E₀.O' := B.moduleFlat_O'
  have : Module.Free E₀.O' (extRing E₀ R) := instModuleFree_O'_extRing E₀ R
  exact Module.Flat.trans B.RLoc E₀.O' (extRing E₀ R)

/-- Canonical injective homomorphism `B.RLoc →+* CyclotomicField m ℚ`. -/
def RLocCyclotomicBridge.toCyclotomicField : B.RLoc →+* CyclotomicField m ℚ :=
  IsLocalization.lift (M := B.𝔭.primeCompl) (g := awayLift m hm.ne') fun ⟨_, hs⟩ ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦
      have : NeZero m := ⟨hm.ne'⟩
      have : IsDomain (CycAway m m) := isDomain_cycAway m m
      nonZeroDivisors.ne_zero (B.𝔭.primeCompl_le_nonZeroDivisors hs)
        (awayLift_injective m hm.ne' (h0.trans (map_zero _).symm))

theorem RLocCyclotomicBridge.toCyclotomicField_injective :
    Function.Injective B.toCyclotomicField := by
  intro x y hxy
  obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective B.𝔭.primeCompl x
  obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective B.𝔭.primeCompl y
  have hmul : B.toCyclotomicField (IsLocalization.mk' _ a₁ s₁ * algebraMap _ _ s₁.1 * algebraMap _ _ s₂.1) =
      B.toCyclotomicField (IsLocalization.mk' _ a₂ s₂ * algebraMap _ _ s₁.1 * algebraMap _ _ s₂.1) := by
    rw [map_mul, map_mul, map_mul, map_mul, hxy]
  have h1 : IsLocalization.mk' B.RLoc a₁ s₁ * algebraMap (CycAway m m) _ s₁.1 *
        algebraMap (CycAway m m) _ s₂.1 = algebraMap (CycAway m m) _ (a₁ * s₂.1) := by
    rw [IsLocalization.mk'_spec, map_mul]
  have h2 : IsLocalization.mk' B.RLoc a₂ s₂ * algebraMap (CycAway m m) _ s₁.1 *
        algebraMap (CycAway m m) _ s₂.1 = algebraMap (CycAway m m) _ (a₂ * s₁.1) := by
    rw [mul_right_comm, IsLocalization.mk'_spec, map_mul]
  rw [h1, h2] at hmul
  have hmul' : awayLift m hm.ne' (a₁ * s₂.1) = awayLift m hm.ne' (a₂ * s₁.1) := by
    simpa only [RLocCyclotomicBridge.toCyclotomicField, IsLocalization.lift_eq] using hmul
  exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap (CycAway m m) _)
    (by simpa [mul_comm] using awayLift_injective m hm.ne' hmul'))

/-- `CyclotomicField m ℚ` is a field of fractions of `B.RLoc` via `B.toCyclotomicField`. -/
theorem RLocCyclotomicBridge.isFractionRing_cyclotomicField :
    letI : Algebra B.RLoc (CyclotomicField m ℚ) := B.toCyclotomicField.toAlgebra
    IsFractionRing B.RLoc (CyclotomicField m ℚ) := by
  let Kglob := CyclotomicField m ℚ
  let : Algebra B.RLoc Kglob := B.toCyclotomicField.toAlgebra
  have hinj : Function.Injective (algebraMap B.RLoc Kglob) := B.toCyclotomicField_injective
  exact
    { map_units := fun ⟨_, hx⟩ ↦ isUnit_iff_ne_zero.mpr fun h0 ↦
        nonZeroDivisors.ne_zero hx (hinj (h0.trans (map_zero _).symm))
      surj := fun z ↦ by
        obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 Kglob) z
        let a' : B.RLoc := algebraMap (CycAway m m) B.RLoc (algebraMap (𝓞 Kglob) (CycAway m m) a)
        let b' : B.RLoc := algebraMap (CycAway m m) B.RLoc (algebraMap (𝓞 Kglob) (CycAway m m) b)
        have ha_eq : algebraMap B.RLoc Kglob a' = (a : Kglob) := by
          change B.toCyclotomicField (algebraMap (CycAway m m) B.RLoc _) = _
          rw [RLocCyclotomicBridge.toCyclotomicField, IsLocalization.lift_eq, awayLift_algebraMap]
        have hb_eq : algebraMap B.RLoc Kglob b' = (b : Kglob) := by
          change B.toCyclotomicField (algebraMap (CycAway m m) B.RLoc _) = _
          rw [RLocCyclotomicBridge.toCyclotomicField, IsLocalization.lift_eq, awayLift_algebraMap]
        have hb0 : b' ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero] at hb_eq
          exact nonZeroDivisors.ne_zero hb
            (IsFractionRing.injective (𝓞 Kglob) Kglob (hb_eq.symm.trans (map_zero _).symm))
        refine ⟨⟨a', ⟨b', mem_nonZeroDivisors_of_ne_zero hb0⟩⟩, ?_⟩
        rw [ha_eq, hb_eq]
        have hbK : (b : Kglob) ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb
          (IsFractionRing.injective (𝓞 Kglob) Kglob (h0.trans (map_zero _).symm))
        rw [← hab, div_mul_cancel₀ _ hbK]
      exists_of_eq := fun h ↦ ⟨1, by simpa using hinj h⟩ }

end BridgeInstances

end Lib.HilbertModularForms.Silliman.DegreeOne
