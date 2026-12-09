module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ConstTermBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramFieldEmb
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Global-to-Local Level-`N` Cyclotomic Bridge (`g = 1`)

For `m ∣ N`, constructs the compatible embedding `cycFieldEmb : CyclotomicField m ℚ →+*
CyclotomicField N ℚ`, lifts `B.𝔭` via Going-Up to a nonzero prime `𝔔` of `𝓞 (CyclotomicField N ℚ)`,
and proves `K_m ∩ R_N = B.RLoc` for `R_N := Localization.AtPrime 𝔔`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField Lib.BrumerStark Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CyclotomicEmbedding

theorem cyclotomicFieldToComplex_range_eq_closure (N : ℕ) [NeZero N] :
    (cyclotomicFieldToComplex N).fieldRange = Subfield.closure {z : ℂ | z ^ N = 1} := by
  have : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  refine le_antisymm ?_ (Subfield.closure_le.mpr fun w hw ↦ ?_)
  · rintro _ ⟨x, rfl⟩
    exact cyclotomicFieldToComplex_mem_closure N x
  · obtain ⟨ζ, hζ_cyc⟩ := ((isCyclotomicExtension_iff {N} ℚ (CyclotomicField N ℚ)).mp
      (CyclotomicField.isCyclotomicExtension N ℚ)).1 (Set.mem_singleton N) (NeZero.ne N)
    have hζ : IsPrimitiveRoot (cyclotomicFieldToComplex N ζ) N :=
      hζ_cyc.map_of_injective (cyclotomicFieldToComplex N).injective
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hw
    exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

/-- Isomorphism `CyclotomicField N ℚ ≃+* Subfield.closure {z : ℂ | z ^ N = 1}`. -/
def cyclotomicFieldComplexEquiv (N : ℕ) [NeZero N] :
    CyclotomicField N ℚ ≃+* Subfield.closure {z : ℂ | z ^ N = 1} :=
  RingEquiv.ofBijective
    ((cyclotomicFieldToComplex N).codRestrict (Subfield.closure {z : ℂ | z ^ N = 1})
      (cyclotomicFieldToComplex_mem_closure N))
    ⟨fun _ _ h ↦ (cyclotomicFieldToComplex N).injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      rw [← cyclotomicFieldToComplex_range_eq_closure N] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩⟩

@[simp]
theorem coe_cyclotomicFieldComplexEquiv (N : ℕ) [NeZero N] (x : CyclotomicField N ℚ) :
    ((cyclotomicFieldComplexEquiv N x : Subfield.closure {z : ℂ | z ^ N = 1}) : ℂ) =
      cyclotomicFieldToComplex N x := rfl

/-- Embedding `CyclotomicField m ℚ →+* CyclotomicField N ℚ` compatible with `cyclotomicFieldToComplex`. -/
def cycFieldEmb {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    CyclotomicField m ℚ →+* CyclotomicField N ℚ :=
  (cyclotomicFieldComplexEquiv N).symm.toRingHom.comp (cycFieldToCycN hmN)

@[simp]
theorem cyclotomicFieldToComplex_cycFieldEmb {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (x : CyclotomicField m ℚ) :
    cyclotomicFieldToComplex N (cycFieldEmb hmN x) = cyclotomicFieldToComplex m x := by
  change ((cyclotomicFieldComplexEquiv N ((cyclotomicFieldComplexEquiv N).symm
    (cycFieldToCycN hmN x)) : Subfield.closure {z : ℂ | z ^ N = 1}) : ℂ) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

theorem cycFieldEmb_int_mem_ringOfIntegers {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (a : 𝓞 (CyclotomicField m ℚ)) :
    IsIntegral ℤ (cycFieldEmb hmN (a : CyclotomicField m ℚ)) := by
  obtain ⟨p, hp, hpa⟩ := a.2
  refine ⟨p, hp, ?_⟩
  let a₀ : CyclotomicField m ℚ := a
  have hc : (cycFieldEmb hmN).comp (algebraMap ℤ (CyclotomicField m ℚ)) =
      algebraMap ℤ (CyclotomicField N ℚ) := by
    ext z; simp
  have h0 : Polynomial.eval₂ (algebraMap ℤ (CyclotomicField m ℚ)) a₀ p = 0 := hpa
  have h := congrArg (cycFieldEmb hmN) h0
  rw [Polynomial.hom_eval₂, hc, map_zero] at h
  exact h

/-- Ring homomorphism on rings of integers induced by `cycFieldEmb hmN`. -/
def cycFieldEmbOK {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) :
    𝓞 (CyclotomicField m ℚ) →+* 𝓞 (CyclotomicField N ℚ) where
  toFun a := ⟨cycFieldEmb hmN (a : CyclotomicField m ℚ), cycFieldEmb_int_mem_ringOfIntegers hmN a⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext ((cycFieldEmb hmN).map_mul (a : CyclotomicField m ℚ)
    (b : CyclotomicField m ℚ))
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext ((cycFieldEmb hmN).map_add (a : CyclotomicField m ℚ)
    (b : CyclotomicField m ℚ))

end CyclotomicEmbedding

section LocalLiftBridge

/-- DVR `R_N := Localization.AtPrime 𝔔` of `𝓞 (CyclotomicField N ℚ)` lying over `B.𝔭`, with
`K_m ∩ R_N = B.RLoc`. -/
structure CuspLocalLiftBridge {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m}
    {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) where
  𝔔 : Ideal (𝓞 (CyclotomicField N ℚ))
  h𝔔_prime : 𝔔.IsPrime
  h𝔔_ne_bot : 𝔔 ≠ ⊥
  h𝔔_comap : 𝔔.comap (cycFieldEmbOK hmN) = B.𝔭.comap (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m m))

attribute [instance] CuspLocalLiftBridge.h𝔔_prime

/-- Construct `CuspLocalLiftBridge` via Going-Up on `𝓞 K_m → 𝓞 K_N`. -/
def mkCuspLocalLiftBridge {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m}
    {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    CuspLocalLiftBridge B hmN := by
  let Om := 𝓞 (CyclotomicField m ℚ)
  let ON := 𝓞 (CyclotomicField N ℚ)
  letI : Algebra Om ON := (cycFieldEmbOK hmN).toAlgebra
  let 𝔭₀ : Ideal Om := B.𝔭.comap (algebraMap Om (CycAway m m))
  have h𝔭₀_prime : 𝔭₀.IsPrime := Ideal.IsPrime.comap _
  have hp_mem_𝔭₀ : (p : Om) ∈ 𝔭₀ := by simpa [𝔭₀, Ideal.mem_comap] using B.hp_mem
  have h𝔭₀_ne_bot : 𝔭₀ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hp_mem_𝔭₀
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp_mem_𝔭₀
  have hint : Algebra.IsIntegral Om ON := ⟨fun x ↦ by
    obtain ⟨q, hqmon, hq0⟩ := x.2
    refine ⟨q.map (algebraMap ℤ Om), hqmon.map _, ?_⟩
    have hq0' : Polynomial.eval₂ (algebraMap ℤ ON) x q = 0 := by
      apply Subtype.ext
      have hc0 : (algebraMap ON (CyclotomicField N ℚ)).comp (algebraMap ℤ ON) =
          algebraMap ℤ (CyclotomicField N ℚ) := by ext z; simp
      have h1 : (algebraMap ON (CyclotomicField N ℚ)) (Polynomial.eval₂ (algebraMap ℤ ON) x q) =
          Polynomial.eval₂ ((algebraMap ON (CyclotomicField N ℚ)).comp (algebraMap ℤ ON))
            (algebraMap ON (CyclotomicField N ℚ) x) q :=
        Polynomial.hom_eval₂ q (algebraMap ℤ ON) (algebraMap ON (CyclotomicField N ℚ)) x
      rw [hc0] at h1
      change (algebraMap ON (CyclotomicField N ℚ)) (Polynomial.eval₂ (algebraMap ℤ ON) x q) = 0
      rw [h1]
      exact hq0
    have hc' : ((algebraMap Om ON).comp (algebraMap ℤ Om)) = algebraMap ℤ ON := by
      ext z; simp
    rw [Polynomial.eval₂_map, hc']
    exact hq0'⟩
  have hker : RingHom.ker (algebraMap Om ON) ≤ 𝔭₀ := fun x hx ↦ by
    rw [RingHom.mem_ker, RingHom.algebraMap_toAlgebra] at hx
    have h0 : x = 0 := by
      apply Subtype.ext
      have hval : (cycFieldEmb hmN) (x : CyclotomicField m ℚ) = 0 := congrArg Subtype.val hx
      exact (cycFieldEmb hmN).injective (hval.trans (map_zero _).symm)
    rw [h0]
    exact 𝔭₀.zero_mem
  have : FaithfulSMul Om ON := (faithfulSMul_iff_algebraMap_injective Om ON).mpr fun x y hxy ↦
    Subtype.ext <| by
      rw [RingHom.algebraMap_toAlgebra] at hxy
      exact (cycFieldEmb hmN).injective (congrArg Subtype.val hxy)
  have hEx : ∃ 𝔔 : Ideal ON, 𝔔.IsPrime ∧ Ideal.under Om 𝔔 = 𝔭₀ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔭₀ hker
  let 𝔔 := hEx.choose
  have h𝔔_prime : 𝔔.IsPrime := hEx.choose_spec.1
  have hLies : 𝔔.LiesOver 𝔭₀ := ⟨hEx.choose_spec.2.symm⟩
  have h𝔔_ne_bot : 𝔔 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭₀_ne_bot 𝔔
  have h𝔔_comap : 𝔔.comap (cycFieldEmbOK hmN) = 𝔭₀ := hEx.choose_spec.2
  exact ⟨𝔔, h𝔔_prime, h𝔔_ne_bot, h𝔔_comap⟩

section Instances
variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m} {B : RLocCyclotomicBridge p hm hcop E}
  {N : ℕ} [NeZero N] {hmN : m ∣ N} (C : CuspLocalLiftBridge B hmN)

abbrev CuspLocalLiftBridge.RLocN : Type := Localization.AtPrime C.𝔔

instance : IsDomain C.RLocN :=
  IsLocalization.isDomain_localization C.𝔔.primeCompl_le_nonZeroDivisors

instance : IsDiscreteValuationRing C.RLocN :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
    (𝓞 (CyclotomicField N ℚ)) C.h𝔔_ne_bot C.RLocN

instance : CharZero C.RLocN :=
  charZero_of_injective_ringHom
    (IsLocalization.injective C.RLocN C.𝔔.primeCompl_le_nonZeroDivisors)

/-- Canonical injective embedding `C.RLocN →+* CyclotomicField N ℚ`. -/
def CuspLocalLiftBridge.rNToKN : C.RLocN →+* CyclotomicField N ℚ :=
  IsLocalization.lift (M := C.𝔔.primeCompl)
    (g := algebraMap (𝓞 (CyclotomicField N ℚ)) (CyclotomicField N ℚ)) fun ⟨_, hs⟩ ↦
      isUnit_iff_ne_zero.mpr fun h0 ↦
        nonZeroDivisors.ne_zero (C.𝔔.primeCompl_le_nonZeroDivisors hs)
          (IsFractionRing.injective (𝓞 (CyclotomicField N ℚ)) (CyclotomicField N ℚ)
            (h0.trans (map_zero _).symm))

theorem CuspLocalLiftBridge.rNToKN_injective : Function.Injective C.rNToKN := by
  intro x y hxy
  obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective C.𝔔.primeCompl x
  obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective C.𝔔.primeCompl y
  have h1 : IsLocalization.mk' C.RLocN a₁ s₁ * algebraMap _ _ s₁.1 * algebraMap _ _ s₂.1 =
      algebraMap _ _ (a₁ * s₂.1) := by rw [IsLocalization.mk'_spec, map_mul]
  have h2 : IsLocalization.mk' C.RLocN a₂ s₂ * algebraMap _ _ s₁.1 * algebraMap _ _ s₂.1 =
      algebraMap _ _ (a₂ * s₁.1) := by rw [mul_right_comm, IsLocalization.mk'_spec, map_mul]
  have hmul : C.rNToKN (algebraMap _ _ (a₁ * s₂.1)) = C.rNToKN (algebraMap _ _ (a₂ * s₁.1)) := by
    rw [← h1, ← h2, map_mul, map_mul, map_mul, map_mul, hxy]
  simp only [CuspLocalLiftBridge.rNToKN, IsLocalization.lift_eq] at hmul
  have heq := IsFractionRing.injective (𝓞 (CyclotomicField N ℚ)) (CyclotomicField N ℚ) hmul
  exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap _ _) (by simpa [mul_comm] using heq))

/-- Canonical injective embedding `C.RLocN →+* ℂ`. -/
def CuspLocalLiftBridge.rNToComplex : C.RLocN →+* ℂ :=
  (cyclotomicFieldToComplex N).comp C.rNToKN

theorem CuspLocalLiftBridge.rNToComplex_injective : Function.Injective C.rNToComplex :=
  (cyclotomicFieldToComplex N).injective.comp C.rNToKN_injective

def CuspLocalLiftBridge.omToRN : 𝓞 (CyclotomicField m ℚ) →+* C.RLocN :=
  (algebraMap (𝓞 (CyclotomicField N ℚ)) C.RLocN).comp (cycFieldEmbOK hmN)

theorem CuspLocalLiftBridge.m_notMem_𝔔 :
    cycFieldEmbOK hmN (m : 𝓞 (CyclotomicField m ℚ)) ∉ C.𝔔 := by
  have hm_nmem : (m : 𝓞 (CyclotomicField m ℚ)) ∉
      B.𝔭.comap (algebraMap (𝓞 (CyclotomicField m ℚ)) (CycAway m m)) := by
    rw [Ideal.mem_comap, map_natCast]
    intro hm_mem
    exact B.h𝔭_prime.ne_top (Ideal.eq_top_of_isUnit_mem B.𝔭 hm_mem
      (isUnit_natCast_cycAway_of_dvd m m m dvd_rfl))
  rw [← Ideal.mem_comap (f := cycFieldEmbOK hmN), C.h𝔔_comap]
  exact hm_nmem

def CuspLocalLiftBridge.cycAwayToRN : CycAway m m →+* C.RLocN :=
  IsLocalization.Away.lift (m : 𝓞 (CyclotomicField m ℚ)) (g := C.omToRN)
    (by
      change IsUnit (algebraMap (𝓞 (CyclotomicField N ℚ)) C.RLocN
        (cycFieldEmbOK hmN (m : 𝓞 (CyclotomicField m ℚ))))
      exact IsLocalization.map_units C.RLocN
        (⟨cycFieldEmbOK hmN (m : 𝓞 (CyclotomicField m ℚ)), C.m_notMem_𝔔⟩ : C.𝔔.primeCompl))

/-- Embedding `B.RLoc →+* C.RLocN` compatible with `cycFieldEmb hmN`. -/
def CuspLocalLiftBridge.rLocToRN : B.RLoc →+* C.RLocN :=
  IsLocalization.lift (M := B.𝔭.primeCompl) (g := C.cycAwayToRN) fun ⟨s, hs⟩ ↦ by
    let Om := 𝓞 (CyclotomicField m ℚ)
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (m : Om) s
    have ha_nmem : a ∉ B.𝔭.comap (algebraMap Om (CycAway m m)) := by
      rw [Ideal.mem_comap, ← ha]
      intro hmem
      exact (B.h𝔭_prime.mem_or_mem hmem).elim hs fun hm' ↦
        B.h𝔭_prime.ne_top (Ideal.eq_top_of_isUnit_mem B.𝔭 hm'
          (by simpa using (isUnit_natCast_cycAway_of_dvd m m m dvd_rfl).pow n))
    have ha_nmemN : cycFieldEmbOK hmN a ∉ C.𝔔 := by
      rw [← Ideal.mem_comap (f := cycFieldEmbOK hmN), C.h𝔔_comap]
      exact ha_nmem
    have hua : IsUnit (C.cycAwayToRN (algebraMap Om (CycAway m m) a)) := by
      rw [CuspLocalLiftBridge.cycAwayToRN, IsLocalization.Away.lift_eq]
      exact IsLocalization.map_units C.RLocN
        (⟨cycFieldEmbOK hmN a, ha_nmemN⟩ : C.𝔔.primeCompl)
    have hmul : C.cycAwayToRN s * C.cycAwayToRN (algebraMap Om (CycAway m m) m) ^ n =
        C.cycAwayToRN (algebraMap Om (CycAway m m) a) := by
      rw [← map_pow, ← map_mul, ha]
    exact isUnit_of_mul_isUnit_left (hmul ▸ hua)

theorem CuspLocalLiftBridge.rNToKN_comp_rLocToRN :
    C.rNToKN.comp C.rLocToRN = (cycFieldEmb hmN).comp B.toCyclotomicField := by
  let Om := 𝓞 (CyclotomicField m ℚ)
  apply IsLocalization.ringHom_ext B.𝔭.primeCompl
  ext y
  change C.rNToKN (C.rLocToRN (algebraMap (CycAway m m) B.RLoc y)) =
    cycFieldEmb hmN (B.toCyclotomicField (algebraMap (CycAway m m) B.RLoc y))
  rw [rLocToRN, IsLocalization.lift_eq, RLocCyclotomicBridge.toCyclotomicField,
    IsLocalization.lift_eq]
  have hCyc : C.rNToKN.comp C.cycAwayToRN = (cycFieldEmb hmN).comp (awayLift m hm.ne') := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (m : Om))
    ext a
    change C.rNToKN (C.cycAwayToRN (algebraMap Om (CycAway m m) a)) =
      cycFieldEmb hmN (awayLift m hm.ne' (algebraMap Om (CycAway m m) a))
    rw [CuspLocalLiftBridge.cycAwayToRN, IsLocalization.Away.lift_eq, awayLift_algebraMap]
    change C.rNToKN (algebraMap (𝓞 (CyclotomicField N ℚ)) C.RLocN (cycFieldEmbOK hmN a)) = _
    rw [CuspLocalLiftBridge.rNToKN, IsLocalization.lift_eq]
    rfl
  exact RingHom.congr_fun hCyc y

theorem CuspLocalLiftBridge.rNToComplex_comp_rLocToRN :
    C.rNToComplex.comp C.rLocToRN = (cyclotomicFieldToComplex m).comp B.toCyclotomicField := by
  rw [rNToComplex, RingHom.comp_assoc, C.rNToKN_comp_rLocToRN, ← RingHom.comp_assoc]
  ext x
  simp

theorem CuspLocalLiftBridge.inter_eq_rLoc (x : CyclotomicField m ℚ)
    (hx : cycFieldEmb hmN x ∈ Set.range C.rNToKN) :
    x ∈ Set.range B.toCyclotomicField := by
  by_contra hx_nmem
  obtain ⟨y, hy⟩ := hx
  let : Algebra B.RLoc (CyclotomicField m ℚ) := B.toCyclotomicField.toAlgebra
  have : IsFractionRing B.RLoc (CyclotomicField m ℚ) := B.isFractionRing_cyclotomicField
  obtain ⟨z, hz⟩ : ∃ z : B.RLoc, B.toCyclotomicField z = x⁻¹ := by
    rcases ValuationRing.isInteger_or_isInteger B.RLoc x with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact False.elim (hx_nmem ⟨w, by rwa [← RingHom.algebraMap_toAlgebra B.toCyclotomicField]⟩)
    · exact ⟨w, by rwa [← RingHom.algebraMap_toAlgebra B.toCyclotomicField]⟩
  have hz_mem_max : z ∈ maximalIdeal B.RLoc := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    apply hx_nmem ⟨(u⁻¹ : (B.RLoc)ˣ), ?_⟩
    have hmul : B.toCyclotomicField z * B.toCyclotomicField (u⁻¹ : (B.RLoc)ˣ) = 1 := by
      rw [← map_mul, ← hu, Units.mul_inv, map_one]
    have hx0 : x ≠ 0 := fun h0 ↦ hx_nmem ⟨0, by rw [h0, map_zero]⟩
    calc B.toCyclotomicField (u⁻¹ : (B.RLoc)ˣ)
        = (B.toCyclotomicField z)⁻¹ * (B.toCyclotomicField z *
            B.toCyclotomicField (u⁻¹ : (B.RLoc)ˣ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hz ▸ inv_ne_zero hx0), one_mul]
      _ = x := by rw [hmul, mul_one, hz, inv_inv]
  have hz_mem_maxN : C.rLocToRN z ∈ maximalIdeal C.RLocN := by
    let Om := 𝓞 (CyclotomicField m ℚ)
    let ON := 𝓞 (CyclotomicField N ℚ)
    obtain ⟨⟨s₀, t₀⟩, rfl⟩ := IsLocalization.mk'_surjective B.𝔭.primeCompl z
    have hs₀ : s₀ ∈ B.𝔭 := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ B.𝔭 s₀ t₀).mp hz_mem_max
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (m : Om) s₀
    have ha_mem : a ∈ B.𝔭.comap (algebraMap Om (CycAway m m)) := by
      rw [Ideal.mem_comap, ← ha]
      exact B.𝔭.mul_mem_right _ hs₀
    have ha_memN : cycFieldEmbOK hmN a ∈ C.𝔔 := by
      rw [← Ideal.mem_comap (f := cycFieldEmbOK hmN), C.h𝔔_comap]
      exact ha_mem
    have hprod : C.rLocToRN (IsLocalization.mk' B.RLoc s₀ t₀) * C.cycAwayToRN t₀.1 *
        C.cycAwayToRN (algebraMap Om (CycAway m m) m) ^ n =
        algebraMap ON C.RLocN (cycFieldEmbOK hmN a) := by
      have h1 : C.rLocToRN (IsLocalization.mk' B.RLoc s₀ t₀) * C.cycAwayToRN t₀.1 =
          C.cycAwayToRN s₀ := by
        have ht : C.cycAwayToRN t₀.1 = C.rLocToRN (algebraMap (CycAway m m) B.RLoc t₀.1) := by
          simp [rLocToRN, IsLocalization.lift_eq]
        rw [ht, ← map_mul, IsLocalization.mk'_spec]
        simp [rLocToRN, IsLocalization.lift_eq]
      rw [h1, ← map_pow, ← map_mul, ha, CuspLocalLiftBridge.cycAwayToRN,
        IsLocalization.Away.lift_eq]
      rfl
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hu_t : IsUnit (C.cycAwayToRN t₀.1) := by
      have : C.cycAwayToRN t₀.1 = C.rLocToRN (algebraMap (CycAway m m) B.RLoc t₀.1) := by
        simp [rLocToRN, IsLocalization.lift_eq]
      rw [this]
      exact (IsLocalization.map_units B.RLoc t₀).map C.rLocToRN
    have hu_m : IsUnit (C.cycAwayToRN (algebraMap Om (CycAway m m) m)) := by
      rw [CuspLocalLiftBridge.cycAwayToRN, IsLocalization.Away.lift_eq]
      exact IsLocalization.map_units C.RLocN
        (⟨cycFieldEmbOK hmN (m : Om), C.m_notMem_𝔔⟩ : C.𝔔.primeCompl)
    have hu_all := (hu.mul hu_t).mul (hu_m.pow n)
    rw [hprod] at hu_all
    exact (mem_maximalIdeal _).mp ((IsLocalization.AtPrime.to_map_mem_maximal_iff C.RLocN C.𝔔
      (cycFieldEmbOK hmN a)).mpr ha_memN) hu_all
  have hx0 : x ≠ 0 := fun h0 ↦ hx_nmem ⟨0, by rw [h0, map_zero]⟩
  have h1 : C.rNToKN (y * C.rLocToRN z) = C.rNToKN 1 := by
    rw [map_mul, map_one, hy]
    have h2 : C.rNToKN (C.rLocToRN z) = cycFieldEmb hmN (B.toCyclotomicField z) := by
      rw [← RingHom.comp_apply, C.rNToKN_comp_rLocToRN, RingHom.comp_apply]
    rw [h2, hz, ← map_mul, mul_inv_cancel₀ hx0, map_one]
  have hyz := C.rNToKN_injective h1
  exact ((mem_maximalIdeal _).mp hz_mem_maxN) (IsUnit.of_mul_eq_one _ (mul_comm y _ ▸ hyz))

end Instances

end LocalLiftBridge

end Lib.HilbertModularForms.Silliman.DegreeOne
