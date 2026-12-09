module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.CompletedLocIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.NormFiltrationPow
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Completed Localization Isomorphism & Cotangent Base-Change Descent (`LocCompletionIso`)

1. `augLocIotaModPowEquiv`: `T_loc ⧸ maximalIdeal T_loc ^ n ≃+* T_{K'} ⧸ maximalIdeal T_{K'} ^ n`
   for all `n : ℕ`.
2. `formalRingQ0Lat_locCompletion_equiv`: `AdicCompletion (maximalIdeal T_loc) T_loc ≃+* T_{K'}`
   unconditionally for any Noetherian domain `O'`.
3. `augIdeal_le_sup_sq_of_field_extension`: linear-algebra descent of cotangent surjectivity
   along any field homomorphism `φ : K' →+* L`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField TauCeti
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section LocCompletionIso

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical localization hom `Localization.AtPrime (augIdeal O') →+* T_{K'}` for a domain `O'`. -/
def augLocIotaOfDomain
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (O' : Type) [CommRing O'] [IsDomain O'] :
    let I_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) O'
    letI : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
    Localization.AtPrime I_aug →+* FormalRingQ0Lat L M_hi hL U hU hUL (FractionRing O') :=
  let I_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) O'
  letI : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  IsLocalization.lift (M := I_aug.primeCompl) (S := Localization.AtPrime I_aug)
    (g := formalRingQ0LatMap L M_hi hL U hU hUL (algebraMap O' (FractionRing O'))) fun s ↦ by
      let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
        (U := U) (hU := hU) (hUL := hUL) (R := FractionRing O')
      refine (isUnit_iff_constCoeff_formalRingQ0Lat _).mpr (IsUnit.mk0 _ ?_)
      change algebraMap O' (FractionRing O') (FormalRingQ0Lat.constCoeffHom O' s.1) ≠ 0
      exact (map_ne_zero_iff _ (IsFractionRing.injective O' (FractionRing O'))).mpr s.2

lemma augLocIotaOfDomain_maximalIdeal_pow_le
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (O' : Type) [CommRing O'] [IsDomain O'] (n : ℕ) :
    let I_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) O'
    letI : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
    let T_loc := Localization.AtPrime I_aug
    letI := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) (R := FractionRing O')
    maximalIdeal T_loc ^ n ≤
      (maximalIdeal (FormalRingQ0Lat L M_hi hL U hU hUL (FractionRing O')) ^ n).comap
        (augLocIotaOfDomain (L := L) (M_hi := M_hi) (hL := hL) (U := U) (hU := hU) (hUL := hUL) O') := by
  let I_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) O'
  let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let T_loc := Localization.AtPrime I_aug
  dsimp only
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ n
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I_aug T_loc, Ideal.map_map]
  refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
  rw [Ideal.mem_comap, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O'),
    RingHom.comp_apply]
  dsimp only [augLocIotaOfDomain]
  rw [IsLocalization.lift_eq]
  change algebraMap O' (FractionRing O') (FormalRingQ0Lat.constCoeffHom O' a) = 0
  rw [show FormalRingQ0Lat.constCoeffHom O' a = 0 from ha, map_zero]

/-- For every `n : ℕ`, `augLocIotaOfDomain` induces a ring isomorphism
`T_loc ⧸ maximalIdeal T_loc ^ n ≃+* T_{K'} ⧸ maximalIdeal T_{K'} ^ n`. -/
def augLocIotaModPowEquiv (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) (O' : Type) [CommRing O'] [IsDomain O'] (n : ℕ) :
    let I_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) O'
    letI : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
    let T_loc := Localization.AtPrime I_aug
    letI := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) (R := FractionRing O')
    (T_loc ⧸ maximalIdeal T_loc ^ n) ≃+*
      (FormalRingQ0Lat L M_hi hL U hU hUL (FractionRing O') ⧸
        maximalIdeal (FormalRingQ0Lat L M_hi hL U hU hUL (FractionRing O')) ^ n) := by
  classical
  let K' := FractionRing O'
  let T := FormalRingQ0Lat L M_hi hL U hU hUL O'
  let T_K := FormalRingQ0Lat L M_hi hL U hU hUL K'
  let I_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) O'
  let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let T_loc := Localization.AtPrime I_aug
  let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) (R := K')
  let ι_loc := augLocIotaOfDomain (L := L) (M_hi := M_hi) (hL := hL) (U := U) (hU := hU) (hUL := hUL) O'
  let qmap := Ideal.quotientMap (maximalIdeal T_K ^ n) ι_loc
    (augLocIotaOfDomain_maximalIdeal_pow_le O' n)
  refine RingEquiv.ofBijective qmap ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero qmap).mpr fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      maximalIdeal_formalRingQ0Lat_field_eq_augIdeal K'] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj I_aug.primeCompl x
    have ha_mem : formalRingQ0LatMap L M_hi hL U hU hUL (algebraMap O' K') a ∈
        (FormalRingQ0Lat.augIdeal K') ^ n := by
      have h1 := congrArg ι_loc hxs
      rw [map_mul] at h1
      dsimp only [ι_loc, augLocIotaOfDomain] at h1
      rw [IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
      rw [← h1]; exact Ideal.mul_mem_right _ _ hq
    obtain ⟨d, hd0, hda⟩ := augIdeal_pow_comap_of_isDomain hg hL_ne O' n a ha_mem
    have hd_nmem : FormalRingQ0Lat.constHom O' d ∈ I_aug.primeCompl := by
      change (if PosSupport.zero M_hi = PosSupport.zero M_hi then d else 0) ≠ 0
      simpa using hd0
    have hunit_d : IsUnit (algebraMap T T_loc (FormalRingQ0Lat.constHom O' d)) :=
      IsLocalization.map_units T_loc ⟨FormalRingQ0Lat.constHom O' d, hd_nmem⟩
    have hunit_s : IsUnit (algebraMap T T_loc s.1) := IsLocalization.map_units T_loc s
    rw [← Ideal.mul_unit_mem_iff_mem _ hunit_s, hxs,
      ← Ideal.mul_unit_mem_iff_mem _ hunit_d, ← map_mul,
      ← IsLocalization.AtPrime.map_eq_maximalIdeal I_aug T_loc, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (mul_comm (FormalRingQ0Lat.constHom O' d) a ▸ hda)
  · intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨C, _, hC⟩ := exists_posNormFiltration_le_pow_augIdeal hg hL_ne n (hL := hL) (hU := hU) (hUL := hUL)
    obtain ⟨reps, hreps_mem, hreps_uniq, hreps_cov⟩ := exists_unique_orbit_reps_lt U hU hUL C
    choose num den hden_mem hdiv using fun (r : reps) ↦
      IsFractionRing.div_surjective (A := O') (f.1.1.coeff r.1)
    let d : O' := ∏ r : reps, den r
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero (Submonoid.prod_mem O'⁰ fun r _ ↦ hden_mem r)
    let coeffO (r : reps) : O' := num r * ∏ q ∈ Finset.univ.erase r, den q
    have hcoeffO_eq (r : reps) : algebraMap O' K' (coeffO r) = algebraMap O' K' d * f.1.1.coeff r.1 := by
      dsimp only [coeffO, d]
      rw [← Finset.mul_prod_erase Finset.univ (fun q ↦ (den q : O')) (Finset.mem_univ r),
        ← hdiv r, map_mul, map_mul]
      have hden0 : algebraMap O' (FractionRing O') (den r) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden_mem r)
      dsimp only [K']
      field_simp [hden0]
    let a : T := ∑ r ∈ reps.attach,
      FormalRingQ0Lat.constHom O' (coeffO r) *
        orbitSumLat O' (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
          r.1 (hreps_mem r.1 r.2).1
    have hd_nmem : FormalRingQ0Lat.constHom O' d ∈ I_aug.primeCompl := by
      change (if PosSupport.zero M_hi = PosSupport.zero M_hi then d else 0) ≠ 0
      simpa using hd0
    let x : T_loc := IsLocalization.mk' T_loc a ⟨FormalRingQ0Lat.constHom O' d, hd_nmem⟩
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal K']
    have hιx : ι_loc x = ∑ r ∈ reps.attach,
        FormalRingQ0Lat.constHom K' (f.1.1.coeff r.1) *
          orbitSumLat K' (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
            r.1 (hreps_mem r.1 r.2).1 := by
      have hu : IsUnit (FormalRingQ0Lat.constHom K' (algebraMap O' K' d) : T_K) :=
        (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr hd0)).map
          (FormalRingQ0Lat.constHom K' : K' →+* T_K)
      refine hu.mul_left_cancel ?_
      have hspec := congrArg ι_loc (IsLocalization.mk'_spec' T_loc a ⟨FormalRingQ0Lat.constHom O' d, hd_nmem⟩)
      rw [map_mul] at hspec
      dsimp only [ι_loc, augLocIotaOfDomain] at hspec
      rw [IsLocalization.lift_eq, IsLocalization.lift_eq, formalRingQ0LatMap_constHom] at hspec
      dsimp only [K', ι_loc, augLocIotaOfDomain]
      rw [hspec, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, formalRingQ0LatMap_constHom, formalRingQ0LatMap_orbitSumLat, hcoeffO_eq r,
        map_mul, mul_assoc]
    rw [hιx, ← neg_mem_iff, neg_sub]
    exact hC K' (sub_truncation_mem_posNormFiltration hreps_mem hreps_uniq hreps_cov f)

/-- Unconditional completed localization equivalence
`AdicCompletion (maximalIdeal T_loc) T_loc ≃+* T_{K'}` for any Noetherian domain `O'`. -/
def formalRingQ0Lat_locCompletion_equiv (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) (O' : Type) [CommRing O'] [IsDomain O'] [IsNoetherianRing O'] :
    let I_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) O'
    letI : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
    let T_loc := Localization.AtPrime I_aug
    AdicCompletion (maximalIdeal T_loc) T_loc ≃+*
      FormalRingQ0Lat L M_hi hL U hU hUL (FractionRing O') := by
  dsimp only
  let I_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) O'
  letI : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let T_loc := Localization.AtPrime I_aug
  let T_K := FormalRingQ0Lat L M_hi hL U hU hUL (FractionRing O')
  letI := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) (R := FractionRing O')
  letI := isAdicComplete_maximalIdeal_formalRingQ0Lat_field hg hL_ne (FractionRing O')
    (hL := hL) (hU := hU) (hUL := hUL)
  let ι_loc := augLocIotaOfDomain (L := L) (M_hi := M_hi) (hL := hL) (U := U) (hU := hU) (hUL := hUL) O'
  have hle : (maximalIdeal T_loc).map ι_loc ≤ maximalIdeal T_K := by
    simpa [pow_one] using Ideal.map_le_iff_le_comap.mpr
      (augLocIotaOfDomain_maximalIdeal_pow_le (L := L) (M_hi := M_hi) (hL := hL) (U := U)
        (hU := hU) (hUL := hUL) O' 1)
  let lift_loc : AdicCompletion (maximalIdeal T_loc) T_loc →+* T_K :=
    adicCompletionLiftHom (maximalIdeal T_loc) (maximalIdeal T_K) ι_loc hle
  refine RingEquiv.ofBijective lift_loc ⟨?_, formalRingQ0Lat_locCompletion_surjective hg hL_ne O'⟩
  intro x y hxy
  refine AdicCompletion.ext fun n ↦ ?_
  have hmk (z : AdicCompletion (maximalIdeal T_loc) T_loc) :
      Ideal.Quotient.mk (maximalIdeal T_K ^ n) (lift_loc z) =
        augLocIotaModPowEquiv hg hL_ne O' n (AdicCompletion.evalₐ (maximalIdeal T_loc) n z) := by
    dsimp only [lift_loc, adicCompletionLiftHom]
    rw [IsAdicComplete.mk_liftRingHom]; rfl
  have hev_eq : AdicCompletion.evalₐ (maximalIdeal T_loc) n x =
      AdicCompletion.evalₐ (maximalIdeal T_loc) n y :=
    (augLocIotaModPowEquiv hg hL_ne O' n).injective (by rw [← hmk x, ← hmk y, hxy])
  have hfx := AdicCompletion.factor_evalₐ_eq_eval (maximalIdeal T_loc) x (n := n) (by simp)
  have hfy := AdicCompletion.factor_evalₐ_eq_eval (maximalIdeal T_loc) y (n := n) (by simp)
  exact hfx.symm.trans ((congrArg _ hev_eq).trans hfy)

/-- Linear-algebra descent of cotangent surjectivity along any field extension `φ : K' →+* L`. -/
theorem augIdeal_le_sup_sq_of_field_extension (hg : 2 ≤ Module.finrank ℚ F)
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat} [U.FiniteIndex]
    (hL_ne : L_lat ≠ ⊥) {K' L : Type} [Field K'] [Field L] (φ : K' →+* L)
    (W : Set (FormalRingQ0Lat L_lat M_hi hL U hU hUL K'))
    (hW_span :
      letI : Algebra L (FormalRingQ0Lat L_lat M_hi hL U hU hUL L) :=
        (FormalRingQ0Lat.constHom L).toAlgebra
      (FormalRingQ0Lat.augIdeal L).restrictScalars L ≤
        (Submodule.span L (formalRingQ0LatMap L_lat M_hi hL U hU hUL φ '' W) ⊔
          ((FormalRingQ0Lat.augIdeal L) ^ 2).restrictScalars L)) :
    letI : Algebra K' (FormalRingQ0Lat L_lat M_hi hL U hU hUL K') :=
      (FormalRingQ0Lat.constHom K').toAlgebra
    (FormalRingQ0Lat.augIdeal K').restrictScalars K' ≤
      Submodule.span K' W ⊔ ((FormalRingQ0Lat.augIdeal K') ^ 2).restrictScalars K' := by
  classical
  let _ : Algebra K' (FormalRingQ0Lat L_lat M_hi hL U hU hUL K') :=
    (FormalRingQ0Lat.constHom K').toAlgebra
  let _ : Algebra L (FormalRingQ0Lat L_lat M_hi hL U hU hUL L) :=
    (FormalRingQ0Lat.constHom L).toAlgebra
  let T_K := FormalRingQ0Lat L_lat M_hi hL U hU hUL K'
  let T_L := FormalRingQ0Lat L_lat M_hi hL U hU hUL L
  let ι := formalRingQ0LatMap L_lat M_hi hL U hU hUL φ
  obtain ⟨C, _, hC⟩ := exists_posNormFiltration_le_pow_augIdeal hg hL_ne 2 (hL := hL) (hU := hU) (hUL := hUL)
  obtain ⟨reps, hreps_mem, hreps_uniq, hreps_cov⟩ := exists_unique_orbit_reps_lt U hU hUL C
  let evK : T_K →ₗ[K'] (reps → K') :=
    { toFun := fun f r ↦ f.1.1.coeff r.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c f ↦ funext fun r ↦ coeff_constHom_mul c f r.1 }
  let evL : T_L →ₗ[L] (reps → L) :=
    { toFun := fun f r ↦ f.1.1.coeff r.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c f ↦ funext fun r ↦ coeff_constHom_mul c f r.1 }
  have hevK_ker : LinearMap.ker evK = (posNormFiltration C K').restrictScalars K' := by
    ext f; refine ⟨fun hf lam hlam ↦ ?_, fun hf ↦ funext fun r ↦ hf r.1 (hreps_mem r.1 r.2).2⟩
    by_cases hlamL : lam.1 ∈ L_lat
    · obtain ⟨r, hr, u, hu⟩ := hreps_cov lam hlamL hlam
      rw [← hu, coeff_smulUnit_eq f u r]
      exact congrFun hf ⟨r, hr⟩
    · exact f.2 lam hlamL
  let M_K : Submodule K' T_K :=
    Submodule.span K' W ⊔ ((FormalRingQ0Lat.augIdeal K') ^ 2).restrictScalars K'
  let U_K : Submodule K' (reps → K') := M_K.map evK
  by_contra hnot
  obtain ⟨x₀, hx₀I, hx₀nM⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  have hv₀_nmem : evK x₀ ∉ U_K := by
    rintro ⟨y, hyM, hyx⟩
    have hdiff : x₀ - y ∈ LinearMap.ker evK := by simp [hyx]
    rw [hevK_ker] at hdiff
    have hdiff_sq : x₀ - y ∈ ((FormalRingQ0Lat.augIdeal K') ^ 2).restrictScalars K' := hC K' hdiff
    exact hx₀nM (show x₀ = (x₀ - y) + y by ring ▸ Submodule.add_mem _ (Submodule.mem_sup_right hdiff_sq) hyM)
  let q₀ : (reps → K') ⧸ U_K := U_K.mkQ (evK x₀)
  have hq₀ : q₀ ≠ 0 := by
    dsimp only [q₀]; rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let b := Module.Basis.ofVectorSpace K' ((reps → K') ⧸ U_K)
  have hrepr_ne : b.repr q₀ ≠ 0 := fun h0 ↦ hq₀ (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr q₀ i ≠ 0 := by
    by_contra! hall; exact hrepr_ne (Finsupp.ext hall)
  let lamK : (reps → K') →ₗ[K'] K' := (b.coord i₀).comp U_K.mkQ
  have hlamK_U : ∀ u ∈ U_K, lamK u = 0 := fun u hu ↦ by
    change b.coord i₀ (U_K.mkQ u) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U_K).mpr hu, map_zero]
  have hψQ : lamK (evK x₀) ≠ 0 := hi₀
  let c : reps → K' := fun r ↦ lamK (Pi.single r 1)
  have hlamK_eq (v : reps → K') : lamK v = ∑ r : reps, c r * v r := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show Pi.single r (v r) = v r • Pi.single r (1 : K') by ext s; simp [Pi.single_apply],
      map_smul, smul_eq_mul, mul_comm]
  let lamL : (reps → L) →ₗ[L] L :=
    { toFun := fun v ↦ ∑ r : reps, φ (c r) * v r
      map_add' := fun u v ↦ by
        simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        simp_rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hlamL_ι (f : T_K) : lamL (evL (ι f)) = φ (lamK (evK f)) := by
    rw [hlamK_eq, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (map_mul φ (c r) (f.1.1.coeff r.1)).symm
  have hlamL_zero_W : ∀ y ∈ Submodule.span L (ι '' W), lamL (evL y) = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      rw [hlamL_ι, hlamK_U _ ⟨w, Submodule.mem_sup_left (Submodule.subset_span hw), rfl⟩, map_zero]
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul a _ _ hx => simp [hx]
  have hlamL_zero_sq : ∀ z ∈ (FormalRingQ0Lat.augIdeal L) ^ 2, lamL (evL z) = 0 := by
    intro z hz
    have hmem := augIdeal_pow_le_map_sup_posNormFiltration φ C 2 hz
    obtain ⟨y, hy, rem, hrem, rfl⟩ := Submodule.mem_sup.mp hmem
    rw [map_add, map_add]
    have hrem0 : lamL (evL rem) = 0 := by
      change ∑ r : reps, φ (c r) * rem.1.1.coeff r.1 = 0
      exact Finset.sum_eq_zero fun r _ ↦ by rw [hrem r.1 (hreps_mem r.1 r.2).2, mul_zero]
    rw [hrem0, add_zero]
    rw [Ideal.map, Submodule.mem_span_iff_exists_finset_subset] at hy
    obtain ⟨c₀, s, hs_sub, hs_supp, hc₀_eq⟩ := hy
    rw [← hc₀_eq, map_sum, map_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨w, hw, hwx⟩ := hs_sub hx
    rw [smul_eq_mul, ← hwx]
    let t := c₀ x
    let trunc := ∑ r ∈ reps.attach,
      FormalRingQ0Lat.constHom L (t.1.1.coeff r.1) *
        orbitSumLat L (L := L_lat) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
          r.1 (hreps_mem r.1 r.2).1
    have ht_rem : (t - trunc) * ι w ∈ posNormFiltration C L :=
      Ideal.mul_mem_right _ _ (sub_truncation_mem_posNormFiltration hreps_mem hreps_uniq hreps_cov t)
    have hdiff0 : lamL (evL ((t - trunc) * ι w)) = 0 := by
      change ∑ r : reps, φ (c r) * ((t - trunc) * ι w).1.1.coeff r.1 = 0
      exact Finset.sum_eq_zero fun r _ ↦ by rw [ht_rem r.1 (hreps_mem r.1 r.2).2, mul_zero]
    have htr0 : lamL (evL (trunc * ι w)) = 0 := by
      dsimp only [trunc]
      rw [Finset.sum_mul, map_sum, map_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [mul_assoc, ← formalRingQ0LatMap_orbitSumLat φ r.1 (hreps_mem r.1 r.2).1, ← map_mul,
        show FormalRingQ0Lat.constHom L (t.1.1.coeff r.1) * ι (orbitSumLat K' r.1 (hreps_mem r.1 r.2).1 * w) =
          (t.1.1.coeff r.1) • ι (orbitSumLat K' r.1 (hreps_mem r.1 r.2).1 * w) from rfl,
        map_smul, map_smul, smul_eq_mul, hlamL_ι]
      have hw2 : orbitSumLat K' r.1 (hreps_mem r.1 r.2).1 * w ∈ (FormalRingQ0Lat.augIdeal K') ^ 2 :=
        Ideal.mul_mem_left _ _ hw
      rw [hlamK_U _ ⟨_, Submodule.mem_sup_right hw2, rfl⟩, map_zero, mul_zero]
    have hsplit : c₀ (ι w) * ι w = (t - trunc) * ι w + trunc * ι w := by
      dsimp only [t]; rw [hwx]; ring
    rw [hsplit, map_add, map_add, hdiff0, htr0, zero_add]
  have hιx₀ : ι x₀ ∈ FormalRingQ0Lat.augIdeal L := by
    change φ (x₀.1.1.coeff (PosSupport.zero M_hi)) = 0
    rw [show x₀.1.1.coeff (PosSupport.zero M_hi) = 0 from hx₀I, map_zero]
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Submodule.mem_sup.mp (hW_span hιx₀)
  have hzero : lamL (evL (ι x₀)) = 0 := by
    rw [← hy12, map_add, map_add, hlamL_zero_W y₁ hy₁, hlamL_zero_sq y₂ hy₂, add_zero]
  rw [hlamL_ι] at hzero
  exact hψQ ((map_eq_zero_iff φ φ.injective).mp hzero)

end LocCompletionIso

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
