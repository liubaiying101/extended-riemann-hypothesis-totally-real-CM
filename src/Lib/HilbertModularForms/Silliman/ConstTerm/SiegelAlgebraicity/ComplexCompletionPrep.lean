module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericPointData
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.AugLocBridge
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.LocCompletionIso
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.NormFiltrationPow
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Ideal.GoingUp

/-!
# Algebraic Preparation for Complex Completion Descent (`ComplexCompletionPrep`)

1. `augIdeal_map_field_eq`: for any field hom `φ : K' →+* ℂ`, `(augIdeal K').map (formalRingQ0LatMap φ) = augIdeal ℂ`.
2. `exists_augIdeal_pow_le_genericStalk_map`: under `haug_locus`, `(augIdeal ℂ)^N ≤ (maximalIdeal 𝒪_{Y, η}).map (...)`.
3. `ringKrullDim_loc_le_of_finite_mvPoly`: `ringKrullDim (Localization.AtPrime P) ≤ g` for a Noether-normalized algebra.
4. `isIntegrallyClosed_localization_atPrime`: `IsIntegrallyClosed (Localization.AtPrime P)` for normal domain `B`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField Order TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section ComplexCompletionPrep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Extending `augIdeal K'` along a field homomorphism `φ : K' →+* ℂ` yields `augIdeal ℂ`. -/
theorem augIdeal_map_field_eq (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) {K' : Type} [Field K'] (φ : K' →+* ℂ) :
    (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
        (hUL := hUL) K').map (formalRingQ0LatMap L M_hi hL U hU hUL φ) =
      FormalRingQ0Lat.augIdeal ℂ := by
  classical
  let Tℂ := FormalRingQ0Lat L M_hi hL U hU hUL ℂ
  let φ_T := formalRingQ0LatMap L M_hi hL U hU hUL φ
  let _ : IsLocalRing Tℂ := isLocalRing_formalRingQ0Lat
  have _ : IsNoetherianRing Tℂ := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne ℂ
  refine le_antisymm ?_ ?_
  · refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    change φ (FormalRingQ0Lat.constCoeffHom K' a) = 0
    rw [show FormalRingQ0Lat.constCoeffHom K' a = 0 from ha, map_zero]
  · obtain ⟨C₂, _, hC₂⟩ :=
      exists_posNormFiltration_le_pow_augIdeal hg hL_ne 2 (hL := hL) (hU := hU) (hUL := hUL)
    obtain ⟨reps₀, hreps₀_mem, hreps₀_uniq, hreps₀_cov⟩ := exists_unique_orbit_reps_lt U hU hUL C₂
    have hsup : FormalRingQ0Lat.augIdeal ℂ ≤
        (FormalRingQ0Lat.augIdeal K').map φ_T ⊔
          maximalIdeal Tℂ • FormalRingQ0Lat.augIdeal ℂ := by
      intro f hf
      have h1 : f - ∑ r ∈ reps₀.attach, FormalRingQ0Lat.constHom ℂ (f.1.1.coeff r.1) *
            orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
              r.1 (hreps₀_mem r.1 r.2).1 ∈ (FormalRingQ0Lat.augIdeal ℂ) ^ 2 :=
        hC₂ ℂ (sub_truncation_mem_posNormFiltration hreps₀_mem hreps₀_uniq hreps₀_cov f)
      have hsum_mem : ∑ r ∈ reps₀.attach, FormalRingQ0Lat.constHom ℂ (f.1.1.coeff r.1) *
            orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
              r.1 (hreps₀_mem r.1 r.2).1 ∈ (FormalRingQ0Lat.augIdeal K').map φ_T := by
        refine Ideal.sum_mem _ fun r _ ↦ ?_
        by_cases h0 : r.1 = PosSupport.zero M_hi
        · have hcf : f.1.1.coeff r.1 = 0 := by rw [h0]; exact hf
          rw [hcf, map_zero, zero_mul]; exact Ideal.zero_mem _
        · let oK := orbitSumLat K' (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
              (hUL := hUL) r.1 (hreps₀_mem r.1 r.2).1
          let oℂ := orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
              (hUL := hUL) r.1 (hreps₀_mem r.1 r.2).1
          have horb_eq : oℂ = φ_T oK := by
            apply Subtype.ext; apply Subtype.ext; ext μ
            change oℂ.1.1.coeff μ = φ (oK.1.1.coeff μ)
            dsimp only [oℂ, oK]
            rw [coeff_orbitSumLat, coeff_orbitSumLat]
            split_ifs <;> simp
          have horb_aug : oK ∈ FormalRingQ0Lat.augIdeal K' := by
            change oK.1.1.coeff (PosSupport.zero M_hi) = 0
            dsimp only [oK]
            rw [coeff_orbitSumLat, ite_eq_right]
            rintro ⟨u, hu⟩
            apply h0
            have hu_val : ((u : (𝓞 F)ˣ) : F) * r.1.1 = 0 := congrArg Subtype.val hu
            have hu_ne : ((u : (𝓞 F)ˣ) : F) ≠ 0 :=
              (map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr
                (Units.ne_zero (u : (𝓞 F)ˣ))
            exact Subtype.ext ((mul_eq_zero.mp hu_val).resolve_left hu_ne)
          change FormalRingQ0Lat.constHom ℂ (f.1.1.coeff r.1) * oℂ ∈ _
          rw [horb_eq]
          exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ_T horb_aug)
      have hpow_eq : (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U)
          (hU := hU) (hUL := hUL) ℂ) ^ 2 = maximalIdeal Tℂ • FormalRingQ0Lat.augIdeal ℂ := by
        rw [pow_two, smul_eq_mul, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal ℂ]
      rw [show f = (∑ r ∈ reps₀.attach, FormalRingQ0Lat.constHom ℂ (f.1.1.coeff r.1) *
            orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
              r.1 (hreps₀_mem r.1 r.2).1) +
          (f - ∑ r ∈ reps₀.attach, FormalRingQ0Lat.constHom ℂ (f.1.1.coeff r.1) *
            orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
              r.1 (hreps₀_mem r.1 r.2).1) by ring]
      exact Submodule.add_mem_sup hsum_mem (hpow_eq ▸ h1)
    exact Submodule.le_of_le_smul_of_le_jacobson
      (IsNoetherian.noetherian (FormalRingQ0Lat.augIdeal ℂ))
      (IsLocalRing.ringJacobson_eq_maximalIdeal Tℂ).ge hsup

/-- Under `haug_locus`, some power of `augIdeal ℂ` lies inside the extension of
`maximalIdeal 𝒪_{Y, D.genericPoint}` along `formalRingQ0LatMap φ ∘ D.genericStalkHom`. -/
theorem exists_augIdeal_pow_le_genericStalk_map
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (hg : 2 ≤ Module.finrank ℚ F) [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase) [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (haug_locus :
      let f := formalRingQ0LatAdicLiftHom D.ψ
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q)
    (φ : FractionRing O' →+* ℂ) :
    ∃ N : ℕ, (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) ℂ) ^ N ≤
      (maximalIdeal (Y.presheaf.stalk D.genericPoint)).map
        ((formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ).comp D.genericStalkHom) := by
  classical
  let R_c := Y.presheaf.stalk D.c
  let R_η := Y.presheaf.stalk D.genericPoint
  let A := AdicCompletion (maximalIdeal R_c) R_c
  let f : A →+* D.T := formalRingQ0LatAdicLiftHom D.ψ
  let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
  let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let I_A := I_aug.comap f
  let A_loc := Localization.AtPrime I_A
  let T_S := Localization (I_A.primeCompl.map f)
  let T_loc := Localization.AtPrime I_aug
  have _ : IsNoetherianRing D.T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  have _ : IsNoetherianRing T_loc :=
    IsLocalization.isNoetherianRing I_aug.primeCompl T_loc inferInstance
  have _ : IsNoetherianRing D.TK :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne (FractionRing O')
  let _ : IsLocalRing D.TK := isLocalRing_formalRingQ0Lat
  obtain ⟨e_T, g_A, _, hfin_loc, _, _, hg_max, hcomp⟩ :=
    localization_at_I_A_data hg hnorm D hL_ne haug_locus
  let f_loc : A_loc →+* T_loc :=
    e_T.toRingHom.comp (IsLocalization.map T_S f I_A.primeCompl.le_comap_map)
  have hpow_loc : ∃ N : ℕ, maximalIdeal T_loc ^ N ≤ (maximalIdeal A_loc).map f_loc := by
    let _ : Algebra A_loc T_loc := f_loc.toAlgebra
    have _ : Module.Finite A_loc T_loc := hfin_loc
    have _ : Algebra.IsIntegral A_loc T_loc := Algebra.IsIntegral.of_finite A_loc T_loc
    have hrad : ((maximalIdeal A_loc).map f_loc).radical = maximalIdeal T_loc :=
      TauCeti.radical_map_maximalIdeal_of_isIntegral (R := A_loc) (S := T_loc)
    exact Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal T_loc)
      (J := (maximalIdeal A_loc).map f_loc) (by rw [hrad]) (IsNoetherian.noetherian _)
  obtain ⟨N, hN⟩ := hpow_loc
  have hmax_iota : (maximalIdeal T_loc).map (augLocIota D) = maximalIdeal D.TK := by
    refine le_antisymm ?_ ?_
    · refine Ideal.map_le_iff_le_comap.mpr ?_
      have h1 := augLocIotaOfDomain_maximalIdeal_pow_le
        (L := D.L) (M_hi := D.M_hi) (hL := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O' 1
      change maximalIdeal T_loc ^ 1 ≤ (maximalIdeal D.TK ^ 1).comap (augLocIota D) at h1
      rwa [pow_one, pow_one] at h1
    · have hsup : maximalIdeal D.TK ≤
          (maximalIdeal T_loc).map (augLocIota D) ⊔ maximalIdeal D.TK • maximalIdeal D.TK := by
        intro y hy
        obtain ⟨q, hq⟩ := (augLocIotaModPowEquiv hg hL_ne O' 2
          (L := D.L) (M_hi := D.M_hi) (hL := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL)).surjective
            (Ideal.Quotient.mk (maximalIdeal D.TK ^ 2) y)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hdiff : y - augLocIota D x ∈ maximalIdeal D.TK ^ 2 := by
          have hmk : Ideal.Quotient.mk (maximalIdeal D.TK ^ 2) (augLocIota D x) =
              Ideal.Quotient.mk _ y := hq
          simpa [neg_sub] using (maximalIdeal D.TK ^ 2).neg_mem (Ideal.Quotient.eq.mp hmk)
        have hx_TK : augLocIota D x ∈ maximalIdeal D.TK := by
          rw [show augLocIota D x = y - (y - augLocIota D x) by ring]
          exact Ideal.sub_mem _ hy (Ideal.pow_le_self (by norm_num) hdiff)
        have hx_loc : x ∈ maximalIdeal T_loc := by
          have hq1 : augLocIotaModPowEquiv hg hL_ne O' 1
              (L := D.L) (M_hi := D.M_hi) (hL := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL)
              (Ideal.Quotient.mk (maximalIdeal T_loc ^ 1) x) = 0 := by
            change Ideal.Quotient.mk (maximalIdeal D.TK ^ 1) (augLocIota D x) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, pow_one]; exact hx_TK
          have h0 := (augLocIotaModPowEquiv hg hL_ne O' 1
            (L := D.L) (M_hi := D.M_hi) (hL := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL)).injective
              (hq1.trans (map_zero _).symm)
          rwa [Ideal.Quotient.eq_zero_iff_mem, pow_one] at h0
        rw [show y = augLocIota D x + (y - augLocIota D x) by ring]
        exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ hx_loc)
          (by simpa [pow_two, smul_eq_mul] using hdiff)
      exact Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian _)
        (IsLocalRing.ringJacobson_eq_maximalIdeal D.TK).ge hsup
  refine ⟨N, ?_⟩
  have h1 : (FormalRingQ0Lat.augIdeal (FractionRing O')) ^ N ≤
      (maximalIdeal R_η).map D.genericStalkHom := by
    rw [← maximalIdeal_formalRingQ0Lat_field_eq_augIdeal (FractionRing O'), ← hmax_iota,
      ← Ideal.map_pow, ← hcomp, ← Ideal.map_map, ← Ideal.map_map, hg_max]
    exact Ideal.map_mono hN
  rw [← augIdeal_map_field_eq hg hL_ne φ, ← Ideal.map_pow, ← Ideal.map_map]
  exact Ideal.map_mono h1

/-- Krull dimension bound `ringKrullDim (Localization.AtPrime P) ≤ g` for any `ℂ`-algebra
`B_ℂ` module-finite over `MvPolynomial (Fin g) ℂ`. -/
theorem ringKrullDim_loc_le_of_finite_mvPoly {g : ℕ} {B_ℂ : Type} [CommRing B_ℂ] [Algebra ℂ B_ℂ]
    (ι_poly : MvPolynomial (Fin g) ℂ →ₐ[ℂ] B_ℂ)
    (hfin : letI : Algebra (MvPolynomial (Fin g) ℂ) B_ℂ := ι_poly.toRingHom.toAlgebra
      Module.Finite (MvPolynomial (Fin g) ℂ) B_ℂ)
    (P : Ideal B_ℂ) [P.IsPrime] :
    ringKrullDim (Localization.AtPrime P) ≤ (g : WithBot ℕ∞) := by
  have h1 : ringKrullDim (Localization.AtPrime P) ≤ ringKrullDim B_ℂ := by
    refine iSup_le fun s ↦ le_iSup_of_le
      ⟨s.length, fun i ↦ PrimeSpectrum.comap (algebraMap B_ℂ (Localization.AtPrime P)) (s i),
        fun i ↦ by
          have hlt : (s i.castSucc).asIdeal < (s i.succ).asIdeal := s.strictMono Fin.castSucc_lt_succ
          refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
          ext x
          obtain ⟨⟨a, u⟩, hxu⟩ := IsLocalization.surj P.primeCompl x
          have hiff (J : Ideal (Localization.AtPrime P)) :
              x ∈ J ↔ a ∈ J.comap (algebraMap B_ℂ (Localization.AtPrime P)) := by
            refine ⟨fun hx ↦ ?_, fun ha ↦ ?_⟩
            · rw [Ideal.mem_comap, ← hxu]; exact Ideal.mul_mem_right _ J hx
            · have hu : IsUnit (algebraMap B_ℂ (Localization.AtPrime P) u.1) :=
                IsLocalization.map_units _ u
              have hx' : x * algebraMap B_ℂ (Localization.AtPrime P) u.1 ∈ J := hxu.symm ▸ ha
              have hinv := Ideal.mul_mem_right (↑hu.unit⁻¹) J hx'
              rwa [mul_assoc, hu.mul_val_inv, mul_one] at hinv
          rw [hiff, hiff, heq]⟩
      le_rfl
  have h2 : ringKrullDim B_ℂ ≤ ringKrullDim (MvPolynomial (Fin g) ℂ) := by
    let _ : Algebra (MvPolynomial (Fin g) ℂ) B_ℂ := ι_poly.toRingHom.toAlgebra
    have _ : Module.Finite (MvPolynomial (Fin g) ℂ) B_ℂ := hfin
    have _ : Algebra.IsIntegral (MvPolynomial (Fin g) ℂ) B_ℂ :=
      Algebra.IsIntegral.of_finite (MvPolynomial (Fin g) ℂ) B_ℂ
    refine iSup_le fun s ↦ le_iSup_of_le
      ⟨s.length, fun i ↦ PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin g) ℂ) B_ℂ) (s i),
        fun i ↦ Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin g) ℂ)
          (s.strictMono Fin.castSucc_lt_succ)⟩
      le_rfl
  have h3 : ringKrullDim (MvPolynomial (Fin g) ℂ) = (g : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), zero_add, Nat.card_fin]
  exact (h1.trans h2).trans h3.le

/-- Any prime localization of an integrally closed domain is integrally closed. -/
theorem isIntegrallyClosed_localization_atPrime {B : Type*} [CommRing B] [IsDomain B]
    [IsIntegrallyClosed B] (P : Ideal B) [P.IsPrime] :
    IsIntegrallyClosed (Localization.AtPrime P) :=
  isIntegrallyClosed_of_isLocalization (Localization.AtPrime P) P.primeCompl fun _ hs ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hs (h0 ▸ P.zero_mem)

end ComplexCompletionPrep

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
