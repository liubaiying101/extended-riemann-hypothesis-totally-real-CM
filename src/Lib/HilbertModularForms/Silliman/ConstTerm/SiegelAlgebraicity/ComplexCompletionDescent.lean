module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspChartProps
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHilbert
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ComplexCompletionPrep
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.GRingCharZeroField
public import Mathlib.RingTheory.AdicCompletion.Noetherian
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspDim
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.CompletedLocIso
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.EvalKerMap
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Complex Completion & Faithfully Flat Descent (`ComplexCompletionDescent`)

1. `moduleFinite_adicCompletion_formalRingQ0Lat_complex`: Complete-Nakayama module finiteness for
   `AdicCompletion (maximalIdeal R_B) R_B →+* T_ℂ`.
2. `exists_loc_of_mul_eq_in_formalRingQ0Lat`: normality + Krull-dim injectivity + faithful flatness
   of completion descends any identity `qExp_ℂ den * p = qExp_ℂ num` (`den ≠ 0`) in `T_ℂ` to an
   element `x ∈ Localization.AtPrime 𝔪_B` with `ψ_B x = p`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField Order TauCeti TauCeti.AlgebraicGeometry
open TauCeti.Excellence
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section ComplexCompletionDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Complete-Nakayama module finiteness for `AdicCompletion (maximalIdeal R_B) R_B →+* T_ℂ`
from a power inclusion `(augIdeal ℂ)^N ≤ (maximalIdeal R_B).map ψ_B`. -/
theorem moduleFinite_adicCompletion_formalRingQ0Lat_complex
    (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex] (hL_ne : L ≠ ⊥)
    {R_B : Type} [CommRing R_B] [IsLocalRing R_B] [IsNoetherianRing R_B] [Algebra ℂ R_B]
    (ψ_B : R_B →+* FormalRingQ0Lat L M_hi hL U hU hUL ℂ) [IsLocalHom ψ_B]
    (hψ_ℂ : ∀ c : ℂ, ψ_B (algebraMap ℂ R_B c) = FormalRingQ0Lat.constHom ℂ c)
    (hpow : ∃ N : ℕ, (FormalRingQ0Lat.augIdeal ℂ) ^ N ≤ (maximalIdeal R_B).map ψ_B) :
    let A := AdicCompletion (maximalIdeal R_B) R_B
    letI : Algebra A (FormalRingQ0Lat L M_hi hL U hU hUL ℂ) :=
      (formalRingQ0LatAdicLiftHom ψ_B).toAlgebra
    Module.Finite A (FormalRingQ0Lat L M_hi hL U hU hUL ℂ) := by
  classical
  let Tℂ := FormalRingQ0Lat L M_hi hL U hU hUL ℂ
  let A := AdicCompletion (maximalIdeal R_B) R_B
  let ι : R_B →+* A := algebraMap R_B A
  let f : A →+* Tℂ := formalRingQ0LatAdicLiftHom ψ_B
  let _ : Algebra A Tℂ := f.toAlgebra
  let _ : IsLocalRing Tℂ := isLocalRing_formalRingQ0Lat
  have _ : IsNoetherianRing Tℂ := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne ℂ
  have _ : IsNoetherianRing A := inferInstance
  have _ : IsLocalRing A := TauCeti.AdicCompletion.isLocalRing_of_le le_rfl (IsNoetherian.noetherian _)
  have hmaxA : maximalIdeal A = (maximalIdeal R_B).map ι :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  have _ : IsAdicComplete (maximalIdeal A) A := by
    rw [hmaxA]; exact AdicCompletion.isAdicComplete_self (maximalIdeal R_B) (IsNoetherian.noetherian _)
  have hf_of (r : R_B) : f (ι r) = ψ_B r := formalRingQ0LatAdicLiftHom_of ψ_B r
  have hmap_eq : (maximalIdeal A).map f = (maximalIdeal R_B).map ψ_B := by
    rw [hmaxA, Ideal.map_map]
    congr 1; exact RingHom.ext hf_of
  have hmap_le : (maximalIdeal A).map f ≤ maximalIdeal Tℂ := by
    rw [hmap_eq]; exact Ideal.map_le_iff_le_comap.mpr fun m hm ↦ (mem_maximalIdeal _).mpr fun hu ↦
      (mem_maximalIdeal _).mp hm (isUnit_of_map_unit ψ_B m hu)
  have _ : IsHausdorff (maximalIdeal A) Tℂ := by
    refine isHausdorff_iff.mpr fun x hx ↦ ?_
    have hT : IsHausdorff (maximalIdeal Tℂ) Tℂ := inferInstance
    refine isHausdorff_iff.mp hT x fun n ↦ ?_
    have hn := hx n
    rw [SModEq.zero, Ideal.smul_top_eq_map, Ideal.map_pow] at hn ⊢
    rw [Algebra.algebraMap_self, Ideal.map_id]
    exact Ideal.pow_right_mono hmap_le n hn
  obtain ⟨N, hN⟩ := hpow
  rw [← maximalIdeal_formalRingQ0Lat_field_eq_augIdeal ℂ, ← hmap_eq] at hN
  have hspan_pow : ∀ k : ℕ, ∃ S : Finset Tℂ, ∀ x : Tℂ,
      ∃ c : Tℂ → A, x - ∑ y ∈ S, f (c y) * y ∈ maximalIdeal Tℂ ^ k := by
    intro k
    induction k with
    | zero => exact ⟨∅, fun _ ↦ ⟨fun _ ↦ 0, by simp⟩⟩
    | succ k ih =>
      obtain ⟨S₀, hS₀⟩ := ih
      obtain ⟨G, hG⟩ := IsNoetherian.noetherian (maximalIdeal Tℂ ^ k)
      refine ⟨S₀ ∪ G, fun x ↦ ?_⟩
      obtain ⟨c₀, hc₀⟩ := hS₀ x
      rw [← hG, Ideal.submodule_span_eq, Submodule.mem_span_finset] at hc₀
      obtain ⟨t, _, ht⟩ := hc₀
      let aOf (g : Tℂ) : A := ι (algebraMap ℂ R_B (FormalRingQ0Lat.constCoeffHom ℂ (t g)))
      have htg_mem (g : Tℂ) : t g - f (aOf g) ∈ maximalIdeal Tℂ := by
        rw [hf_of, hψ_ℂ, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal ℂ]
        change FormalRingQ0Lat.constCoeffHom ℂ
            (t g - FormalRingQ0Lat.constHom ℂ (FormalRingQ0Lat.constCoeffHom ℂ (t g))) = 0
        rw [(FormalRingQ0Lat.constCoeffHom ℂ).map_sub]
        change FormalRingQ0Lat.constCoeffHom ℂ (t g) -
          (if PosSupport.zero M_hi = PosSupport.zero M_hi then FormalRingQ0Lat.constCoeffHom ℂ (t g) else 0) = 0
        simp
      let c (y : Tℂ) : A := (if y ∈ S₀ then c₀ y else 0) + (if y ∈ G then aOf y else 0)
      refine ⟨c, ?_⟩
      have hsum : ∑ y ∈ S₀ ∪ G, f (c y) * y =
          (∑ y ∈ S₀, f (c₀ y) * y) + ∑ g ∈ G, f (aOf g) * g := by
        simp_rw [c, map_add, add_mul, Finset.sum_add_distrib]
        congr 1
        · refine (Finset.sum_subset Finset.subset_union_left fun y _ hy ↦ by simp [hy]).symm.trans
            (Finset.sum_congr rfl fun y hy ↦ by simp [hy])
        · refine (Finset.sum_subset Finset.subset_union_right fun y _ hy ↦ by simp [hy]).symm.trans
            (Finset.sum_congr rfl fun y hy ↦ by simp [hy])
      rw [hsum, show x - ((∑ y ∈ S₀, f (c₀ y) * y) + ∑ g ∈ G, f (aOf g) * g) =
          (x - ∑ y ∈ S₀, f (c₀ y) * y) - ∑ g ∈ G, f (aOf g) * g by ring,
        ← ht, ← Finset.sum_sub_distrib, pow_succ']
      refine Ideal.sum_mem _ fun g hg ↦ ?_
      rw [smul_eq_mul, ← sub_mul]
      exact Ideal.mul_mem_mul (htg_mem g) (hG ▸ Ideal.subset_span hg)
  obtain ⟨S, hS⟩ := hspan_pow N
  let J : Submodule A Tℂ := maximalIdeal A • (⊤ : Submodule A Tℂ)
  have hJ_eq : (J : Set Tℂ) = ((maximalIdeal A).map f : Set Tℂ) := by
    change ((maximalIdeal A • (⊤ : Submodule A Tℂ) : Submodule A Tℂ) : Set Tℂ) = _
    rw [Ideal.smul_top_eq_map]; rfl
  have _ : Module.Finite A (Tℂ ⧸ J) := by
    let φ_q : (S → A) →ₗ[A] (Tℂ ⧸ J) :=
      { toFun := fun c ↦ Submodule.Quotient.mk (∑ y : S, f (c y) * y.1)
        map_add' := fun c₁ c₂ ↦ by
          simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, Submodule.Quotient.mk_add]
        map_smul' := fun a c ↦ by
          simp_rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]; rfl }
    refine Module.Finite.of_surjective φ_q fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨c, hc⟩ := hS x
    refine ⟨fun y ↦ c y.1, ?_⟩
    change Submodule.Quotient.mk (∑ y : S, f (c y.1) * y.1) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq, Finset.sum_coe_sort S (fun y ↦ f (c y) * y)]
    have hmem' : -(x - ∑ y ∈ S, f (c y) * y) ∈ (maximalIdeal A).map f := Submodule.neg_mem _ (hN hc)
    rw [neg_sub] at hmem'
    exact (Set.ext_iff.mp hJ_eq _).mpr hmem'
  exact Module.Finite.of_finite_quotient_smul_top (maximalIdeal A) Tℂ

/-- **Stage 3 Algebraic Descent:** For a normal finite-type `ℂ`-domain `B_ℂ` finite over
`MvPolynomial (Fin g) ℂ` with `qExp_ℂ : B_ℂ →+* T_ℂ` compatible with `ℂ`, if
`(augIdeal ℂ)^N ≤ (maximalIdeal R_B).map ψ_B`, then any rational identity
`qExp_ℂ den * p = qExp_ℂ num` (`den ≠ 0`) in `T_ℂ` lifts to `x ∈ R_B` with `ψ_B x = p`. -/
theorem exists_loc_of_mul_eq_in_formalRingQ0Lat
    (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex] (hL_ne : L ≠ ⊥)
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [IsIntegrallyClosed B_ℂ]
    [Algebra ℂ B_ℂ] [Algebra.FiniteType ℂ B_ℂ]
    (ι_poly : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ →ₐ[ℂ] B_ℂ)
    (hfin_poly : letI : Algebra (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ :=
      ι_poly.toRingHom.toAlgebra
      Module.Finite (MvPolynomial (Fin (Module.finrank ℚ F)) ℂ) B_ℂ)
    (qExp_ℂ : B_ℂ →+* FormalRingQ0Lat L M_hi hL U hU hUL ℂ)
    (hqExp_ℂ : ∀ c : ℂ, qExp_ℂ (algebraMap ℂ B_ℂ c) = FormalRingQ0Lat.constHom ℂ c)
    (hpow :
      let 𝔪_B : Ideal B_ℂ := (FormalRingQ0Lat.augIdeal ℂ).comap qExp_ℂ
      letI : 𝔪_B.IsPrime := Ideal.IsPrime.comap qExp_ℂ
      let R_B := Localization.AtPrime 𝔪_B
      let ψ_B : R_B →+* FormalRingQ0Lat L M_hi hL U hU hUL ℂ :=
        IsLocalization.lift (M := 𝔪_B.primeCompl) (S := R_B) (g := qExp_ℂ) fun s ↦ by
          let _ : IsLocalRing (FormalRingQ0Lat L M_hi hL U hU hUL ℂ) := isLocalRing_formalRingQ0Lat
          exact (isUnit_iff_constCoeff_formalRingQ0Lat _).mpr (IsUnit.mk0 _ s.2)
      ∃ N : ℕ, (FormalRingQ0Lat.augIdeal ℂ) ^ N ≤ (maximalIdeal R_B).map ψ_B)
    {den num : B_ℂ} (hden : den ≠ 0) {p : FormalRingQ0Lat L M_hi hL U hU hUL ℂ}
    (hmul : qExp_ℂ den * p = qExp_ℂ num) :
    let 𝔪_B : Ideal B_ℂ := (FormalRingQ0Lat.augIdeal ℂ).comap qExp_ℂ
    letI : 𝔪_B.IsPrime := Ideal.IsPrime.comap qExp_ℂ
    let R_B := Localization.AtPrime 𝔪_B
    let ψ_B : R_B →+* FormalRingQ0Lat L M_hi hL U hU hUL ℂ :=
      IsLocalization.lift (M := 𝔪_B.primeCompl) (S := R_B) (g := qExp_ℂ) fun s ↦ by
        let _ : IsLocalRing (FormalRingQ0Lat L M_hi hL U hU hUL ℂ) := isLocalRing_formalRingQ0Lat
        exact (isUnit_iff_constCoeff_formalRingQ0Lat _).mpr (IsUnit.mk0 _ s.2)
    ∃ x : R_B, ψ_B x = p := by
  classical
  let Tℂ := FormalRingQ0Lat L M_hi hL U hU hUL ℂ
  let _ : IsLocalRing Tℂ := isLocalRing_formalRingQ0Lat
  let _ : IsDomain Tℂ := isDomain_formalRingQ0Lat
  let 𝔪_B : Ideal B_ℂ := (FormalRingQ0Lat.augIdeal ℂ).comap qExp_ℂ
  let _ : 𝔪_B.IsPrime := Ideal.IsPrime.comap qExp_ℂ
  let R_B := Localization.AtPrime 𝔪_B
  let ψ_B : R_B →+* Tℂ :=
    IsLocalization.lift (M := 𝔪_B.primeCompl) (S := R_B) (g := qExp_ℂ) fun s ↦
      (isUnit_iff_constCoeff_formalRingQ0Lat _).mpr (IsUnit.mk0 _ s.2)
  have _ : IsGRing B_ℂ := isGRing_of_finiteType_charZero_field ℂ B_ℂ
  have _ : IsGRing R_B := IsGRing.localization 𝔪_B.primeCompl
  have _ : IsNoetherianRing R_B := inferInstance
  have hP_nzd : 𝔪_B.primeCompl ≤ B_ℂ⁰ := fun s hs ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
    hs (h0 ▸ 𝔪_B.zero_mem)
  have _ : IsDomain R_B := IsLocalization.isDomain_of_le_nonZeroDivisors R_B hP_nzd
  have _ : IsIntegrallyClosed R_B := isIntegrallyClosed_localization_atPrime 𝔪_B
  have _ : IsLocalHom ψ_B := by
    refine isLocalHom_of_map_le ψ_B ?_
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪_B R_B, Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, RingHom.comp_apply, IsLocalization.lift_eq,
      maximalIdeal_formalRingQ0Lat_field_eq_augIdeal ℂ]
    exact ha
  let R_hat := AdicCompletion (maximalIdeal R_B) R_B
  have _ : IsNoetherianRing R_hat := inferInstance
  have _ : IsLocalRing R_hat :=
    TauCeti.AdicCompletion.isLocalRing_of_le le_rfl (IsNoetherian.noetherian _)
  have hmax_hat : maximalIdeal R_hat = (maximalIdeal R_B).map (algebraMap R_B R_hat) :=
    TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)
  have _ : IsLocalHom (algebraMap R_B R_hat) := isLocalHom_of_map_le _ hmax_hat.ge
  have _ : Module.FaithfullyFlat R_B R_hat := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hdom_ic := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R_B)
  have _ : IsDomain R_hat := hdom_ic.1
  have _ : IsIntegrallyClosed R_hat := hdom_ic.2
  have hψ_ℂ (c : ℂ) : ψ_B (algebraMap ℂ R_B c) = FormalRingQ0Lat.constHom ℂ c := by
    rw [IsScalarTower.algebraMap_apply ℂ B_ℂ R_B, IsLocalization.lift_eq]
    exact hqExp_ℂ c
  have hfin_hat := moduleFinite_adicCompletion_formalRingQ0Lat_complex hg hL_ne ψ_B hψ_ℂ hpow
  have hint_hat : (formalRingQ0LatAdicLiftHom ψ_B).IsIntegral := by
    let _ : Algebra R_hat Tℂ := (formalRingQ0LatAdicLiftHom ψ_B).toAlgebra
    have _ : Module.Finite R_hat Tℂ := hfin_hat
    exact (Algebra.IsIntegral.of_finite R_hat Tℂ).isIntegral
  have hdim_Tℂ : (Module.finrank ℚ F : WithBot ℕ∞) ≤ ringKrullDim Tℂ := by
    have hfin := finrank_le_ringKrullDim_localization_augIdeal (L := L) (M_hi := M_hi)
      (hL := hL) (U := U) (hU := hU) (hUL := hUL) (A := ℂ) hg hL_ne
    let I_aug_ℂ := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) ℂ
    let _ : I_aug_ℂ.IsPrime := isPrime_augIdeal_of_isDomain ℂ
    have hK_aug : I_aug_ℂ = maximalIdeal Tℂ :=
      (maximalIdeal_formalRingQ0Lat_field_eq_augIdeal ℂ).symm
    let e_Tℂ : Tℂ ≃+* Localization.AtPrime I_aug_ℂ :=
      (IsLocalization.atUnits Tℂ I_aug_ℂ.primeCompl (S := Localization.AtPrime I_aug_ℂ)
        fun _ hs ↦ IsLocalRing.notMem_maximalIdeal.mp (hK_aug ▸ hs)).toRingEquiv
    exact hfin.trans (le_of_eq (ringKrullDim_eq_of_ringEquiv e_Tℂ).symm)
  have hinj_hat : Function.Injective (formalRingQ0LatAdicLiftHom ψ_B) :=
    injective_adicLift_of_isIntegral_of_krullDim_le ψ_B hint_hat
      ((ringKrullDim_loc_le_of_finite_mvPoly ι_poly hfin_poly 𝔪_B).trans hdim_Tℂ)
  let ψ_hat : R_hat →+* Tℂ := formalRingQ0LatAdicLiftHom ψ_B
  let d_B : R_B := algebraMap B_ℂ R_B den
  let n_B : R_B := algebraMap B_ℂ R_B num
  let d_hat : R_hat := algebraMap R_B R_hat d_B
  let n_hat : R_hat := algebraMap R_B R_hat n_B
  have hd_B_ne : d_B ≠ 0 := fun h0 ↦ hden (IsLocalization.injective R_B hP_nzd (h0.trans (map_zero _).symm))
  have hd_hat_ne : d_hat ≠ 0 := fun h0 ↦
    hd_B_ne (FaithfulSMul.algebraMap_injective R_B R_hat (h0.trans (map_zero _).symm))
  have hψ_d : ψ_hat d_hat = qExp_ℂ den := by
    change ψ_hat (AdicCompletion.of _ _ d_B) = _
    rw [formalRingQ0LatAdicLiftHom_of, IsLocalization.lift_eq]
  have hψ_n : ψ_hat n_hat = qExp_ℂ num := by
    change ψ_hat (AdicCompletion.of _ _ n_B) = _
    rw [formalRingQ0LatAdicLiftHom_of, IsLocalization.lift_eq]
  let K_hat := FractionRing R_hat
  let K_T := FractionRing Tℂ
  let ψ_K : K_hat →+* K_T := IsFractionRing.lift (A := R_hat) (K := K_hat)
    (g := (algebraMap Tℂ K_T).comp ψ_hat) ((IsFractionRing.injective Tℂ K_T).comp hinj_hat)
  have hψ_K_alg (a : R_hat) : ψ_K (algebraMap R_hat K_hat a) = algebraMap Tℂ K_T (ψ_hat a) :=
    IsFractionRing.lift_algebraMap _ a
  let q_K : K_hat := IsLocalization.mk' K_hat n_hat ⟨d_hat, mem_nonZeroDivisors_of_ne_zero hd_hat_ne⟩
  have hψ_K_q : ψ_K q_K = algebraMap Tℂ K_T p := by
    have hmul_q : algebraMap R_hat K_hat d_hat * q_K = algebraMap R_hat K_hat n_hat :=
      IsLocalization.mk'_spec' K_hat n_hat ⟨d_hat, mem_nonZeroDivisors_of_ne_zero hd_hat_ne⟩
    have h1 := congrArg ψ_K hmul_q
    rw [map_mul, hψ_K_alg, hψ_K_alg, hψ_d, hψ_n, ← hmul, map_mul] at h1
    have hd_KT : algebraMap Tℂ K_T (qExp_ℂ den) ≠ 0 := by
      rw [← hψ_d]
      exact (map_ne_zero_iff (algebraMap Tℂ K_T) (IsFractionRing.injective Tℂ K_T)).mpr
        ((map_ne_zero_iff ψ_hat hinj_hat).mpr hd_hat_ne)
    exact mul_left_cancel₀ hd_KT h1
  have hq_int : IsIntegral R_hat q_K := by
    obtain ⟨P, hP_mon, hP_eval⟩ := hint_hat p
    refine ⟨P, hP_mon, ?_⟩
    apply ψ_K.injective
    rw [map_zero, Polynomial.hom_eval₂, hψ_K_q]
    have hcomp : ψ_K.comp (algebraMap R_hat K_hat) = (algebraMap Tℂ K_T).comp ψ_hat :=
      RingHom.ext hψ_K_alg
    rw [hcomp, ← Polynomial.hom_eval₂, hP_eval, map_zero]
  obtain ⟨x_hat, hx_hat⟩ := (isIntegrallyClosed_iff K_hat).mp ‹IsIntegrallyClosed R_hat› hq_int
  have hmul_hat : d_hat * x_hat = n_hat := by
    apply IsFractionRing.injective R_hat K_hat
    rw [map_mul, hx_hat]
    exact IsLocalization.mk'_spec' K_hat n_hat ⟨d_hat, mem_nonZeroDivisors_of_ne_zero hd_hat_ne⟩
  have hn_mem : n_B ∈ Ideal.span ({d_B} : Set R_B) := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (A := R_B) (B := R_hat) (Ideal.span {d_B}),
      Ideal.mem_comap, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton.mpr ⟨x_hat, hmul_hat.symm⟩
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hn_mem
  refine ⟨x, ?_⟩
  have hψ_dB_ne : ψ_B d_B ≠ 0 := by
    rw [show ψ_B d_B = ψ_hat d_hat from (formalRingQ0LatAdicLiftHom_of ψ_B d_B).symm]
    exact (map_ne_zero_iff _ hinj_hat).mpr hd_hat_ne
  refine mul_left_cancel₀ hψ_dB_ne ?_
  rw [← map_mul, ← hx]
  have hψ_dB : ψ_B d_B = qExp_ℂ den := IsLocalization.lift_eq _ _
  have hψ_nB : ψ_B n_B = qExp_ℂ num := IsLocalization.lift_eq _ _
  rw [hψ_dB, hψ_nB, hmul]

end ComplexCompletionDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
