module

public import Lib.BrumerStark.ClassNumber.BaseFieldAscent
public import Lib.BrumerStark.ClassNumber.ChiComponent
public import Lib.BrumerStark.ClassNumber.FixedField
public import Lib.BrumerStark.ClassNumber.SigmaEll
public import Lib.BrumerStark.ClassNumber.SmoothedClassGroup
public import Lib.BrumerStark.Core.Basic
public import Lib.BrumerStark.Selmer.Basic
public import Lib.BrumerStark.Selmer.Finite
import Lib.BrumerStark.ClassNumber.ArtinFormalism
import Lib.BrumerStark.ClassNumber.CharBridge
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.ClassNumber.StickelbergerIntegral
import Lib.BrumerStark.Core.FittingBridge
import Lib.BrumerStark.Core.IndexProduct
import Lib.BrumerStark.Core.LValueUnique
import Lib.BrumerStark.Core.TrivialZeroFree
import Lib.BrumerStark.Ribet.RingBridge
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Card
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Local
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Dasgupta–Kakde §5.1: Theorem 5.1 When `Σ_ℓ = ∅`

Formalizes the empty-`Σ_p` case of Dasgupta–Kakde (2023), Theorem 5.1 (§5.1):

* `sigmaEll F H Sram G'`: the subset `Σ_ℓ = {v ∈ Sram | D_v ∩ G' = 1}` of ramified primes whose
  decomposition group is an `ℓ`-group (DK eq. (58)).
* `placeLattice_chiComponent_subsingleton`: for any `U ⊆ Sram` disjoint from `sigmaEll`,
  `(Y_{H, U})_R = 0` on a faithful `χ`-component `R = O[G]_χ` (used in both §5.1 and Lemma 5.5).
* `selmerToRayDualT_chiComponent_bijective_of_sigmaEll_empty`: DK eq. (62),
  `Sel_{Sram}^T(H)_R ≃ Cl^T(H)_R^∨` when `Σ_ℓ = ∅`.
* `card_quotient_prod_chiComponent_eq_baseAscent_of_sigmaEll_empty`: unitness of the `Sram`-Euler
  factors in `O` (DK eq. (66)), giving `#O / (∏_{ψ ∈ Ψ_χ} ψ(Θ^#)) = #O / (χ_p(Θ_p))` and
  non-vanishing of `ψ(Θ^#)` for all `ψ ∈ Ψ_χ`.
* `chiComponent_fittingIdeal_eq_of_sigmaEll_empty`: DK Theorem 5.1 when `Σ_ℓ = ∅`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative Pointwise

namespace Lib.BrumerStark.ClassNumber

section SigmaEmpty

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

private theorem euler_unit_of_unramified_sigmaEll_empty {ℓ : ℕ} [Fact ℓ.Prime]
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    {Sram : Finset (HeightOneSpectrum (𝓞 F))} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (B : CharBridge O (H ≃ₐ[F] H)) {G' : Subgroup (H ≃ₐ[F] H)}
    (hG'_cop : Nat.Coprime (Nat.card G') ℓ) (hG'_idx : ∃ k : ℕ, G'.index = ℓ ^ k)
    {χ : G' →* Oˣ} (hχ_inj : Function.Injective χ) (hSig : sigmaEll F H Sram G' = ∅)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ Sram) {π : (v.adicCompletion F)ˣ}
    (hπ : TauCeti.normalizedValuation (v.adicCompletion F) π = Multiplicative.ofAdd (1 : ℤ))
    {ψ : (H ≃ₐ[F] H) →* Oˣ} (hψ : ψ.comp G'.subtype = χ) (hunr : (galCharToHecke F H (B.toComplex ψ)).IsUnramifiedAt v) :
    let g_v := ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π)
    (galCharToHecke F H (B.toComplex ψ)).localValue v = (B.toComplex ψ g_v : ℂ) ∧ IsUnit ((1 : O) - (ψ g_v : O)) := by
  classical
  let g_v := ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π)
  have hπ_val : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer (π : v.adicCompletion F) := by
    have h1 : TauCeti.normalizedValuationWithZero (v.adicCompletion F) (π : v.adicCompletion F) = WithZero.exp (1 : ℤ) := by rw [TauCeti.normalizedValuationWithZero_coe, hπ]; rfl
    rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion] at h1; have h2 : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by simpa using congrArg (·⁻¹) h1
    rwa [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range ⟨_, h2⟩]
  refine ⟨by rw [hunr.localValue_eq _ hπ_val]; simp [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom, galCharToHecke], ?_⟩
  have hnot : v ∉ sigmaEll F H Sram G' := by rw [hSig]; simp
  simp only [sigmaEll, Finset.mem_filter, hv, true_and, not_forall] at hnot
  obtain ⟨w, hw_lo, hne⟩ := hnot; obtain ⟨⟨σ, hσmem⟩, hσ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hσ_stab : σ ∈ MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal := by rw [MulAction.mem_stabilizer_iff, show σ • w.asIdeal = (actPlace σ w).asIdeal from by rw [asIdeal_actPlace]; rfl, show actPlace σ w = w from hσmem.1]
  have : w.asIdeal.LiesOver v.asIdeal := hw_lo; obtain ⟨x, hx⟩ := (by rw [range_localArtinAt v w]; exact ⟨σ, hσ_stab, rfl⟩ : Group.Abelianization.of σ ∈ (localArtinAt F H v).range)
  have hart : ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x) = σ := Group.Abelianization.of_injective <| by
    have h1 := of_ideleClassArtinMap F H IsSepClosed.lift (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x); rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, toMul_ofMul] at h1; exact h1.trans hx
  let k : ℤ := (TauCeti.normalizedValuation (v.adicCompletion F) x).toAdd; let u : (v.adicCompletion F)ˣ := x * π ^ (-k)
  have hu_norm : TauCeti.normalizedValuation (v.adicCompletion F) u = 1 := Multiplicative.toAdd.injective (by simp [u, k, hπ])
  have hu_val : Valued.v (u : v.adicCompletion F) = 1 := by
    have h1 : TauCeti.normalizedValuationWithZero (v.adicCompletion F) (u : v.adicCompletion F) = 1 := by rw [TauCeti.normalizedValuationWithZero_coe, hu_norm]; rfl
    rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion] at h1; simpa using congrArg (·⁻¹) h1
  let u₀ : (v.adicCompletionIntegers F)ˣ := ⟨⟨u, le_of_eq hu_val⟩, ⟨(u⁻¹ : (v.adicCompletion F)ˣ), by change Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤ 1; rw [Units.val_inv_eq_inv_val, map_inv₀, hu_val, inv_one]⟩, Subtype.ext (Units.mul_inv u), Subtype.ext (Units.inv_mul u)⟩
  have hval_C : B.toComplex ψ σ = B.toComplex ψ g_v ^ k := Units.ext <| by
    have hres_u : (B.toComplex ψ (ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) : ℂ) = 1 := by simpa [u₀, NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom, galCharToHecke] using (NumberField.HeckeCharacter.isUnramifiedAt_iff.mp hunr) u₀
    rw [← hart, show x = u * π ^ k by simp [u, mul_assoc]]; simp only [map_mul, map_zpow, Units.val_mul, hres_u, one_mul, Units.val_zpow_eq_zpow_val]; rfl
  have hval_O : ψ σ = ψ g_v ^ k := by
    have htoC : ∀ g, Units.map B.toC.toMonoidHom (B.liftChar ψ g) = B.toComplex ψ g := fun g ↦ Units.ext (B.toC_liftChar_apply ψ g)
    have htoO : ∀ g, Units.map B.toO.toMonoidHom (B.liftChar ψ g) = ψ g := fun g ↦ Units.ext (B.toO_liftChar_apply ψ g)
    have hb : B.liftChar ψ σ = B.liftChar ψ g_v ^ k := (Units.map_injective B.toC_injective) (by rw [map_zpow, htoC, htoC, hval_C])
    have ho := congrArg (Units.map B.toO.toMonoidHom) hb; rw [map_zpow, htoO, htoO] at ho; exact ho
  let m := G'.index; obtain ⟨j, hj⟩ := hG'_idx
  have hgv_pow_ne1 : (ψ g_v) ^ m ≠ 1 := fun h ↦ by
    let _ : Fintype G' := Fintype.ofFinite _; let σ' : G' := ⟨σ, hσmem.2⟩
    have hdvd : orderOf (χ σ') ∣ Nat.card G' := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one])
    have hdvd2 : orderOf (χ σ') ∣ m := orderOf_dvd_of_pow_eq_one <| by change (χ σ') ^ m = 1; rw [← hψ]; change (ψ σ) ^ m = 1; rw [hval_O, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]
    have hcop : Nat.Coprime (Nat.card G') m := by dsimp only [m]; rw [hj]; exact hG'_cop.pow_right j
    exact hσ1 (Subtype.ext (congrArg (Subtype.val : G' → H ≃ₐ[F] H) (hχ_inj ((orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hdvd2))).trans (map_one χ).symm))))
  have hgv_mem : g_v ^ m ∈ G' := by let _ := Fintype.ofFinite ((H ≃ₐ[F] H) ⧸ G'); rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, show m = Nat.card ((H ≃ₐ[F] H) ⧸ G') from Subgroup.index_eq_card G', Nat.card_eq_fintype_card]; exact pow_card_eq_one
  let ζ : Oˣ := χ ⟨g_v ^ m, hgv_mem⟩; have hζ_eq : ζ = (ψ g_v) ^ m := by simpa [ζ] using (DFunLike.congr_fun hψ ⟨g_v ^ m, hgv_mem⟩).symm
  have hζ_pow : ζ ^ Nat.card G' = 1 := by let _ := Fintype.ofFinite G'; rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
  obtain ⟨w_u, hw_u⟩ := isUnit_one_sub_of_coprime_order hζ_pow hG'_cop (hζ_eq ▸ hgv_pow_ne1)
  have hfac : (1 - (ψ g_v : O)) * ∑ i ∈ Finset.range m, (ψ g_v : O) ^ i = 1 - (ζ : O) := by
    rw [hζ_eq, Units.val_pow_eq_pow_val]; calc (1 - (ψ g_v : O)) * ∑ i ∈ Finset.range m, (ψ g_v : O) ^ i = -((∑ i ∈ Finset.range m, (ψ g_v : O) ^ i) * ((ψ g_v : O) - 1)) := by ring
      _ = -((ψ g_v : O) ^ m - 1) := by rw [geom_sum_mul]
      _ = 1 - (ψ g_v : O) ^ m := by ring
  exact isUnit_of_mul_isUnit_left (hfac.symm ▸ (⟨w_u, hw_u⟩ : IsUnit (1 - (ζ : O))))

/-- **DK eq. (66):** when `Σ_ℓ = ∅`, every `ψ ∈ Ψ_χ` has `ψ(Θ_{Sram,T}^#) ≠ 0`, and
`#(O ⧸ (∏_{ψ ∈ Ψ_χ} ψ(Θ_{Sram,T}^#))) = #(O ⧸ (χ_p(Θ_p)))`. -/
theorem card_quotient_prod_chiComponent_eq_baseAscent_of_sigmaEll_empty
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hSig_empty : sigmaEll F H Sram G' = ∅)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp)
    (Θ_p : MonoidAlgebra ℤ (H ≃ₐ[IntermediateField.fixedField G'] H))
    (hΘ_p :
      letI : NumberField (IntermediateField.fixedField G') := NumberField.of_intermediateField _
      letI : IsAbelianGalois (IntermediateField.fixedField G') H := IsAbelianGalois.tower_top F _ H
      IsStickelbergerSharpT (IntermediateField.fixedField G') H
        (ramifiedPrimeSet_baseAscent Sram G') (primesAboveFinset F (IntermediateField.fixedField G') D.T)
        Θ_p) :
    let Ψ := componentCharSet O (H ≃ₐ[F] H) G' χ
    letI : Fintype Ψ := Fintype.ofFinite Ψ
    let χ_p : (H ≃ₐ[IntermediateField.fixedField G'] H) →* Oˣ :=
      χ.comp (galFixedFieldEquiv G').toMonoidHom
    (∀ ψ : Ψ, ψ.1.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_sharp) ≠ 0) ∧
    Nat.card (O ⧸ Ideal.span
      {∏ ψ : Ψ, ψ.1.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_sharp)}) =
      Nat.card (O ⧸ Ideal.span
        {χ_p.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_p)}) := by
  classical
  let G := H ≃ₐ[F] H; let H_p := IntermediateField.fixedField G'; have hcG' : cmConjAut F H ∈ G' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index
  let _ : NumberField H_p := NumberField.of_intermediateField _; let _ : NumberField.IsTotallyReal H_p := isTotallyReal_fixedField G' hcG'; let _ : IsAbelianGalois H_p H := IsAbelianGalois.tower_top F _ H
  let Ψ := componentCharSet O G G' χ; let _ : Fintype Ψ := Fintype.ofFinite Ψ; let χ_p : (H ≃ₐ[H_p] H) →* Oˣ := χ.comp (galFixedFieldEquiv G').toMonoidHom
  obtain ⟨B⟩ := exists_charBridge (ℓ := ℓ) O G; obtain ⟨ψ₀_val, hψ₀_rest⟩ := MonoidHom.domRestrict_surjective (M := O) G' χ
  have hψ₀ : ψ₀_val ∈ Ψ := MonoidHom.ext fun g ↦ by simpa [MonoidHom.domRestrictHom_apply] using DFunLike.congr_fun hψ₀_rest g
  let χ_pC : (H ≃ₐ[H_p] H) →* ℂˣ := (B.toComplex ψ₀_val).comp (galIncl F H_p H)
  have hχ_pC_inj : Function.Injective χ_pC := fun σ₁ σ₂ h ↦ by
    have h1 : ψ₀_val ((galFixedFieldEquiv G' (σ₁ * σ₂⁻¹) : G') : G) = 1 := by
      rw [← MonoidHom.mem_ker, ← B.ker_toComplex, MonoidHom.mem_ker]; change B.toComplex ψ₀_val (galIncl F H_p H (σ₁ * σ₂⁻¹)) = 1
      change B.toComplex ψ₀_val (galIncl F H_p H σ₁) = B.toComplex ψ₀_val (galIncl F H_p H σ₂) at h; rw [map_mul, map_mul, map_inv, map_inv, h, mul_inv_cancel]
    exact eq_of_mul_inv_eq_one ((galFixedFieldEquiv G').injective (hχ_faithful ((by rw [← hψ₀]; exact h1 : χ _ = 1).trans (map_one χ).symm)))
  have hodd : ∀ ψ : Ψ, B.toComplex ψ.1 (cmConjAut F H) = -1 := fun ψ ↦ (B.toComplex_apply_eq_neg_one_iff ψ.1 (cmConjAut F H)).mpr ((DFunLike.congr_fun ψ.2 ⟨cmConjAut F H, hcG'⟩).trans (hχ_odd _ rfl))
  choose π_v hπ_v using fun v : HeightOneSpectrum (𝓞 F) ↦ TauCeti.exists_isUniformizer (v.adicCompletion F)
  let g_v : HeightOneSpectrum (𝓞 F) → G := fun v ↦ ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v (π_v v))
  have heuler : ∀ (ψ : Ψ) (v : HeightOneSpectrum (𝓞 F)), v ∈ Sram →
      ((galCharToHecke F H (B.toComplex ψ.1)).IsUnramifiedAt v → (galCharToHecke F H (B.toComplex ψ.1)).localValue v = (B.toComplex ψ.1 (g_v v) : ℂ)) ∧
      ((if (galCharToHecke F H (B.toComplex ψ.1)).IsUnramifiedAt v then (galCharToHecke F H (B.toComplex ψ.1)).localValue v else 0) ≠ 1) ∧
      IsUnit (B.toO (if (galCharToHecke F H (B.toComplex ψ.1)).IsUnramifiedAt v then 1 - (B.liftChar ψ.1 (g_v v) : B.baseRing) else 1)) := fun ψ v hv ↦ by
    by_cases hunr : (galCharToHecke F H (B.toComplex ψ.1)).IsUnramifiedAt v
    · obtain ⟨hloc, hu⟩ := euler_unit_of_unramified_sigmaEll_empty B hG'_coprime hG'_index hχ_faithful hSig_empty hv ((TauCeti.isUniformizer_def (π_v v)).mp (hπ_v v)) ψ.2 hunr
      have hO_eq : B.toO (1 - (B.liftChar ψ.1 (g_v v) : B.baseRing)) = (1 : O) - (ψ.1 (g_v v) : O) := by rw [map_sub, map_one, B.toO_liftChar_apply]
      have hC_ne1 : (B.toComplex ψ.1 (g_v v) : ℂ) ≠ 1 := fun h1 ↦ hu.ne_zero <| sub_eq_zero.mpr <| by
        have hb : (B.liftChar ψ.1 (g_v v) : B.baseRing) = 1 := B.toC_injective (by rw [B.toC_liftChar_apply, map_one, h1])
        have ho := congrArg B.toO hb; rw [B.toO_liftChar_apply, map_one] at ho; exact ho.symm
      exact ⟨fun _ ↦ hloc, by split_ifs; rw [hloc]; exact hC_ne1, by split_ifs; rw [hO_eq]; exact hu⟩
    · simp [hunr]
  refine ⟨fun ψ h0 ↦ ?_, ?_⟩
  · rw [B.charEval_eq_zero_iff, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl, charEval_intCast_eq_sum, hΘ] at h0; exact (smoothedLValueT_ne_zero_iff_of_odd Sram D.T (hodd ψ)).mpr (fun v hv ↦ (heuler ψ v hv).2.1) h0
  · let E_base : B.baseRing := ∏ ψ : Ψ, ∏ v ∈ Sram, if (galCharToHecke F H (B.toComplex ψ.1)).IsUnramifiedAt v then 1 - (B.liftChar ψ.1 (g_v v) : B.baseRing) else 1
    have hE_unit : IsUnit (B.toO E_base) := by dsimp only [E_base]; rw [map_prod]; exact IsUnit.prod_iff.mpr fun ψ _ ↦ by rw [map_prod]; exact IsUnit.prod_iff.mpr fun v hv ↦ (heuler ψ v hv).2.2
    have hEC : B.toC E_base = ∏ ψ : Ψ, ∏ v ∈ Sram, ((1 : ℂ) - if (galCharToHecke F H (B.toComplex ψ.1)).IsUnramifiedAt v then (galCharToHecke F H (B.toComplex ψ.1)).localValue v else 0) := by
      dsimp only [E_base]; simp only [map_prod]; refine Finset.prod_congr rfl fun ψ _ ↦ Finset.prod_congr rfl fun v hv ↦ ?_; split_ifs with hunr; · rw [map_sub, map_one, B.toC_liftChar_apply, (heuler ψ v hv).1 hunr]
      · simp
    have hΘp_map : ∀ {R' : Type} [CommRing R'] (f : ℤ →+* R') (ρ : G →* (R')ˣ) (ρ' : (H ≃ₐ[H_p] H) →* (R')ˣ) (_ : ∀ σ, ρ (galIncl F H_p H σ) = ρ' σ) (a : MonoidAlgebra ℤ (H ≃ₐ[H_p] H)),
        ρ.charEval (MonoidAlgebra.mapRingHom G f (MonoidAlgebra.mapDomainRingHom ℤ (galIncl F H_p H) a)) = ρ'.charEval (MonoidAlgebra.mapRingHom (H ≃ₐ[H_p] H) f a) := fun f ρ ρ' hρ a ↦ by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | single σ n => simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, TauCeti.DiagonalizableGroup.point_single, hρ σ]
    let Θ_p_F := MonoidAlgebra.mapDomainRingHom ℤ (galIncl F H_p H) Θ_p; have hΘp_O := hΘp_map (algebraMap ℤ O) ψ₀_val χ_p (fun σ ↦ DFunLike.congr_fun hψ₀ (galFixedFieldEquiv G' σ)) Θ_p; have hΘp_C := hΘp_map (algebraMap ℤ ℂ) (B.toComplex ψ₀_val) χ_pC (fun _ ↦ rfl) Θ_p
    have hfilt : ∀ ψ' : G →* ℂˣ, ψ'.comp (galIncl F H_p H) = χ_pC ↔ B.toComplex.symm ψ' ∈ Ψ := fun ψ' ↦ by
      have hiff : ∀ g : G', B.toComplex.symm ψ' g = ψ₀_val g ↔ ψ' g = B.toComplex ψ₀_val g := fun g ↦
        ⟨fun h ↦ Units.ext <| by have hb : (B.liftChar (B.toComplex.symm ψ') g : B.baseRing) = B.liftChar ψ₀_val g := B.toO_injective (by simpa [B.toO_liftChar_apply] using congrArg Units.val h); simpa [B.toC_liftChar_apply] using congrArg B.toC hb,
         fun h ↦ Units.ext <| by have hb : (B.liftChar (B.toComplex.symm ψ') g : B.baseRing) = B.liftChar ψ₀_val g := B.toC_injective (by simpa [B.toC_liftChar_apply] using congrArg Units.val h); simpa [B.toO_liftChar_apply] using congrArg B.toO hb⟩
      exact ⟨fun h ↦ MonoidHom.ext fun g ↦ by obtain ⟨σ, rfl⟩ := (galFixedFieldEquiv G').surjective g; exact ((hiff _).mpr (DFunLike.congr_fun h σ)).trans (DFunLike.congr_fun hψ₀ (galFixedFieldEquiv G' σ)),
        fun h ↦ MonoidHom.ext fun σ ↦ (hiff _).mp (by simpa using DFunLike.congr_fun (h.trans hψ₀.symm) (galFixedFieldEquiv G' σ))⟩
    have hC_eq : B.toC (∏ ψ : Ψ, (B.liftChar ψ.1).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ B.baseRing) Θ_sharp)) = B.toC ((B.liftChar ψ₀_val).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ B.baseRing) Θ_p_F) * E_base) := by
      have hcast : (algebraMap ℤ ℂ) = Int.castRingHom ℂ := rfl; have hΘ_val : ∀ ψ : Ψ, (B.toComplex ψ.1).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℂ) Θ_sharp) = smoothedLValueT F H Sram D.T (B.toComplex ψ.1) := fun ψ ↦ by rw [hcast, charEval_intCast_eq_sum, hΘ (B.toComplex ψ.1)]
      rw [map_prod, map_mul, hEC]; simp_rw [B.toC_charEval, hΘ_val]; rw [hΘp_C, hcast, charEval_intCast_eq_sum, hΘ_p χ_pC,
        smoothedLValueT_baseAscent_ramified_eq_empty H_p H _ _ (isRamifiedPrimeSet_baseAscent hSram G') hχ_pC_inj, artinFormalism_smoothedLValueT_empty F H_p H D.T (fun v hv ↦ D.hram v (D.hT_ℓ v hv)) χ_pC,
        show (∏ ψ' ∈ Finset.univ.filter (fun ψ' : G →* ℂˣ ↦ ψ'.comp (galIncl F H_p H) = χ_pC), smoothedLValueT F H ∅ D.T ψ') = ∏ ψ : Ψ, smoothedLValueT F H ∅ D.T (B.toComplex ψ.1) from
        (Finset.prod_bij (fun ψ _ ↦ B.toComplex ψ.1) (fun ψ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfilt _).mpr (by rw [MulEquiv.symm_apply_apply]; exact ψ.2)⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (B.toComplex.injective h)) (fun ψ' hψ' ↦ ⟨⟨B.toComplex.symm ψ', (hfilt ψ').mp (Finset.mem_filter.mp hψ').2⟩, Finset.mem_univ _, B.toComplex.apply_symm_apply ψ'⟩) (fun _ _ ↦ rfl)).symm, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ψ _ ↦ by simp only [smoothedLValueT]; ring
    have hO_eq := congrArg B.toO (B.toC_injective hC_eq); rw [map_prod, map_mul, B.toO_charEval, hΘp_O] at hO_eq; simp_rw [B.toO_charEval] at hO_eq; rw [hO_eq, Ideal.span_singleton_mul_right_unit hE_unit]

/-- **Dasgupta–Kakde Theorem 5.1, §5.1 (`Σ_ℓ = ∅`):** assuming `FittingInclusionProp` and
`sigmaEll F H Sram G' = ∅`, we have `Fitt_R(R ⊗ Sel_{Sram}^T(H)) = (Θ_{Sram,T}^#)`. -/
theorem chiComponent_fittingIdeal_eq_of_sigmaEll_empty
    {C : BaseFieldClass} (hfit : FittingInclusionFor C) (hC : C.pred F)
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hSig_empty : sigmaEll F H Sram G' = ∅)
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp) :
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    TauCeti.fittingIdeal R (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H Sram D.T) 0 =
      Ideal.span {algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R Θ_sharp} := by
  classical
  let G := H ≃ₐ[F] H; let R := chiComponent O G G' χ; let Ψ := componentCharSet O G G' χ; let _ : Fintype Ψ := Fintype.ofFinite Ψ; let N := R ⊗[MonoidAlgebra ℤ G] SelmerModule F H Sram D.T
  have hcG' : cmConjAut F H ∈ G' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index; have hG'_unit : IsUnit (Nat.card G' : O) := isUnit_natCast_of_coprime_padicInt hG'_coprime
  have := charZero_of_isDVR_padicInt ℓ O; have hG_ne0 : (Nat.card G : O) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'; have : Finite (O ⧸ Ideal.span {(Nat.card G : O)}) := finite_quotient_span_natCast_of_isDVR_padicInt ℓ O Nat.card_pos.ne'
  obtain ⟨hqp_R, hle_mem⟩ := hfit ℓ F H hC D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd Θ_sharp hΘ
  have hle_R : TauCeti.fittingIdeal R N 0 ≤ Ideal.span {algebraMap (MonoidAlgebra ℤ G) R Θ_sharp} := fun x hx ↦ hle_mem x (memFittingIdealZero_of_mem_fittingIdeal hx)
  let eR : R ≃ₐ[O] Ψ.charGroupRing := chiComponentEquivCharGroupRing G' hG'_unit χ; let _ : Algebra R Ψ.charGroupRing := eR.toRingHom.toAlgebra; let N' := Ψ.charGroupRing ⊗[R] N
  let eLin : R ≃ₗ[R] Ψ.charGroupRing := { toFun := eR, invFun := eR.symm, left_inv := eR.left_inv, right_inv := eR.right_inv, map_add' := eR.map_add, map_smul' := fun r a ↦ map_mul eR r a }
  let eN : N ≃ₗ[R] N' := (TensorProduct.lid R N).symm.trans (TensorProduct.congr eLin (LinearEquiv.refl R N))
  have hP' : QuadraticallyPresented Ψ.charGroupRing N' := hqp_R.baseChange Ψ.charGroupRing; let θ : Ψ.charGroupRing := eR (algebraMap (MonoidAlgebra ℤ G) R Θ_sharp)
  have hfitt_eq_map : TauCeti.fittingIdeal Ψ.charGroupRing N' 0 = Ideal.map (algebraMap R Ψ.charGroupRing) (TauCeti.fittingIdeal R N 0) := TauCeti.fittingIdeal_baseChange (R := R) (S := Ψ.charGroupRing) N 0
  have hle_N' : TauCeti.fittingIdeal Ψ.charGroupRing N' 0 ≤ Ideal.span {θ} := by
    rw [hfitt_eq_map, show Ideal.span {θ} = Ideal.map (algebraMap R Ψ.charGroupRing) (Ideal.span {algebraMap (MonoidAlgebra ℤ G) R Θ_sharp}) from by rw [Ideal.map_span, Set.image_singleton]; rfl]; exact Ideal.map_mono hle_R
  let _ : NumberField (IntermediateField.fixedField G') := NumberField.of_intermediateField _; let _ : NumberField.IsTotallyReal (IntermediateField.fixedField G') := isTotallyReal_fixedField G' hcG'
  let _ : IsAbelianGalois (IntermediateField.fixedField G') H := IsAbelianGalois.tower_top F _ H; let D_p := dksData_baseAscent D G' hcG'; have hSram_p := isRamifiedPrimeSet_baseAscent hSram G'
  have hT_eq : primesAboveFinset F (IntermediateField.fixedField G') D.T = D_p.T := by ext w; dsimp only [D_p, dksData_baseAscent]; rw [mem_primesAboveFinset_iff, mem_primesAboveFinset]; exact ⟨fun ⟨v, hv, hlo⟩ ↦ (under_eq_iff_liesOver F _ v w).mpr hlo ▸ hv, fun hw ↦ ⟨w.under (𝓞 F), hw, (under_eq_iff_liesOver F _ (w.under (𝓞 F)) w).mp rfl⟩⟩
  obtain ⟨Θ_p, hΘ_p⟩ := exists_stickelbergerSharpT (IntermediateField.fixedField G') H (ramifiedPrimeSet_baseAscent Sram G') (primesAboveFinset F (IntermediateField.fixedField G') D.T)
    (fun v hv ↦ by by_contra h; exact hv ((hSram_p v).mpr h))
    (Finset.disjoint_left.mpr fun v hvS hvT ↦ by obtain ⟨v₀, hv₀T, hlo⟩ := (mem_primesAboveFinset_iff F _ D.T v).mp hvT; exact (hSram_p v).mp hvS (D_p.hram v fun hmem ↦ D.hT_ℓ v₀ hv₀T (by rw [hlo.over, Ideal.mem_comap, map_natCast]; exact hmem)))
    (hT_eq ▸ D_p.hT_cond1)
  obtain ⟨hcoord_ne0, hcard_O⟩ := card_quotient_prod_chiComponent_eq_baseAscent_of_sigmaEll_empty F H D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd hSig_empty Θ_sharp hΘ Θ_p hΘ_p
  have hθ_eq : θ = Set.charGroupRing.proj Ψ (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ_sharp) := by dsimp only [θ, eR, chiComponentEquivCharGroupRing]; rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra O G) R, MonoidAlgebra.algebraMap_def]; rfl
  have hθ_coord : ∀ ψ : Ψ, (θ : Ψ → O) ψ = ψ.1.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ_sharp) := fun ψ ↦ by rw [hθ_eq, Set.charGroupRing.coe_proj_apply]
  have hθ_nzd : θ ∈ nonZeroDivisors Ψ.charGroupRing := mem_nonZeroDivisors_charGroupRing_of_ne_zero hG_ne0 fun ψ ↦ by rw [hθ_coord ψ]; exact hcoord_ne0 ψ
  have hbij := selmerToRayDualT_chiComponent_bijective_of_sigmaEll_empty F H D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd hSig_empty; have hcard_N' : Nat.card N' = Nat.card (O ⧸ Ideal.span {∏ ψ : Ψ, (θ : Ψ → O) ψ}) := by rw [← Nat.card_congr eN.toEquiv, Nat.card_congr (Equiv.ofBijective _ hbij), card_rayDual_chiComponent_eq hfit F H hC D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd Θ_p hΘ_p]; simp_rw [hθ_coord]; convert hcard_O.symm
  have : Finite (R ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H D.T) := finite_chiComponent_tensor_of_finite (ℓ := ℓ) O G' χ; have hfin_N' : Finite N' := Finite.of_equiv _ ((Equiv.ofBijective _ hbij).symm.trans eN.toEquiv); have hfin_θ : Finite (Ψ.charGroupRing ⧸ Ideal.span {θ}) := (Set.charGroupRing.finite_quotient_span_iff hG_ne0 hθ_nzd).mpr (Nat.finite_of_card_ne_zero (hcard_N' ▸ Nat.card_pos.ne'))
  obtain ⟨det, hfitt_det⟩ := hP'.isPrincipal_fittingIdeal.principal
  have hdet_nzd : det ∈ nonZeroDivisors Ψ.charGroupRing := by
    rw [Set.charGroupRing.mem_nonZeroDivisors_iff Ψ hG_ne0]; intro ψ hψ0; let K := FractionRing O; let evK : Ψ.charGroupRing →+* K := (algebraMap O K).comp (Set.charGroupRing.evalAlgHom ψ.2).toRingHom; let _ : Algebra Ψ.charGroupRing K := evK.toAlgebra
    have hmap_bot : (TauCeti.fittingIdeal Ψ.charGroupRing N' 0).map evK = ⊥ := by rw [hfitt_det, Ideal.map_span, Set.image_singleton, show evK det = 0 from by simp [evK, Set.charGroupRing.evalAlgHom_apply, hψ0], Ideal.span_singleton_eq_bot]
    have hns : ¬ Subsingleton (K ⊗[Ψ.charGroupRing] N') := by rw [← TauCeti.fittingIdeal_zero_map_eq_top_iff]; change (TauCeti.fittingIdeal Ψ.charGroupRing N' 0).map evK ≠ ⊤; rw [hmap_bot]; exact bot_ne_top
    apply hns; refine ⟨fun a b ↦ ?_⟩; suffices h0 : ∀ z : K ⊗[Ψ.charGroupRing] N', z = 0 by rw [h0 a, h0 b]
    intro z; have h1 := congrArg ((Nat.card N' : K)⁻¹ • ·) (smul_card_eq_zero_tensor z); rwa [smul_zero, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_smul] at h1
  obtain ⟨u, hu_eq⟩ := Ideal.mem_span_singleton.mp (hle_N' (by rw [hfitt_det]; exact Submodule.subset_span rfl)); have hu_eq' : det = u * θ := hu_eq.trans (mul_comm θ u)
  have hu_nzd : u ∈ nonZeroDivisors Ψ.charGroupRing := by rw [mem_nonZeroDivisors_iff] at hdet_nzd ⊢; exact ⟨fun y hy ↦ hdet_nzd.1 y (by rw [hu_eq', mul_assoc, mul_comm θ y, ← mul_assoc, hy, zero_mul]), fun y hy ↦ hdet_nzd.2 y (by rw [hu_eq', ← mul_assoc, hy, zero_mul])⟩
  have hfitt_eq' : TauCeti.fittingIdeal Ψ.charGroupRing N' 0 = Ideal.span {θ} := (isUnit_of_card_eq_of_fittingIdeal_eq_mul hG_ne0 hP' hu_nzd hθ_nzd hfin_θ (by rw [hfitt_det, hu_eq']) hcard_N').2
  rw [hfitt_eq_map, show Ideal.span {θ} = Ideal.map (algebraMap R Ψ.charGroupRing) (Ideal.span {algebraMap (MonoidAlgebra ℤ G) R Θ_sharp}) from by rw [Ideal.map_span, Set.image_singleton]; rfl] at hfitt_eq'
  ext a; have hiff : ∀ I : Ideal R, a ∈ I ↔ eR a ∈ Ideal.map (algebraMap R Ψ.charGroupRing) I := fun I ↦ ⟨fun ha ↦ Ideal.mem_map_of_mem _ ha, fun ha ↦ by obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective (algebraMap R Ψ.charGroupRing) eR.surjective).mp ha; exact eR.injective (show eR b = eR a from hba) ▸ hb⟩
  rw [hiff, hfitt_eq', ← hiff]

end SigmaEmpty

end Lib.BrumerStark.ClassNumber
