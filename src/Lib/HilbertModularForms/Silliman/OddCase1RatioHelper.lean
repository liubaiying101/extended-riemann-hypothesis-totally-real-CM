module

public import Lib.DeligneRibet.PadicLFunction.StickelbergerCongruence
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.OddAlgHelper
public import Lib.HilbertModularForms.Silliman.OddCase1GaussHelper
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Silliman.CuspHelper
import Lib.HilbertModularForms.Silliman.DyadicHiAlgHelper
import Lib.HilbertModularForms.Silliman.OddCase2W1Helper
import Lib.HilbertModularForms.Silliman.PIDRetraction
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Lattice
import TauCeti.NumberTheory.Padics.PadicIntegers
import Lib.BrumerStark.ClassNumber.PadicDVR

/-!
# Case-1 (`Sram = ∅`) Stickelberger Ratio Descent, Reflection, and Denominator Clearing

1. `exists_case1_inv_ratio_extended` and `exists_case1_inv_ratio_descend`: constructs and descends
   `x ∈ S.R⁰` satisfying `oddJointEvalK S' x' χ * charEvalRat χ⁻¹ Θ_0 = charEvalRat χ⁻¹ Θ_k`.
2. `mem_C_pkChar_of_comp_injective`, `ordProjForms_empty_eq_self`, and
   `exists_pow_p_mul_mem_range_oddJointEvalK`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.BrumerStark.ClassNumber Lib.DeligneRibet.PadicLFunction
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

/-! ### 1. Case-1 inverted Stickelberger ratio and descent -/

section Case1Ratio

variable {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
  [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- Any finite `ℤ_[ℓ]`-DVR has characteristic zero. -/
theorem charZero_of_padicInt_dvr (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] : CharZero O :=
  charZero_of_injective_algebraMap (Ribet.algebraMap_padicInt_injective_of_dvr (ℓ := ℓ) (O := O))

/-- Over an extended `OddHMFSetup` with `#Gal(H/F)`-th roots of unity and `S.Sram = ∅`,
produces `x ∈ S.R⁰` with `oddJointEvalK S x χ * charEvalRat χ⁻¹ Θ_0 = charEvalRat χ⁻¹ Θ_k`. -/
theorem exists_case1_inv_ratio_extended (S : OddHMFSetup ℓ F H) [Nontrivial S.R] [CharZero S.O]
    (hSram : S.Sram = ∅) {ω : S.O} (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H)))
    {Θ_0 : MonoidAlgebra ℚ (H ≃ₐ[F] H)} (hΘ_0 : IsStickelbergerSharpAtOneSubT F H ∅ ∅ 1 Θ_0) :
    ∃ N : ℕ, ∀ (k : ℕ), 2 ≤ k → Odd k → (ℓ - 1) * ℓ ^ N ∣ k - 1 →
      ∀ (Θ_k : MonoidAlgebra ℚ (H ≃ₐ[F] H)), IsStickelbergerSharpAtOneSubT F H ∅ ∅ k Θ_k →
        ∃ x ∈ S.R⁰, ∀ χ : oddChars S,
          oddJointEvalK S x χ * charEvalRat χ.1⁻¹ Θ_0 = charEvalRat χ.1⁻¹ Θ_k := by
  classical
  have _ : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have _ : Nonempty (oddChars S) := oddChars_nonempty S hω
  let G := H ≃ₐ[F] H
  let Ψ := oddChars S
  let Ψ_inv : Set (G →* S.Oˣ) := {ψ | ψ⁻¹ ∈ Ψ}
  have hmem_inv (χ : Ψ) : χ.1⁻¹ ∈ Ψ_inv := by change (χ.1⁻¹)⁻¹ ∈ Ψ; rw [inv_inv]; exact χ.2
  have _ : Finite Ψ_inv := by
    have : Finite (G →* S.Oˣ) := finite_monoidHom_units_of_domain
    exact Subtype.finite
  have _ : Nonempty Ψ_inv := ⟨⟨(Classical.arbitrary Ψ).1⁻¹, hmem_inv (Classical.arbitrary Ψ)⟩⟩
  let invM : MonoidAlgebra S.O G ≃ₐ[S.O] MonoidAlgebra S.O G :=
    MonoidAlgebra.domCongr S.O S.O (MulEquiv.inv G)
  have hinv_eval (ψ : G →* S.Oˣ) (z : MonoidAlgebra S.O G) :
      ψ.charEval (invM z) = ψ⁻¹.charEval z := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | single g c => simp [invM, MonoidAlgebra.domCongr_single, MonoidHom.charEval]
  let toInv (y : Ψ.charGroupRing) : Ψ_inv.charGroupRing :=
    Set.charGroupRing.proj Ψ_inv (invM (Set.charGroupRing.proj_surjective Ψ y).choose)
  let ofInv (y : Ψ_inv.charGroupRing) : Ψ.charGroupRing :=
    Set.charGroupRing.proj Ψ (invM (Set.charGroupRing.proj_surjective Ψ_inv y).choose)
  have htoInv (y : Ψ.charGroupRing) (ψ : Ψ_inv) :
      (toInv y : Ψ_inv → S.O) ψ = (y : Ψ → S.O) ⟨ψ.1⁻¹, ψ.2⟩ := by
    dsimp only [toInv]
    rw [Set.charGroupRing.coe_proj_apply, hinv_eval]
    have hspec := (Set.charGroupRing.proj_surjective Ψ y).choose_spec
    have h1 := congrArg (fun u : Ψ.charGroupRing ↦ (u : Ψ → S.O) ⟨ψ.1⁻¹, ψ.2⟩) hspec
    simpa [Set.charGroupRing.coe_proj_apply] using h1
  have hofInv (y : Ψ_inv.charGroupRing) (χ : Ψ) :
      (ofInv y : Ψ → S.O) χ = (y : Ψ_inv → S.O) ⟨χ.1⁻¹, hmem_inv χ⟩ := by
    dsimp only [ofInv]
    rw [Set.charGroupRing.coe_proj_apply, hinv_eval]
    have hspec := (Set.charGroupRing.proj_surjective Ψ_inv y).choose_spec
    have h1 := congrArg (fun u : Ψ_inv.charGroupRing ↦ (u : Ψ_inv → S.O) ⟨χ.1⁻¹, hmem_inv χ⟩) hspec
    simpa [Set.charGroupRing.coe_proj_apply] using h1
  let invEquiv : Ψ.charGroupRing ≃ₐ[S.O] Ψ_inv.charGroupRing :=
    { toFun := toInv
      invFun := ofInv
      left_inv := fun y ↦ Set.charGroupRing.ext fun χ ↦ by
        rw [hofInv, htoInv]; exact congrArg (y : Ψ → S.O) (Subtype.ext (inv_inv _))
      right_inv := fun y ↦ Set.charGroupRing.ext fun ψ ↦ by
        rw [htoInv, hofInv]; exact congrArg (y : Ψ_inv → S.O) (Subtype.ext (inv_inv _))
      map_mul' := fun x y ↦ Set.charGroupRing.ext fun ψ ↦ by
        rw [Subalgebra.coe_mul, Pi.mul_apply, htoInv, htoInv, htoInv]; rfl
      map_add' := fun x y ↦ Set.charGroupRing.ext fun ψ ↦ by
        rw [Subalgebra.coe_add, Pi.add_apply, htoInv, htoInv, htoInv]; rfl
      commutes' := fun c ↦ Set.charGroupRing.ext fun ψ ↦ by
        rw [htoInv]; rfl }
  have _ : IsLocalRing Ψ.charGroupRing := isLocalRing_oddChars_charGroupRing S hω
  have _ : Nontrivial Ψ_inv.charGroupRing := invEquiv.injective.nontrivial
  have _ : IsLocalRing Ψ_inv.charGroupRing :=
    IsLocalRing.of_surjective' invEquiv.toRingHom invEquiv.surjective
  have _ : IsAdicComplete (Ideal.span {(ℓ : S.O)}) S.O := isAdicComplete_span_prime_of_finite S.O
  have hℓ_mem : (ℓ : S.O) ∈ IsLocalRing.maximalIdeal S.O :=
    (IsLocalRing.ringJacobson_eq_maximalIdeal S.O ▸
      IsAdicComplete.le_jacobson (Ideal.span {(ℓ : S.O)})) (Ideal.subset_span rfl)
  have _ : IsLocalization.Away (ℓ : S.O) (FractionRing S.O) := by
    have hℓ0 : (ℓ : S.O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S.O
    obtain ⟨eℓ, uℓ, huℓ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hℓ0 hϖ
    have heℓ : 1 ≤ eℓ := by
      by_contra h0; rw [show eℓ = 0 by omega, pow_zero, mul_one] at huℓ
      exact (IsLocalRing.mem_maximalIdeal (ℓ : S.O)).mp hℓ_mem (huℓ ▸ uℓ.isUnit)
    refine ⟨?_, ?_, fun h ↦ ⟨1, by simp [IsFractionRing.injective S.O (FractionRing S.O) h]⟩⟩
    · rintro ⟨_, m, rfl⟩
      exact isUnit_iff_ne_zero.mpr (by
        rw [map_pow]; exact pow_ne_zero m fun h ↦
          hℓ0 (IsFractionRing.injective S.O (FractionRing S.O) (h.trans (map_zero _).symm)))
    · intro z; obtain ⟨⟨a, ⟨b, hb0⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors S.O) z
      obtain ⟨n, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero hb0) hϖ
      obtain ⟨c, hc⟩ : b ∣ (ℓ : S.O) ^ n := by
        rw [hub, huℓ, mul_pow, ← pow_mul]
        exact mul_dvd_mul ub.isUnit.dvd (pow_dvd_pow ϖ (by nlinarith))
      exact ⟨⟨a * c, ⟨(ℓ : S.O) ^ n, n, rfl⟩⟩, by
        change z * algebraMap S.O (FractionRing S.O) ((ℓ : S.O) ^ n) =
          algebraMap S.O (FractionRing S.O) (a * c)
        rw [hc, map_mul, map_mul, ← mul_assoc, hab]⟩
  have hS0_ram : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 F))) →
      Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := fun v _ ↦ by
    by_contra hnot; have := (S.hSram v).mpr hnot; rw [hSram] at this; exact Finset.notMem_empty v this
  obtain ⟨eℂ⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := ℓ) S.O
  let ιK : FractionRing S.O →+* ℂ := eℂ.toRingHom.comp (algebraMap (FractionRing S.O) _)
  have hΘ_ne {k : ℕ} (hk : Odd k) {Θ : MonoidAlgebra ℚ G}
      (hΘ : IsStickelbergerSharpAtOneSubT F H ∅ ∅ k Θ) (ψ : Ψ_inv) : charEvalRat ψ.1 Θ ≠ 0 := by
    intro h0
    let χC : G →* ℂˣ := (Units.map (ιK.comp (algebraMap S.O (FractionRing S.O))).toMonoidHom).comp ψ.1
    have hodd : χC (cmConjAut F H) = -1 := Units.ext <| by
      have h1 : ψ.1⁻¹ (cmConjAut F H) = -1 := oddChars_odd S ψ.2
      have h2 : ψ.1 (cmConjAut F H) = -1 := by
        rw [← inv_inv (ψ.1 (cmConjAut F H)), ← MonoidHom.inv_apply, h1, inv_neg, inv_one]
      simp [χC, h2]
    have hval : ιK (charEvalRat ψ.1 Θ) = smoothedLValueAtOneSubT F H ∅ ∅ k χC := by
      rw [← hΘ χC]
      have hsum : Θ = ∑ σ : G, MonoidAlgebra.single σ (Θ.coeff σ) := by
        ext σ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
      conv_lhs => dsimp only [charEvalRat]; rw [hsum, map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, χC]
    rw [h0, map_zero] at hval
    have hne := heckeLContinued_one_sub_ne_zero_of_odd hodd hk
    exact hne (by simpa [smoothedLValueAtOneSubT, Iwasawa.sDepletedHeckeL] using hval.symm)
  obtain ⟨N, hN⟩ := exists_case1_stickelberger_ratio F H ℓ S.D.hℓ_odd ∅ hS0_ram
    (Finset.disjoint_empty_left _) S.O hℓ_mem Ψ_inv hΘ_0 (hΘ_ne odd_one hΘ_0)
  refine ⟨N, fun k hk2 hk_odd hdvd Θ_k hΘ_k ↦ ?_⟩
  obtain ⟨y, hy_nzd, hy_eval, -⟩ := hN k hk2 hdvd Θ_k hΘ_k (hΘ_ne hk_odd hΘ_k)
  let eAll : S.R ≃ₐ[S.O] Ψ_inv.charGroupRing := (oddREquivCharGroupRing S hω).trans invEquiv
  let x : S.R := eAll.symm y
  have hx_nzd : x ∈ S.R⁰ := mem_nonZeroDivisors_iff.mpr
    ⟨fun r hr ↦ eAll.injective (((mem_nonZeroDivisors_iff.mp hy_nzd).1 (eAll r)
        (by rw [← eAll.apply_symm_apply y, ← map_mul, hr, map_zero])).trans (map_zero _).symm),
     fun r hr ↦ eAll.injective (((mem_nonZeroDivisors_iff.mp hy_nzd).2 (eAll r)
        (by rw [← eAll.apply_symm_apply y, ← map_mul, hr, map_zero])).trans (map_zero _).symm)⟩
  refine ⟨x, hx_nzd, fun χ ↦ ?_⟩
  have h1 := hy_eval ⟨χ.1⁻¹, hmem_inv χ⟩
  have h2 : ((y : Ψ_inv → S.O) ⟨χ.1⁻¹, hmem_inv χ⟩) =
      (oddRToCharGroupRing S x : Ψ → S.O) χ := by
    have : eAll x = y := eAll.apply_symm_apply y
    rw [← this]
    exact (htoInv (oddRToCharGroupRing S x) ⟨χ.1⁻¹, hmem_inv χ⟩).trans
      (congrArg (oddRToCharGroupRing S x : Ψ → S.O) (Subtype.ext (inv_inv _)))
  rw [h2] at h1
  simpa [oddJointEvalK, Set.charGroupRing.evalAlgHom_apply] using h1

/-- Descends `x' ∈ (S.extendO O').R⁰` satisfying the Case-1 ratio identity back to `x ∈ S.R⁰`. -/
theorem exists_case1_inv_ratio_descend (S : OddHMFSetup ℓ F H)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [CharZero O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] [Algebra S.O O'] [IsScalarTower ℤ_[ℓ] S.O O']
    {ω : O'} (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H)))
    {Θ_0 Θ_k : MonoidAlgebra ℚ (H ≃ₐ[F] H)}
    (hΘ0_ne : ∀ χ : oddChars (S.extendO O'), charEvalRat χ.1⁻¹ Θ_0 ≠ 0)
    {x' : (S.extendO O').R} (hx'_nzd : x' ∈ (S.extendO O').R⁰)
    (hx'_eval : ∀ χ : oddChars (S.extendO O'),
      oddJointEvalK (S.extendO O') x' χ * charEvalRat χ.1⁻¹ Θ_0 = charEvalRat χ.1⁻¹ Θ_k) :
    ∃ x ∈ S.R⁰, oddRBaseChange S O' x = x' := by
  classical
  let G := H ≃ₐ[F] H
  let S' := S.extendO O'
  let d : ℕ := ∏ σ : G, (Θ_0.coeff σ).den * (Θ_k.coeff σ).den
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ ↦
    mul_ne_zero (Θ_0.coeff σ).den_nz (Θ_k.coeff σ).den_nz
  have hclear (Θ : MonoidAlgebra ℚ G) (hΘd : ∀ σ : G, (Θ.coeff σ).den ∣ d) :
      ∃ ΘZ : MonoidAlgebra ℤ G, ∀ χ : oddChars S',
        oddJointEvalK S' (algebraMap (MonoidAlgebra ℤ G) S'.R ΘZ) χ =
          (d : FractionRing O') * charEvalRat χ.1⁻¹ Θ := by
    let c (τ : G) : ℤ := (Θ.coeff τ).num * (d / (Θ.coeff τ).den : ℕ)
    refine ⟨∑ τ : G, MonoidAlgebra.single τ⁻¹ (c τ), fun χ ↦ ?_⟩
    rw [oddJointEvalK_algebraMap, map_sum, map_sum, map_sum]
    have hsumQ : Θ = ∑ τ : G, MonoidAlgebra.single τ (Θ.coeff τ) := by
      ext τ; simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
    conv_rhs => dsimp only [charEvalRat]; rw [hsumQ, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hc : (c τ : ℚ) = (d : ℚ) * Θ.coeff τ := by
      dsimp only [c]; rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [← Rat.num_div_den (Θ.coeff τ)]
      rw [mul_div_assoc', eq_div_iff (Nat.cast_ne_zero.mpr (Θ.coeff τ).den_nz), mul_assoc,
        ← Nat.cast_mul, Nat.div_mul_cancel (hΘd τ)]; ring
    have hq := congrArg (Rat.cast : ℚ → FractionRing O') hc
    rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at hq
    simp [MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, hq]; ring
  obtain ⟨Θ0Z, hΘ0Z⟩ := hclear Θ_0 fun σ ↦ dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ))
  obtain ⟨ΘkZ, hΘkZ⟩ := hclear Θ_k fun σ ↦ dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ))
  let a : S.R := algebraMap (MonoidAlgebra ℤ G) S.R Θ0Z
  let b : S.R := algebraMap (MonoidAlgebra ℤ G) S.R ΘkZ
  let _ : Algebra S.R S'.R := (oddRBaseChange S O').toAlgebra
  have hrel : x' * algebraMap S.R S'.R a = algebraMap S.R S'.R b := by
    apply oddJointEvalK_injective S' hω; funext χ
    rw [map_mul, show algebraMap S.R S'.R a = algebraMap (MonoidAlgebra ℤ G) S'.R Θ0Z from
        oddRBaseChange_algebraMap S O' Θ0Z,
      show algebraMap S.R S'.R b = algebraMap (MonoidAlgebra ℤ G) S'.R ΘkZ from
        oddRBaseChange_algebraMap S O' ΘkZ,
      Pi.mul_apply, hΘ0Z χ, hΘkZ χ, mul_left_comm, hx'_eval χ]
  have ha_nzd : algebraMap S.R S'.R a ∈ S'.R⁰ := by
    have hcancel : ∀ y : S'.R, algebraMap S.R S'.R a * y = 0 → y = 0 := fun y hy ↦ by
      apply oddJointEvalK_injective S' hω; rw [map_zero]; funext χ
      have h1 : oddJointEvalK S' (algebraMap S.R S'.R a) χ * oddJointEvalK S' y χ = 0 := by
        simpa [map_mul] using congrFun (congrArg (oddJointEvalK S') hy) χ
      rw [show algebraMap S.R S'.R a = algebraMap (MonoidAlgebra ℤ G) S'.R Θ0Z from
          oddRBaseChange_algebraMap S O' Θ0Z, hΘ0Z χ] at h1
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr hd0) (hΘ0_ne χ))
    exact mem_nonZeroDivisors_iff.mpr ⟨hcancel, fun y hy ↦ hcancel y (mul_comm y _ ▸ hy)⟩
  obtain ⟨πR, hπR_mul, hπR1⟩ := exists_oddR_retraction S O'
  let πL : S'.R →ₗ[S.R] S.R :=
    { toFun := πR, map_add' := πR.map_add, map_smul' := fun r y ↦ hπR_mul r y }
  obtain ⟨_, hlift, hnzd⟩ := descend_ratio_of_retraction (π := πL) hπR1 hrel ha_nzd
  exact ⟨πL x', hnzd hx'_nzd, hlift⟩

end Case1Ratio

/-! ### 2. Reflection, empty `ordProjForms`, and denominator clearing -/

section Case1Misc

variable {F : Type} [Field F] [NumberField F]

/-- `C_pkChar` reflects along any injective ring homomorphism `f : R →+* E`. -/
theorem mem_C_pkChar_of_comp_injective {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {R E : Type*}
    [CommRing R] [CommRing E] {f : R →+* E} (hf : Function.Injective f)
    {ψ : NarrowRayClassGroup 𝔫 →* Rˣ} {v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R}
    (hv : (f ∘ v) ∈ C_pkChar p k 𝔫 E ((Units.map f.toMonoidHom).comp ψ)) :
    v ∈ C_pkChar p k 𝔫 R ψ := by
  refine ⟨⟨fun g hg ↦ hf (by simpa using hv.1.1 g hg),
    fun g u hu ↦ hf (hv.1.2.1 g u hu),
    fun g b hb ↦ hf (by
      rw [map_mul, show f (borelSign k R b) = borelSign k E b by
        unfold borelSign; split_ifs <;> simp]
      exact hv.1.2.2 g b hb)⟩, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  funext g; apply hf
  have h := (Submodule.mem_iInf _).1 hv.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h
  simpa [diamondCusp, map_mul] using congrFun h g

/-- For `S = ∅`, `ordProjForms` is the identity on `formsOverChar`. -/
theorem ordProjForms_empty_eq_self [NumberField.IsTotallyReal F] (P : PolarizationData F)
    {A : Type*} [CommRing A] [IsNoetherianRing A] (I : Ideal A) [IsAdicComplete I A]
    [Finite (A ⧸ I)] {k : ℤ} (hk : 1 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) [Module.Finite A (formsOverChar P k 𝔫 A ψ)]
    (c : formsOverChar P k 𝔫 A ψ) :
    (ordProjForms P I hk 𝔫 ψ ∅ (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) c).1 = c.1 := by
  have hfix : LinearMap.restrict (heckeQProd k 𝔫 ψ ∅)
      (fun _ hc ↦ heckeQProd_mem_formsOverChar P hk (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) hc) c =
      (1 : A) • c := by
    apply Subtype.ext
    rw [Submodule.coe_smul_of_tower, one_smul]
    change heckeQProd k 𝔫 ψ ∅ c.1 = c.1
    rw [heckeQProd_empty]; rfl
  have _ : IsAdicComplete I (formsOverChar P k 𝔫 A ψ) := isAdicComplete_of_finite I
  have hfinA : ∀ r : ℕ, Finite (A ⧸ I ^ r) := fun r ↦ by
    have := finite_quot_pow_smul_top (R := A) (M := A) I r
    have heq : (I ^ r • ⊤ : Submodule A A) = I ^ r := by simp [smul_eq_mul, Ideal.mul_top]
    exact heq ▸ this
  exact congrArg Subtype.val
    (hidaProjector_of_eigenvalue_isUnit I (finite_quot_pow_smul_top I) hfinA isUnit_one hfix)

/-- Any function `f : oddChars S → FractionRing S.O` is cleared into `range (oddJointEvalK S)` by
some power `(ℓ : FractionRing S.O) ^ d`. -/
theorem exists_pow_p_mul_mem_range_oddJointEvalK {ℓ : ℕ} [Fact ℓ.Prime]
    {H : Type} [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (S : OddHMFSetup ℓ F H)
    (f : oddChars S → FractionRing S.O) :
    ∃ (d : ℕ) (u : S.R), ∀ χ : oddChars S,
      ((ℓ : ℕ) : FractionRing S.O) ^ d * f χ = oddJointEvalK S u χ := by
  classical
  have _ : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have _ : CharZero S.O := charZero_of_padicInt_dvr (ℓ := ℓ) S.O
  have hℓ : ℓ.Prime := Fact.out
  let G := H ≃ₐ[F] H
  obtain ⟨r, uG, huG_ndvd, hG_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := G)).ne' ℓ hℓ.ne_one
  have huG_O : IsUnit (uG : S.O) := by
    simpa using (PadicInt.isUnit_natCast_iff.mpr huG_ndvd).map (algebraMap ℤ_[ℓ] S.O)
  have _ : IsAdicComplete (Ideal.span {(ℓ : S.O)}) S.O := isAdicComplete_span_prime_of_finite S.O
  have hℓ_mem : (ℓ : S.O) ∈ IsLocalRing.maximalIdeal S.O :=
    (IsLocalRing.ringJacobson_eq_maximalIdeal S.O ▸
      IsAdicComplete.le_jacobson (Ideal.span {(ℓ : S.O)})) (Ideal.subset_span rfl)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S.O
  have hℓ0 : (ℓ : S.O) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  obtain ⟨eℓ, uℓ, huℓ⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hℓ0 hϖ
  have heℓ : 1 ≤ eℓ := by
    by_contra h0; rw [show eℓ = 0 by omega, pow_zero, mul_one] at huℓ
    exact (IsLocalRing.mem_maximalIdeal (ℓ : S.O)).mp hℓ_mem (huℓ ▸ uℓ.isUnit)
  have hclear_one (z : FractionRing S.O) :
      ∃ (n : ℕ) (a : S.O), ((ℓ : ℕ) : FractionRing S.O) ^ n * z = algebraMap S.O (FractionRing S.O) a := by
    obtain ⟨⟨a, ⟨b, hb0⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors S.O) z
    obtain ⟨n, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.ne_zero hb0) hϖ
    obtain ⟨c, hc⟩ : b ∣ (ℓ : S.O) ^ n := by
      rw [hub, huℓ, mul_pow, ← pow_mul]
      exact mul_dvd_mul ub.isUnit.dvd (pow_dvd_pow ϖ (by nlinarith))
    refine ⟨n, a * c, ?_⟩
    rw [show ((ℓ : ℕ) : FractionRing S.O) ^ n = algebraMap S.O (FractionRing S.O) ((ℓ : S.O) ^ n) by simp,
      mul_comm, hc, map_mul, map_mul, ← mul_assoc, hab]
  choose n a hna using fun χ : oddChars S ↦ hclear_one (f χ)
  let _ := Fintype.ofFinite (oddChars S)
  let s : ℕ := Finset.univ.sup n
  let gO : oddChars S → S.O := fun χ ↦ (ℓ : S.O) ^ (s - n χ) * a χ
  have hmem : (ℓ : S.O) ^ r • gO ∈ (oddChars S).charGroupRing := by
    have h1 : (uG : S.O) * (ℓ : S.O) ^ r = (Nat.card G : S.O) := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, mul_comm uG, ← hG_eq]
    rw [show (ℓ : S.O) ^ r • gO = (↑huG_O.unit⁻¹ : S.O) • ((Nat.card G : S.O) • gO) by
      rw [smul_smul, ← h1, ← mul_assoc, IsUnit.val_inv_mul, one_mul]]
    exact Subalgebra.smul_mem _ (Set.charGroupRing.card_smul_mem (oddChars S) gO) _
  obtain ⟨u, hu⟩ := oddRToCharGroupRing_surjective S ⟨(ℓ : S.O) ^ r • gO, hmem⟩
  refine ⟨r + s, u, fun χ ↦ ?_⟩
  have hev : oddJointEvalK S u χ =
      algebraMap S.O (FractionRing S.O) ((ℓ : S.O) ^ r * ((ℓ : S.O) ^ (s - n χ) * a χ)) := by
    simp [oddJointEvalK, Set.charGroupRing.evalAlgHom_apply, hu, gO]
  rw [hev, map_mul, map_mul, ← hna χ, map_pow, map_pow, map_natCast]
  have hle : n χ ≤ s := Finset.le_sup (Finset.mem_univ χ)
  rw [show r + s = r + (s - n χ + n χ) by omega, pow_add, pow_add]; ring

end Case1Misc

end Lib.HilbertModularForms.Silliman
