module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.RichDefs
public import Lib.BrumerStark.RitterWeiss.ReciprocitySignKernel
public import Lib.BrumerStark.RitterWeiss.ReciprocitySignLayer
public import Lib.BrumerStark.RitterWeiss.RichTop
public import Lib.ClassField.ClassFormationDuality.CanonicalDescent
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Open
import Lib.BrumerStark.RitterWeiss.SplittingFunctoriality
import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.ArtinLowDegree
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Norm
import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import TauCeti.NumberTheory.NumberField.LocalGlobal.Frobenius
import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.GroupHomology
import TauCeti.RepresentationTheory.Homological.TateCohomology.Connecting.LowDegree
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateNakayama

/-!
# Reciprocity Sign Identification and Frobenius-to-Idele-Class Comparison

Two foundational reciprocity lemmas for the extension-class comparison:

1. `reciprocityKernelMap_eq_artinMap`: in any class formation `cf` and layer refinement `T`,
   the choice-free kernel map `reciprocityKernelMap cf T : A^V / N_{V/V'}(A^{V'}) → (I_{Γ'})_N`
   identifies `[a]` with `+ [univCocycleOne (artinMap a)]` (fixing the exact `+1` sign via
   `SplittingFunctoriality` and `Cup/TateNakayama`).
2. `globalReciprocity_eq_rayClass_of_frob`: a `1`-cocycle `κ : Gal(L/F) → B₀` agreeing with
   `α(1 ⊗ [𝔓])` on unramified arithmetic Frobenii away from `Sram ∪ T` satisfies
   `κ(globalArtinMap H L c) = α(1 ⊗ rayClassS(c))` on every idele class `c ∈ C_H` (via
   `ideleClassGroup_hom_ext_of_raySubgroup_le`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.RitterWeiss

section GlobalFrobComparison

variable (ℓ : ℕ) [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- If a `1`-cocycle `κ : Gal(L/F) → B₀` agrees with `α(1 ⊗ [𝔓])` on unramified arithmetic
Frobenii away from `Sram ∪ T`, then on every idele class `c ∈ C_H` its restriction to `Gal(L/H)`
evaluates on `globalArtinMap H L ι c` to `α(1 ⊗ rayClassS(c))`. -/
theorem globalReciprocity_eq_rayClass_of_frob
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (B₀ : Type) [AddCommGroup B₀] [Module (ellMinusGroupRing F H ℓ) B₀]
    (α : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayClassSModule F H Sram D.T
      →ₗ[ellMinusGroupRing F H ℓ] B₀)
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] [IsGalois H L] (κ : (L ≃ₐ[F] L) → B₀)
    (hκ_coc : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ) (κ τ))
    (hκ_frob : ∀ (τ : L ≃ₐ[H] L) (𝔓 : HeightOneSpectrum (𝓞 H))
      (h𝔓 : 𝔓.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H D.T)),
      𝔓 ∉ primesOverFinset F H Sram →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
        Algebra.IsUnramifiedAt (𝓞 H) Q →
        (∀ x : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv x -
          x ^ Ideal.absNorm 𝔓.asIdeal ∈ Q) →
        κ (AlgEquiv.restrictScalars F τ) =
          α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ rayClassSModuleClass F H Sram D.T 𝔓 h𝔓))
    (ι : L →ₐ[H] SeparableClosure H) (c : IdeleClassGroup (𝓞 H) H) (σ : L ≃ₐ[H] L)
    (hσ : Group.Abelianization.of σ = Additive.toMul (globalArtinMap H L ι c)) :
    κ (AlgEquiv.restrictScalars F σ) =
      α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
        (rayClassSRep F H Sram D.T).asModuleEquiv.symm
          (Additive.ofMul (ideleClassToRayClassSHom F H Sram D.T c))) := by
  classical
  let κH : (L ≃ₐ[H] L) →* Multiplicative B₀ :=
    have hsm : ∀ y : B₀, groupRingSMul (ellMinusGroupRing F H ℓ) 1 y = y := fun y ↦ by
      change algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
        (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ)) • y = y
      rw [show MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) = 1 from rfl, map_one, one_smul]
    { toFun := fun τ ↦ Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ))
      map_one' := by
        apply Multiplicative.toAdd.injective
        have h1 := hκ_coc 1 1
        rw [mul_one, map_one, hsm] at h1
        change κ (AlgEquiv.restrictScalars F (1 : L ≃ₐ[H] L)) = 0
        rw [show AlgEquiv.restrictScalars F (1 : L ≃ₐ[H] L) = 1 from rfl]
        exact left_eq_add.mp h1
      map_mul' := fun τ₁ τ₂ ↦ by
        apply Multiplicative.toAdd.injective
        have hres : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ₁) = 1 := by
          ext x; apply (algebraMap H L).injective
          exact (AlgEquiv.restrictNormal_commutes _ H x).trans
            ((τ₁.commutes x).trans (by simp))
        change κ (AlgEquiv.restrictScalars F τ₁ * AlgEquiv.restrictScalars F τ₂) =
          κ (AlgEquiv.restrictScalars F τ₁) + κ (AlgEquiv.restrictScalars F τ₂)
        rw [hκ_coc, hres, hsm] }
  let κAb : Group.Abelianization (L ≃ₐ[H] L) →* Multiplicative B₀ := Group.Abelianization.lift κH
  let f : IdeleClassGroup (𝓞 H) H →* Multiplicative B₀ :=
    κAb.comp (MonoidHom.toAdditive.symm (globalArtinMap H L ι))
  let g : IdeleClassGroup (𝓞 H) H →* Multiplicative B₀ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
        (rayClassSRep F H Sram D.T).asModuleEquiv.symm
          (Additive.ofMul (ideleClassToRayClassSHom F H Sram D.T x))))
      map_one' := by
        apply Multiplicative.toAdd.injective
        change α (1 ⊗ₜ (rayClassSRep F H Sram D.T).asModuleEquiv.symm
          (Additive.ofMul ((ideleClassToRayClassSHom F H Sram D.T) 1))) = 0
        rw [map_one, ofMul_one, map_zero, TensorProduct.tmul_zero, map_zero]
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        change α (1 ⊗ₜ (rayClassSRep F H Sram D.T).asModuleEquiv.symm
          (Additive.ofMul (ideleClassToRayClassSHom F H Sram D.T (x * y)))) = _
        rw [map_mul, ofMul_mul, map_add, TensorProduct.tmul_add, map_add]; rfl }
  obtain ⟨𝔪₀, h𝔪₀⟩ := exists_raySubgroup_le_of_isOpen _ (isOpen_range_ideleClassNormMap H L)
  let 𝔪₁ : Modulus H :=
    Modulus.lcm (Modulus.lcm 𝔪₀ (smoothingModulusT F H D.T)) (smoothingModulusT F H Sram)
  let 𝔪 : Modulus H :=
    { finitePart := 𝔪₁.finitePart * ∏ 𝔓 ∈ TauCeti.NumberField.ramifiedSupport H L, 𝔓.asIdeal
      finitePart_ne_bot := by
        rw [← Ideal.zero_eq_bot, mul_ne_zero_iff, Finset.prod_ne_zero_iff]
        exact ⟨𝔪₁.finitePart_ne_zero, fun 𝔓 _ ↦ by simpa using 𝔓.ne_bot⟩
      infinitePart := 𝔪₁.infinitePart }
  have h𝔪₁𝔪 : 𝔪₁ ∣ 𝔪 := Modulus.dvd_iff.mpr ⟨dvd_mul_right _ _, Finset.Subset.refl _⟩
  have h𝔪₀𝔪 : 𝔪₀ ∣ 𝔪 :=
    Modulus.dvd_trans (Modulus.dvd_lcm_left _ _)
      (Modulus.dvd_trans (Modulus.dvd_lcm_left _ _) h𝔪₁𝔪)
  have hT𝔪 : smoothingModulusT F H D.T ∣ 𝔪 :=
    Modulus.dvd_trans (Modulus.dvd_lcm_right _ _)
      (Modulus.dvd_trans (Modulus.dvd_lcm_left _ _) h𝔪₁𝔪)
  have hS𝔪 : smoothingModulusT F H Sram ∣ 𝔪 :=
    Modulus.dvd_trans (Modulus.dvd_lcm_right _ _) h𝔪₁𝔪
  have hf_ker : raySubgroup 𝔪 ≤ f.ker := fun x hx ↦ by
    have hnorm := (raySubgroup_antitone h𝔪₀𝔪).trans h𝔪₀ hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.toAdditive_symm_apply_apply,
      (globalArtinMap_eq_zero_iff H L ι x).mpr hnorm, toMul_zero, map_one]
  have hg_ker : raySubgroup 𝔪 ≤ g.ker := fun x hx ↦ by
    have hray := (ker_rayClassQuotient (smoothingModulusT F H D.T)).symm.le
      (raySubgroup_antitone hT𝔪 hx)
    rw [MonoidHom.mem_ker] at hray ⊢
    change Multiplicative.ofAdd (α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
      (rayClassSRep F H Sram D.T).asModuleEquiv.symm
        (Additive.ofMul (QuotientGroup.mk (rayClassQuotient (smoothingModulusT F H D.T) x))))) = 1
    rw [hray, QuotientGroup.mk_one, ofMul_one, map_zero, TensorProduct.tmul_zero, map_zero,
      ofAdd_zero]
  have hfg : f = g := ideleClassGroup_hom_ext_of_raySubgroup_le hf_ker hg_ker fun 𝔓 h𝔓_supp π hπ ↦ by
    have h𝔓T_supp : 𝔓 ∉ (smoothingModulusT F H D.T).support := fun hm ↦
      h𝔓_supp (Modulus.support_mono hT𝔪 hm)
    have h𝔓S_supp : 𝔓 ∉ (smoothingModulusT F H Sram).support := fun hm ↦
      h𝔓_supp (Modulus.support_mono hS𝔪 hm)
    have h𝔓 : 𝔓.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H D.T) := by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      refine ⟨𝔓.ne_bot, by
        by_contra htop
        exact h𝔓T_supp ((Modulus.mem_support_iff _ 𝔓).mpr (Ideal.dvd_iff_le.mpr
          (le_sup_right.trans (𝔓.isMaximal.eq_of_le htop le_sup_left).symm.le)))⟩
    have h𝔓_not_Sram : 𝔓 ∉ primesOverFinset F H Sram := by
      rintro ⟨v, hv, hlo⟩
      apply h𝔓S_supp
      rw [Modulus.mem_support_iff]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem (rayIdeal F H) hv)
      rw [Ideal.dvd_iff_le, rayIdeal, Ideal.map_le_iff_le_comap]
      exact hlo.over.le
    have h𝔓_unram : 𝔓 ∉ TauCeti.NumberField.ramifiedSupport H L := fun hm ↦
      h𝔓_supp ((Modulus.mem_support_iff 𝔪 𝔓).mpr
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _))
    obtain ⟨Q, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 H) (𝓞 L) 𝔓
    have : Algebra.IsUnramifiedAt (𝓞 H) Q.asIdeal :=
      TauCeti.NumberField.isUnramifiedAway_ramifiedSupport _ h𝔓_unram Q.asIdeal
    obtain ⟨τ, hτ⟩ := NumberField.exists_isArithFrobAt H Q.asIdeal Q.ne_bot
    have hτ_frob : ∀ x : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv x -
        x ^ Ideal.absNorm (Q.under (𝓞 H)).asIdeal ∈ Q.asIdeal := fun x ↦ by
      have hcard : Nat.card (𝓞 H ⧸ Q.asIdeal.under (𝓞 H)) =
          Ideal.absNorm (Q.under (𝓞 H)).asIdeal := by
        rw [Ideal.absNorm_eq_natCard]; rfl
      rw [← hcard]
      exact hτ x
    have hf_val : f (IdeleClassGroup.ofAdicCompletion (𝓞 H) H (Q.under (𝓞 H)) π) =
        Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ)) := by
      simp only [f, κAb, MonoidHom.comp_apply, MonoidHom.toAdditive_symm_apply_apply,
        IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, toMul_ofMul,
        localArtinAt_uniformizer_eq_of_isArithFrobAt _ Q hτ hπ]
      rfl
    have hg_val : g (IdeleClassGroup.ofAdicCompletion (𝓞 H) H (Q.under (𝓞 H)) π) =
        Multiplicative.ofAdd (α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
          rayClassSModuleClass F H Sram D.T (Q.under (𝓞 H)) h𝔓)) := by
      let I := NumberFieldArithmetic.integralIdealsAwayHom H
        (smoothingModulusT F H D.T).support ⟨(Q.under (𝓞 H)).asIdeal, h𝔓⟩
      have hI : ((I : (FractionalIdeal (nonZeroDivisors (𝓞 H)) H)ˣ) :
          FractionalIdeal (nonZeroDivisors (𝓞 H)) H) =
          ((Q.under (𝓞 H)).asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 H)) H) :=
        NumberFieldArithmetic.coe_integralIdealsAwayHom _ _
      have hq := rayClassQuotient_ofAdicCompletion_of_isUniformizer hπ I hI
      rw [← idealClass_apply] at hq
      change Multiplicative.ofAdd (α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
        (rayClassSRep F H Sram D.T).asModuleEquiv.symm
          (Additive.ofMul (QuotientGroup.mk
            (rayClassQuotient (smoothingModulusT F H D.T)
              (IdeleClassGroup.ofAdicCompletion (𝓞 H) H (Q.under (𝓞 H)) π)))))) = _
      rw [hq]; rfl
    rw [hf_val, hg_val, hκ_frob τ (Q.under (𝓞 H)) h𝔓 h𝔓_not_Sram Q.asIdeal inferInstance hτ_frob]
  have hc := congrArg Multiplicative.toAdd (DFunLike.congr_fun hfg c)
  have hfc : Multiplicative.toAdd (f c) = κ (AlgEquiv.restrictScalars F σ) := by
    change Multiplicative.toAdd (κAb (Additive.toMul (globalArtinMap H L ι c))) = _
    rw [← hσ]
    rfl
  exact hfc.symm.trans hc

end GlobalFrobComparison

end Lib.BrumerStark.RitterWeiss
