module

public import Lib.BrumerStark.Ribet.KappaField
public import Lib.BrumerStark.Ribet.LocalCoboundary
public import Lib.ClassField.Places.ProfiniteGalois
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import Lib.BrumerStark.Ribet.Unramified
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Vertical Maps `α` and `γ` for Ritter–Weiss Extension Class (DK §9.4: Cor. 9.6, Prop. 9.7)

Constructs the solid vertical arrows `α` (DK Cor. 9.6, `dk.txt L3892–3949`) and `γ` (DK Prop. 9.7,
`dk.txt L3956–3986`) in diagram (125) over `ℤ_ℓ[G]⁻`, whose `R_Ψ`-linear extensions along
`minusToRΨSharp` (`TwistMod.extendLinear`) surject onto `B⁰` and `B¹` respectively.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.Ribet

section Helpers
open scoped Pointwise
section GroupRingHelpers
variable {F H R M : Type} [Field F] [Field H] [Algebra F H] [IsAbelianGalois F H] [CommRing R] [Algebra (MonoidAlgebra ℤ (H ≃ₐ[F] H)) R] [AddCommGroup M] [Module R M]
private lemma groupRingSMul_one (x : M) : groupRingSMul R (1 : H ≃ₐ[F] H) x = x := by simp [groupRingSMul, ← MonoidAlgebra.one_def]
private lemma groupRingSMul_mul (g₁ g₂ : H ≃ₐ[F] H) (x : M) : groupRingSMul R (g₁ * g₂) x = groupRingSMul R g₁ (groupRingSMul R g₂ x) := by
  unfold groupRingSMul; rw [show MonoidAlgebra.single (g₁ * g₂) (1 : ℤ) = MonoidAlgebra.single g₁ 1 * MonoidAlgebra.single g₂ 1 by simp, map_mul, mul_smul]
private lemma groupRingSMul_add (g : H ≃ₐ[F] H) (x y : M) : groupRingSMul R g (x + y) = groupRingSMul R g x + groupRingSMul R g y := smul_add _ _ _
private lemma groupRingSMul_zero (g : H ≃ₐ[F] H) : groupRingSMul R g (0 : M) = 0 := smul_zero _
end GroupRingHelpers

section MinusHelpers
variable {ℓ : ℕ} [Fact ℓ.Prime] {F H M N : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H] [AddCommGroup M] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) M] [AddCommGroup N] [Module (ellMinusGroupRing F H ℓ) N]
private lemma groupRingSMul_cmConjAut (x : N) : groupRingSMul (ellMinusGroupRing F H ℓ) (cmConjAut F H) x = -x := by
  unfold groupRingSMul; have h0 : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) (MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = -1 := by
    rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (MonoidAlgebra ℤ_[ℓ] (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)]
    simp only [MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single, map_one, Ideal.Quotient.algebraMap_eq]
    rw [eq_neg_iff_add_eq_zero, add_comm, ← map_one (Ideal.Quotient.mk _), MonoidAlgebra.one_def, ← map_add, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  rw [h0, neg_one_smul]
private def liftMinusLinear (f : M →+ N) (hf : ∀ (g : H ≃ₐ[F] H) (m : M), f (MonoidAlgebra.single g (1 : ℤ) • m) = groupRingSMul (ellMinusGroupRing F H ℓ) g (f m)) :
    ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] M →ₗ[ellMinusGroupRing F H ℓ] N :=
  letI : Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N := Module.compHom N (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ))
  letI : IsScalarTower (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let fLin : M →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] N :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun a m ↦ by
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp [add_smul, ha, hb]
        | single g z =>
          rw [show MonoidAlgebra.single g z = z • MonoidAlgebra.single g (1 : ℤ) by simp [MonoidAlgebra.smul_single], smul_assoc, map_zsmul f, hf g m]
          unfold groupRingSMul; change z • (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) (MonoidAlgebra.single g (1 : ℤ)) • f m) =
            algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) (z • MonoidAlgebra.single g (1 : ℤ)) • f m; rw [map_zsmul, smul_assoc] }
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r ↦
        { toFun := fun m ↦ r • fLin m, map_add' := fun _ _ ↦ by rw [map_add, smul_add]
          map_smul' := fun a m ↦ by rw [map_smul]; change r • (algebraMap _ (ellMinusGroupRing F H ℓ) a • fLin m) = algebraMap _ (ellMinusGroupRing F H ℓ) a • (r • fLin m); rw [smul_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_smul _ _ _, map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ mul_smul _ _ _ }
@[simp] private lemma liftMinusLinear_tmul (f : M →+ N) (hf : ∀ g m, f (MonoidAlgebra.single g (1 : ℤ) • m) = groupRingSMul (ellMinusGroupRing F H ℓ) g (f m))
    (r : ellMinusGroupRing F H ℓ) (m : M) : liftMinusLinear f hf (r ⊗ₜ m) = r • f m := rfl
end MinusHelpers

private lemma actPlace_asIdeal {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (σ : K ≃ₐ[F] K) (w : HeightOneSpectrum (𝓞 K)) :
    (actPlace σ w).asIdeal = σ • w.asIdeal := by rw [asIdeal_actPlace]; rfl
private lemma isPlaceOver_smul_actPlace {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [Normal F K] [Algebra F New.Ω] [Algebra K New.Ω]
    [IsScalarTower F K New.Ω] {A : New.ClosurePlace} {u : HeightOneSpectrum (𝓞 K)} (hA : New.IsPlaceOver A u) (g : Gal(New.Ω/F)) :
    New.IsPlaceOver (g • A) (actPlace (AlgEquiv.restrictNormalHom K g) u) := by
  intro x; let e := RingOfIntegers.mapRingEquiv (AlgEquiv.restrictNormalHom K g).toRingEquiv
  have h1 : (g • A).valuation (algebraMap K New.Ω x) < 1 ↔ A.valuation (g⁻¹ • algebraMap K New.Ω x) < 1 := by
    simpa [smul_inv_smul] using New.smul_apply_smul_lt_one_iff (Γ := Gal(New.Ω/F)) (A := A) g (x := g⁻¹ • algebraMap K New.Ω x)
  have h2 : g⁻¹ • algebraMap K New.Ω x = algebraMap K New.Ω (e.symm x) := by
    change g⁻¹ (algebraMap K New.Ω (x : K)) = algebraMap K New.Ω ((((AlgEquiv.restrictNormalHom K g)⁻¹ : K ≃ₐ[F] K)) (x : K))
    rw [← map_inv (AlgEquiv.restrictNormalHom (F := F) (K₁ := New.Ω) K)]; exact (AlgEquiv.restrictNormal_commutes g⁻¹ K (x : K)).symm
  rw [h1, h2, hA, asIdeal_actPlace, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ by rwa [e.symm_apply_eq.mpr hyx.symm]⟩
private lemma restrictNormalHom_H_of_L {F H L : Type} [Field F] [Field H] [Field L] [Algebra F H] [Normal F H] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [Normal F L] [Algebra F New.Ω] [Algebra H New.Ω] [Algebra L New.Ω] [IsScalarTower F H New.Ω] [IsScalarTower F L New.Ω] [IsScalarTower H L New.Ω] (g : Gal(New.Ω/F)) :
    AlgEquiv.restrictNormalHom H (AlgEquiv.restrictNormalHom L g) = AlgEquiv.restrictNormalHom H g := by
  ext y; apply (algebraMap H New.Ω).injective; change algebraMap H New.Ω (((AlgEquiv.restrictNormalHom L g).restrictNormal H) y) = algebraMap H New.Ω ((g.restrictNormal H) y)
  rw [IsScalarTower.algebraMap_apply H L New.Ω, AlgEquiv.restrictNormal_commutes, show (AlgEquiv.restrictNormalHom L g) = g.restrictNormal L from rfl,
    AlgEquiv.restrictNormal_commutes, ← IsScalarTower.algebraMap_apply H L New.Ω, AlgEquiv.restrictNormal_commutes]
private lemma mem_decompGroup_of_smul_eq {F : Type} [Field F] [Algebra F New.Ω] {A : New.ClosurePlace} {g : Gal(New.Ω/F)} (hg : g • A = A) :
    g ∈ New.decompGroup Gal(New.Ω/F) A := by
  rw [New.mem_decompGroup_iff]; intro x; have : ∀ y : New.Ω, g • y ∈ (g • A : New.ClosurePlace) ↔ y ∈ A := fun y ↦ by rw [← SetLike.mem_coe, ← SetLike.mem_coe]; exact Set.smul_mem_smul_set_iff
  simpa [hg] using this x
end Helpers

section SurjectionMaps

open scoped Pointwise

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  {E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m}
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
  {G : OrdinaryHilbertGaloisRepDatum E}

/-- **Dasgupta–Kakde Corollary 9.6** (`dk.txt L3892–3949`): there exists an `ℤ_ℓ[G]⁻`-linear map
`α : (Cl_Σ^T(H))_ℓ⁻ → B⁰(ψ⁻¹)` agreeing with `kappaOnField` on arithmetic Frobenii over primes
prime to `T` and outside `Sram`, whose `R_Ψ`-linear extension along `minusToRΨSharp` is surjective
onto `B⁰`. -/
theorem exists_alpha
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    let L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
    letI : Algebra (ellMinusGroupRing F H ℓ)
        (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) :=
      (minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ).toAlgebra
    ∃ α : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayClassSModule F H Sram D.T
        →ₗ[ellMinusGroupRing F H ℓ] B0Twist W hSram hG'_index hχ_odd,
      Function.Surjective (TwistMod.extendLinear α) ∧
      ∀ (τ : L ≃ₐ[H] L) (𝔓 : HeightOneSpectrum (𝓞 H))
        (h𝔓 : 𝔓.asIdeal ∈ integralIdealsPrimeTo (smoothingModulusT F H D.T)),
        𝔓 ∉ primesOverFinset F H Sram →
        ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver 𝔓.asIdeal],
          Algebra.IsUnramifiedAt (𝓞 H) Q →
          (∀ x : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv x -
            x ^ Ideal.absNorm 𝔓.asIdeal ∈ Q) →
          kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
              (AlgEquiv.restrictScalars F τ) =
            α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ
              rayClassSModuleClass F H Sram D.T 𝔓 h𝔓) := by
  classical
  let L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  let : Algebra (ellMinusGroupRing F H ℓ) RΨ := (minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ).toAlgebra
  have : IsGalois F L := isGalois_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have : IsAbelianGalois H L := isAbelianGalois_H_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  let 𝔪 := smoothingModulusT F H D.T
  let hadm := isAdmissibleModulus_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have hres1 (τ : L ≃ₐ[H] L) : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ) = 1 := by
    ext y; apply (algebraMap H L).injective
    change algebraMap H L ((AlgEquiv.restrictScalars F τ).restrictNormal H y) = algebraMap H L y
    exact (AlgEquiv.restrictNormal_commutes (F := F) (K₁ := L) (AlgEquiv.restrictScalars F τ) H y).trans (τ.commutes y)
  let kappaH : Additive (L ≃ₐ[H] L) →+ B0Twist W hSram hG'_index hχ_odd :=
    { toFun := fun τ ↦ kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (AlgEquiv.restrictScalars F (Additive.toMul τ))
      map_zero' := by
        change kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (AlgEquiv.restrictScalars F (1 : L ≃ₐ[H] L)) = 0
        rw [show (AlgEquiv.restrictScalars F (1 : L ≃ₐ[H] L)) = 1 from AlgEquiv.ext fun _ ↦ rfl,
          ← map_one (AlgEquiv.restrictNormalHom (F := F) (K₁ := New.Ω) L), kappaOnField_restrictNormal, kappa_one]
      map_add' := fun τ₁ τ₂ ↦ by
        change kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
          (AlgEquiv.restrictScalars F (Additive.toMul τ₁ * Additive.toMul τ₂)) = _
        rw [show AlgEquiv.restrictScalars F (Additive.toMul τ₁ * Additive.toMul τ₂) =
            AlgEquiv.restrictScalars F (Additive.toMul τ₁) * AlgEquiv.restrictScalars F (Additive.toMul τ₂) from
            AlgEquiv.ext fun _ ↦ rfl, kappaOnField_mul, hres1, groupRingSMul_one] }
  let artinS : RayClassGroupS F H Sram D.T →* (L ≃ₐ[H] L) := QuotientGroup.lift (rayClassSubgroupS F H Sram D.T)
    (rayClassArtinMap 𝔪 hadm) (rayClassArtinMap_kills_Sram hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)
  let α0 : rayClassSModule F H Sram D.T →+ B0Twist W hSram hG'_index hχ_odd :=
    kappaH.comp ((artinS.toAdditive).comp (rayClassSRep F H Sram D.T).asModuleEquiv.toAddMonoidHom)
  let conjBy (σ : L ≃ₐ[F] L) : (L ≃ₐ[H] L) →* (L ≃ₐ[H] L) :=
    { toFun := fun τ ↦
        { toRingEquiv := (σ.symm.toRingEquiv.trans τ.toRingEquiv).trans σ.toRingEquiv
          commutes' := fun y ↦ by
            have h1 : σ.symm (algebraMap H L y) = algebraMap H L (σ⁻¹.restrictNormal H y) := (AlgEquiv.restrictNormal_commutes σ⁻¹ H y).symm
            change σ (τ (σ.symm (algebraMap H L y))) = algebraMap H L y; rw [h1, τ.commutes, ← AlgEquiv.restrictNormal_commutes σ H]; congr 1
            exact DFunLike.congr_fun (by rw [← map_mul, mul_inv_cancel, map_one] : AlgEquiv.restrictNormalHom H σ * AlgEquiv.restrictNormalHom H σ⁻¹ = 1) y }
      map_one' := AlgEquiv.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ by simp }
  have hconj_artin (g : H ≃ₐ[F] H) (σ : L ≃ₐ[F] L) (hσ : AlgEquiv.restrictNormalHom H σ = g) (c : RayClassGroup 𝔪) :
      rayClassArtinMap 𝔪 hadm (rayClassAutT D.T g c) = conjBy σ (rayClassArtinMap 𝔪 hadm c) := by
    have hcomp : ((conjBy σ⁻¹).comp ((rayClassArtinMap 𝔪 hadm).comp (rayClassAutT D.T g))).comp (rayClassMk 𝔪) = (rayClassArtinMap 𝔪 hadm).comp (rayClassMk 𝔪) := by
      rw [rayClassArtinMap_comp_rayClassMk]; refine TauCeti.NumberFieldArithmetic.artinHomAway_eq_of_apply_prime _ 𝔪.support hadm.isUnramifiedAway _ fun I v hv hI Q _ _ τ₀ hτ₀ ↦ ?_
      have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo 𝔪 := Modulus.mem_integralIdealsPrimeTo.mpr
        (Modulus.isCoprimeTo_iff.mpr ⟨v.ne_bot, fun w hw hdvd ↦ hv (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hdvd)) ▸ hw)⟩)
      have hmk : rayClassMk 𝔪 I = idealClass 𝔪 ⟨v.asIdeal, hv_mem⟩ := by
        rw [idealClass_apply]; congr 1; exact Subtype.ext (Units.ext (hI.trans (TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom 𝔪.support ⟨v.asIdeal, hv_mem⟩).symm))
      simp only [MonoidHom.comp_apply, hmk]; have hgv_eq : (mapIntegralIdealsPrimeToT D.T g ⟨v.asIdeal, hv_mem⟩ : Ideal (𝓞 H)) = g • v.asIdeal := rfl
      have : (σ • Q).IsPrime := Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv (L ≃ₐ[F] L) (𝓞 L) σ)
      have hσQ_over : (σ • Q).LiesOver (g • v.asIdeal) := ⟨by have hu := NumberField.restrictNormal_smul_under (M := H) σ Q; rw [show σ.restrictNormal H = g from hσ, ← Ideal.LiesOver.over (P := Q) (p := v.asIdeal)] at hu; exact hu⟩
      have : (σ • Q).LiesOver (mapIntegralIdealsPrimeToT D.T g ⟨v.asIdeal, hv_mem⟩ : Ideal (𝓞 H)) := hgv_eq ▸ hσQ_over
      have : Algebra.IsUnramifiedAt (𝓞 H) (σ • Q) := hadm.isUnramifiedAt_of_integralIdealsPrimeTo (mapIntegralIdealsPrimeToT D.T g ⟨v.asIdeal, hv_mem⟩) (σ • Q)
      have hfrob2 : IsArithFrobAt (𝓞 H) (conjBy σ τ₀) (σ • Q) := fun x ↦ by
        have hcard : Nat.card (𝓞 H ⧸ (σ • Q).under (𝓞 H)) = Nat.card (𝓞 H ⧸ Q.under (𝓞 H)) := by
          rw [← Ideal.LiesOver.over (P := σ • Q) (p := g • v.asIdeal), ← Ideal.LiesOver.over (P := Q) (p := v.asIdeal)]
          exact Nat.card_congr (Ideal.quotientEquiv v.asIdeal (g • v.asIdeal) (RingOfIntegers.mapRingEquiv g.toRingEquiv) rfl).symm.toEquiv
        have hsub : (conjBy σ τ₀) • x - x ^ Nat.card (𝓞 H ⧸ Q.under (𝓞 H)) = σ • (τ₀ • (σ⁻¹ • x) - (σ⁻¹ • x) ^ Nat.card (𝓞 H ⧸ Q.under (𝓞 H))) := by rw [smul_sub, smul_pow', smul_inv_smul]; congr 1
        rw [hcard]; change (conjBy σ τ₀) • x - x ^ Nat.card (𝓞 H ⧸ Q.under (𝓞 H)) ∈ σ • Q; rw [hsub]; exact Ideal.mem_map_of_mem (MulSemiringAction.toRingEquiv (L ≃ₐ[F] L) (𝓞 L) σ).toRingHom (hτ₀ (σ⁻¹ • x))
      rw [rayClassAutT_idealClass, NumberField.isArithFrobAt_eq_of_isUnramifiedAt (isArithFrobAt_rayClassArtinMap_idealClass hadm _ (σ • Q)) hfrob2]; ext x; simp [conjBy, show σ⁻¹.symm = σ from rfl]
    have hcomp2 : (conjBy σ⁻¹).comp ((rayClassArtinMap 𝔪 hadm).comp (rayClassAutT D.T g)) = rayClassArtinMap 𝔪 hadm := MonoidHom.ext fun x ↦ by obtain ⟨I, rfl⟩ := rayClassMk_surjective 𝔪 x; exact DFunLike.congr_fun hcomp I
    ext x; have hcx := congrArg (fun f : L ≃ₐ[H] L ↦ σ (f (σ.symm x))) (DFunLike.congr_fun hcomp2 c); simpa [conjBy, show σ⁻¹.symm = σ from rfl] using hcx
  have hα0_equiv : ∀ (g : H ≃ₐ[F] H) (x : rayClassSModule F H Sram D.T), α0 (MonoidAlgebra.single g (1 : ℤ) • x) = groupRingSMul (ellMinusGroupRing F H ℓ) g (α0 x) := fun g x ↦ by
    obtain ⟨σ, hσ⟩ := (AlgEquiv.restrictNormalHom_surjective L : Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := L) H)) g
    have hsm : (rayClassSRep F H Sram D.T).asModuleEquiv (MonoidAlgebra.single g (1 : ℤ) • x) = Additive.ofMul (rayClassAutS F H Sram D.T g (Additive.toMul ((rayClassSRep F H Sram D.T).asModuleEquiv x))) := by simp [rayClassSRep]; rfl
    obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective (Additive.toMul ((rayClassSRep F H Sram D.T).asModuleEquiv x))
    have hLHS : α0 (MonoidAlgebra.single g (1 : ℤ) • x) = kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (σ * AlgEquiv.restrictScalars F (rayClassArtinMap 𝔪 hadm c) * σ⁻¹) := by
      change kappaH (Additive.ofMul (artinS (Additive.toMul ((rayClassSRep F H Sram D.T).asModuleEquiv (MonoidAlgebra.single g (1 : ℤ) • x))))) = _; rw [hsm, ← hc]
      change kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (AlgEquiv.restrictScalars F (artinS (QuotientGroup.mk (rayClassAutT D.T g c)))) = _
      dsimp only [artinS]; rw [QuotientGroup.lift_mk, hconj_artin g σ hσ c]; congr 1
    have h0 : kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram σ + groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ) (kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram σ⁻¹) = 0 := by
      have hmul := kappaOnField_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram σ σ⁻¹; rw [mul_inv_cancel, ← map_one (AlgEquiv.restrictNormalHom (F := F) (K₁ := New.Ω) L), kappaOnField_restrictNormal, kappa_one] at hmul; exact hmul.symm
    rw [hLHS, mul_assoc, kappaOnField_mul, hσ, kappaOnField_mul, hres1, groupRingSMul_one, groupRingSMul_add, add_left_comm, ← hσ, h0, add_zero]
    dsimp only [α0, AddMonoidHom.comp_apply, MonoidHom.coe_toAdditive]; rw [show (rayClassSRep F H Sram D.T).asModuleEquiv.toAddMonoidHom x = Additive.ofMul (QuotientGroup.mk c) from Additive.toMul.injective (hc.symm)]; rfl
  let α := liftMinusLinear α0 hα0_equiv; refine ⟨α, ?_, ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_kappa_eq_top W hSram hG'_index hχ_odd, Submodule.span_le]; rintro _ ⟨σ, rfl⟩
    let h : Gal(New.Ω/F) := (W.τ * σ)⁻¹ * (σ * W.τ); have hhH : AlgEquiv.restrictNormalHom H h = 1 := by simp only [h, map_mul, map_inv]; rw [mul_comm (AlgEquiv.restrictNormalHom H σ), inv_mul_cancel]
    let τH : L ≃ₐ[H] L := { toRingEquiv := (AlgEquiv.restrictNormalHom L h).toRingEquiv, commutes' := fun y ↦ (algebraMap L New.Ω).injective (by
      change algebraMap L New.Ω ((h.restrictNormal L) (algebraMap H L y)) = algebraMap L New.Ω (algebraMap H L y)
      rw [AlgEquiv.restrictNormal_commutes, ← IsScalarTower.algebraMap_apply H L New.Ω, ← AlgEquiv.restrictNormal_commutes h H y, show h.restrictNormal H = AlgEquiv.restrictNormalHom H h from rfl, hhH]; rfl) }
    have hτH : AlgEquiv.restrictScalars F τH = AlgEquiv.restrictNormalHom L h := AlgEquiv.ext fun _ ↦ rfl; obtain ⟨c, hc⟩ := rayClassArtinMap_surjective (K := H) (L := L) hadm τH
    let m0 : rayClassSModule F H Sram D.T := (rayClassSRep F H Sram D.T).asModuleEquiv.symm (Additive.ofMul (QuotientGroup.mk c))
    have hαm0 : α ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ m0) = kappa W hSram hG'_index hχ_odd h := by
      rw [liftMinusLinear_tmul, one_smul]; change kappaH (Additive.ofMul (artinS (Additive.toMul ((rayClassSRep F H Sram D.T).asModuleEquiv ((rayClassSRep F H Sram D.T).asModuleEquiv.symm (Additive.ofMul (QuotientGroup.mk c))))))) = _
      rw [show (rayClassSRep F H Sram D.T).asModuleEquiv ((rayClassSRep F H Sram D.T).asModuleEquiv.symm (Additive.ofMul (QuotientGroup.mk c))) = Additive.ofMul (QuotientGroup.mk c) by simp; rfl]
      change kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (AlgEquiv.restrictScalars F (artinS (QuotientGroup.mk c))) = _; dsimp only [artinS]; rw [QuotientGroup.lift_mk, hc, hτH]; exact kappaOnField_restrictNormal hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram h
    have hrange_h : (kappa W hSram hG'_index hχ_odd h).val ∈ LinearMap.range (TwistMod.extendLinear α) := ⟨(1 : RΨ) ⊗ₜ ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ m0), by rw [TwistMod.extendLinear_tmul, one_smul, hαm0]⟩
    have hrel : kappa W hSram hG'_index hχ_odd σ + kappa W hSram hG'_index hχ_odd σ = - groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ) (kappa W hSram hG'_index hχ_odd h) := by
      have hlhs := kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (W.τ * σ) h; have hlhs2 := kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram W.τ σ; have hrhs := kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram σ W.τ
      rw [show W.τ * σ * h = σ * W.τ by dsimp [h]; group, hrhs, kappa_tau_eq_zero, groupRingSMul_zero, add_zero] at hlhs
      rw [hlhs2, kappa_tau_eq_zero, zero_add, W.τ_restrict_H, groupRingSMul_cmConjAut, map_mul, W.τ_restrict_H, groupRingSMul_mul, groupRingSMul_cmConjAut] at hlhs; nth_rw 2 [hlhs]; abel
    have hval := congrArg TwistMod.val hrel; rw [TwistMod.val_add, ← two_smul RΨ] at hval; have hu2 := isUnit_two_of_padicIntAlgebra D.hℓ_odd RΨ
    have hcalc : (kappa W hSram hG'_index hχ_odd σ).val = (-(hu2.unit⁻¹ : RΨˣ) : RΨ) • (minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ)))) • (kappa W hSram hG'_index hχ_odd h).val := by
      calc (kappa W hSram hG'_index hχ_odd σ).val = ((hu2.unit⁻¹ : RΨˣ) * (2 : RΨ)) • (kappa W hSram hG'_index hχ_odd σ).val := by rw [hu2.val_inv_mul, one_smul]
        _ = (hu2.unit⁻¹ : RΨˣ) • ((2 : RΨ) • (kappa W hSram hG'_index hχ_odd σ).val) := mul_smul _ _ _
        _ = _ := by rw [hval, TwistMod.val_neg, smul_neg, neg_smul]; rfl
    dsimp only; rw [hcalc]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hrange_h)
  · intro τ 𝔓 h𝔓 _ Q _ _ _ hτ_frob; have hfrob : IsArithFrobAt (𝓞 H) τ Q := fun x ↦ by
      rw [← Ideal.LiesOver.over (P := Q) (p := 𝔓.asIdeal), ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, show MulSemiringAction.toAlgHom (𝓞 H) (𝓞 L) τ x = RingOfIntegers.mapRingEquiv τ.toRingEquiv x from NumberField.RingOfIntegers.ext rfl]; exact hτ_frob x
    rw [NumberField.isArithFrobAt_eq_of_isUnramifiedAt hfrob (isArithFrobAt_rayClassArtinMap_idealClass hadm ⟨𝔓.asIdeal, h𝔓⟩ Q)]
    dsimp only [α, α0, AddMonoidHom.comp_apply, MonoidHom.coe_toAdditive, rayClassSModuleClass]; rw [liftMinusLinear_tmul, one_smul]
    change _ = kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (AlgEquiv.restrictScalars F ((rayClassArtinMap 𝔪 hadm) ((idealClass 𝔪) ⟨𝔓.asIdeal, h𝔓⟩))); rfl

/-- **Dasgupta–Kakde Proposition 9.7** (`dk.txt L3956–3986`): there exists an `ℤ_ℓ[G]⁻`-linear map
`γ : (X_{H,Σ})_ℓ⁻ → B¹(ψ⁻¹)` whose `R_Ψ`-linear extension along `minusToRΨSharp` is surjective onto
`B¹` and which satisfies the local coboundary condition of `RitterWeissDatum.extensionClass` at
every finite place `w` of `H` above `Sram` and every prime `Q` of `L` above `w` (DK eq. (123)). -/
theorem exists_gamma
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    let L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
    letI : Algebra (ellMinusGroupRing F H ℓ)
        (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) :=
      (minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ).toAlgebra
    ∃ γ : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        degreeZeroPlacesModule F H Finset.univ Sram
        →ₗ[ellMinusGroupRing F H ℓ] B1Twist W hSram hG'_index hχ_odd,
      Function.Surjective (TwistMod.extendLinear γ) ∧
      ∀ (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H)
          (Sram : Set (HeightOneSpectrum (𝓞 F)))))
        (xw : degreeZeroPlacesModule F H Finset.univ Sram),
        IsPlaceDiff F H Finset.univ Sram (cmConjAut F H) w xw →
        ∀ xbar : ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
            degreeZeroPlacesModule F H Finset.univ Sram,
          (2 : ellMinusGroupRing F H ℓ) • xbar = (1 : ellMinusGroupRing F H ℓ) ⊗ₜ xw →
          ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver w.1.asIdeal],
            ∃ y : BpTwist W hSram hG'_index hχ_odd,
              πTwist W hSram hG'_index hχ_odd y = γ xbar ∧
              ∀ g : L ≃ₐ[F] L, IsInDecompGroup g Q →
                groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H g) y - y =
                  ιTwist W hSram hG'_index hχ_odd
                    (kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram g) := by
  classical
  let L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram; let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  let : Algebra (ellMinusGroupRing F H ℓ) RΨ := (minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ).toAlgebra; have : IsGalois F L := isGalois_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  let w₀ (v : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 H) := ((New.FinPlace.isPlaceOver_placeOver (K := F) v).exists_above (L := H)).choose
  have hw₀_over (v : HeightOneSpectrum (𝓞 F)) : New.IsPlaceOver (New.placeOver v) (w₀ v) := ((New.FinPlace.isPlaceOver_placeOver (K := F) v).exists_above (L := H)).choose_spec.1
  have hw₀_under (v : HeightOneSpectrum (𝓞 F)) : (w₀ v).under (𝓞 F) = v := HeightOneSpectrum.ext (Ideal.ext fun x ↦ by
    have h1 := hw₀_over v (algebraMap (𝓞 F) (𝓞 H) x); have h2 := New.FinPlace.isPlaceOver_placeOver (K := F) v x
    rw [show algebraMap H New.Ω ↑(algebraMap (𝓞 F) (𝓞 H) x) = algebraMap F New.Ω x from (IsScalarTower.algebraMap_apply F H New.Ω x).symm, h2] at h1; exact h1.symm)
  have hw₀_lies (v : HeightOneSpectrum (𝓞 F)) : (w₀ v).asIdeal.LiesOver v.asIdeal := ⟨(congrArg HeightOneSpectrum.asIdeal (hw₀_under v)).symm⟩
  have hstab_w₀ (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ Sram) (σ : H ≃ₐ[F] H) (hσ : σ • (w₀ v).asIdeal = (w₀ v).asIdeal) :
      groupRingSMul (ellMinusGroupRing F H ℓ) σ (πTwist W hSram hG'_index hχ_odd (ySram W hSram hG'_index hχ_odd v hv)) = πTwist W hSram hG'_index hχ_odd (ySram W hSram hG'_index hχ_odd v hv) := by
    obtain ⟨g₀, hg₀⟩ := (AlgEquiv.restrictNormalHom_surjective New.Ω : Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := New.Ω) H)) σ
    have hA' : New.IsPlaceOver (g₀ • New.placeOver v) (w₀ v) := by
      have hp := isPlaceOver_smul_actPlace (hw₀_over v) g₀; rwa [hg₀, show actPlace σ (w₀ v) = w₀ v from HeightOneSpectrum.ext (by rw [actPlace_asIdeal]; exact hσ)] at hp
    obtain ⟨k, hk⟩ := hA'.exists_smul Gal(New.Ω/H) (hw₀_over v); let g : Gal(New.Ω/F) := AlgEquiv.restrictScalars F k * g₀
    have hg_dec : g ∈ New.decompGroup Gal(New.Ω/F) (New.placeOver v) := mem_decompGroup_of_smul_eq ((mul_smul (AlgEquiv.restrictScalars F k) g₀ _).trans hk)
    have hgH : AlgEquiv.restrictNormalHom H g = σ := by
      rw [map_mul, hg₀, show AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F k) = 1 from AlgEquiv.ext fun y ↦ (algebraMap H New.Ω).injective
        ((AlgEquiv.restrictNormal_commutes (F := F) (K₁ := New.Ω) (AlgEquiv.restrictScalars F k) H y).trans (k.commutes y)), one_mul]
    have hcob := congrArg (πTwist W hSram hG'_index hχ_odd) (local_coboundary_Sram hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hv hg_dec)
    rw [hgH] at hcob; simp only [groupRingSMul] at hcob ⊢; rw [map_sub, map_smul, (exact_ιTwist_πTwist W hSram hG'_index hχ_odd _).mpr ⟨_, rfl⟩, sub_eq_zero] at hcob; exact hcob
  let placeTarget : PlacesAbove F H Finset.univ Sram → B1Twist W hSram hG'_index hχ_odd
    | Sum.inl _ => 0
    | Sum.inr w =>
      let v := w.1.under (𝓞 F); let hv : v ∈ Sram := (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) _ w.1).mp w.2
      let _ : (w₀ v).asIdeal.LiesOver v.asIdeal := hw₀_lies v; let _ : w.1.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
      groupRingSMul (ellMinusGroupRing F H ℓ) (Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal (w₀ v).asIdeal w.1.asIdeal (H ≃ₐ[F] H)).choose
        (πTwist W hSram hG'_index hχ_odd (ySram W hSram hG'_index hχ_odd v hv))
  have hplace_of_eq (w : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (Sram : Set _))) (v : HeightOneSpectrum (𝓞 F))
      (hv : v ∈ Sram) (hvw : w.1.under (𝓞 F) = v) (h : H ≃ₐ[F] H) (hh : h • (w₀ v).asIdeal = w.1.asIdeal) :
      placeTarget (Sum.inr w) = groupRingSMul (ellMinusGroupRing F H ℓ) h (πTwist W hSram hG'_index hχ_odd (ySram W hSram hG'_index hχ_odd v hv)) := by
    subst hvw; let _ : (w₀ (w.1.under (𝓞 F))).asIdeal.LiesOver (w.1.under (𝓞 F)).asIdeal := hw₀_lies _; let _ : w.1.asIdeal.LiesOver (w.1.under (𝓞 F)).asIdeal := ⟨rfl⟩
    let h' := (Ideal.exists_smul_eq_of_isGaloisGroup (w.1.under (𝓞 F)).asIdeal (w₀ (w.1.under (𝓞 F))).asIdeal w.1.asIdeal (H ≃ₐ[F] H)).choose
    have hh' : h' • (w₀ (w.1.under (𝓞 F))).asIdeal = w.1.asIdeal := (Ideal.exists_smul_eq_of_isGaloisGroup (w.1.under (𝓞 F)).asIdeal (w₀ (w.1.under (𝓞 F))).asIdeal w.1.asIdeal (H ≃ₐ[F] H)).choose_spec
    have hstab : (h⁻¹ * h') • (w₀ (w.1.under (𝓞 F))).asIdeal = (w₀ (w.1.under (𝓞 F))).asIdeal := by rw [mul_smul, hh', ← hh, inv_smul_smul]
    calc placeTarget (Sum.inr w) = groupRingSMul (ellMinusGroupRing F H ℓ) (h * (h⁻¹ * h')) _ := by rw [mul_inv_cancel_left]
      _ = groupRingSMul (ellMinusGroupRing F H ℓ) h (groupRingSMul (ellMinusGroupRing F H ℓ) (h⁻¹ * h') _) := groupRingSMul_mul _ _ _
      _ = _ := by rw [hstab_w₀ (w.1.under (𝓞 F)) hv (h⁻¹ * h') hstab]
  have hplace_smul (g : H ≃ₐ[F] H) (p : PlacesAbove F H Finset.univ Sram) : placeTarget (g • p) = groupRingSMul (ellMinusGroupRing F H ℓ) g (placeTarget p) := by
    rcases p with w | w
    · change 0 = groupRingSMul (ellMinusGroupRing F H ℓ) g 0; rw [groupRingSMul_zero]
    · change placeTarget (Sum.inr (g • w)) = _; have hv : w.1.under (𝓞 F) ∈ Sram := (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) _ w.1).mp w.2
      have hunder : (g • w).1.under (𝓞 F) = w.1.under (𝓞 F) := HeightOneSpectrum.ext (Ideal.ext fun x ↦ by
        let e := RingOfIntegers.mapRingEquiv g.toRingEquiv; have he : e (algebraMap (𝓞 F) (𝓞 H) x) = algebraMap (𝓞 F) (𝓞 H) x := NumberField.RingOfIntegers.ext (g.commutes x)
        change algebraMap (𝓞 F) (𝓞 H) x ∈ (g • w).1.asIdeal ↔ algebraMap (𝓞 F) (𝓞 H) x ∈ w.1.asIdeal
        rw [TauCeti.asIdeal_smul_primesAbove_ringOfIntegers, ← actPlace_asIdeal, asIdeal_actPlace, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [show y = algebraMap (𝓞 F) (𝓞 H) x from e.injective (hyx.trans he.symm)] at hy, fun hx ↦ ⟨algebraMap (𝓞 F) (𝓞 H) x, hx, he⟩⟩)
      let _ : (w₀ (w.1.under (𝓞 F))).asIdeal.LiesOver (w.1.under (𝓞 F)).asIdeal := hw₀_lies _; let _ : w.1.asIdeal.LiesOver (w.1.under (𝓞 F)).asIdeal := ⟨rfl⟩
      let h1 := (Ideal.exists_smul_eq_of_isGaloisGroup (w.1.under (𝓞 F)).asIdeal (w₀ (w.1.under (𝓞 F))).asIdeal w.1.asIdeal (H ≃ₐ[F] H)).choose
      have hh1 : h1 • (w₀ (w.1.under (𝓞 F))).asIdeal = w.1.asIdeal := (Ideal.exists_smul_eq_of_isGaloisGroup (w.1.under (𝓞 F)).asIdeal (w₀ (w.1.under (𝓞 F))).asIdeal w.1.asIdeal (H ≃ₐ[F] H)).choose_spec
      rw [hplace_of_eq (g • w) (w.1.under (𝓞 F)) hv hunder (g * h1) (by rw [mul_smul, hh1, TauCeti.asIdeal_smul_primesAbove_ringOfIntegers]), groupRingSMul_mul]
  let γ0 : degreeZeroPlacesModule F H Finset.univ Sram →+ B1Twist W hSram hG'_index hχ_odd :=
    ((MonoidAlgebra.basis (PlacesAbove F H Finset.univ Sram) ℤ).constr ℤ placeTarget).toAddMonoidHom.comp
      ((TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H) (PlacesAbove F H Finset.univ Sram)).toSubmodule.subtype.toAddMonoidHom.comp (Representation.asModuleEquiv _).toAddMonoidHom)
  have hγ0_equiv : ∀ (g : H ≃ₐ[F] H) (x : degreeZeroPlacesModule F H Finset.univ Sram), γ0 (MonoidAlgebra.single g (1 : ℤ) • x) = groupRingSMul (ellMinusGroupRing F H ℓ) g (γ0 x) := fun g x ↦ by
    have hsm : ((Representation.asModuleEquiv _ (MonoidAlgebra.single g (1 : ℤ) • x) : (TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H) (PlacesAbove F H Finset.univ Sram)).toSubmodule) :
        MonoidAlgebra ℤ (PlacesAbove F H Finset.univ Sram)) = Representation.ofMulAction ℤ (H ≃ₐ[F] H) (PlacesAbove F H Finset.univ Sram) g ((Representation.asModuleEquiv _ x : _)) := by simp; rfl
    change ((MonoidAlgebra.basis _ ℤ).constr ℤ placeTarget) ((Representation.asModuleEquiv _ (MonoidAlgebra.single g (1 : ℤ) • x) : _).1) =
      groupRingSMul (ellMinusGroupRing F H ℓ) g (((MonoidAlgebra.basis _ ℤ).constr ℤ placeTarget) ((Representation.asModuleEquiv _ x : _).1))
    rw [hsm]; induction ((Representation.asModuleEquiv _ x : _).1) using MonoidAlgebra.induction_linear with
    | zero => simp [groupRingSMul_zero]
    | add a b ha hb => simp [map_add, groupRingSMul_add, ha, hb]
    | single p r =>
      rw [Representation.ofMulAction_single, show MonoidAlgebra.single (g • p) r = r • MonoidAlgebra.basis _ ℤ (g • p) by simp [MonoidAlgebra.smul_single],
        show MonoidAlgebra.single p r = r • MonoidAlgebra.basis _ ℤ p by simp [MonoidAlgebra.smul_single], map_zsmul, map_zsmul, Module.Basis.constr_basis, Module.Basis.constr_basis,
        hplace_smul, show ∀ (z : ℤ) (y : B1Twist W hSram hG'_index hχ_odd), groupRingSMul (ellMinusGroupRing F H ℓ) g (z • y) = z • groupRingSMul (ellMinusGroupRing F H ℓ) g y from fun z y ↦ smul_comm _ _ _]
  let γ := liftMinusLinear γ0 hγ0_equiv
  have hbasis (p : PlacesAbove F H Finset.univ Sram) : ((MonoidAlgebra.basis (PlacesAbove F H Finset.univ Sram) ℤ).constr ℤ placeTarget) (MonoidAlgebra.single p (1 : ℤ)) = placeTarget p := by
    simpa [MonoidAlgebra.basis_apply] using Module.Basis.constr_basis (MonoidAlgebra.basis (PlacesAbove F H Finset.univ Sram) ℤ) ℤ placeTarget p
  refine ⟨γ, ?_, ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← span_A_over_C_B1_eq_top W hSram, Submodule.span_le]; rintro _ ⟨⟨v, hv⟩, rfl⟩
    let w' : ↥(HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 H) (Sram : Set _)) := ⟨w₀ v, (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) _ (w₀ v)).mpr (by rw [hw₀_under v]; exact hv)⟩
    let xw0 : degreeZeroPlacesModule F H Finset.univ Sram := (Representation.asModuleEquiv _).symm
      ⟨MonoidAlgebra.single (Sum.inr w') (1 : ℤ) - MonoidAlgebra.single (cmConjAut F H • Sum.inr w') (1 : ℤ), TauCeti.single_sub_single_mem_augmentationSubrepresentation _ _⟩
    have hγxw0 : γ ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ xw0) = πTwist W hSram hG'_index hχ_odd (ySram W hSram hG'_index hχ_odd v hv) + πTwist W hSram hG'_index hχ_odd (ySram W hSram hG'_index hχ_odd v hv) := by
      rw [liftMinusLinear_tmul, one_smul]; change ((MonoidAlgebra.basis _ ℤ).constr ℤ placeTarget) ((Representation.asModuleEquiv _ xw0 : _).1) = _
      rw [show (Representation.asModuleEquiv _ xw0 : _).1 = MonoidAlgebra.single (Sum.inr w' : PlacesAbove F H Finset.univ Sram) (1 : ℤ) - MonoidAlgebra.single (cmConjAut F H • (Sum.inr w' : PlacesAbove F H Finset.univ Sram)) (1 : ℤ) from
        congrArg Subtype.val ((TauCeti.augmentationSubrepresentation ℤ (H ≃ₐ[F] H) (PlacesAbove F H Finset.univ Sram)).toRepresentation.asModuleEquiv.apply_symm_apply _)]
      rw [map_sub, hbasis, hbasis, hplace_smul, groupRingSMul_cmConjAut, sub_neg_eq_add, hplace_of_eq w' v hv (hw₀_under v) 1 (one_smul _ _), groupRingSMul_one]
    have hu2 := isUnit_two_of_padicIntAlgebra D.hℓ_odd RΨ
    refine ⟨((hu2.unit⁻¹ : RΨˣ) : RΨ) ⊗ₜ ((1 : ellMinusGroupRing F H ℓ) ⊗ₜ xw0), ?_⟩
    rw [TwistMod.extendLinear_tmul, hγxw0, TwistMod.val_add, ← two_smul RΨ, ← mul_smul, hu2.val_inv_mul, one_smul]; rfl
  · intro w xw hxw xbar hxbar Q _ _
    have hγxbar : γ xbar = placeTarget (Sum.inr w) := by
      have h2 : (2 : ellMinusGroupRing F H ℓ) • γ xbar = (2 : ellMinusGroupRing F H ℓ) • placeTarget (Sum.inr w) := by
        rw [← map_smul, hxbar, liftMinusLinear_tmul, one_smul]
        have hcoe : ((Representation.asModuleEquiv _ xw : _).1) = MonoidAlgebra.single (Sum.inr w : PlacesAbove F H Finset.univ Sram) (1 : ℤ) - MonoidAlgebra.single (cmConjAut F H • (Sum.inr w : PlacesAbove F H Finset.univ Sram)) (1 : ℤ) := hxw
        change (MonoidAlgebra.basis _ ℤ).constr ℤ placeTarget ((Representation.asModuleEquiv _ xw : _).1) = _; rw [hcoe, map_sub, hbasis, hbasis, hplace_smul, groupRingSMul_cmConjAut, sub_neg_eq_add, two_smul]
      have hu2 := isUnit_two_of_padicIntAlgebra D.hℓ_odd (ellMinusGroupRing F H ℓ)
      calc γ xbar = (((hu2.unit⁻¹ : (ellMinusGroupRing F H ℓ)ˣ) : ellMinusGroupRing F H ℓ) * (2 : ellMinusGroupRing F H ℓ)) • γ xbar := by rw [hu2.val_inv_mul, one_smul]
        _ = _ := by rw [mul_smul, h2, ← mul_smul, hu2.val_inv_mul, one_smul]
    let v := w.1.under (𝓞 F); have hv : v ∈ Sram := (HeightOneSpectrum.mem_primesAbove_iff (𝓞 F) (𝓞 H) _ w.1).mp w.2
    let Q_fp : HeightOneSpectrum (𝓞 L) := ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.1.ne_bot Q⟩; let A := New.placeOver Q_fp; have hAQ : New.IsPlaceOver A Q_fp := New.FinPlace.isPlaceOver_placeOver Q_fp
    have hAw : New.IsPlaceOver A w.1 := fun x ↦ by
      have h := hAQ (algebraMap (𝓞 H) (𝓞 L) x); rw [show algebraMap L New.Ω ↑(algebraMap (𝓞 H) (𝓞 L) x) = algebraMap H New.Ω x from (IsScalarTower.algebraMap_apply H L New.Ω x).symm] at h
      exact h.trans (by change algebraMap (𝓞 H) (𝓞 L) x ∈ Q ↔ x ∈ w.1.asIdeal; rw [Ideal.LiesOver.over (P := Q) (p := w.1.asIdeal)]; rfl)
    have hAv : New.IsPlaceOver A v := fun x ↦ by
      have h := hAw (algebraMap (𝓞 F) (𝓞 H) x); rw [show algebraMap H New.Ω ↑(algebraMap (𝓞 F) (𝓞 H) x) = algebraMap F New.Ω x from (IsScalarTower.algebraMap_apply F H New.Ω x).symm] at h; exact h.trans Iff.rfl
    obtain ⟨h, hh⟩ := (New.FinPlace.isPlaceOver_placeOver (K := F) v).exists_smul Gal(New.Ω/F) hAv; let hH := AlgEquiv.restrictNormalHom H h
    have hhH_eq : hH • (w₀ v).asIdeal = w.1.asIdeal := by
      have h1 : New.IsPlaceOver A (actPlace hH (w₀ v)) := hh ▸ isPlaceOver_smul_actPlace (hw₀_over v) h; rw [← actPlace_asIdeal]; exact congrArg HeightOneSpectrum.asIdeal (h1.unique hAw)
    obtain ⟨hy_pi, hy_cob⟩ := local_coboundary_Sram_conj hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hv h
    refine ⟨groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H h) (ySram W hSram hG'_index hχ_odd v hv) - ιTwist W hSram hG'_index hχ_odd (kappa W hSram hG'_index hχ_odd h), ?_, ?_⟩
    · rw [hy_pi, hγxbar, hplace_of_eq w v hv rfl hH hhH_eq]
    · intro g hg; obtain ⟨g₀, hg₀⟩ := (AlgEquiv.restrictNormalHom_surjective New.Ω : Function.Surjective (AlgEquiv.restrictNormalHom (F := F) (K₁ := New.Ω) L)) g
      have hg0A : New.IsPlaceOver (g₀ • A) Q_fp := by
        have hp := isPlaceOver_smul_actPlace hAQ g₀; rwa [hg₀, show actPlace g Q_fp = Q_fp from HeightOneSpectrum.ext (by rw [asIdeal_actPlace]; exact hg)] at hp
      obtain ⟨k, hk⟩ := hg0A.exists_smul Gal(New.Ω/L) hAQ; let gtilde : Gal(New.Ω/F) := AlgEquiv.restrictScalars F k * g₀
      have hgt_dec : gtilde ∈ New.decompGroup Gal(New.Ω/F) (h • New.placeOver v) := mem_decompGroup_of_smul_eq ((mul_smul (AlgEquiv.restrictScalars F k) g₀ _).trans (hh ▸ hk))
      have hgtL : AlgEquiv.restrictNormalHom L gtilde = g := by
        rw [map_mul, hg₀, show AlgEquiv.restrictNormalHom L (AlgEquiv.restrictScalars F k) = 1 from AlgEquiv.ext fun y ↦ (algebraMap L New.Ω).injective
          ((AlgEquiv.restrictNormal_commutes (F := F) (K₁ := New.Ω) (AlgEquiv.restrictScalars F k) L y).trans (k.commutes y)), one_mul]
      have hgtH : AlgEquiv.restrictNormalHom H gtilde = AlgEquiv.restrictNormalHom H g := by rw [← restrictNormalHom_H_of_L (L := L) gtilde, hgtL]
      have hkap : kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram g = kappa W hSram hG'_index hχ_odd gtilde := by
        rw [← hgtL]; exact kappaOnField_restrictNormal hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram gtilde
      rw [← hgtH, hkap]; exact hy_cob gtilde hgt_dec

end SurjectionMaps

end Lib.BrumerStark.Ribet