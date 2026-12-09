module

public import Lib.BrumerStark.Ribet.CocycleB
public import Lib.ClassField.Places.ProfiniteGalois
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.FieldTheory.Galois.Abelian.Basic

/-!
# The Finite Galois Extension `L = kappaField` and Descended Cocycle `kappaOnField` (DK §9.4)

Constructs the finite Galois extension `L = New.fixedFieldOf kerKappaH` of `F` containing `H`
(DK `L'` in §9.4, `dk.txt L3915–3917`), its `Algebra H L` and `IsScalarTower` instances, and the
descended `1`-cocycle `kappaOnField : Gal(L/F) → B⁰(ψ⁻¹)` together with `IsGalois F L` and
`IsAbelianGalois H L`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark.Ribet

section KappaField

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

/-- The finite Galois extension `L = fixedFieldOf (kerKappaH W)` of `F` containing `H`
(DK `L'` in §9.4, `dk.txt L3915–3917`). -/
abbrev kappaField
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) : Type :=
  New.fixedFieldOf (kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)

instance instFactIsOpenKerKappaH
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    Fact (IsOpen (kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram : Set Gal(New.Ω/F))) :=
  ⟨isOpen_kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram⟩

/-- Canonical `H`-algebra structure on `kappaField` (since `kerKappaH` fixes `H` pointwise). -/
instance instAlgebraHKappaField
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    Algebra H (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) :=
  RingHom.toAlgebra
    { toFun := fun x ↦ ⟨algebraMap H New.Ω x, fun ⟨σ, hσ⟩ ↦ by
        change σ (algebraMap H New.Ω x) = algebraMap H New.Ω x
        rw [← AlgEquiv.restrictNormal_commutes σ H x]
        change algebraMap H New.Ω (AlgEquiv.restrictNormalHom H σ x) = algebraMap H New.Ω x
        rw [hσ.1]; rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }

instance instIsScalarTowerKappaField
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    IsScalarTower F H (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) :=
  IsScalarTower.of_algebraMap_eq fun x ↦
    Subtype.ext (IsScalarTower.algebraMap_apply F H New.Ω x)

instance instIsScalarTowerKappaFieldOmega
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    IsScalarTower H (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) New.Ω :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- `kappaField / F` is a finite Galois extension (since `kerKappaH` is open and normal). -/
theorem isGalois_kappaField
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    IsGalois F (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) := by
  let U := kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have hU_normal : U.Normal := normal_kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  exact
    { to_normal := IntermediateField.normal_iff_forall_map_le'.mpr
        ((New.toAlgAut_surjective Gal(New.Ω/F)).forall.mpr fun g ↦
          Set.image_subset_iff.mpr fun y hy ⟨u, hu⟩ ↦ by
            change u (g y) = g y
            have h := hy ⟨g⁻¹ * u * g, hU_normal.conj_mem' u hu g⟩
            change g⁻¹ (u (g y)) = y at h
            have h' : g (g.symm (u (g y))) = g y := congrArg g h
            rwa [g.apply_symm_apply] at h') }

private theorem kappa_mul_kerKappaH
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {σ k : Gal(New.Ω/F)} (hk : k ∈ kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) :
    kappa W hSram hG'_index hχ_odd (σ * k) = kappa W hSram hG'_index hχ_odd σ := by
  rw [kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram σ k, hk.2]
  have hz : groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ)
      (0 : B0Twist W hSram hG'_index hχ_odd) = 0 := smul_zero _
  rw [hz, add_zero]

private theorem kappa_eq_of_eqOn_kappaField
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {σ τ : Gal(New.Ω/F)}
    (h : ∀ x : kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram,
      σ (x : New.Ω) = τ (x : New.Ω)) :
    kappa W hSram hG'_index hχ_odd σ = kappa W hSram hG'_index hχ_odd τ := by
  have hk : σ⁻¹ * τ ∈ kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram := by
    rw [← New.fixingSubgroup_fixedFieldOf (Γ := Gal(New.Ω/F)) (K := F)
      (kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)]
    refine (mem_fixingSubgroup_iff Gal(New.Ω/F)).mpr fun x hx ↦ ?_
    change σ⁻¹ (τ x) = x
    have hxy : σ x = τ x := h ⟨x, hx⟩
    rw [← hxy]
    exact σ.symm_apply_apply x
  rw [← mul_inv_cancel_left σ τ]
  exact (kappa_mul_kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hk).symm

private theorem restrictNormalHom_liftNormal_eq
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (σ : kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram ≃ₐ[F]
      kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) :
    AlgEquiv.restrictNormalHom H (σ.liftNormal New.Ω) = AlgEquiv.restrictNormalHom H σ := by
  ext x
  apply (algebraMap H New.Ω).injective
  have h1 : algebraMap H New.Ω (AlgEquiv.restrictNormalHom H (σ.liftNormal New.Ω) x) =
      (σ.liftNormal New.Ω) (algebraMap H New.Ω x) :=
    AlgEquiv.restrictNormal_commutes (σ.liftNormal New.Ω) H x
  have h2 : algebraMap H New.Ω (AlgEquiv.restrictNormalHom H σ x) =
      algebraMap (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) New.Ω
        (σ (algebraMap H _ x)) := by
    rw [IsScalarTower.algebraMap_apply H (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) New.Ω]
    exact congrArg (algebraMap _ New.Ω) (AlgEquiv.restrictNormal_commutes σ H x)
  rw [h1, h2, IsScalarTower.algebraMap_apply H (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) New.Ω]
  exact AlgEquiv.liftNormal_commutes σ New.Ω (algebraMap H _ x)

/-- `kappaField / H` is an abelian Galois extension (since `κ` embeds `Gal(L/H)` into `B⁰`). -/
theorem isAbelianGalois_H_kappaField
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    IsAbelianGalois H (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) := by
  let L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have : IsGalois F L := isGalois_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have hL_gal : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
  refine { toIsGalois := hL_gal, is_comm := ⟨fun τ₁ τ₂ ↦ ?_⟩ }
  let x₁ : Gal(New.Ω/F) := (τ₁.restrictScalars F).liftNormal New.Ω
  let x₂ : Gal(New.Ω/F) := (τ₂.restrictScalars F).liftNormal New.Ω
  have hfixH : ∀ (τ : L ≃ₐ[H] L), AlgEquiv.restrictNormalHom H ((τ.restrictScalars F).liftNormal New.Ω) = 1 := by
    intro τ
    rw [restrictNormalHom_liftNormal_eq]
    ext x
    apply (algebraMap H L).injective
    change algebraMap H L ((τ.restrictScalars F).restrictNormal H x) = algebraMap H L x
    rw [AlgEquiv.restrictNormal_commutes]
    exact τ.commutes x
  have hx₁H : AlgEquiv.restrictNormalHom H x₁ = 1 := hfixH τ₁
  have hx₂H : AlgEquiv.restrictNormalHom H x₂ = 1 := hfixH τ₂
  have hsmul_one : ∀ z : B0Twist W hSram hG'_index hχ_odd,
      groupRingSMul (ellMinusGroupRing F H ℓ) (1 : H ≃ₐ[F] H) z = z := fun z ↦ by
    unfold groupRingSMul
    have hs : (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) : MonoidAlgebra ℤ (H ≃ₐ[F] H)) = 1 :=
      MonoidAlgebra.one_def.symm
    rw [hs, map_one, one_smul]
  have hκ_mul_H : ∀ {a b : Gal(New.Ω/F)}, AlgEquiv.restrictNormalHom H a = 1 →
      kappa W hSram hG'_index hχ_odd (a * b) =
        kappa W hSram hG'_index hχ_odd a + kappa W hSram hG'_index hχ_odd b := by
    intro a b ha
    rw [kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram a b, ha, hsmul_one]
  have hκ_inv_H : ∀ {a : Gal(New.Ω/F)}, AlgEquiv.restrictNormalHom H a = 1 →
      kappa W hSram hG'_index hχ_odd a⁻¹ = -kappa W hSram hG'_index hχ_odd a := by
    intro a ha
    have h0 := hκ_mul_H ha (b := a⁻¹)
    rw [mul_inv_cancel, kappa_one] at h0
    exact eq_neg_of_add_eq_zero_right h0.symm
  have hcomm_mem : x₂⁻¹ * x₁⁻¹ * x₂ * x₁ ∈ kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram := by
    refine ⟨by simp [hx₁H, hx₂H], ?_⟩
    have h1 : AlgEquiv.restrictNormalHom H x₂⁻¹ = 1 := by simp [hx₂H]
    have h2 : AlgEquiv.restrictNormalHom H (x₂⁻¹ * x₁⁻¹) = 1 := by simp [hx₁H, hx₂H]
    have h3 : AlgEquiv.restrictNormalHom H (x₂⁻¹ * x₁⁻¹ * x₂) = 1 := by simp [hx₁H, hx₂H]
    rw [hκ_mul_H h3, hκ_mul_H h2, hκ_mul_H h1, hκ_inv_H hx₂H, hκ_inv_H hx₁H]
    abel
  ext y
  have hfix_y : (x₂⁻¹ * x₁⁻¹ * x₂ * x₁) (y : New.Ω) = (y : New.Ω) := y.2 ⟨_, hcomm_mem⟩
  have hmul : (x₁ * x₂) (y : New.Ω) = (x₂ * x₁) (y : New.Ω) := by
    have h2 := congrArg (x₁ * x₂) hfix_y
    have hgrp2 : x₁ * x₂ * (x₂⁻¹ * x₁⁻¹ * x₂ * x₁) = x₂ * x₁ := by group
    change (x₁ * x₂ * (x₂⁻¹ * x₁⁻¹ * x₂ * x₁)) (y : New.Ω) = (x₁ * x₂) (y : New.Ω) at h2
    rw [hgrp2] at h2
    exact h2.symm
  have hx₁_y : ∀ u : L, x₁ (u : New.Ω) = (τ₁ u : New.Ω) := fun u ↦
    AlgEquiv.liftNormal_commutes (τ₁.restrictScalars F) New.Ω u
  have hx₂_y : ∀ u : L, x₂ (u : New.Ω) = (τ₂ u : New.Ω) := fun u ↦
    AlgEquiv.liftNormal_commutes (τ₂.restrictScalars F) New.Ω u
  change ((τ₁ * τ₂) y : New.Ω) = ((τ₂ * τ₁) y : New.Ω)
  simpa only [AlgEquiv.mul_apply, hx₁_y, hx₂_y] using hmul

/-- Descent of the `1`-cocycle `κ` from `Gal(New.Ω/F)` to `Gal(kappaField/F)`
via `AlgEquiv.liftNormal`. -/
def kappaOnField
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (σ : kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram ≃ₐ[F]
      kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) :
    B0Twist W hSram hG'_index hχ_odd :=
  kappa W hSram hG'_index hχ_odd (σ.liftNormal New.Ω)

/-- `kappaOnField` agrees with `kappa` on restriction `Gal(New.Ω/F) → Gal(kappaField/F)`. -/
theorem kappaOnField_restrictNormal
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (σ : Gal(New.Ω/F)) :
    let L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
    letI : IsGalois F L := isGalois_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
    kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
        (AlgEquiv.restrictNormalHom L σ) =
      kappa W hSram hG'_index hχ_odd σ := by
  intro L
  have : IsGalois F L := isGalois_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  apply kappa_eq_of_eqOn_kappaField
  intro x
  have h1 : ((AlgEquiv.restrictNormalHom L σ).liftNormal New.Ω) (x : New.Ω) =
      ((AlgEquiv.restrictNormalHom L σ) x : New.Ω) :=
    AlgEquiv.liftNormal_commutes (AlgEquiv.restrictNormalHom L σ) New.Ω x
  have h2 : ((AlgEquiv.restrictNormalHom L σ) x : New.Ω) = σ (x : New.Ω) :=
    AlgEquiv.restrictNormal_commutes σ L x
  exact h1.trans h2

/-- `kappaOnField` satisfies the `1`-cocycle law of `RitterWeissDatum.extensionClass`. -/
theorem kappaOnField_mul
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (σ τ : kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram ≃ₐ[F]
      kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) :
    kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (σ * τ) =
      kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram σ +
        groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ)
          (kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram τ) := by
  unfold kappaOnField
  have heq : kappa W hSram hG'_index hχ_odd ((σ * τ).liftNormal New.Ω) =
      kappa W hSram hG'_index hχ_odd (σ.liftNormal New.Ω * τ.liftNormal New.Ω) := by
    apply kappa_eq_of_eqOn_kappaField
    intro x
    have hlift (ρ : kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram ≃ₐ[F]
        kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)
        (y : kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) :
        (ρ.liftNormal New.Ω) (y : New.Ω) = (ρ y : New.Ω) :=
      AlgEquiv.liftNormal_commutes ρ New.Ω y
    rw [hlift (σ * τ) x, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hlift τ x, hlift σ (τ x)]
  rw [heq, kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram,
    restrictNormalHom_liftNormal_eq]

end KappaField

end Lib.BrumerStark.Ribet
