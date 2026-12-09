module

public import Lib.BrumerStark.Ribet.KappaField
public import Lib.ClassField.Places.ProfiniteGalois
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import Lib.BrumerStark.Ribet.CocycleFinite
import Lib.BrumerStark.Ribet.LocalCoboundary
import Lib.ClassField.Places.DecompositionCompletion
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Unramifiedness, Tame Ramification at `T`, and Admissibility of `L / H` (DK Prop. 9.4–9.5)

Proves the global ramification properties of `κ` (Dasgupta–Kakde Propositions 9.4 and 9.5,
`dk.txt L3813–3870`) and establishes admissibility of `smoothingModulusT F H D.T` for
`kappaField / H`:

* `kappa_unramified_outside`: `κ` vanishes on inertia away from `D.T ∪ {v ∣ ℓ}` (DK Prop. 9.4);
* `kappa_unramified_Pprime`: `κ` vanishes on inertia at every place above `v ∈ E.Pprime`
  (DK Prop. 9.5);
* `kappa_split_Sram`: `κ` vanishes on `decompGroup A ∩ Gal(New.Ω/H)` for every place `A` above
  `v ∈ Sram` (DK Prop. 9.5);
* `isAdmissibleModulus_kappaField` and `rayClassArtinMap_kills_Sram`: `L/H` is unramified outside
  `T`, tamely ramified at `T`, and completely split at `Sram`, so `smoothingModulusT F H D.T` is
  admissible for `L/H` and `rayClassArtinMap` factors through `RayClassGroupS F H Sram D.T`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark.Ribet

section Unramified
open ValuativeRel
open scoped Pointwise AdicCompletionExtension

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

omit [NumberField F] [NumberField.IsTotallyReal F] [NumberField H] [NumberField.IsCMField H]
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] in
private lemma restrictNormalHom_H_restrictScalars {K : Type*} [Field K] [Algebra F K]
    [Algebra H K] [IsScalarTower F H K] [Normal F K] (g : K ≃ₐ[H] K) :
    AlgEquiv.restrictNormalHom H (g.restrictScalars F) = 1 :=
  AlgEquiv.ext fun x ↦ (algebraMap H K).injective
    ((AlgEquiv.restrictNormal_commutes (g.restrictScalars F) H x).trans (g.commutes x))

omit [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] in
private lemma groupRingSMul_one {M : Type} [AddCommGroup M]
    [Module (ellMinusGroupRing F H ℓ) M] (y : M) :
    groupRingSMul (ellMinusGroupRing F H ℓ) (1 : H ≃ₐ[F] H) y = y := by
  unfold groupRingSMul
  rw [show (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) :
      MonoidAlgebra ℤ (H ≃ₐ[F] H)) = 1 from MonoidAlgebra.one_def.symm, map_one, one_smul]

/-- **DK Proposition 9.4 (unramified outside `𝔫ℓ`)** (`dk.txt L3813–3823`):
for `v ∉ D.T` with `(ℓ : 𝓞 F) ∉ v.asIdeal`, any place `A` over `v`, and `σ ∈ inertiaGroup A`,
`κ(σ) = 0`. -/
theorem kappa_unramified_outside
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {v : HeightOneSpectrum (𝓞 F)} (hvT : v ∉ D.T) (hvℓ : (ℓ : 𝓞 F) ∉ v.asIdeal)
    (A : ValuationSubring New.Ω) (hA : New.IsPlaceOver A v)
    {σ : Gal(New.Ω/F)} (hσ : σ ∈ New.inertiaGroup Gal(New.Ω/F) A) :
    kappa W hSram hG'_index hχ_odd σ = 0 := by
  let _ := ‹IsDomain O›; let _ := ‹IsDiscreteValuationRing O›; let _ := ‹Module.Finite ℤ_[ℓ] O›
  have hb : W.b σ = 0 := by rw [WrenchData.b, W.ρDiag_apply, ρProd_unramified G v hvT hvℓ A hA σ hσ]; simp
  let u : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ := ((psiGal σ)⁻¹).val
  ext; change (Brel W hSram).mkQ ⟨u • W.b σ, (B_RΨ W hSram).smul_mem u (b_mem_B W hSram σ)⟩ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (show (⟨u • W.b σ, _⟩ : B_RΨ W hSram) = 0 from by ext; simp [hb]) ▸ (Brel W hSram).zero_mem

/-- **DK Proposition 9.5 (unramified at `P'`)** (`dk.txt L3857–3858`):
for `v ∈ E.Pprime`, ANY place `A` over `v`, and `σ ∈ inertiaGroup A`, `κ(σ) = 0`. -/
theorem kappa_unramified_Pprime
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ E.Pprime)
    (A : ValuationSubring New.Ω) (hA : New.IsPlaceOver A v)
    {σ : Gal(New.Ω/F)} (hσ : σ ∈ New.inertiaGroup Gal(New.Ω/F) A) :
    kappa W hSram hG'_index hχ_odd σ = 0 := by
  have hv0 : New.IsPlaceOver (New.placeOver v) v := New.FinPlace.isPlaceOver_placeOver v
  obtain ⟨h, hh⟩ := hv0.exists_smul Gal(New.Ω/F) hA
  let σ₀ : Gal(New.Ω/F) := h⁻¹ * σ * h
  have hσ₀ : σ₀ ∈ New.inertiaGroup Gal(New.Ω/F) (New.placeOver v) := by
    have hc := hσ.conj h⁻¹
    rw [show h⁻¹ • A = New.placeOver v from inv_smul_eq_iff.mpr hh.symm, inv_inv] at hc
    exact hc
  have hκ₀ : kappa W hSram hG'_index hχ_odd σ₀ = 0 := by
    let u : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ :=
      ((psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ₀)⁻¹).val
    have hb₀ : u • W.b σ₀ ∈ (Bprime W).restrictScalars
        (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) :=
      ((Bprime W).restrictScalars _).smul_mem u (Submodule.subset_span ⟨v, hv, σ₀, hσ₀, rfl⟩)
    ext
    change (Brel W hSram).mkQ ⟨u • W.b σ₀, (B_RΨ W hSram).smul_mem u (b_mem_B W hSram σ₀)⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_left (Submodule.mem_sup_right hb₀)
  have hσ₀H : AlgEquiv.restrictNormalHom H σ₀ = 1 := by
    obtain ⟨w, hw, hwv⟩ := hv0.exists_above (L := H)
    have hlo : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← hwv]; rfl⟩
    have hunr : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal :=
      Algebra.isUnramifiedIn_iff_forall_of_isDedekindDomain.mp
        (not_not.mp ((hSram v).not.mp ((E.mem_Pprime v).mp hv).2)) w.asIdeal w.isMaximal hlo
    rw [Ideal.isUnramifiedAt_iff_inertia_eq_bot (K := F) (L := H)] at hunr
    let τ : H ≃ₐ[F] H := AlgEquiv.restrictNormalHom H σ₀
    have hτ : τ ∈ w.asIdeal.inertia (H ≃ₐ[F] H) := by
      rw [Ideal.mem_inertia]; intro x; rw [← hw]
      have hcom : algebraMap H New.Ω ((τ • x - x : 𝓞 H) : H) =
          σ₀ • algebraMap H New.Ω (x : H) - (algebraMap H New.Ω (x : H)) ^ 1 := by
        simp only [map_sub, pow_one]
        exact congrArg (· - algebraMap H New.Ω (x : H))
          ((congrArg (algebraMap H New.Ω) (integralClosure.coe_smul τ x)).trans
            (AlgEquiv.restrictNormal_commutes σ₀ H (x : H)))
      rw [hcom]
      exact hσ₀.valuation_sub_pow_lt_one (((New.placeOver v).valuation_le_one_iff _).mpr
        (New.Cohomology.algebraMap_ringOfIntegers_mem _ x))
    rwa [hunr, Subgroup.mem_bot] at hτ
  have hσeq : σ = h * σ₀ * h⁻¹ := by dsimp [σ₀]; group
  have hsm0 : groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H h)
      (0 : B0Twist W hSram hG'_index hχ_odd) = 0 := by unfold groupRingSMul; exact smul_zero _
  rw [hσeq, kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (h * σ₀) h⁻¹,
    kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram h σ₀, hκ₀, hsm0, add_zero,
    map_mul, hσ₀H, mul_one,
    ← kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram h h⁻¹,
    mul_inv_cancel, kappa_one]

/-- **DK Proposition 9.5 (completely split at `Sram` over `H`)** (`dk.txt L3860–3870`, `L3916`):
for `v ∈ Sram`, any place `A` over `v`, and `σ ∈ decompGroup A` fixing `H`, `κ(σ) = 0`. -/
theorem kappa_split_Sram
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ Sram)
    (A : ValuationSubring New.Ω) (hA : New.IsPlaceOver A v)
    {σ : Gal(New.Ω/F)} (hσ : σ ∈ New.decompGroup Gal(New.Ω/F) A)
    (hσH : AlgEquiv.restrictNormalHom H σ = 1) :
    kappa W hSram hG'_index hχ_odd σ = 0 := by
  obtain ⟨h, hh⟩ := (New.FinPlace.isPlaceOver_placeOver v).exists_smul Gal(New.Ω/F) hA
  have hcob := (local_coboundary_Sram_conj hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hv h).2
    σ (hh ▸ hσ)
  rw [hσH, groupRingSMul_one, sub_self] at hcob
  exact ιTwist_injective W hSram hG'_index hχ_odd (hcob.symm.trans (map_zero _).symm)

section Helpers

variable (hG'_coprime : Nat.Coprime (Nat.card G') ℓ) (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
  (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
  (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
  (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)

private def kerHSubgroup : Subgroup Gal(New.Ω/H) :=
  (kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram).comap (AlgEquiv.restrictScalarsHom F)

private lemma isOpen_kerHSubgroup :
    IsOpen (kerHSubgroup hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram : Set Gal(New.Ω/H)) := by
  rw [kerHSubgroup, Subgroup.coe_comap]
  have hc : Continuous (AlgEquiv.restrictScalarsHom F : Gal(New.Ω/H) → Gal(New.Ω/F)) :=
    New.continuous_of_equivariant_emb (RingHom.id New.Ω) fun _ _ ↦ rfl
  exact (isOpen_kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram).preimage hc

private def kappaFieldEquivFixedH :
    kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram ≃ₐ[H]
      New.fixedFieldOf (kerHSubgroup hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) where
  toFun x := ⟨x.1, fun ⟨g, hg⟩ ↦ x.2 ⟨g.restrictScalars F, hg⟩⟩
  invFun x := ⟨x.1, fun ⟨σ, hσ⟩ ↦ by
    have hH : ∀ a : H, σ (algebraMap H New.Ω a) = algebraMap H New.Ω a := fun a ↦ by
      rw [← AlgEquiv.restrictNormal_commutes σ H a]
      exact congrArg (algebraMap H New.Ω) (DFunLike.congr_fun hσ.1 a)
    exact x.2 ⟨{ σ.toRingEquiv with commutes' := hH }, hσ⟩⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl; map_add' _ _ := Subtype.ext rfl; commutes' _ := Subtype.ext rfl

private lemma decomp_le_kerHSubgroup_of_Sram
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ Sram)
    {A : ValuationSubring New.Ω} (hA : New.IsPlaceOver A v) :
    New.decompGroup Gal(New.Ω/H) A ≤
      kerHSubgroup hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram := fun g hg ↦
  ⟨restrictNormalHom_H_restrictScalars g,
    kappa_split_Sram hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hv A hA hg
      (restrictNormalHom_H_restrictScalars g)⟩

private lemma inertia_le_kerHSubgroup_of_notMem_T
    {v : HeightOneSpectrum (𝓞 F)} (hvT : v ∉ D.T)
    {A : ValuationSubring New.Ω} (hA : New.IsPlaceOver A v) :
    New.inertiaGroup Gal(New.Ω/H) A ≤
      kerHSubgroup hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram := by
  by_cases hvS : v ∈ Sram
  · exact fun _ hg ↦ decomp_le_kerHSubgroup_of_Sram hG'_coprime hG'_index hχ_odd hΘ_not_unit
      W hSram hvS hA hg.1
  · intro g hg
    refine ⟨restrictNormalHom_H_restrictScalars g, ?_⟩
    by_cases hvℓ : (ℓ : 𝓞 F) ∈ v.asIdeal
    · exact kappa_unramified_Pprime hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
        ((E.mem_Pprime v).mpr ⟨hvℓ, hvS⟩) A hA hg
    · exact kappa_unramified_outside hG'_index hχ_odd W hSram hvT hvℓ A hA hg

private lemma isPGroup_aut_kappaField :
    IsPGroup ℓ
      (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram ≃ₐ[H]
        kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) := by
  let L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have : IsGalois F L := isGalois_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  intro τ; refine ⟨m, ?_⟩
  have hmul : ∀ a b : L ≃ₐ[H] L,
      kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram ((a * b).restrictScalars F) =
        kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (a.restrictScalars F) +
          kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (b.restrictScalars F) := by
    intro a b; change kappaOnField _ _ _ _ _ _ (a.restrictScalars F * b.restrictScalars F) = _
    rw [kappaOnField_mul, restrictNormalHom_H_restrictScalars a, groupRingSMul_one]
  have hnpow : ∀ n : ℕ,
      kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram ((τ ^ n).restrictScalars F) =
        n • kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (τ.restrictScalars F) := by
    intro n; induction n with
    | zero =>
      have h11 := hmul 1 1; rw [mul_one] at h11
      rw [pow_zero, zero_smul]; exact (add_left_cancel ((add_zero _).trans h11)).symm
    | succ n ih => rw [pow_succ, hmul, ih, succ_nsmul]
  have hkill : (ℓ ^ m) • kappaOnField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
      (τ.restrictScalars F) = 0 := by ext; exact (finite_Bp W hSram).2 _
  set σ := ((τ ^ (ℓ ^ m)).restrictScalars F).liftNormal New.Ω
  have hσ_mem : σ ∈ kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram := by
    refine ⟨?_, (hnpow (ℓ ^ m)).trans hkill⟩
    ext x; apply (algebraMap H New.Ω).injective
    change algebraMap H New.Ω (σ.restrictNormal H x) = algebraMap H New.Ω x
    rw [AlgEquiv.restrictNormal_commutes σ H x, IsScalarTower.algebraMap_apply H L New.Ω,
      AlgEquiv.liftNormal_commutes]
    change algebraMap L New.Ω ((τ ^ (ℓ ^ m)) (algebraMap H L x)) = algebraMap H New.Ω x
    rw [(τ ^ (ℓ ^ m)).commutes, ← IsScalarTower.algebraMap_apply H L New.Ω]
  ext x
  have hfix : σ (algebraMap L New.Ω x) = x := x.2 ⟨σ, hσ_mem⟩
  have hx' := AlgEquiv.liftNormal_commutes ((τ ^ (ℓ ^ m)).restrictScalars F) New.Ω x
  change σ (algebraMap L New.Ω x) = algebraMap L New.Ω ((τ ^ (ℓ ^ m)) x) at hx'
  rw [hfix] at hx'; exact hx'.symm

end Helpers

/-- **Admissibility of `smoothingModulusT F H D.T` for `kappaField / H`**
(DK Props. 9.4 & 9.5, `dk.txt L3818–3829`, `L3915–3917`): `kappaField / H` has `ℓ`-power degree,
is unramified outside `T`, tamely ramified at `T` (so local conductor exponent `≤ 1`), and `H`
is totally complex (no real places). -/
theorem isAdmissibleModulus_kappaField
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    IsAdmissibleModulus H
      (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)
      (smoothingModulusT F H D.T) := by
  let L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  let kerH := kerHSubgroup hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have : Fact (IsOpen (kerH : Set Gal(New.Ω/H))) :=
    ⟨isOpen_kerHSubgroup hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram⟩
  let L' := New.fixedFieldOf kerH
  let e : L ≃ₐ[H] L' := kappaFieldEquivFixedH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have : IsAbelianGalois H L := isAbelianGalois_H_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have : IsAbelianGalois H L' := IsAbelianGalois.of_algHom e.symm.toAlgHom
  rw [isAdmissibleModulus_iff_abelianConductor_dvd, abelianConductor_eq_of_algEquiv e,
    Modulus.dvd_iff]
  refine ⟨?_, by simp [Modulus.infinitePart_eq_empty]⟩
  rw [Ideal.dvd_iff_le]
  refine fun y hy ↦ Modulus.mem_finitePart_of_forall_mem_pow_exponent _ fun w _ ↦ ?_
  have hexp : (abelianConductor H L').exponent w ≤ (smoothingModulusT F H D.T).exponent w := by
    obtain ⟨Q', hQ'⟩ := HeightOneSpectrum.under_surjective (𝓞 H) (𝓞 L') w
    have hQ'lo : Q'.asIdeal.LiesOver w.asIdeal := ⟨by rw [← hQ']; rfl⟩
    let v : HeightOneSpectrum (𝓞 F) := w.under (𝓞 F); have hwlo : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    rw [exponent_abelianConductor w Q']
    by_cases hvT : v ∈ D.T
    · have hw_dvd_T : w.asIdeal ∣ (smoothingModulusT F H D.T).finitePart :=
        (Ideal.dvd_iff_le.mpr (by unfold rayIdeal; rw [hwlo.over]; exact Ideal.map_comap_le)).trans
          (Finset.dvd_prod_of_mem _ hvT)
      refine le_trans ?_
        (Modulus.exponent_pos_of_mem_support ((Modulus.mem_support_iff _ w).mpr hw_dvd_T))
      rw [conductorExponent_le_iff]
      apply TauCeti.unitFiltration_le_normGroup_of_upperRamificationGroup_eq_bot
      have : IsGalois (w.adicCompletion H) (Q'.adicCompletion L') :=
        HeightOneSpectrum.isGalois_adicCompletion w Q'
      let p := ringChar 𝓀[Q'.adicCompletion L']
      have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime 𝓀[Q'.adicCompletion L'] p⟩
      have hp_ne_ell : p ≠ ℓ := fun hpe ↦ by
        have hchar : ringChar 𝓀[w.adicCompletion H] = ℓ :=
          (Algebra.ringChar_eq 𝓀[w.adicCompletion H] 𝓀[Q'.adicCompletion L']).trans hpe
        have hℓw : (ℓ : 𝓞 H) ∈ w.asIdeal :=
          (natCast_residueField_adicCompletion_eq_zero_iff (K := H) (n := ℓ) w).mp
            (by rw [ringChar.spec, hchar])
        exact D.hT_ℓ v hvT (by rw [hwlo.over, Ideal.mem_comap]; simpa using hℓw)
      have hP_p : IsPGroup p (TauCeti.LocalFieldsRamification.upperRamificationGroup
          (w.adicCompletion H) (Q'.adicCompletion L') ⟨1, by simp⟩) :=
        TauCeti.LocalFieldsRamification.isPGroup_upperRamificationGroup_of_pos
          (w.adicCompletion H) (Q'.adicCompletion L') p (by norm_num)
      have hP_ell_L' : IsPGroup ℓ (L' ≃ₐ[H] L') :=
        (isPGroup_aut_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram).of_equiv
          (AlgEquiv.autCongr e)
      have hP_ell_loc : IsPGroup ℓ (Q'.adicCompletion L' ≃ₐ[w.adicCompletion H] Q'.adicCompletion L') :=
        fun g ↦ by
          obtain ⟨k, hk⟩ := hP_ell_L' ((HeightOneSpectrum.decompositionEquiv w Q').symm g).1
          refine ⟨k, (HeightOneSpectrum.decompositionEquiv w Q').symm.injective ?_⟩
          rw [map_pow, map_one]; exact Subtype.ext hk
      rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
      obtain ⟨a, ha⟩ := hP_p ⟨g, by convert hg; simp⟩; obtain ⟨b, hb⟩ := hP_ell_loc g
      have hcop : Nat.Coprime (p ^ a) (ℓ ^ b) :=
        ((Nat.coprime_primes hp_prime.out Fact.out).mpr hp_ne_ell).pow a b
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd
        (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val ha))
        (orderOf_dvd_of_pow_eq_one hb)))
    · have hunr : Algebra.IsUnramifiedAt (𝓞 H) Q'.asIdeal := by
        let A := New.placeOver Q'
        have hAQ : New.IsPlaceOver A Q' := New.FinPlace.isPlaceOver_placeOver Q'
        have hAw : New.IsPlaceOver A w := hQ' ▸ (hAQ.isPlaceOver_below (K := H))
        have hAv : New.IsPlaceOver A v := by
          convert hAw.isPlaceOver_below (K := F); exact HeightOneSpectrum.ext rfl
        have hI : New.inertiaGroup Gal(New.Ω/H) A ≤ kerH :=
          inertia_le_kerHSubgroup_of_notMem_T hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hvT hAv
        exact Ideal.ramificationIdx_eq_one_iff.mp ((hAw.ramification_in_tower kerH hAQ).2.1 hI)
      have hc0 : conductorExponent (w.adicCompletion H) (Q'.adicCompletion L') = 0 := by
        rw [conductorExponent_eq_zero_iff, TauCeti.isUnramified_iff_ramificationIndex_eq_one,
          HeightOneSpectrum.ramificationIndex_adicCompletion, Ideal.ramificationIdx_eq_one_iff.mpr hunr]
      rw [hc0]; exact Nat.zero_le _
  exact (Ideal.dvd_iff_le.mp (Modulus.pow_exponent_dvd_finitePart (smoothingModulusT F H D.T) w)).trans
    (Ideal.pow_le_pow_right hexp) hy

/-- Since every prime `w` of `H` above `Sram` splits completely in `kappaField / H`,
`rayClassArtinMap` kills the subgroup `rayClassSubgroupS F H Sram D.T` (DK `dk.txt L3916–3922`). -/
theorem rayClassArtinMap_kills_Sram
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    letI : IsAbelianGalois H (kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram) :=
      isAbelianGalois_H_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
    rayClassSubgroupS F H Sram D.T ≤
      (rayClassArtinMap (L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)
        (smoothingModulusT F H D.T)
        (isAdmissibleModulus_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)).ker := by
  let L := kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  let kerH := kerHSubgroup hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have : Fact (IsOpen (kerH : Set Gal(New.Ω/H))) :=
    ⟨isOpen_kerHSubgroup hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram⟩
  let L' := New.fixedFieldOf kerH
  let e : L ≃ₐ[H] L' := kappaFieldEquivFixedH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have : IsAbelianGalois H L := isAbelianGalois_H_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have : IsAbelianGalois H L' := IsAbelianGalois.of_algHom e.symm.toAlgHom
  have hL := isAdmissibleModulus_kappaField hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram
  have hL' : IsAdmissibleModulus H L' (smoothingModulusT F H D.T) := by
    rwa [isAdmissibleModulus_iff_abelianConductor_dvd, ← abelianConductor_eq_of_algEquiv e,
      ← isAdmissibleModulus_iff_abelianConductor_dvd]
  rw [rayClassSubgroupS, Subgroup.closure_le]
  rintro c ⟨w, hw, hwS, rfl⟩
  obtain ⟨v, hvS, hvlo⟩ := hwS; obtain ⟨Q', hQ'⟩ := HeightOneSpectrum.under_surjective (𝓞 H) (𝓞 L') w
  have hQ'lo : Q'.asIdeal.LiesOver w.asIdeal := ⟨by rw [← hQ']; rfl⟩; let A := New.placeOver Q'
  have hAQ : New.IsPlaceOver A Q' := New.FinPlace.isPlaceOver_placeOver Q'
  have hAw : New.IsPlaceOver A w := hQ' ▸ (hAQ.isPlaceOver_below (K := H))
  have hAv : New.IsPlaceOver A v := by
    convert hAw.isPlaceOver_below (K := F); exact HeightOneSpectrum.ext hvlo.over
  have hD : New.decompGroup Gal(New.Ω/H) A ≤ kerH :=
    decomp_le_kerHSubgroup_of_Sram hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram hvS hAv
  have hrel := (hAw.ramification_in_tower kerH hAQ).2.2
  rw [Subgroup.relIndex_eq_one.mpr hD] at hrel; let 𝔪 := smoothingModulusT F H D.T
  have h1' : rayClassArtinMap (L := L') 𝔪 hL'
      (idealClass 𝔪 (⟨w.asIdeal, hw⟩ : integralIdealsPrimeTo 𝔪)) = 1 :=
    orderOf_eq_one_iff.mp ((orderOf_rayClassArtinMap_idealClass hL' ⟨w.asIdeal, hw⟩
      Q'.asIdeal).trans (mul_eq_one.mp hrel.symm).2)
  have hcomm := algHom_restrictNormalHom_rayClassArtinMap (Modulus.dvd_refl 𝔪) hL hL' e.toAlgHom
    (idealClass 𝔪 (⟨w.asIdeal, hw⟩ : integralIdealsPrimeTo 𝔪))
  have hclass : classMap (Modulus.dvd_refl 𝔪)
      (idealClass 𝔪 (⟨w.asIdeal, hw⟩ : integralIdealsPrimeTo 𝔪)) = idealClass 𝔪 ⟨w.asIdeal, hw⟩ := by
    obtain ⟨c, hc⟩ := rayClassQuotient_surjective 𝔪 (idealClass 𝔪 ⟨w.asIdeal, hw⟩)
    rw [← hc, classMap_rayClassQuotient]
  rw [h1', map_one, hclass] at hcomm; exact hcomm.symm

end Unramified

end Lib.BrumerStark.Ribet
