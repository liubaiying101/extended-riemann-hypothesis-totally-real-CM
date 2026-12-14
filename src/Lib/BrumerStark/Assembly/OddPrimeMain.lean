module

public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
import Mathlib.Tactic.TypeStar

/-!
# Sufficiency of the Odd-Prime Hypotheses for the Odd Target

Proves `OddTarget` (matching the strong Brumer–Stark Fitting-ideal theorem (Dasgupta–Kakde 2023, Thm 1.3, eq. (6)), see
`Lib.BrumerStark.Statement.OddTarget`) from the odd-prime component propositions taken as explicit
hypotheses:

* `InclusionImpliesEqualityProp`, `RibetTrackProp`, `RitterWeissProp`,
  `OrdinaryHilbertGaloisRepProp` (which implies `EisensteinCongruenceProp` via
  `eisensteinCongruenceProp_of_ordinaryHilbertGaloisRepProp`), `SelmerToRayDualProp`,
  `EulerFactorDepletionProp`, `StickelbergerIntegralityProp`, `CondOneOfDeligneRibetProp`,
  and `LValueBridgeProp`.

Also proves two auxiliary facts: closure of `MemFittingIdealZero` under multiplication and linear
isomorphisms, and the `ℤ[G]`-linear isomorphism `Cl^{\{q\}}(H)^∨ ≅ Cl^q(H)^∨` between
`tauCetiRayDualModuleT F H {q}` and `rayDualModule F H q` (via `smoothingModulusT_singleton` and
`rayDualModuleEquivTauCeti`).

## Proof outline (Dasgupta–Kakde (2023), §1, Thm 3.3, Cor. 3.8)

Given the data of `OddTarget` (`ℓ` odd, `S` above `ℓ` with `S ⊇ S_ram`, `T = {q}`):
1. `Sram := {v ∈ S | v ramified in H}` is `S_ram(H/F)` (`IsRamifiedPrimeSet`), and
   `(ℓ, H/F, T = {q})` satisfies `DKSData` (`hT_cond1` from `CondOneOfDeligneRibetProp`).
2. `RibetTrackProp` and `InclusionImpliesEqualityProp` give DK Thm 3.3 (`OddKeystoneProp`), so
   `Θ_{Sram,{q}}^#` (from `StickelbergerIntegralityProp`) lies in `Fitt(Sel_{Sram}^{\{q\}}(H)_ℓ⁻)`.
3. `SelmerToRayDualProp` (DK Lemma 3.1) moves it into `Fitt(Cl^{\{q\}}(H)_ℓ^{∨,-})`.
4. `LValueBridgeProp` and `EulerFactorDepletionProp` write `Θ_{S,{q}}^# = Θ_{Sram,{q}}^# · y`,
   and Fitting ideals are ideals.
5. Transport along `Cl^{\{q\}}(H)^∨ ≅ rayDualModule F H q`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark

/-! ### Auxiliary lemmas for `MemFittingIdealZero` -/

/-- `Fitt_0^R(M)` is an ideal: closed under multiplication by elements of `R`. -/
theorem MemFittingIdealZero.mul_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {x : R} (y : R) (hx : MemFittingIdealZero R M x) : MemFittingIdealZero R M (y * x) := by
  obtain ⟨n, f, hf, hx⟩ := hx
  exact ⟨n, f, hf, Ideal.mul_mem_left _ y hx⟩

/-- `Fitt_0^R(M)` is invariant under `R`-linear isomorphisms. -/
theorem MemFittingIdealZero.of_linearEquiv {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {x : R}
    (hx : MemFittingIdealZero R M x) : MemFittingIdealZero R N x := by
  obtain ⟨n, f, hf, hx⟩ := hx
  refine ⟨n, (e : M →ₗ[R] N) ∘ₗ f, e.surjective.comp hf, ?_⟩
  rwa [LinearEquiv.ker_comp]

/-! ### Isomorphism `Cl^{\{q\}}(H)^∨ ≅ rayDualModule F H q` -/

/-- The multiplicative isomorphism `RayClassGroup 𝔪 ≃* RayClassGroup 𝔪'` induced by an equality of
moduli `𝔪 = 𝔪'`. -/
def rayClassGroupCongr {H : Type} [Field H] [NumberField H] {𝔪 𝔪' : Modulus H} (h : 𝔪 = 𝔪') :
    RayClassGroup 𝔪 ≃* RayClassGroup 𝔪' := by
  subst h
  exact MulEquiv.refl _

theorem rayClassGroupCongr_idealClass {H : Type} [Field H] [NumberField H] {𝔪 𝔪' : Modulus H}
    (h : 𝔪 = 𝔪') (I : integralIdealsPrimeTo 𝔪) :
    rayClassGroupCongr h (idealClass 𝔪 I) = idealClass 𝔪' ⟨I.1, h ▸ I.2⟩ := by
  subst h
  rfl

section RayDual

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

/-- `rayClassGroupCongr (smoothingModulusT_singleton F H q)` intertwines `rayClassAutT {q}` and
`rayClassAut q`. -/
theorem rayClassGroupCongr_singleton_aut (q : HeightOneSpectrum (𝓞 F)) (σ : H ≃ₐ[F] H)
    (x : RayClassGroup (smoothingModulusT F H {q})) :
    rayClassGroupCongr (smoothingModulusT_singleton F H q) (rayClassAutT {q} σ x) =
      rayClassAut q σ (rayClassGroupCongr (smoothingModulusT_singleton F H q) x) := by
  obtain ⟨J, rfl⟩ := idealClass_surjective _ x
  rw [rayClassAutT_idealClass, rayClassGroupCongr_idealClass, rayClassGroupCongr_idealClass,
    rayClassAut_idealClass]
  rfl

/-- The `ℤ[Gal(H/F)]`-linear isomorphism `Cl^{\{q\}}(H)^∨ ≅ Cl^q(H)^∨` between the finite-`T`
dual `tauCetiRayDualModuleT F H {q}` and `tauCetiRayDualModule F H q`. -/
def tauCetiRayDualModuleTSingletonEquiv (q : HeightOneSpectrum (𝓞 F)) :
    tauCetiRayDualModuleT F H {q} ≃ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModule F H q := by
  let e : RayClassGroup (smoothingModulusT F H {q}) ≃* RayClassGroup (smoothingModulus F H q) :=
    rayClassGroupCongr (smoothingModulusT_singleton F H q)
  let e₁ := (tauCetiRayDualRepT F H {q}).asModuleEquiv
  let e₂ := (tauCetiRayDualRep F H q).asModuleEquiv
  have he_symm_aut : ∀ (σ : H ≃ₐ[F] H) (y : RayClassGroup (smoothingModulus F H q)),
      e.symm (rayClassAut q σ y) = rayClassAutT {q} σ (e.symm y) := fun σ y ↦ by
    apply e.injective
    rw [e.apply_symm_apply]
    change _ = rayClassGroupCongr (smoothingModulusT_singleton F H q) _
    rw [rayClassGroupCongr_singleton_aut]
    change _ = rayClassAut q σ (e (e.symm y))
    rw [e.apply_symm_apply]
  refine
    { toFun := fun v ↦ e₂.symm ((e₁ v).comp e.symm.toAdditive.toAddMonoidHom)
      invFun := fun w ↦ e₁.symm ((e₂ w).comp e.toAdditive.toAddMonoidHom)
      left_inv := fun v ↦ e₁.injective <| by
        rw [e₁.apply_symm_apply, e₂.apply_symm_apply]
        apply AddMonoidHom.ext; intro x
        exact congrArg (e₁ v) (e.symm_apply_apply (Additive.toMul x))
      right_inv := fun w ↦ e₂.injective <| by
        rw [e₂.apply_symm_apply, e₁.apply_symm_apply]
        apply AddMonoidHom.ext; intro y
        exact congrArg (e₂ w) (e.apply_symm_apply (Additive.toMul y))
      map_add' := fun v₁ v₂ ↦ e₂.injective <| by
        simp only [map_add, e₂.apply_symm_apply]
        rfl
      map_smul' := fun z v ↦ by
        simp only [RingHom.id_apply]
        induction z using MonoidAlgebra.induction_on with
        | of σ =>
          rw [MonoidAlgebra.of_apply]
          apply e₂.injective
          rw [e₂.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            Representation.asModuleEquiv_map_smul, e₂.apply_symm_apply]
          apply AddMonoidHom.ext; intro y
          change ((tauCetiRayDualRepT F H {q}).asAlgebraHom (MonoidAlgebra.single σ 1) (e₁ v))
              (Additive.ofMul (e.symm (Additive.toMul y))) =
            ((tauCetiRayDualRep F H q).asAlgebraHom (MonoidAlgebra.single σ 1)
              ((e₁ v).comp e.symm.toAdditive.toAddMonoidHom)) y
          simp only [Representation.asAlgebraHom_single, one_smul, tauCetiRayDualRepT,
            tauCetiRayDualRep]
          exact congrArg (fun u ↦ e₁ v (Additive.ofMul u)) (he_symm_aut σ⁻¹ (Additive.toMul y)).symm
        | add z₁ z₂ h₁ h₂ =>
          rw [add_smul, add_smul]
          apply e₂.injective
          rw [e₂.apply_symm_apply, map_add, map_add, ← h₁, ← h₂, e₂.apply_symm_apply,
            e₂.apply_symm_apply]
          rfl
        | smul n z hz =>
          rw [smul_assoc, smul_assoc]
          apply e₂.injective
          rw [e₂.apply_symm_apply, map_zsmul, map_zsmul, ← hz, e₂.apply_symm_apply]
          rfl }

/-- The `ℤ[Gal(H/F)]`-linear isomorphism `Cl^{\{q\}}(H)^∨ ≅ rayDualModule F H q` with the
trust-boundary module of `OddTarget`. -/
def tauCetiRayDualModuleTSingletonEquivRayDual (q : HeightOneSpectrum (𝓞 F)) :
    tauCetiRayDualModuleT F H {q} ≃ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayDualModule F H q :=
  (tauCetiRayDualModuleTSingletonEquiv F H q).trans (rayDualModuleEquivTauCeti F H q).symm

end RayDual

/-! ### The sufficiency theorem -/

/-- **Compiled sufficiency** (`T-ASM`) restricted to an extension-closed base-field class `C`:
the odd track outputs over `C` imply `OddTargetFor C`. -/
theorem oddTargetFor_of_trackProps (C : BaseFieldClass)
    (hCNF : InclusionImpliesEqualityFor C) (hRIB : RibetTrackFor C) (hRW : RitterWeissProp)
    (hM6 : OrdinaryHilbertGaloisRepFor C) (hSEL : SelmerToRayDualProp)
    (hEuler : EulerFactorDepletionProp) (hInt : StickelbergerIntegralityProp)
    (hCond : CondOneOfDeligneRibetProp) (hLV : LValueBridgeProp) : OddTargetFor C := by
  intro ℓ _ hℓ F H _ _ _ _ _ _ _ _ hC S hS_ℓ hS_ram q hqS hq_ℓ hq_DR Θ hΘ
  show MemFittingIdealZero (ellMinusGroupRing F H ℓ)
    (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] rayDualModule F H q)
    (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) Θ)
  classical
  -- Step 1: `Sram = S_ram(H/F)` and the `DKSData` with `T = {q}`.
  let Sram : Finset (HeightOneSpectrum (𝓞 F)) :=
    S.filter fun v ↦ ¬ Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal
  have hSram : IsRamifiedPrimeSet F H Sram := fun v ↦ by
    simp only [Sram, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by_contra fun hv ↦ h (hS_ram v hv), h⟩⟩
  let D : DKSData ℓ F H :=
    { hℓ_odd := hℓ
      hram := fun v hv ↦ hS_ram v fun hvS ↦ hv (hS_ℓ v hvS)
      T := {q}
      hT_ℓ := fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hq_ℓ
      hT_cond1 := hCond F H q (hS_ram q hqS) hq_DR }
  -- Step 2: DK Thm 3.3 puts `Θ_{Sram,{q}}^#` into `Fitt(Sel)`.
  obtain ⟨Θ₀, hΘ₀⟩ := hInt ℓ F H D Sram hSram
  have hKey : OddKeystoneFor C := hCNF (hRIB hRW hM6)
  have hSel := (hKey ℓ F H hC D Sram hSram Θ₀ hΘ₀ _).mpr (Ideal.subset_span rfl)
  -- Step 3: DK Lemma 3.1.
  have hDual : MemFittingIdealZero (ellMinusGroupRing F H ℓ)
      (ellMinusGroupRing F H ℓ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModuleT F H {q})
      (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) Θ₀) :=
    (hSEL ℓ F H D Sram hSram).2 _ hSel
  -- Step 4: Euler-factor depletion `Θ = Θ₀ · y`.
  have hΘT : IsStickelbergerSharpT F H S {q} Θ := hLV F H S hS_ram q hqS Θ hΘ
  have hunr : ∀ v ∈ S \ Sram, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal := fun v hv ↦ by
    obtain ⟨hvS, hvSram⟩ := Finset.mem_sdiff.mp hv
    by_contra h
    exact hvSram (Finset.mem_filter.mpr ⟨hvS, h⟩)
  obtain ⟨frob, -, hfac⟩ :=
    hEuler F H S Sram {q} (Finset.filter_subset _ _) hunr Θ Θ₀ hΘT hΘ₀
  have hMul := hDual.mul_left
    (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ)
      (∏ v ∈ S \ Sram, (1 - MonoidAlgebra.single (frob v) (1 : ℤ))))
  rw [← map_mul, mul_comm, ← hfac] at hMul
  -- Step 5: transport to the trust-boundary module `rayDualModule F H q`.
  exact hMul.of_linearEquiv
    (LinearEquiv.baseChange (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (ellMinusGroupRing F H ℓ) _ _
      (tauCetiRayDualModuleTSingletonEquivRayDual F H q))

/-- **Compiled sufficiency** (`T-ASM`): the frozen odd track outputs imply `OddTarget`, i.e. the
proposition of the strong Brumer–Stark Fitting-ideal theorem (Dasgupta–Kakde 2023, Thm 1.3, eq. (6)) (DK Thm 1.3, eq. (6), tensored with `ℤ_ℓ`, `ℓ` odd). -/
theorem oddTarget_of_trackProps
    (hCNF : InclusionImpliesEqualityProp) (hRIB : RibetTrackProp) (hRW : RitterWeissProp)
    (hM6 : OrdinaryHilbertGaloisRepProp) (hSEL : SelmerToRayDualProp)
    (hEuler : EulerFactorDepletionProp) (hInt : StickelbergerIntegralityProp)
    (hCond : CondOneOfDeligneRibetProp) (hLV : LValueBridgeProp) : OddTarget :=
  oddTargetFor_all_iff.mp <|
    oddTargetFor_of_trackProps .all
      (inclusionImpliesEqualityFor_all_iff.mpr hCNF)
      (ribetTrackFor_all_iff.mpr hRIB)
      hRW
      (ordinaryHilbertGaloisRepFor_all_iff.mpr hM6)
      hSEL hEuler hInt hCond hLV

end Lib.BrumerStark
