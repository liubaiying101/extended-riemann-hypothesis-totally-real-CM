module

public import Lib.BrumerStark.ClassNumber.FixedField
public import Lib.BrumerStark.ClassNumber.SmoothedClassGroup
import Lib.BrumerStark.ClassNumber.ArtinFormalism
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Base Ascent of `χ`-Components of `Cl^T(H)^∨` from `F` to `H_p = H^{G'}`

For a subgroup `G' ≤ Gal(H/F)` and `χ : G' →* Oˣ`, the `χ`-component of `Cl^T(H)^∨` over `F` has the
same order as the `χ_p`-component over `H_p = H^{G'}` with `G'` replaced by `Gal(H/H_p) = ⊤` and
`T` replaced by the primes of `H_p` above `T` (Dasgupta–Kakde (2023), Lemma 5.3).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

private def tensorHom {O R₁ R₂ M₁ M₂ : Type*} [CommRing O]
    [CommRing R₁] [CommRing R₂] [Algebra R₁ O] [Algebra R₂ O]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (eR : R₁ ≃+* R₂) (hAlg : ∀ r : R₁, algebraMap R₂ O (eR r) = algebraMap R₁ O r)
    (eM : M₁ →+ M₂) (hM : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m) :
    (O ⊗[R₁] M₁) →+ (O ⊗[R₂] M₂) :=
  letI : Algebra R₁ R₂ := eR.toRingHom.toAlgebra
  let P := RestrictScalars R₁ R₂ (O ⊗[R₂] M₂)
  let eP := RestrictScalars.addEquiv R₁ R₂ (O ⊗[R₂] M₂)
  let bil : O →ₗ[R₁] M₁ →ₗ[R₁] P :=
    { toFun := fun o : O ↦
        { toFun := fun m : M₁ ↦ eP.symm (o ⊗ₜ[R₂] eM m)
          map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add, map_add]
          map_smul' := fun r m ↦ by
            apply eP.injective
            rw [RingHom.id_apply, RestrictScalars.addEquiv_map_smul, eP.apply_symm_apply,
              eP.apply_symm_apply, hM, TensorProduct.tmul_smul]
            rfl }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun m ↦ by
        change eP.symm ((x₁ + x₂) ⊗ₜ[R₂] eM m) =
          eP.symm (x₁ ⊗ₜ[R₂] eM m) + eP.symm (x₂ ⊗ₜ[R₂] eM m)
        rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun r o ↦ LinearMap.ext fun m ↦ by
        change eP.symm ((r • o) ⊗ₜ[R₂] eM m) = r • eP.symm (o ⊗ₜ[R₂] eM m)
        apply eP.injective
        rw [RestrictScalars.addEquiv_map_smul, eP.apply_symm_apply, eP.apply_symm_apply]
        change (r • o) ⊗ₜ[R₂] eM m = eR r • (o ⊗ₜ[R₂] eM m)
        rw [Algebra.smul_def, ← hAlg, ← Algebra.smul_def, TensorProduct.smul_tmul'] }
  eP.toAddMonoidHom.comp (TensorProduct.lift bil).toAddMonoidHom

private lemma tensorHom_tmul {O R₁ R₂ M₁ M₂ : Type*} [CommRing O]
    [CommRing R₁] [CommRing R₂] [Algebra R₁ O] [Algebra R₂ O]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (eR : R₁ ≃+* R₂) (hAlg : ∀ r : R₁, algebraMap R₂ O (eR r) = algebraMap R₁ O r)
    (eM : M₁ →+ M₂) (hM : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m)
    (o : O) (m : M₁) :
    tensorHom eR hAlg eM hM (o ⊗ₜ[R₁] m) = o ⊗ₜ[R₂] eM m := by
  simp [tensorHom]

private lemma card_tensor_congr {O R₁ R₂ M₁ M₂ : Type*} [CommRing O]
    [CommRing R₁] [CommRing R₂] [Algebra R₁ O] [Algebra R₂ O]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    (eR : R₁ ≃+* R₂) (hAlg : ∀ r : R₁, algebraMap R₂ O (eR r) = algebraMap R₁ O r)
    (eM : M₁ ≃+ M₂) (hM : ∀ (r : R₁) (m : M₁), eM (r • m) = eR r • eM m) :
    Nat.card (O ⊗[R₁] M₁) = Nat.card (O ⊗[R₂] M₂) := by
  have hAlg_symm : ∀ s : R₂, algebraMap R₁ O (eR.symm s) = algebraMap R₂ O s := fun s ↦ by
    simpa using (hAlg (eR.symm s)).symm
  have hM_symm : ∀ (s : R₂) (m : M₂), eM.symm (s • m) = eR.symm s • eM.symm m := fun s m ↦
    eM.injective (by simp [hM])
  let fwd := tensorHom eR hAlg eM.toAddMonoidHom hM
  let bwd := tensorHom eR.symm hAlg_symm eM.symm.toAddMonoidHom hM_symm
  refine Nat.card_congr ({ toFun := fwd, invFun := bwd, left_inv := fun t ↦ ?_, right_inv := fun t ↦ ?_, map_add' := fwd.map_add } : (O ⊗[R₁] M₁) ≃+ (O ⊗[R₂] M₂)).toEquiv
  · induction t using TensorProduct.inductionOn with
    | tmul o m => simp [fwd, bwd, tensorHom_tmul]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  · induction t using TensorProduct.inductionOn with
    | tmul o m => simp [fwd, bwd, tensorHom_tmul]
    | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- **`#(O[G]_χ ⊗ Cl^T(H)^∨) = #(O[Gal(H/H_p)]_{χ_p} ⊗ Cl^{T_p}(H)^∨)`.**

Proof sketch: by `card_chiComponent_tensor_eq_subgroup` both sides are `#(O_χ ⊗_{ℤ[G']} M)` and
`#(O_{χ_p} ⊗_{ℤ[⊤]} M')`. `smoothingModulusT_baseAscent` gives
`smoothingModulusT H_p H T_p = smoothingModulusT F H T`, which transports
`M' = tauCetiRayDualModuleT H_p H T_p` to `M = tauCetiRayDualModuleT F H T` compatibly with
`galIncl` (both actions are `rayClassAutT` by ideal pushforward along the same automorphism of
`𝓞 H`); `galFixedFieldEquiv G'` and `Subgroup.topEquiv` identify the group rings. -/
theorem card_chiComponent_rayDual_baseAscent
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal)
    (O : Type) [CommRing O] (G' : Subgroup (H ≃ₐ[F] H)) (χ : G' →* Oˣ) :
    letI : NumberField (IntermediateField.fixedField G') := NumberField.of_intermediateField _
    letI : IsAbelianGalois (IntermediateField.fixedField G') H := IsAbelianGalois.tower_top F _ H
    let χ_p : (H ≃ₐ[IntermediateField.fixedField G'] H) →* Oˣ :=
      χ.comp (galFixedFieldEquiv G').toMonoidHom
    Nat.card (chiComponent O (H ≃ₐ[F] H) G' χ ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
        tauCetiRayDualModuleT F H T) =
      Nat.card (chiComponent O (H ≃ₐ[IntermediateField.fixedField G'] H) ⊤
          (χ_p.comp (⊤ : Subgroup (H ≃ₐ[IntermediateField.fixedField G'] H)).subtype) ⊗[MonoidAlgebra ℤ (H ≃ₐ[IntermediateField.fixedField G'] H)]
        tauCetiRayDualModuleT (IntermediateField.fixedField G') H
          (primesAboveFinset F (IntermediateField.fixedField G') T)) := by
  let _ : NumberField (IntermediateField.fixedField G') := NumberField.of_intermediateField _
  let _ : IsAbelianGalois (IntermediateField.fixedField G') H := IsAbelianGalois.tower_top F _ H
  dsimp only
  rw [card_chiComponent_tensor_eq_subgroup G' χ (tauCetiRayDualModuleT F H T),
    card_chiComponent_tensor_eq_subgroup (⊤ : Subgroup (H ≃ₐ[IntermediateField.fixedField G'] H))
      ((χ.comp (galFixedFieldEquiv G').toMonoidHom).comp
        (⊤ : Subgroup (H ≃ₐ[IntermediateField.fixedField G'] H)).subtype)
      (tauCetiRayDualModuleT (IntermediateField.fixedField G') H
        (primesAboveFinset F (IntermediateField.fixedField G') T))]
  let K := IntermediateField.fixedField G'
  let T_p := primesAboveFinset F K T
  let χ_p : (H ≃ₐ[K] H) →* Oˣ := χ.comp (galFixedFieldEquiv G').toMonoidHom
  let _ : Algebra (MonoidAlgebra ℤ G') O :=
    ((χ.charEval.toRingHom).comp (MonoidAlgebra.mapRingHom G' (algebraMap ℤ O))).toAlgebra
  let _ : Module (MonoidAlgebra ℤ G') (tauCetiRayDualModuleT F H T) :=
    Module.compHom _ (MonoidAlgebra.mapDomainRingHom ℤ G'.subtype)
  let _ : Algebra (MonoidAlgebra ℤ (⊤ : Subgroup (H ≃ₐ[K] H))) O :=
    (((χ_p.comp (⊤ : Subgroup (H ≃ₐ[K] H)).subtype).charEval.toRingHom).comp
      (MonoidAlgebra.mapRingHom (⊤ : Subgroup (H ≃ₐ[K] H)) (algebraMap ℤ O))).toAlgebra
  let _ : Module (MonoidAlgebra ℤ (⊤ : Subgroup (H ≃ₐ[K] H))) (tauCetiRayDualModuleT K H T_p) :=
    Module.compHom _ (MonoidAlgebra.mapDomainRingHom ℤ (⊤ : Subgroup (H ≃ₐ[K] H)).subtype)
  let eG : (⊤ : Subgroup (H ≃ₐ[K] H)) ≃* G' := (Subgroup.topEquiv).trans (galFixedFieldEquiv G')
  let eR : MonoidAlgebra ℤ (⊤ : Subgroup (H ≃ₐ[K] H)) ≃+* MonoidAlgebra ℤ G' :=
    (MonoidAlgebra.domCongr ℤ ℤ eG).toRingEquiv
  have hAlg : ∀ r : MonoidAlgebra ℤ (⊤ : Subgroup (H ≃ₐ[K] H)),
      algebraMap (MonoidAlgebra ℤ G') O (eR r) =
        algebraMap (MonoidAlgebra ℤ (⊤ : Subgroup (H ≃ₐ[K] H))) O r := fun r ↦ by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp [map_add, ha, hb]
    | single σ a =>
      have heG : χ (eG σ) = (χ_p.comp (⊤ : Subgroup (H ≃ₐ[K] H)).subtype) σ := rfl
      simp [eR, RingHom.algebraMap_toAlgebra, MonoidAlgebra.mapRingHom_single,
        MonoidHom.charEval, heG]
  have hm : smoothingModulusT K H T_p = smoothingModulusT F H T :=
    smoothingModulusT_baseAscent F K H T hT_unram
  have h1 : smoothingModulusT F H T ∣ smoothingModulusT K H T_p := hm ▸ Modulus.dvd_refl _
  have h2 : smoothingModulusT K H T_p ∣ smoothingModulusT F H T := hm.symm ▸ Modulus.dvd_refl _
  let eRay : RayClassGroup (smoothingModulusT F H T) ≃* RayClassGroup (smoothingModulusT K H T_p) :=
    { toFun := classMap h2
      invFun := classMap h1
      left_inv := fun c ↦ by rw [classMap_classMap, classMap_refl_apply]
      right_inv := fun c ↦ by rw [classMap_classMap, classMap_refl_apply]
      map_mul' := (classMap h2).map_mul }
  have heRay_aut : ∀ (σ : H ≃ₐ[K] H) (c : RayClassGroup (smoothingModulusT F H T)),
      eRay (rayClassAutT T (galIncl F K H σ) c) = rayClassAutT T_p σ (eRay c) := fun σ c ↦ by
    change ((classMap h2).comp (rayClassAutT T (galIncl F K H σ))) c =
      ((rayClassAutT T_p σ).comp (classMap h2)) c
    congr 1
    refine RayClassGroup.hom_ext (MonoidHom.ext fun I ↦ ?_)
    simp only [MonoidHom.comp_apply, rayClassAutT_idealClass, classMap_idealClass]
    congr 1
    refine Subtype.ext ?_
    rw [coe_integralIdealsPrimeToInclusion]
    change Ideal.map (RingOfIntegers.mapRingEquiv (galIncl F K H σ).toRingEquiv).toRingHom I.1 =
      Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
        ((integralIdealsPrimeToInclusion h2 I :
          integralIdealsPrimeTo (smoothingModulusT K H T_p)) : Ideal (𝓞 H))
    rw [coe_integralIdealsPrimeToInclusion]
    rfl
  let eqM := (tauCetiRayDualRepT F H T).asModuleEquiv
  let eqM' := (tauCetiRayDualRepT K H T_p).asModuleEquiv
  let eDual : (Additive (RayClassGroup (smoothingModulusT K H T_p)) →+ AddCircle (1 : ℚ)) ≃+
      (Additive (RayClassGroup (smoothingModulusT F H T)) →+ AddCircle (1 : ℚ)) :=
    { toFun := fun f' ↦ f'.comp eRay.toMonoidHom.toAdditive
      invFun := fun f ↦ f.comp eRay.symm.toMonoidHom.toAdditive
      left_inv := fun f' ↦ AddMonoidHom.ext fun x ↦ by
        change f' (Additive.ofMul (eRay (eRay.symm (Additive.toMul x)))) = f' x
        rw [eRay.apply_symm_apply]; rfl
      right_inv := fun f ↦ AddMonoidHom.ext fun x ↦ by
        change f (Additive.ofMul (eRay.symm (eRay (Additive.toMul x)))) = f x
        rw [eRay.symm_apply_apply]; rfl
      map_add' := fun _ _ ↦ rfl }
  let eM : tauCetiRayDualModuleT K H T_p ≃+ tauCetiRayDualModuleT F H T :=
    eqM'.toAddEquiv.trans (eDual.trans eqM.symm.toAddEquiv)
  have hM : ∀ (r : MonoidAlgebra ℤ (⊤ : Subgroup (H ≃ₐ[K] H))) (m : tauCetiRayDualModuleT K H T_p),
      eM (r • m) = eR r • eM m := fun r m ↦ by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp [add_smul, ha, hb]
    | single σ a =>
      have hs : MonoidAlgebra.single σ a = a • MonoidAlgebra.single σ (1 : ℤ) := by
        simp [MonoidAlgebra.smul_single]
      rw [hs, smul_assoc, map_zsmul, map_zsmul, smul_assoc]
      congr 1
      apply eqM.injective
      have hL : MonoidAlgebra.single σ (1 : ℤ) • m =
          MonoidAlgebra.single σ.1 (1 : ℤ) • m := by
        change MonoidAlgebra.mapDomainRingHom ℤ (⊤ : Subgroup (H ≃ₐ[K] H)).subtype
          (MonoidAlgebra.single σ (1 : ℤ)) • m = _
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]; rfl
      have hR : eR (MonoidAlgebra.single σ (1 : ℤ)) • eM m =
          MonoidAlgebra.single (eG σ).1 (1 : ℤ) • eM m := by
        change MonoidAlgebra.mapDomainRingHom ℤ G'.subtype
          ((MonoidAlgebra.domCongr ℤ ℤ eG).toRingEquiv (MonoidAlgebra.single σ (1 : ℤ))) • eM m = _
        rw [MonoidAlgebra.mapDomainRingHom_apply]
        change MonoidAlgebra.mapDomain G'.subtype
          (MonoidAlgebra.domCongr ℤ ℤ eG (MonoidAlgebra.single σ (1 : ℤ))) • eM m = _
        rw [MonoidAlgebra.domCongr_single, MonoidAlgebra.mapDomain_single]
        rfl
      rw [hL, hR]
      change eDual (eqM' (MonoidAlgebra.single σ.1 (1 : ℤ) • m)) =
        eqM (MonoidAlgebra.single (eG σ).1 (1 : ℤ) • eM m)
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
        Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]
      apply AddMonoidHom.ext
      intro c
      have hgal : (eG σ).1⁻¹ = galIncl F K H σ.1⁻¹ := rfl
      change (eqM' m) (Additive.ofMul (rayClassAutT T_p σ.1⁻¹ (eRay (Additive.toMul c)))) =
        (eqM' m) (Additive.ofMul (eRay (rayClassAutT T (eG σ).1⁻¹ (Additive.toMul c))))
      rw [hgal, heRay_aut]
  exact (card_tensor_congr eR hAlg eM hM).symm

end Lib.BrumerStark.ClassNumber
