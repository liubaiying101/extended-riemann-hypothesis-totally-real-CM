module

public import Lib.BrumerStark.Selmer.SmoothingMap
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.Selmer.ToRayDualMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.Global.RayClass.PurelyFinite

/-!
# Ray-Class Exact Sequence for One-Prime Smoothing Shifts

Proves exactness of `Cl^{T₀}(H)^∨ → Cl^{insert v T₀}(H)^∨ → ((𝓞 H ⧸ v 𝓞_H)ˣ)^∨` over `ℤ[G]`
and surjectivity of the base-changed projection over `minusGroupRing A G c` under
`NoRootsOfUnityCongOne F H T₀` and `IsUnit (2 : A)`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative Classical

namespace Lib.BrumerStark

section SmoothingExact

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

lemma range_residueUnitsToRayClass {T₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T₀) :
    (residueUnitsToRayClass F H hv).range =
      (classMap (rayModulusDvd F H (Finset.subset_insert v T₀))).ker := by
  let 𝔪 := smoothingModulusT F H (insert v T₀)
  let 𝔪₀ := smoothingModulusT F H T₀
  let hdiv := rayModulusDvd F H (Finset.subset_insert v T₀)
  ext x; constructor
  · rintro ⟨u, rfl⟩
    rw [MonoidHom.mem_ker]
    change classMap hdiv (residueRayClass 𝔪 ((smoothingCRTUnits F H hv).symm (u, 1))) = 1
    rw [residueRayClass_apply, classMap_residueSignRayClass,
      finiteUnitsMap_eq_smoothingCRTUnits_snd F H hv, MulEquiv.apply_symm_apply]
    exact map_one (residueSignRayClass 𝔪₀)
  · intro hx
    rw [MonoidHom.mem_ker] at hx
    have hcls : rayClassToClassGroup 𝔪 x = 1 := by
      rw [rayClassToClassGroup_eq_oneEquivClassGroup_comp_classMap,
        ← classMap_comp_classMap (Modulus.one_dvd 𝔪₀) hdiv, MonoidHom.comp_apply,
        MonoidHom.comp_apply, hx, map_one, map_one]
    obtain ⟨a, rfl⟩ := (range_residueRayClass_of_infinitePart_eq_empty (𝔪 := 𝔪) rfl).symm ▸
      (MonoidHom.mem_ker.mpr hcls)
    have ha0 : residueRayClass 𝔪₀ (smoothingCRTUnits F H hv a).2 = 1 := by
      rw [← finiteUnitsMap_eq_smoothingCRTUnits_snd F H hv a]
      have h0 := hx
      rw [residueRayClass_apply, classMap_residueSignRayClass] at h0
      rw [residueRayClass_apply]
      convert h0 using 2
    obtain ⟨ε, hε⟩ := (ker_residueRayClass_of_infinitePart_eq_empty (𝔪 := 𝔪₀) rfl) ▸
      (MonoidHom.mem_ker.mpr ha0)
    let εM : (𝓞 H ⧸ 𝔪.finitePart)ˣ :=
      Units.map (Ideal.Quotient.mk 𝔪.finitePart : 𝓞 H →* 𝓞 H ⧸ 𝔪.finitePart) ε
    have hεM_ker : residueRayClass 𝔪 εM = 1 :=
      MonoidHom.mem_ker.mp ((ker_residueRayClass_of_infinitePart_eq_empty (𝔪 := 𝔪) rfl).symm ▸
        ⟨ε, rfl⟩)
    have hεM_snd : (smoothingCRTUnits F H hv εM).2 = (smoothingCRTUnits F H hv a).2 := by
      rw [← hε]; apply Units.ext
      exact (smoothingCRTUnits_mk F H hv εM (ε : 𝓞 H) rfl).2
    refine ⟨(smoothingCRTUnits F H hv a).1 * (smoothingCRTUnits F H hv εM).1⁻¹, ?_⟩
    have ha_eq : (smoothingCRTUnits F H hv).symm
        ((smoothingCRTUnits F H hv a).1 * (smoothingCRTUnits F H hv εM).1⁻¹, 1) = a * εM⁻¹ := by
      apply (smoothingCRTUnits F H hv).injective
      rw [MulEquiv.apply_symm_apply, map_mul, map_inv]
      exact Prod.ext rfl (by simp [hεM_snd])
    change residueRayClass 𝔪 ((smoothingCRTUnits F H hv).symm
      ((smoothingCRTUnits F H hv a).1 * (smoothingCRTUnits F H hv εM).1⁻¹, 1)) = residueRayClass 𝔪 a
    rw [ha_eq, map_mul, map_inv, hεM_ker, inv_one, mul_one]

/-- Dual projection `Cl^{insert v T₀}(H)^∨ →ₗ[ℤ[G]] ((𝓞 H ⧸ v 𝓞_H)ˣ)^∨`. -/
def rayDualProj {T₀ : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
    (hv : v ∉ T₀) :
    tauCetiRayDualModuleT F H (insert v T₀) →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)]
      residueUnitsDualModule F H v := by
  let eT := (tauCetiRayDualRepT F H (insert v T₀)).asModuleEquiv
  let eR := (residueUnitsDualRep F H v).asModuleEquiv
  exact
    { toFun := fun χ ↦ eR.symm ((eT χ).comp (residueUnitsToRayClass F H hv).toAdditive)
      map_add' := fun _ _ ↦ eR.injective <| by simp only [map_add, eR.apply_symm_apply]; rfl
      map_smul' := fun r χ ↦ by
        induction r using MonoidAlgebra.induction_on with
        | of σ =>
          rw [RingHom.id_apply]; apply eR.injective
          rw [eR.apply_symm_apply, Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply,
            Representation.asAlgebraHom_single, one_smul, Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single, one_smul, eR.apply_symm_apply]
          exact AddMonoidHom.ext fun u ↦ congrArg (eT χ) (Additive.toMul.injective
            (residueUnitsToRayClass_map F H hv σ⁻¹ (Additive.toMul u)).symm)
        | add _ _ ha hb =>
          rw [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, add_smul]; apply eR.injective
          rw [eR.apply_symm_apply, map_add, map_add, ← ha, ← hb,
            eR.apply_symm_apply, eR.apply_symm_apply]; rfl
        | smul _ _ ha =>
          rw [RingHom.id_apply] at ha ⊢
          rw [smul_assoc, smul_assoc]; apply eR.injective
          rw [eR.apply_symm_apply, map_zsmul, map_zsmul, ← ha, eR.apply_symm_apply]; rfl }

theorem exact_rayDualIncl_rayDualProj {T₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T₀) :
    Function.Exact (rayDualIncl F H (Finset.subset_insert v T₀)) (rayDualProj F H hv) := by
  let e₀ := (tauCetiRayDualRepT F H T₀).asModuleEquiv
  let e₁ := (tauCetiRayDualRepT F H (insert v T₀)).asModuleEquiv
  let eR := (residueUnitsDualRep F H v).asModuleEquiv
  let hdiv := rayModulusDvd F H (Finset.subset_insert v T₀)
  intro χ; constructor
  · intro hχ
    have hker : ∀ y, classMap hdiv y = 1 → (e₁ χ) (Additive.ofMul y) = 0 := fun y hy ↦ by
      obtain ⟨u, rfl⟩ := (range_residueUnitsToRayClass F H hv).symm ▸ (MonoidHom.mem_ker.mpr hy)
      have h0 : eR (eR.symm ((e₁ χ).comp (residueUnitsToRayClass F H hv).toAdditive)) = 0 :=
        (congrArg eR hχ).trans (map_zero eR)
      rw [eR.apply_symm_apply] at h0
      exact DFunLike.congr_fun h0 (Additive.ofMul u)
    let f := (classMap hdiv).toAdditive
    have hf : Function.Surjective f := fun x ↦
      (classMap_surjective hdiv (Additive.toMul x)).elim fun y hy ↦
        ⟨Additive.ofMul y, Additive.toMul.injective hy⟩
    let ψ : Additive (RayClassGroup (smoothingModulusT F H T₀)) →+ AddCircle (1 : ℚ) :=
      f.liftOfSurjective hf ⟨e₁ χ, fun y hy ↦ hker (Additive.toMul y) hy⟩
    refine ⟨e₀.symm ψ, e₁.injective ?_⟩
    change e₁ (e₁.symm ((e₀ (e₀.symm ψ)).comp (classMap hdiv).toAdditive)) = e₁ χ
    rw [e₁.apply_symm_apply, e₀.apply_symm_apply]
    exact AddMonoidHom.ext fun y ↦
      f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf) _ y
  · rintro ⟨ψ, rfl⟩
    apply eR.injective; rw [map_zero]
    change eR (eR.symm ((e₁ (e₁.symm ((e₀ ψ).comp (classMap hdiv).toAdditive))).comp
      (residueUnitsToRayClass F H hv).toAdditive)) = 0
    rw [eR.apply_symm_apply, e₁.apply_symm_apply]
    refine AddMonoidHom.ext fun u ↦ ?_
    have h1 : classMap hdiv (residueUnitsToRayClass F H hv (Additive.toMul u)) = 1 :=
      MonoidHom.mem_ker.mp ((range_residueUnitsToRayClass F H hv) ▸ ⟨Additive.toMul u, rfl⟩)
    change (e₀ ψ) (Additive.ofMul (classMap hdiv (residueUnitsToRayClass F H hv (Additive.toMul u)))) = 0
    rw [h1, ofMul_one, map_zero]

theorem rayDualProj_baseChange_surjective [NumberField.IsTotallyReal F] [NumberField.IsCMField H]
    [IsAbelianGalois F H] {T₀ : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T₀) (hT₀_cond1 : NoRootsOfUnityCongOne F H T₀)
    (A : Type*) [CommRing A] (h2 : IsUnit (2 : A)) :
    let G := H ≃ₐ[F] H
    let c := cmConjAut F H
    let R := minusGroupRing A G c
    Function.Surjective ((rayDualProj F H hv).baseChange R) := by
  dsimp only
  let G := H ≃ₐ[F] H; let c := cmConjAut F H; let R := minusGroupRing A G c
  let 𝔪 := smoothingModulusT F H (insert v T₀); let 𝔪₀ := smoothingModulusT F H T₀
  let eT := (tauCetiRayDualRepT F H (insert v T₀)).asModuleEquiv
  let eR := (residueUnitsDualRep F H v).asModuleEquiv
  obtain ⟨u2, hu2⟩ := h2
  have h2R : algebraMap A R (u2⁻¹ : Aˣ) * (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap A R) 2, ← map_mul, ← hu2, Units.inv_mul, map_one]
  have hc_fix : ∀ u ∈ (residueUnitsToRayClass F H hv).ker, mapResidueUnits F H v c u = u := by
    intro u hu
    have hu' : (smoothingCRTUnits F H hv).symm (u, 1) ∈ (residueRayClass 𝔪).ker := hu
    obtain ⟨ε, hε⟩ := (ker_residueRayClass_of_infinitePart_eq_empty (𝔪 := 𝔪) rfl) ▸ hu'
    have hεM := smoothingCRTUnits_mk F H hv ((smoothingCRTUnits F H hv).symm (u, 1)) (ε : 𝓞 H)
      (by simpa [Units.ext_iff] using hε)
    rw [MulEquiv.apply_symm_apply] at hεM
    have hε₀ : ε ∈ unitsCongruenceSubgroup 𝔪₀ := by
      rw [unitsCongruenceSubgroup_eq_ker_of_infinitePart_eq_empty (𝔪 := 𝔪₀) rfl, MonoidHom.mem_ker]
      exact Units.ext hεM.2.symm
    let uH : smoothUnits F H T₀ := ⟨Units.map (algebraMap (𝓞 H) H).toMonoidHom ε,
      mem_congruenceSubgroup.mpr (mem_unitsCongruenceSubgroup.mp hε₀)⟩
    have hray1 : rayHom 𝔪₀ uH = 1 := Subtype.ext (by
      rw [coe_rayHom]; exact (FractionalIdeal.toPrincipalIdeal_eq_one_iff _).mpr ⟨ε, rfl⟩)
    have hfixH := cmConjAut_eq_self_of_rayHom_eq_one_T F H T₀ hT₀_cond1 uH hray1
    have hfixO : RingOfIntegers.mapRingEquiv c.toRingEquiv (ε : 𝓞 H) = (ε : 𝓞 H) :=
      RingOfIntegers.ext (by
        have h := congrArg (fun z : smoothUnits F H T₀ ↦ (z.1 : H)) hfixH
        change c (ε : H) = (ε : H)
        rw [show c (ε : H) = star ((ε : 𝓞 H) : H) from rfl]
        simpa [uH, mapSmoothUnit] using h)
    apply Units.ext; change mapResidueRing F H v c u.1 = u.1
    rw [hεM.1, mapResidueRing_mk, hfixO]
  have hpre : ∀ χ : residueUnitsDualModule F H v,
      ∃ ψ : tauCetiRayDualModuleT F H (insert v T₀),
        rayDualProj F H hv ψ = (1 : MonoidAlgebra ℤ G) • χ - (MonoidAlgebra.single c (1 : ℤ)) • χ := by
    intro χ
    let diff : Additive (𝓞 H ⧸ rayIdeal F H v)ˣ →+ AddCircle (1 : ℚ) :=
      eR χ - (residueUnitsDualRep F H v c) (eR χ)
    let ι := (residueUnitsToRayClass F H hv).toAdditive
    have hker : ∀ u, ι u = 0 → diff u = 0 := fun u hu ↦ by
      have hfix := hc_fix (Additive.toMul u) hu
      change (eR χ) u - (eR χ) (Additive.ofMul (mapResidueUnits F H v c⁻¹ (Additive.toMul u))) = 0
      rw [cmConjAut_inv_eq, hfix, ofMul_toMul, sub_self]
    let g := ι.rangeRestrict
    let diff₀ : ι.range →+ AddCircle (1 : ℚ) :=
      g.liftOfSurjective ι.rangeRestrict_surjective ⟨diff, fun u hu ↦ hker u (congrArg Subtype.val hu)⟩
    obtain ⟨ψ₀, hψ₀⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      ι.range.subtype Subtype.val_injective diff₀
    refine ⟨eT.symm ψ₀, eR.injective ?_⟩
    rw [map_sub, one_smul]
    have hc_act : eR ((MonoidAlgebra.single c (1 : ℤ)) • χ) = (residueUnitsDualRep F H v c) (eR χ) := by
      change ((residueUnitsDualRep F H v).asAlgebraHom (MonoidAlgebra.single c 1)) (eR χ) = _
      rw [Representation.asAlgebraHom_single, one_smul]
    rw [hc_act]
    change eR (eR.symm ((eT (eT.symm ψ₀)).comp (residueUnitsToRayClass F H hv).toAdditive)) = _
    rw [eR.apply_symm_apply, eT.apply_symm_apply]
    refine AddMonoidHom.ext fun u ↦ ?_
    exact (DFunLike.congr_fun hψ₀ (g u)).trans
      (g.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv ι.rangeRestrict_surjective) _ u)
  have hcR : algebraMap (MonoidAlgebra ℤ G) R (MonoidAlgebra.single c (1 : ℤ)) = -1 := by
    rw [← add_eq_zero_iff_eq_neg, ← map_one (algebraMap (MonoidAlgebra ℤ G) R),
      MonoidAlgebra.one_def, ← map_add]
    change Ideal.Quotient.mk _ _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; apply Ideal.subset_span; simp [add_comm]
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul r χ =>
    obtain ⟨ψ, hψ⟩ := hpre χ
    refine ⟨(algebraMap A R (u2⁻¹ : Aˣ) * r) • ((1 : R) ⊗ₜ[MonoidAlgebra ℤ G] ψ), ?_⟩
    rw [LinearMap.map_smul, LinearMap.baseChange_tmul, hψ, TensorProduct.tmul_sub, one_smul,
      smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    have htc : ((algebraMap A R (u2⁻¹ : Aˣ) * r) • (1 : R)) ⊗ₜ[MonoidAlgebra ℤ G]
        ((MonoidAlgebra.single c (1 : ℤ)) • χ) =
        -((algebraMap A R (u2⁻¹ : Aˣ) * r) • (1 : R)) ⊗ₜ[MonoidAlgebra ℤ G] χ := by
      rw [smul_eq_mul, mul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, hcR, neg_one_mul,
        TensorProduct.neg_tmul]
    rw [htc, sub_neg_eq_add, ← two_smul R, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
      mul_one, mul_left_comm, ← mul_assoc, h2R, one_mul]
  | add _ _ h₁ h₂ =>
    obtain ⟨y₁, hy₁⟩ := h₁; obtain ⟨y₂, hy₂⟩ := h₂
    exact ⟨y₁ + y₂, by rw [map_add, hy₁, hy₂]⟩

end SmoothingExact

end Lib.BrumerStark
