module

public import Lib.BrumerStark.Selmer.Defs
import Mathlib.Tactic.Lemma

/-!
# Depletion, Smoothing, Euler-Factor, and Decomposition-Subgroup Definitions

Map and subgroup constructions supporting `Selmer.DepletionShift` (Dasgupta–Kakde (2023),
Lemmas 3.2 & 4.3):

* `selmerDepletionMap` and `selmerDepletionMap_surjective`: canonical `ℤ[G]`-linear surjection
  `Sel_S^T(H) ↠ Sel_{S₀}^T(H)` for `S₀ ⊆ S`.
* `selmerSmoothingMap`: canonical `ℤ[G]`-linear map `Sel_S^{T₀}(H) → Sel_S^T(H)` for `T₀ ⊆ T`.
* `frobEulerFactor` and `smoothEulerFactor`: `(1 - σ_v)` and `(1 - Nv · σ_v)` in `ℤ[G]`.
* `decompSubgroup`: decomposition subgroup `{σ ∈ Gal(H/F) | actPlace σ w = w}`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory TauCeti.NumberFieldArithmetic
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative Classical

namespace Lib.BrumerStark

section ShiftMaps

variable (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]

lemma divisorFunctionals_anti_left {S₀ S : Finset (HeightOneSpectrum (𝓞 F))} (hS : S₀ ⊆ S)
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    divisorFunctionals F H S T ≤ divisorFunctionals F H S₀ T := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨c, fun w hw ↦ hc w ?_, rfl⟩
  rcases hw with hw | ⟨v, hv, hlo⟩
  · exact Or.inl hw
  · exact Or.inr ⟨v, hS hv, hlo⟩

/-- Canonical `ℤ[G]`-linear surjection `Sel_S^T(H) ↠ Sel_{S₀}^T(H)` for `S₀ ⊆ S`
(DK Lemma 4.3, `bs-refs/dk.txt` L1595–1605). -/
def selmerDepletionMap {S₀ S : Finset (HeightOneSpectrum (𝓞 F))} (hS : S₀ ⊆ S)
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    SelmerModule F H S T →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S₀ T := by
  let e₁ := (selmerRep F H S T).asModuleEquiv
  let e₀ := (selmerRep F H S₀ T).asModuleEquiv
  let q : SelmerCarrier F H S T →+ SelmerCarrier F H S₀ T :=
    QuotientAddGroup.map (divisorFunctionals F H S T) (divisorFunctionals F H S₀ T)
      (AddMonoidHom.id _) (divisorFunctionals_anti_left F H hS T)
  exact
    { toFun := fun x ↦ e₀.symm (q (e₁ x))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          rw [RingHom.id_apply]
          apply e₀.injective
          rw [e₀.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul,
            Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
            e₀.apply_symm_apply]
          obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (e₁ x)
          rw [← hφ]; rfl
        | add _ _ ha hb =>
          rw [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, map_add, map_add, map_add, ha, hb, add_smul]
        | smul _ _ ha =>
          rw [RingHom.id_apply] at ha ⊢
          rw [smul_assoc, map_zsmul, map_zsmul, map_zsmul, ha, ← smul_assoc] }

theorem selmerDepletionMap_surjective {S₀ S : Finset (HeightOneSpectrum (𝓞 F))} (hS : S₀ ⊆ S)
    (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Function.Surjective (selmerDepletionMap F H hS T) := by
  intro y
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective ((selmerRep F H S₀ T).asModuleEquiv y)
  refine ⟨(selmerRep F H S T).asModuleEquiv.symm (QuotientAddGroup.mk φ), ?_⟩
  apply (selmerRep F H S₀ T).asModuleEquiv.injective
  simp only [selmerDepletionMap, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, ← hφ]
  rfl

lemma smoothUnits_anti {T₀ T : Finset (HeightOneSpectrum (𝓞 F))} (hT : T₀ ⊆ T) :
    smoothUnits F H T ≤ smoothUnits F H T₀ := by
  have hdvd : (smoothingModulusT F H T₀).finitePart ∣ (smoothingModulusT F H T).finitePart :=
    Finset.prod_dvd_prod_of_subset _ _ (rayIdeal F H) hT
  intro x hx
  rw [mem_congruenceSubgroup, isCongrOne_iff_mem_congruenceSubgroup_and_pos] at hx ⊢
  refine ⟨Ideal.congruenceSubgroup_antitone hdvd hx.1, fun _ hw ↦ by simp [smoothingModulusT] at hw⟩

/-- Canonical `ℤ[G]`-linear map `Sel_S^{T₀}(H) → Sel_S^T(H)` for `T₀ ⊆ T`, induced by restricting
functionals from `H_{T₀}^×` to `H_T^×` (DK Lemma 4.3, `bs-refs/dk.txt` L1571–1578). -/
def selmerSmoothingMap (S : Finset (HeightOneSpectrum (𝓞 F)))
    {T₀ T : Finset (HeightOneSpectrum (𝓞 F))} (hT : T₀ ⊆ T) :
    SelmerModule F H S T₀ →ₗ[MonoidAlgebra ℤ (H ≃ₐ[F] H)] SelmerModule F H S T := by
  let e₀ := (selmerRep F H S T₀).asModuleEquiv
  let e₁ := (selmerRep F H S T).asModuleEquiv
  let incl : smoothUnits F H T →* smoothUnits F H T₀ :=
    Subgroup.inclusion (smoothUnits_anti F H hT)
  let res : (Additive (smoothUnits F H T₀) →+ ℤ) →+ (Additive (smoothUnits F H T) →+ ℤ) :=
    ⟨⟨fun φ ↦ φ.comp incl.toAdditive, by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
  have hle : divisorFunctionals F H S T₀ ≤ (divisorFunctionals F H S T).comap res := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨fun w ↦ if w ∈ (smoothingModulusT F H T).support then 0 else c w, fun w hw ↦ ?_,
      AddMonoidHom.ext fun u ↦ ?_⟩
    · rcases hw with hw | hw
      · simp [hw]
      · dsimp only
        split_ifs
        · rfl
        · exact hc w (Or.inr hw)
    · change ∑ᶠ w, c w * placeOrd w (Additive.toMul u).1 =
        ∑ᶠ w, (if w ∈ (smoothingModulusT F H T).support then 0 else c w) *
          placeOrd w (Additive.toMul u).1
      refine finsum_congr fun w ↦ ?_
      split_ifs with hw
      · have hval : w.valuation H ((Additive.toMul u).1 : H) = 1 :=
          Ideal.valuation_eq_one_of_mem_congruenceSubgroup
            (isCongrOne_iff_mem_congruenceSubgroup_and_pos.mp
              (mem_congruenceSubgroup.mp (Additive.toMul u).2)).1
            ((Modulus.mem_support_iff _ w).mp hw)
        simp [placeOrd, hval]
      · rfl
  let q : SelmerCarrier F H S T₀ →+ SelmerCarrier F H S T :=
    QuotientAddGroup.map (divisorFunctionals F H S T₀) (divisorFunctionals F H S T) res hle
  exact
    { toFun := fun x ↦ e₁.symm (q (e₀ x))
      map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r x ↦ by
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          rw [RingHom.id_apply]
          apply e₁.injective
          rw [e₁.apply_symm_apply, Representation.asModuleEquiv_map_smul,
            MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul,
            Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul,
            e₁.apply_symm_apply]
          obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (e₀ x)
          rw [← hφ]; rfl
        | add _ _ ha hb =>
          rw [RingHom.id_apply] at ha hb ⊢
          rw [add_smul, map_add, map_add, map_add, ha, hb, add_smul]
        | smul _ _ ha =>
          rw [RingHom.id_apply] at ha ⊢
          rw [smul_assoc, map_zsmul, map_zsmul, map_zsmul, ha, ← smul_assoc] }

/-- Arithmetic Frobenius Euler factor `1 - σ_v ∈ ℤ[Gal(H/F)]` at a finite prime `v` of `F`. -/
def frobEulerFactor [IsAbelianGalois F H] (v : HeightOneSpectrum (𝓞 F)) :
    MonoidAlgebra ℤ (H ≃ₐ[F] H) :=
  1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v)) 1

/-- Smoothing Euler factor `1 - N(v) · σ_v ∈ ℤ[Gal(H/F)]` at a finite prime `v` of `F`. -/
def smoothEulerFactor [IsAbelianGalois F H] (v : HeightOneSpectrum (𝓞 F)) :
    MonoidAlgebra ℤ (H ≃ₐ[F] H) :=
  1 - MonoidAlgebra.single (ideleClassArtinMap F H (primeIdeleClass F v))
    (Ideal.absNorm v.asIdeal : ℤ)

/-- Decomposition subgroup `{σ ∈ Gal(H/F) | σ(w) = w}` at a finite prime `w` of `H`. -/
def decompSubgroup (w : HeightOneSpectrum (𝓞 H)) : Subgroup (H ≃ₐ[F] H) where
  carrier := {σ | actPlace σ w = w}
  one_mem' := actPlace_one w
  mul_mem' hσ hτ := by change actPlace _ w = w; rw [actPlace_mul, hτ, hσ]
  inv_mem' {σ} hσ := by
    change actPlace σ⁻¹ w = w
    have := congrArg (actPlace σ⁻¹) hσ
    rw [← actPlace_mul, inv_mul_cancel, actPlace_one] at this
    exact this.symm

end ShiftMaps

end Lib.BrumerStark
