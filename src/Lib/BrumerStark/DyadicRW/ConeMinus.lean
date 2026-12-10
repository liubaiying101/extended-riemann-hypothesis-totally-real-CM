module

public import Lib.BrumerStark.DyadicRW.ConeExactIncl
public import Lib.BrumerStark.DyadicRW.ConeMinusLift
public import Lib.BrumerStark.Interface.RitterWeissDatum
import Lib.BrumerStark.DyadicRW.ConeExact
import Lib.BrumerStark.DyadicRW.ConeExactInj
import Lib.BrumerStark.DyadicRW.ConeMinusAux
import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule

/-!
# Minus-Part Injectivity of `coneIncl` (DKSW Thm 2.1(2) / Prop. 4.7, BS2 Lemma 2.4(2))

If some place of `H` above `S` is fixed by complex conjugation, then
`Cl_S^T(H)_{2,-} → (DyadicCone)_{2,-}` is injective.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.BrumerStark.RitterWeiss
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative Pointwise AdicCompletionExtension AdeleGaloisAction

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.DyadicRW

section MinusExactness

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- **DKSW Thm 2.1(2) / Prop. 4.7 / BS2 Lemma 2.4(2)**: if some place of `H` above `S` is fixed
by complex conjugation `cmConjAut F H`, then `Cl_S^T(H)_{2,-} → (DyadicCone)_{2,-}` is
injective. -/
theorem coneIncl_minus_injective (S T : Finset (HeightOneSpectrum (𝓞 F))) (hST : Disjoint S T)
    (C : DyadicPlaceChoice F H)
    (hfix : ∃ p : PlacesAbove F H ∅ S, cmConjAut F H • p = p) :
    Function.Injective ((coneIncl F H S T C).baseChange (twoMinusGroupRing F H)) := by
  classical
  have : Module.Flat ℤ ℤ_[2] := coneMinus_flat_int_padicInt2
  let G := GalG F H
  let c := cmConjAut F H
  let A := MonoidAlgebra ℤ G
  let A₂ := MonoidAlgebra ℤ_[2] G
  let R₂ := twoMinusGroupRing F H
  let u : A₂ := MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single c (1 : ℤ_[2])
  let I : Ideal A₂ := Ideal.span {u}
  let f := coneIncl F H S T C
  let g := coneProj F H S T C
  let f₂ := f.baseChange A₂
  let g₂ := g.baseChange A₂
  let eCl := coneMinus_intTensorEquiv G (rayClassSModule F H S T)
  let eNabla := coneMinus_intTensorEquiv G (DyadicCone F H S T C)
  let eX := coneMinus_intTensorEquiv G (degreeZeroPlacesModule F H ∅ S)
  have he_nat {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      (φ : M →ₗ[A] N) (z : A₂ ⊗[A] M) :
      coneMinus_intTensorEquiv G N ((φ.baseChange A₂) z) =
        ((φ.restrictScalars ℤ).rTensor ℤ_[2]) (coneMinus_intTensorEquiv G M z) :=
    coneMinus_intTensorEquiv_baseChange G φ z
  have hf₂_inj : Function.Injective f₂ := by
    intro x₁ x₂ hx
    apply eCl.injective
    apply Module.Flat.rTensor_preserves_injective_linearMap (f.restrictScalars ℤ)
      (coneIncl_injective F H S T hST C)
    rw [← he_nat f x₁, ← he_nat f x₂, hx]
  have hfg₂ : Function.Exact f₂ g₂ := by
    intro y
    constructor
    · intro hy
      have hy' : ((g.restrictScalars ℤ).rTensor ℤ_[2]) (eNabla y) = 0 := by
        rw [← he_nat g y, hy, map_zero]
      obtain ⟨x₀, hx₀⟩ := (Module.Flat.rTensor_exact (R := ℤ) ℤ_[2]
        (f := f.restrictScalars ℤ) (g := g.restrictScalars ℤ) (coneExact F H S T C) (eNabla y)).mp hy'
      refine ⟨eCl.symm x₀, eNabla.injective ?_⟩
      rw [he_nat f, eCl.apply_symm_apply, hx₀]
    · rintro ⟨x, rfl⟩
      have hgfc : (g.restrictScalars ℤ).comp (f.restrictScalars ℤ) = 0 := by
        ext m; exact (coneExact F H S T C _).mpr ⟨m, rfl⟩
      apply eX.injective
      change eX (g₂ (f₂ x)) = 0
      rw [he_nat g, he_nat f, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hgfc,
        LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hker_tmul (P : Type) [AddCommGroup P] [Module A₂ P] (y : P) :
      (1 : R₂) ⊗ₜ[A₂] y = 0 ↔ ∃ z : P, u • z = y := by
    let mkₐ : A₂ →ₗ[A₂] R₂ := (Ideal.Quotient.mkₐ A₂ I).toLinearMap
    let mulU : A₂ →ₗ[A₂] A₂ := LinearMap.lsmul A₂ A₂ u
    have hex : Function.Exact mulU mkₐ := fun r ↦ by
      change (Ideal.Quotient.mk I) r = 0 ↔ ∃ s : A₂, u * s = r
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      simp only [dvd_iff_exists_eq_mul_left, mul_comm, eq_comm]
    have hrex := _root_.rTensor_exact P hex Ideal.Quotient.mk_surjective
    have h1 : (1 : R₂) ⊗ₜ[A₂] y = (mkₐ.rTensor P) ((TensorProduct.lid A₂ P).symm y) := rfl
    rw [h1, hrex]
    constructor
    · rintro ⟨t, ht⟩
      have hmul : ∀ s : A₂ ⊗[A₂] P, ∃ z : P, (TensorProduct.lid A₂ P) ((mulU.rTensor P) s) = u • z := by
        intro s
        induction s using TensorProduct.inductionOn with
        | tmul a p => exact ⟨a • p, by simp [mulU, smul_smul, mul_comm]⟩
        | add s₁ s₂ h₁ h₂ =>
          obtain ⟨z₁, hz₁⟩ := h₁; obtain ⟨z₂, hz₂⟩ := h₂
          exact ⟨z₁ + z₂, by rw [map_add, map_add, hz₁, hz₂, smul_add]⟩
      obtain ⟨z, hz⟩ := hmul t
      refine ⟨z, ?_⟩
      rw [← hz, ht, LinearEquiv.apply_symm_apply]
    · rintro ⟨z, rfl⟩
      refine ⟨(1 : A₂) ⊗ₜ[A₂] z, ?_⟩
      apply (TensorProduct.lid A₂ P).injective
      simp [mulU]
  have hcancel : Function.Injective (f₂.baseChange R₂) →
      Function.Injective (f.baseChange R₂) := by
    intro h x₁ x₂ hx
    let e₁ := TensorProduct.AlgebraTensorModule.cancelBaseChange A A₂ R₂ R₂ (rayClassSModule F H S T)
    let e₂ := TensorProduct.AlgebraTensorModule.cancelBaseChange A A₂ R₂ R₂ (DyadicCone F H S T C)
    apply e₁.symm.injective; apply h; apply e₂.injective
    have hcomm (x : R₂ ⊗[A₂] (A₂ ⊗[A] rayClassSModule F H S T)) :
        e₂ ((f₂.baseChange R₂) x) = (f.baseChange R₂) (e₁ x) := by
      induction x using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul r t =>
        induction t using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | tmul a m =>
          dsimp only [e₁, e₂, f₂]
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
            TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.baseChange_tmul]
    rw [hcomm, hcomm, e₁.apply_symm_apply, e₁.apply_symm_apply, hx]
  apply hcancel
  rw [injective_iff_map_eq_zero]
  intro xbar hxbar
  have hq_surj : Function.Surjective (fun x : A₂ ⊗[A] rayClassSModule F H S T ↦ (1 : R₂) ⊗ₜ[A₂] x) := by
    intro t
    have h1 := LinearMap.rTensor_surjective (A₂ ⊗[A] rayClassSModule F H S T)
      (show Function.Surjective (Ideal.Quotient.mkₐ A₂ I).toLinearMap from Ideal.Quotient.mk_surjective) t
    obtain ⟨s, hs⟩ := h1
    have hlift_s : ∀ s : A₂ ⊗[A₂] (A₂ ⊗[A] rayClassSModule F H S T),
        (1 : R₂) ⊗ₜ[A₂] (TensorProduct.lid A₂ (A₂ ⊗[A] rayClassSModule F H S T) s) =
          ((Ideal.Quotient.mkₐ A₂ I).toLinearMap.rTensor (A₂ ⊗[A] rayClassSModule F H S T)) s := by
      intro s
      induction s using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => rw [map_add, TensorProduct.tmul_add, h₁, h₂, map_add]
      | tmul a x =>
        erw [TensorProduct.lid_tmul]
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; rfl
    exact ⟨TensorProduct.lid A₂ _ s, (hlift_s s).trans hs⟩
  obtain ⟨x, rfl⟩ := hq_surj xbar
  have hfx0 : (1 : R₂) ⊗ₜ[A₂] (f₂ x) = 0 := by simpa [f₂] using hxbar
  obtain ⟨y, hy⟩ := (hker_tmul _ (f₂ x)).mp hfx0
  let z := g₂ y
  have huz : u • z = 0 := by
    have hgfu : g₂ (u • y) = u • g₂ y := map_smul g₂ u y
    rw [← hgfu, hy]
    exact (hfg₂ _).mpr ⟨x, rfl⟩
  have hlift : ∃ y' : A₂ ⊗[A] DyadicCone F H S T C, g₂ y' = z ∧ u • y' = 0 :=
    coneMinus_exists_lift F H S T C hfix z huz
  obtain ⟨y', hy'g, hy'u⟩ := hlift
  have hy_ker : g₂ (y - y') = 0 := by rw [map_sub, hy'g, sub_self]
  obtain ⟨x', hx'⟩ := (hfg₂ _).mp hy_ker
  have hx_eq : x = u • x' := hf₂_inj <| by
    rw [map_smul, hx', smul_sub, hy'u, sub_zero, hy]
  change (1 : R₂) ⊗ₜ[A₂] x = 0
  rw [hx_eq, ← TensorProduct.smul_tmul]
  have hu0 : (u • (1 : R₂)) = 0 := by
    change Ideal.Quotient.mk I u * 1 = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [hu0, TensorProduct.zero_tmul]

end MinusExactness

end Lib.BrumerStark.DyadicRW
