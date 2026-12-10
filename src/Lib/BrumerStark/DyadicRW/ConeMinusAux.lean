module

public import Lib.BrumerStark.DyadicRW.ConeMinusIndep
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Flat.Basic
import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SplittingModule

/-!
# Base-Change Helpers for the Minus Part of `DyadicCone`

`ℤ_2[G] ⊗_{ℤ[G]} M ≃ M ⊗_ℤ ℤ_2` and `(P →₀ ℤ) ⊗ ℤ_2 ≃ (P →₀ ℤ_2)`.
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

lemma coneMinus_flat_int_padicInt2 : Module.Flat ℤ ℤ_[2] := by
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr (eq_bot_iff.mpr fun x hx ↦ ?_)
  obtain ⟨⟨a, ha⟩, hax⟩ := hx
  have hmul : (a : ℤ_[2]) * x = 0 := by simpa [zsmul_eq_mul] using hax
  exact (mul_eq_zero.mp hmul).resolve_left (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero ha))

def coneMinus_intTensorEquiv (G : Type) [CommGroup G] (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] :
    (MonoidAlgebra ℤ_[2] G ⊗[MonoidAlgebra ℤ G] M) ≃ₗ[ℤ] (M ⊗[ℤ] ℤ_[2]) := by
  let A := MonoidAlgebra ℤ G
  let A₂ := MonoidAlgebra ℤ_[2] G
  let term (g : G) (a : ℤ_[2]) : M →ₗ[A] (M ⊗[ℤ] ℤ_[2]) :=
    { toFun := fun m ↦ (MonoidAlgebra.single g (1 : ℤ) • m) ⊗ₜ[ℤ] a
      map_add' := fun _ _ ↦ by rw [smul_add, TensorProduct.add_tmul]
      map_smul' := fun s m ↦ by
        simp only [RingHom.id_apply, TensorProduct.smul_tmul']
        congr 1; rw [smul_smul, mul_comm, ← smul_smul] }
  let L_add : A₂ →+ (M →ₗ[A] (M ⊗[ℤ] ℤ_[2])) :=
    { toFun := fun r ↦ (MonoidAlgebra.coeffAddEquiv r).sum term
      map_zero' := by simp
      map_add' := fun r₁ r₂ ↦ by
        rw [map_add]
        exact Finsupp.sum_add_index' (fun _ ↦ by ext; simp [term])
          (fun _ _ _ ↦ by ext m; simp [term, TensorProduct.tmul_add]) }
  let L : A₂ →ₗ[A] (M →ₗ[A] (M ⊗[ℤ] ℤ_[2])) :=
    { toFun := L_add
      map_add' := L_add.map_add
      map_smul' := fun s r ↦ by
        simp only [RingHom.id_apply]
        induction s using MonoidAlgebra.induction_linear with
        | zero => simp [L_add]
        | add s₁ s₂ h₁ h₂ => rw [add_smul, L_add.map_add, h₁, h₂, add_smul]
        | single h c =>
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp [L_add]
          | add r₁ r₂ h₁ h₂ => rw [smul_add, L_add.map_add, h₁, h₂, L_add.map_add, smul_add]
          | single g a =>
            ext m
            have hsm : (MonoidAlgebra.single h c : A) • (MonoidAlgebra.single g a : A₂) =
                MonoidAlgebra.single (h * g) ((c : ℤ_[2]) * a) := by
              rw [Algebra.smul_def]
              change MonoidAlgebra.mapRingHom G (algebraMap ℤ ℤ_[2]) (MonoidAlgebra.single h c) *
                MonoidAlgebra.single g a = _
              rw [MonoidAlgebra.mapRingHom_single, eq_intCast, MonoidAlgebra.single_mul_single]
            have hc1 : MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single (h * g) ((c : ℤ_[2]) * a)) =
                Finsupp.single (h * g) ((c : ℤ_[2]) * a) := by
              ext k; simp [MonoidAlgebra.coeff_single]
            have hc2 : MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single g a) = Finsupp.single g a := by
              ext k; simp [MonoidAlgebra.coeff_single]
            dsimp only [L_add, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [hsm, hc1, hc2, Finsupp.sum_single_index (by ext; simp [term]),
              Finsupp.sum_single_index (by ext; simp [term])]
            simp only [term, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
              TensorProduct.smul_tmul']
            rw [show (c : ℤ_[2]) * a = c • a from (zsmul_eq_mul a c).symm, ← TensorProduct.smul_tmul]
            congr 1
            rw [smul_smul, MonoidAlgebra.single_mul_single, mul_one, ← smul_assoc,
              MonoidAlgebra.smul_single, smul_eq_mul, mul_one] }
  let toFun : (A₂ ⊗[A] M) →ₗ[ℤ] (M ⊗[ℤ] ℤ_[2]) := (TensorProduct.lift L).restrictScalars ℤ
  let invFun : (M ⊗[ℤ] ℤ_[2]) →ₗ[ℤ] (A₂ ⊗[A] M) :=
    TensorProduct.lift
      { toFun := fun m ↦
          { toFun := fun a ↦ (MonoidAlgebra.single (1 : G) a) ⊗ₜ[A] m
            map_add' := fun a b ↦ by rw [MonoidAlgebra.single_add, TensorProduct.add_tmul]
            map_smul' := fun n a ↦ by
              simp only [RingHom.id_apply, zsmul_eq_mul]
              rw [show (n : ℤ_[2]) * a = n • a from (zsmul_eq_mul a n).symm,
                ← MonoidAlgebra.smul_single, TensorProduct.smul_tmul'] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.tmul_add _ _ _
        map_smul' := fun n m ↦ LinearMap.ext fun a ↦ by
          simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
  exact
    { toFun := toFun
      invFun := invFun
      map_add' := toFun.map_add
      map_smul' := toFun.map_smul
      left_inv := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r m =>
          induction r using MonoidAlgebra.induction_linear with
          | zero => simp
          | add r₁ r₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
          | single g a =>
            have hc2 : MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single g a) = Finsupp.single g a := by
              ext k; simp [MonoidAlgebra.coeff_single]
            dsimp only [toFun, invFun, LinearMap.coe_restrictScalars]
            erw [TensorProduct.lift.tmul]
            dsimp only [L, L_add, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [hc2, Finsupp.sum_single_index (by ext; simp [term])]
            dsimp only [term, LinearMap.coe_mk, AddHom.coe_mk]
            erw [TensorProduct.lift.tmul]
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            change (MonoidAlgebra.single (1 : G) a) ⊗ₜ[A] ((MonoidAlgebra.single g (1 : ℤ) : A) • m) = _
            rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
            change (MonoidAlgebra.single (1 : G) a *
              MonoidAlgebra.mapRingHom G (algebraMap ℤ ℤ_[2]) (MonoidAlgebra.single g 1)) ⊗ₜ[A] m = _
            rw [MonoidAlgebra.mapRingHom_single, map_one, MonoidAlgebra.single_mul_single, one_mul, mul_one]
        | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      right_inv := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul m a =>
          have hc1 : MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single (1 : G) a) =
              Finsupp.single (1 : G) a := by ext k; simp [MonoidAlgebra.coeff_single]
          dsimp only [invFun, toFun, LinearMap.coe_restrictScalars]
          erw [TensorProduct.lift.tmul]
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          change ((MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single (1 : G) a)).sum term) m = m ⊗ₜ[ℤ] a
          rw [hc1, Finsupp.sum_single_index (by ext; simp [term])]
          dsimp only [term, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← MonoidAlgebra.one_def, one_smul]
        | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂] }

lemma coneMinus_intTensorEquiv_tmul (G : Type) [CommGroup G] (M : Type) [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] (g : G) (a : ℤ_[2]) (m : M) :
    coneMinus_intTensorEquiv G M ((MonoidAlgebra.single g a) ⊗ₜ m) = (MonoidAlgebra.single g (1 : ℤ) • m) ⊗ₜ a := by
  have hc2 : MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single g a) = Finsupp.single g a := by
    ext k; simp [MonoidAlgebra.coeff_single]
  dsimp only [coneMinus_intTensorEquiv, LinearEquiv.coe_mk, LinearMap.coe_restrictScalars]
  erw [TensorProduct.lift.tmul]
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hc2, Finsupp.sum_single_index (by ext; simp)]
  rfl

lemma coneMinus_intTensorEquiv_baseChange (G : Type) [CommGroup G] {M N : Type} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] [AddCommGroup N] [Module (MonoidAlgebra ℤ G) N]
    (φ : M →ₗ[MonoidAlgebra ℤ G] N) (z : MonoidAlgebra ℤ_[2] G ⊗[MonoidAlgebra ℤ G] M) :
    coneMinus_intTensorEquiv G N ((φ.baseChange (MonoidAlgebra ℤ_[2] G)) z) =
      ((φ.restrictScalars ℤ).rTensor ℤ_[2]) (coneMinus_intTensorEquiv G M z) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | tmul r m =>
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, h₁, h₂]
    | single γ a =>
      rw [LinearMap.baseChange_tmul, coneMinus_intTensorEquiv_tmul, coneMinus_intTensorEquiv_tmul, LinearMap.rTensor_tmul]
      congr 1; exact (map_smul φ (MonoidAlgebra.single γ (1 : ℤ)) m).symm

def coneMinus_finsuppPadicEquiv (P : Type*) : ((P →₀ ℤ) ⊗[ℤ] ℤ_[2]) ≃ₗ[ℤ] (P →₀ ℤ_[2]) :=
  let toFun : ((P →₀ ℤ) ⊗[ℤ] ℤ_[2]) →ₗ[ℤ] (P →₀ ℤ_[2]) :=
    TensorProduct.lift
      { toFun := fun f ↦
          { toFun := fun a ↦ f.mapRange (fun n : ℤ ↦ (n : ℤ_[2]) * a) (by simp)
            map_add' := fun a b ↦ Finsupp.ext fun p ↦ by simp [mul_add]
            map_smul' := fun n a ↦ Finsupp.ext fun p ↦ by
              simp only [RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply,
                Finsupp.mapRange_apply, zsmul_eq_mul]; ring }
        map_add' := fun f₁ f₂ ↦ LinearMap.ext fun a ↦ Finsupp.ext fun p ↦ by simp [add_mul]
        map_smul' := fun n f ↦ LinearMap.ext fun a ↦ Finsupp.ext fun p ↦ by
          change (((n • f : P →₀ ℤ) p : ℤ_[2]) * a) = n • ((f p : ℤ_[2]) * a)
          simp only [Finsupp.smul_apply, zsmul_eq_mul]; push_cast; ring }
  let invFun : (P →₀ ℤ_[2]) →ₗ[ℤ] ((P →₀ ℤ) ⊗[ℤ] ℤ_[2]) :=
    Finsupp.lsum ℤ fun p ↦
      { toFun := fun a ↦ (Finsupp.single p (1 : ℤ)) ⊗ₜ[ℤ] a
        map_add' := fun a b ↦ TensorProduct.tmul_add _ _ _
        map_smul' := fun n a ↦ by
          simp only [RingHom.id_apply, zsmul_eq_mul]
          rw [show (n : ℤ_[2]) * a = n • a from (zsmul_eq_mul a n).symm, TensorProduct.tmul_smul] }
  { toFun := toFun
    invFun := invFun
    map_add' := toFun.map_add
    map_smul' := toFun.map_smul
    left_inv := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul f a =>
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ h₁ h₂ => rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]
        | single p n =>
          dsimp only [toFun, invFun]
          erw [TensorProduct.lift.tmul]
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finsupp.mapRange_single, Finsupp.lsum_single]
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [show (n : ℤ_[2]) * a = n • a from (zsmul_eq_mul a n).symm,
            ← TensorProduct.smul_tmul, Finsupp.smul_single, smul_eq_mul, mul_one]
      | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    right_inv := fun g ↦ by
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | single p a =>
        dsimp only [toFun, invFun]
        rw [Finsupp.lsum_single]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        erw [TensorProduct.lift.tmul]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finsupp.mapRange_single, Int.cast_one, one_mul] }

end MinusExactness

end Lib.BrumerStark.DyadicRW
