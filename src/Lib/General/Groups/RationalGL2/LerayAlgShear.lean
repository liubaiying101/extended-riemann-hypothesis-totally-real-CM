module

public import Lib.General.Groups.RationalGL2.BorelSchemeBridge
import Mathlib.Tactic.Lemma

/-!
# Frobenius unit isomorphism `V ≅ Ind_B^{GL₂}(V|_B)` for flat `V`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

noncomputable def algShear {V : GL2Mod R} {A : Type u} [Ring A] [Algebra R A]
    (α : OGL2 R →ₐ[R] A) (φ : OGL2 R →ₗ[R] OGL2 R) : V ⊗[R] A →ₗ[R] V ⊗[R] A :=
  (LinearMap.mul' R A).lTensor V ∘ₗ (TensorProduct.assoc R V A A).toLinearMap ∘ₗ
    ((α.toLinearMap ∘ₗ φ).lTensor V).rTensor A ∘ₗ
    (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V)).rTensor A

lemma algShear_tmul {V : GL2Mod R} {A : Type u} [Ring A] [Algebra R A]
    (α : OGL2 R →ₐ[R] A) (φ : OGL2 R →ₗ[R] OGL2 R) (v : V) (a : A) :
    algShear R (V := V) α φ (v ⊗ₜ[R] a) =
      (((LinearMap.mul R A).flip a ∘ₗ α.toLinearMap ∘ₗ φ).lTensor V)
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v) := by
  simp only [algShear, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  induction TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v using
      TensorProduct.inductionOn with
  | tmul v' c => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

lemma algShear_lTensor {V : GL2Mod R} {A : Type u} [Ring A] [Algebra R A]
    (α : OGL2 R →ₐ[R] A) (ψ : OGL2 R →ₗ[R] OGL2 R) (β : OGL2 R →ₗ[R] A) (a : A)
    (z : V ⊗[R] OGL2 R) :
    algShear R (V := V) α ψ ((((LinearMap.mul R A).flip a ∘ₗ β).lTensor V) z) =
      (((LinearMap.mul R A).flip a ∘ₗ LinearMap.mul' R A ∘ₗ
        TensorProduct.map (α.toLinearMap ∘ₗ ψ) β).lTensor V)
        (TensorProduct.assoc R V (OGL2 R) (OGL2 R)
          ((TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V)).rTensor (OGL2 R) z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul v' c =>
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.mul_apply', algShear_tmul, LinearMap.rTensor_tmul]
    induction TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v' using
        TensorProduct.inductionOn with
    | tmul v'' d => simp [mul_assoc]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma algShear_comp {V : GL2Mod R} {A : Type u} [Ring A] [Algebra R A]
    (α : OGL2 R →ₐ[R] A) (ψ φ : OGL2 R →ₗ[R] OGL2 R) :
    algShear R (V := V) α ψ ∘ₗ algShear R (V := V) α φ =
      algShear R (V := V) α
        (LinearMap.mul' R (OGL2 R) ∘ₗ TensorProduct.map ψ φ ∘ₗ Coalgebra.comul) := by
  refine TensorProduct.ext' fun v a ↦ ?_
  rw [LinearMap.comp_apply, algShear_tmul, algShear_lTensor, algShear_tmul]
  have hassoc := LinearMap.congr_fun
    (TauCeti.Comodule.coact_coassoc (R := R) (C := OGL2 R) (M := V)) v
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hassoc
  rw [hassoc, ← LinearMap.lTensor_comp_apply]
  congr 2
  ext x
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply']
  induction Coalgebra.comul (R := R) x using TensorProduct.inductionOn with
  | tmul p q => simp [map_mul]
  | add u v hu hv =>
    simp only [map_add] at hu hv ⊢
    rw [add_mul, hu, hv, ← add_mul]

lemma algShear_counit {V : GL2Mod R} {A : Type u} [Ring A] [Algebra R A]
    (α : OGL2 R →ₐ[R] A) :
    algShear R (V := V) α (Algebra.linearMap R (OGL2 R) ∘ₗ Coalgebra.counit) = LinearMap.id := by
  refine TensorProduct.ext' fun v a ↦ ?_
  have hc : (Coalgebra.counit.lTensor V) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v) =
      v ⊗ₜ[R] (1 : R) := by
    simp [← LinearMap.comp_apply]
  rw [algShear_tmul]
  have h1 : (((LinearMap.mul R A).flip a ∘ₗ α.toLinearMap ∘ₗ
        (Algebra.linearMap R (OGL2 R) ∘ₗ Coalgebra.counit)).lTensor V)
      (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v) =
      ((LinearEquiv.toLinearMap (TensorProduct.rid R V)).rTensor A)
        (((Coalgebra.counit.lTensor V) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v))
          ⊗ₜ[R] a) := by
    induction TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v using
        TensorProduct.inductionOn with
    | tmul v' c =>
      simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
        LinearMap.mul_apply', AlgHom.toLinearMap_apply, Algebra.linearMap_apply,
        Algebra.algebraMap_eq_smul_one, map_smul, map_one, one_mul, LinearMap.rTensor_tmul,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.smul_tmul]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  rw [h1, hc]
  simp

end RationalGL2
