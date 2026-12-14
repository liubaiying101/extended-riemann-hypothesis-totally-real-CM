module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper1
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper6
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Closure properties of `B`-equivariant `R_poly`-linear maps

`B`-equivariant maps `R_poly ⊗ M → R_poly ⊗ N` form an additive subgroup, are closed under
composition, contain the maps `R_poly ⊗ g` induced by morphisms of `B`-modules, and are stable
under tensoring over `R_poly` with a further `B`-module on either side.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

lemma isBEquivRPoly_add {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    {f g : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N}
    (hf : IsBEquivRPoly sh M N f) (hg : IsBEquivRPoly sh M N g) :
    IsBEquivRPoly sh M N (f + g) := by
  rw [IsBEquivRPoly, IsBEquivPoly] at hf hg ⊢
  rw [rPolyRestrict_add, mapCoactB_add, LinearMap.add_comp, LinearMap.comp_add, hf, hg]

lemma isBEquivRPoly_neg {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    {f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N}
    (hf : IsBEquivRPoly sh M N f) :
    IsBEquivRPoly sh M N (-f) := by
  rw [IsBEquivRPoly, IsBEquivPoly] at hf ⊢
  rw [rPolyRestrict_neg, mapCoactB_neg, LinearMap.neg_comp, LinearMap.comp_neg, hf]

/-- Integer multiples of a `B`-equivariant map are `B`-equivariant, since such maps are closed
under sums and negation. -/
lemma isBEquivRPoly_zsmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (c : ℤ) {f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N}
    (hf : IsBEquivRPoly sh M N f) :
    IsBEquivRPoly sh M N (c • f) := by
  induction c using Int.induction_on with
  | zero =>
    rw [zero_zsmul]
    exact isBEquivRPoly_zero sh M N
  | succ n ih =>
    rw [add_zsmul, one_zsmul]
    exact isBEquivRPoly_add ih hf
  | pred n ih =>
    rw [sub_zsmul, one_zsmul]
    exact isBEquivRPoly_add ih (isBEquivRPoly_neg hf)

lemma isBEquivRPoly_sum {sh : MatrixShape} {M N : RationalGL2.BMod ℤ} {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (f : ι → (RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N))
    (hf : ∀ i ∈ s, IsBEquivRPoly sh M N (f i)) :
    IsBEquivRPoly sh M N (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [isBEquivRPoly_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBEquivRPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma isBEquivRPoly_comp {sh : MatrixShape} {M N P : RationalGL2.BMod ℤ}
    {f : RPolyTensor sh N →ₗ[RPoly sh] RPolyTensor sh P}
    {g : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N}
    (hf : IsBEquivRPoly sh N P f) (hg : IsBEquivRPoly sh M N g) :
    IsBEquivRPoly sh M P (f.comp g) := by
  rw [IsBEquivRPoly, IsBEquivPoly] at hf hg ⊢
  rw [rPolyRestrict_comp, mapCoactB_comp, LinearMap.comp_assoc, hg, ← LinearMap.comp_assoc, hf,
    LinearMap.comp_assoc]

/-- An `R_poly`-linear map that agrees with a morphism of `B`-modules is `B`-equivariant. -/
lemma isBEquivRPoly_of_bHom {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (g : RationalGL2.tensorB ℤ (RPolyBMod sh) M ⟶ RationalGL2.tensorB ℤ (RPolyBMod sh) N)
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N)
    (hfg : ∀ x, f x = RationalGL2.toBLinearMap ℤ g x) :
    IsBEquivRPoly sh M N f := by
  have hl : rPolyRestrict f = RationalGL2.toBLinearMap ℤ g := LinearMap.ext hfg
  rw [IsBEquivRPoly, IsBEquivPoly, hl]
  exact bHom_map_coactB g

lemma isBEquivRPoly_of_map {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (g : M ⟶ N) : IsBEquivRPoly sh M N (rPolyTensorMap sh g) := by
  refine isBEquivRPoly_of_bHom (tensorBMap ℤ (𝟙 (RPolyBMod sh)) g) (rPolyTensorMap sh g)
    fun x ↦ ?_
  induction x using rPolyTensor_induction with
  | htmul p m => exact rPolyTensorMap_tmul g p m
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]

/-- On tensors `w ⊗ (1 ⊗ b)`, the inverse of `rPolyTensorTensorEquiv` is the associator
`(R_poly ⊗ A) ⊗ B ≅ R_poly ⊗ (A ⊗ B)` of `B`-modules. -/
lemma rPolyTensorTensorEquiv_symm_tmul_one {sh : MatrixShape} (A B : RationalGL2.BMod ℤ)
    (w : RPolyTensor sh A) (b : B) :
    (rPolyTensorTensorEquiv sh A B).symm (w ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b) =
      RationalGL2.toBLinearMap ℤ (tensorBAssoc ℤ (RPolyBMod sh) A B).hom (w ⊗ₜ[ℤ] b) := by
  induction w using rPolyTensor_induction with
  | htmul q a =>
    rw [rPolyTensorTensorEquiv_symm_tmul, mul_one]
    rfl
  | hadd w₁ w₂ hw₁ hw₂ =>
    rw [TensorProduct.add_tmul, map_add, hw₁, hw₂, TensorProduct.add_tmul]
    exact ((RationalGL2.toBLinearMap ℤ (tensorBAssoc ℤ (RPolyBMod sh) A B).hom).map_add _ _).symm

lemma isBEquivRPoly_tensor_left {sh : MatrixShape} {A A' B : RationalGL2.BMod ℤ}
    {f : RPolyTensor sh A →ₗ[RPoly sh] RPolyTensor sh A'}
    (hf : IsBEquivRPoly sh A A' f) :
    IsBEquivRPoly sh (RationalGL2.tensorB ℤ A B) (RationalGL2.tensorB ℤ A' B)
      ((rPolyTensorTensorEquiv sh A' B).symm.toLinearMap.comp
        ((TensorProduct.map f LinearMap.id).comp
          (rPolyTensorTensorEquiv sh A B).toLinearMap)) := by
  let hB : RationalGL2.tensorB ℤ (RPolyBMod sh) (RationalGL2.tensorB ℤ A B) ⟶
      RationalGL2.tensorB ℤ (RPolyBMod sh) (RationalGL2.tensorB ℤ A' B) :=
    (tensorBAssoc ℤ (RPolyBMod sh) A B).inv ≫
      TauCeti.Comodule.Hom.tensorMap (mkRPolyBHom sh f hf) (𝟙 B) ≫
        (tensorBAssoc ℤ (RPolyBMod sh) A' B).hom
  refine isBEquivRPoly_of_bHom hB _ fun y ↦ ?_
  induction y using rPolyTensor_induction with
  | htmul p z =>
    induction z using tensorB_induction with
    | tmul a b =>
      have hR : RationalGL2.toBLinearMap ℤ hB (rPolyTensorTmul p (a ⊗ₜ[ℤ] b)) =
          RationalGL2.toBLinearMap ℤ (tensorBAssoc ℤ (RPolyBMod sh) A' B).hom
            (f (rPolyTensorTmul p a) ⊗ₜ[ℤ] b) := rfl
      rw [hR, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, rPolyTensorTensorEquiv_apply_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply]
      exact rPolyTensorTensorEquiv_symm_tmul_one A' B (f (rPolyTensorTmul p a)) b
    | add z₁ z₂ hz₁ hz₂ => rw [rPolyTensorTmul_add, map_add, map_add, hz₁, hz₂]
  | hadd u v hu hv => rw [map_add, map_add, hu, hv]

lemma isBEquivRPoly_tensor_right {sh : MatrixShape} {A B B' : RationalGL2.BMod ℤ}
    {g : RPolyTensor sh B →ₗ[RPoly sh] RPolyTensor sh B'}
    (hg : IsBEquivRPoly sh B B' g) :
    IsBEquivRPoly sh (RationalGL2.tensorB ℤ A B) (RationalGL2.tensorB ℤ A B')
      ((rPolyTensorTensorEquiv sh A B').symm.toLinearMap.comp
        ((TensorProduct.map LinearMap.id g).comp
          (rPolyTensorTensorEquiv sh A B).toLinearMap)) := by
  -- Conjugating by the swaps `A ⊗ B ≅ B ⊗ A` reduces to `isBEquivRPoly_tensor_left`.
  let sw1 := rPolyTensorMap sh (tensorBComm ℤ A B).hom
  let sw2 := rPolyTensorMap sh (tensorBComm ℤ B' A).hom
  let leftG : RPolyTensor sh (RationalGL2.tensorB ℤ B A) →ₗ[RPoly sh]
      RPolyTensor sh (RationalGL2.tensorB ℤ B' A) :=
    (rPolyTensorTensorEquiv sh B' A).symm.toLinearMap.comp
      ((TensorProduct.map g LinearMap.id).comp
        (rPolyTensorTensorEquiv sh B A).toLinearMap)
  have hstep (p : RPoly sh) (a : A) (w : RPolyTensor sh B') :
      (rPolyTensorTensorEquiv sh A B').symm (rPolyTensorTmul p a ⊗ₜ[RPoly sh] w) =
        sw2 ((rPolyTensorTensorEquiv sh B' A).symm
          ((p • w) ⊗ₜ[RPoly sh] rPolyTensorTmul 1 a)) := by
    induction w using rPolyTensor_induction with
    | htmul q b' =>
      rw [rPolyTensor_smul_tmul, rPolyTensorTensorEquiv_symm_tmul,
        rPolyTensorTensorEquiv_symm_tmul, mul_one]
      exact (rPolyTensorMap_tmul (tensorBComm ℤ B' A).hom (p * q) (b' ⊗ₜ[ℤ] a)).symm
    | hadd w₁ w₂ hw₁ hw₂ =>
      rw [TensorProduct.tmul_add, smul_add, TensorProduct.add_tmul,
        map_add, map_add, map_add, hw₁, hw₂]
  have heq :
      ((rPolyTensorTensorEquiv sh A B').symm.toLinearMap.comp
          ((TensorProduct.map LinearMap.id g).comp
            (rPolyTensorTensorEquiv sh A B).toLinearMap)) =
        sw2.comp (leftG.comp sw1) := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using rPolyTensor_induction with
    | htmul p z =>
      induction z using tensorB_induction with
      | tmul a b =>
        have hsw1 : sw1 (rPolyTensorTmul p (a ⊗ₜ[ℤ] b)) = rPolyTensorTmul p (b ⊗ₜ[ℤ] a) :=
          rPolyTensorMap_tmul (tensorBComm ℤ A B).hom p (a ⊗ₜ[ℤ] b)
        have gp : g (rPolyTensorTmul p b) = p • g (rPolyTensorTmul 1 b) := by
          rw [← g.map_smul, rPolyTensor_smul_tmul, mul_one]
        simp only [leftG, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [rPolyTensorTensorEquiv_apply_tmul, hsw1, rPolyTensorTensorEquiv_apply_tmul,
          TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.id_apply, gp]
        exact hstep p a (g (rPolyTensorTmul 1 b))
      | add z₁ z₂ hz₁ hz₂ => rw [rPolyTensorTmul_add, map_add, map_add, hz₁, hz₂]
    | hadd u v hu hv => rw [map_add, map_add, hu, hv]
  exact isBEquivRPoly_congr heq.symm
    (isBEquivRPoly_comp (isBEquivRPoly_of_map _)
      (isBEquivRPoly_comp (isBEquivRPoly_tensor_left hg) (isBEquivRPoly_of_map _)))

lemma borelCohomology_subsingleton_of_iso {M N : RationalGL2.BMod ℤ}
    (e : M ≅ N) {i : ℕ}
    (h : Subsingleton (RationalGL2.borelCohomology ℤ N i)) :
    Subsingleton (RationalGL2.borelCohomology ℤ M i) := by
  have : Subsingleton ↑((TauCeti.Comodule.Cohomology.cohomologyFunctor ℤ
      (RationalGL2.OB ℤ) i).obj N) := h
  exact ((TauCeti.Comodule.Cohomology.cohomologyFunctor ℤ (RationalGL2.OB ℤ) i).mapIso
    e).toLinearEquiv.injective.subsingleton

lemma tensorB_ext {R : Type} [CommRing R] {A B P : RationalGL2.BMod R}
    {f g : RationalGL2.tensorB R A B ⟶ P}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ[R] b) = g (a ⊗ₜ[R] b)) : f = g := by
  refine extBHom fun x ↦ ?_
  induction x using tensorB_induction with
  | tmul a b => exact h a b
  | add u v hu hv => rw [map_add, map_add, hu, hv]

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
