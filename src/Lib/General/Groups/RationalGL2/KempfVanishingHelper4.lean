module

public import Lib.General.Groups.RationalGL2.KempfVanishingHelper1
public import Lib.General.Groups.RationalGL2.KempfVanishingHelper2
public import Lib.General.Groups.RationalGL2.KempfVanishingHelper3
import Mathlib.Tactic.Lemma

/-!
# Equivariance of the transpose of multiplication by `x₀` (for `KempfVanishing`)

Split off from `KempfVanishing` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

namespace KempfVanishingHelper

/-- The transpose of multiplication by `x₀`, as a linear map
`Symⁿ(std)∨ → Symⁿ⁻¹(std)∨ ⊗ χ(-1, 0)`. -/
noncomputable abbrev sdGLin (n : ℕ) (hn : 1 ≤ n) :
    (resB R).obj (dualG R (symPowStd R n)) →ₗ[R]
      tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0) :=
  (TensorProduct.rid R (Module.Dual R (symPowStd R (n - 1)))).symm.toLinearMap ∘ₗ
    (sdMulX0 R n hn).dualMap

lemma sdGLin_coact (n : ℕ) (hn : 1 ≤ n) :
    TensorProduct.map (sdGLin R n hn) LinearMap.id ∘ₗ
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (dualG R (symPowStd R n))) =
    TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0)) ∘ₗ
      (sdGLin R n hn) := by
  let mulX0 : symPowStd R (n - 1) →ₗ[R] symPowStd R n := sdMulX0 R n hn
  let gLin : (resB R).obj (dualG R (symPowStd R n)) →ₗ[R]
      tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0) :=
    (TensorProduct.rid R (Module.Dual R (symPowStd R (n - 1)))).symm.toLinearMap ∘ₗ mulX0.dualMap
  have hmulX0_coact (x : symPowStd R (n - 1)) :
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
          ((mulX0 x : symPowStd R n) : (resB R).obj (symPowStd R n)) =
        TensorProduct.map mulX0 (LinearMap.mulRight R (weightChar R 1 0 : OB R))
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R (n - 1)))
            (x : (resB R).obj (symPowStd R (n - 1)))) :=
    sdMulX0_coact R n hn x
  change TensorProduct.map gLin LinearMap.id ∘ₗ
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (dualG R (symPowStd R n))) =
    TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0)) ∘ₗ
      gLin
  refine LinearMap.ext fun (φ : (resB R).obj (dualG R (symPowStd R n))) ↦ ?_
  let φ' : Module.Dual R (symPowStd R n) := φ
  let gLin' : Module.Dual R (symPowStd R n) →ₗ[R] Module.Dual R (symPowStd R (n - 1)) ⊗[R] R := gLin
  let ridR : ((tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0)) ⊗[R] OB R) ≃ₗ[R]
      (Module.Dual R (symPowStd R (n - 1)) ⊗[R] OB R) :=
    (TensorProduct.rid R (Module.Dual R (symPowStd R (n - 1)))).rTensor (OB R)
  let ridR' : ((Module.Dual R (symPowStd R (n - 1)) ⊗[R] R) ⊗[R] OB R) ≃ₗ[R]
      (Module.Dual R (symPowStd R (n - 1)) ⊗[R] OB R) :=
    (TensorProduct.rid R (Module.Dual R (symPowStd R (n - 1)))).rTensor (OB R)
  apply ridR.injective
  apply (dualTensorHomEquiv R (symPowStd R (n - 1)) (OB R)).injective
  refine LinearMap.ext fun x ↦ ?_
  change dualTensorHom R (symPowStd R (n - 1)) (OB R)
      (ridR (TensorProduct.map gLin LinearMap.id (TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := (resB R).obj (dualG R (symPowStd R n))) φ))) x =
    dualTensorHom R (symPowStd R (n - 1)) (OB R)
      (ridR (TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0))
        (gLin φ))) x
  have hL : dualTensorHom R (symPowStd R (n - 1)) (OB R)
      (ridR (TensorProduct.map gLin LinearMap.id (TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := (resB R).obj (dualG R (symPowStd R n))) φ))) x =
      HopfAlgebra.antipode R (TensorProduct.lid R (OB R) ((φ'.rTensor (OB R))
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n))
          (mulX0 x)))) := by
    have h1 : ∀ z : Module.Dual R (symPowStd R n) ⊗[R] OB R,
        dualTensorHom R (symPowStd R (n - 1)) (OB R)
          (ridR' (TensorProduct.map gLin' LinearMap.id z)) x =
        dualTensorHom R (symPowStd R n) (OB R) z (mulX0 x) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add _ _ hx hy =>
        simp only [map_add, LinearMap.add_apply]
        rw [hx, hy]
      | tmul ψ b =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        change dualTensorHom R (symPowStd R (n - 1)) (OB R)
            ((TensorProduct.rid R _).rTensor (OB R)
              (((TensorProduct.rid R _).symm (ψ ∘ₗ mulX0)) ⊗ₜ[R] b)) x =
          dualTensorHom R (symPowStd R n) (OB R) (ψ ⊗ₜ[R] b) (mulX0 x)
        rw [LinearEquiv.rTensor_tmul, LinearEquiv.apply_symm_apply,
          dualTensorHom_apply, dualTensorHom_apply]; rfl
    let cφ : Module.Dual R (symPowStd R n) ⊗[R] OB R :=
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (dualG R (symPowStd R n))) φ
    change dualTensorHom R (symPowStd R (n - 1)) (OB R)
        (ridR' (TensorProduct.map gLin' LinearMap.id cφ)) x = _
    rw [h1 cφ]
    exact resB_dualG_coact R φ (mulX0 x)
  have hR : dualTensorHom R (symPowStd R (n - 1)) (OB R)
      (ridR (TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0))
        (gLin φ))) x =
      HopfAlgebra.antipode R (TensorProduct.lid R (OB R)
        (((φ' ∘ₗ mulX0).rTensor (OB R))
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R (n - 1))) x))) *
        (weightChar R (-1) 0 : OB R) := by
    let oneM : charModule R (-1) 0 := (1 : R)
    let ψ₀ : (resB R).obj (dualG R (symPowStd R (n - 1))) := φ' ∘ₗ mulX0
    let cψ : Module.Dual R (symPowStd R (n - 1)) ⊗[R] OB R :=
      TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := (resB R).obj (dualG R (symPowStd R (n - 1)))) ψ₀
    have htc : TauCeti.Comodule.coact (R := R) (C := OB R)
          (M := tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0))
          (gLin φ) =
        TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
          (M := Module.Dual R (symPowStd R (n - 1))) (N := R)
          (cψ ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (weightChar R (-1) 0 : OB R))) := by
      change TauCeti.Comodule.tensorCoact (R := R) (C := OB R)
          (M := (resB R).obj (dualG R (symPowStd R (n - 1)))) (N := charModule R (-1) 0)
          (ψ₀ ⊗ₜ[R] oneM) = _
      rw [TauCeti.Comodule.tensorCoact_tmul]
      exact congrArg (TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
          (M := Module.Dual R (symPowStd R (n - 1))) (N := R))
        (congrArg (cψ ⊗ₜ[R] ·)
          (TauCeti.Comodule.groupLike_coact_apply (weightChar R (-1) 0) (1 : R)))
    have hmul_z (z : Module.Dual R (symPowStd R (n - 1)) ⊗[R] OB R) :
        dualTensorHom R (symPowStd R (n - 1)) (OB R)
          (ridR' (TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
            (M := Module.Dual R (symPowStd R (n - 1))) (N := R)
            (z ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (weightChar R (-1) 0 : OB R))))) x =
        dualTensorHom R (symPowStd R (n - 1)) (OB R) z x * (weightChar R (-1) 0 : OB R) := by
      induction z using TensorProduct.inductionOn with
      | add u v hx hy =>
        rw [TensorProduct.add_tmul]
        simp only [map_add, LinearMap.add_apply]
        rw [hx, hy, add_mul]
      | tmul ψ b =>
        rw [TauCeti.Comodule.tensorCombine_tmul_tmul]
        have hrid : ridR' ((ψ ⊗ₜ[R] (1 : R)) ⊗ₜ[R] (b * (weightChar R (-1) 0 : OB R))) =
            ψ ⊗ₜ[R] (b * (weightChar R (-1) 0 : OB R)) := by
          simp [ridR', one_smul]
        rw [hrid, dualTensorHom_apply, dualTensorHom_apply, smul_mul_assoc]
    change dualTensorHom R (symPowStd R (n - 1)) (OB R)
        (ridR' (TauCeti.Comodule.coact (R := R) (C := OB R)
          (M := tensorB R ((resB R).obj (dualG R (symPowStd R (n - 1)))) (charModule R (-1) 0))
          (gLin φ))) x = _
    rw [htc, hmul_z cψ]
    exact congrArg (· * (weightChar R (-1) 0 : OB R)) (resB_dualG_coact R ψ₀ x)
  rw [hL, hR, hmulX0_coact]
  let cx : symPowStd R (n - 1) ⊗[R] OB R :=
    TauCeti.Comodule.coact (R := R) (C := OB R)
      (M := (resB R).obj (symPowStd R (n - 1))) (x : (resB R).obj (symPowStd R (n - 1)))
  change HopfAlgebra.antipode R (TensorProduct.lid R (OB R) ((φ'.rTensor (OB R))
      (TensorProduct.map mulX0 (LinearMap.mulRight R (weightChar R 1 0 : OB R)) cx))) =
    HopfAlgebra.antipode R (TensorProduct.lid R (OB R) (((φ' ∘ₗ mulX0).rTensor (OB R)) cx)) *
      (weightChar R (-1) 0 : OB R)
  induction cx using TensorProduct.inductionOn with
  | add _ _ hx hy =>
    simp only [map_add]
    rw [hx, hy, add_mul]
  | tmul u b =>
    rw [TensorProduct.map_tmul, LinearMap.mulRight_apply, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      LinearMap.comp_apply, map_smul, map_smul,
      HopfAlgebra.antipode_mul_distrib, antipode_weightChar, neg_zero, smul_mul_assoc]

end KempfVanishingHelper

end RationalGL2
