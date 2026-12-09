module

public import Lib.General.Groups.RationalGL2.GL2Monoidal
import Mathlib.Tactic.Lemma

/-!
# Rigid duality adjunction `(- ⊗ P) ⊣ (- ⊗ P∨)` in `GL2Mod R`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

section Duality
attribute [local instance] TauCeti.Comodule.tensor

noncomputable def dualEval (P : GL2Mod R) [Module.Finite R P] [Module.Projective R P] :
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
    tensorGL2 R (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R P)) P ⟶ trivialGL2 R := by
  letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
  letI : TauCeti.Comodule R (OGL2 R) R := TauCeti.Comodule.trivial
  dsimp only [tensorGL2, trivialGL2]
  refine TauCeti.ComoduleCat.ofHom R (OGL2 R)
    ({ toLinearMap := contractLeft R P
       map_coact := LinearMap.ext fun z ↦ ?_ } :
      TauCeti.Comodule.Hom R (OGL2 R) (Module.Dual R P ⊗[R] P) R)
  induction z using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add, h₁, h₂]
  | tmul φ m =>
    apply (TensorProduct.lid R (OGL2 R)).injective
    have h1 (x : Module.Dual R P ⊗[R] OGL2 R) (y : P ⊗[R] OGL2 R) :
        TensorProduct.lid R (OGL2 R) (TensorProduct.map (contractLeft R P) LinearMap.id
          (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R) (x ⊗ₜ[R] y))) =
        LinearMap.mul' R (OGL2 R) (TensorProduct.map (dualTensorHom R P (OGL2 R) x) LinearMap.id y) := by
      induction x using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, map_add, h₁, h₂, TensorProduct.map_add_left, LinearMap.add_apply]
      | tmul ψ a => induction y using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | tmul n b =>
          simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply, contractLeft_apply, TensorProduct.lid_tmul, dualTensorHom_apply,
            LinearMap.mul'_apply]
          exact (smul_mul_assoc (ψ n) a b).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, contractLeft_apply,
      comodule_tensor_coact_tmul, TauCeti.Comodule.dual_coact, h1,
      TauCeti.Comodule.dualTensorHom_dualCoact]
    simp only [TauCeti.Comodule.matrixCoefficientBilinear_apply]
    have hmap : TensorProduct.map (HopfAlgebra.antipode R ∘ₗ TauCeti.Comodule.matrixCoefficientLinear φ)
          LinearMap.id (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) m) =
        (HopfAlgebra.antipode R).rTensor (OGL2 R)
          (Coalgebra.comul (R := R) (TauCeti.Comodule.matrixCoefficient φ m)) := by
      rw [TauCeti.Comodule.comul_matrixCoefficient, LinearMap.rTensor_def,
        ← LinearMap.comp_apply (f := TensorProduct.map (HopfAlgebra.antipode R) LinearMap.id),
        ← TensorProduct.map_comp, LinearMap.id_comp]
    rw [hmap, HopfAlgebra.mul_antipode_rTensor_comul_apply,
      TauCeti.Comodule.counit_matrixCoefficient, TauCeti.Comodule.trivial_coact_apply]
    simp [Algebra.smul_def]

lemma dualEval_tmul (P : GL2Mod R) [Module.Finite R P] [Module.Projective R P]
    (φ : Module.Dual R P) (p : P) :
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
    (dualEval R P ((φ : TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R P)) ⊗ₜ[R] p) : R) =
      φ p := rfl

noncomputable def dualCoeval (P : GL2Mod R) [Module.Finite R P] [Module.Projective R P] :
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
    trivialGL2 R ⟶ tensorGL2 R P (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R P)) := by
  letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
  let P' := TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R P)
  let t : Module.Dual R P ⊗[R] P := (dualTensorHomEquiv R P P).symm LinearMap.id
  let t' : tensorGL2 R P' P := t
  have ht : t' ∈ TauCeti.Comodule.fixedSubcomodule R (OGL2 R) (tensorGL2 R P' P) := by
    rw [TauCeti.Comodule.mem_fixedSubcomodule]
    let Φ : (Module.Dual R P ⊗[R] P) ⊗[R] OGL2 R ≃ₗ[R] (P →ₗ[R] P ⊗[R] OGL2 R) :=
      (TensorProduct.assoc R (Module.Dual R P) P (OGL2 R)).trans (dualTensorHomEquiv R P (P ⊗[R] OGL2 R))
    change TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := Module.Dual R P ⊗[R] P) t =
      t ⊗ₜ[R] (1 : OGL2 R)
    apply Φ.injective; ext m
    have hsplit (x : Module.Dual R P ⊗[R] OGL2 R) (y : P ⊗[R] OGL2 R) :
        Φ (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R) (x ⊗ₜ[R] y)) m =
          (LinearMap.mul' R (OGL2 R)).lTensor P ((TensorProduct.assoc R P (OGL2 R) (OGL2 R))
            (y ⊗ₜ[R] dualTensorHom R P (OGL2 R) x m)) := by
      induction x using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁, h₂]
      | tmul ψ a => induction y using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, LinearMap.add_apply, h₁, h₂]
        | tmul n b =>
          simp only [Φ, TauCeti.Comodule.tensorCombine_tmul_tmul, LinearEquiv.trans_apply,
            TensorProduct.assoc_tmul, dualTensorHomEquiv, LinearEquiv.ofBijective_apply,
            dualTensorHom_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            LinearMap.lTensor_tmul, LinearMap.mul'_apply]
          simp only [mul_comm]
    have hmain (u : Module.Dual R P ⊗[R] P) :
        Φ (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := Module.Dual R P ⊗[R] P) u) m =
          (LinearMap.mul' R (OGL2 R)).lTensor P ((TensorProduct.assoc R P (OGL2 R) (OGL2 R))
            (TensorProduct.map (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) ∘ₗ dualTensorHom R P P u)
              (HopfAlgebra.antipode R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) m))) := by
      induction u using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, TensorProduct.map_add_left, LinearMap.comp_add, h₁, h₂]
      | tmul ψ q =>
        rw [comodule_tensor_coact_tmul, TauCeti.Comodule.dual_coact,
          hsplit, TauCeti.Comodule.dualTensorHom_dualCoact_apply, TauCeti.Comodule.matrixCoefficient_def]
        generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) m = z
        induction z using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
        | tmul m' c =>
          simp [dualTensorHom_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [hmain t]
    have hid : dualTensorHom R P P t = LinearMap.id :=
      (dualTensorHomEquiv R P P).apply_symm_apply LinearMap.id
    rw [hid, LinearMap.comp_id]
    have hco : TensorProduct.assoc R P (OGL2 R) (OGL2 R)
        (TensorProduct.map (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P)) (HopfAlgebra.antipode R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) m)) =
        ((HopfAlgebra.antipode R).lTensor (OGL2 R)).lTensor P
          ((Coalgebra.comul (R := R) (A := OGL2 R)).lTensor P
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) m)) := by
      have hca : TensorProduct.assoc R P (OGL2 R) (OGL2 R)
            ((TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P)).rTensor (OGL2 R)
              (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) m)) =
          (Coalgebra.comul (R := R) (A := OGL2 R)).lTensor P
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) m) :=
        LinearMap.congr_fun (TauCeti.Comodule.coassoc (R := R) (C := OGL2 R) (M := P)) m
      have hcomm (z : (P ⊗[R] OGL2 R) ⊗[R] OGL2 R) :
          TensorProduct.assoc R P (OGL2 R) (OGL2 R) ((HopfAlgebra.antipode R).lTensor (P ⊗[R] OGL2 R) z) =
            ((HopfAlgebra.antipode R).lTensor (OGL2 R)).lTensor P (TensorProduct.assoc R P (OGL2 R) (OGL2 R) z) := by
        induction z using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        | tmul x b => induction x using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂] | tmul a c => simp
      rw [← hca, ← hcomm]; congr 1
      generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) m = w
      induction w using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂] | tmul a b => simp
    rw [hco]
    have hl := congrArg
      (fun f : OGL2 R →ₗ[R] OGL2 R ↦ f.lTensor P (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := P) m))
      (HopfAlgebra.mul_antipode_lTensor_comul (R := R) (A := OGL2 R))
    simp only [LinearMap.lTensor_comp, LinearMap.comp_apply] at hl
    rw [hl, TauCeti.Comodule.lTensor_counit_coact]
    have hrhs (u : Module.Dual R P ⊗[R] P) :
        Φ (u ⊗ₜ[R] (1 : OGL2 R)) m = dualTensorHom R P P u m ⊗ₜ[R] (1 : OGL2 R) := by
      induction u using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h₁, h₂]
      | tmul ψ q =>
        simp only [Φ, LinearEquiv.trans_apply, TensorProduct.assoc_tmul, dualTensorHomEquiv,
          LinearEquiv.ofBijective_apply, dualTensorHom_apply, TensorProduct.smul_tmul']
    rw [hrhs t, hid]
    simp [Algebra.algebraMap_eq_smul_one]
  exact (trivialHomEquivFixed R _).symm
    ⟨(tensorCommIso R P' P).hom t', (tensorCommIso R P' P).hom.mem_fixedSubcomodule ht⟩

lemma dualCoeval_one (P : GL2Mod R) [Module.Finite R P] [Module.Projective R P] :
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
    dualCoeval R P ((1 : R) : trivialGL2 R) =
      TensorProduct.comm R (Module.Dual R P) P ((dualTensorHomEquiv R P P).symm LinearMap.id) := by
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
  exact trivialHomEquivFixed_symm_one R _ _

noncomputable def tensorRightAdj (P : GL2Mod R) [Module.Finite R P] [Module.Projective R P] :
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
    tensorRightGL2 R P ⊣ tensorRightGL2 R (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R P)) := by
  letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R P) := TauCeti.Comodule.dual R (OGL2 R) P
  let P' := TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R P)
  let unitApp (X : GL2Mod R) : X ⟶ tensorGL2 R (tensorGL2 R X P) P' :=
    (tensorRidIso R X).inv ≫ tensorMapGL2 R (𝟙 X) (dualCoeval R P) ≫ (tensorAssocIso R X P P').inv
  let counitApp (Y : GL2Mod R) : tensorGL2 R (tensorGL2 R Y P') P ⟶ Y :=
    (tensorAssocIso R Y P' P).hom ≫ tensorMapGL2 R (𝟙 Y) (dualEval R P) ≫ (tensorRidIso R Y).hom
  refine Adjunction.mkOfUnitCounit
    { unit :=
        { app := unitApp
          naturality := fun {X Y} f ↦ by
            ext x
            let lhs : (P ⊗[R] Module.Dual R P) →ₗ[R] (Y ⊗[R] P) ⊗[R] Module.Dual R P :=
              (TensorProduct.assoc R Y P (Module.Dual R P)).symm.toLinearMap ∘ₗ
                TensorProduct.mk R Y (P ⊗[R] Module.Dual R P) (f x)
            let rhs : (P ⊗[R] Module.Dual R P) →ₗ[R] (Y ⊗[R] P) ⊗[R] Module.Dual R P :=
              TensorProduct.map (TensorProduct.map f.toLinearMap LinearMap.id) LinearMap.id ∘ₗ
                (TensorProduct.assoc R X P (Module.Dual R P)).symm.toLinearMap ∘ₗ
                  TensorProduct.mk R X (P ⊗[R] Module.Dual R P) x
            have hlin : lhs = rhs := TensorProduct.ext' fun _ _ ↦ rfl
            exact LinearMap.congr_fun hlin (dualCoeval R P ((1 : R) : trivialGL2 R)) }
      counit :=
        { app := counitApp
          naturality := fun {X Y} f ↦ tensor_hom_ext R fun z p ↦ by
            let lhs : (X ⊗[R] Module.Dual R P) →ₗ[R] Y :=
              (TensorProduct.rid R Y).toLinearMap ∘ₗ
                TensorProduct.map LinearMap.id (contractLeft R P) ∘ₗ
                  (TensorProduct.assoc R Y (Module.Dual R P) P).toLinearMap ∘ₗ
                    (TensorProduct.mk R (Y ⊗[R] Module.Dual R P) P).flip p ∘ₗ
                      TensorProduct.map f.toLinearMap LinearMap.id
            let rhs : (X ⊗[R] Module.Dual R P) →ₗ[R] Y :=
              f.toLinearMap ∘ₗ
                (TensorProduct.rid R X).toLinearMap ∘ₗ
                  TensorProduct.map LinearMap.id (contractLeft R P) ∘ₗ
                    (TensorProduct.assoc R X (Module.Dual R P) P).toLinearMap ∘ₗ
                      (TensorProduct.mk R (X ⊗[R] Module.Dual R P) P).flip p
            have hlin : lhs = rhs := TensorProduct.ext' fun y φ ↦ by
              change (φ p) • f y = f ((φ p) • y)
              exact (map_smul f (φ p) y).symm
            exact LinearMap.congr_fun hlin z }
      left_triangle := by
        ext X : 2; refine tensor_hom_ext R fun x p ↦ ?_
        let lhs : (Module.Dual R P ⊗[R] P) →ₗ[R] (X ⊗[R] P) :=
          (TensorProduct.rid R (X ⊗[R] P)).toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id (contractLeft R P) ∘ₗ
              (TensorProduct.assoc R (X ⊗[R] P) (Module.Dual R P) P).toLinearMap ∘ₗ
                (TensorProduct.mk R ((X ⊗[R] P) ⊗[R] Module.Dual R P) P).flip p ∘ₗ
                  (TensorProduct.assoc R X P (Module.Dual R P)).symm.toLinearMap ∘ₗ
                    TensorProduct.mk R X (P ⊗[R] Module.Dual R P) x ∘ₗ
                      (TensorProduct.comm R (Module.Dual R P) P).toLinearMap
        let rhs : (Module.Dual R P ⊗[R] P) →ₗ[R] (X ⊗[R] P) :=
          TensorProduct.mk R X P x ∘ₗ (LinearMap.applyₗ p) ∘ₗ dualTensorHom R P P
        have hlin : lhs = rhs := TensorProduct.ext' fun φ q ↦ by
          change (φ p) • (x ⊗ₜ[R] q) = x ⊗ₜ[R] (φ p • q)
          exact (TensorProduct.tmul_smul (φ p) x q).symm
        have h1 := LinearMap.congr_fun hlin ((dualTensorHomEquiv R P P).symm LinearMap.id)
        have hid : dualTensorHom R P P ((dualTensorHomEquiv R P P).symm LinearMap.id) = LinearMap.id :=
          (dualTensorHomEquiv R P P).apply_symm_apply LinearMap.id
        change (TensorProduct.rid R (X ⊗[R] P)) (TensorProduct.map LinearMap.id (contractLeft R P)
            (TensorProduct.assoc R (X ⊗[R] P) (Module.Dual R P) P
              ((TensorProduct.assoc R X P (Module.Dual R P)).symm
                (x ⊗ₜ[R] (dualCoeval R P ((1 : R) : trivialGL2 R) : P ⊗[R] Module.Dual R P)) ⊗ₜ[R] p))) =
          x ⊗ₜ[R] p
        rw [dualCoeval_one]
        exact h1.trans (by simp [rhs, hid])
      right_triangle := by
        ext Y : 2; refine tensor_hom_ext R fun y φ ↦ ?_
        let lhs : (Module.Dual R P ⊗[R] P) →ₗ[R] (Y ⊗[R] Module.Dual R P) :=
          TensorProduct.map
            ((TensorProduct.rid R Y).toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id (contractLeft R P) ∘ₗ
                (TensorProduct.assoc R Y (Module.Dual R P) P).toLinearMap) LinearMap.id ∘ₗ
            (TensorProduct.assoc R (Y ⊗[R] Module.Dual R P) P (Module.Dual R P)).symm.toLinearMap ∘ₗ
              TensorProduct.mk R (Y ⊗[R] Module.Dual R P) (P ⊗[R] Module.Dual R P) (y ⊗ₜ[R] φ) ∘ₗ
                (TensorProduct.comm R (Module.Dual R P) P).toLinearMap
        let rhs : (Module.Dual R P ⊗[R] P) →ₗ[R] (Y ⊗[R] Module.Dual R P) :=
          TensorProduct.mk R Y (Module.Dual R P) y ∘ₗ LinearMap.llcomp R P P R φ ∘ₗ dualTensorHom R P P
        have hlin : lhs = rhs := TensorProduct.ext' fun ψ q ↦ by
          change (φ q • y) ⊗ₜ[R] ψ = y ⊗ₜ[R] (φ.comp (dualTensorHom R P P (ψ ⊗ₜ[R] q)))
          rw [TensorProduct.smul_tmul]
          congr 1; ext m
          change (φ q) * (ψ m) = φ (ψ m • q)
          rw [map_smul, smul_eq_mul, mul_comm]
        have h1 := LinearMap.congr_fun hlin ((dualTensorHomEquiv R P P).symm LinearMap.id)
        have hid : dualTensorHom R P P ((dualTensorHomEquiv R P P).symm LinearMap.id) = LinearMap.id :=
          (dualTensorHomEquiv R P P).apply_symm_apply LinearMap.id
        change TensorProduct.map
            ((TensorProduct.rid R Y).toLinearMap ∘ₗ
              TensorProduct.map LinearMap.id (contractLeft R P) ∘ₗ
                (TensorProduct.assoc R Y (Module.Dual R P) P).toLinearMap) LinearMap.id
            ((TensorProduct.assoc R (Y ⊗[R] Module.Dual R P) P (Module.Dual R P)).symm
              ((y ⊗ₜ[R] φ) ⊗ₜ[R] (dualCoeval R P ((1 : R) : trivialGL2 R) : P ⊗[R] Module.Dual R P))) =
          y ⊗ₜ[R] φ
        rw [dualCoeval_one]
        exact h1.trans (by
          simp only [rhs, LinearMap.comp_apply, hid]
          change y ⊗ₜ[R] (φ.comp LinearMap.id) = y ⊗ₜ[R] φ
          rw [LinearMap.comp_id]) }

noncomputable def dualOfPairing {A B : GL2Mod R} [Module.Finite R B] [Module.Projective R B]
    (p : tensorGL2 R A B ⟶ trivialGL2 R) :
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R B) := TauCeti.Comodule.dual R (OGL2 R) B
    A ⟶ TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R B) :=
  letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R B) := TauCeti.Comodule.dual R (OGL2 R) B
  (tensorRightAdj R B).homEquiv A (trivialGL2 R) p ≫ (tensorLidIso R _).hom

lemma dualOfPairing_apply {A B : GL2Mod R} [Module.Finite R B] [Module.Projective R B]
    (p : tensorGL2 R A B ⟶ trivialGL2 R) (a : A) (b : B) :
    dualOfPairing R p a b = p (a ⊗ₜ[R] b) := by
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R B) := TauCeti.Comodule.dual R (OGL2 R) B
  let pL : (A ⊗[R] B) →ₗ[R] R := p.toLinearMap
  let lhs : (Module.Dual R B ⊗[R] B) →ₗ[R] R :=
    LinearMap.applyₗ b ∘ₗ
      (TensorProduct.rid R (Module.Dual R B)).toLinearMap ∘ₗ
        (TensorProduct.comm R R (Module.Dual R B)).toLinearMap ∘ₗ
          TensorProduct.map pL LinearMap.id ∘ₗ
            (TensorProduct.assoc R A B (Module.Dual R B)).symm.toLinearMap ∘ₗ
              TensorProduct.mk R A (B ⊗[R] Module.Dual R B) a ∘ₗ
                (TensorProduct.comm R (Module.Dual R B) B).toLinearMap
  let rhs : (Module.Dual R B ⊗[R] B) →ₗ[R] R :=
    pL ∘ₗ TensorProduct.mk R A B a ∘ₗ LinearMap.applyₗ b ∘ₗ dualTensorHom R B B
  have hlin : lhs = rhs := TensorProduct.ext' fun φ q ↦ by
    change (pL (a ⊗ₜ[R] q) • φ) b = pL (a ⊗ₜ[R] (φ b • q))
    rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, TensorProduct.tmul_smul, map_smul, smul_eq_mul]
  have h1 := LinearMap.congr_fun hlin ((dualTensorHomEquiv R B B).symm LinearMap.id)
  have hid : dualTensorHom R B B ((dualTensorHomEquiv R B B).symm LinearMap.id) = LinearMap.id :=
    (dualTensorHomEquiv R B B).apply_symm_apply LinearMap.id
  change (TensorProduct.rid R (Module.Dual R B))
      (TensorProduct.comm R R (Module.Dual R B)
        (TensorProduct.map pL LinearMap.id
          ((TensorProduct.assoc R A B (Module.Dual R B)).symm
            (a ⊗ₜ[R] (dualCoeval R B ((1 : R) : trivialGL2 R) : B ⊗[R] Module.Dual R B))))) b =
    pL (a ⊗ₜ[R] b)
  rw [dualCoeval_one]
  exact h1.trans (by simp [rhs, hid])

end Duality

end RationalGL2
