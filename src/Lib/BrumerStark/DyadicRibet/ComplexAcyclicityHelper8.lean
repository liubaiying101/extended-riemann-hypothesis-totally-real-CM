module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper7
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper1
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

lemma isBEquivRPoly_coact {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    {f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N}
    (hf : IsBEquivRPoly sh M N f) (x : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) M)) :
    mapCoactB (toIntLinearMapOfRPoly f)
        (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) x) =
      coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) (f ⟨x⟩).val :=
  bHom_coactB (mkRPolyBHom sh f hf) x

lemma isBEquivRPoly_add {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    {f g : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N}
    (hf : IsBEquivRPoly sh M N f) (hg : IsBEquivRPoly sh M N g) :
    IsBEquivRPoly sh M N (f + g) := by
  refine isBEquivRPoly_of_one_tmul (f + g) fun m ↦ ?_
  have h1 := isBEquivRPoly_coact hf (rPolyTensorTmul 1 m).val
  have h2 := isBEquivRPoly_coact hg (rPolyTensorTmul 1 m).val
  have hfg : toIntLinearMapOfRPoly (f + g) =
      toIntLinearMapOfRPoly f + toIntLinearMapOfRPoly g :=
    LinearMap.ext fun _ ↦ rfl
  change mapCoactB (toIntLinearMapOfRPoly (f + g))
      (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul 1 m).val) = _
  rw [hfg, mapCoactB_add, LinearMap.add_apply, h1, h2]
  change coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) (f (rPolyTensorTmul 1 m)).val +
      coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) (g (rPolyTensorTmul 1 m)).val =
    coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) ((f + g) (rPolyTensorTmul 1 m)).val
  rw [← map_add]
  rfl

lemma isBEquivRPoly_neg {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    {f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N}
    (hf : IsBEquivRPoly sh M N f) :
    IsBEquivRPoly sh M N (-f) := by
  refine isBEquivRPoly_of_one_tmul (-f) fun m ↦ ?_
  have h1 := isBEquivRPoly_coact hf (rPolyTensorTmul 1 m).val
  have hfg : toIntLinearMapOfRPoly (-f) = -toIntLinearMapOfRPoly f :=
    LinearMap.ext fun _ ↦ rfl
  change mapCoactB (toIntLinearMapOfRPoly (-f))
      (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul 1 m).val) = _
  rw [hfg, mapCoactB_neg, LinearMap.neg_apply, h1]
  change -coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) (f (rPolyTensorTmul 1 m)).val =
    coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) ((-f) (rPolyTensorTmul 1 m)).val
  rw [← map_neg]
  rfl

lemma isBEquivRPoly_zsmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (c : ℤ) {f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N}
    (hf : IsBEquivRPoly sh M N f) :
    IsBEquivRPoly sh M N (c • f) := by
  refine isBEquivRPoly_of_one_tmul (c • f) fun m ↦ ?_
  have h1 := isBEquivRPoly_coact hf (rPolyTensorTmul 1 m).val
  have hfg : toIntLinearMapOfRPoly (c • f) = c • toIntLinearMapOfRPoly f := by
    refine LinearMap.ext fun x ↦ ?_
    change (c • f ⟨x⟩).val = (c • toIntLinearMapOfRPoly f) x
    rw [intModule_smul_eq_zsmul]
    rfl
  change mapCoactB (toIntLinearMapOfRPoly (c • f))
      (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul 1 m).val) = _
  rw [hfg, mapCoactB_zsmul, LinearMap.smul_apply, h1]
  change c • coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) (f (rPolyTensorTmul 1 m)).val =
    coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) ((c • f) (rPolyTensorTmul 1 m)).val
  rw [← map_zsmul]
  rfl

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
  refine isBEquivRPoly_of_one_tmul (f.comp g) fun m ↦ ?_
  have hfg : toIntLinearMapOfRPoly (f.comp g) =
      (toIntLinearMapOfRPoly f).comp (toIntLinearMapOfRPoly g) :=
    LinearMap.ext fun _ ↦ rfl
  change mapCoactB (toIntLinearMapOfRPoly (f.comp g))
      (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul 1 m).val) = _
  rw [hfg, mapCoactB_comp, LinearMap.comp_apply, isBEquivRPoly_coact hg]
  exact isBEquivRPoly_coact hf (g (rPolyTensorTmul 1 m)).val

lemma isBEquivRPoly_of_bHom {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (g : RationalGL2.tensorB ℤ (RPolyBMod sh) M ⟶ RationalGL2.tensorB ℤ (RPolyBMod sh) N)
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N)
    (hfg : ∀ x, (f ⟨x⟩).val = RationalGL2.toBLinearMap ℤ g x) :
    IsBEquivRPoly sh M N f := by
  refine isBEquivRPoly_of_one_tmul f fun m ↦ ?_
  have hl : toIntLinearMapOfRPoly f = RationalGL2.toBLinearMap ℤ g :=
    LinearMap.ext hfg
  change mapCoactB (toIntLinearMapOfRPoly f)
      (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul 1 m).val) = _
  rw [mapCoactB_congr hl, bHom_coactB g]
  exact congrArg (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N)) (hfg _).symm

lemma isBEquivRPoly_of_map {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (g : M ⟶ N) : IsBEquivRPoly sh M N (rPolyTensorMap sh g) :=
  isBEquivRPoly_of_bHom (TauCeti.Comodule.Hom.tensorMap (𝟙 (RPolyBMod sh)) g)
    (rPolyTensorMap sh g) (fun _ ↦ rfl)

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
  refine isBEquivRPoly_of_bHom hB _ fun x ↦ ?_
  suffices ∀ y : RPolyTensor sh (RationalGL2.tensorB ℤ A B),
      (((rPolyTensorTensorEquiv sh A' B).symm
          (TensorProduct.map f LinearMap.id (rPolyTensorTensorEquiv sh A B y))).val) =
        RationalGL2.toBLinearMap ℤ hB y.val from this ⟨x⟩
  intro y
  induction y using rPolyTensor_induction with
  | htmul p z =>
    have hz : ∀ z₀ : ↥A ⊗[ℤ] ↥B,
        ((rPolyTensorTensorEquiv sh A' B).symm
            (TensorProduct.map f LinearMap.id
              (rPolyTensorTensorEquiv sh A B (rPolyTensorTmul p (z₀ : ↥(RationalGL2.tensorB ℤ A B)))))).val =
          RationalGL2.toBLinearMap ℤ hB (rPolyTensorTmul p (z₀ : ↥(RationalGL2.tensorB ℤ A B))).val := by
      intro z₀
      induction z₀ using TensorProduct.inductionOn with
      | tmul a b =>
        have hL1 : rPolyTensorTensorEquiv sh A B (rPolyTensorTmul p (a ⊗ₜ[ℤ] b)) =
            rPolyTensorTmul p a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b :=
          rPolyTensorTensorEquiv_apply_tmul A B p a b
        rw [hL1, TensorProduct.map_tmul, LinearMap.id_apply]
        have hR1 : RationalGL2.toBLinearMap ℤ hB (rPolyTensorTmul p (a ⊗ₜ[ℤ] b)).val =
            (RationalGL2.toBLinearMap ℤ (tensorBAssoc ℤ (RPolyBMod sh) A' B).hom)
              ((f (rPolyTensorTmul p a)).val ⊗ₜ[ℤ] b) := rfl
        rw [hR1]
        have hstep : ∀ w : RPolyTensor sh A',
            ((rPolyTensorTensorEquiv sh A' B).symm
                (w ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b)).val =
              RationalGL2.toBLinearMap ℤ (tensorBAssoc ℤ (RPolyBMod sh) A' B).hom
                (w.val ⊗ₜ[ℤ] b) := by
          intro w
          induction w using rPolyTensor_induction with
          | htmul q a' =>
            rw [rPolyTensorTensorEquiv_symm_tmul, mul_one]
            rfl
          | hadd w₁ w₂ hw₁ hw₂ =>
            have hassoc_add : ∀ u v : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) A') ⊗[ℤ] ↥B,
                RationalGL2.toBLinearMap ℤ (tensorBAssoc ℤ (RPolyBMod sh) A' B).hom
                    ((u + v : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) A') ⊗[ℤ] ↥B)) =
                  RationalGL2.toBLinearMap ℤ (tensorBAssoc ℤ (RPolyBMod sh) A' B).hom u +
                  RationalGL2.toBLinearMap ℤ (tensorBAssoc ℤ (RPolyBMod sh) A' B).hom v :=
              fun u v ↦ (RationalGL2.toBLinearMap ℤ
                (tensorBAssoc ℤ (RPolyBMod sh) A' B).hom).map_add u v
            rw [TensorProduct.add_tmul, map_add]
            change ((rPolyTensorTensorEquiv sh A' B).symm
                (w₁ ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b)).val +
              ((rPolyTensorTensorEquiv sh A' B).symm
                (w₂ ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b)).val =
              RationalGL2.toBLinearMap ℤ (tensorBAssoc ℤ (RPolyBMod sh) A' B).hom
                (((w₁.val + w₂.val) ⊗ₜ[ℤ] b :
                  ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) A') ⊗[ℤ] ↥B))
            rw [TensorProduct.add_tmul, hassoc_add, hw₁, hw₂]
        exact hstep (f (rPolyTensorTmul p a))
      | add z₁ z₂ hz₁ hz₂ =>
        have hadd : rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p
              ((z₁ + z₂ : ↥A ⊗[ℤ] ↥B) : ↥(RationalGL2.tensorB ℤ A B)) =
            rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p
                (z₁ : ↥(RationalGL2.tensorB ℤ A B)) +
              rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p
                (z₂ : ↥(RationalGL2.tensorB ℤ A B)) :=
          congrArg RPolyTensor.mk (TensorProduct.tmul_add _ _ _)
        rw [hadd, map_add, map_add, map_add]
        have hv : ∀ u v : RPolyTensor sh (RationalGL2.tensorB ℤ A' B),
            (u + v).val = u.val + v.val := fun _ _ ↦ rfl
        have hv0 : (rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p
              (z₁ : ↥(RationalGL2.tensorB ℤ A B)) +
            rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p
              (z₂ : ↥(RationalGL2.tensorB ℤ A B))).val =
            (rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p
              (z₁ : ↥(RationalGL2.tensorB ℤ A B))).val +
            (rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p
              (z₂ : ↥(RationalGL2.tensorB ℤ A B))).val := rfl
        rw [hv, hv0, map_add, hz₁, hz₂]
    exact hz z
  | hadd u v hu hv =>
    rw [map_add, map_add, map_add]
    have hv1 : ∀ x₁ x₂ : RPolyTensor sh (RationalGL2.tensorB ℤ A' B),
        (x₁ + x₂).val = x₁.val + x₂.val := fun _ _ ↦ rfl
    have hv2 : (u + v).val = u.val + v.val := rfl
    rw [hv1, hv2, map_add, hu, hv]

lemma isBEquivRPoly_tensor_right {sh : MatrixShape} {A B B' : RationalGL2.BMod ℤ}
    {g : RPolyTensor sh B →ₗ[RPoly sh] RPolyTensor sh B'}
    (hg : IsBEquivRPoly sh B B' g) :
    IsBEquivRPoly sh (RationalGL2.tensorB ℤ A B) (RationalGL2.tensorB ℤ A B')
      ((rPolyTensorTensorEquiv sh A B').symm.toLinearMap.comp
        ((TensorProduct.map LinearMap.id g).comp
          (rPolyTensorTensorEquiv sh A B).toLinearMap)) := by
  let sw1 := rPolyTensorMap sh (tensorBComm ℤ A B).hom
  let sw2 := rPolyTensorMap sh (tensorBComm ℤ B' A).hom
  let leftG : RPolyTensor sh (RationalGL2.tensorB ℤ B A) →ₗ[RPoly sh]
      RPolyTensor sh (RationalGL2.tensorB ℤ B' A) :=
    (rPolyTensorTensorEquiv sh B' A).symm.toLinearMap.comp
      ((TensorProduct.map g LinearMap.id).comp
        (rPolyTensorTensorEquiv sh B A).toLinearMap)
  have heq :
      ((rPolyTensorTensorEquiv sh A B').symm.toLinearMap.comp
          ((TensorProduct.map LinearMap.id g).comp
            (rPolyTensorTensorEquiv sh A B).toLinearMap)) =
        sw2.comp (leftG.comp sw1) := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using rPolyTensor_induction with
    | htmul p z =>
      have hz : ∀ z₀ : ↥A ⊗[ℤ] ↥B,
          ((rPolyTensorTensorEquiv sh A B').symm
              (TensorProduct.map LinearMap.id g
                (rPolyTensorTensorEquiv sh A B
                  (rPolyTensorTmul p (z₀ : ↥(RationalGL2.tensorB ℤ A B)))))) =
            sw2 (leftG (sw1 (rPolyTensorTmul p (z₀ : ↥(RationalGL2.tensorB ℤ A B))))) := by
        intro z₀
        induction z₀ using TensorProduct.inductionOn with
        | tmul a b =>
          have hsw1 : sw1 (rPolyTensorTmul p (a ⊗ₜ[ℤ] b)) = rPolyTensorTmul p (b ⊗ₜ[ℤ] a) := rfl
          simp only [leftG, LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [rPolyTensorTensorEquiv_apply_tmul, hsw1, rPolyTensorTensorEquiv_apply_tmul,
            TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.id_apply]
          have gp : g (rPolyTensorTmul p b) = p • g (rPolyTensorTmul 1 b) := by
            rw [← g.map_smul, rPolyTensor_smul_tmul, mul_one]
          rw [gp]
          have hstep : ∀ w : RPolyTensor sh B',
              (rPolyTensorTensorEquiv sh A B').symm
                  (rPolyTensorTmul p a ⊗ₜ[RPoly sh] w) =
                sw2 ((rPolyTensorTensorEquiv sh B' A).symm
                  ((p • w) ⊗ₜ[RPoly sh] rPolyTensorTmul 1 a)) := by
            intro w
            induction w using rPolyTensor_induction with
            | htmul q b' =>
              rw [rPolyTensor_smul_tmul, rPolyTensorTensorEquiv_symm_tmul,
                rPolyTensorTensorEquiv_symm_tmul, mul_one]
              rfl
            | hadd w₁ w₂ hw₁ hw₂ =>
              rw [TensorProduct.tmul_add, smul_add, TensorProduct.add_tmul,
                map_add, map_add, map_add, hw₁, hw₂]
          exact hstep (g (rPolyTensorTmul 1 b))
        | add z₁ z₂ hz₁ hz₂ =>
          have hadd : rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p
                ((z₁ + z₂ : ↥A ⊗[ℤ] ↥B) : ↥(RationalGL2.tensorB ℤ A B)) =
              rPolyTensorTmul p (z₁ : ↥(RationalGL2.tensorB ℤ A B)) +
                rPolyTensorTmul p (z₂ : ↥(RationalGL2.tensorB ℤ A B)) :=
            congrArg RPolyTensor.mk (TensorProduct.tmul_add _ _ _)
          rw [hadd]
          simp only [map_add, hz₁, hz₂]
      exact hz z
    | hadd u v hu hv =>
      simp only [map_add, hu, hv]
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
  apply TauCeti.ComoduleCat.hom_ext
  intro x
  let toT : (↥A ⊗[R] ↥B) →ₗ[R] ↥(RationalGL2.tensorB R A B) :=
    { toFun := fun z ↦ z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hx : ∀ z : ↥A ⊗[R] ↥B, f (toT z) = g (toT z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact h a b
    | add u v hu hv =>
      rw [map_add, map_add, map_add, hu, hv]
  exact hx x


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
