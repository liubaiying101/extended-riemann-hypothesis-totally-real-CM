module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper15
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper15c
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper15b
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper8
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section GenericBarBRChain

def tensorCharRid (A : RationalGL2.BMod ℤ) (a b : ℤ) :
    ↥(RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b)) ≃ₗ[ℤ] ↥A :=
  TensorProduct.rid ℤ ↥A

def rPolyTensorCharEquiv (sh : MatrixShape) (A : RationalGL2.BMod ℤ) (a b : ℤ) :
    RPolyTensor sh (RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b)) ≃ₗ[RPoly sh]
      RPolyTensor sh A :=
  LinearEquiv.ofLinearMap
    (rPolyTensorMapLinear sh (tensorCharRid A a b).toLinearMap)
    (rPolyTensorMapLinear sh (tensorCharRid A a b).symm.toLinearMap)
    (LinearMap.ext fun x ↦ rPolyTensor_induction (motive := fun x ↦
      (rPolyTensorMapLinear sh (tensorCharRid A a b).toLinearMap).comp
        (rPolyTensorMapLinear sh (tensorCharRid A a b).symm.toLinearMap) x = x)
      (fun p m ↦ by
        simp only [LinearMap.comp_apply, rPolyTensorMapLinear_tmul, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply])
      (fun u v hu hv ↦ by rw [map_add, hu, hv]) x)
    (LinearMap.ext fun x ↦ rPolyTensor_induction (motive := fun x ↦
      (rPolyTensorMapLinear sh (tensorCharRid A a b).symm.toLinearMap).comp
        (rPolyTensorMapLinear sh (tensorCharRid A a b).toLinearMap) x = x)
      (fun p m ↦ by
        simp only [LinearMap.comp_apply, rPolyTensorMapLinear_tmul, LinearEquiv.coe_coe,
          LinearEquiv.symm_apply_apply])
      (fun u v hu hv ↦ by rw [map_add, hu, hv]) x)

lemma rPolyTensorCharEquiv_tmul (sh : MatrixShape) (A : RationalGL2.BMod ℤ) (a b : ℤ)
    (p : RPoly sh) (m : A) :
    rPolyTensorCharEquiv sh A a b
      (rPolyTensorTmul (M := RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b))
        p (m ⊗ₜ[ℤ] charModuleBasisR ℤ a b PUnit.unit)) =
      rPolyTensorTmul p m := by
  let x : ↥(RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b)) :=
    m ⊗ₜ[ℤ] charModuleBasisR ℤ a b PUnit.unit
  change rPolyTensorMapLinear sh (tensorCharRid A a b).toLinearMap (rPolyTensorTmul p x) = _
  rw [rPolyTensorMapLinear_tmul]
  congr 1
  dsimp only [x]
  rw [charModuleBasisR_apply]
  change TensorProduct.rid ℤ ↥A (m ⊗ₜ[ℤ] (1 : ℤ)) = m
  simp

lemma rPolyTensorCharEquiv_symm_tmul (sh : MatrixShape) (A : RationalGL2.BMod ℤ) (a b : ℤ)
    (p : RPoly sh) (m : A) :
    (rPolyTensorCharEquiv sh A a b).symm (rPolyTensorTmul p m) =
      rPolyTensorTmul (M := RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b))
        p (m ⊗ₜ[ℤ] charModuleBasisR ℤ a b PUnit.unit) := by
  change rPolyTensorMapLinear sh (tensorCharRid A a b).symm.toLinearMap
    (rPolyTensorTmul p m) = _
  rw [rPolyTensorMapLinear_tmul]
  congr 1
  change m ⊗ₜ[ℤ] (1 : ℤ) = m ⊗ₜ[ℤ] charModuleBasisR ℤ a b PUnit.unit
  rw [charModuleBasisR_apply]
  rfl

lemma rPolyTensorTmul_zsmul_right {sh : MatrixShape} {A B : RationalGL2.BMod ℤ}
    (p : RPoly sh) (a : A) (b : B) (c : ℤ) :
    rPolyTensorTmul (M := RationalGL2.tensorB ℤ A B) p (a ⊗ₜ[ℤ] (c • b)) =
      c • rPolyTensorTmul (M := RationalGL2.tensorB ℤ A B) p (a ⊗ₜ[ℤ] b) := by
  let x : ↥(RationalGL2.tensorB ℤ A B) := a ⊗ₜ[ℤ] b
  have h1 : (a ⊗ₜ[ℤ] (c • b) : ↥(RationalGL2.tensorB ℤ A B)) = c • x :=
    TensorProduct.tmul_smul c a b
  exact (congrArg (rPolyTensorTmul (M := RationalGL2.tensorB ℤ A B) p) h1).trans
    (rPolyTensor_zsmul_tmul c p x)

lemma rPolyTensorTmul_add_left {sh : MatrixShape} {A B : RationalGL2.BMod ℤ}
    (p : RPoly sh) (u v : A) (b : B) :
    rPolyTensorTmul (M := RationalGL2.tensorB ℤ A B) p ((u + v) ⊗ₜ[ℤ] b) =
      rPolyTensorTmul (M := RationalGL2.tensorB ℤ A B) p (u ⊗ₜ[ℤ] b) +
      rPolyTensorTmul (M := RationalGL2.tensorB ℤ A B) p (v ⊗ₜ[ℤ] b) := by
  have h1 : ((u + v) ⊗ₜ[ℤ] b : ↥(RationalGL2.tensorB ℤ A B)) = (u ⊗ₜ[ℤ] b) + (v ⊗ₜ[ℤ] b) :=
    TensorProduct.add_tmul u v b
  rw [h1]; apply rPolyTensor_ext; exact TensorProduct.tmul_add _ _ _

lemma isBEquivRPoly_charEquiv {sh : MatrixShape} {A B : RationalGL2.BMod ℤ} (a b : ℤ)
    {f : RPolyTensor sh A →ₗ[RPoly sh] RPolyTensor sh B} (hf : IsBEquivRPoly sh A B f) :
    IsBEquivRPoly sh (RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b))
      (RationalGL2.tensorB ℤ B (RationalGL2.charModule ℤ a b))
      ((rPolyTensorCharEquiv sh B a b).symm.toLinearMap.comp
        (f.comp (rPolyTensorCharEquiv sh A a b).toLinearMap)) := by
  have heq : (rPolyTensorCharEquiv sh B a b).symm.toLinearMap.comp
      (f.comp (rPolyTensorCharEquiv sh A a b).toLinearMap) =
      (rPolyTensorTensorEquiv sh B (RationalGL2.charModule ℤ a b)).symm.toLinearMap.comp
        ((TensorProduct.map f LinearMap.id).comp
          (rPolyTensorTensorEquiv sh A (RationalGL2.charModule ℤ a b)).toLinearMap) := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using rPolyTensor_induction with
    | htmul p m =>
      induction m using TensorProduct.inductionOn with
      | tmul x' c =>
        let c' : ℤ := c
        have hc : c = c' • charModuleBasisR ℤ a b PUnit.unit := by
          rw [charModuleBasisR_apply]; change c' = c' • (1 : ℤ); simp
        have htm : rPolyTensorTmul (sh := sh)
              (M := RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b)) p (x' ⊗ₜ[ℤ] c) =
            c' • rPolyTensorTmul (M := RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b))
              p (x' ⊗ₜ[ℤ] charModuleBasisR ℤ a b PUnit.unit) := by
          rw [hc, rPolyTensorTmul_zsmul_right]
        rw [htm, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
        congr 1
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rPolyTensorCharEquiv_tmul,
          rPolyTensorTensorEquiv_apply_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
        refine rPolyTensor_induction (motive := fun y ↦
          (rPolyTensorCharEquiv sh B a b).symm y =
            (rPolyTensorTensorEquiv sh B (RationalGL2.charModule ℤ a b)).symm
              (y ⊗ₜ[RPoly sh] rPolyTensorTmul 1 (charModuleBasisR ℤ a b PUnit.unit)))
          (fun q n ↦ by
            rw [rPolyTensorCharEquiv_symm_tmul, rPolyTensorTensorEquiv_symm_tmul, mul_one])
          (fun u v hu hv ↦ by rw [map_add, TensorProduct.add_tmul, map_add, hu, hv])
          (f (rPolyTensorTmul p x'))
      | add u v hu hv =>
        have htm : rPolyTensorTmul (sh := sh)
              (M := RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b)) p (u + v) =
            rPolyTensorTmul (M := RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b)) p u +
            rPolyTensorTmul (M := RationalGL2.tensorB ℤ A (RationalGL2.charModule ℤ a b)) p v := by
          apply rPolyTensor_ext; exact TensorProduct.tmul_add _ u v
        rw [htm, map_add, map_add, hu, hv]
    | hadd u v hu hv =>
      rw [map_add, map_add, hu, hv]
  rw [heq]
  exact isBEquivRPoly_tensor_left hf

lemma piBMod_sum_single_proj {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (m : piBMod R B) :
    (∑ i : ι, piBSingle R B i (piBProj R B i m) : piBMod R B) = m :=
  (Finset.sum_congr rfl fun i _ ↦ congrArg (piBSingle R B i) (piBProj_apply B i m)).trans
    (piBMod_sum_single B m)

lemma isBEquivRPoly_pi {sh : MatrixShape} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (A : ι → RationalGL2.BMod ℤ) (B : κ → RationalGL2.BMod ℤ)
    (f : RPolyTensor sh (piBMod ℤ A) →ₗ[RPoly sh] RPolyTensor sh (piBMod ℤ B))
    (h : ∀ (i : ι) (j : κ),
      IsBEquivRPoly sh (A i) (B j)
        ((rPolyTensorMap sh (piBProj ℤ B j)).comp
          (f.comp (rPolyTensorMap sh (piBSingle ℤ A i))))) :
    IsBEquivRPoly sh (piBMod ℤ A) (piBMod ℤ B) f := by
  have hsum : f = ∑ j : κ, ∑ i : ι,
      (rPolyTensorMap sh (piBSingle ℤ B j)).comp
        (((rPolyTensorMap sh (piBProj ℤ B j)).comp
          (f.comp (rPolyTensorMap sh (piBSingle ℤ A i)))).comp
          (rPolyTensorMap sh (piBProj ℤ A i))) := by
    refine LinearMap.ext fun x ↦ ?_
    have hx : x = ∑ i : ι, rPolyTensorMap sh (piBSingle ℤ A i)
        (rPolyTensorMap sh (piBProj ℤ A i) x) := by
      refine rPolyTensor_induction (motive := fun x ↦
        x = ∑ i : ι, rPolyTensorMap sh (piBSingle ℤ A i)
          (rPolyTensorMap sh (piBProj ℤ A i) x)) (fun p m ↦ ?_)
        (fun u v hu hv ↦ by
          simp_rw [map_add, Finset.sum_add_distrib]; rw [← hu, ← hv]) x
      apply rPolyTensor_ext
      rw [rPolyTensor_sum_val]
      change ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] m =
        ∑ i : ι, ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] (piBSingle ℤ A i (piBProj ℤ A i m))
      rw [← TensorProduct.tmul_sum, piBMod_sum_single_proj]
    have hfx : ∀ y : RPolyTensor sh (piBMod ℤ B),
        y = ∑ j : κ, rPolyTensorMap sh (piBSingle ℤ B j)
          (rPolyTensorMap sh (piBProj ℤ B j) y) := fun y ↦ by
      refine rPolyTensor_induction (motive := fun y ↦
        y = ∑ j : κ, rPolyTensorMap sh (piBSingle ℤ B j)
          (rPolyTensorMap sh (piBProj ℤ B j) y)) (fun p m ↦ ?_)
        (fun u v hu hv ↦ by
          simp_rw [map_add, Finset.sum_add_distrib]; rw [← hu, ← hv]) y
      apply rPolyTensor_ext
      rw [rPolyTensor_sum_val]
      change ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] m =
        ∑ j : κ, ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] (piBSingle ℤ B j (piBProj ℤ B j m))
      rw [← TensorProduct.tmul_sum, piBMod_sum_single_proj]
    conv_lhs => rw [hfx (f x), hx, map_sum]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  rw [hsum]
  exact isBEquivRPoly_sum Finset.univ _ fun j _ ↦
    isBEquivRPoly_sum Finset.univ _ fun i _ ↦
      isBEquivRPoly_comp (isBEquivRPoly_of_map _)
        (isBEquivRPoly_comp (h i j) (isBEquivRPoly_of_map _))

abbrev barBRStepB (c : Fin 2) : RationalGL2.BMod ℤ :=
  if c = 0 then VmatDual else RationalGL2.charModule ℤ (-1) 1

def barBRStepEquiv (sh : MatrixShape) (c : Fin 2) :
    RPolyTensor sh (barBRStepB c) ≃ₗ[RPoly sh]
      ⋀[RPoly sh]^(c.val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh)) :=
  rPolyTensorBasisEquiv sh (barBRStepB c) (barWordStepBasis c) (barWordModStepBasis (RPoly sh) c)

abbrev barBRSummandB (MBase : ℕ → RationalGL2.BMod ℤ) (n : ℕ) (s : Fin n → Fin 2) :
    RationalGL2.BMod ℤ :=
  RationalGL2.tensorB ℤ
    (RationalGL2.tensorB ℤ (barWordBase n s)
      (MBase (Lib.General.Algebra.Determinantal.barWeight2 s)))
    (RationalGL2.charModule ℤ (-1) 1)

def barBRSummandEquiv (sh : MatrixShape) (M : ℕ → ModuleCat.{0} (RPoly sh))
    (MBase : ℕ → RationalGL2.BMod ℤ)
    (eM : ∀ k, RPolyTensor sh (MBase k) ≃ₗ[RPoly sh] (M k : Type))
    (n : ℕ) (s : Fin n → Fin 2) :
    RPolyTensor sh (barBRSummandB MBase n s) ≃ₗ[RPoly sh]
      (Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) n s ⊗[RPoly sh]
        M (Lib.General.Algebra.Determinantal.barWeight2 s)) :=
  (rPolyTensorCharEquiv sh _ (-1) 1).trans <|
    (rPolyTensorTensorEquiv sh (barWordBase n s)
      (MBase (Lib.General.Algebra.Determinantal.barWeight2 s))).trans <|
      TensorProduct.congr (barWordEquiv sh n s)
        (eM (Lib.General.Algebra.Determinantal.barWeight2 s))

abbrev barBRBase (MBase : ℕ → RationalGL2.BMod ℤ) : ℕ → RationalGL2.BMod ℤ
  | 0 => RationalGL2.trivialB ℤ
  | n + 1 => piBMod ℤ (fun s : Fin n → Fin 2 ↦ barBRSummandB MBase n s)

def barBREquiv (sh : MatrixShape) (M : ℕ → ModuleCat.{0} (RPoly sh))
    (MBase : ℕ → RationalGL2.BMod ℤ)
    (eM : ∀ k, RPolyTensor sh (MBase k) ≃ₗ[RPoly sh] (M k : Type)) :
    ∀ q : ℕ, RPolyTensor sh (barBRBase MBase q) ≃ₗ[RPoly sh]
      ((Lib.General.Algebra.Determinantal.barBRObjGen (RPoly sh) (Fin 2 → RPoly sh) M q) : Type)
  | 0 => rPolyTensorBasisEquiv sh (RationalGL2.trivialB ℤ)
      trivialBBasis (ext2Fin2Basis (RPoly sh))
  | n + 1 =>
    (rPolyTensorPiEquiv sh (fun s : Fin n → Fin 2 ↦ barBRSummandB MBase n s)).trans
      (LinearEquiv.piCongrRight fun s ↦ barBRSummandEquiv sh M MBase eM n s)

lemma barBRSummandEquiv_cast {sh : MatrixShape} {M : ℕ → ModuleCat.{0} (RPoly sh)}
    {MBase : ℕ → RationalGL2.BMod ℤ}
    (eM : ∀ k, RPolyTensor sh (MBase k) ≃ₗ[RPoly sh] (M k : Type))
    {a b : ℕ} (h : a = b) :
    (eM b).symm.toLinearMap.comp
      ((h ▸ (LinearMap.id : M a →ₗ[RPoly sh] M a) : M a →ₗ[RPoly sh] M b).comp (eM a).toLinearMap) =
      rPolyTensorMap sh (eqToHom (congrArg MBase h)) := by
  subst h
  simp [rPolyTensorMap_id]

lemma barBREquiv_proj (sh : MatrixShape) (M : ℕ → ModuleCat.{0} (RPoly sh))
    (MBase : ℕ → RationalGL2.BMod ℤ)
    (eM : ∀ k, RPolyTensor sh (MBase k) ≃ₗ[RPoly sh] (M k : Type))
    (n : ℕ) (t : Fin n → Fin 2) (z : RPolyTensor sh (barBRBase MBase (n + 1))) :
    barBRSummandEquiv sh M MBase eM n t
      (rPolyTensorMap sh (piBProj ℤ (fun u : Fin n → Fin 2 ↦ barBRSummandB MBase n u) t) z) =
      (barBREquiv sh M MBase eM (n + 1) z) t := by
  refine rPolyTensor_induction (motive := fun z ↦
    barBRSummandEquiv sh M MBase eM n t
      (rPolyTensorMap sh (piBProj ℤ _ t) z) =
      (barBREquiv sh M MBase eM (n + 1) z) t) (fun p m ↦ ?_)
    (fun u v hu hv ↦ by rw [map_add, map_add, map_add, Pi.add_apply, hu, hv]) z
  have hm_eq : m = ∑ u, piBSingle ℤ (fun u : Fin n → Fin 2 ↦ barBRSummandB MBase n u) u
      (piBProj ℤ (fun u : Fin n → Fin 2 ↦ barBRSummandB MBase n u) u m) :=
    (piBMod_sum_single_proj (fun u : Fin n → Fin 2 ↦ barBRSummandB MBase n u) m).symm
  have htm : rPolyTensorTmul (sh := sh) p m =
      ∑ u, rPolyTensorMap sh (piBSingle ℤ (fun u : Fin n → Fin 2 ↦ barBRSummandB MBase n u) u)
        (rPolyTensorTmul p (piBProj ℤ (fun u : Fin n → Fin 2 ↦ barBRSummandB MBase n u) u m)) := by
    conv_lhs => rw [hm_eq]
    apply rPolyTensor_ext; rw [rPolyTensor_sum_val]
    change ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] (∑ u, _) =
      ∑ u, ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] _
    exact TensorProduct.tmul_sum _ _ _
  rw [htm, map_sum, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hut : u = t
  · subst hut
    change barBRSummandEquiv sh M MBase eM n u
      (rPolyTensorMap sh (piBProj ℤ _ u) (rPolyTensorMap sh (piBSingle ℤ _ u) _)) =
      barBRSummandEquiv sh M MBase eM n u
        (rPolyTensorPiEquiv sh _ (rPolyTensorMap sh (piBSingle ℤ _ u) _) u)
    rw [rPolyTensorPiEquiv_apply_single_same]
    congr 1
    rw [rPolyTensorMap_tmul, rPolyTensorMap_tmul, piBProj_apply, piBSingle_apply, Pi.single_eq_same]
  · change barBRSummandEquiv sh M MBase eM n t
      (rPolyTensorMap sh (piBProj ℤ _ t) (rPolyTensorMap sh (piBSingle ℤ _ u) _)) =
      barBRSummandEquiv sh M MBase eM n t
        (rPolyTensorPiEquiv sh _ (rPolyTensorMap sh (piBSingle ℤ _ u) _) t)
    rw [rPolyTensorPiEquiv_apply_single_ne sh _ hut]
    congr 1
    rw [rPolyTensorMap_tmul, rPolyTensorMap_tmul, piBProj_apply, piBSingle_apply,
      Pi.single_eq_of_ne (Ne.symm hut)]
    exact congrArg RPolyTensor.mk (TensorProduct.tmul_zero _ _)

end GenericBarBRChain

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
