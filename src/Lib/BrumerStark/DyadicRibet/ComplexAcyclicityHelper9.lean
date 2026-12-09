module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper1
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper7
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper8
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

def tensorBPiRightIso (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : RationalGL2.BMod R) (B : ι → RationalGL2.BMod R) :
    RationalGL2.tensorB R A (piBMod R B) ≅ piBMod R (fun i ↦ RationalGL2.tensorB R A (B i)) :=
  let fHom : RationalGL2.tensorB R A (piBMod R B) ⟶
      piBMod R (fun i ↦ RationalGL2.tensorB R A (B i)) :=
    piBLift R (fun i ↦ RationalGL2.tensorB R A (B i))
      (RationalGL2.tensorB R A (piBMod R B))
      (fun i ↦ TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBProj R B i))
  let gHom : piBMod R (fun i ↦ RationalGL2.tensorB R A (B i)) ⟶
      RationalGL2.tensorB R A (piBMod R B) :=
    ∑ i : ι, piBProj R (fun i ↦ RationalGL2.tensorB R A (B i)) i ≫
      TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B i)
  have hgv : ∀ v : piBMod R (fun i ↦ RationalGL2.tensorB R A (B i)),
      gHom v = ∑ i : ι, TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B i) (v i) := by
    intro v
    have hsum : ∀ (s : Finset ι)
        (F : ι → (piBMod R (fun i ↦ RationalGL2.tensorB R A (B i)) ⟶
          RationalGL2.tensorB R A (piBMod R B))),
        (∑ i ∈ s, F i) v = ∑ i ∈ s, (F i) v := by
      intro s F
      induction s using Finset.induction_on with
      | empty => rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (F a + ∑ i ∈ s, F i) v = (F a) v + ∑ i ∈ s, (F i) v
        rw [← ih]
        rfl
    dsimp only [gHom]
    rw [hsum Finset.univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B i)
        ((piBProj R (fun j ↦ RationalGL2.tensorB R A (B j)) i) v) = _
    rw [piBProj_apply]
  have hfj : ∀ (u : RationalGL2.tensorB R A (piBMod R B)) (j : ι),
      (fHom u) j = TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBProj R B j) u := fun u j ↦ by
    dsimp only [fHom, piBLift]
    exact TauCeti.Comodule.piLift_apply _ _ _ u j
  { hom := fHom
    inv := gHom
    hom_inv_id := by
      refine tensorB_ext fun a m ↦ ?_
      change gHom (fHom (a ⊗ₜ[R] m)) = a ⊗ₜ[R] m
      rw [hgv]
      have hterm : ∀ i : ι,
          TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B i)
              ((fHom (a ⊗ₜ[R] m)) i) =
            (a ⊗ₜ[R] (piBSingle R B i (m i)) : RationalGL2.tensorB R A (piBMod R B)) := fun i ↦ by
        let am : RationalGL2.tensorB R A (piBMod R B) := a ⊗ₜ[R] m
        change TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B i) ((fHom am) i) = _
        rw [hfj am i]
        change TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B i)
            (TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBProj R B i) (a ⊗ₜ[R] m)) = _
        have h1 : (TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBProj R B i)) (a ⊗ₜ[R] m) =
            a ⊗ₜ[R] (piBProj R B i) m :=
          TauCeti.Comodule.Hom.tensorMap_tmul (𝟙 A) (piBProj R B i) a m
        have h2 : (TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B i))
              (a ⊗ₜ[R] (piBProj R B i) m) =
            a ⊗ₜ[R] (piBSingle R B i) ((piBProj R B i) m) :=
          TauCeti.Comodule.Hom.tensorMap_tmul (𝟙 A) (piBSingle R B i) a ((piBProj R B i) m)
        change TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B i)
            ((TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBProj R B i)) (a ⊗ₜ[R] m)) = _
        rw [h1, h2, piBProj_apply]
      have hsum_tmul :
          (∑ i : ι, (a ⊗ₜ[R] (piBSingle R B i (m i)) :
              RationalGL2.tensorB R A (piBMod R B))) =
            a ⊗ₜ[R] (∑ i : ι, piBSingle R B i (m i)) := by
        dsimp only [RationalGL2.tensorB]
        rw [← TensorProduct.tmul_sum]
      simp_rw [hterm]
      rw [hsum_tmul, piBMod_sum_single B m]
    inv_hom_id := by
      apply TauCeti.ComoduleCat.hom_ext
      intro v
      refine funext fun j ↦ ?_
      change (fHom (gHom v)) j = v j
      rw [hfj, hgv v, map_sum]
      refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
      · let step1 : RationalGL2.tensorB R A (B i) ⟶ RationalGL2.tensorB R A (piBMod R B) :=
          TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B i)
        let step2 : RationalGL2.tensorB R A (piBMod R B) ⟶ RationalGL2.tensorB R A (B j) :=
          TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBProj R B j)
        have hzero : step1 ≫ step2 = 0 := by
          refine tensorB_ext fun a x ↦ ?_
          have h1 : (step1 (a ⊗ₜ[R] x) : ↥(RationalGL2.tensorB R A (piBMod R B))) =
              a ⊗ₜ[R] (piBSingle R B i) x :=
            TauCeti.Comodule.Hom.tensorMap_tmul (𝟙 A) (piBSingle R B i) a x
          have h2 : (step2 (a ⊗ₜ[R] (piBSingle R B i) x) : ↥(RationalGL2.tensorB R A (B j))) =
              a ⊗ₜ[R] (piBProj R B j) ((piBSingle R B i) x) :=
            TauCeti.Comodule.Hom.tensorMap_tmul (𝟙 A) (piBProj R B j) a ((piBSingle R B i) x)
          change step2 (step1 (a ⊗ₜ[R] x)) = 0
          rw [h1, h2, piBProj_apply, piBSingle_apply, Pi.single_eq_of_ne (Ne.symm hij)]
          dsimp only [RationalGL2.tensorB]
          rw [TensorProduct.tmul_zero]
          rfl
        exact congrArg (fun h : RationalGL2.tensorB R A (B i) ⟶ RationalGL2.tensorB R A (B j) ↦
          h (v i)) hzero
      · let step1 : RationalGL2.tensorB R A (B j) ⟶ RationalGL2.tensorB R A (piBMod R B) :=
          TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBSingle R B j)
        let step2 : RationalGL2.tensorB R A (piBMod R B) ⟶ RationalGL2.tensorB R A (B j) :=
          TauCeti.Comodule.Hom.tensorMap (𝟙 A) (piBProj R B j)
        have hid : step1 ≫ step2 = 𝟙 (RationalGL2.tensorB R A (B j)) := by
          refine tensorB_ext fun a x ↦ ?_
          have h1 : (step1 (a ⊗ₜ[R] x) : ↥(RationalGL2.tensorB R A (piBMod R B))) =
              a ⊗ₜ[R] (piBSingle R B j) x :=
            TauCeti.Comodule.Hom.tensorMap_tmul (𝟙 A) (piBSingle R B j) a x
          have h2 : (step2 (a ⊗ₜ[R] (piBSingle R B j) x) : ↥(RationalGL2.tensorB R A (B j))) =
              a ⊗ₜ[R] (piBProj R B j) ((piBSingle R B j) x) :=
            TauCeti.Comodule.Hom.tensorMap_tmul (𝟙 A) (piBProj R B j) a ((piBSingle R B j) x)
          change step2 (step1 (a ⊗ₜ[R] x)) = a ⊗ₜ[R] x
          rw [h1, h2, piBProj_apply, piBSingle_apply, Pi.single_eq_same]
        exact congrArg (fun h : RationalGL2.tensorB R A (B j) ⟶ RationalGL2.tensorB R A (B j) ↦
          h (v j)) hid }

lemma borelCohomology_tensorRPoly_pi_subsingleton (sh : MatrixShape)
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → RationalGL2.BMod ℤ)
    (hB : ∀ i : ι, ∃ (m : ℕ), Nonempty (B i ≅ (RationalGL2.resB ℤ).obj (adTensorPow ℤ m)))
    {k : ℕ} (hk : 1 ≤ k) :
    Subsingleton (RationalGL2.borelCohomology ℤ
      (RationalGL2.tensorB ℤ (RPolyBMod sh) (piBMod ℤ B)) k) := by
  refine borelCohomology_subsingleton_of_iso (tensorBPiRightIso ℤ (RPolyBMod sh) B) ?_
  refine borelCohomology_piBMod_subsingleton _ k fun i ↦ ?_
  obtain ⟨m, ⟨e⟩⟩ := hB i
  have e' : RationalGL2.tensorB ℤ (RPolyBMod sh) (B i) ≅
      RationalGL2.tensorB ℤ ((RationalGL2.resB ℤ).obj (adTensorPow ℤ m)) (RPolyBMod sh) :=
    (tensorBComm ℤ (RPolyBMod sh) (B i)).trans (tensorBMapIso ℤ e (Iso.refl _))
  exact borelCohomology_subsingleton_of_iso e'
    (borelCohomology_adTensorPow_rPoly_acyclic sh m hk)

structure RPolyBChainMap {sh : MatrixShape} (P Q : RPolyBChain sh) where
  f : P.C ⟶ Q.C
  equiv : ∀ q : ℕ, IsBEquivRPoly sh (P.base q) (Q.base q)
    ((Q.equiv q).symm.toLinearMap.comp ((f.f q).hom.comp (P.equiv q).toLinearMap))

def toBChainMap' {sh : MatrixShape} {P Q : RPolyBChain sh} (M : RPolyBChainMap P Q) :
    toBChainComplex P ⟶ toBChainComplex Q :=
  toBChainMap M.f M.equiv

lemma rPolyTensorMap_id (sh : MatrixShape) (A : RationalGL2.BMod ℤ) :
    rPolyTensorMap sh (𝟙 A) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  apply congrArg RPolyTensor.mk
  have hid : (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
      (RationalGL2.toBLinearMap ℤ (𝟙 A)) :
      (↥(RPolyBMod sh) ⊗[ℤ] ↥A) →ₗ[ℤ] _) = LinearMap.id :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact LinearMap.congr_fun hid x.val

lemma rPolyTensorPiEquiv_apply_single_same (sh : MatrixShape)
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → RationalGL2.BMod ℤ) (j : ι)
    (y : RPolyTensor sh (B j)) :
    rPolyTensorPiEquiv sh B (rPolyTensorMap sh (piBSingle ℤ B j) y) j = y := by
  change rPolyTensorMap sh (piBProj ℤ B j) (rPolyTensorMap sh (piBSingle ℤ B j) y) = y
  induction y using rPolyTensor_induction with
  | htmul p b =>
    change rPolyTensorTmul p (piBProj ℤ B j (piBSingle ℤ B j b)) = rPolyTensorTmul p b
    rw [piBProj_apply, piBSingle_apply, Pi.single_eq_same]
  | hadd u v hu hv =>
    rw [map_add, map_add, hu, hv]

lemma rPolyTensorPiEquiv_apply_single_ne (sh : MatrixShape)
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → RationalGL2.BMod ℤ) {i j : ι}
    (hij : i ≠ j) (y : RPolyTensor sh (B i)) :
    rPolyTensorPiEquiv sh B (rPolyTensorMap sh (piBSingle ℤ B i) y) j = 0 := by
  change rPolyTensorMap sh (piBProj ℤ B j) (rPolyTensorMap sh (piBSingle ℤ B i) y) = 0
  induction y using rPolyTensor_induction with
  | htmul p b =>
    change rPolyTensorTmul p (piBProj ℤ B j (piBSingle ℤ B i b)) = 0
    rw [piBProj_apply, piBSingle_apply, Pi.single_eq_of_ne (Ne.symm hij)]
    exact congrArg RPolyTensor.mk (TensorProduct.tmul_zero _ _)
  | hadd u v hu hv =>
    rw [map_add, map_add, hu, hv, zero_add]

lemma rPolyTensorMap_tensorMap_equiv (sh : MatrixShape)
    {A₁ A₂ B₁ B₂ : RationalGL2.BMod ℤ} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    (rPolyTensorTensorEquiv sh A₂ B₂).toLinearMap.comp
        (rPolyTensorMap sh (TauCeti.Comodule.Hom.tensorMap f g :
          RationalGL2.tensorB ℤ A₁ B₁ ⟶ RationalGL2.tensorB ℤ A₂ B₂)) =
      (TensorProduct.map (rPolyTensorMap sh f) (rPolyTensorMap sh g)).comp
        (rPolyTensorTensorEquiv sh A₁ B₁).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using rPolyTensor_induction with
  | htmul p ab =>
    let toTen : (↥A₁ ⊗[ℤ] ↥B₁) →ₗ[ℤ] ↥(RationalGL2.tensorB ℤ A₁ B₁) :=
      { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hab : ∀ z : ↥A₁ ⊗[ℤ] ↥B₁,
        rPolyTensorTensorEquiv sh A₂ B₂
            (rPolyTensorMap sh (TauCeti.Comodule.Hom.tensorMap f g :
              RationalGL2.tensorB ℤ A₁ B₁ ⟶ RationalGL2.tensorB ℤ A₂ B₂)
              (rPolyTensorTmul p (toTen z))) =
          TensorProduct.map (rPolyTensorMap sh f) (rPolyTensorMap sh g)
            (rPolyTensorTensorEquiv sh A₁ B₁ (rPolyTensorTmul p (toTen z))) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        change rPolyTensorTensorEquiv sh A₂ B₂
            (rPolyTensorTmul p (f a ⊗ₜ[ℤ] g b)) =
          TensorProduct.map (rPolyTensorMap sh f) (rPolyTensorMap sh g)
            (rPolyTensorTensorEquiv sh A₁ B₁ (rPolyTensorTmul p (a ⊗ₜ[ℤ] b)))
        rw [rPolyTensorTensorEquiv_apply_tmul, rPolyTensorTensorEquiv_apply_tmul,
          TensorProduct.map_tmul]
        rfl
      | add u v hu hv =>
        have h1 : rPolyTensorTmul (sh := sh) p (toTen (u + v)) =
            rPolyTensorTmul p (toTen u) + rPolyTensorTmul p (toTen v) :=
          congrArg RPolyTensor.mk (TensorProduct.tmul_add _ _ _)
        rw [h1, map_add, map_add, map_add, map_add, hu, hv]
    exact hab ab
  | hadd u v hu hv =>
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hu hv ⊢
    rw [map_add, map_add, map_add, map_add, hu, hv]

def qCastGen (R : Type) [CommRing R] (M : ℕ → ModuleCat.{0} R)
    {a b : ℕ} (h : a = b) : ↥(M a) →ₗ[R] ↥(M b) :=
  h ▸ (LinearMap.id : ↥(M a) →ₗ[R] ↥(M a))

lemma rPolyTensorMap_eqToHom_equiv {sh : MatrixShape} (Q : RPolyBChain sh)
    {a b : ℕ} (h : a = b) :
    (Q.equiv b).toLinearMap.comp (rPolyTensorMap sh (eqToHom (congrArg Q.base h))) =
      (qCastGen (RPoly sh) Q.C.X h).comp (Q.equiv a).toLinearMap := by
  subst h
  refine LinearMap.ext fun x ↦ ?_
  change Q.equiv a (rPolyTensorMap sh (𝟙 (Q.base a)) x) = Q.equiv a x
  rw [rPolyTensorMap_id]
  rfl

lemma tensorChainComplex_d_apply (R : Type) [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (x : (tensorChainComplex R P Q).X (n + 1)) (p : Fin (n + 1)) :
    (((tensorChainComplex R P Q).d (n + 1) n).hom x) p =
      TensorProduct.map (P.d (p.1 + 1) p.1).hom
        (qCastGen R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1))
        (x ⟨p.1 + 1, by omega⟩) +
      ((-1 : R) ^ p.1) • TensorProduct.map LinearMap.id
        ((Q.d ((n - p.1) + 1) (n - p.1)).hom.comp
          (qCastGen R Q.X (by omega : n + 1 - p.1 = (n - p.1) + 1)))
        (x ⟨p.1, by omega⟩) := by
  have hd : (tensorChainComplex R P Q).d (n + 1) n = tensorChainDiff R P Q n := by
    simp [tensorChainComplex]
  have hx : (((tensorChainComplex R P Q).d (n + 1) n).hom x) p =
      (TensorProduct.map (P.d (p.1 + 1) p.1).hom LinearMap.id)
        ((TensorProduct.map LinearMap.id (qCastGen R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1)))
          (x ⟨p.1 + 1, by omega⟩)) +
      ((-1 : R) ^ p.1) • (TensorProduct.map LinearMap.id (Q.d ((n - p.1) + 1) (n - p.1)).hom)
        ((TensorProduct.map LinearMap.id (qCastGen R Q.X (by omega : n + 1 - p.1 = (n - p.1) + 1)))
          (x ⟨p.1, by omega⟩)) := by
    rw [hd]
    rfl
  rw [hx, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id,
    LinearMap.id_comp, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]

def idRPolyBChainMap {sh : MatrixShape} (P : RPolyBChain sh) : RPolyBChainMap P P where
  f := 𝟙 P.C
  equiv q := by
    have h : ((P.equiv q).symm.toLinearMap.comp
        (((𝟙 P.C : P.C ⟶ P.C).f q).hom.comp (P.equiv q).toLinearMap)) =
        rPolyTensorMap sh (𝟙 (P.base q)) := by
      refine LinearMap.ext fun x ↦ ?_
      change (P.equiv q).symm (P.equiv q x) = rPolyTensorMap sh (𝟙 (P.base q)) x
      rw [LinearEquiv.symm_apply_apply, rPolyTensorMap_id, LinearMap.id_apply]
    exact isBEquivRPoly_congr h.symm (isBEquivRPoly_of_map (𝟙 (P.base q)))


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
