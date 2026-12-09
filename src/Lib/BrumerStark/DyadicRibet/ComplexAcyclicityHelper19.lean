module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper13b
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper18b
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section Deg0Trivial

def piBModUniqueIso (R : Type) [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (i0 : ι) (huniq : ∀ i : ι, i = i0) (A : ι → RationalGL2.BMod R) :
    piBMod R A ≅ A i0 where
  hom := piBProj R A i0
  inv := piBSingle R A i0
  hom_inv_id := by
    apply TauCeti.ComoduleCat.hom_ext
    intro v
    refine funext fun i ↦ ?_
    rw [huniq i]
    change (piBSingle R A i0 ((piBProj R A i0) v)) i0 = v i0
    rw [piBProj_apply, piBSingle_apply, Pi.single_eq_same]
  inv_hom_id := by
    apply TauCeti.ComoduleCat.hom_ext
    intro a
    change (piBProj R A i0) ((piBSingle R A i0) a) = a
    rw [piBProj_apply, piBSingle_apply, Pi.single_eq_same]

lemma rPolyTensorMap_comp (sh : MatrixShape) {A B C : RationalGL2.BMod ℤ}
    (f : A ⟶ B) (g : B ⟶ C) :
    (rPolyTensorMap sh g).comp (rPolyTensorMap sh f) = rPolyTensorMap sh (f ≫ g) := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using rPolyTensor_induction with
  | htmul q m => rfl
  | hadd u v hu hv =>
    simp only [LinearMap.comp_apply, map_add] at hu hv ⊢
    rw [hu, hv]

def rPolyTensorEquivOfTriv (sh : MatrixShape) {M : RationalGL2.BMod ℤ}
    (e0 : M ≅ RationalGL2.trivialB ℤ) : RPolyTensor sh M ≃ₗ[RPoly sh] RPoly sh :=
  let eUnit : RPolyTensor sh (RationalGL2.trivialB ℤ) ≃ₗ[RPoly sh] RPoly sh :=
    (unitRPolyBChain sh).equiv 0
  LinearEquiv.ofLinearMap
    (eUnit.toLinearMap.comp (rPolyTensorMap sh e0.hom))
    ((rPolyTensorMap sh e0.inv).comp eUnit.symm.toLinearMap)
    (LinearMap.ext fun p ↦ by
      change eUnit (((rPolyTensorMap sh e0.hom).comp (rPolyTensorMap sh e0.inv)) (eUnit.symm p)) = p
      rw [rPolyTensorMap_comp, e0.inv_hom_id, rPolyTensorMap_id, LinearMap.id_apply,
        LinearEquiv.apply_symm_apply])
    (LinearMap.ext fun x ↦ by
      change rPolyTensorMap sh e0.inv (eUnit.symm (eUnit (rPolyTensorMap sh e0.hom x))) = x
      rw [LinearEquiv.symm_apply_apply]
      change ((rPolyTensorMap sh e0.inv).comp (rPolyTensorMap sh e0.hom)) x = x
      rw [rPolyTensorMap_comp, e0.hom_inv_id, rPolyTensorMap_id, LinearMap.id_apply])

def bIsoRPolyOfTriv (sh : MatrixShape) {M : RationalGL2.BMod ℤ}
    (e0 : M ≅ RationalGL2.trivialB ℤ) :
    RationalGL2.tensorB ℤ (RPolyBMod sh) M ≅ RPolyBMod sh :=
  (tensorBMapIso ℤ (Iso.refl (RPolyBMod sh)) e0).trans (tensorBRid ℤ (RPolyBMod sh))

lemma bIsoRPolyOfTriv_hom_apply (sh : MatrixShape) {M : RationalGL2.BMod ℤ}
    (e0 : M ≅ RationalGL2.trivialB ℤ) (x : RationalGL2.tensorB ℤ (RPolyBMod sh) M) :
    ((bIsoRPolyOfTriv sh e0).hom x : RPoly sh) = rPolyTensorEquivOfTriv sh e0 ⟨x⟩ := by
  suffices ∀ y : RPolyTensor sh M,
      ((bIsoRPolyOfTriv sh e0).hom y.val : RPoly sh) = rPolyTensorEquivOfTriv sh e0 y from
    this ⟨x⟩
  intro y
  induction y using rPolyTensor_induction with
  | htmul p m =>
    let pB : ↥(RPolyBMod sh) := p
    let c : ℤ := e0.hom m
    have hL : ((bIsoRPolyOfTriv sh e0).hom (rPolyTensorTmul p m).val : RPoly sh) = c • p := by
      change ((TensorProduct.rid ℤ ↥(RPolyBMod sh)) (pB ⊗ₜ[ℤ] c) : RPoly sh) = c • p
      rw [TensorProduct.rid_tmul]
      exact intModule_smul_eq_zsmul _ c pB
    have hR : rPolyTensorEquivOfTriv sh e0 (rPolyTensorTmul p m) = c • p := by
      change (TensorProduct.rid ℤ (RPoly sh)) (p ⊗ₜ[ℤ] c) = c • p
      rw [TensorProduct.rid_tmul]
    rw [hL, hR]
  | hadd u v hu hv =>
    have hval : (u + v).val = u.val + v.val := rfl
    rw [hval, map_add, map_add]
    exact congrArg₂ (· + ·) hu hv

lemma rPolyTensorEquivOfTriv_symm_apply (sh : MatrixShape) {M : RationalGL2.BMod ℤ}
    (e0 : M ≅ RationalGL2.trivialB ℤ) (p : RPoly sh) :
    (rPolyTensorEquivOfTriv sh e0).symm p =
      p • rPolyTensorTmul 1 (e0.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))) := by
  change rPolyTensorMap sh e0.inv
      (rPolyTensorTmul p ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))) = _
  change rPolyTensorTmul p (e0.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))) = _
  rw [rPolyTensor_smul_tmul, mul_one]

def Deg0Compat {sh : MatrixShape} {P Q : RPolyBChain sh} (φ : RPolyBChainMap P Q)
    (eP : P.base 0 ≅ RationalGL2.trivialB ℤ) (eQ : Q.base 0 ≅ RationalGL2.trivialB ℤ) : Prop :=
  (Q.equiv 0).symm ((φ.f.f 0).hom
      (P.equiv 0 (rPolyTensorTmul 1 (eP.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)))))) =
    rPolyTensorTmul 1 (eQ.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)))

lemma deg0Compat_bHom {sh : MatrixShape} {P Q : RPolyBChain sh} (φ : RPolyBChainMap P Q)
    (eP : P.base 0 ≅ RationalGL2.trivialB ℤ) (eQ : Q.base 0 ≅ RationalGL2.trivialB ℤ)
    (h : Deg0Compat φ eP eQ) :
    ((toBChainMap φ.f φ.equiv).f 0) ≫ (bIsoRPolyOfTriv sh eQ).hom =
      (bIsoRPolyOfTriv sh eP).hom := by
  refine extBHom fun x ↦ ?_
  let x0 : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (P.base 0)) := x
  let y0 : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (Q.base 0)) :=
    ((toBChainMap φ.f φ.equiv).f 0) x
  let p : RPoly sh := rPolyTensorEquivOfTriv sh eP ⟨x0⟩
  have hx : (⟨x0⟩ : RPolyTensor sh (P.base 0)) =
      p • rPolyTensorTmul 1 (eP.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))) := by
    rw [← rPolyTensorEquivOfTriv_symm_apply, LinearEquiv.symm_apply_apply]
  change ((bIsoRPolyOfTriv sh eQ).hom y0 : RPoly sh) =
    ((bIsoRPolyOfTriv sh eP).hom x0 : RPoly sh)
  rw [bIsoRPolyOfTriv_hom_apply, bIsoRPolyOfTriv_hom_apply]
  change rPolyTensorEquivOfTriv sh eQ ((Q.equiv 0).symm ((φ.f.f 0).hom (P.equiv 0 ⟨x0⟩))) = p
  rw [hx, map_smul, map_smul, map_smul, h, map_smul]
  have h1 : rPolyTensorEquivOfTriv sh eQ
      (rPolyTensorTmul 1 (eQ.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)))) = 1 := by
    have := rPolyTensorEquivOfTriv_symm_apply sh eQ 1
    rw [one_smul] at this
    rw [← this, LinearEquiv.apply_symm_apply]
  rw [h1, smul_eq_mul, mul_one]

def koszulCBase0Iso (sh : MatrixShape) :
    koszulCBase sh 0 ≅ RationalGL2.trivialB ℤ :=
  (piBModUniqueIso ℤ (⟨∅, by simp⟩ : Set.powersetCard (Fin (sh.k + sh.s)) 0)
    (fun U ↦ Subtype.ext (Finset.card_eq_zero.mp U.2)) _).trans (charModuleZeroIso ℤ)

def koszulDBase0Iso (sh : MatrixShape) :
    koszulDBase sh 0 ≅ RationalGL2.trivialB ℤ :=
  piBModUniqueIso ℤ (⟨∅, by simp⟩ : Set.powersetCard (Fin (sh.k + sh.s)) 0)
    (fun U ↦ Subtype.ext (Finset.card_eq_zero.mp U.2)) _

lemma deg0Compat_koszul (sh : MatrixShape) :
    Deg0Compat (koszulRPolyBChainMap sh) (koszulCBase0Iso sh) (koszulDBase0Iso sh) := by
  let U0 : Set.powersetCard (Fin (sh.k + sh.s)) 0 := ⟨∅, by simp⟩
  let bC := piBModCharBasis (ι := Set.powersetCard (Fin (sh.k + sh.s)) 0)
    ((0 : ℕ) : ℤ) (-((0 : ℕ) : ℤ))
  let bD := piBModProdBasis (ι := Set.powersetCard (Fin (sh.k + sh.s)) 0)
    (tensorPowB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) 0)
    (tensorPowBBasis adBasis 0)
  have hCinv : (koszulCBase0Iso sh).inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) = bC U0 := by
    let x1 : ↥(RationalGL2.charModule ℤ 0 0) := (1 : ℤ)
    have h1 : bC U0 = piBSingle ℤ (fun _ : Set.powersetCard (Fin (sh.k + sh.s)) 0 ↦
        RationalGL2.charModule ℤ 0 0) U0 x1 :=
      piBModCharBasisR_apply ℤ 0 0 U0
    rw [h1]
    rfl
  have hDinv : (koszulDBase0Iso sh).inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) = bD (U0, Fin.elim0) := by
    rw [piBModProdBasis_apply]
    have h0 : tensorPowBBasis adBasis 0 Fin.elim0 = ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) :=
      tensorPowBBasis_zero adBasis Fin.elim0
    change piBSingle ℤ (fun _ : Set.powersetCard (Fin (sh.k + sh.s)) 0 ↦
        tensorPowB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) 0) U0
        ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) = _
    rw [h0]
  dsimp only [Deg0Compat]
  change (koszulDEquiv sh 0).symm
    (((koszulFactorMap sh).f 0).hom
      (koszulCEquiv sh 0 (rPolyTensorTmul 1
        ((koszulCBase0Iso sh).inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)))))) =
    rPolyTensorTmul 1 ((koszulDBase0Iso sh).inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)))
  rw [hCinv, hDinv]
  dsimp only [bC]
  rw [koszulCEquiv_tmul, one_smul]
  have hmap : ((koszulFactorMap sh).f 0).hom
      (((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower 0) U0) =
      exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) 0
        (U0, Fin.elim0) := by
    apply Subtype.ext
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPowerDistinctBasis_apply]
    change exteriorPower.map 0
        (LinearMap.pi fun u ↦ (jKoszul sh).comp (LinearMap.proj u))
        (exteriorPower.ιMulti (RPoly sh) 0 _) = _
    rw [exteriorPower.map_apply_ιMulti]
    congr 1; funext i; exact Fin.elim0 i
  rw [hmap, koszulDEquiv_symm_basis]

lemma deg0Compat_br (sh : MatrixShape) (v : Fin sh.s) :
    Deg0Compat (brRPolyBChainMap sh v) (Iso.refl _) (Iso.refl _) := by
  dsimp only [Deg0Compat]
  let MC : ℕ → ModuleCat.{0} (RPoly sh) :=
    fun k ↦ ModuleCat.of (RPoly sh) (⋀[RPoly sh]^k (Fin (sh.m v) → RPoly sh))
  let MD : ℕ → ModuleCat.{0} (RPoly sh) :=
    fun k ↦ ModuleCat.of (RPoly sh)
      (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
        (Fin 2 → RPoly sh) k)
  change (barBREquiv sh MD (brDMBase sh v) (brDMEquiv sh v) 0).symm
    (((brFactorMap sh v).f 0).hom
      (barBREquiv sh MC (brCMBase sh v) (brCMEquiv sh v) 0
        (rPolyTensorTmul 1 ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))))) =
    rPolyTensorTmul 1 ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))
  have hval : ((brFactorMap sh v).f 0).hom
      (barBREquiv sh MC (brCMBase sh v) (brCMEquiv sh v) 0
        (rPolyTensorTmul 1 ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)))) =
      barBREquiv sh MD (brDMBase sh v) (brDMEquiv sh v) 0
        (rPolyTensorTmul 1 ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))) := rfl
  rw [hval, LinearEquiv.symm_apply_apply]

def tensorBase0Iso {sh : MatrixShape} {P Q : RPolyBChain sh}
    (eP : P.base 0 ≅ RationalGL2.trivialB ℤ) (eQ : Q.base 0 ≅ RationalGL2.trivialB ℤ) :
    (tensorRPolyBChain P Q).base 0 ≅ RationalGL2.trivialB ℤ :=
  (piBModUniqueIso ℤ (0 : Fin 1) (fun i ↦ Fin.eq_zero i) _).trans
    ((tensorBMapIso ℤ eP eQ).trans (tensorBRid ℤ (RationalGL2.trivialB ℤ)))

lemma deg0Compat_tensor {sh : MatrixShape} {P₁ P₂ Q₁ Q₂ : RPolyBChain sh}
    (f : RPolyBChainMap P₁ P₂) (g : RPolyBChainMap Q₁ Q₂)
    (eP₁ : P₁.base 0 ≅ RationalGL2.trivialB ℤ) (eP₂ : P₂.base 0 ≅ RationalGL2.trivialB ℤ)
    (eQ₁ : Q₁.base 0 ≅ RationalGL2.trivialB ℤ) (eQ₂ : Q₂.base 0 ≅ RationalGL2.trivialB ℤ)
    (hf : Deg0Compat f eP₁ eP₂) (hg : Deg0Compat g eQ₁ eQ₂) :
    Deg0Compat (tensorRPolyBChainMap f g) (tensorBase0Iso eP₁ eQ₁) (tensorBase0Iso eP₂ eQ₂) := by
  dsimp only [Deg0Compat]
  have hinv : ∀ {P Q : RPolyBChain sh} (eP : P.base 0 ≅ RationalGL2.trivialB ℤ)
      (eQ : Q.base 0 ≅ RationalGL2.trivialB ℤ),
      (tensorBase0Iso eP eQ).inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) =
        piBSingle ℤ (fun p : Fin 1 ↦ RationalGL2.tensorB ℤ (P.base p.1) (Q.base (0 - p.1)))
          0 (eP.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) ⊗ₜ[ℤ]
            eQ.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))) := fun {P Q} eP eQ ↦ by
    change piBSingle ℤ (fun p : Fin 1 ↦ RationalGL2.tensorB ℤ (P.base p.1) (Q.base (0 - p.1)))
      (0 : Fin 1)
      (TensorProduct.map (RationalGL2.toBLinearMap ℤ eP.inv) (RationalGL2.toBLinearMap ℤ eQ.inv)
        ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))) = _
    rfl
  rw [hinv eP₁ eQ₁, hinv eP₂ eQ₂]
  apply ((tensorRPolyBChain P₂ Q₂).equiv 0).injective
  rw [LinearEquiv.apply_symm_apply]
  refine funext fun j ↦ ?_
  rw [Fin.eq_zero j]
  have heval : ∀ {P Q : RPolyBChain sh} (a : P.base 0) (b : Q.base 0),
      ((tensorRPolyBChain P Q).equiv 0)
        (rPolyTensorTmul 1 (piBSingle ℤ
          (fun p : Fin 1 ↦ RationalGL2.tensorB ℤ (P.base p.1) (Q.base (0 - p.1))) 0 (a ⊗ₜ[ℤ] b))) 0 =
        P.equiv 0 (rPolyTensorTmul 1 a) ⊗ₜ[RPoly sh] Q.equiv 0 (rPolyTensorTmul 1 b) := fun {P Q} a b ↦ by
    let fam : Fin 1 → RationalGL2.BMod ℤ :=
      fun p ↦ RationalGL2.tensorB ℤ (P.base p.1) (Q.base (0 - p.1))
    change TensorProduct.congr (P.equiv 0) (Q.equiv 0)
      (rPolyTensorTensorEquiv sh (P.base 0) (Q.base 0)
        (rPolyTensorPiEquiv sh fam
          (rPolyTensorMap sh (piBSingle ℤ fam (0 : Fin 1)) (rPolyTensorTmul 1 (a ⊗ₜ[ℤ] b))) 0)) = _
    rw [rPolyTensorPiEquiv_apply_single_same, rPolyTensorTensorEquiv_apply_tmul,
      TensorProduct.congr_tmul]
  change TensorProduct.map (f.f.f 0).hom (g.f.f 0).hom
    (((tensorRPolyBChain P₁ Q₁).equiv 0)
      (rPolyTensorTmul 1 (piBSingle ℤ _ 0
        (eP₁.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) ⊗ₜ[ℤ]
          eQ₁.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))))) 0) = _
  rw [heval, heval, TensorProduct.map_tmul]
  have hf' : (f.f.f 0).hom
      (P₁.equiv 0 (rPolyTensorTmul 1 (eP₁.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))))) =
      P₂.equiv 0 (rPolyTensorTmul 1 (eP₂.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)))) := by
    have := congrArg (P₂.equiv 0) hf
    rwa [LinearEquiv.apply_symm_apply] at this
  have hg' : (g.f.f 0).hom
      (Q₁.equiv 0 (rPolyTensorTmul 1 (eQ₁.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ))))) =
      Q₂.equiv 0 (rPolyTensorTmul 1 (eQ₂.inv ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)))) := by
    have := congrArg (Q₂.equiv 0) hg
    rwa [LinearEquiv.apply_symm_apply] at this
  rw [hf', hg']

end Deg0Trivial

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
