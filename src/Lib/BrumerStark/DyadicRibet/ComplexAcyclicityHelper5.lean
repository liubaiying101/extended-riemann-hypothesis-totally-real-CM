module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper3
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper4
public import Lib.BrumerStark.DyadicRibet.ComplexConstruction
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

structure RPolyTensor (sh : MatrixShape) (M : RationalGL2.BMod ℤ) : Type where
  val : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) M)

instance (sh : MatrixShape) (M : RationalGL2.BMod ℤ) :
    AddCommGroup (RPolyTensor sh M) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := congrArg RPolyTensor.mk (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := congrArg RPolyTensor.mk (zero_add x.val)
  add_zero x := congrArg RPolyTensor.mk (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg RPolyTensor.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg RPolyTensor.mk (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := congrArg RPolyTensor.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg RPolyTensor.mk (by
    change (Int.ofNat n.succ) • x.val = ((n : ℤ) • x.val) + x.val
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n x := congrArg RPolyTensor.mk (by
    change (Int.negSucc n) • x.val = -((n.succ : ℤ) • x.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  neg_add_cancel x := congrArg RPolyTensor.mk (neg_add_cancel x.val)
  add_comm x y := congrArg RPolyTensor.mk (add_comm x.val y.val)

instance (sh : MatrixShape) (M : RationalGL2.BMod ℤ) :
    Module (RPoly sh) (RPolyTensor sh M) where
  smul p x := ⟨lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 M p x.val⟩
  one_smul x := congrArg RPolyTensor.mk (lmulRPolyB_one ℤ (R0Ring sh) sh.r sh.B0 M x.val)
  mul_smul p q x := congrArg RPolyTensor.mk (lmulRPolyB_mul ℤ (R0Ring sh) sh.r sh.B0 M p q x.val)
  smul_zero p := congrArg RPolyTensor.mk (lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 M p).map_zero
  smul_add p x y := congrArg RPolyTensor.mk ((lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 M p).map_add x.val y.val)
  add_smul p q x := congrArg RPolyTensor.mk (lmulRPolyB_add ℤ (R0Ring sh) sh.r sh.B0 M p q x.val)
  zero_smul x := congrArg RPolyTensor.mk (lmulRPolyB_zero ℤ (R0Ring sh) sh.r sh.B0 M x.val)

def rPolyTensorTmul {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (p : RPoly sh) (m : M) : RPolyTensor sh M :=
  ⟨(p : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] m⟩

lemma rPolyTensor_smul_tmul {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (p q : RPoly sh) (m : M) :
    p • rPolyTensorTmul q m = rPolyTensorTmul (p * q) m :=
  congrArg RPolyTensor.mk (lmulRPolyB_tmul ℤ (R0Ring sh) sh.r sh.B0 M p q m)

def toIntLinearMapOfRPoly {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N) :
    ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) M) →ₗ[ℤ]
      ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) N) where
  toFun x := (f ⟨x⟩).val
  map_add' x y := congrArg RPolyTensor.val (f.map_add ⟨x⟩ ⟨y⟩)
  map_smul' n x := by
    dsimp only [RingHom.id_apply]
    rw [intModule_smul_eq_zsmul _ n x, intModule_smul_eq_zsmul _ n (f ⟨x⟩).val]
    exact congrArg RPolyTensor.val (f.toAddMonoidHom.map_zsmul n ⟨x⟩)

def IsBEquivRPoly (sh : MatrixShape) (M N : RationalGL2.BMod ℤ)
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N) : Prop :=
  IsBEquivPoly ℤ (R0Ring sh) sh.r sh.B0 M N (toIntLinearMapOfRPoly f)

lemma isBEquivRPoly_of_one_tmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N)
    (hf_one : ∀ m : M,
      mapCoactB (toIntLinearMapOfRPoly f)
          (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) ((1 : RPoly sh) ⊗ₜ[ℤ] m)) =
        coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) (f (rPolyTensorTmul 1 m)).val) :
    IsBEquivRPoly sh M N f := by
  refine isBEquiv_of_one_tmul ℤ (R0Ring sh) sh.r sh.B0 M N (toIntLinearMapOfRPoly f)
    (fun p x ↦ ?_) hf_one
  exact congrArg RPolyTensor.val (f.map_smul p ⟨x⟩)

lemma isBEquivRPoly_zero (sh : MatrixShape) (M N : RationalGL2.BMod ℤ) :
    IsBEquivRPoly sh M N (0 : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N) := by
  have h0 : toIntLinearMapOfRPoly (0 : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N) = 0 := rfl
  rw [IsBEquivRPoly, h0]
  exact isBEquivPoly_zero ℤ (R0Ring sh) sh.r sh.B0 M N

def mkRPolyBHom (sh : MatrixShape) {M N : RationalGL2.BMod ℤ}
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N)
    (hf : IsBEquivRPoly sh M N f) :
    RationalGL2.tensorB ℤ (RPolyBMod sh) M ⟶ RationalGL2.tensorB ℤ (RPolyBMod sh) N :=
  mkPolyBHom (toIntLinearMapOfRPoly f) hf

structure RPolyBChain (sh : MatrixShape) where
  base : ℕ → RationalGL2.BMod ℤ
  C : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ
  equiv : ∀ q : ℕ, RPolyTensor sh (base q) ≃ₗ[RPoly sh] ↥(C.X q)
  diffEquiv : ∀ q : ℕ,
    IsBEquivRPoly sh (base (q + 1)) (base q)
      ((equiv q).symm.toLinearMap.comp ((C.d (q + 1) q).hom.comp (equiv (q + 1)).toLinearMap))

def toBChainComplex {sh : MatrixShape} (P : RPolyBChain sh) :
    ChainComplex (RationalGL2.BMod ℤ) ℕ :=
  ChainComplex.of (fun q ↦ RationalGL2.tensorB ℤ (RPolyBMod sh) (P.base q))
    (fun q ↦ mkRPolyBHom sh _ (P.diffEquiv q))
    (fun q ↦ extBHom fun x ↦ by
      change ((P.equiv q).symm ((P.C.d (q + 1) q).hom ((P.equiv (q + 1))
        ((P.equiv (q + 1)).symm ((P.C.d (q + 2) (q + 1)).hom ((P.equiv (q + 2)) ⟨x⟩)))))).val = 0
      rw [LinearEquiv.apply_symm_apply]
      have hdd := congrArg ModuleCat.Hom.hom (P.C.d_comp_d (q + 2) (q + 1) q)
      have hx := LinearMap.congr_fun hdd (P.equiv (q + 2) ⟨x⟩)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at hx
      rw [hx, map_zero]; rfl)

lemma tensorB_subsingleton_of_right {R : Type} [CommRing R]
    (M N : RationalGL2.BMod R) [Subsingleton N] :
    Subsingleton (RationalGL2.tensorB R M N) := by
  dsimp only [RationalGL2.tensorB]
  refine ⟨fun a b ↦ ?_⟩
  have hz : ∀ z : ↥M ⊗[R] ↥N, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
    | add _ _ hx hy => rw [hx, hy, add_zero]
  exact (hz a).trans (hz b).symm

def toBChainMap {sh : MatrixShape} {P Q : RPolyBChain sh} (φ : P.C ⟶ Q.C)
    (hφ : ∀ q : ℕ, IsBEquivRPoly sh (P.base q) (Q.base q)
      ((Q.equiv q).symm.toLinearMap.comp ((φ.f q).hom.comp (P.equiv q).toLinearMap))) :
    toBChainComplex P ⟶ toBChainComplex Q :=
  ChainComplex.ofHom (fun q ↦ mkRPolyBHom sh _ (hφ q)) fun q ↦ extBHom fun x ↦ by
    simp only [toBChainComplex, ChainComplex.of_d]
    have hl : (mkRPolyBHom sh ((Q.equiv (q + 1)).symm.toLinearMap.comp
          ((φ.f (q + 1)).hom.comp (P.equiv (q + 1)).toLinearMap)) (hφ (q + 1)) ≫
          mkRPolyBHom sh ((Q.equiv q).symm.toLinearMap.comp
            ((Q.C.d (q + 1) q).hom.comp (Q.equiv (q + 1)).toLinearMap)) (Q.diffEquiv q)) x =
        ((Q.equiv q).symm ((Q.C.d (q + 1) q).hom ((φ.f (q + 1)).hom
          ((P.equiv (q + 1)) ⟨x⟩)))).val := by
      change ((Q.equiv q).symm ((Q.C.d (q + 1) q).hom ((Q.equiv (q + 1)) ((Q.equiv (q + 1)).symm
        ((φ.f (q + 1)).hom ((P.equiv (q + 1)) ⟨x⟩)))))).val = _
      rw [LinearEquiv.apply_symm_apply]
    have hr : (mkRPolyBHom sh ((P.equiv q).symm.toLinearMap.comp
          ((P.C.d (q + 1) q).hom.comp (P.equiv (q + 1)).toLinearMap)) (P.diffEquiv q) ≫
          mkRPolyBHom sh ((Q.equiv q).symm.toLinearMap.comp
            ((φ.f q).hom.comp (P.equiv q).toLinearMap)) (hφ q)) x =
        ((Q.equiv q).symm ((φ.f q).hom ((P.C.d (q + 1) q).hom
          ((P.equiv (q + 1)) ⟨x⟩)))).val := by
      change ((Q.equiv q).symm ((φ.f q).hom ((P.equiv q) ((P.equiv q).symm
        ((P.C.d (q + 1) q).hom ((P.equiv (q + 1)) ⟨x⟩)))))).val = _
      rw [LinearEquiv.apply_symm_apply]
    refine hl.trans (Eq.trans ?_ hr.symm)
    have hc := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.comm (q + 1) q))
      (P.equiv (q + 1) ⟨x⟩)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [hc]

def unitRPolyBChain (sh : MatrixShape) : RPolyBChain sh :=
  let base : ℕ → RationalGL2.BMod ℤ
    | 0 => RationalGL2.trivialB ℤ
    | _ + 1 => piBMod ℤ (fun i : Fin 0 ↦ Fin.elim0 i)
  let equiv : ∀ q : ℕ, RPolyTensor sh (base q) ≃ₗ[RPoly sh] ↥((unitChainComplex (RPoly sh)).X q)
    | 0 =>
      let rid0 : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (RationalGL2.trivialB ℤ)) →ₗ[ℤ]
          RPoly sh :=
        (TensorProduct.rid ℤ (RPoly sh)).toLinearMap.comp
          (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] RPoly sh)
            (LinearMap.id : ↥(RationalGL2.trivialB ℤ) →ₗ[ℤ] ℤ))
      let oneT : ↥(RationalGL2.trivialB ℤ) := (1 : ℤ)
      let f : RPolyTensor sh (RationalGL2.trivialB ℤ) →ₗ[RPoly sh] RPoly sh :=
        { toFun := fun x ↦ rid0 x.val
          map_add' := fun x y ↦ rid0.map_add x.val y.val
          map_smul' := fun p x ↦ by
            have hsm : ∀ y : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (RationalGL2.trivialB ℤ)),
                rid0 (lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 (RationalGL2.trivialB ℤ) p y) =
                  p * rid0 y := fun y ↦ by
              have hcomp : rid0.comp
                    (lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 (RationalGL2.trivialB ℤ) p) =
                  (Algebra.lmul ℤ (RPoly sh) p).comp rid0 := by
                dsimp only [RationalGL2.tensorB, RationalGL2.trivialB]
                refine TensorProduct.ext' fun q c ↦ ?_
                let q' : RPoly sh := q
                let c' : ℤ := c
                change (TensorProduct.rid ℤ (RPoly sh)) ((p * q') ⊗ₜ[ℤ] c') =
                  p * (TensorProduct.rid ℤ (RPoly sh)) (q' ⊗ₜ[ℤ] c')
                simp only [TensorProduct.rid_tmul, zsmul_eq_mul]; ring
              exact LinearMap.congr_fun hcomp y
            exact hsm x.val }
      let g : RPoly sh →ₗ[RPoly sh] RPolyTensor sh (RationalGL2.trivialB ℤ) :=
        { toFun := fun p ↦ rPolyTensorTmul p oneT
          map_add' := fun p q ↦ congrArg RPolyTensor.mk (TensorProduct.add_tmul p q oneT)
          map_smul' := fun p q ↦ by
            change rPolyTensorTmul (p * q) oneT = p • rPolyTensorTmul q oneT
            exact (rPolyTensor_smul_tmul p q oneT).symm }
      LinearEquiv.ofLinearMap f g
        (LinearMap.ext fun (p : RPoly sh) ↦ by
          change (TensorProduct.rid ℤ (RPoly sh)) (p ⊗ₜ[ℤ] (1 : ℤ)) = p
          simp)
        (LinearMap.ext fun x ↦ by
          obtain ⟨xv⟩ := x
          apply congrArg RPolyTensor.mk
          let g0 : ↥(RPolyBMod sh) →ₗ[ℤ]
              ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (RationalGL2.trivialB ℤ)) :=
            { toFun := fun q ↦ q ⊗ₜ[ℤ] oneT
              map_add' := fun q₁ q₂ ↦ TensorProduct.add_tmul q₁ q₂ oneT
              map_smul' := fun c q ↦ by
                change (c • q) ⊗ₜ[ℤ] oneT = c • (q ⊗ₜ[ℤ] oneT)
                rw [intModule_smul_eq_zsmul, intModule_smul_eq_zsmul, TensorProduct.smul_tmul'] }
          have hid : g0.comp rid0 = LinearMap.id := by
            refine TensorProduct.ext' fun q (c : ℤ) ↦ ?_
            change ((rid0 (q ⊗ₜ[ℤ] c) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] oneT) = q ⊗ₜ[ℤ] c
            change ((c • q) ⊗ₜ[ℤ] oneT) = q ⊗ₜ[ℤ] c
            rw [intModule_smul_eq_zsmul, TensorProduct.smul_tmul]
            have hc1 : c • oneT = c := by
              change c • (1 : ℤ) = c
              rw [zsmul_eq_mul, mul_one, Int.cast_id]
            rw [hc1]
            rfl
          exact LinearMap.congr_fun hid xv)
    | _ + 1 =>
      haveI : Subsingleton (piBMod ℤ (fun i : Fin 0 ↦ Fin.elim0 i)) :=
        ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
      haveI : Subsingleton (RPolyTensor sh (piBMod ℤ (fun i : Fin 0 ↦ Fin.elim0 i))) :=
        ⟨fun x y ↦ congrArg RPolyTensor.mk
          (@Subsingleton.elim _ (tensorB_subsingleton_of_right (RPolyBMod sh) _) x.val y.val)⟩
      { toFun := fun _ ↦ PUnit.unit
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun y ↦ by cases y; rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  { base := base
    C := unitChainComplex (RPoly sh)
    equiv := equiv
    diffEquiv := fun q ↦ by
      have h0 :
          (((equiv q).symm.toLinearMap).comp
            (((unitChainComplex (RPoly sh)).d (q + 1) q).hom.comp (equiv (q + 1)).toLinearMap)) =
            0 := by
        refine LinearMap.ext fun x ↦ ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply]
        have hd : (unitChainComplex (RPoly sh)).d (q + 1) q = 0 := by
          simp [unitChainComplex]; rfl
        rw [hd, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
      rw [h0]
      exact isBEquivRPoly_zero sh _ _ }


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
