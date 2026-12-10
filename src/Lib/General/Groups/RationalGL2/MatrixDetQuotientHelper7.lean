module

public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper6
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Helper part 7 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

lemma splitRingEquiv_coact (r : ℕ) (z : matrixCoordRing k r ⊗[k] matrixCoordRing k 1) :
    (TensorProduct.map (splitRingEquiv k r).toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k))
      (TauCeti.Comodule.coact (R := k) (C := OGL2 k)
        (M := tensorGL2 k (matrixCoordObj k r) (matrixCoordObj k 1)) z) =
      matrixCoordCoactAlgHom k k (r + 1) (splitRingEquiv k r z) := by
  let _ := (matrixCoordObj k r).instComodule
  let _ := (matrixCoordObj k 1).instComodule
  let T := tensorGL2 k (matrixCoordObj k r) (matrixCoordObj k 1)
  let _ := T.instComodule
  let coT : (matrixCoordRing k r ⊗[k] matrixCoordRing k 1) →ₗ[k]
      (matrixCoordRing k r ⊗[k] matrixCoordRing k 1) ⊗[k] OGL2 k :=
    TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := T)
  change (TensorProduct.map (splitRingEquiv k r).toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)) (coT z) =
    matrixCoordCoactAlgHom k k (r + 1) (splitRingEquiv k r z)
  let eR := splitRingEquiv k r
  let φE := Algebra.TensorProduct.map eR.toAlgHom (AlgHom.id k (OGL2 k))
  have hAlg : TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k) = φE.toLinearMap :=
    (Algebra.TensorProduct.toLinearMap_map eR.toAlgHom (AlgHom.id k (OGL2 k))).symm
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul u v =>
    have hmul_tmul (a₁ a₂ : matrixCoordRing k r) (b₁ b₂ : matrixCoordRing k 1)
        (hx₁ : (TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)) (coT (a₁ ⊗ₜ[k] b₁)) =
          matrixCoordCoactAlgHom k k (r + 1) (eR (a₁ ⊗ₜ[k] b₁)))
        (hx₂ : (TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)) (coT (a₂ ⊗ₜ[k] b₂)) =
          matrixCoordCoactAlgHom k k (r + 1) (eR (a₂ ⊗ₜ[k] b₂))) :
        (TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k))
            (coT ((a₁ * a₂) ⊗ₜ[k] (b₁ * b₂))) =
          matrixCoordCoactAlgHom k k (r + 1) (eR ((a₁ * a₂) ⊗ₜ[k] (b₁ * b₂))) := by
      have hco_mul : coT ((a₁ * a₂) ⊗ₜ[k] (b₁ * b₂)) = coT (a₁ ⊗ₜ[k] b₁) * coT (a₂ ⊗ₜ[k] b₂) := by
        dsimp [coT]
        erw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
          TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.tensorCoact_tmul]
        change TauCeti.Comodule.tensorCombine
            ((matrixCoordCoactAlgHom k k r (a₁ * a₂)) ⊗ₜ[k] (matrixCoordCoactAlgHom k k 1 (b₁ * b₂))) =
          TauCeti.Comodule.tensorCombine
            ((matrixCoordCoactAlgHom k k r a₁) ⊗ₜ[k] (matrixCoordCoactAlgHom k k 1 b₁)) *
          TauCeti.Comodule.tensorCombine
            ((matrixCoordCoactAlgHom k k r a₂) ⊗ₜ[k] (matrixCoordCoactAlgHom k k 1 b₂))
        rw [map_mul, map_mul]
        exact tensorCombine_mul k _ _ _ _
      rw [hco_mul, hAlg]
      change φE (coT (a₁ ⊗ₜ[k] b₁) * coT (a₂ ⊗ₜ[k] b₂)) = _
      rw [map_mul]
      change (TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)) (coT (a₁ ⊗ₜ[k] b₁)) *
          (TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)) (coT (a₂ ⊗ₜ[k] b₂)) = _
      rw [hx₁, hx₂, ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul]
    have hu_co (u' : matrixCoordRing k r) :
        (TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k))
            (coT (u' ⊗ₜ[k] (1 : matrixCoordRing k 1))) =
          matrixCoordCoactAlgHom k k (r + 1) (eR (u' ⊗ₜ[k] (1 : matrixCoordRing k 1))) := by
      induction u' using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul',
          map_smul, map_smul, map_smul, map_smul]
        congr 1
        dsimp [coT]
        erw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
        change (TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k))
            (TauCeti.Comodule.tensorCombine ((matrixCoordCoactAlgHom k k r 1) ⊗ₜ[k] (matrixCoordCoactAlgHom k k 1 1))) =
          matrixCoordCoactAlgHom k k (r + 1) (eR (1 ⊗ₜ[k] 1))
        simp [eR, splitRingEquiv, TauCeti.Comodule.tensorCombine_tmul_tmul, Algebra.TensorProduct.one_def]
      | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb, map_add, map_add]
      | mul_X q w hq =>
        have hstep := hmul_tmul q (MvPolynomial.X w) 1 1 hq (by
          rcases w with ⟨j, a, b⟩
          have heR_X : eR (MvPolynomial.X (j, a, b) ⊗ₜ[k] (1 : matrixCoordRing k 1)) =
              MvPolynomial.X (j.castSucc, a, b) := by
            simp [eR, splitRingEquiv, splitVarEquiv]
          rw [heR_X]
          dsimp [coT]
          erw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
          have hcoX : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordObj k r)
              (MvPolynomial.X (j, a, b)) = matrixCoordCoactAlgHom k k r (MvPolynomial.X (j, a, b)) := rfl
          have hco1 : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordObj k 1)
              (1 : matrixCoordRing k 1) = (1 : matrixCoordRing k 1) ⊗ₜ[k] (1 : OGL2 k) := by
            change matrixCoordCoactAlgHom k k 1 1 = _; rw [map_one, Algebra.TensorProduct.one_def]
          rw [hcoX, hco1, matrixCoordCoactAlgHom_X, matrixCoordCoactAlgHom_X]
          erw [TensorProduct.sum_tmul, map_sum, map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          erw [TensorProduct.sum_tmul, map_sum, map_sum]
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          have hX1 : eR (MvPolynomial.X (j, p, q') ⊗ₜ[k] (1 : matrixCoordRing k 1)) =
              MvPolynomial.X (j.castSucc, p, q') := by
            simp [eR, splitRingEquiv, splitVarEquiv]
          erw [TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul]
          erw [hX1, LinearMap.id_apply, mul_one])
        simpa only [mul_one] using hstep
    have hv_co (v' : matrixCoordRing k 1) :
        (TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k))
            (coT ((1 : matrixCoordRing k r) ⊗ₜ[k] v')) =
          matrixCoordCoactAlgHom k k (r + 1) (eR ((1 : matrixCoordRing k r) ⊗ₜ[k] v')) := by
      induction v' using MvPolynomial.induction_on with
      | C c =>
        rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          map_smul, map_smul, map_smul, map_smul]
        congr 1
        dsimp [coT]
        erw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
        change (TensorProduct.map eR.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k))
            (TauCeti.Comodule.tensorCombine ((matrixCoordCoactAlgHom k k r 1) ⊗ₜ[k] (matrixCoordCoactAlgHom k k 1 1))) =
          matrixCoordCoactAlgHom k k (r + 1) (eR (1 ⊗ₜ[k] 1))
        simp [eR, splitRingEquiv, TauCeti.Comodule.tensorCombine_tmul_tmul, Algebra.TensorProduct.one_def]
      | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb, map_add, map_add]
      | mul_X q w hq =>
        have hstep := hmul_tmul 1 1 q (MvPolynomial.X w) hq (by
          rcases w with ⟨j, a, b⟩
          have hj : j = 0 := Subsingleton.elim j 0
          subst hj
          have heR_X : eR ((1 : matrixCoordRing k r) ⊗ₜ[k] MvPolynomial.X (0, a, b)) =
              MvPolynomial.X (Fin.last r, a, b) := by
            simp [eR, splitRingEquiv, splitVarEquiv]
          rw [heR_X]
          dsimp [coT]
          erw [TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
          have hco1 : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordObj k r)
              (1 : matrixCoordRing k r) = (1 : matrixCoordRing k r) ⊗ₜ[k] (1 : OGL2 k) := by
            change matrixCoordCoactAlgHom k k r 1 = _; rw [map_one, Algebra.TensorProduct.one_def]
          have hcoX : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordObj k 1)
              (MvPolynomial.X (0, a, b)) = matrixCoordCoactAlgHom k k 1 (MvPolynomial.X (0, a, b)) := rfl
          rw [hco1, hcoX, matrixCoordCoactAlgHom_X, matrixCoordCoactAlgHom_X]
          erw [TensorProduct.tmul_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          erw [TensorProduct.tmul_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          have hX2 : eR ((1 : matrixCoordRing k r) ⊗ₜ[k] MvPolynomial.X (0, p, q')) =
              MvPolynomial.X (Fin.last r, p, q') := by
            simp [eR, splitRingEquiv, splitVarEquiv]
          erw [TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul]
          erw [hX2, LinearMap.id_apply, one_mul])
        simpa only [one_mul] using hstep
    have hstep := hmul_tmul u 1 1 v (hu_co u) (hv_co v)
    simpa only [mul_one, one_mul] using hstep

noncomputable def splitObjIso (r : ℕ) :
    tensorGL2 k (matrixCoordObj k r) (matrixCoordObj k 1) ≅ matrixCoordObj k (r + 1) :=
  TauCeti.ComoduleCat.isoOfLinearEquiv k (OGL2 k) (splitRingEquiv k r).toLinearEquiv
    (LinearMap.ext (splitRingEquiv_coact k r))

noncomputable def splitDegIncl (r d : ℕ) (a : Fin (d + 1)) :
    tensorGL2 k (matrixCoordDegObj k r a.1) (matrixCoordDegObj k 1 (d - a.1)) ⟶
      matrixCoordDegObj k (r + 1) d :=
  let _ := (matrixCoordObj k r).instComodule
  let _ := (matrixCoordObj k 1).instComodule
  let _ := (matrixCoordObj k (r + 1)).instComodule
  let _ := (matrixCoordDegObj k r a.1).instComodule
  let _ := (matrixCoordDegObj k 1 (d - a.1)).instComodule
  let _ := (matrixCoordDegObj k (r + 1) d).instComodule
  let _ := TauCeti.Comodule.tensor k (OGL2 k) (matrixCoordDegObj k r a.1) (matrixCoordDegObj k 1 (d - a.1))
  let iA : matrixCoordDegObj k r a.1 ⟶ matrixCoordObj k r :=
    { toLinearMap := SMulMemClass.subtype (matrixCoordDegSubcomodule k k r a.1)
      map_coact := LinearMap.ext fun x ↦ by
        erw [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl }
  let iB : matrixCoordDegObj k 1 (d - a.1) ⟶ matrixCoordObj k 1 :=
    { toLinearMap := SMulMemClass.subtype (matrixCoordDegSubcomodule k k 1 (d - a.1))
      map_coact := LinearMap.ext fun y ↦ by
        erw [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl }
  let hcomp : tensorGL2 k (matrixCoordDegObj k r a.1) (matrixCoordDegObj k 1 (d - a.1)) ⟶
      matrixCoordObj k (r + 1) :=
    tensorMapGL2 k iA iB ≫ (splitObjIso k r).hom
  have hdeg (z : tensorGL2 k (matrixCoordDegObj k r a.1) (matrixCoordDegObj k 1 (d - a.1))) :
      hcomp z ∈ matrixCoordDegSubcomodule k k (r + 1) d := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => erw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul u v =>
      let u0 : matrixCoordRing k r := u.1
      let v0 : matrixCoordRing k 1 := v.1
      have hmv : (hcomp (u ⊗ₜ[k] v) : matrixCoordRing k (r + 1)) =
          MvPolynomial.rename (fun w ↦ (splitVarEquiv r).symm (Sum.inl w)) u0 *
            MvPolynomial.rename (fun w ↦ (splitVarEquiv r).symm (Sum.inr w)) v0 := by
        have hsp : (hcomp (u ⊗ₜ[k] v) : matrixCoordRing k (r + 1)) = splitRingEquiv k r (u0 ⊗ₜ[k] v0) := rfl
        rw [hsp]
        simp [splitRingEquiv]; rfl
      have hdeg_mv : (MvPolynomial.rename (fun w ↦ (splitVarEquiv r).symm (Sum.inl w)) u0 *
          MvPolynomial.rename (fun w ↦ (splitVarEquiv r).symm (Sum.inr w)) v0).IsHomogeneous d := by
        rw [show d = a.1 + (d - a.1) from (Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2)).symm]
        exact (isHomogeneous_rename k _ ((MvPolynomial.mem_homogeneousSubmodule a.1 u0).mp u.2)).mul
          (isHomogeneous_rename k _ ((MvPolynomial.mem_homogeneousSubmodule (d - a.1) v0).mp v.2))
      have hmem : (hcomp (u ⊗ₜ[k] v) : matrixCoordRing k (r + 1)) ∈
          MvPolynomial.homogeneousSubmodule (Fin (r + 1) × Fin 2 × Fin 2) k d :=
        hmv ▸ (MvPolynomial.mem_homogeneousSubmodule d _).mpr hdeg_mv
      exact hmem
  let fInclLin : tensorGL2 k (matrixCoordDegObj k r a.1) (matrixCoordDegObj k 1 (d - a.1)) →ₗ[k]
      matrixCoordDegObj k (r + 1) d :=
    { toFun := fun z ↦ ⟨hcomp z, hdeg z⟩
      map_add' := fun x y ↦ Subtype.ext (map_add hcomp x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul hcomp c x) }
  have hf_comp : (SMulMemClass.subtype (matrixCoordDegSubcomodule k k (r + 1) d)).comp fInclLin =
      hcomp.toLinearMap := LinearMap.ext fun _ ↦ rfl
  { toLinearMap := fInclLin
    map_coact := LinearMap.ext fun z ↦ by
      apply Module.Flat.rTensor_preserves_injective_linearMap
        (SMulMemClass.subtype (matrixCoordDegSubcomodule k k (r + 1) d)) Subtype.val_injective
      erw [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]
      have hcomp_t : (TensorProduct.map (SMulMemClass.subtype (matrixCoordDegSubcomodule k k (r + 1) d))
            (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)).comp
            (TensorProduct.map fInclLin (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)) =
          TensorProduct.map hcomp.toLinearMap (LinearMap.id : OGL2 k →ₗ[k] OGL2 k) := by
        erw [← TensorProduct.map_comp, LinearMap.id_comp]
        exact congrArg (fun g ↦ TensorProduct.map g (LinearMap.id : OGL2 k →ₗ[k] OGL2 k)) hf_comp
      erw [LinearMap.rTensor_def, ← LinearMap.comp_apply, hcomp_t, ← LinearMap.rTensor_def]
      exact hcomp.map_coact_apply z }

noncomputable def splitDegProj (r d : ℕ) (a : Fin (d + 1)) :
    matrixCoordDegObj k (r + 1) d ⟶
      tensorGL2 k (matrixCoordDegObj k r a.1) (matrixCoordDegObj k 1 (d - a.1)) :=
  let _ := (matrixCoordObj k (r + 1)).instComodule
  let _ := (matrixCoordDegObj k (r + 1) d).instComodule
  let iD : matrixCoordDegObj k (r + 1) d ⟶ matrixCoordObj k (r + 1) :=
    { toLinearMap := SMulMemClass.subtype (matrixCoordDegSubcomodule k k (r + 1) d)
      map_coact := LinearMap.ext fun x ↦ by
        erw [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rfl }
  iD ≫ (splitObjIso k r).inv ≫ tensorMapGL2 k (projDegHom k r a.1) (projDegHom k 1 (d - a.1))

lemma splitDegIncl_apply_val (r d : ℕ) (a : Fin (d + 1))
    (z : tensorGL2 k (matrixCoordDegObj k r a.1) (matrixCoordDegObj k 1 (d - a.1))) :
    ((splitDegIncl k r d a z).1 : matrixCoordRing k (r + 1)) = splitRingEquiv k r
      (TensorProduct.map (SMulMemClass.subtype (matrixCoordDegSubcomodule k k r a.1))
        (SMulMemClass.subtype (matrixCoordDegSubcomodule k k 1 (d - a.1))) z) := rfl

lemma splitDegProj_apply (r d : ℕ) (a : Fin (d + 1)) (p : matrixCoordDegObj k (r + 1) d) :
    (splitDegProj k r d a p : matrixCoordDegObj k r a.1 ⊗[k] matrixCoordDegObj k 1 (d - a.1)) =
      TensorProduct.map (projDegHom k r a.1).toLinearMap (projDegHom k 1 (d - a.1)).toLinearMap
        ((splitRingEquiv k r).symm p.1) := rfl

lemma splitDegProj_incl_self (r d : ℕ) (a : Fin (d + 1)) :
    splitDegIncl k r d a ≫ splitDegProj k r d a =
      𝟙 (tensorGL2 k (matrixCoordDegObj k r a.1) (matrixCoordDegObj k 1 (d - a.1))) := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add]; rw [hx, hy]
  | tmul u v =>
    change splitDegProj k r d a (splitDegIncl k r d a (u ⊗ₜ[k] v)) = u ⊗ₜ[k] v
    have h1 : (splitDegIncl k r d a (u ⊗ₜ[k] v)).1 = splitRingEquiv k r (u.1 ⊗ₜ[k] v.1) :=
      splitDegIncl_apply_val k r d a (u ⊗ₜ[k] v)
    rw [splitDegProj_apply, h1, (splitRingEquiv k r).symm_apply_apply]
    erw [TensorProduct.map_tmul]
    congr 1
    · let u0 : matrixCoordRing k r := u.1
      exact Subtype.ext (by
        change MvPolynomial.homogeneousComponent a.1 u0 = u0
        rw [MvPolynomial.homogeneousComponent_of_mem u.2]
        exact ite_eq_left rfl)
    · let v0 : matrixCoordRing k 1 := v.1
      exact Subtype.ext (by
        change MvPolynomial.homogeneousComponent (d - a.1) v0 = v0
        rw [MvPolynomial.homogeneousComponent_of_mem v.2]
        exact ite_eq_left rfl)

lemma splitDegProj_incl_ne (r d : ℕ) (a b : Fin (d + 1)) (hab : a ≠ b) :
    splitDegIncl k r d a ≫ splitDegProj k r d b = 0 := by
  ext z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add]; rw [hx, hy]
  | tmul u v =>
    change splitDegProj k r d b (splitDegIncl k r d a (u ⊗ₜ[k] v)) = 0
    have h1 : (splitDegIncl k r d a (u ⊗ₜ[k] v)).1 = splitRingEquiv k r (u.1 ⊗ₜ[k] v.1) :=
      splitDegIncl_apply_val k r d a (u ⊗ₜ[k] v)
    rw [splitDegProj_apply, h1, (splitRingEquiv k r).symm_apply_apply]
    erw [TensorProduct.map_tmul]
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
    let u0 : matrixCoordRing k r := u.1
    have hu0 : projDegHom k r b.1 u0 = 0 := Subtype.ext (by
      change MvPolynomial.homogeneousComponent b.1 u0 = 0
      rw [MvPolynomial.homogeneousComponent_of_mem u.2]
      exact ite_eq_right hne.symm)
    erw [hu0, TensorProduct.zero_tmul]
    rfl

end

end MatrixDetQuotientHelper

end RationalGL2
