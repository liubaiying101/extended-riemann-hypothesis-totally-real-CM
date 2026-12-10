module

public import Lib.General.Groups.RationalGL2.MatrixCoordRing
public import Lib.General.Groups.RationalGL2.RationalModules
import Lib.General.Groups.RationalGL2.MatrixCoordPropsHelper1
import Mathlib.Tactic.Lemma

/-!
# Helper part 2 for `MatrixCoordProps`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixCoordPropsHelper

universe u

noncomputable def matrixCoordDegBaseChangeEquiv
    (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S] (r d : ℕ) :
    (S ⊗[R] matrixCoordDegObj R r d) ≃ₗ[S] matrixCoordDegObj S r d :=
  let σ := Fin r × Fin 2 × Fin 2
  let ePoly : S ⊗[R] matrixCoordRing R r ≃ₐ[S] matrixCoordRing S r :=
    MvPolynomial.algebraTensorAlgEquiv R S
  let subR : matrixCoordDegObj R r d →ₗ[R] matrixCoordRing R r :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let subS : matrixCoordDegObj S r d →ₗ[S] matrixCoordRing S r :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let projR : matrixCoordRing R r →ₗ[R] matrixCoordDegObj R r d :=
    (MvPolynomial.homogeneousComponent d).codRestrict (matrixCoordDegSubcomodule R R r d).carrier
      (fun p ↦ (MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (MvPolynomial.homogeneousComponent_isHomogeneous d p))
  have hmem : ∀ x : S ⊗[R] matrixCoordDegObj R r d,
      (ePoly.toLinearMap ∘ₗ subR.baseChange S) x ∈ (matrixCoordDegSubcomodule S S r d).carrier := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | tmul s p =>
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, AlgEquiv.toLinearMap_apply,
        ePoly, MvPolynomial.algebraTensorAlgEquiv_tmul]
      exact Submodule.smul_mem _ s ((MvPolynomial.mem_homogeneousSubmodule d _).mpr
        (((MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2).map _))
  let toLin : (S ⊗[R] matrixCoordDegObj R r d) →ₗ[S] matrixCoordDegObj S r d :=
    (ePoly.toLinearMap ∘ₗ subR.baseChange S).codRestrict
      (matrixCoordDegSubcomodule S S r d).carrier hmem
  let invLin : matrixCoordDegObj S r d →ₗ[S] (S ⊗[R] matrixCoordDegObj R r d) :=
    projR.baseChange S ∘ₗ ePoly.symm.toLinearMap ∘ₗ subS
  LinearEquiv.ofLinearMap toLin invLin
    (LinearMap.ext fun q ↦ Subtype.ext (by
      have hcomm : ePoly.toLinearMap ∘ₗ (subR ∘ₗ projR).baseChange S =
          (MvPolynomial.homogeneousComponent d) ∘ₗ ePoly.toLinearMap := by
        refine TensorProduct.AlgebraTensorModule.ext fun s p ↦ ?_
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, AlgEquiv.toLinearMap_apply,
          ePoly, MvPolynomial.algebraTensorAlgEquiv_tmul]
        change s • MvPolynomial.map (algebraMap R S) (MvPolynomial.homogeneousComponent d p) =
          MvPolynomial.homogeneousComponent d (s • MvPolynomial.map (algebraMap R S) p)
        rw [map_smul]; congr 1
        ext m; simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
        split_ifs <;> simp
      change ePoly ((subR.baseChange S) ((projR.baseChange S) (ePoly.symm q.1))) = q.1
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← AlgEquiv.toLinearMap_apply,
        ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
      erw [ePoly.apply_symm_apply]
      exact MvPolynomial.homogeneousComponent_eq_self ((MvPolynomial.mem_homogeneousSubmodule d q.1).mp q.2)))
    (LinearMap.ext fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
      | tmul s p =>
        change projR.baseChange S (ePoly.symm (ePoly (subR.baseChange S (s ⊗ₜ[R] p)))) = s ⊗ₜ[R] p
        rw [ePoly.symm_apply_apply, LinearMap.baseChange_tmul]
        refine congrArg (s ⊗ₜ[R] ·) (Subtype.ext ?_)
        exact MvPolynomial.homogeneousComponent_eq_self ((MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2))

lemma matrixCoordDegBaseChangeEquiv_tmul
    (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S] (r d : ℕ)
    (s : S) (p : matrixCoordDegObj R r d) :
    (matrixCoordDegBaseChangeEquiv R S r d (s ⊗ₜ[R] p)).1 =
      s • MvPolynomial.map (algebraMap R S) p.1 := by
  change ((MvPolynomial.algebraTensorAlgEquiv R S) (s ⊗ₜ[R] p.1)) = _
  erw [MvPolynomial.algebraTensorAlgEquiv_tmul]

/-- Coefficient base change preserves the homogeneous degree-`d` piece of `R[M₂ʳ]`. -/
theorem gl2BaseChange_matrixCoordDegObj_iso (R : Type u) [CommRing R]
    {S : Type u} [CommRing S] [Algebra R S] (r d : ℕ) :
    Nonempty (gl2BaseChange S (matrixCoordDegObj R r d) ≅ matrixCoordDegObj S r d) := by
  let _ : Module R (matrixCoordDegObj S r d) := Module.compHom _ (algebraMap R S)
  let _ : IsScalarTower R S (matrixCoordDegObj S r d) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let eLin := matrixCoordDegBaseChangeEquiv R S r d
  let eLinBC : gl2BaseChange S (matrixCoordDegObj R r d) ≃ₗ[S] matrixCoordDegObj S r d :=
    { toFun := eLin, invFun := eLin.symm, left_inv := eLin.left_inv, right_inv := eLin.right_inv,
      map_add' := eLin.map_add, map_smul' := eLin.map_smul }
  let φ := (ogl2BaseChangeIso (R := R) S).hom.hom
  let subS : matrixCoordDegObj S r d →ₗ[S] matrixCoordRing S r :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsubS_inj : Function.Injective (subS.rTensor (OGL2 S)) :=
    Module.Flat.rTensor_preserves_injective_linearMap subS Subtype.val_injective
  let φR : OGL2 R →+* OGL2 S :=
    φ.toAlgHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  have hsmul (x : matrixCoordRing S r) (y : OGL2 S) (c : R) :
      x ⊗ₜ[S] (algebraMap R S c • y) = c • (x ⊗ₜ[S] y) := by
    rw [← TensorProduct.smul_tmul]
    have h1 : c • (x ⊗ₜ[S] y) = (c • x) ⊗ₜ[S] y := (TensorProduct.smul_tmul' c x y).symm
    rw [h1]
    refine congrArg (· ⊗ₜ[S] y) ?_
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_eq R S (matrixCoordRing S r),
      RingHom.comp_apply, MvPolynomial.algebraMap_eq]
  let liftLin : matrixCoordRing R r ⊗[R] OGL2 R →ₗ[R] matrixCoordRing S r ⊗[S] OGL2 S :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun b ↦ MvPolynomial.map (algebraMap R S) a ⊗ₜ[S] φR b
            map_add' := fun _ _ ↦ by simp [map_add, TensorProduct.tmul_add]
            map_smul' := fun c b ↦ by
              change MvPolynomial.map (algebraMap R S) a ⊗ₜ[S] φ (1 ⊗ₜ[R] (c • b)) =
                c • (MvPolynomial.map (algebraMap R S) a ⊗ₜ[S] φ (1 ⊗ₜ[R] b))
              have hc : (1 : S) ⊗ₜ[R] (c • b) = algebraMap R S c • (1 ⊗ₜ[R] b) := by
                rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
                  TensorProduct.smul_tmul', smul_eq_mul, mul_one]
              rw [hc, map_smul, hsmul] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, TensorProduct.add_tmul]
        map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by
          change MvPolynomial.map (algebraMap R S) (c • a) ⊗ₜ[S] φR b =
            c • (MvPolynomial.map (algebraMap R S) a ⊗ₜ[S] φR b)
          rw [TensorProduct.smul_tmul']
          refine congrArg (· ⊗ₜ[S] φR b) ?_
          rw [Algebra.smul_def (A := matrixCoordRing R r), map_mul, MvPolynomial.algebraMap_eq,
            MvPolynomial.map_C, Algebra.smul_def (A := matrixCoordRing S r),
            IsScalarTower.algebraMap_eq R S (matrixCoordRing S r), RingHom.comp_apply,
            MvPolynomial.algebraMap_eq] }
  let liftR : matrixCoordRing R r ⊗[R] OGL2 R →+* matrixCoordRing S r ⊗[S] OGL2 S :=
    { toFun := liftLin
      map_one' := by
        rw [Algebra.TensorProduct.one_def]
        change liftLin (1 ⊗ₜ[R] 1) = 1
        dsimp [liftLin]
        change MvPolynomial.map (algebraMap R S) 1 ⊗ₜ[S] φ (1 ⊗ₜ[R] 1) = 1
        rw [map_one, ← Algebra.TensorProduct.one_def, map_one, Algebra.TensorProduct.one_def]
      map_mul' := fun x y ↦ by
        induction x using TensorProduct.inductionOn with
        | add _ _ ha hb => simp [add_mul, map_add, ha, hb]
        | tmul a₁ b₁ =>
          induction y using TensorProduct.inductionOn with
          | add _ _ ha hb => simp [mul_add, map_add, ha, hb]
          | tmul a₂ b₂ => simp [liftLin, Algebra.TensorProduct.tmul_mul_tmul, map_mul]
      map_zero' := liftLin.map_zero
      map_add' := liftLin.map_add }
  have hφ_det : φ (1 ⊗ₜ[R] HopfAlgebra.antipode R (detGroupLike R : OGL2 R)) =
      HopfAlgebra.antipode S (detGroupLike S : OGL2 S) := by
    have h1 := congrArg (fun x ↦ φ (1 ⊗ₜ[R] x)) (detGroupLike_mul_antipode R)
    rw [show ((1 : S) ⊗ₜ[R] ((detGroupLike R : OGL2 R) * _)) =
        ((1 : S) ⊗ₜ[R] (detGroupLike R : OGL2 R)) * ((1 : S) ⊗ₜ[R] _) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], map_mul,
      TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_determinantGroupLike R S 2,
      show (1 : S) ⊗ₜ[R] (1 : OGL2 R) = 1 from rfl, map_one] at h1
    have h2 := congrArg (HopfAlgebra.antipode S (detGroupLike S : OGL2 S) * ·) h1
    rw [← mul_assoc, mul_comm (HopfAlgebra.antipode S _) _, detGroupLike_mul_antipode S,
      one_mul, mul_one] at h2
    exact h2
  have hφ_S (b q : Fin 2) :
      φ (1 ⊗ₜ[R] HopfAlgebra.antipode R (matEntry R b q)) =
        HopfAlgebra.antipode S (matEntry S b q) := by
    rw [matEntry, TauCeti.GeneralLinear.antipode_genericMatrix R 2 b q,
      matEntry, TauCeti.GeneralLinear.antipode_genericMatrix S 2 b q,
      show ((1 : S) ⊗ₜ[R] (_ * _)) = ((1 : S) ⊗ₜ[R] _) * ((1 : S) ⊗ₜ[R] _) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], map_mul, hφ_det]
    congr 1
    have hadj := congrFun (congrFun (RingHom.map_adjugate φR
      (TauCeti.GeneralLinear.genericMatrix R 2)) b) q
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hadj
    change φ (1 ⊗ₜ[R] (TauCeti.GeneralLinear.genericMatrix R 2).adjugate b q) = _ at hadj
    rw [hadj]; congr 1; ext i j
    exact TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix R S 2 i j
  have hcoact_eq : liftR.comp (matrixCoordCoactAlgHom R R r).toRingHom =
      (matrixCoordCoactAlgHom S S r).toRingHom.comp (MvPolynomial.map (algebraMap R S)) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun ⟨i, a, b⟩ ↦ ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, matrixCoordCoactAlgHom_C, MvPolynomial.map_C]
      change liftLin (MvPolynomial.C c ⊗ₜ[R] 1) = MvPolynomial.C (algebraMap R S c) ⊗ₜ[S] 1
      dsimp [liftLin]
      change MvPolynomial.map (algebraMap R S) (MvPolynomial.C c) ⊗ₜ[S] φ (1 ⊗ₜ[R] 1) = _
      rw [MvPolynomial.map_C, ← Algebra.TensorProduct.one_def, map_one]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.map_X, matrixCoordCoactAlgHom_X, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      change liftLin (MvPolynomial.X (i, p, q) ⊗ₜ[R] (matEntry R p a * HopfAlgebra.antipode R (matEntry R b q))) = _
      simp only [liftLin, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.map_X]
      change MvPolynomial.X (i, p, q) ⊗ₜ[S] φ (1 ⊗ₜ[R] (matEntry R p a * HopfAlgebra.antipode R (matEntry R b q))) = _
      rw [show ((1 : S) ⊗ₜ[R] (_ * _)) = ((1 : S) ⊗ₜ[R] _) * ((1 : S) ⊗ₜ[R] _) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], map_mul, matEntry,
        TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix R S 2 p a,
        ← matEntry, hφ_S b q]
  let _ := (gl2BaseChange S (matrixCoordDegObj R r d)).instComodule
  let _ := (matrixCoordDegObj S r d).instComodule
  refine ⟨TauCeti.ComoduleCat.isoOfLinearEquiv (R := S) (C := OGL2 S)
    (M := gl2BaseChange S (matrixCoordDegObj R r d)) (N := matrixCoordDegObj S r d) eLinBC
    (TensorProduct.AlgebraTensorModule.ext fun s p ↦ hsubS_inj ?_)⟩
  let x : gl2BaseChange S (matrixCoordDegObj R r d) := s ⊗ₜ[R] p
  change (subS.rTensor (OGL2 S)) ((TensorProduct.map eLinBC.toLinearMap LinearMap.id)
      (TauCeti.Comodule.coact (R := S) (C := OGL2 S)
        (M := gl2BaseChange S (matrixCoordDegObj R r d)) x)) =
    (subS.rTensor (OGL2 S)) (TauCeti.Comodule.coact (R := S) (C := OGL2 S)
      (M := matrixCoordDegObj S r d) (eLinBC x))
  have hR : (subS.rTensor (OGL2 S)) (TauCeti.Comodule.coact (R := S) (C := OGL2 S)
      (M := matrixCoordDegObj S r d) (eLinBC x)) =
      s • matrixCoordCoactAlgHom S S r (MvPolynomial.map (algebraMap R S) p.1) := by
    have hsub := TauCeti.Subcomodule.subtype_rTensor_coact (R := S) (C := OGL2 S)
      (M := matrixCoordExtObj S S r) (matrixCoordDegSubcomodule S S r d) (eLinBC x)
    erw [hsub]
    change matrixCoordCoactAlgHom S S r (eLin (s ⊗ₜ[R] p)).1 = _
    rw [matrixCoordDegBaseChangeEquiv_tmul]
    exact map_smul (matrixCoordCoactAlgHom S S r) s _
  have hL : (subS.rTensor (OGL2 S)) ((TensorProduct.map eLinBC.toLinearMap LinearMap.id)
      (TauCeti.Comodule.coact (R := S) (C := OGL2 S)
        (M := gl2BaseChange S (matrixCoordDegObj R r d)) x)) =
      s • liftR (matrixCoordCoactAlgHom R R r p.1) := by
    let _ := TauCeti.Comodule.baseChange (R := R) (H := OGL2 R) (M := matrixCoordDegObj R r d) S
    have hco : TauCeti.Comodule.coact (R := S) (C := OGL2 S)
        (M := gl2BaseChange S (matrixCoordDegObj R r d)) x =
        (TensorProduct.map LinearMap.id φ.toLinearMap)
          (TensorProduct.AlgebraTensorModule.distribBaseChange R S (matrixCoordDegObj R r d) (OGL2 R)
            (s ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R r d) p)) := by
      unfold gl2BaseChange
      erw [TauCeti.ComoduleCat.of_coact, TauCeti.Comodule.corestrict_coact_apply,
        TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul]
    rw [hco]
    have hsubR := TauCeti.Subcomodule.subtype_rTensor_coact (R := R) (C := OGL2 R)
      (M := matrixCoordExtObj R R r) (matrixCoordDegSubcomodule R R r d) p
    have hsubR' : ((SMulMemClass.subtype (matrixCoordDegSubcomodule R R r d)).rTensor (OGL2 R))
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R r d) p) =
        matrixCoordCoactAlgHom R R r p.1 := hsubR
    rw [← hsubR']
    generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R r d) p = z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [TensorProduct.tmul_add, map_add, map_add]
      erw [map_add, map_add, LinearMap.map_add, liftR.map_add, smul_add, ha, hb]
    | tmul p' g =>
      simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply]
      erw [LinearMap.rTensor_tmul]
      change (eLin (s ⊗ₜ[R] p')).1 ⊗ₜ[S] φ (1 ⊗ₜ[R] g) = s • liftLin (p'.1 ⊗ₜ[R] g)
      rw [matrixCoordDegBaseChangeEquiv_tmul]
      change (s • MvPolynomial.map (algebraMap R S) p'.1) ⊗ₜ[S] φ (1 ⊗ₜ[R] g) =
        s • (MvPolynomial.map (algebraMap R S) p'.1 ⊗ₜ[S] φ (1 ⊗ₜ[R] g))
      exact TensorProduct.smul_tmul' s _ _
  rw [hL, hR]; congr 1
  exact congrArg (fun f : matrixCoordRing R r →+* _ ↦ f p.1) hcoact_eq

end MatrixCoordPropsHelper

end RationalGL2
