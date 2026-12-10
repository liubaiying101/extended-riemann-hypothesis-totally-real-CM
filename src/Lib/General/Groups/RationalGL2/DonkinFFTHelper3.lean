module

public import Lib.General.Groups.RationalGL2.DonkinFFTHelper2
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 3 for `DonkinFFT`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace DonkinFFTHelper

universe u

noncomputable def matrixCoordDegBaseChangeIsoGen (R : Type) [CommRing R]
    (k : Type) [Field k] [Algebra R k] (r d : ℕ) :
    gl2BaseChange k (matrixCoordDegObj R r d) ≅ matrixCoordDegObj k r d := by
  let _ := matrixCoordComodule R R r
  let _ := matrixCoordComodule k k r
  let eRing := matrixCoordRingBaseChangeEquiv R k r
  let inclR : matrixCoordDegObj R r d →ₗ[R] matrixCoordRing R r :=
    { toFun := fun p ↦ degToPoly p
      map_add' := fun a b ↦ Submodule.coe_add a b
      map_smul' := fun c a ↦ Submodule.coe_smul c a }
  let projR : matrixCoordRing R r →ₗ[R] matrixCoordDegObj R r d :=
    { toFun := fun p ↦ ⟨MvPolynomial.homogeneousComponent d p,
        MvPolynomial.homogeneousComponent_isHomogeneous d p⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
      map_smul' := fun c a ↦ Subtype.ext (map_smul _ c a) }
  have heRing_tmul : ∀ (c : k) (p : matrixCoordRing R r),
      eRing (c ⊗ₜ[R] p) = MvPolynomial.C c * MvPolynomial.map (algebraMap R k) p :=
    matrixCoordRingBaseChangeEquiv_tmul R k r
  let toLin : (k ⊗[R] matrixCoordDegObj R r d) →ₗ[k] matrixCoordDegObj k r d :=
    { toFun := fun u ↦ ⟨eRing (inclR.baseChange k u), by
        induction u using TensorProduct.inductionOn with
        | add a b ha hb =>
          rw [map_add, map_add]
          exact ha.add hb
        | tmul c p =>
          rw [LinearMap.baseChange_tmul, heRing_tmul]
          have hp2 : (inclR p).IsHomogeneous d := p.2
          have hhom : (MvPolynomial.C c * MvPolynomial.map (algebraMap R k) (inclR p)).IsHomogeneous
              d := by
            simpa only [zero_add] using MvPolynomial.IsHomogeneous.mul
              (MvPolynomial.isHomogeneous_C _ c) (hp2.map (algebraMap R k))
          exact hhom⟩
      map_add' := fun a b ↦ Subtype.ext (by
        change eRing (inclR.baseChange k (a + b)) =
          eRing (inclR.baseChange k a) + eRing (inclR.baseChange k b)
        rw [map_add, map_add])
      map_smul' := fun c a ↦ Subtype.ext (by
        change eRing (inclR.baseChange k (c • a)) =
          c • eRing (inclR.baseChange k a)
        rw [map_smul, map_smul]) }
  let invLin : matrixCoordDegObj k r d →ₗ[k] (k ⊗[R] matrixCoordDegObj R r d) :=
    projR.baseChange k ∘ₗ eRing.symm.toLinearMap.comp
      (matrixCoordDegSubcomodule k k r d).toSubmodule.subtype
  have hret : ∀ u : k ⊗[R] matrixCoordDegObj R r d,
      projR.baseChange k (inclR.baseChange k u) = u := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul c p =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      refine congrArg (c ⊗ₜ[R] ·) (Subtype.ext ?_)
      change MvPolynomial.homogeneousComponent d p.1 = p.1
      rw [MvPolynomial.homogeneousComponent_of_mem p.2]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hsec : ∀ q : matrixCoordDegObj k r d,
      inclR.baseChange k (projR.baseChange k (eRing.symm q.1)) = eRing.symm q.1 := fun q ↦ by
    have hq : q.1 = ∑ m ∈ q.1.support, MvPolynomial.monomial m (q.1.coeff m) := q.1.as_sum
    rw [hq, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdegm : (MvPolynomial.monomial m (1 : R)).IsHomogeneous d := by
      have hm_deg := q.2 (MvPolynomial.mem_support_iff.mp hm)
      intro n hn
      rw [MvPolynomial.coeff_monomial] at hn
      split_ifs at hn with hnm
      · exact hnm ▸ hm_deg
      · exact absurd rfl hn
    have hmon : eRing.symm (MvPolynomial.monomial m (q.1.coeff m)) =
        q.1.coeff m ⊗ₜ[R] MvPolynomial.monomial m (1 : R) := by
      apply eRing.injective
      rw [eRing.apply_symm_apply, heRing_tmul, MvPolynomial.map_monomial, map_one,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    change q.1.coeff m ⊗ₜ[R] (MvPolynomial.homogeneousComponent d (MvPolynomial.monomial m (1 : R))) =
      q.1.coeff m ⊗ₜ[R] MvPolynomial.monomial m (1 : R)
    refine congrArg (q.1.coeff m ⊗ₜ[R] ·) ?_
    rw [MvPolynomial.homogeneousComponent_of_mem hdegm, ite_eq_left_iff]
    intro h; exact absurd rfl h
  let e : (k ⊗[R] matrixCoordDegObj R r d) ≃ₗ[k] matrixCoordDegObj k r d :=
    LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext fun q ↦ Subtype.ext (by
        change eRing (inclR.baseChange k (projR.baseChange k (eRing.symm q.1))) = q.1
        have hs := hsec q
        rw [hs]
        exact eRing.apply_symm_apply q.1))
      (LinearMap.ext fun u ↦ by
        change projR.baseChange k (eRing.symm (eRing (inclR.baseChange k u))) = u
        rw [eRing.symm_apply_apply, hret u])
  let e' : gl2BaseChange k (matrixCoordDegObj R r d) ≃ₗ[k] matrixCoordDegObj k r d := e
  let L₁ : gl2BaseChange k (matrixCoordDegObj R r d) →ₗ[k] (matrixCoordRing k r ⊗[k] OGL2 k) :=
    (SMulMemClass.subtype (matrixCoordDegSubcomodule k k r d)).rTensor (OGL2 k) ∘ₗ
      (TensorProduct.map e'.toLinearMap LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := k) (C := OGL2 k)
          (M := gl2BaseChange k (matrixCoordDegObj R r d)))
  let L₂ : gl2BaseChange k (matrixCoordDegObj R r d) →ₗ[k] (matrixCoordRing k r ⊗[k] OGL2 k) :=
    (SMulMemClass.subtype (matrixCoordDegSubcomodule k k r d)).rTensor (OGL2 k) ∘ₗ
      (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := matrixCoordDegObj k r d) ∘ₗ
        e'.toLinearMap)
  have hcoact : ∀ u : k ⊗[R] matrixCoordDegObj R r d, L₁ u = L₂ u := fun u ↦ by
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => exact (L₁.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans (L₂.map_add x y).symm)
    | tmul c p =>
      have hco : L₂ (c ⊗ₜ[R] p) = matrixCoordCoactAlgHom k k r (eRing (c ⊗ₜ[R] p.1)) := by
        dsimp only [L₂, LinearMap.comp_apply, LinearEquiv.coe_coe]
        erw [TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
      rw [hco]
      change (SMulMemClass.subtype (matrixCoordDegSubcomodule k k r d)).rTensor (OGL2 k)
        (TensorProduct.map e'.toLinearMap LinearMap.id
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k)
            (M := gl2BaseChange k (matrixCoordDegObj R r d)) (c ⊗ₜ[R] p))) = _
      have hbc := gl2BaseChange_coact_tmul (matrixCoordDegObj R r d) c p
      rw [hbc]
      have hpco : (SMulMemClass.subtype (matrixCoordDegSubcomodule R R r d)).rTensor (OGL2 R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R r d) p) =
          matrixCoordCoactAlgHom R R r p.1 := by
        erw [TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
      have hL : ∀ z : matrixCoordDegObj R r d ⊗[R] OGL2 R,
          (SMulMemClass.subtype (matrixCoordDegSubcomodule k k r d)).rTensor (OGL2 k)
            (TensorProduct.map e.toLinearMap LinearMap.id
              ((TensorProduct.map LinearMap.id (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
                ((TensorProduct.AlgebraTensorModule.distribBaseChange R k
                  (matrixCoordDegObj R r d) (OGL2 R)) (c ⊗ₜ[R] z)))) =
          (TensorProduct.map eRing.toLinearMap (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
            ((TensorProduct.AlgebraTensorModule.distribBaseChange R k (matrixCoordRing R r) (OGL2 R))
              (c ⊗ₜ[R] ((SMulMemClass.subtype (matrixCoordDegSubcomodule R R r d)).rTensor (OGL2 R) z))) := by
        intro z
        let F₁ : (matrixCoordDegObj R r d ⊗[R] OGL2 R) →+ (matrixCoordRing k r ⊗[k] OGL2 k) :=
          { toFun := fun w ↦ (SMulMemClass.subtype (matrixCoordDegSubcomodule k k r d)).rTensor (OGL2 k)
              (TensorProduct.map e.toLinearMap LinearMap.id
                ((TensorProduct.map LinearMap.id (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
                  ((TensorProduct.AlgebraTensorModule.distribBaseChange R k
                    (matrixCoordDegObj R r d) (OGL2 R)) (c ⊗ₜ[R] w))))
            map_zero' := by simp only [TensorProduct.tmul_zero, map_zero]; rfl
            map_add' := fun a b ↦ by
              erw [TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
                LinearMap.map_add]; rfl }
        let F₂ : (matrixCoordDegObj R r d ⊗[R] OGL2 R) →+ (matrixCoordRing k r ⊗[k] OGL2 k) :=
          { toFun := fun w ↦ (TensorProduct.map eRing.toLinearMap
              (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R k (matrixCoordRing R r) (OGL2 R))
                (c ⊗ₜ[R] ((SMulMemClass.subtype (matrixCoordDegSubcomodule R R r d)).rTensor (OGL2 R) w)))
            map_zero' := by erw [LinearMap.map_zero]
            map_add' := fun a b ↦ by
              erw [LinearMap.map_add, TensorProduct.tmul_add, LinearMap.map_add, LinearMap.map_add]
              rfl }
        change F₁ z = F₂ z
        induction z using TensorProduct.inductionOn with
        | add a b ha hb => rw [F₁.map_add, F₂.map_add, ha, hb]
        | tmul q g =>
          change (SMulMemClass.subtype (matrixCoordDegSubcomodule k k r d)).rTensor (OGL2 k)
              (TensorProduct.map e.toLinearMap LinearMap.id
                ((TensorProduct.map LinearMap.id (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
                  ((TensorProduct.AlgebraTensorModule.distribBaseChange R k
                    (matrixCoordDegObj R r d) (OGL2 R)) (c ⊗ₜ[R] (q ⊗ₜ[R] g))))) =
            (TensorProduct.map eRing.toLinearMap (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R k (matrixCoordRing R r) (OGL2 R))
                (c ⊗ₜ[R] ((SMulMemClass.subtype (matrixCoordDegSubcomodule R R r d)).rTensor (OGL2 R)
                  (q ⊗ₜ[R] g))))
          rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
            LinearMap.id_apply, TensorProduct.map_tmul, LinearMap.id_apply]
          erw [LinearMap.rTensor_tmul]
      erw [hL]
      rw [hpco]
      let φ₁ : matrixCoordRing R r →+* matrixCoordRing k r ⊗[k] OGL2 k :=
        { toFun := fun x ↦ (TensorProduct.map eRing.toLinearMap
            (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
            ((TensorProduct.AlgebraTensorModule.distribBaseChange R k (matrixCoordRing R r) (OGL2 R))
              ((1 : k) ⊗ₜ[R] matrixCoordCoactAlgHom R R r x))
          map_one' := by
            rw [map_one]
            change (TensorProduct.map eRing.toLinearMap
              (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R k (matrixCoordRing R r) (OGL2 R))
                ((1 : k) ⊗ₜ[R] ((1 : matrixCoordRing R r) ⊗ₜ[R] (1 : OGL2 R)))) = 1
            simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
              LinearEquiv.coe_coe]
            rw [← Algebra.TensorProduct.one_def]
            change eRing 1 ⊗ₜ[k] (ogl2BaseChangeIso (R := R) k).hom.hom 1 = 1
            rw [map_one, map_one, Algebra.TensorProduct.one_def]
          map_mul' := fun x y ↦ by
            rw [map_mul]
            generalize matrixCoordCoactAlgHom R R r x = zx
            generalize matrixCoordCoactAlgHom R R r y = zy
            induction zx using TensorProduct.inductionOn with
            | add a b ha hb => simp only [add_mul, TensorProduct.tmul_add, map_add, ha, hb]
            | tmul qx gx =>
              induction zy using TensorProduct.inductionOn with
              | add a b ha hb => simp only [mul_add, TensorProduct.tmul_add, map_add, ha, hb]
              | tmul qy gy =>
                simp only [Algebra.TensorProduct.tmul_mul_tmul,
                  TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
                  LinearEquiv.coe_coe]
                congr 1
                · change eRing (1 ⊗ₜ[R] (qx * qy)) = eRing (1 ⊗ₜ[R] qx) * eRing (1 ⊗ₜ[R] qy)
                  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
                · change (ogl2BaseChangeIso (R := R) k).hom.hom (1 ⊗ₜ[R] (gx * gy)) =
                    (ogl2BaseChangeIso (R := R) k).hom.hom (1 ⊗ₜ[R] gx) *
                      (ogl2BaseChangeIso (R := R) k).hom.hom (1 ⊗ₜ[R] gy)
                  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          map_zero' := by simp
          map_add' := fun x y ↦ by simp [map_add, TensorProduct.tmul_add] }
      let φ₂ : matrixCoordRing R r →+* matrixCoordRing k r ⊗[k] OGL2 k :=
        (matrixCoordCoactAlgHom k k r).toRingHom.comp (MvPolynomial.map (algebraMap R k))
      have hφ : φ₁ = φ₂ := by
        refine MvPolynomial.ringHom_ext (fun z ↦ ?_) (fun ⟨i, a, b⟩ ↦ ?_)
        · change (TensorProduct.map eRing.toLinearMap
              (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R k (matrixCoordRing R r) (OGL2 R))
                ((1 : k) ⊗ₜ[R] matrixCoordCoactAlgHom R R r (MvPolynomial.C z))) =
            matrixCoordCoactAlgHom k k r (MvPolynomial.map (algebraMap R k) (MvPolynomial.C z))
          simp only [MvPolynomial.map_C, matrixCoordCoactAlgHom_C,
            TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
            LinearEquiv.coe_coe]
          change eRing (1 ⊗ₜ[R] MvPolynomial.C z) ⊗ₜ[k]
              (ogl2BaseChangeIso (R := R) k).hom.hom (1 ⊗ₜ[R] 1) =
            MvPolynomial.C ((algebraMap R k) z) ⊗ₜ[k] 1
          rw [heRing_tmul, MvPolynomial.map_C, MvPolynomial.C_1, one_mul]
          have h1 : (1 : k) ⊗ₜ[R] (1 : OGL2 R) = 1 := Algebra.TensorProduct.one_def.symm
          rw [h1, map_one]
        · change (TensorProduct.map eRing.toLinearMap
              (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R k (matrixCoordRing R r) (OGL2 R))
                ((1 : k) ⊗ₜ[R] matrixCoordCoactAlgHom R R r (MvPolynomial.X (i, a, b)))) =
            matrixCoordCoactAlgHom k k r
              (MvPolynomial.map (algebraMap R k) (MvPolynomial.X (i, a, b)))
          simp only [MvPolynomial.map_X, matrixCoordCoactAlgHom_X, TensorProduct.tmul_sum, map_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
            LinearEquiv.coe_coe]
          refine congrArg₂ (· ⊗ₜ[k] ·) ?_ ?_
          · change eRing (1 ⊗ₜ[R] MvPolynomial.X (i, p, q)) = MvPolynomial.X (i, p, q)
            rw [heRing_tmul, MvPolynomial.map_X, MvPolynomial.C_1, one_mul]
          · have hm := TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix
              R k 2
            have hp_eq : (ogl2BaseChangeIso (R := R) k).hom.hom ((1 : k) ⊗ₜ[R] matEntry R p a) =
                matEntry k p a := hm p a
            have hq_eq : (ogl2BaseChangeIso (R := R) k).hom.hom
                ((1 : k) ⊗ₜ[R] HopfAlgebra.antipode R (matEntry R b q)) =
                HopfAlgebra.antipode k (matEntry k b q) := by
              have ha_hom := BialgHomClass.map_antipode (ogl2BaseChangeIso (R := R) k).hom.hom
                ((1 : k) ⊗ₜ[R] matEntry R b q)
              have h1 : HopfAlgebra.antipode k ((1 : k) ⊗ₜ[R] matEntry R b q) =
                  (1 : k) ⊗ₜ[R] HopfAlgebra.antipode R (matEntry R b q) := rfl
              have hmq : (ogl2BaseChangeIso (R := R) k).hom.hom ((1 : k) ⊗ₜ[R] matEntry R b q) =
                  matEntry k b q := hm b q
              rw [← h1, ha_hom, hmq]
            have hmul := map_mul (ogl2BaseChangeIso (R := R) k).hom.hom
              ((1 : k) ⊗ₜ[R] matEntry R p a) ((1 : k) ⊗ₜ[R] HopfAlgebra.antipode R (matEntry R b q))
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hmul
            change (ogl2BaseChangeIso (R := R) k).hom.hom
                ((1 : k) ⊗ₜ[R] (matEntry R p a * HopfAlgebra.antipode R (matEntry R b q))) =
              matEntry k p a * HopfAlgebra.antipode k (matEntry k b q)
            rw [hmul, hp_eq, hq_eq]
      have hc : ∀ z : matrixCoordRing R r ⊗[R] OGL2 R,
          (TensorProduct.map eRing.toLinearMap (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
            ((TensorProduct.AlgebraTensorModule.distribBaseChange R k (matrixCoordRing R r) (OGL2 R))
              (c ⊗ₜ[R] z)) =
          (MvPolynomial.C c ⊗ₜ[k] (1 : OGL2 k)) *
            (TensorProduct.map eRing.toLinearMap (ogl2BaseChangeIso (R := R) k).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R k (matrixCoordRing R r) (OGL2 R))
                ((1 : k) ⊗ₜ[R] z)) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, mul_add, ha, hb]
        | tmul q g =>
          rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
            TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
            TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
          change eRing (c ⊗ₜ[R] q) ⊗ₜ[k] (ogl2BaseChangeIso (R := R) k).hom.hom (1 ⊗ₜ[R] g) =
            (MvPolynomial.C c * eRing (1 ⊗ₜ[R] q)) ⊗ₜ[k]
              (1 * (ogl2BaseChangeIso (R := R) k).hom.hom (1 ⊗ₜ[R] g))
          rw [heRing_tmul, heRing_tmul, map_one, one_mul, one_mul]
      rw [hc]
      change (MvPolynomial.C c ⊗ₜ[k] (1 : OGL2 k)) * φ₁ (degToPoly p) =
        matrixCoordCoactAlgHom k k r (eRing (c ⊗ₜ[R] degToPoly p))
      rw [hφ]
      change (MvPolynomial.C c ⊗ₜ[k] (1 : OGL2 k)) *
          (matrixCoordCoactAlgHom k k r (MvPolynomial.map (algebraMap R k) (degToPoly p))) =
        matrixCoordCoactAlgHom k k r (eRing (c ⊗ₜ[R] degToPoly p))
      rw [heRing_tmul, map_mul, matrixCoordCoactAlgHom_C]
  exact TauCeti.ComoduleCat.isoOfLinearEquiv k (OGL2 k) e'
    (LinearMap.ext fun u ↦ Module.Flat.rTensor_preserves_injective_linearMap
      (SMulMemClass.subtype (matrixCoordDegSubcomodule k k r d)) Subtype.val_injective (hcoact u))

end DonkinFFTHelper

end RationalGL2
