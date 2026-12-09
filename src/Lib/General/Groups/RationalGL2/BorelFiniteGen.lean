module

public import Lib.General.Groups.RationalGL2.BorelTwistCocycle
import Lib.General.Groups.RationalGL2.BorelFiniteGenHelper2

/-!
# Base-change compatibility of `gl2H0ToBorelTwist`

Re-exports `BorelFiniteGenBase`, `BorelWeightBound`, `BorelTwistCocycle`, and
`BorelTwistBaseChange`, and states base-change surjectivity of `gl2H0ToBorelTwist`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

open BorelFiniteGenHelper

section Helpers
variable {S : Type u} [CommRing S] [Algebra R S]

private noncomputable def twistBaseChangeIso (V : GL2Mod R) (c : ℤ) :
    borelBaseChange S (twistBModule R V c) ≅ twistBModule S (gl2BaseChange S V) c := by
  let ridR : twistBModule R V c ≃ₗ[R] (resB R).obj V := TensorProduct.rid R ((resB R).obj V)
  let e1 : S ⊗[R] twistBModule R V c ≃ₗ[S] S ⊗[R] ((resB R).obj V) :=
    LinearEquiv.ofLinearMap (ridR.toLinearMap.baseChange S) (ridR.symm.toLinearMap.baseChange S)
      (baseChange_lhom_ext'' fun s v ↦ by
        rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        exact congrArg (s ⊗ₜ[R] ·) (ridR.apply_symm_apply v))
      (baseChange_lhom_ext'' fun s m ↦ by
        rw [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        exact congrArg (s ⊗ₜ[R] ·) (ridR.symm_apply_apply m))
  let e : borelBaseChange S (twistBModule R V c) ≃ₗ[S] twistBModule S (gl2BaseChange S V) c :=
    e1.trans (TensorProduct.rid S ((resB S).obj (gl2BaseChange S V))).symm
  refine TauCeti.ComoduleCat.isoOfLinearEquiv S (OB S) e (LinearMap.ext fun z ↦ ?_)
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    let a' : borelBaseChange S (twistBModule R V c) := a
    let b' : borelBaseChange S (twistBModule R V c) := b
    change (TensorProduct.map e.toLinearMap LinearMap.id)
        (TauCeti.Comodule.coact (R := S) (C := OB S) (M := borelBaseChange S (twistBModule R V c)) (a' + b')) =
      TauCeti.Comodule.coact (R := S) (C := OB S) (M := twistBModule S (gl2BaseChange S V) c) (e (a' + b'))
    simp only [map_add]
    exact congrArg₂ (· + ·) ha hb
  | tmul s m => induction m using TensorProduct.inductionOn with
    | add a b ha hb =>
      let sa : borelBaseChange S (twistBModule R V c) := s ⊗ₜ[R] (a : twistBModule R V c)
      let sb : borelBaseChange S (twistBModule R V c) := s ⊗ₜ[R] (b : twistBModule R V c)
      rw [show (s ⊗ₜ[R] (a + b : twistBModule R V c) : borelBaseChange S (twistBModule R V c)) = sa + sb from
        TensorProduct.tmul_add s _ _]
      change (TensorProduct.map e.toLinearMap LinearMap.id)
          (TauCeti.Comodule.coact (R := S) (C := OB S) (M := borelBaseChange S (twistBModule R V c)) (sa + sb)) =
        TauCeti.Comodule.coact (R := S) (C := OB S) (M := twistBModule S (gl2BaseChange S V) c) (e (sa + sb))
      simp only [map_add]
      exact congrArg₂ (· + ·) ha hb
    | tmul v r =>
      let m0 : twistBModule R V c := v ⊗ₜ[R] r
      let r0 : R := r
      let vV : V := v
      let svG : gl2BaseChange S V := s ⊗ₜ[R] vV
      let sv : (resB S).obj (gl2BaseChange S V) := svG
      have he (v0 : (resB R).obj V) :
          e (s ⊗ₜ[R] (v0 ⊗ₜ[R] r : twistBModule R V c)) =
            ((s ⊗ₜ[R] (v0 : V)) ⊗ₜ[S] (algebraMap R S r0 : charModule S c (-c))) := by
        change ((s ⊗ₜ[R] (r0 • (v0 : V))) ⊗ₜ[S] (1 : S)) = _
        rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S r0,
          TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      let _ : TauCeti.Comodule S (S ⊗[R] OB R) (S ⊗[R] (twistBModule R V c)) := TauCeti.Comodule.baseChange S
      let _ := TauCeti.Comodule.tensor R (OB R) ((resB R).obj V) (charModule R c (-c))
      let _ := TauCeti.Comodule.tensor S (OB S) ((resB S).obj (gl2BaseChange S V)) (charModule S c (-c))
      change TensorProduct.map e.toLinearMap LinearMap.id
          (TauCeti.Comodule.coact (R := S) (C := OB S) (M := borelBaseChange S (twistBModule R V c)) (s ⊗ₜ[R] m0)) =
        TauCeti.Comodule.coact (R := S) (C := OB S) (M := twistBModule S (gl2BaseChange S V) c) (e (s ⊗ₜ[R] m0))
      have h1 : TauCeti.Comodule.coact (R := S) (C := OB S) (M := borelBaseChange S (twistBModule R V c)) (s ⊗ₜ[R] m0) =
          (TensorProduct.map LinearMap.id (obBaseChangeIso (R := R) S).hom.hom.toLinearMap)
            ((TensorProduct.AlgebraTensorModule.distribBaseChange R S (twistBModule R V c) (OB R))
              (s ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OB R) (M := twistBModule R V c) m0)) := by
        change TauCeti.Comodule.corestrictCoact (obBaseChangeIso (R := R) S).hom.hom.toCoalgHom
            (M := S ⊗[R] twistBModule R V c) (s ⊗ₜ[R] m0) = _
        rw [TauCeti.Comodule.corestrictCoact_apply, TauCeti.Comodule.baseChange_coact,
          TauCeti.Comodule.baseChangeCoact_tmul]
      have htc : TauCeti.Comodule.coact (R := R) (C := OB R) (M := twistBModule R V c) m0 =
          TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
            (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v ⊗ₜ[R]
              TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R c (-c)) r) :=
        (LinearMap.congr_fun (TauCeti.Comodule.tensor_coact (R := R) (C := OB R)
          (M := (resB R).obj V) (N := charModule R c (-c))) (v ⊗ₜ[R] r)).trans
          (TauCeti.Comodule.tensorCoact_tmul v r)
      let eB : (S ⊗[R] (((resB R).obj V) ⊗[R] charModule R c (-c))) →ₗ[S]
          (((resB S).obj (gl2BaseChange S V)) ⊗[S] charModule S c (-c)) :=
        { toFun := e, map_add' := e.map_add', map_smul' := e.map_smul' }
      have hL1 : (TensorProduct.map e.toLinearMap LinearMap.id)
            ((TensorProduct.map LinearMap.id (obBaseChangeIso (R := R) S).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R S (twistBModule R V c) (OB R))
                (s ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OB R) (M := twistBModule R V c) m0))) =
          (TensorProduct.map eB LinearMap.id)
            ((TensorProduct.map LinearMap.id (obBaseChangeIso (R := R) S).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R S
                (((resB R).obj V) ⊗[R] charModule R c (-c)) (OB R))
                (s ⊗ₜ[R] TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
                  (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v ⊗ₜ[R]
                    TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R c (-c)) r)))) :=
        congrArg (fun z ↦ (TensorProduct.map e.toLinearMap LinearMap.id)
          ((TensorProduct.map LinearMap.id (obBaseChangeIso (R := R) S).hom.hom.toLinearMap)
            ((TensorProduct.AlgebraTensorModule.distribBaseChange R S _ (OB R)) (s ⊗ₜ[R] z)))) htc
      have hR : TauCeti.Comodule.coact (R := S) (C := OB S) (M := twistBModule S (gl2BaseChange S V) c)
            (sv ⊗ₜ[S] (algebraMap R S r0 : charModule S c (-c))) =
          TauCeti.Comodule.tensorCombine (R := S) (C := OB S)
            (TauCeti.Comodule.coact (R := S) (C := OB S) (M := (resB S).obj (gl2BaseChange S V)) sv ⊗ₜ[S]
              TauCeti.Comodule.coact (R := S) (C := OB S) (M := charModule S c (-c)) (algebraMap R S r0)) :=
        (LinearMap.congr_fun (TauCeti.Comodule.tensor_coact (R := S) (C := OB S)
          (M := (resB S).obj (gl2BaseChange S V)) (N := charModule S c (-c))) _).trans
          (TauCeti.Comodule.tensorCoact_tmul _ _)
      let _ : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] V) := TauCeti.Comodule.baseChange S
      let toResR : V →ₗ[R] (resB R).obj V :=
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let toResS : (S ⊗[R] V) →ₗ[S] (resB S).obj (gl2BaseChange S V) :=
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hcvR : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v =
          TensorProduct.map toResR (gl2ToB R).hom.toLinearMap
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) vV) := rfl
      have hcvG : TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := gl2BaseChange S V) svG =
          (TensorProduct.map LinearMap.id (ogl2BaseChangeIso (R := R) S).hom.hom.toLinearMap)
            ((TensorProduct.AlgebraTensorModule.distribBaseChange R S V (OGL2 R))
              (s ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) vV)) := by
        change TauCeti.Comodule.corestrictCoact (ogl2BaseChangeIso (R := R) S).hom.hom.toCoalgHom (M := S ⊗[R] V) (s ⊗ₜ[R] vV) = _
        rw [TauCeti.Comodule.corestrictCoact_apply, TauCeti.Comodule.baseChange_coact,
          TauCeti.Comodule.baseChangeCoact_tmul]
      have hcvS : TauCeti.Comodule.coact (R := S) (C := OB S) (M := (resB S).obj (gl2BaseChange S V)) sv =
          TensorProduct.map toResS (gl2ToB S).hom.toLinearMap
            ((TensorProduct.map LinearMap.id (ogl2BaseChangeIso (R := R) S).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R S V (OGL2 R))
                (s ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) vV))) :=
        (rfl : TauCeti.Comodule.coact (R := S) (C := OB S) (M := (resB S).obj (gl2BaseChange S V)) sv =
          TensorProduct.map toResS (gl2ToB S).hom.toLinearMap
            (TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := gl2BaseChange S V) svG)).trans
          (congrArg (TensorProduct.map toResS (gl2ToB S).hom.toLinearMap) hcvG)
      have hcr : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R c (-c)) r =
          r ⊗ₜ[R] (weightChar R c (-c) : OB R) := rfl
      let crS : charModule S c (-c) := algebraMap R S r0
      have hcrS : TauCeti.Comodule.coact (R := S) (C := OB S) (M := charModule S c (-c)) crS =
          crS ⊗ₜ[S] (weightChar S c (-c) : OB S) := rfl
      rw [he v]
      refine (congrArg (TensorProduct.map e.toLinearMap LinearMap.id) h1).trans (hL1.trans ?_)
      refine Eq.trans ?_ hR.symm
      rw [hcvR, hcvS, hcr, hcrS]
      suffices hgoal :
          (TensorProduct.map eB LinearMap.id)
            ((TensorProduct.map LinearMap.id (obBaseChangeIso (R := R) S).hom.hom.toLinearMap)
              ((TensorProduct.AlgebraTensorModule.distribBaseChange R S
                (((resB R).obj V) ⊗[R] charModule R c (-c)) (OB R))
                (s ⊗ₜ[R] TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
                  (TensorProduct.map toResR (gl2ToB R).hom.toLinearMap
                    (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) vV) ⊗ₜ[R]
                    (r ⊗ₜ[R] (weightChar R c (-c) : OB R)))))) =
          TauCeti.Comodule.tensorCombine (R := S) (C := OB S)
            (TensorProduct.map toResS (gl2ToB S).hom.toLinearMap
              ((TensorProduct.map LinearMap.id (ogl2BaseChangeIso (R := R) S).hom.hom.toLinearMap)
                ((TensorProduct.AlgebraTensorModule.distribBaseChange R S V (OGL2 R))
                  (s ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) vV))) ⊗ₜ[S]
              (crS ⊗ₜ[S] (weightChar S c (-c) : OB S))) by
        exact hgoal
      generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) vV = cv
      induction cv using TensorProduct.inductionOn with
      | add _ _ ha hb =>
        simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
        exact congrArg₂ (· + ·) ha hb
      | tmul v' g =>
        simp only [TensorProduct.map_tmul, TauCeti.Comodule.tensorCombine_tmul_tmul,
          TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, LinearMap.id_apply]
        have h2 : (obBaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] ((gl2ToB R).hom g * (weightChar R c (-c) : OB R))) =
            (gl2ToB S).hom ((ogl2BaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] g)) * (weightChar S c (-c) : OB S) := by
          rw [← one_mul (1 : S), ← Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul,
            obBaseChangeIso_hom_one_tmul_weightChar]
          congr 1; exact congrArg (fun φ ↦ φ.hom ((1 : S) ⊗ₜ[R] g)) (baseChangeMap_gl2ToB R (S := S))
        erw [he v', h2]
        rfl

end Helpers

/-- Compatibility of `gl2H0ToBorelTwist` with coefficient base change `R → S`: for any `V` and `j`,
if `gl2H0ToBorelTwist S (gl2BaseChange S V) j` and `gl2CohomologyBaseChangeMap S V 0` are
surjective and `borelCohomologyBaseChangeMap S (V(j)) j` is injective, then
`(gl2H0ToBorelTwist R V j).baseChange S` is surjective. -/
theorem gl2H0ToBorelTwist_baseChange_surjective {S : Type u} [CommRing S] [Algebra R S]
    (V : GL2Mod R) (j : ℕ)
    (hsurj : Function.Surjective (gl2H0ToBorelTwist S (gl2BaseChange S V) j))
    (h0 : Function.Surjective (gl2CohomologyBaseChangeMap S V 0))
    (hj : Function.Injective (borelCohomologyBaseChangeMap S (twistBModule R V (j : ℤ)) j)) :
    Function.Surjective ((gl2H0ToBorelTwist R V j).baseChange S) := by
  let M := twistBModule R V (j : ℤ); let M' := twistBModule S (gl2BaseChange S V) (j : ℤ)
  let eM := twistBaseChangeIso R (S := S) V (j : ℤ)
  have hcomm : ((borelCohomologyFunctor S j).map eM.hom).hom ∘ₗ
      borelCohomologyBaseChangeMap S M j ∘ₗ (gl2H0ToBorelTwist R V j).baseChange S =
      gl2H0ToBorelTwist S (gl2BaseChange S V) j ∘ₗ gl2CohomologyBaseChangeMap S V 0 := by
    refine baseChange_lhom_ext'' fun s x ↦ ?_
    let v := (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) V).hom.hom x
    let zv := TauCeti.Comodule.Cohomology.cocyclesMk (n := 0) v.1
      (TauCeti.Comodule.Cohomology.d_zero_eq_zero_of_mem_fixedSubcomodule v.2)
    have hxv : x = ((TauCeti.Comodule.Cohomology.cochainComplex R (OGL2 R) V).homologyπ 0).hom zv :=
      (congrArg (fun k ↦ k.hom x) (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) V).hom_inv_id).symm.trans
        (TauCeti.Comodule.Cohomology.homologyπ_cocyclesMk_zero (R := R) (H := OGL2 R) (M := V) v).symm
    let w := (TauCeti.Comodule.Cohomology.cohomologyZeroIso S (OGL2 S) (gl2BaseChange S V)).hom.hom
      (gl2CohomologyBaseChangeMap S V 0 (s ⊗ₜ[R] x))
    have hw : w.1 = s ⊗ₜ[R] v.1 := by
      let CGLS := TauCeti.Comodule.Cohomology.cochainComplex S (OGL2 S) (gl2BaseChange S V)
      let _ : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] V) := TauCeti.Comodule.baseChange S
      let ψGL : (S ⊗[R] V) →ₗ[S] gl2BaseChange S V :=
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      dsimp only [w]; rw [hxv]; dsimp only [gl2CohomologyBaseChangeMap]
      rw [homologyBaseChange_tmul', map_smul]
      erw [Submodule.coe_smul, TauCeti.Comodule.Cohomology.coe_cohomologyZeroIso_hom_homologyπ]
      let v0 : V := ((TauCeti.Comodule.Cohomology.cochainComplex R (OGL2 R) V).iCycles 0).hom zv
      let c0 : CGLS.X 0 := (cochainsCorestrictMap S (ogl2BaseChangeIso (R := R) S).hom.hom ψGL 0 ∘ₗ
          (cochainsBaseChangeEquiv S (OGL2 R) V 0).toLinearMap) (1 ⊗ₜ[R] v0)
      have hc0 : (CGLS.d 0 1).hom c0 = 0 := by
        change TauCeti.Comodule.Cohomology.d S (OGL2 S) (gl2BaseChange S V) 0 c0 = 0
        dsimp only [c0]
        rw [← LinearMap.comp_apply, ← LinearMap.comp_assoc,
          d_comp_cochainsCorestrictMap S (ogl2BaseChangeIso (R := R) S).hom.hom ψGL (fun _ ↦ rfl),
          LinearMap.comp_assoc, d_comp_cochainsBaseChangeEquiv, ← LinearMap.comp_assoc,
          LinearMap.comp_apply, LinearMap.baseChange_tmul]
        have hd0 : TauCeti.Comodule.Cohomology.d R (OGL2 R) V 0 v0 = 0 :=
          d_iCycles_zero' (R' := R) (C := TauCeti.Comodule.Cohomology.cochainComplex R (OGL2 R) V) 0 zv
        rw [hd0, TensorProduct.tmul_zero, map_zero]
      have hi0 : (CGLS.iCycles 0).hom (CGLS.cyclesMk c0 (0 + 1) (by simp) hc0) = c0 := by
        simpa using CGLS.i_cyclesMk (i := 0) c0 (0 + 1) (by simp) hc0
      change s • ((CGLS.iCycles 0).hom (CGLS.cyclesMk c0 (0 + 1) (by simp) hc0)) = s ⊗ₜ[R] v.1
      rw [hi0]
      dsimp only [c0, ψGL, v0]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cochainsBaseChangeEquiv, LinearEquiv.refl_apply,
        cochainsCorestrictMap]
      erw [LinearMap.coe_mk, AddHom.coe_mk, id_eq, TauCeti.Comodule.Cohomology.iCycles_cocyclesMk]
      change s • (1 ⊗ₜ[R] v.1 : S ⊗[R] V) = s ⊗ₜ[R] v.1
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    let CR := normUCochainComplexTInv R M; let CS := normUCochainComplexTInv S (borelBaseChange S M)
    let CS' := normUCochainComplexTInv S M'
    let zR := CR.cyclesMk (fixedToNormUCochainsTInv R V j v) (j + 1) (by simp)
      (by change ((CR.d j (j + 1)).hom (fixedToNormUCochainsTInv R V j v)) = 0
          simp only [CR, normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]
          exact Subtype.ext (normUD_repeatY_eq_zero R V v j))
    let xR : normUCochainsTInv R M j := (CR.iCycles j).hom zR
    have hxR : xR.1 = (fixedToNormUCochainsTInv R V j v).1 := by
      dsimp only [xR, zR]; erw [CR.i_cyclesMk (i := j)]
    have hzS_d : (CS.d j (j + 1)).hom (normUCochainsTInvBCMap R M j ((1 : S) ⊗ₜ[R] xR)) = 0 := by
      have h1 := LinearMap.congr_fun (normUCochainsIncl_comm_bc R M j) ((1 : S) ⊗ₜ[R] xR.1)
      have h2 := LinearMap.congr_fun (d_comp_uCochainsBCMap R M j) ((1 : S) ⊗ₜ[R] normUCochainsIncl R M j xR.1)
      have hincl0 : normUCochainsIncl S (borelBaseChange S M) (j + 1)
          (normUD S (borelBaseChange S M) j (normUCochainsBCMap R M j ((1 : S) ⊗ₜ[R] xR.1))) = 0 := by
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at h1 h2
        rw [← LinearMap.comp_apply, normUCochainsIncl_comp_normUD, LinearMap.comp_apply, h1, h2,
          ← LinearMap.comp_apply, ← normUCochainsIncl_comp_normUD, LinearMap.comp_apply]
        have hd0 : normUD R M j xR.1 = 0 := by
          have h0 := d_iCycles_zero' (R' := R) (C := CR) j zR
          simp only [CR, normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom] at h0
          exact congrArg Subtype.val h0
        rw [hd0, map_zero, TensorProduct.tmul_zero, map_zero]
      have hp := congrArg (normUCochainsProj S (borelBaseChange S M) (j + 1)) hincl0
      rw [← LinearMap.comp_apply, normUCochainsProj_comp_incl, LinearMap.id_apply, map_zero] at hp
      have hbc : (normUCochainsTInvBCMap R M j ((1 : S) ⊗ₜ[R] xR)).1 =
          normUCochainsBCMap R M j ((1 : S) ⊗ₜ[R] xR.1) := by
        let _ := normUCochainsTComodule R M j; let _ := normUCochainsTComodule S (borelBaseChange S M) j
        dsimp only [normUCochainsTInvBCMap]
        rw [LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype]
      have hd_eq : ((CS.d j (j + 1)).hom (normUCochainsTInvBCMap R M j ((1 : S) ⊗ₜ[R] xR))).1 =
          normUD S (borelBaseChange S M) j (normUCochainsTInvBCMap R M j ((1 : S) ⊗ₜ[R] xR)).1 := by
        simp only [CS, normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]; rfl
      exact Subtype.ext (hd_eq.trans (by rw [hbc]; exact hp))
    let zS := CS.cyclesMk (normUCochainsTInvBCMap R M j (1 ⊗ₜ[R] xR)) (j + 1) (by simp) hzS_d
    have hL1 : (gl2H0ToBorelTwist R V j).baseChange S (s ⊗ₜ[R] x) =
        (borelCohomologyIsoNormU R M j).inv.hom.baseChange S (s ⊗ₜ[R] (CR.homologyπ j).hom zR) := by
      rw [LinearMap.baseChange_tmul]; rfl
    have hL2 : borelCohomologyBaseChangeMap S M j ((gl2H0ToBorelTwist R V j).baseChange S (s ⊗ₜ[R] x)) =
        (borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom (s • (CS.homologyπ j).hom zS) := by
      rw [hL1]; exact (congrArg (· (s ⊗ₜ[R] (CR.homologyπ j).hom zR))
        (borelCohomologyBaseChangeMap_comp_iso R M j)).trans
        (congrArg (borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom (homologyBaseChange_tmul' R _ _ j s zR))
    have hnat : ((borelCohomologyFunctor S j).map eM.hom).hom ∘ₗ (borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom =
        (borelCohomologyIsoNormU S M' j).inv.hom ∘ₗ
          (HomologicalComplex.homologyMap (normUCochainComplexTInvMap S eM.hom) j).hom := by
      ext y
      have h := congrArg (fun k ↦ k.hom ((borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom y))
        (borelCohomologyIsoNormU_naturality S eM.hom j)
      have hi1 : (borelCohomologyIsoNormU S (borelBaseChange S M) j).hom.hom
          ((borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom y) = y :=
        congrArg (fun k ↦ k.hom y) (borelCohomologyIsoNormU S (borelBaseChange S M) j).inv_hom_id
      have hi2 := congrArg (fun k ↦ k.hom (((borelCohomologyFunctor S j).map eM.hom).hom
        ((borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom y))) (borelCohomologyIsoNormU S M' j).hom_inv_id
      exact hi2.symm.trans (congrArg (borelCohomologyIsoNormU S M' j).inv.hom
        (h.trans (congrArg (HomologicalComplex.homologyMap (normUCochainComplexTInvMap S eM.hom) j).hom hi1)))
    erw [LinearMap.comp_apply, LinearMap.comp_apply, hL2]
    erw [← LinearMap.comp_apply, hnat, LinearMap.comp_apply, map_smul]
    have hzS'_d : (CS'.d j (j + 1)).hom (fixedToNormUCochainsTInv S (gl2BaseChange S V) j w) = 0 := by
      simp only [CS', normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]
      exact Subtype.ext (normUD_repeatY_eq_zero S (gl2BaseChange S V) w j)
    let zS' := CS'.cyclesMk (fixedToNormUCochainsTInv S (gl2BaseChange S V) j w) (j + 1) (by simp) hzS'_d
    change (borelCohomologyIsoNormU S M' j).inv.hom _ =
      (borelCohomologyIsoNormU S M' j).inv.hom ((CS'.homologyπ j).hom zS')
    congr 1
    have hπ := congrArg (fun k ↦ k.hom zS) (HomologicalComplex.homologyπ_naturality (normUCochainComplexTInvMap S eM.hom) j)
    change (HomologicalComplex.homologyMap (normUCochainComplexTInvMap S eM.hom) j).hom ((CS.homologyπ j).hom zS) =
      (CS'.homologyπ j).hom ((HomologicalComplex.cyclesMap (normUCochainComplexTInvMap S eM.hom) j).hom zS) at hπ
    rw [hπ, ← map_smul]
    congr 1; apply (ModuleCat.mono_iff_injective (CS'.iCycles j)).mp inferInstance
    have hci := congrArg (fun k ↦ k.hom zS) (HomologicalComplex.cyclesMap_i (normUCochainComplexTInvMap S eM.hom) j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hci
    have hzS_val : (CS.iCycles j).hom zS = normUCochainsTInvBCMap R M j (1 ⊗ₜ[R] xR) := by
      simpa [zS] using CS.i_cyclesMk (normUCochainsTInvBCMap R M j (1 ⊗ₜ[R] xR)) (j + 1) (by simp) hzS_d
    have hzS'_val : (CS'.iCycles j).hom zS' = fixedToNormUCochainsTInv S (gl2BaseChange S V) j w := by
      simpa [zS'] using CS'.i_cyclesMk (fixedToNormUCochainsTInv S (gl2BaseChange S V) j w) (j + 1) (by simp) hzS'_d
    rw [map_smul, hci, hzS_val, hzS'_val]
    apply Subtype.ext
    change s • (normUCochainsMap S eM.hom j (normUCochainsBCMap R M j (1 ⊗ₜ[R] xR.1))) =
      (fixedToNormUCochainsTInv S (gl2BaseChange S V) j w).1
    rw [hxR]
    let vB : (resB R).obj V := v.1
    let wB : (resB S).obj (gl2BaseChange S V) := w.1
    let cR : charModule R (j : ℤ) (-(j : ℤ)) := (1 : R)
    let cS : charModule S (j : ℤ) (-(j : ℤ)) := (1 : S)
    let mR : M := vB ⊗ₜ[R] cR
    let mS : M' := wB ⊗ₜ[S] cS
    let m0B : borelBaseChange S M := (1 : S) ⊗ₜ[R] mR
    have hfR : (fixedToNormUCochainsTInv R V j v).1 = normUCochainsRepeatY R M j mR := rfl
    have hfS : (fixedToNormUCochainsTInv S (gl2BaseChange S V) j w).1 = normUCochainsRepeatY S M' j mS := rfl
    rw [hfR, hfS, normUCochainsBCMap_repeatY R M j (1 : S) mR]
    have hrep (n : ℕ) (m0 : borelBaseChange S M) :
        normUCochainsMap S eM.hom n (normUCochainsRepeatY S (borelBaseChange S M) n m0) =
          normUCochainsRepeatY S M' n (eM.hom.toLinearMap m0) := by
      induction n with | zero => rfl | succ n ihn => exact congrArg (· ⊗ₜ[S] Finsupp.single 0 (1 : S)) ihn
    change s • normUCochainsMap S eM.hom j (normUCochainsRepeatY S (borelBaseChange S M) j m0B) =
      normUCochainsRepeatY S M' j mS
    rw [hrep j m0B]
    let g0 : (resB S).obj (gl2BaseChange S V) := (1 : S) ⊗ₜ[R] v.1
    let m0' : M' := g0 ⊗ₜ[S] cS
    have he1 : eM.hom.toLinearMap m0B = m0' := by
      change (((1 : S) ⊗ₜ[R] ((1 : R) • v.1)) ⊗ₜ[S] (1 : S)) = _; simp [one_smul]; rfl
    rw [he1, ← map_smul]
    have hs1 : s • m0' = mS := by
      change (s • g0) ⊗ₜ[S] cS = wB ⊗ₜ[S] cS
      rw [show s • g0 = wB from by
        change s • ((1 : S) ⊗ₜ[R] v.1 : S ⊗[R] V) = w.1
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← hw]]
    rw [hs1]
  intro y
  obtain ⟨x0, hx0⟩ := hsurj (((borelCohomologyFunctor S j).map eM.hom).hom (borelCohomologyBaseChangeMap S M j y))
  obtain ⟨x, rfl⟩ := h0 x0
  refine ⟨x, hj (((ModuleCat.mono_iff_injective ((borelCohomologyFunctor S j).map eM.hom)).mp inferInstance) ?_)⟩
  exact (LinearMap.congr_fun hcomm x).trans hx0

end RationalGL2
