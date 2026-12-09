module

public import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
public import Lib.General.Groups.RationalGL2.BorelFiniteGenHelper1
public import Lib.General.Groups.RationalGL2.BorelNormComparison
import Mathlib.Tactic.Lemma

/-!
# Base change of normalized `U`-cochains (helpers for `BorelFiniteGen`)

Split off from `BorelFiniteGen` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

namespace BorelFiniteGenHelper

section Helpers
variable {S : Type u} [CommRing S] [Algebra R S]

lemma borelToUCochainsTInv_comm_bc (M : BMod R) (n : ℕ) :
    letI : TauCeti.Comodule S (S ⊗[R] OB R) (S ⊗[R] M) := TauCeti.Comodule.baseChange S
    borelToUCochainsTInv S (borelBaseChange S M) n ∘ₗ
        (cochainsCorestrictMap S (obBaseChangeIso (R := R) S).hom.hom
          ({ toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : (S ⊗[R] M) →ₗ[S] borelBaseChange S M) n ∘ₗ
          (cochainsBaseChangeEquiv S (OB R) M n).toLinearMap) =
      uCochainsTInvBCMap R M n ∘ₗ (borelToUCochainsTInv R M n).baseChange S := by
  let _ : TauCeti.Comodule S (S ⊗[R] OB R) (S ⊗[R] M) := TauCeti.Comodule.baseChange S
  let ψB : (S ⊗[R] M) →ₗ[S] borelBaseChange S M := { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ψU : borelBaseChange S M →ₗ[S] (resU S).obj (borelBaseChange S M) :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hcore (s : S) (c : TauCeti.Comodule.Cohomology.cochains R (OB R) M n) :
      cochainsCorestrictMap S (bToU S).hom ψU n
          (cochainsCorestrictMap S (obBaseChangeIso (R := R) S).hom.hom ψB n (cochainsBaseChangeEquiv S (OB R) M n (s ⊗ₜ[R] c))) =
        uCochainsBCMap R M n (s ⊗ₜ[R] cochainsCorestrictMap R (bToU R).hom
          ({ toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : M →ₗ[R] (resU R).obj M) n c) := by
    induction n with
    | zero => rfl
    | succ n ih => induction c using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
      | tmul x b =>
        simp only [cochainsBaseChangeEquiv, LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          TensorProduct.congr_tmul, LinearEquiv.refl_apply, cochainsCorestrictMap, TensorProduct.map_tmul,
          uCochainsBCMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [ih x]; congr 1; exact (congrArg (fun f ↦ f.hom ((1 : S) ⊗ₜ[R] b)) (baseChangeMap_bToU R (S := S))).symm
  refine baseChange_lhom_ext'' fun s c ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, uCochainsTInvBCMap, LinearMap.codRestrict_apply, Submodule.coe_subtype]
  let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule S (borelBaseChange S M) n
  let _ : TauCeti.Comodule S (S ⊗[R] OT R)
      (S ⊗[R] TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) := TauCeti.Comodule.baseChange S
  change tAvg S _ (cochainsCorestrictMap S (bToU S).hom ψU n _) = uCochainsBCMap R M n (s ⊗ₜ[R] tAvg R _ _)
  erw [hcore s c]
  let y := cochainsCorestrictMap R (bToU R).hom
    ({ toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } : M →ₗ[R] (resU R).obj M) n c
  dsimp only [tAvg]
  rw [TauCeti.Comodule.coactComponent_apply, TauCeti.Comodule.coactComponent_apply]
  change LinearMap.tensorComponent (torusIntegral S)
      (TauCeti.Comodule.coact (R := S) (C := OT S) (uCochainsBCMap R M n (s ⊗ₜ[R] y))) =
    uCochainsBCMap R M n (s ⊗ₜ[R] LinearMap.tensorComponent (torusIntegral R)
      (TauCeti.Comodule.coact (R := R) (C := OT R) y))
  rw [uCochainsBCMap_coact_T, TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul]
  generalize TauCeti.Comodule.coact (R := R) (C := OT R) y = cy
  induction cy using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | tmul y' t =>
    simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul,
      LinearMap.tensorComponent_tmul]
    change torusIntegral S ((otBaseChangeHom R S).hom ((1 : S) ⊗ₜ[R] t)) • uCochainsBCMap R M n (s ⊗ₜ[R] y') =
      uCochainsBCMap R M n (s ⊗ₜ[R] (torusIntegral R t • y'))
    rw [← torusIntegral_baseChange R, ← map_smul, IsScalarTower.algebraMap_smul S]
    congr 1
    exact (TensorProduct.tmul_smul _ _ _).symm

noncomputable def ouPosBC : (S ⊗[R] ouPos R) →ₗ[S] ouPos S :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s ↦ s • (Finsupp.lsum R fun k ↦ (Algebra.linearMap R S).smulRight (Finsupp.single k (1 : S)))
      map_add' := fun s₁ s₂ ↦ by ext x; simp [add_smul]
      map_smul' := fun r s ↦ by ext x; simp [Algebra.smul_def, mul_smul] }

lemma ouPosIncl_comm_bc (s : S) (f : ouPos R) :
    ouPosIncl S (ouPosBC R (s ⊗ₜ[R] f)) = (ouBaseChangeHom R S).hom (s ⊗ₜ[R] ouPosIncl R f) := by
  induction f using Finsupp.induction with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | single_add k r f _ _ ih =>
    simp only [TensorProduct.tmul_add, map_add, ih]
    congr 1
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, TensorProduct.tmul_smul,
      ← IsScalarTower.algebraMap_smul S r, map_smul, map_smul,
      map_smul (ouPosIncl R), TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul S r, map_smul]
    congr 1
    have h1 : ouPosBC R (s ⊗ₜ[R] Finsupp.single k (1 : R)) = s • Finsupp.single k (1 : S) := by
      dsimp only [ouPosBC]
      rw [TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
      simp [Finsupp.lsum_single]
    rw [h1, map_smul, show s ⊗ₜ[R] ouPosIncl R (Finsupp.single k (1 : R)) =
      s • ((1 : S) ⊗ₜ[R] ouPosIncl R (Finsupp.single k (1 : R))) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
    congr 1
    simp only [ouPosIncl, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
    exact (ouBaseChangeHom_one_tmul_ouBasis R (k + 1)).symm

noncomputable def normUCochainsBCMap (M : BMod R) :
    (n : ℕ) → (S ⊗[R] normUCochains R M n) →ₗ[S] normUCochains S (borelBaseChange S M) n
  | 0 => LinearMap.id
  | n + 1 => TensorProduct.map (normUCochainsBCMap M n) (ouPosBC R) ∘ₗ
      (TensorProduct.AlgebraTensorModule.distribBaseChange R S (normUCochains R M n) (ouPos R)).toLinearMap

lemma normUCochainsIncl_comm_bc (M : BMod R) (n : ℕ) :
    normUCochainsIncl S (borelBaseChange S M) n ∘ₗ normUCochainsBCMap R M n =
      uCochainsBCMap R M n ∘ₗ (normUCochainsIncl R M n).baseChange S :=
  baseChange_lhom_ext'' fun s x ↦ by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => induction x using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, LinearMap.comp_apply, LinearMap.baseChange_tmul, ha, hb]
      | tmul y f =>
        have hih := ih s y
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at hih
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, normUCochainsBCMap, LinearEquiv.coe_coe,
          TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul, normUCochainsIncl,
          uCochainsBCMap, cochainsBaseChangeEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
          LinearEquiv.refl_apply, cochainsCorestrictMap]
        rw [hih, ouPosIncl_comm_bc]; rfl

lemma normUCochainsIncl_map_coact' {R' : Type u} [CommRing R'] (M : BMod R') (n : ℕ) :
    letI := normUCochainsTComodule R' M n; letI := uCochainsTComodule R' M n
    TensorProduct.map (normUCochainsIncl R' M n) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R') (C := OT R') =
      TauCeti.Comodule.coact (R := R') (C := OT R') ∘ₗ normUCochainsIncl R' M n := by
  induction n with
  | zero =>
    let _ := normUCochainsTComodule R' M 0; let _ := uCochainsTComodule R' M 0
    refine LinearMap.ext fun m ↦ ?_
    change TensorProduct.map (LinearMap.id (R := R') (M := M)) (LinearMap.id (R := R') (M := OT R'))
        (TauCeti.Comodule.coact (R := R') (C := OT R') (M := (resT R').obj M) m) =
      TauCeti.Comodule.coact (R := R') (C := OT R') (M := (resT R').obj M) m
    simp only [TensorProduct.map_id]; rfl
  | succ n ih =>
    let _ := normUCochainsTComodule R' M n; let _ := uCochainsTComodule R' M n
    let _ := ouPosTComodule R'; let _ := ouConjComodule R'
    have hou : TensorProduct.map (ouPosIncl R') LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R') (C := OT R') (M := ouPos R') =
        TauCeti.Comodule.coact (R := R') (C := OT R') (M := OU R') ∘ₗ ouPosIncl R' :=
      Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring <| by
        change TensorProduct.map (ouPosIncl R') LinearMap.id (ouPosTCoact R' (Finsupp.single k 1)) =
          ouConjCoact R' (ouPosIncl R' (Finsupp.single k 1))
        simp [ouPosIncl, ouPosTCoact, ouConjCoact]
    exact TauCeti.Comodule.tensorCoact_natural ⟨normUCochainsIncl R' M n, ih⟩ ⟨ouPosIncl R', hou⟩

lemma normUCochainsBCMap_mapsTo_tFixed (M : BMod R) (n : ℕ) (z : S ⊗[R] normUCochainsTInv R M n) :
    letI := normUCochainsTComodule S (borelBaseChange S M) n; letI := normUCochainsTComodule R M n
    normUCochainsBCMap R M n (((TauCeti.Comodule.fixedSubcomodule R (OT R) _).toSubmodule.subtype.baseChange S) z) ∈
      (TauCeti.Comodule.fixedSubcomodule S (OT S) (normUCochains S (borelBaseChange S M) n)).toSubmodule := by
  let _ := normUCochainsTComodule S (borelBaseChange S M) n; let _ := uCochainsTComodule S (borelBaseChange S M) n
  let _ := normUCochainsTComodule R M n; let _ := uCochainsTComodule R M n
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  | tmul s x =>
    change normUCochainsBCMap R M n (s ⊗ₜ[R] x.1) ∈ TauCeti.Comodule.fixedSubcomodule S (OT S) _
    rw [TauCeti.Comodule.mem_fixedSubcomodule]
    let y := normUCochainsBCMap R M n (s ⊗ₜ[R] x.1)
    have hinc := LinearMap.congr_fun (normUCochainsIncl_map_coact' (borelBaseChange S M) n) y
    have hy' : normUCochainsIncl S (borelBaseChange S M) n y = uCochainsBCMap R M n (s ⊗ₜ[R] normUCochainsIncl R M n x.1) :=
      LinearMap.congr_fun (normUCochainsIncl_comm_bc R M n) (s ⊗ₜ[R] x.1)
    have hfix : TauCeti.Comodule.coact (R := S) (C := OT S) (normUCochainsIncl S (borelBaseChange S M) n y) =
        normUCochainsIncl S (borelBaseChange S M) n y ⊗ₜ[S] (1 : OT S) := by
      rw [hy']; exact TauCeti.Comodule.mem_fixedSubcomodule.mp
        (uCochainsBCMap_mapsTo_tFixed R M n (s ⊗ₜ[R] ⟨normUCochainsIncl R M n x.1, normUCochainsIncl_mapsTo_tFixed R M n x⟩))
    have heq : TensorProduct.map (normUCochainsIncl S (borelBaseChange S M) n) (LinearMap.id (R := S) (M := OT S))
          (TauCeti.Comodule.coact (R := S) (C := OT S) y) =
        TensorProduct.map (normUCochainsIncl S (borelBaseChange S M) n) (LinearMap.id (R := S) (M := OT S))
          (y ⊗ₜ[S] (1 : OT S)) := by
      simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply] using hinc.trans hfix
    have hcomp : TensorProduct.map (normUCochainsProj S (borelBaseChange S M) n) (LinearMap.id (R := S) (M := OT S)) ∘ₗ
        TensorProduct.map (normUCochainsIncl S (borelBaseChange S M) n) (LinearMap.id (R := S) (M := OT S)) = LinearMap.id := by
      rw [← TensorProduct.map_comp, normUCochainsProj_comp_incl, LinearMap.id_comp, TensorProduct.map_id]
    have hproj := congrArg (TensorProduct.map (normUCochainsProj S (borelBaseChange S M) n) (LinearMap.id (R := S) (M := OT S))) heq
    have hL : (TensorProduct.map (normUCochainsProj S (borelBaseChange S M) n) (LinearMap.id (R := S) (M := OT S)))
        ((TensorProduct.map (normUCochainsIncl S (borelBaseChange S M) n) (LinearMap.id (R := S) (M := OT S)))
          (TauCeti.Comodule.coact (R := S) (C := OT S) y)) = TauCeti.Comodule.coact (R := S) (C := OT S) y := by
      rw [← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    have hR : (TensorProduct.map (normUCochainsProj S (borelBaseChange S M) n) (LinearMap.id (R := S) (M := OT S)))
        ((TensorProduct.map (normUCochainsIncl S (borelBaseChange S M) n) (LinearMap.id (R := S) (M := OT S)))
          (y ⊗ₜ[S] (1 : OT S))) = y ⊗ₜ[S] (1 : OT S) := by
      rw [← LinearMap.comp_apply, hcomp, LinearMap.id_apply]
    exact hL.symm.trans (hproj.trans hR)

noncomputable def normUCochainsTInvBCMap (M : BMod R) (n : ℕ) :
    (S ⊗[R] normUCochainsTInv R M n) →ₗ[S] normUCochainsTInv S (borelBaseChange S M) n :=
  let _ := normUCochainsTComodule R M n; let _ := normUCochainsTComodule S (borelBaseChange S M) n
  LinearMap.codRestrict (TauCeti.Comodule.fixedSubcomodule S (OT S) _).toSubmodule
    (normUCochainsBCMap R M n ∘ₗ
      (TauCeti.Comodule.fixedSubcomodule R (OT R) _).toSubmodule.subtype.baseChange S)
    (normUCochainsBCMap_mapsTo_tFixed R M n)

lemma normUCochainsTInvBCMap_comm_d (M : BMod R) (n : ℕ) :
    ((normUCochainComplexTInv S (borelBaseChange S M)).d n (n + 1)).hom ∘ₗ normUCochainsTInvBCMap R M n =
      normUCochainsTInvBCMap R M (n + 1) ∘ₗ ((normUCochainComplexTInv R M).d n (n + 1)).hom.baseChange S :=
  baseChange_lhom_ext'' fun s x ↦ Subtype.ext <| by
    have h1 := LinearMap.congr_fun (normUCochainsIncl_comm_bc R M n) (s ⊗ₜ[R] x.1)
    have h2 := LinearMap.congr_fun (d_comp_uCochainsBCMap R M n) (s ⊗ₜ[R] normUCochainsIncl R M n x.1)
    have h3 := LinearMap.congr_fun (normUCochainsIncl_comm_bc R M (n + 1)) (s ⊗ₜ[R] normUD R M n x.1)
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at h1 h2 h3
    have hincl : normUCochainsIncl S (borelBaseChange S M) (n + 1)
        (normUD S (borelBaseChange S M) n (normUCochainsBCMap R M n (s ⊗ₜ[R] x.1))) =
        normUCochainsIncl S (borelBaseChange S M) (n + 1) (normUCochainsBCMap R M (n + 1) (s ⊗ₜ[R] normUD R M n x.1)) := by
      rw [← LinearMap.comp_apply, normUCochainsIncl_comp_normUD, LinearMap.comp_apply, h1, h2,
        ← LinearMap.comp_apply, ← normUCochainsIncl_comp_normUD, LinearMap.comp_apply, ← h3]
    have hpi : ∀ z, normUCochainsProj S (borelBaseChange S M) (n + 1)
        (normUCochainsIncl S (borelBaseChange S M) (n + 1) z) = z := fun z ↦ by
      rw [← LinearMap.comp_apply, normUCochainsProj_comp_incl, LinearMap.id_apply]
    have hp := (hpi _).symm.trans ((congrArg (normUCochainsProj S (borelBaseChange S M) (n + 1)) hincl).trans (hpi _))
    have hBC (k : ℕ) (s' : S) (y : normUCochainsTInv R M k) :
        (normUCochainsTInvBCMap R M k (s' ⊗ₜ[R] y)).1 = normUCochainsBCMap R M k (s' ⊗ₜ[R] y.1) := by
      let _ := normUCochainsTComodule R M k; let _ := normUCochainsTComodule S (borelBaseChange S M) k
      dsimp only [normUCochainsTInvBCMap]
      rw [LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype]
    have hLHS : (((normUCochainComplexTInv S (borelBaseChange S M)).d n (n + 1)).hom
          (normUCochainsTInvBCMap R M n (s ⊗ₜ[R] x))).1 =
        normUD S (borelBaseChange S M) n (normUCochainsBCMap R M n (s ⊗ₜ[R] x.1)) := by
      have h0 : (((normUCochainComplexTInv S (borelBaseChange S M)).d n (n + 1)).hom
          (normUCochainsTInvBCMap R M n (s ⊗ₜ[R] x))).1 =
          normUD S (borelBaseChange S M) n (normUCochainsTInvBCMap R M n (s ⊗ₜ[R] x)).1 := by
        simp only [normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]; rfl
      rw [h0, hBC]
    have hRHS : (normUCochainsTInvBCMap R M (n + 1)
          (((normUCochainComplexTInv R M).d n (n + 1)).hom.baseChange S (s ⊗ₜ[R] x))).1 =
        normUCochainsBCMap R M (n + 1) (s ⊗ₜ[R] normUD R M n x.1) := by
      let x' : (normUCochainComplexTInv R M).X n := x
      have h0 : ((normUCochainComplexTInv R M).d n (n + 1)).hom.baseChange S (s ⊗ₜ[R] x') =
          s ⊗ₜ[R] ((normUCochainComplexTInv R M).d n (n + 1)).hom x' :=
        LinearMap.baseChange_tmul ((normUCochainComplexTInv R M).d n (n + 1)).hom s x'
      let y' : normUCochainsTInv R M (n + 1) := ((normUCochainComplexTInv R M).d n (n + 1)).hom x'
      change (normUCochainsTInvBCMap R M (n + 1)
          (((normUCochainComplexTInv R M).d n (n + 1)).hom.baseChange S (s ⊗ₜ[R] x'))).1 = _
      rw [h0]
      change (normUCochainsTInvBCMap R M (n + 1) (s ⊗ₜ[R] y')).1 = _
      rw [hBC]
      simp only [y', x', normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_ofHom]; rfl
    exact hLHS.trans (hp.trans hRHS.symm)

lemma normUCochainsBCMap_repeatY (M : BMod R) (n : ℕ) (s : S) (m : M) :
    normUCochainsBCMap R M n (s ⊗ₜ[R] normUCochainsRepeatY R M n m) =
      normUCochainsRepeatY S (borelBaseChange S M) n (s ⊗ₜ[R] m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [normUCochainsRepeatY, LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      normUCochainsBCMap, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      TensorProduct.map_tmul, ih]
    congr 1; dsimp only [ouPosBC]; rw [TensorProduct.AlgebraTensorModule.lift_apply, TensorProduct.lift.tmul]
    simp [Finsupp.lsum_single]

lemma borelCohomologyBaseChangeMap_comp_iso (M : BMod R) (j : ℕ) :
    borelCohomologyBaseChangeMap S M j ∘ₗ (borelCohomologyIsoNormU R M j).inv.hom.baseChange S =
      (borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom ∘ₗ
        homologyBaseChangeOfCochains S (normUCochainsTInvBCMap R M) (normUCochainsTInvBCMap_comm_d R M) j := by
  have := borelToUCochainsTInv_isQuasiIso R M j; have := normUToUCochainsTInv_isQuasiIso R M j
  have := borelToUCochainsTInv_isQuasiIso S (borelBaseChange S M) j
  have := normUToUCochainsTInv_isQuasiIso S (borelBaseChange S M) j
  let bR := HomologicalComplex.homologyMap (borelToUCochainComplexMap R M) j
  let nR := HomologicalComplex.homologyMap (normUToUCochainComplexMap R M) j
  let bS := HomologicalComplex.homologyMap (borelToUCochainComplexMap S (borelBaseChange S M)) j
  let nS := HomologicalComplex.homologyMap (normUToUCochainComplexMap S (borelBaseChange S M)) j
  have hbR : bR.hom ∘ₗ (borelCohomologyIsoNormU R M j).inv.hom = nR.hom := by
    rw [← ModuleCat.hom_comp]; congr 1; simp [borelCohomologyIsoNormU, bR, nR]
  have hbS : bS.hom ∘ₗ (borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom = nS.hom := by
    rw [← ModuleCat.hom_comp]; congr 1; simp [borelCohomologyIsoNormU, bS, nS]
  let _ : TauCeti.Comodule S (S ⊗[R] OB R) (S ⊗[R] M) := TauCeti.Comodule.baseChange S
  let ψB : (S ⊗[R] M) →ₗ[S] borelBaseChange S M := { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let φB : ∀ n, (S ⊗[R] (TauCeti.Comodule.Cohomology.cochainComplex R (OB R) M).X n) →ₗ[S]
      (TauCeti.Comodule.Cohomology.cochainComplex S (OB S) (borelBaseChange S M)).X n :=
    fun n ↦ cochainsCorestrictMap S (obBaseChangeIso (R := R) S).hom.hom ψB n ∘ₗ (cochainsBaseChangeEquiv S (OB R) M n).toLinearMap
  have hφB : ∀ n, ((TauCeti.Comodule.Cohomology.cochainComplex S (OB S) (borelBaseChange S M)).d n (n + 1)).hom ∘ₗ φB n =
      φB (n + 1) ∘ₗ ((TauCeti.Comodule.Cohomology.cochainComplex R (OB R) M).d n (n + 1)).hom.baseChange S := fun n ↦ by
    dsimp only [φB]
    rw [TauCeti.Comodule.Cohomology.cochainComplex_d_succ, TauCeti.Comodule.Cohomology.cochainComplex_d_succ]
    change TauCeti.Comodule.Cohomology.d S (OB S) (borelBaseChange S M) n ∘ₗ
        (cochainsCorestrictMap S (obBaseChangeIso (R := R) S).hom.hom ψB n ∘ₗ
          (cochainsBaseChangeEquiv S (OB R) M n).toLinearMap) =
      (cochainsCorestrictMap S (obBaseChangeIso (R := R) S).hom.hom ψB (n + 1) ∘ₗ
          (cochainsBaseChangeEquiv S (OB R) M (n + 1)).toLinearMap) ∘ₗ
        (TauCeti.Comodule.Cohomology.d R (OB R) M n).baseChange S
    rw [← LinearMap.comp_assoc, d_comp_cochainsCorestrictMap S (obBaseChangeIso (R := R) S).hom.hom ψB (fun _ ↦ rfl),
      LinearMap.comp_assoc, d_comp_cochainsBaseChangeEquiv, ← LinearMap.comp_assoc]
  have hA := homologyBaseChange_nat' R (borelToUCochainComplexMap R M) (borelToUCochainComplexMap S (borelBaseChange S M))
    φB (uCochainsTInvBCMap R (S := S) M) hφB (uCochainsTInvBCMap_comm_d R (S := S) M) (borelToUCochainsTInv_comm_bc R M) j
  have hB := homologyBaseChange_nat' R (normUToUCochainComplexMap R M) (normUToUCochainComplexMap S (borelBaseChange S M))
    (normUCochainsTInvBCMap R M) (uCochainsTInvBCMap R (S := S) M) (normUCochainsTInvBCMap_comm_d R M)
    (uCochainsTInvBCMap_comm_d R (S := S) M) (fun n ↦ baseChange_lhom_ext'' fun s x ↦ Subtype.ext <| by
      change normUCochainsIncl S (borelBaseChange S M) n (normUCochainsBCMap R M n (s ⊗ₜ[R] x.1)) =
        uCochainsBCMap R M n (s ⊗ₜ[R] normUCochainsIncl R M n x.1)
      simpa only [LinearMap.comp_apply, LinearMap.baseChange_tmul] using
        LinearMap.congr_fun (normUCochainsIncl_comm_bc R M n) (s ⊗ₜ[R] x.1)) j
  have hA' : bS.hom ∘ₗ borelCohomologyBaseChangeMap S M j =
      homologyBaseChangeOfCochains S (uCochainsTInvBCMap R (S := S) M) (uCochainsTInvBCMap_comm_d R (S := S) M) j ∘ₗ
        bR.hom.baseChange S := by
    change homologyBaseChangeOfCochains S (uCochainsTInvBCMap R (S := S) M) (uCochainsTInvBCMap_comm_d R (S := S) M) j ∘ₗ
        bR.hom.baseChange S = bS.hom ∘ₗ borelCohomologyBaseChangeMap S M j at hA
    exact hA.symm
  have hL : bS.hom ∘ₗ borelCohomologyBaseChangeMap S M j ∘ₗ (borelCohomologyIsoNormU R M j).inv.hom.baseChange S =
      bS.hom ∘ₗ (borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom ∘ₗ
        homologyBaseChangeOfCochains S (normUCochainsTInvBCMap R M) (normUCochainsTInvBCMap_comm_d R M) j := by
    rw [← LinearMap.comp_assoc, hA', LinearMap.comp_assoc, ← LinearMap.baseChange_comp, hbR,
      ← LinearMap.comp_assoc (g := (borelCohomologyIsoNormU S (borelBaseChange S M) j).inv.hom), hbS]
    exact hB
  ext z; exact (ModuleCat.mono_iff_injective bS).mp inferInstance (LinearMap.congr_fun hL z)

end Helpers

end BorelFiniteGenHelper

end RationalGL2
