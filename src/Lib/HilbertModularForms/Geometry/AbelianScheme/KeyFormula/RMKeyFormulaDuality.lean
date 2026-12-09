module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaFiber
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHcovAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaInstDefs
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.TopDualityFiber
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaBase
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHfree
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHfreeAux
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHfreeCohAux
import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
import Mathlib.Tactic.Lemma

/-!
# Real-Multiplication Key Formula `FieldFiberDualityInput`

Establishes `FieldFiberDualityInput` for the RM family
`(rmAbelianSchemeOver X f, rmThetaSheafOver X f, rmThetaSections X f)` over
`U_K = augMinCompactOpenGenFiber X C_aug` using `KeyFormulaField.TopDualityFiber`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  New
open scoped MonObj nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section RM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}

private lemma pullback_inv_left_fst {S S' : Scheme.{0}} (A : AbelianScheme S) (f : S' ⟶ S) :
    ι[(A.baseChange f).toOver].left ≫ pullback.fst A.toOver.hom f =
      pullback.fst A.toOver.hom f ≫ ι[A.toOver].left := by
  let _ : GrpObj A.toOver := A.grpObj
  let G : Grp (Over S) := Grp.mk A.toOver
  let T : Over S' := (A.baseChange f).toOver
  have h := TauCeti.GroupScheme.pullback_mapGrp_inv_left_fst f G T (𝟙 T)
  have hL : ((𝟙 T)⁻¹ : T ⟶ ((Over.pullback f).mapGrp.obj G).X).left = ι[T].left := by
    change (𝟙 T ≫ ι[T]).left = ι[T].left
    rw [Category.id_comp]
  have hR : (𝟙 T : T ⟶ ((Over.pullback f).mapGrp.obj G).X).left = 𝟙 T.left := rfl
  rw [hL, hR] at h
  exact h.trans (Category.id_comp _)

omit [IsDomain O] in
private lemma rm_theta_fiber_ample
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    (K : Type) [Field K] (x_pt : Spec (.of K) ⟶ augMinCompactOpenGenFiber X C_aug) :
    let f := rmGenFiberToAbelian X C_aug hA3
    let A' := rmAbelianSchemeOver X f
    let M' := rmThetaSheafOver X f
    (LineBundleClass.mk
      ((InvertibleSheaf.pullback (pullback.fst A'.toOver.hom x_pt)).obj M')).IsAmple := by
  intro f A' M'
  obtain ⟨V, _, _, _, j, _, _, ⟨eM⟩⟩ := rm_relProjEmbedding_over X f K x_pt
  let I_j : InvertibleSheaf (A'.baseChange x_pt).toScheme :=
    (InvertibleSheaf.pullback j).obj
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K V) 1, inferInstance⟩
  have hcls : LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst A'.toOver.hom x_pt)).obj M') =
      LineBundleClass.mk I_j :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨eM⟩
  rw [hcls]
  exact isAmple_pullback_twistingSheaf_of_closedImmersion K V j

omit [IsDomain O] in
private lemma rm_theta_fiber_sym
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    (K : Type) [Field K] (x_pt : Spec (.of K) ⟶ augMinCompactOpenGenFiber X C_aug) :
    let f := rmGenFiberToAbelian X C_aug hA3
    let A' := rmAbelianSchemeOver X f
    let M' := rmThetaSheafOver X f
    LineBundleClass.pullback ι[(A'.baseChange x_pt).toOver].left (LineBundleClass.mk
        ((InvertibleSheaf.pullback (pullback.fst A'.toOver.hom x_pt)).obj M')) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst A'.toOver.hom x_pt)).obj M') := by
  intro f A' M'
  let p_x : (A'.baseChange x_pt).toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom x_pt
  let p_f : A'.toScheme ⟶ (rmAbelianScheme X).toScheme :=
    pullback.fst (rmAbelianScheme X).toOver.hom f
  have hcls : LineBundleClass.mk ((InvertibleSheaf.pullback p_x).obj M') =
      LineBundleClass.pullback (p_x ≫ p_f) (lineBundleToClass X.N_U) := by
    have hM' : LineBundleClass.mk M' = LineBundleClass.pullback p_f (lineBundleToClass X.N_U) :=
      (LineBundleClass.pullback_mk p_f (rmThetaInvertibleSheaf X)).symm
    rw [← LineBundleClass.pullback_mk p_x M', hM', LineBundleClass.pullback_comp]
  have hcomm : ι[(A'.baseChange x_pt).toOver].left ≫ (p_x ≫ p_f) =
      (p_x ≫ p_f) ≫ (AddGrpObj.neg (X := X.A_U)).left := by
    have h1 : ι[(A'.baseChange x_pt).toOver].left ≫ p_x = p_x ≫ ι[A'.toOver].left :=
      pullback_inv_left_fst A' x_pt
    have h2 : ι[A'.toOver].left ≫ p_f = p_f ≫ ι[(rmAbelianScheme X).toOver].left :=
      pullback_inv_left_fst (rmAbelianScheme X) f
    have h1' := congrArg (· ≫ p_f) h1
    have h2' := congrArg (p_x ≫ ·) h2
    exact (Category.assoc _ _ _).symm.trans (h1'.trans ((Category.assoc _ _ _).trans
      (h2'.trans (Category.assoc _ _ _).symm)))
  have hL : LineBundleClass.pullback ι[(A'.baseChange x_pt).toOver].left
        (LineBundleClass.mk ((InvertibleSheaf.pullback p_x).obj M')) =
      LineBundleClass.mk ((InvertibleSheaf.pullback p_x).obj M') := by
    rw [hcls, LineBundleClass.pullback_comp, hcomm]
    exact (LineBundleClass.pullback_comp (p_x ≫ p_f) (AddGrpObj.neg (X := X.A_U)).left
      (lineBundleToClass X.N_U)).symm.trans
      (congrArg (LineBundleClass.pullback (p_x ≫ p_f)) (rm_lineBundleClass_neg X))
  exact hL

/-- Discharges `FieldFiberDualityInput` for the RM family on `U_K = augMinCompactOpenGenFiber`. -/
theorem rm_fieldFiberDualityInput
    (hg : 2 ≤ Module.finrank ℚ F)
    (hιO : Function.Injective ιO)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    [SmoothOfRelativeDimension (Module.finrank ℚ F)
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3)).toOver.hom] :
    FieldFiberDualityInput
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3))
      (Module.finrank ℚ F)
      (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3))
      (rmThetaSections X (rmGenFiberToAbelian X C_aug hA3)) := by
  let _ := hg
  let f := rmGenFiberToAbelian X C_aug hA3
  let A' := rmAbelianSchemeOver X f
  let M' := rmThetaSheafOver X f
  let s := rmThetaSections X f
  have : IsLocallyNoetherian (augMinCompactOpenGenFiber X C_aug) :=
    isLocallyNoetherian_augMinCompactOpenGenFiber X C_aug hA3
  have : IsIntegral (augMinCompactOpenGenFiber X C_aug) :=
    isIntegral_augMinCompactOpenGenFiber hιO X C_aug
  have : IsNormalScheme (augMinCompactOpenGenFiber X C_aug) :=
    isNormalScheme_augMinCompactOpenGenFiber X C_aug
  have h2 := isUnit_two_augMinCompactOpenGenFiber X C_aug
  have hpar := rm_parallelogramLaw_over X f
  have hproj := rm_relProjEmbedding_over X f
  refine ⟨?_, ?_, ?_⟩
  · intro K _ x_pt q hq
    exact KeyFormulaField.subsingleton_cohomology_dual_ne_fiber A' (Module.finrank ℚ F) M' K x_pt
      (rm_theta_fiber_ample X C_aug hA3 K x_pt) (rm_theta_fiber_sym X C_aug hA3 K x_pt) q hq
  · intro K _ x_pt
    exact KeyFormulaField.finrank_cohomology_unit_top_fiber A' (Module.finrank ℚ F) K x_pt
  · intro K _ x_pt
    let p_x : (A'.baseChange x_pt).toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom x_pt
    let M_K := (InvertibleSheaf.pullback p_x).obj M'
    let _ : (A'.baseChange x_pt).toScheme.Over (Spec (.of K)) := ⟨(A'.baseChange x_pt).toOver.hom⟩
    let eM : (Scheme.Modules.pullback p_x).obj M'.obj ≅ M_K.obj :=
      eqToIso (InvertibleSheaf.pullback_obj_obj p_x M').symm
    let eCoh := Scheme.Modules.cohomologyBaseLinearEquivOfIso K eM 0
    have hdim_pb : Module.finrank K
        (Scheme.Modules.Cohomology ((Scheme.Modules.pullback p_x).obj M'.obj) 0) =
        rmThetaSectionCount P he hn r := by
      obtain ⟨eFree⟩ := rm_hfree hT X C_aug hA3 hιO h2 hpar hproj
      have hrk : (FiniteLocallyFreeSheaf.free (augMinCompactOpenGenFiber X C_aug)
            (Fin (rmThetaSectionCount P he hn r))).rank (x_pt (IsLocalRing.closedPoint K)) =
          (pushforwardTensorPow h2 A' M' hpar hproj Nat.one_pos).rank
            (x_pt (IsLocalRing.closedPoint K)) :=
        congrArg (fun rk : LocallyConstant (augMinCompactOpenGenFiber X C_aug) ℕ ↦
            rk (x_pt (IsLocalRing.closedPoint K)))
          (FiniteLocallyFreeSheaf.rank_eq_of_iso
            ((Scheme.Modules.isFiniteLocallyFree (augMinCompactOpenGenFiber X C_aug)).ι.mapIso
              eFree))
      rw [FiniteLocallyFreeSheaf.rank_free_apply, Nat.card_eq_fintype_card, Fintype.card_fin,
        rank_pushforwardTensorPow_of_field h2 A' M' hpar hproj Nat.one_pos K x_pt] at hrk
      let eUnit1 := Scheme.Modules.cohomologyBaseLinearEquivOfIso K
        ((Scheme.Modules.pullback p_x).mapIso (ρ_ M'.obj)) 0
      exact eUnit1.symm.finrank_eq.trans hrk.symm
    have hdim : Module.finrank K (Scheme.Modules.Cohomology M_K.obj 0) =
        rmThetaSectionCount P he hn r :=
      eCoh.symm.finrank_eq.trans hdim_pb
    have hlin : LinearIndependent K fun j : Fin (rmThetaSectionCount P he hn r) ↦
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme
          M_K.obj).symm (KeyFormulaField.fieldPullbackSectionTuple p_x M' s j) := by
      obtain ⟨Φ, hΦ⟩ := rm_fiber_cohomology_equiv X C_aug hA3 x_pt
      have hli := rm_fiber_theta_coord_linearIndependent hT X (x_pt ≫ f)
      have hsec_eq (j : Fin (rmThetaSectionCount P he hn r)) :
          eCoh.symm ((Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme
            M_K.obj).symm (KeyFormulaField.fieldPullbackSectionTuple p_x M' s j)) =
            (Scheme.Modules.cohomologyZeroEquiv _).symm (p_x.pullbackSections M'.obj ⊤ (s j)) := by
        rw [LinearEquiv.symm_apply_eq]
        apply (Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme
          M_K.obj).injective
        rw [LinearEquiv.apply_symm_apply]
        dsimp only [eCoh]
        rw [Scheme.Modules.cohomologyBaseLinearEquivOfIso_apply,
          Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality,
          Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply]
        erw [Equiv.apply_symm_apply]
        rfl
      have hli_eq : LinearIndependent K fun j : Fin (rmThetaSectionCount P he hn r) ↦
          Φ (eCoh.symm ((Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme
            M_K.obj).symm (KeyFormulaField.fieldPullbackSectionTuple p_x M' s j))) := by
        rw [linearIndependent_iff'] at hli ⊢
        intro t g hg j hj
        exact hli t g ((Finset.sum_congr rfl fun k _ ↦
          congrArg (g k • ·) ((congrArg Φ (hsec_eq k)).trans (hΦ k)).symm).trans hg) j hj
      exact LinearIndependent.of_comp (Φ.toLinearMap.comp eCoh.symm.toLinearMap) hli_eq
    exact KeyFormulaField.bijective_cohomology_dualEval_top_fiber_of_linearIndependent
      A' (Module.finrank ℚ F) M' s K x_pt hdim hlin

end RM

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
