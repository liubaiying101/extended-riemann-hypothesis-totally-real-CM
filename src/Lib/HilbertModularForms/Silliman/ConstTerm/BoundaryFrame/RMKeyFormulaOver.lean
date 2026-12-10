module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AbstractKeyFormula
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldFiberDualityInput
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHcov
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHcovAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaRigid
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.TopDualityFiber
public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent
public import Lib.HilbertModularForms.Geometry.Engine.OpenImmersionAmple
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.RMKeyFormulaOverCoh
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.RMKeyFormulaOverKerPol
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHfreeAux
import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
import Lib.HilbertModularForms.Geometry.Engine.RMOddPolTwoTorsionIso
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.RMKeyFormulaOverKerPrime
import Mathlib.Tactic.Lemma

/-!
# Integral RM Key Formula Over Arbitrary Normal Integral Base `S' ⟶ X.U_ab`

Discharges `FieldFiberDualityInput` and invokes `abstractKeyFormula` / `abstractKeyFormula_prime` on
`(rmAbelianSchemeOver X f, rmThetaSheafOver X f)` for ANY locally Noetherian normal integral scheme
`S'` with morphism `f : S' ⟶ X.U_ab.toScheme`:
1. `rm_keyFormula_over`: backward-compatible `IsUnit (2 : Γ(S', ⊤))` version.
2. `rm_keyFormula_over_prime`: auxiliary-prime `ℓ` version (valid at `p = 2`) taking
   `hℓ : Nat.Prime ℓ`, `hℓu : IsUnit (ℓ : Γ(S', ⊤))`,
   `hℓcop : Nat.Coprime (Nat.card (RMLevelIndex P e (r * r * n))) ℓ`, and `h2_ne : (2 : Γ(S', ⊤)) ≠ 0`.
3. `rm_keyFormula_over_of_primeUnit_forall`: all-primes corollary automatically picking an auxiliary
   prime `ℓ > max p (Nat.card (RMLevelIndex P e (r * r * n)))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
  New
open scoped MonObj nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section KeyFormulaOver

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

private lemma pullback_inv_left_fst_over {S S' : Scheme.{0}} (A : AbelianScheme S) (f : S' ⟶ S) :
    ι[(A.baseChange f).toOver].left ≫ pullback.fst A.toOver.hom f =
      pullback.fst A.toOver.hom f ≫ ι[A.toOver].left := by
  let _ : GrpObj A.toOver := A.grpObj
  let G : Grp (Over S) := Grp.mk A.toOver
  let T : Over S' := (A.baseChange f).toOver
  have h := TauCeti.GroupScheme.pullback_mapGrp_inv_left_fst f G T (𝟙 T)
  have hL : ((𝟙 T)⁻¹ : T ⟶ ((Over.pullback f).mapGrp.obj G).X).left = ι[T].left := by
    change (𝟙 T ≫ ι[T]).left = ι[T].left; rw [Category.id_comp]
  have hR : (𝟙 T : T ⟶ ((Over.pullback f).mapGrp.obj G).X).left = 𝟙 T.left := rfl
  rw [hL, hR] at h
  exact h.trans (Category.id_comp _)

omit [Fintype (RMLevelIndex P e (r * r * n))] in
private lemma rm_theta_fiber_ample_over (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (f : S' ⟶ X.U_ab.toScheme) (K : Type) [Field K]
    (x_pt : Spec (.of K) ⟶ S') :
    let A' := rmAbelianSchemeOver X f
    let M' := rmThetaSheafOver X f
    (LineBundleClass.mk
      ((InvertibleSheaf.pullback (pullback.fst A'.toOver.hom x_pt)).obj M')).IsAmple := by
  intro A' M'
  obtain ⟨V, _, _, _, j, _, _, ⟨eM⟩⟩ := rm_relProjEmbedding_over X f K x_pt
  let I_j : InvertibleSheaf (A'.baseChange x_pt).toScheme :=
    (InvertibleSheaf.pullback j).obj
      ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K V) 1, inferInstance⟩
  have hcls : LineBundleClass.mk
      ((InvertibleSheaf.pullback (pullback.fst A'.toOver.hom x_pt)).obj M') =
      LineBundleClass.mk I_j := LineBundleClass.mk_eq_mk_iff.mpr ⟨eM⟩
  rw [hcls]
  exact isAmple_pullback_twistingSheaf_of_closedImmersion K V j

omit [Fintype (RMLevelIndex P e (r * r * n))] in
private lemma rm_theta_fiber_sym_over (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (f : S' ⟶ X.U_ab.toScheme) (K : Type) [Field K]
    (x_pt : Spec (.of K) ⟶ S') :
    let A' := rmAbelianSchemeOver X f
    let M' := rmThetaSheafOver X f
    LineBundleClass.pullback ι[(A'.baseChange x_pt).toOver].left (LineBundleClass.mk
        ((InvertibleSheaf.pullback (pullback.fst A'.toOver.hom x_pt)).obj M')) =
      LineBundleClass.mk ((InvertibleSheaf.pullback (pullback.fst A'.toOver.hom x_pt)).obj M') := by
  intro A' M'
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
      pullback_inv_left_fst_over A' x_pt
    have h2 : ι[A'.toOver].left ≫ p_f = p_f ≫ (AddGrpObj.neg (X := X.A_U)).left :=
      pullback_inv_left_fst_over (rmAbelianScheme X) f
    rw [← Category.assoc, h1, Category.assoc, h2]
    exact (Category.assoc p_x p_f _).symm
  change LineBundleClass.pullback ι[(A'.baseChange x_pt).toOver].left
      (LineBundleClass.mk ((InvertibleSheaf.pullback p_x).obj M')) =
    LineBundleClass.mk ((InvertibleSheaf.pullback p_x).obj M')
  rw [hcls, LineBundleClass.pullback_comp, hcomm]
  exact (LineBundleClass.pullback_comp (p_x ≫ p_f) (AddGrpObj.neg (X := X.A_U)).left
    (lineBundleToClass X.N_U)).symm.trans
    (congrArg (LineBundleClass.pullback (p_x ≫ p_f)) (rm_lineBundleClass_neg X))

/-- Generalized `FieldFiberDualityInput` for `(rmAbelianSchemeOver X f, rmThetaSheafOver X f)` over
any locally Noetherian integral scheme `S'` (arbitrary characteristic; no `IsUnit 2` hypothesis). -/
theorem rm_fieldFiberDualityInput_over_anyChar [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    [IsLocallyNoetherian S'] [IsIntegral S'] (f : S' ⟶ X.U_ab.toScheme)
    [SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom] :
    FieldFiberDualityInput (rmAbelianSchemeOver X f) (Module.finrank ℚ F)
      (rmThetaSheafOver X f) (rmThetaSections X f) := by
  let A' := rmAbelianSchemeOver X f
  let M' := rmThetaSheafOver X f
  let s := rmThetaSections X f
  have hpar := rm_parallelogramLaw_over X f
  have hproj := rm_relProjEmbedding_over X f
  refine ⟨?_, ?_, ?_⟩
  · intro K _ x_pt q hq
    exact Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.subsingleton_cohomology_dual_ne_fiber
      A' (Module.finrank ℚ F) M' K x_pt (rm_theta_fiber_ample_over X f K x_pt)
      (rm_theta_fiber_sym_over X f K x_pt) q hq
  · intro K _ x_pt
    exact Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.finrank_cohomology_unit_top_fiber
      A' (Module.finrank ℚ F) K x_pt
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
      obtain ⟨eFree⟩ := rm_hfree_over_anyChar hT X f hpar hproj
      have hrk : (FiniteLocallyFreeSheaf.free S' (Fin (rmThetaSectionCount P he hn r))).rank
            (x_pt (IsLocalRing.closedPoint K)) =
          (pushforwardTensorPow_anyChar A' M' hpar hproj Nat.one_pos).rank
            (x_pt (IsLocalRing.closedPoint K)) :=
        congrArg (fun rk : LocallyConstant S' ℕ ↦ rk (x_pt (IsLocalRing.closedPoint K)))
          (FiniteLocallyFreeSheaf.rank_eq_of_iso
            ((Scheme.Modules.isFiniteLocallyFree S').ι.mapIso eFree))
      rw [FiniteLocallyFreeSheaf.rank_free_apply, Nat.card_eq_fintype_card, Fintype.card_fin,
        rank_pushforwardTensorPow_of_field_anyChar A' M' hpar hproj Nat.one_pos K x_pt] at hrk
      let eUnit1 := Scheme.Modules.cohomologyBaseLinearEquivOfIso K
        ((Scheme.Modules.pullback p_x).mapIso (ρ_ M'.obj)) 0
      exact eUnit1.symm.finrank_eq.trans hrk.symm
    have hdim : Module.finrank K (Scheme.Modules.Cohomology M_K.obj 0) =
        rmThetaSectionCount P he hn r := eCoh.symm.finrank_eq.trans hdim_pb
    have hlin : LinearIndependent K fun j : Fin (rmThetaSectionCount P he hn r) ↦
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme
          M_K.obj).symm
          (Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.fieldPullbackSectionTuple
            p_x M' s j) := by
      obtain ⟨Φ, hΦ⟩ := rm_fiber_cohomology_equiv_over X f x_pt
      have hli := rm_fiber_theta_coord_linearIndependent hT X (x_pt ≫ f)
      have hsec_eq (j : Fin (rmThetaSectionCount P he hn r)) :
          eCoh.symm ((Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme
            M_K.obj).symm
              (Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.fieldPullbackSectionTuple
                p_x M' s j)) =
            (Scheme.Modules.cohomologyZeroEquiv _).symm (p_x.pullbackSections M'.obj ⊤ (s j)) := by
        rw [LinearEquiv.symm_apply_eq]
        apply (Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme
          M_K.obj).injective
        rw [LinearEquiv.apply_symm_apply]
        dsimp only [eCoh]
        rw [Scheme.Modules.cohomologyBaseLinearEquivOfIso_apply,
          Scheme.Modules.cohomologyZeroBaseLinearEquiv_naturality,
          Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply]
        erw [Equiv.apply_symm_apply]; rfl
      have hli_eq : LinearIndependent K fun j : Fin (rmThetaSectionCount P he hn r) ↦
          Φ (eCoh.symm ((Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme
            M_K.obj).symm
              (Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.fieldPullbackSectionTuple
                p_x M' s j))) := by
        rw [linearIndependent_iff'] at hli ⊢
        intro t g hg j hj
        exact hli t g ((Finset.sum_congr rfl fun k _ ↦
          congrArg (g k • ·) ((congrArg Φ (hsec_eq k)).trans (hΦ k)).symm).trans hg) j hj
      exact LinearIndependent.of_comp (Φ.toLinearMap.comp eCoh.symm.toLinearMap) hli_eq
    exact Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.bijective_cohomology_dualEval_top_fiber_of_linearIndependent
      A' (Module.finrank ℚ F) M' s K x_pt hdim hlin

/-- Generalized `FieldFiberDualityInput` (backward-compatible wrapper with `h2`). -/
theorem rm_fieldFiberDualityInput_over [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    [IsLocallyNoetherian S'] [IsIntegral S'] (f : S' ⟶ X.U_ab.toScheme)
    (_h2 : IsUnit (2 : Γ(S', ⊤)))
    [SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom] :
    FieldFiberDualityInput (rmAbelianSchemeOver X f) (Module.finrank ℚ F)
      (rmThetaSheafOver X f) (rmThetaSections X f) :=
  rm_fieldFiberDualityInput_over_anyChar hT X f

/-- **Integral RM Hodge–Theta Key Formula over ANY normal integral locally Noetherian scheme `S'`
with `2 ∈ Γ(S', ⊤)ˣ` and `f : S' ⟶ X.U_ab.toScheme`:** yields `expM > 0` with
`ω_{A'}^{⊗ expM} ≅ L₀|_{S'}^{⊗ (2 * expM)}` integrally on `S'`. -/
theorem rm_keyFormula_over [IsNoetherianRing O] (hg : 2 ≤ Module.finrank ℚ F)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    [IsLocallyNoetherian S'] [IsIntegral S'] [IsNormalScheme S']
    (f : S' ⟶ X.U_ab.toScheme) (h2 : IsUnit (2 : Γ(S', ⊤))) :
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (rmAbelianScheme X).toOver.hom f) X.relDim
    ∃ expM : ℕ, 0 < expM ∧
      Nonempty ((TauCeti.tensorPow (globalHodgeLine S' (rmAbelianSchemeOver X f)
          (Module.finrank ℚ F)) expM).obj ≅
        (TauCeti.tensorPow ((InvertibleSheaf.pullback
          (f ≫ X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne _)) (2 * expM)).obj) := by
  have hrel : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
    X.relDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (rmAbelianScheme X).toOver.hom f) hrel
  have hpar := rm_parallelogramLaw_over X f
  have hproj := rm_relProjEmbedding_over X f
  obtain ⟨N, hN, hiso⟩ := abstractKeyFormula h2 (rmAbelianSchemeOver X f) (rmThetaSheafOver X f)
    hpar hproj (by omega) (rm_hd hg P he hn hr hr1) (rmThetaSections X f)
    (rm_hcov hT X f) (rm_hfree_over hT X f h2 hpar hproj) (rm_hker_over hT X f)
    (rm_fieldFiberDualityInput_over hT X f h2) (rm_hpol_over hT X f)
  refine ⟨N, hN, ?_⟩
  apply LineBundleClass.mk_eq_mk_iff.mp
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
    ← rm_rigidificationLine_over X f, ← LineBundleClass.mk_tensorPow,
    ← LineBundleClass.mk_tensorPow]
  exact LineBundleClass.mk_eq_mk_iff.mpr hiso

/-- **Integral RM Hodge–Theta Key Formula (auxiliary prime `ℓ`, valid at `p = 2`):**
over ANY normal integral locally Noetherian scheme `S'` with `(2 : Γ(S', ⊤)) ≠ 0`, an invertible
auxiliary prime `ℓ` coprime to `Nat.card (RMLevelIndex P e (r * r * n))`, and
`f : S' ⟶ X.U_ab.toScheme`, yields `expM > 0` with `ω_{A'}^{⊗ expM} ≅ L₀|_{S'}^{⊗ (2 * expM)}`. -/
theorem rm_keyFormula_over_prime [IsNoetherianRing O] (hg : 2 ≤ Module.finrank ℚ F)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    [IsLocallyNoetherian S'] [IsIntegral S'] [IsNormalScheme S']
    (f : S' ⟶ X.U_ab.toScheme)
    (ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S', ⊤)))
    (hℓcop : Nat.Coprime (Nat.card (RMLevelIndex P e (r * r * n))) ℓ)
    (h2_ne : (2 : Γ(S', ⊤)) ≠ 0) :
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (rmAbelianScheme X).toOver.hom f) X.relDim
    ∃ expM : ℕ, 0 < expM ∧
      Nonempty ((TauCeti.tensorPow (globalHodgeLine S' (rmAbelianSchemeOver X f)
          (Module.finrank ℚ F)) expM).obj ≅
        (TauCeti.tensorPow ((InvertibleSheaf.pullback
          (f ≫ X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne _)) (2 * expM)).obj) := by
  have hrel : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
    X.relDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (rmAbelianScheme X).toOver.hom f) hrel
  have hpar := rm_parallelogramLaw_over X f
  have hproj := rm_relProjEmbedding_over X f
  obtain ⟨N, hN, hiso⟩ := abstractKeyFormula_prime ℓ hℓ hℓu h2_ne
    (rmAbelianSchemeOver X f) (rmThetaSheafOver X f)
    hpar hproj (by omega) (rm_hd hg P he hn hr hr1) (rmThetaSections X f)
    (rm_hcov hT X f) (rm_hfree_over_anyChar hT X f hpar hproj)
    (rm_hker_over_coprime hT X f ℓ hℓcop)
    (rm_fieldFiberDualityInput_over_anyChar hT X f) (rm_hpol_over hT X f)
  refine ⟨N, hN, ?_⟩
  apply LineBundleClass.mk_eq_mk_iff.mp
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
    ← rm_rigidificationLine_over X f, ← LineBundleClass.mk_tensorPow,
    ← LineBundleClass.mk_tensorPow]
  exact LineBundleClass.mk_eq_mk_iff.mpr hiso

/-- **All-primes Integral RM Hodge–Theta Key Formula:** over ANY normal integral locally Noetherian
scheme `S'` with `(2 : Γ(S', ⊤)) ≠ 0` where all primes `q ≠ p` are units (including `p = 2`),
automatically picks an auxiliary prime `ℓ > max p (Nat.card (RMLevelIndex P e (r * r * n)))` and
produces `expM > 0` with `ω_{A'}^{⊗ expM} ≅ L₀|_{S'}^{⊗ (2 * expM)}`. -/
theorem rm_keyFormula_over_of_primeUnit_forall [IsNoetherianRing O] (hg : 2 ≤ Module.finrank ℚ F)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    [IsLocallyNoetherian S'] [IsIntegral S'] [IsNormalScheme S']
    (f : S' ⟶ X.U_ab.toScheme) (p : ℕ) (h2_ne : (2 : Γ(S', ⊤)) ≠ 0)
    (hunits : ∀ q : ℕ, Nat.Prime q → q ≠ p → IsUnit (q : Γ(S', ⊤))) :
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (rmAbelianScheme X).toOver.hom f) X.relDim
    ∃ expM : ℕ, 0 < expM ∧
      Nonempty ((TauCeti.tensorPow (globalHodgeLine S' (rmAbelianSchemeOver X f)
          (Module.finrank ℚ F)) expM).obj ≅
        (TauCeti.tensorPow ((InvertibleSheaf.pullback
          (f ≫ X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne _)) (2 * expM)).obj) := by
  obtain ⟨ℓ, hℓge, hℓ⟩ :=
    Nat.exists_infinite_primes (max p (Nat.card (RMLevelIndex P e (r * r * n))) + 1)
  have hℓp : ℓ ≠ p := by omega
  have hcard_pos : 0 < Nat.card (RMLevelIndex P e (r * r * n)) :=
    (odd_card_rmLevelIndex (F := F) (P := P) (e := e) (he := he) (hn := hn) (hr := hr)).pos
  have hℓndvd : ¬ ℓ ∣ Nat.card (RMLevelIndex P e (r * r * n)) := fun h ↦ by
    have hle := Nat.le_of_dvd hcard_pos h; omega
  have hℓcop : Nat.Coprime (Nat.card (RMLevelIndex P e (r * r * n))) ℓ :=
    (hℓ.coprime_iff_not_dvd.mpr hℓndvd).symm
  exact rm_keyFormula_over_prime hg hT X f ℓ hℓ (hunits ℓ hℓ hℓp) hℓcop h2_ne

end KeyFormulaOver

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
