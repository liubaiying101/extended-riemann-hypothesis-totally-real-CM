module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldFiberDualityInput
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ParallelogramPow
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberInjective
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaBase
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaProj
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaRigid
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancel
public import Lib.HilbertModularForms.Silliman.Rationality.Interface
import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange

/-!
# RM Key Formula Instantiation: `CharZeroHodgeKeyUnitProp` from the abstract key formula

Instantiates the abstract Moret-Bailly key formula on the RM family over the generic fibre
`U_K = augMinCompactOpenGenFiber X C_aug`, with
`A = rmAbelianSchemeOver X f`, `M = rmThetaSheafOver X f`, `f = rmGenFiberToAbelian X C_aug hA3`.

* `AbstractKeyFormulaStatement`: the statement of the abstract key formula (hypotheses of
  `link6_topDirectImage_picRat` plus `PolFiberInjective`).
* `GlobalHodgeLineBaseChangeStatement`: compatibility of `globalHodgeLine` with base change.
* `KeyFormulaFiberInput`: the fibrewise hypotheses of the abstract key formula (`d`, `s`, `hd`,
  `hcov`, `hfree`, `hker`, `FieldFiberDualityInput`, `PolFiberInjective`), bundled.
* `RMKeyFormulaFiberInput X C_aug hA3`: `KeyFormulaFiberInput` for the RM instance on `U_K`.
* `CharZeroHodgeKeyUnitProp`: `CharZeroHodgeKeyProp` with the extra hypothesis
  `IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O)`.
* `charZeroHodgeKeyUnitProp_of_abstract`: the three statements above imply
  `CharZeroHodgeKeyUnitProp`.

Discharged here (via `RMKeyFormulaBase`, `RMKeyFormulaProj`, `RMKeyFormulaRigid`): the base-scheme
instances, `h2`, `hg`, `hpar`, `hproj`, and the identification of the rigidification line with the
theta-null bundle `L₀`. NOT discharged: the three hypotheses of
`charZeroHodgeKeyUnitProp_of_abstract`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.Rationality New
open scoped MonObj nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Statement of the abstract Moret-Bailly key formula: the hypotheses of
`link6_topDirectImage_picRat` together with `PolFiberInjective A M` give
`ω^{⊗ N} ≅ (e^* M)^{⊗ 2N}` for some `N > 0`. -/
def AbstractKeyFormulaStatement : Prop :=
  ∀ {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S] [IsNormalScheme S]
    (h2 : IsUnit (2 : Γ(S, ⊤)))
    (A : AbelianScheme S) [IsCommMonObj A.toOver] {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (_ : 1 ≤ g) (_ : g + 2 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (_ : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (_ : Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow h2 A M hpar hproj Nat.one_pos))
    (_ : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (t : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (2 ^ t) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1)
    (_ : FieldFiberDualityInput A g M s) (_ : PolFiberInjective A M),
    ∃ N : ℕ, 0 < N ∧ Nonempty ((TauCeti.tensorPow (globalHodgeLine S A g) N).obj ≅
      (TauCeti.tensorPow (rigidificationLine A M) (2 * N)).obj)

/-- Statement that `globalHodgeLine` commutes with arbitrary base change. -/
def GlobalHodgeLineBaseChangeStatement : Prop :=
  ∀ {S S' : Scheme.{0}} (f : S' ⟶ S) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom]
    [SmoothOfRelativeDimension g (A.baseChange f).toOver.hom],
    Nonempty (((InvertibleSheaf.pullback f).obj (globalHodgeLine S A g)).obj ≅
      (globalHodgeLine S' (A.baseChange f) g).obj)

/-- The fibrewise hypotheses of the abstract key formula for `(S, A, M)`, bundled: a number `d`
of global sections `s` of `M` with `g + 2 ≤ d` such that `hcov`, `hfree`, `hker`,
`FieldFiberDualityInput A g M s` and `PolFiberInjective A M` hold. -/
def KeyFormulaFiberInput {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) : Prop :=
  ∃ (d : ℕ) (s : Fin d → Γ(M.obj, ⊤)), g + 2 ≤ d ∧
    (⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤) ∧
    Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow h2 A M hpar hproj Nat.one_pos) ∧
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (t : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (2 ^ t) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1) ∧
    FieldFiberDualityInput A g M s ∧ PolFiberInjective A M

section RM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O] [TauCeti.Ring.IsUniversallyJapanese O]
  {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- The classifying morphism `U_K ⟶ X.U_ab` of the RM family over the generic fibre `U_K`. -/
def rmGenFiberToAbelian (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    augMinCompactOpenGenFiber X C_aug ⟶ X.U_ab.toScheme :=
  (Limits.pullback.fst ((augMinCompactOpen X C_aug).ι ≫ augMinCompactBase X C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :
    augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme) ≫
    finiteToAbelianOfRmMinCompactAug X C_aug hA3

/-- `KeyFormulaFiberInput` for the RM instance on `U_K`: the part of the instantiation that is
NOT discharged in this file (`d`, `s`, `hd`, `hcov`, `hfree`, `hker`, `FieldFiberDualityInput`,
`PolFiberInjective`). -/
def RMKeyFormulaFiberInput (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) : Prop :=
  ∀ [IsLocallyNoetherian (augMinCompactOpenGenFiber X C_aug)]
    [IsReduced (augMinCompactOpenGenFiber X C_aug)]
    (h2 : IsUnit (2 : Γ(augMinCompactOpenGenFiber X C_aug, ⊤)))
    [SmoothOfRelativeDimension (Module.finrank ℚ F)
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3)).toOver.hom]
    (hpar : @LineBundleClass.ParallelogramLaw _
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3)).toOver
      (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3)).grpObj
      (LineBundleClass.mk (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3))))
    (hproj : RelProjEmbedding (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3))
      (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3))),
    KeyFormulaFiberInput h2 (rmAbelianSchemeOver X (rmGenFiberToAbelian X C_aug hA3))
      (Module.finrank ℚ F) (rmThetaSheafOver X (rmGenFiberToAbelian X C_aug hA3)) hpar hproj

/-- **RM instantiation of the key formula on one instance.** Given the abstract key formula,
base change of `globalHodgeLine`, and the fibrewise input on `U_K`, there is `N > 0` with
`(ω_U^{⊗ N})|_K ≅ (L₀^{⊗ 2N})|_K` on `U_K = augMinCompactOpenGenFiber X C_aug`. -/
theorem rm_keyFormula_of_abstract (habs : AbstractKeyFormulaStatement)
    (hHodge : GlobalHodgeLineBaseChangeStatement) (hg : 2 ≤ Module.finrank ℚ F)
    (hιO : Function.Injective ιO) (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug)
    (hfib : RMKeyFormulaFiberInput X C_aug hA3) :
    ∃ (expM : ℕ), 0 < expM ∧
      let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
        Limits.pullback.fst _ _
      Nonempty (((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) expM)).obj ≅
        ((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * expM))).obj) := by
  let f := rmGenFiberToAbelian X C_aug hA3
  let φ := finiteToAbelianOfRmMinCompactAug X C_aug hA3
  let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
    Limits.pullback.fst _ _
  have hf : f = pK ≫ φ := rfl
  have := isLocallyNoetherian_augMinCompactOpenGenFiber X C_aug hA3
  have := isIntegral_augMinCompactOpenGenFiber hιO X C_aug
  have := isNormalScheme_augMinCompactOpenGenFiber X C_aug
  have h2 := isUnit_two_augMinCompactOpenGenFiber X C_aug
  have hrel : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
    X.relDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) _ f
  have hpar := rm_parallelogramLaw_over X f
  have hproj := rm_relProjEmbedding_over X f
  obtain ⟨d, s, hd, hcov, hfree, hker, hF, hpol⟩ := hfib h2 hpar hproj
  obtain ⟨N, hN, hiso⟩ := habs h2 (rmAbelianSchemeOver X f) (rmThetaSheafOver X f) hpar hproj
    (by omega) hd s hcov hfree hker hF hpol
  refine ⟨N, hN, ?_⟩
  have hω : LineBundleClass.pullback pK
        (LineBundleClass.mk (augMinCompactHodgeOpen X C_aug hA3)) =
      LineBundleClass.mk (globalHodgeLine _ (rmAbelianSchemeOver X f) (Module.finrank ℚ F)) := by
    have h1 : LineBundleClass.mk (augMinCompactHodgeOpen X C_aug hA3) =
        LineBundleClass.pullback φ (LineBundleClass.mk
          (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) (Module.finrank ℚ F))) :=
      (LineBundleClass.pullback_mk _ _).symm
    rw [h1, LineBundleClass.pullback_comp, ← hf, LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr (hHodge f (rmAbelianScheme X) (Module.finrank ℚ F))
  have hL : LineBundleClass.pullback pK
        (LineBundleClass.mk (augMinCompactHalfThetaOpen X C_aug hA3)) =
      LineBundleClass.mk (rigidificationLine (rmAbelianSchemeOver X f)
        (rmThetaSheafOver X f)) := by
    have h1 : LineBundleClass.mk (augMinCompactHalfThetaOpen X C_aug hA3) =
        LineBundleClass.pullback (φ ≫ X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)
          (LineBundleClass.mk (projSpaceTwistingSheafOne _)) :=
      (LineBundleClass.pullback_mk _ _).symm
    rw [h1, LineBundleClass.pullback_comp, ← Category.assoc, ← hf, rm_rigidificationLine_over X f,
      LineBundleClass.pullback_mk]
  change Nonempty (((InvertibleSheaf.pullback pK).obj
      (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) N)).obj ≅
    ((InvertibleSheaf.pullback pK).obj
      (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * N))).obj)
  apply LineBundleClass.mk_eq_mk_iff.mp
  rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow,
    LineBundleClass.mk_tensorPow, LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
    hω, hL, ← LineBundleClass.mk_tensorPow, ← LineBundleClass.mk_tensorPow]
  exact LineBundleClass.mk_eq_mk_iff.mpr hiso

end RM

/-- **Char-0 Hodge-theta key formula seam with invertible theta level.** Verbatim copy of
`Lib.HilbertModularForms.Silliman.RouteCpp.Rationality.CharZeroHodgeKeyProp` with the additional
hypothesis `hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O)` (available at every consumer;
it is the standing hypothesis of the RM theta-structure lemmas). -/
def CharZeroHodgeKeyUnitProp : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (_ : 2 ≤ Module.finrank ℚ F)
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [TauCeti.Ring.IsUniversallyJapanese O]
    {ιO : O →+* ℂ} (_ : Function.Injective ιO)
    (_ : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    (hA3 : RMBadReductionCuspAug X C_aug),
    ∃ (expM : ℕ), 0 < expM ∧
      let pK : augMinCompactOpenGenFiber X C_aug ⟶ (augMinCompactOpen X C_aug).toScheme :=
        Limits.pullback.fst _ _
      Nonempty (((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHodgeOpen X C_aug hA3) expM)).obj ≅
        ((InvertibleSheaf.pullback pK).obj
          (TauCeti.tensorPow (augMinCompactHalfThetaOpen X C_aug hA3) (2 * expM))).obj)

/-- `CharZeroHodgeKeyProp` (no unit hypothesis) implies `CharZeroHodgeKeyUnitProp`. -/
theorem CharZeroHodgeKeyProp.unit (h : CharZeroHodgeKeyProp) : CharZeroHodgeKeyUnitProp := by
  intro F _ _ _ hg P p0 e he n r hn hr hr1 i _ _ O _ _ _ _ ιO hιO _ C C0 X C_aug hA3
  exact h hg hιO X C_aug hA3

/-- **`CharZeroHodgeKeyUnitProp` from the abstract key formula.** The char-0 Hodge-theta key
formula seam (with invertible theta level `hT`) follows from (1) the abstract Moret-Bailly key
formula, (2) base change of `globalHodgeLine`, and (3) the fibrewise input
`RMKeyFormulaFiberInput` on every RM instance with `hT`. -/
theorem charZeroHodgeKeyUnitProp_of_abstract (habs : AbstractKeyFormulaStatement)
    (hHodge : GlobalHodgeLineBaseChangeStatement)
    (hfib : ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (_ : 2 ≤ Module.finrank ℚ F)
      {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
      {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
      [Fintype (RMLevelIndex P e (r * r * n))]
      [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
      {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
      [TauCeti.Ring.IsUniversallyJapanese O]
      {ιO : O →+* ℂ} (_ : Function.Injective ιO)
      (_ : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
      {C : RMLevelClosure P he hn hr hr1 i ιO}
      {C0 : RMAugNullClosure P he hn hr hr1 ιO}
      (X : RMConcreteFamily P he hn hr hr1 i ιO C)
      (C_aug : RMAugLevelClosure C C0)
      (hA3 : RMBadReductionCuspAug X C_aug), RMKeyFormulaFiberInput X C_aug hA3) :
    CharZeroHodgeKeyUnitProp := by
  intro F _ _ _ hg P p0 e he n r hn hr hr1 i _ _ O _ _ _ _ ιO hιO hT C C0 X C_aug hA3
  exact rm_keyFormula_of_abstract habs hHodge hg hιO X C_aug hA3 (hfib hg hιO hT X C_aug hA3)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
