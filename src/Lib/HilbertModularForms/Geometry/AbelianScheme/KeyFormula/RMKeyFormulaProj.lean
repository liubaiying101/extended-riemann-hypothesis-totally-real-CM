module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertAmpleAffine
public import Lib.HilbertModularForms.Geometry.Engine.HyperplaneBundleBridge
public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactProps
public import Lib.HilbertModularForms.Geometry.Engine.RMMumfordSymSquare
import Mathlib.RingTheory.PicardGroup

/-!
# RM Key Formula Instantiation: `hproj` and `hpar` for the RM theta line bundle

* `relProjEmbedding_of_isProjEmbedding`: a `New.LineBundle.IsProjEmbedding` with finitely many
  coordinates on an abelian scheme yields `RelProjEmbedding` of the associated invertible sheaf.
* `rmAbelianSchemeOver`, `rmThetaSheafOver`: the RM abelian scheme and its theta invertible sheaf
  pulled back along an arbitrary `f : S' ⟶ X.U_ab`.
* `rm_relProjEmbedding`, `rm_relProjEmbedding_over`: hypothesis `hproj` of the abstract key formula
  for the RM family and all its base changes.
* `rm_parallelogramLaw_over`: hypothesis `hpar` of the abstract key formula for all base changes of
  the RM family.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine New
open scoped MonObj nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- A projective embedding `N` (in the sense of `New.LineBundle.IsProjEmbedding`) with finitely
many coordinates on an abelian scheme `A → S` gives `RelProjEmbedding A` for the invertible sheaf
attached to `N`. -/
theorem relProjEmbedding_of_isProjEmbedding {S : Scheme.{0}} (A : AbelianScheme S) {κ : Type}
    [Finite κ] (N : LineBundle A.toScheme κ) (hN : N.IsProjEmbedding A.toOver.hom) :
    RelProjEmbedding A (lineBundleToInvertibleSheaf N) := by
  intro R _ f
  let p₁ : (A.baseChange f).toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom f
  have hpb : IsPullback p₁ (pullback.snd A.toOver.hom f) A.toOver.hom f :=
    IsPullback.of_hasPullback _ _
  have hNR : (N.pull p₁).IsProjEmbedding (pullback.snd A.toOver.hom f) := hN.of_isPullback hpb
  obtain ⟨j0, hj0_cl, hj0_snd, hj0_pull⟩ := hNR.exists_isClosedImmersion
  have := hj0_cl
  refine ⟨κ →₀ R, inferInstance, inferInstance, inferInstance,
    projSymImmersionExplicit R κ j0, inferInstance, ?_, ?_⟩
  · exact (projSymImmersionExplicit_projToSpec R κ j0).trans hj0_snd
  · obtain ⟨e⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso R κ j0
    have hcls : LineBundleClass.mk ((InvertibleSheaf.pullback p₁).obj
          (lineBundleToInvertibleSheaf N)) =
        LineBundleClass.mk ((InvertibleSheaf.pullback (j0 ≫ Limits.prod.fst)).obj
          (projSpaceTwistingSheafOne κ)) := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
        ← lineBundleToClass_hyperplaneBundle, ← LineBundleClass.pullback_comp,
        ← lineBundleToClass_pull, ← lineBundleToClass_pull, hj0_pull]
      exact (lineBundleToClass_pull N p₁).symm
    exact ⟨(LineBundleClass.mk_eq_mk_iff.mp hcls).some ≪≫ e.symm⟩

section RM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- The RM abelian scheme pulled back along `f : S' ⟶ X.U_ab`. -/
abbrev rmAbelianSchemeOver (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    (f : S' ⟶ X.U_ab.toScheme) : AbelianScheme S' :=
  (rmAbelianScheme X).baseChange f

/-- The RM theta invertible sheaf pulled back to `rmAbelianSchemeOver X f`. -/
abbrev rmThetaSheafOver (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    (f : S' ⟶ X.U_ab.toScheme) : InvertibleSheaf (rmAbelianSchemeOver X f).toScheme :=
  (InvertibleSheaf.pullback (pullback.fst (rmAbelianScheme X).toOver.hom f)).obj
    (rmThetaInvertibleSheaf X)

/-- **`hproj` over `X.U_ab`**: the RM theta invertible sheaf is a relative projective embedding. -/
theorem rm_relProjEmbedding (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    RelProjEmbedding (rmAbelianScheme X) (rmThetaInvertibleSheaf X) := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  exact relProjEmbedding_of_isProjEmbedding (rmAbelianScheme X) X.N_U X.embeds

/-- **`hproj` over any base change** `f : S' ⟶ X.U_ab`. -/
theorem rm_relProjEmbedding_over (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    (f : S' ⟶ X.U_ab.toScheme) :
    RelProjEmbedding (rmAbelianSchemeOver X f) (rmThetaSheafOver X f) :=
  (rm_relProjEmbedding X).baseChange f

/-- **`hpar` over any base change** `f : S' ⟶ X.U_ab`: the pulled-back RM theta class satisfies
the parallelogram law. -/
theorem rm_parallelogramLaw_over (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    (f : S' ⟶ X.U_ab.toScheme) :
    @LineBundleClass.ParallelogramLaw _ (rmAbelianSchemeOver X f).toOver
      (rmAbelianSchemeOver X f).grpObj (LineBundleClass.mk (rmThetaSheafOver X f)) := by
  have h := parallelogramLaw_baseChange (rmAbelianScheme X)
    (rm_lineBundleClass_parallelogram X) f
  have e : LineBundleClass.pullback (pullback.fst (rmAbelianScheme X).toOver.hom f)
      (LineBundleClass.mk (rmThetaInvertibleSheaf X)) =
      LineBundleClass.mk (rmThetaSheafOver X f) := LineBundleClass.pullback_mk _ _
  rw [← e]
  exact h

end RM

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
