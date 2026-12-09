module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasis
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaProj
public import Lib.HilbertModularForms.Geometry.Engine.OpenImmersionAmple
import Lib.HilbertModularForms.Geometry.Engine.HyperplaneBundleBridge
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback

/-!
# RM Key Formula Instantiation: the rigidification line is the theta-null bundle `L₀`

For the RM family `X` and any base change `f : S' ⟶ X.U_ab`, the rigidification line
`e^* M` of the pulled-back theta sheaf `M = rmThetaSheafOver X f` has the class of the pullback of
`𝒪(1)` along `f ≫ X.U_ab.ι ≫ (C.proj 0).left ≫ prod.fst`, i.e. of the weight-`1/2` theta-null
bundle `L₀ = (levelCoordBundle C 0).pull X.U_ab.ι` pulled back to `S'`.

* `rm_sigma_zero`: the level section `X.σ 0` is the zero section.
* `rm_zeroSection_eq`: `(rmAbelianScheme X).zeroSection = (X.σ 0).left`.
* `rm_rigidificationLine_over`: the class identity described above.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine New
open scoped MonObj nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- The level section attached to `0` is the zero section. -/
theorem rm_sigma_zero (X : RMConcreteFamily P he hn hr hr1 i ιO C) : X.σ 0 = 0 := by
  have h := X.σ_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- The zero section of `rmAbelianScheme X` is the level section `X.σ 0`. -/
theorem rm_zeroSection_eq (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    (rmAbelianScheme X).zeroSection = (X.σ 0).left := by
  rw [rm_sigma_zero, Hom.zero_def]
  have h : SemiCartesianMonoidalCategory.toUnit (𝟙_ (Over X.U_ab.toScheme)) = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [h, Category.id_comp]
  rfl

/-- **Rigidification line = theta-null bundle `L₀`**: for every `f : S' ⟶ X.U_ab`, the class of
`e^* (rmThetaSheafOver X f)` is the class of the pullback of `𝒪(1)` along
`f ≫ X.U_ab.ι ≫ (C.proj 0).left ≫ prod.fst`. -/
theorem rm_rigidificationLine_over (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (f : S' ⟶ X.U_ab.toScheme) :
    LineBundleClass.mk (rigidificationLine (rmAbelianSchemeOver X f) (rmThetaSheafOver X f)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback
        (f ≫ X.U_ab.ι ≫ (C.proj 0).left ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne _)) := by
  let z : S' ⟶ (rmAbelianSchemeOver X f).toScheme := (rmAbelianSchemeOver X f).zeroSection
  let p : (rmAbelianSchemeOver X f).toScheme ⟶ X.A_U.left :=
    pullback.fst (rmAbelianScheme X).toOver.hom f
  have h0 : z ≫ p = f ≫ (X.σ 0).left := by
    rw [← rm_zeroSection_eq]
    exact (congrArg (fun q : S' ⟶ pullback (rmAbelianScheme X).toOver.hom f ↦
      q ≫ pullback.fst (rmAbelianScheme X).toOver.hom f)
      (AbelianScheme.zeroSection_baseChange (rmAbelianScheme X) f)).trans
      (pullback.lift_fst _ _ _)
  have e1 : LineBundleClass.mk (rigidificationLine (rmAbelianSchemeOver X f)
        (rmThetaSheafOver X f)) =
      LineBundleClass.pullback (z ≫ p) (lineBundleToClass X.N_U) :=
    (LineBundleClass.pullback_mk z _).symm.trans
      ((congrArg (LineBundleClass.pullback z)
        (LineBundleClass.pullback_mk p (rmThetaInvertibleSheaf X)).symm).trans
        (LineBundleClass.pullback_comp z p _))
  have hσ := congrArg lineBundleToClass (X.σ_pull 0)
  simp only [lineBundleToClass_pull, lineBundleToClass_hyperplaneBundle, levelCoordBundle,
    LineBundleClass.pullback_comp] at hσ
  rw [e1, h0, ← LineBundleClass.pullback_comp, hσ, LineBundleClass.pullback_comp,
    LineBundleClass.pullback_mk]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
