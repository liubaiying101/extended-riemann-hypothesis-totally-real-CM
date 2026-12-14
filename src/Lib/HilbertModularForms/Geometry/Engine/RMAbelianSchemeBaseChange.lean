module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
import Lib.Shimura.AbelianScheme.Pairings
import Mathlib.Tactic.Lemma

/-!
# Base-Change Group-Law Dictionary for `rmAbelianScheme`

Identifies the multiplicative `GrpObj` structure on `(rmAbelianScheme X).baseChange t` with the
additive `AddObj` structure on `X.fiber t`. Kept in `Geometry/Engine` so consumers outside
`KeyFormula` do not pull in the key-formula dependency cone.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Geometry.Engine
  New New.Variety
open scoped CategoryTheory.MonObj CategoryTheory.AddMonObj NumberField nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section RMBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

lemma rmAbelianScheme_baseChange_toOver (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) :
    ((rmAbelianScheme X).baseChange t).toOver = X.fiber t :=
  rfl

lemma pullback_fst_rmAbelianScheme_eq_toFamily (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) :
    pullback.fst (rmAbelianScheme X).toOver.hom t = (X.toFamily t).left := by
  change pullback.fst X.A_U.hom t = ((Over.mapPullbackAdj t).counit.app X.A_U).left
  simp

private lemma rm_push_eq_pointEquiv (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) (Z : Over S')
    (u : Z ⟶ ((rmAbelianScheme X).baseChange t).toOver) :
    TauCeti.GroupScheme.baseChangePointMulEquiv t (Grp.mk (rmAbelianScheme X).toOver) Z u =
      (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t).pointEquiv u := by
  apply Over.OverMorphism.ext
  erw [TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left,
    IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left]
  exact congrArg (u.left ≫ ·) (pullback_fst_rmAbelianScheme_eq_toFamily X t)

/-- On `(rmAbelianScheme X).baseChange t`, `1 = 0` on `Z`-points for every `Z`. -/
lemma rmAbelianScheme_baseChange_point_one_eq_zero (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) (Z : Over S') :
    (1 : Z ⟶ ((rmAbelianScheme X).baseChange t).toOver) = (0 : Z ⟶ X.fiber t) := by
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  apply hbc.pointEquiv.injective
  erw [← rm_push_eq_pointEquiv, map_one, map_zero]
  rfl

/-- On `(rmAbelianScheme X).baseChange t`, `x * y = x + y` on `Z`-points for every `Z`. -/
lemma rmAbelianScheme_baseChange_point_mul_eq_add (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) {Z : Over S'}
    (x y : Z ⟶ ((rmAbelianScheme X).baseChange t).toOver) :
    x * y = @HAdd.hAdd (Z ⟶ X.fiber t) (Z ⟶ X.fiber t) (Z ⟶ X.fiber t) _ x y := by
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  apply hbc.pointEquiv.injective
  have hL : hbc.pointEquiv (x * y) =
      TauCeti.GroupScheme.baseChangePointMulEquiv t (Grp.mk (rmAbelianScheme X).toOver) Z x *
        TauCeti.GroupScheme.baseChangePointMulEquiv t (Grp.mk (rmAbelianScheme X).toOver) Z y := by
    erw [← rm_push_eq_pointEquiv, map_mul]
  have hR : hbc.pointEquiv (@HAdd.hAdd (Z ⟶ X.fiber t) (Z ⟶ X.fiber t) (Z ⟶ X.fiber t) _ x y) =
      hbc.pointEquiv x + hbc.pointEquiv y := by
    let x' : Z ⟶ X.fiber t := x
    let y' : Z ⟶ X.fiber t := y
    exact map_add hbc.pointEquiv x' y'
  rw [hL, hR, rm_push_eq_pointEquiv, rm_push_eq_pointEquiv]
  rfl

/-- The `GrpObj` unit on `(rmAbelianScheme X).baseChange t` equals `AddMonObj.zero` on
`X.fiber t`. -/
theorem rmAbelianScheme_baseChange_one_eq_zero (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) :
    η[((rmAbelianScheme X).baseChange t).toOver] = AddMonObj.zero (X := X.fiber t) := by
  have h := rmAbelianScheme_baseChange_point_one_eq_zero X t (𝟙_ (Over S'))
  rw [Hom.one_def, Hom.zero_def, toUnit_unique (toUnit _) (𝟙 _),
    Category.id_comp, Category.id_comp] at h
  exact h

/-- The `GrpObj` multiplication on `(rmAbelianScheme X).baseChange t` equals `AddMonObj.add` on
`X.fiber t`. -/
theorem rmAbelianScheme_baseChange_mul_eq_add (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) :
    μ[((rmAbelianScheme X).baseChange t).toOver] = AddMonObj.add (X := X.fiber t) := by
  let G_t := ((rmAbelianScheme X).baseChange t).toOver
  have h := rmAbelianScheme_baseChange_point_mul_eq_add X t (fst G_t G_t) (snd G_t G_t)
  have h1 : fst G_t G_t * snd G_t G_t = μ[G_t] := by
    rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
  have h2 : @HAdd.hAdd (G_t ⊗ G_t ⟶ X.fiber t) (G_t ⊗ G_t ⟶ X.fiber t)
      (G_t ⊗ G_t ⟶ X.fiber t) _ (fst G_t G_t) (snd G_t G_t) =
      AddMonObj.add (X := X.fiber t) := by
    change fst (X.fiber t) (X.fiber t) + snd (X.fiber t) (X.fiber t) =
      AddMonObj.add (X := X.fiber t)
    rw [Hom.add_def, lift_fst_snd, Category.id_comp]
  exact h1.symm.trans (h.trans h2)

/-- The `GrpObj` inverse on `(rmAbelianScheme X).baseChange t` equals `AddGrpObj.neg` on
`X.fiber t`. -/
theorem rmAbelianScheme_baseChange_inv_eq_neg (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme) :
    ι[((rmAbelianScheme X).baseChange t).toOver] = AddGrpObj.neg (X := X.fiber t) := by
  let G_t := ((rmAbelianScheme X).baseChange t).toOver
  let inv_id : G_t ⟶ G_t := (𝟙 G_t)⁻¹
  have h1 : @HAdd.hAdd (X.fiber t ⟶ X.fiber t) (X.fiber t ⟶ X.fiber t) (X.fiber t ⟶ X.fiber t) _
      inv_id (𝟙 (X.fiber t)) = 0 := by
    have hmul := rmAbelianScheme_baseChange_point_mul_eq_add X t inv_id (𝟙 _)
    rw [inv_mul_cancel, rmAbelianScheme_baseChange_point_one_eq_zero] at hmul
    exact hmul.symm
  have hinv := eq_neg_of_add_eq_zero_left h1
  have hL : inv_id = ι[G_t] := by
    dsimp only [inv_id]
    rw [Hom.inv_def, Category.id_comp]
  have hR : -(𝟙 (X.fiber t)) = AddGrpObj.neg (X := X.fiber t) := by
    rw [Hom.neg_def, Category.id_comp]
  exact hL.symm.trans (hinv.trans hR)

end RMBridge

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
