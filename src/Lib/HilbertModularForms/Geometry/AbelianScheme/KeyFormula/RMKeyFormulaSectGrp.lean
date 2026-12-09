module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ParallelogramPow
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberInjective
public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectPull
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Mathlib.Tactic.Lemma

/-!
# RM Key Formula Section Bridges: TauCeti ↔ `New` Group-Scheme Dictionary

Bridges TauCeti's multiplicative `GrpObj` / `AbelianScheme` / `translateOver` /
`translateBySection` / `LineBundleClass.pairing` with `New`'s additive `AddObj` / `translation` /
`New.Pic.pairing`, both generically (when `η = zero`, `μ = add`) and concretely for the RM family
`rmAbelianScheme X` and its base changes `X.fiber t` (including iterated base change
`((A.baseChange g).baseChange f) ≅ A.baseChange (f ≫ g)`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Geometry.Engine
  New New.LineBundle New.Variety
open scoped CategoryTheory.MonObj CategoryTheory.AddMonObj NumberField nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section GenericGrpDict

variable {B : Scheme.{0}}

/-- When `η[G] = AddMonObj.zero`, the multiplicative unit of `T ⟶ G` equals `0`. -/
lemma over_one_eq_zero {G : Over B} [GrpObj G] [AddObj G]
    (h_one : η[G] = AddMonObj.zero) (T : Over B) : (1 : T ⟶ G) = 0 := by
  rw [Hom.one_def, Hom.zero_def, h_one]

/-- When `μ[G] = AddMonObj.add`, the product of `T`-points of `G` equals their sum. -/
lemma over_mul_eq_add {G : Over B} [GrpObj G] [AddObj G]
    (h_mul : μ[G] = AddMonObj.add) {T : Over B} (x y : T ⟶ G) : x * y = x + y := by
  rw [Hom.mul_def, Hom.add_def, h_mul]

/-- When `η = zero` and `μ = add`, the inverse of a `T`-point of `G` equals its negation. -/
lemma over_inv_eq_neg {G : Over B} [GrpObj G] [AddObj G]
    (h_one : η[G] = AddMonObj.zero) (h_mul : μ[G] = AddMonObj.add)
    {T : Over B} (x : T ⟶ G) : x⁻¹ = -x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← over_mul_eq_add h_mul, inv_mul_cancel, over_one_eq_zero h_one]

/-- When `η = zero` and `μ = add`, `x ^ n = n • x` on `T`-points of `G`. -/
lemma over_pow_eq_nsmul {G : Over B} [GrpObj G] [AddObj G]
    (h_one : η[G] = AddMonObj.zero) (h_mul : μ[G] = AddMonObj.add)
    {T : Over B} (x : T ⟶ G) (n : ℕ) : x ^ n = n • x := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul, over_one_eq_zero h_one]
  | succ k ih => rw [pow_succ, succ_nsmul, over_mul_eq_add h_mul, ih]

/-- When `η = zero` and `μ = add`, `x ^ n = 1 ↔ n • x = 0` on `T`-points of `G`. -/
lemma over_pow_eq_one_iff_nsmul_eq_zero {G : Over B} [GrpObj G] [AddObj G]
    (h_one : η[G] = AddMonObj.zero) (h_mul : μ[G] = AddMonObj.add)
    {T : Over B} (x : T ⟶ G) (n : ℕ) : x ^ n = 1 ↔ n • x = 0 := by
  rw [over_pow_eq_nsmul h_one h_mul, over_one_eq_zero h_one]

/-- `translateOver A a` equals `New.translation a` when `μ[A.toOver] = AddMonObj.add`. -/
lemma translateOver_eq_translation (A : AbelianScheme B) [AddObj A.toOver]
    (h_mul : μ[A.toOver] = AddMonObj.add) (a : 𝟙_ (Over B) ⟶ A.toOver) :
    translateOver A a = New.translation a := by
  dsimp only [translateOver, New.translation]
  exact over_mul_eq_add h_mul _ _

/-- `translateBySection G y` equals `(New.translation y).left` when `μ[G] = AddMonObj.add`. -/
lemma translateBySection_eq_translation_left (G : Over B) [GrpObj G] [AddObj G]
    (h_mul : μ[G] = AddMonObj.add) (y : 𝟙_ (Over B) ⟶ G) :
    translateBySection G y = (New.translation y).left := by
  dsimp only [translateBySection, New.translation]
  rw [h_mul]; rfl

/-- Compatibility between `LineBundleClass.pairing` and `New.Pic.pairing` via
`newPicToLineBundleClass`. -/
lemma lineBundleToClass_pairing {G : Over B} [GrpObj G] [AddObj G]
    (h_one : η[G] = AddMonObj.zero) (h_mul : μ[G] = AddMonObj.add)
    {κ : Type} (L : LineBundle G.left κ) {T : Over B} (x y : T ⟶ G) :
    LineBundleClass.pairing (lineBundleToClass L) x y =
      newPicToLineBundleClass T.left (Multiplicative.ofAdd (L.picClass.pairing x y)) := by
  rw [LineBundleClass.pairing_def, over_mul_eq_add h_mul, over_one_eq_zero h_one,
    ← lineBundleToClass_pull, ← lineBundleToClass_pull, ← lineBundleToClass_pull,
    ← lineBundleToClass_pull, ← newPicToLineBundleClass_picClass,
    ← newPicToLineBundleClass_picClass, ← newPicToLineBundleClass_picClass,
    ← newPicToLineBundleClass_picClass, New.Pic.pairing, New.Pic.atPoint, New.Pic.atPoint,
    New.Pic.atPoint, New.Pic.atPoint, sub_eq_add_neg, sub_eq_add_neg, ofAdd_add, ofAdd_add,
    ofAdd_add, ofAdd_neg, ofAdd_neg, map_mul, map_mul, map_mul, map_inv, map_inv]
  rfl

/-- Over a local ring, invariance of `lineBundleToClass L` under `translateOver A a` implies
`L.picClass.pairing (toUnit A.toOver ≫ a) (𝟙 A.toOver) = 0`. -/
lemma picClass_pairing_toUnit_eq_zero_of_pullback_translateOver {R : Type} [CommRing R]
    [IsLocalRing R] (A : AbelianScheme (Spec (.of R))) [AddObj A.toOver]
    (h_mul : μ[A.toOver] = AddMonObj.add) {κ : Type} (L : LineBundle A.toScheme κ)
    (a : 𝟙_ (Over (Spec (.of R))) ⟶ A.toOver)
    (hinv : LineBundleClass.pullback (translateOver A a).left (lineBundleToClass L) =
      lineBundleToClass L) :
    L.picClass.pairing (toUnit A.toOver ≫ a) (𝟙 A.toOver) = 0 := by
  rw [translateOver_eq_translation A h_mul, ← lineBundleToClass_pull, lineBundleToClass_eq_iff,
    ← LineBundle.picClass_eq_iff] at hinv
  have hpair : L.picClass.pairing (toUnit A.toOver ≫ a) (𝟙 A.toOver) =
      L.picClass.atPoint (New.translation a) - L.picClass.atPoint (𝟙 A.toOver) := by
    simp [New.Pic.pairing, atPoint_toUnit_comp_eq_zero, atPoint_zero, add_comm]
  rw [hpair, New.Pic.atPoint, New.Pic.atPoint, Over.id_left, New.Pic.pull_id,
    New.Pic.pull_picClass, hinv, sub_self]

/-- Over a local ring, invariance of `lineBundleToModule L` under `translateBySection A.toOver y`
implies `L.picClass.pairing (toUnit A.toOver ≫ y) (𝟙 A.toOver) = 0`. -/
lemma picClass_pairing_toUnit_eq_zero_of_iso_pullback_translateBySection {R : Type} [CommRing R]
    [IsLocalRing R] (A : AbelianScheme (Spec (.of R))) [AddObj A.toOver]
    (h_mul : μ[A.toOver] = AddMonObj.add) {κ : Type} (L : LineBundle A.toScheme κ)
    (y : 𝟙_ (Over (Spec (.of R))) ⟶ A.toOver)
    (hinv : Nonempty ((Scheme.Modules.pullback (translateBySection A.toOver y)).obj
        (lineBundleToModule L) ≅ lineBundleToModule L)) :
    L.picClass.pairing (toUnit A.toOver ≫ y) (𝟙 A.toOver) = 0 := by
  refine picClass_pairing_toUnit_eq_zero_of_pullback_translateOver A h_mul L y ?_
  rw [translateOver_eq_translation A h_mul, ← translateBySection_eq_translation_left A.toOver h_mul]
  change LineBundleClass.pullback (translateBySection A.toOver y)
      (LineBundleClass.mk (lineBundleToInvertibleSheaf L)) =
    LineBundleClass.mk (lineBundleToInvertibleSheaf L)
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact hinv

end GenericGrpDict

section IteratedBaseChange

variable {S S' T : Scheme.{0}} (A : AbelianScheme S) (g : S' ⟶ S) (f : T ⟶ S')

/-- Canonical isomorphism `((A.baseChange g).baseChange f).toOver ≅ (A.baseChange (f ≫ g)).toOver`
over `T` from pullback pasting. -/
def abelianSchemeBaseChangeCompOverIso :
    ((A.baseChange g).baseChange f).toOver ≅ (A.baseChange (f ≫ g)).toOver :=
  Over.isoMk (pullbackLeftPullbackSndIso A.toOver.hom g f) (by
    change (pullbackLeftPullbackSndIso A.toOver.hom g f).hom ≫ pullback.snd A.toOver.hom (f ≫ g) =
      pullback.snd (pullback.snd A.toOver.hom g) f
    simp)

@[simp]
lemma abelianSchemeBaseChangeCompOverIso_hom_left_fst :
    (abelianSchemeBaseChangeCompOverIso A g f).hom.left ≫ pullback.fst A.toOver.hom (f ≫ g) =
      pullback.fst (A.baseChange g).toOver.hom f ≫ pullback.fst A.toOver.hom g := by
  change (pullbackLeftPullbackSndIso A.toOver.hom g f).hom ≫ pullback.fst A.toOver.hom (f ≫ g) =
    pullback.fst (pullback.snd A.toOver.hom g) f ≫ pullback.fst A.toOver.hom g
  simp

private lemma abelianSchemeBaseChangeCompOverIso_mul {Z : Over T}
    (x y : Z ⟶ ((A.baseChange g).baseChange f).toOver) :
    (x * y) ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom =
      (x ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom) *
        (y ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom) := by
  let push₁ : (Z ⟶ ((A.baseChange g).baseChange f).toOver) ≃*
      ((Over.map f).obj Z ⟶ (A.baseChange g).toOver) :=
    TauCeti.GroupScheme.baseChangePointMulEquiv f (Grp.mk (A.baseChange g).toOver) Z
  let push₂ : ((Over.map f).obj Z ⟶ (A.baseChange g).toOver) ≃*
      ((Over.map g).obj ((Over.map f).obj Z) ⟶ A.toOver) :=
    TauCeti.GroupScheme.baseChangePointMulEquiv g (Grp.mk A.toOver) ((Over.map f).obj Z)
  let push₃ : (Z ⟶ (A.baseChange (f ≫ g)).toOver) ≃*
      ((Over.map (f ≫ g)).obj Z ⟶ A.toOver) :=
    TauCeti.GroupScheme.baseChangePointMulEquiv (f ≫ g) (Grp.mk A.toOver) Z
  have hcomp_left (u : Z ⟶ ((A.baseChange g).baseChange f).toOver) :
      (push₃ (u ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom)).left = (push₂ (push₁ u)).left := by
    have h3 : (push₃ (u ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom)).left =
        (u ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom).left ≫
          pullback.fst A.toOver.hom (f ≫ g) :=
      TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left (f ≫ g) (Grp.mk A.toOver) Z _
    have h1 : (push₁ u).left = u.left ≫ pullback.fst (A.baseChange g).toOver.hom f :=
      TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left f (Grp.mk (A.baseChange g).toOver) Z u
    have h2 : (push₂ (push₁ u)).left = (push₁ u).left ≫ pullback.fst A.toOver.hom g :=
      TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left g (Grp.mk A.toOver) ((Over.map f).obj Z)
        (push₁ u)
    rw [h3, h2, h1, Over.comp_left]
    exact (Category.assoc _ _ _).trans
      ((congrArg (u.left ≫ ·) (abelianSchemeBaseChangeCompOverIso_hom_left_fst A g f)).trans
        (Category.assoc _ _ _).symm)
  apply push₃.injective
  rw [map_mul]
  apply Over.OverMorphism.ext
  rw [hcomp_left (x * y), map_mul, map_mul]
  change (push₂ (push₁ x) * push₂ (push₁ y)).left =
    (push₃ (x ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom) *
      push₃ (y ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom)).left
  simp only [Hom.mul_def, Over.comp_left, Over.lift_left]
  congr 1
  exact Limits.pullback.hom_ext
    (by simp [hcomp_left x]) (by simp [hcomp_left y])

/-- `abelianSchemeBaseChangeCompOverIso A g f` preserves the group-object structure. -/
instance isMonHom_abelianSchemeBaseChangeCompOverIso :
    IsMonHom (abelianSchemeBaseChangeCompOverIso A g f).hom where
  one_hom := by
    let e := abelianSchemeBaseChangeCompOverIso A g f
    have hmul : (1 : 𝟙_ (Over T) ⟶ ((A.baseChange g).baseChange f).toOver) ≫ e.hom =
        (1 ≫ e.hom) * (1 ≫ e.hom) := by
      rw [← abelianSchemeBaseChangeCompOverIso_mul, _root_.one_mul]
    have hone : (1 : 𝟙_ (Over T) ⟶ ((A.baseChange g).baseChange f).toOver) ≫ e.hom = 1 := by
      have h' : (1 ≫ e.hom) * 1 = (1 ≫ e.hom) * (1 ≫ e.hom) := (_root_.mul_one _).trans hmul
      exact (mul_left_cancel h').symm
    calc η[((A.baseChange g).baseChange f).toOver] ≫ e.hom
        = (toUnit (𝟙_ (Over T)) ≫ η[((A.baseChange g).baseChange f).toOver]) ≫ e.hom := by
          rw [toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
      _ = (1 : 𝟙_ (Over T) ⟶ ((A.baseChange g).baseChange f).toOver) ≫ e.hom := by
          rw [Hom.one_def]
      _ = 1 := hone
      _ = η[(A.baseChange (f ≫ g)).toOver] := by
          rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  mul_hom := by
    let G₁ := ((A.baseChange g).baseChange f).toOver
    let e := abelianSchemeBaseChangeCompOverIso A g f
    have hmul := abelianSchemeBaseChangeCompOverIso_mul A g f (fst G₁ G₁) (snd G₁ G₁)
    rw [Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp,
      CartesianMonoidalCategory.lift_fst_comp_snd_comp] at hmul
    rw [hmul]

/-- Canonical isomorphism of abelian schemes `(A.baseChange g).baseChange f ≅ A.baseChange (f ≫ g)`. -/
def abelianSchemeBaseChangeCompIso :
    (A.baseChange g).baseChange f ≅ A.baseChange (f ≫ g) :=
  AbelianScheme.isoMk (abelianSchemeBaseChangeCompOverIso A g f)

/-- `translateOver` commutes with `abelianSchemeBaseChangeCompOverIso`. -/
lemma translateOver_comp_abelianSchemeBaseChangeCompOverIso
    (a : 𝟙_ (Over T) ⟶ ((A.baseChange g).baseChange f).toOver) :
    translateOver ((A.baseChange g).baseChange f) a ≫
        (abelianSchemeBaseChangeCompOverIso A g f).hom =
      (abelianSchemeBaseChangeCompOverIso A g f).hom ≫
        translateOver (A.baseChange (f ≫ g))
          (a ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom) := by
  dsimp only [translateOver]
  rw [abelianSchemeBaseChangeCompOverIso_mul, Category.id_comp, MonObj.comp_mul, Category.comp_id]
  exact congrArg (_ * ·)
    ((congrArg (· ≫ a ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom)
      (toUnit_unique (toUnit _) ((abelianSchemeBaseChangeCompOverIso A g f).hom ≫ toUnit _))).trans
      (Category.assoc _ _ _))

/-- `translateBySection` commutes with `abelianSchemeBaseChangeCompOverIso`. -/
lemma translateBySection_comp_abelianSchemeBaseChangeCompOverIso
    (a : 𝟙_ (Over T) ⟶ ((A.baseChange g).baseChange f).toOver) :
    translateBySection ((A.baseChange g).baseChange f).toOver a ≫
        (abelianSchemeBaseChangeCompOverIso A g f).hom.left =
      (abelianSchemeBaseChangeCompOverIso A g f).hom.left ≫
        translateBySection (A.baseChange (f ≫ g)).toOver
          (a ≫ (abelianSchemeBaseChangeCompOverIso A g f).hom) := by
  exact congrArg Over.Hom.left (translateOver_comp_abelianSchemeBaseChangeCompOverIso A g f a)

end IteratedBaseChange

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
    change fst (X.fiber t) (X.fiber t) + snd (X.fiber t) (X.fiber t) = AddMonObj.add (X := X.fiber t)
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

/-- `translateOver ((rmAbelianScheme X).baseChange t) a` equals `New.translation a`. -/
theorem rmAbelianScheme_baseChange_translateOver_eq (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme)
    (a : 𝟙_ (Over S') ⟶ ((rmAbelianScheme X).baseChange t).toOver) :
    translateOver ((rmAbelianScheme X).baseChange t) a =
      @New.translation S' (X.fiber t) _ a := by
  let _ : AddObj ((rmAbelianScheme X).baseChange t).toOver :=
    inferInstanceAs (AddObj (X.fiber t))
  exact translateOver_eq_translation ((rmAbelianScheme X).baseChange t)
    (rmAbelianScheme_baseChange_mul_eq_add X t) a

/-- `translateBySection ((rmAbelianScheme X).baseChange t).toOver a` equals
`(New.translation a).left`. -/
theorem rmAbelianScheme_baseChange_translateBySection_eq
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}} (t : S' ⟶ X.U_ab.toScheme)
    (a : 𝟙_ (Over S') ⟶ ((rmAbelianScheme X).baseChange t).toOver) :
    translateBySection ((rmAbelianScheme X).baseChange t).toOver a =
      (@New.translation S' (X.fiber t) _ a).left := by
  let _ : AddObj ((rmAbelianScheme X).baseChange t).toOver :=
    inferInstanceAs (AddObj (X.fiber t))
  exact translateBySection_eq_translation_left ((rmAbelianScheme X).baseChange t).toOver
    (rmAbelianScheme_baseChange_mul_eq_add X t) a

end RMBridge

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
