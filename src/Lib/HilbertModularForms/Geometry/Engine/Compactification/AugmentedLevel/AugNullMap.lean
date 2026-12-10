module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugCuspLocus
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionCharpoly
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Lib.HilbertModularForms.Geometry.Engine.RMPeakExclusion
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullAmple
import Mathlib.CategoryTheory.EffectiveEpi.Comp

/-!
# Augmented Theta-Null Map `rmAugNullMap` and Closure `RMAugNullClosure`

Defines:
- complex augmented null coordinates `rmAugNullCoords`, `rmAugNullCoordPoint`, and their reduced
  projective closure `RMAugNullClosure`;
- properness, holomorphicity on `halfSpaceSet F`, and the finite-fiber augmented cusp locus
  `rmAugCuspLocus C0`;
- the algebraic morphism `rmAugNullMap X` on `X.U_ab.toScheme` (via `L₀^{⊗ 4·2^g}` and `rmE0PointFn`),
  its ampleness, disjointness from `rmAugCuspCharLocus`, and its lift `rmAugNullMapToC0` to `C0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
open TauCeti.AlgebraicGeometry Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### 1. Complex augmented null points and `RMAugNullClosure` -/

/-- Augmented theta-null coordinate tuple `(θ_s(0)^{4·2^g})_{s ∈ T} ⊕ (e₀(τ))` at `τ`. -/
def rmAugNullCoords (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (τ : HilbertHalfSpace F) : RMLevelIndex P e (r * r * n) ⊕ Unit → ℂ
  | Sum.inl s => rmLevelThetaCoord P e n r τ s 0 ^ (4 * 2 ^ Module.finrank ℚ F)
  | Sum.inr () => rmAugE0 P e n r τ

theorem exists_rmAugNullCoordPoint (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : HilbertHalfSpace F) :
    ∃ s : Spec (.of ℂ) ⟶ ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of O),
      s ≫ prod.snd = Spec.map (CommRingCat.ofHom ι) ∧
      ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).IsHomogeneousCoords
        s (rmAugNullCoords P e n r τ) :=
  have hnz := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ hr1 0
  have hpow : rmAugNullCoords P e n r τ (Sum.inl (Classical.choose hnz)) ≠ 0 :=
    pow_ne_zero _ (Classical.choose_spec hnz)
  ProjSpace.exists_isHomogeneousCoords
    (v := rmAugNullCoords P e n r τ) (Spec.map (CommRingCat.ofHom ι)) hpow.isUnit

/-- Complex projective point in `ProjSpace (T ⊕ Unit) ⨯ Spec O` with coordinates `rmAugNullCoords`. -/
def rmAugNullCoordPoint (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : HilbertHalfSpace F) :
    Over.mk (Spec.map (CommRingCat.ofHom ι)) ⟶
      Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of O) ⟶
        Spec (.of O)) :=
  Over.homMk (Classical.choose (exists_rmAugNullCoordPoint P he hn hr hr1 ι τ))
    (Classical.choose_spec (exists_rmAugNullCoordPoint P he hn hr hr1 ι τ)).1

theorem rmAugNullCoordPoint_isHomogeneousCoords (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : HilbertHalfSpace F) :
    ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).IsHomogeneousCoords
      (rmAugNullCoordPoint P he hn hr hr1 ι τ).left (rmAugNullCoords P e n r τ) :=
  (Classical.choose_spec (exists_rmAugNullCoordPoint P he hn hr hr1 ι τ)).2

/-- Augmented theta-null projective closure `X_𝒫^{aug} ⊆ ℙ^{T ⊕ Unit} ×_ℤ Spec O`. -/
abbrev RMAugNullClosure (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {O : Type} [CommRing O] (ι : O →+* ℂ) : Type 1 :=
  ThetaNullClosure (fun (_ : Unit) τ ↦ rmAugNullCoordPoint P he hn hr hr1 ι τ)

theorem isClosedImmersion_rmAugNullClosure_proj {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ}
    {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] {ι : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr hr1 ι) :
    IsClosedImmersion (C0.proj ()).left := by
  let Z : Unit → Over (Spec (CommRingCat.of O)) := fun _ ↦
    Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of O) ⟶ Spec (.of O))
  let u : ∏ᶜ Z ⟶ Z () := Pi.π Z ()
  have : IsIso u := ⟨⟨Pi.lift fun _ ↦ 𝟙 (Z ()), Pi.hom_ext _ _ fun _ ↦ by simp [u], by simp [u]⟩⟩
  change IsClosedImmersion (C0.incl.left ≫ u.left); infer_instance

theorem isProper_rmAugNullClosure {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] {ι : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr hr1 ι) :
    IsProper C0.scheme.hom := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
  rw [← (C0.proj ()).w]
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance isProjEmbedding_projSpace.isProper

theorem holomorphicAt_rmAugNullClosure_point {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] {ι : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr hr1 ι)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun τ : InfinitePlace F → ℂ ↦ (C0.point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left)
      τ₀ := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
  let N := ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).pull
    (C0.proj ()).left
  have hN : N.IsProjEmbedding C0.scheme.hom :=
    { isLinearSystem := isProjEmbedding_projSpace.isLinearSystem.pull (C0.proj ()).left
      isProper := isProper_rmAugNullClosure C0
      eq_of_transition_eq {i A a b} ha hb h_coord h_base := by
        refine (cancel_mono (C0.proj ()).left).1 ?_
        have hw : (C0.proj ()).left ≫
            (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of O) ⟶ _) =
            C0.scheme.hom := (C0.proj ()).w
        exact isProjEmbedding_projSpace.eq_of_transition_eq ha hb h_coord
          (by rw [Category.assoc, Category.assoc, hw, h_base]) }
  have h_an (j : RMLevelIndex P e (r * r * n) ⊕ Unit) :
      AnalyticAt ℂ
        (fun τ : InfinitePlace F → ℂ ↦
          rmAugNullCoords P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j) τ₀ := by
    rcases j with s | ⟨⟩
    · have hs := (rmLevelThetaCoord_levelLift_scaled_analyticAt_tau P he hn.pos.ne' (r * r * n)
        0 s hτ₀).pow (4 * 2 ^ Module.finrank ℚ F)
      refine hs.congr (Filter.Eventually.of_forall fun τ ↦ ?_)
      have hg : rmGaussFactor e (r * r * n) (fun w ↦ UpperHalfPlane.ofComplex (τ w)) 0 = 1 := by simp [rmGaussFactor]
      simp [rmAugNullCoords, rmLevelLift_zero, hg]
    · exact analyticAt_rmAugE0 P he hn hr hτ₀
  refine .of_isHomogeneousCoords hN h_an (Filter.Eventually.of_forall fun τ ↦ ?_) fun _ ↦ Over.w _
  rw [IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]
  exact rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ι _

/-- Augmented cusp candidate locus inside `C0.scheme.left`. -/
def rmAugCuspLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] {ι : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr hr1 ι) : Set C0.scheme.left :=
  (C0.proj ()).left ⁻¹' rmAugCuspCharLocus O (RMLevelIndex P e (r * r * n))

theorem isClosed_rmAugCuspLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] {ι : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr hr1 ι) :
    IsClosed (rmAugCuspLocus C0) :=
  (isClosed_rmAugCuspCharLocus O (RMLevelIndex P e (r * r * n))).preimage
    (C0.proj ()).left.continuous

/-- Open complement `C0.scheme.left ∖ rmAugCuspLocus C0`. -/
def rmAugCuspLocusCompl {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] {ι : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr hr1 ι) : C0.scheme.left.Opens :=
  ⟨(rmAugCuspLocus C0)ᶜ, (isClosed_rmAugCuspLocus C0).isOpen_compl⟩

theorem finite_fiber_rmAugCuspLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] {ι : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr hr1 ι) (s : Spec (CommRingCat.of O)) :
    (rmAugCuspLocus C0 ∩ C0.scheme.hom ⁻¹' {s}).Finite := by
  let T := RMLevelIndex P e (r * r * n)
  have hproj_cl : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
  have h_sub : rmAugCuspLocus C0 ∩ C0.scheme.hom ⁻¹' {s} ⊆
      (C0.proj ()).left ⁻¹' (rmAugCuspCharLocus O T ∩
        (prod.snd : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ _) ⁻¹' {s}) := by
    rintro x ⟨hx_cusp, hx_s⟩; refine ⟨hx_cusp, ?_⟩
    have hw : (C0.proj ()).left ≫ (prod.snd : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ _) = C0.scheme.hom := (C0.proj ()).w
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, hw]; exact hx_s
  exact ((finite_fiber_rmAugCuspCharLocus O T s).preimage hproj_cl.isClosedEmbedding.injective.injOn).subset h_sub

/-! ### 2. Algebraic morphism `rmAugNullMap` on `X.U_ab.toScheme` -/

section AugNullMap

variable {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

def augNullSec (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    (RMLevelIndex P e (r * r * n) ⊕ Unit) → RMLevelIndex P e (r * r * n) →
      New.PointFn X.U_ab.toScheme
  | Sum.inl s => fun k ↦ ((levelCoordBundle C 0).pull X.U_ab.ι).transition k s ^
      (4 * 2 ^ Module.finrank ℚ F)
  | Sum.inr () => rmE0PointFn X

theorem exists_rmAugNullProj (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    ∃ f : X.U_ab.toScheme ⟶ ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit),
      (lineBundlePow ((levelCoordBundle C 0).pull X.U_ab.ι) (4 * 2 ^ Module.finrank ℚ F)).picClass =
        ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull f).picClass ∧
      ∀ (k : RMLevelIndex P e (r * r * n)) (A : CommRingCat) (t : Spec A ⟶ X.U_ab.toScheme),
        New.LandsIn t (((levelCoordBundle C 0).pull X.U_ab.ι).opens k) →
        ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull f).IsHomogeneousCoords
          t (fun j ↦ augNullSec X j k A t) := by
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  let w := 4 * 2 ^ Module.finrank ℚ F
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have hL₀ : L₀.IsLinearSystem := (isLinearSystem_rmLevelCoordBundle P he hn hr hr1 i ιO C 0).pull _
  refine New.LineBundle.exists_picClass_eq_pull_hyperplane (𝟙 X.U_ab.toScheme) ?_ ?_
  · rintro (s | ⟨⟩)
    · exact isSection_pow (hL₀.isSection s) w
    · exact rmE0PointFn_isSection X
  · intro k K _ t ht; refine ⟨Sum.inl k, ?_⟩
    have h1 : L₀.transition k k (.of K) (t ≫ 𝟙 _) = 1 := L₀.transition_self k (.of K) (t ≫ 𝟙 _) ht
    change L₀.transition k k (.of K) (t ≫ 𝟙 _) ^ w ≠ 0; rw [h1, one_pow]; exact one_ne_zero

/-- Augmented theta-null morphism `X.U_ab.toScheme ⟶ ℙ^{T ⊕ Unit} ×_ℤ Spec O`. -/
def rmAugNullMap (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    X.U_ab.toScheme ⟶ ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of O) :=
  prod.lift (Classical.choose (exists_rmAugNullProj X)) (X.U_ab.ι ≫ C.scheme.hom)

theorem rmAugNullMap_snd (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    rmAugNullMap X ≫ prod.snd = X.U_ab.ι ≫ C.scheme.hom :=
  prod.lift_snd _ _

theorem rmAugNullMap_picClass (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    (lineBundlePow ((levelCoordBundle C 0).pull X.U_ab.ι) (4 * 2 ^ Module.finrank ℚ F)).picClass =
      (((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).pull
        (rmAugNullMap X)).picClass := by
  rw [← LineBundle.pull_comp, rmAugNullMap, prod.lift_fst]
  exact (Classical.choose_spec (exists_rmAugNullProj X)).1

theorem rmAugNullMap_isHomogeneousCoords (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (k : RMLevelIndex P e (r * r * n)) (A : CommRingCat) (t : Spec A ⟶ X.U_ab.toScheme)
    (ht : New.LandsIn t (((levelCoordBundle C 0).pull X.U_ab.ι).opens k)) :
    ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst).IsHomogeneousCoords
      (t ≫ rmAugNullMap X)
      (fun j ↦ match j with
        | Sum.inl s => ((levelCoordBundle C 0).pull X.U_ab.ι).transition k s A t ^
            (4 * 2 ^ Module.finrank ℚ F)
        | Sum.inr () => rmE0PointFn X k A t) := by
  rw [← IsHomogeneousCoords.pull_iff, ← LineBundle.pull_comp, rmAugNullMap, prod.lift_fst]
  have h := (Classical.choose_spec (exists_rmAugNullProj X)).2 k A t ht
  convert h using 2 with j
  cases j <;> rfl

theorem rmAugNullMap_comp_ηU (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) :
    X.ηU τ ≫ rmAugNullMap X = (rmAugNullCoordPoint P he hn hr hr1 ιO τ).left := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  let w := 4 * 2 ^ Module.finrank ℚ F
  have hL₀ : L₀.IsHomogeneousCoords (X.ηU τ) (fun s ↦ rmLevelThetaCoord P e n r τ s 0) := by
    rw [IsHomogeneousCoords.pull_iff, X.ηU_eq]
    simpa only [rmLevelLift_zero] using isHomogeneousCoords_rmLevelClosure_point P he hn hr hr1 i ιO C τ 0
  obtain ⟨k, htk⟩ := L₀.exists_landsIn (X.ηU τ)
  have hθk : rmLevelThetaCoord P e n r τ k 0 ≠ 0 :=
    isUnit_iff_ne_zero.mp ((hL₀.landsIn_iff_isUnit k).mp htk)
  have h_eq : (fun j : RMLevelIndex P e (r * r * n) ⊕ Unit ↦ match j with
      | Sum.inl s => L₀.transition k s (.of ℂ) (X.ηU τ) ^ w
      | Sum.inr () => rmE0PointFn X k (.of ℂ) (X.ηU τ)) =
      (rmLevelThetaCoord P e n r τ k 0 ^ w)⁻¹ • rmAugNullCoords P e n r τ := by
    ext j
    rcases j with s | ⟨⟩
    · simp only [Pi.smul_apply, smul_eq_mul, rmAugNullCoords,
        hL₀.transition_eq_mul_inverse hθk.isUnit s, Ring.inverse_eq_inv', mul_pow, inv_pow]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, rmAugNullCoords,
        rmE0PointFn_eval_complex X τ k htk, div_eq_mul_inv, w]
      ring
  have h_coords_lhs := rmAugNullMap_isHomogeneousCoords X k (.of ℂ) (X.ηU τ) htk
  rw [h_eq] at h_coords_lhs
  have h_coords_rhs := (rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ιO τ).smul
    (inv_ne_zero (pow_ne_zero w hθk)).isUnit
  have h_base : (X.ηU τ ≫ rmAugNullMap X) ≫ prod.snd = (rmAugNullCoordPoint P he hn hr hr1 ιO τ).left ≫ prod.snd := by
    rw [Category.assoc, rmAugNullMap_snd, ← Category.assoc, X.ηU_eq, (C.point τ).w, ← (rmAugNullCoordPoint P he hn hr hr1 ιO τ).w]; rfl
  exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords h_base h_coords_lhs h_coords_rhs (LineBundle.exists_landsIn _ _)

theorem isAmple_pullback_rmAugNullMap [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))] [IsNoetherianRing O]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (rmAugNullMap X)
      (lineBundleToClass
        ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n) ⊕ Unit)).pull prod.fst))).IsAmple := by
  rw [← lineBundleToClass_pull, ← newPicToLineBundleClass_picClass, ← rmAugNullMap_picClass,
    newPicToLineBundleClass_picClass, lineBundleToClass_lineBundlePow]
  exact (isAmple_thetaNullBundle X).pow (by positivity)

theorem rmAugNullMap_disjoint_rmAugCuspCharLocus [Fintype (RMLevelIndex P e (r * r * n))]
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    ∀ z : X.U_ab.toScheme, rmAugNullMap X z ∉ rmAugCuspCharLocus O (RMLevelIndex P e (r * r * n)) := by
  intro z hz_cusp
  let T := RMLevelIndex P e (r * r * n)
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  let K : Type := IsLocalRing.ResidueField (X.U_ab.toScheme.presheaf.stalk z)
  let p : Spec (.of K) ⟶ X.U_ab.toScheme := X.U_ab.toScheme.fromSpecResidueField z
  let x₀ : Spec (.of K) := IsLocalRing.closedPoint K
  have hpz : p x₀ = z := Scheme.fromSpecResidueField_apply z _
  have hL₀ : L₀.IsLinearSystem := (isLinearSystem_rmLevelCoordBundle P he hn hr hr1 i ιO C 0).pull _
  obtain ⟨k, hpk⟩ := L₀.exists_landsIn p
  have h_coords := IsHomogeneousCoords.pull_iff.1 (rmAugNullMap_isHomogeneousCoords X k (.of K) p hpk)
  have hL₀_coords := hL₀.isHomogeneousCoords_transition hpk
  have h_mem_iff (s : T) :
      (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ _) (rmAugNullMap X z) ∈
        (ProjSpace.hyperplaneBundle (T ⊕ Unit)).opens (Sum.inl s) ↔
      s ∈ rmThetaNullSupport C (X.U_ab.ι z) := by
    have hpt1 : (p ≫ rmAugNullMap X ≫ prod.fst) x₀ =
        (prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O) ⟶ _) (rmAugNullMap X z) := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hpz]
    rw [← hpt1, ← landsIn_iff_mem, ← Category.assoc, h_coords.landsIn_iff_isUnit (Sum.inl s)]
    dsimp only
    rw [isUnit_iff_ne_zero, pow_ne_zero_iff (by positivity), ← isUnit_iff_ne_zero, ← hL₀_coords.landsIn_iff_isUnit s, landsIn_iff_mem]
    change p x₀ ∈ X.U_ab.ι ⁻¹ᵁ (levelCoordBundle C 0).opens s ↔ X.U_ab.ι z ∈ (levelCoordBundle C 0).opens s
    rw [Scheme.Hom.mem_preimage, hpz]
  rcases hz_cusp with hz_star | hz_even
  · have hk_supp : k ∈ rmThetaNullSupport C (X.U_ab.ι z) := by
      change X.U_ab.ι z ∈ (levelCoordBundle C 0).opens k; rw [← hpz]; exact landsIn_iff_mem.1 hpk
    exact mem_rmAugStarClosed_not_mem_chart_inl hz_star k ((h_mem_iff k).2 hk_supp)
  · simp only [Set.mem_iUnion, exists_prop] at hz_even
    obtain ⟨H, hH, a, h_aug⟩ := hz_even
    have h_sub : rmThetaNullSupport C (X.U_ab.ι z) ⊆ a +ᵥ (H : Set T) := fun s hs ↦ by
      by_contra hns; exact augCuspCharClosed_not_mem_chart_inl_of_notMem h_aug hns ((h_mem_iff s).2 hs)
    obtain ⟨s, hs⟩ := exists_not_mem_add_of_subset_properCoset hH a h_sub
    obtain ⟨o, ho, -, hso⟩ := thetaNull_support_add_eq_univ_of_mem_U_ab X z.2 s
    exact hs o ho hso

theorem exists_rmAugNullMapToC0 (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    ∃ g : X.U_ab.toScheme ⟶ C0.scheme.left, g ≫ (C0.proj ()).left = rmAugNullMap X := by
  have : IsReduced X.U_ab.toScheme :=
    have : IsReduced C.scheme.left := C.isSeparatingFamily.1
    isReduced_of_isOpenImmersion X.U_ab.ι
  have : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
  refine New.exists_lift_of_dense_preimage (C0.proj ()).left (rmAugNullMap X) ?_
  have h_pt_eq : (C0.point X.τ₀).left ≫ (C0.proj ()).left = X.ηU X.τ₀ ≫ rmAugNullMap X := by
    rw [← Over.comp_left, C0.point_comp_proj, rmAugNullMap_comp_ηU]
  let c₀ : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  refine X.τ₀_dense.mono (Set.range_subset_iff.2 fun _ ↦ ?_)
  exact ⟨(C0.point X.τ₀).left c₀, by
    simpa [Scheme.Hom.comp_apply] using congrArg (fun f : Spec (.of ℂ) ⟶ _ ↦ f c₀) h_pt_eq⟩

/-- Lift of `rmAugNullMap X` across the closed immersion `(C0.proj ()).left` to `C0.scheme.left`. -/
def rmAugNullMapToC0 (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) : X.U_ab.toScheme ⟶ C0.scheme.left :=
  Classical.choose (exists_rmAugNullMapToC0 X C0)

theorem rmAugNullMapToC0_comp_proj (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    rmAugNullMapToC0 X C0 ≫ (C0.proj ()).left = rmAugNullMap X :=
  Classical.choose_spec (exists_rmAugNullMapToC0 X C0)

theorem rmAugNullMapToC0_comp_ηU (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) (τ : HilbertHalfSpace F) :
    X.ηU τ ≫ rmAugNullMapToC0 X C0 = (C0.point τ).left := by
  have : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
  refine (cancel_mono (C0.proj ()).left).1 ?_
  rw [Category.assoc, rmAugNullMapToC0_comp_proj, rmAugNullMap_comp_ηU,
    ← Over.comp_left, C0.point_comp_proj]

end AugNullMap

end Lib.HilbertModularForms.Geometry.Engine
