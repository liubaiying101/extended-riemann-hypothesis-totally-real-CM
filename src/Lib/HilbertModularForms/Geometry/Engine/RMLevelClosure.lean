module

public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.Tactic.Lemma

/-!
# Level-`r^i · r² n` RM Theta Closure and Single Generic Complex Point

Defines the concrete projective level-torsion points `rmLevelCoordPoint` using `rmLevelThetaCoord`
(defined on all of `HilbertHalfSpace F` via `exists_rmLevelThetaCoord_apply_ne_zero`), the
associated separated closures `RMLevelClosure` and `RMNullClosure`, proves projectivity,
holomorphicity of `τ ↦ rmLevelComplexPoint C τ` on `halfSpaceSet F`, and deduces existence of a
single generic complex point `τ₀ : HilbertHalfSpace F` dense in `C.scheme.left`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Projective point in `ProjSpace (RMLevelIndex P e (r² n)) ⨯ Spec O` attached to the level point
`ω : RMLevelIndex P e (r^i · r² n)` at `τ : HilbertHalfSpace F`. -/
def rmLevelCoordPoint (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) :
    Over.mk (Spec.map (CommRingCat.ofHom ι)) ⟶
      Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  have hnz := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ hr1
    (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)
  have hex := ProjSpace.exists_isHomogeneousCoords
    (v := fun s ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))
    (Spec.map (CommRingCat.ofHom ι)) (Classical.choose_spec hnz).isUnit
  Over.homMk (Classical.choose hex) (Classical.choose_spec hex).1

/-- Level-torsion projective closure `X_𝒫^{level}` of `rmLevelCoordPoint` over `Spec O`. -/
abbrev RMLevelClosure (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] : Type 1 :=
  LevelThetaClosure (rmLevelCoordPoint P he hn hr hr1 i ι)

/-- Separated theta-null projective closure `X_𝒫` (only `ω = 0`) over `Spec O`. -/
abbrev RMNullClosure (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ) : Type 1 :=
  ThetaNullClosure (fun (_ : Unit) τ ↦ rmLevelCoordPoint P he hn hr hr1 i ι 0 τ)

theorem rmLevelCoordPoint_isHomogeneousCoords (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (τ : HilbertHalfSpace F) :
    ((ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).IsHomogeneousCoords
      (rmLevelCoordPoint P he hn hr hr1 i ι ω τ).left
      (fun s ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) :=
  (Classical.choose_spec (ProjSpace.exists_isHomogeneousCoords
    (v := fun s ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))
    (Spec.map (CommRingCat.ofHom ι)) (Classical.choose_spec
      (exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ hr1
        (rmLevelLift P e (r ^ i * (r * r * n)) τ ω))).isUnit)).2

theorem isLinearSystem_rmLevelCoordBundle (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (C : RMLevelClosure P he hn hr hr1 i ι)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    (levelCoordBundle C ω).IsLinearSystem :=
  (isLinearSystem_hyperplaneBundle.pull _).pull _

theorem isHomogeneousCoords_rmLevelClosure_point (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (i : ℕ) {O : Type} [CommRing O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (C : RMLevelClosure P he hn hr hr1 i ι) (τ : HilbertHalfSpace F)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
    (levelCoordBundle C ω).IsHomogeneousCoords (C.point τ).left
      (fun s ↦ rmLevelThetaCoord P e n r τ s (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
  rw [levelCoordBundle, IsHomogeneousCoords.pull_iff, ← Over.comp_left, C.point_comp_proj]
  exact rmLevelCoordPoint_isHomogeneousCoords P he hn hr hr1 i ι ω τ

private lemma isProper_rmLevelClosure (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (C : RMLevelClosure P he hn hr hr1 i ι) :
    IsProper C.scheme.hom := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have h_fac : IsProper
      (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
    isProjEmbedding_projSpace.isProper
  let MProp : MorphismProperty Scheme.{0} := @IsProper
  let Q : ObjectProperty (Over (Spec (.of O))) := MorphismProperty.overObj MProp
  have : MProp.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Q.IsClosedUnderIsomorphisms :=
    inferInstanceAs <| (MProp.overObj (X := Spec (.of O))).IsClosedUnderIsomorphisms
  have : Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs <| (MProp.overObj (X := Spec (.of O))).IsClosedUnderLimitsOfShape _
  have : Q.IsClosedUnderBinaryProducts := by
    refine .mk' ?_
    rintro _ ⟨G, hG⟩
    have : HasLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)) :=
      Limits.hasLimit_of_iso (Limits.diagramIsoPair G)
    have h_pb := Over.isPullback_of_binaryFan_isLimit _
      (Limits.limit.isLimit (Limits.pair (G.obj ⟨.left⟩) (G.obj ⟨.right⟩)))
    have h_mem := MorphismProperty.comp_mem @IsProper _ _
      (MorphismProperty.of_isPullback h_pb (hG ⟨.left⟩)) (hG ⟨.right⟩)
    rw [Over.w] at h_mem
    exact Q.prop_of_iso (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair G)).symm h_mem
  have : Q.IsClosedUnderFiniteProducts := .mk'
  have h_prod : IsProper (∏ᶜ fun _ : RMLevelIndex P e (r ^ i * (r * r * n)) ↦
      Over.mk (prod.snd :
        ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O))).hom :=
    Q.prop_product fun _ ↦ h_fac
  rw [← C.incl.w]
  exact MorphismProperty.comp_mem @IsProper C.incl.left _ inferInstance h_prod

theorem isProjEmbedding_pi_rmLevelCoordBundle (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ)
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (C : RMLevelClosure P he hn hr hr1 i ι) :
    (LineBundle.pi (levelCoordBundle C)).IsProjEmbedding C.scheme.hom := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have : IsProper C.scheme.hom := isProper_rmLevelClosure P he hn hr hr1 i ι C
  exact isProjEmbedding_pi C.proj (fun _ ↦ isProjEmbedding_projSpace) C.hom_ext

theorem rmLevelClosure_proper_and_noetherian (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] [IsNoetherianRing O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (C : RMLevelClosure P he hn hr hr1 i ι) :
    IsProper C.scheme.hom ∧ IsLocallyNoetherian C.scheme.left := by
  have : IsProper C.scheme.hom := isProper_rmLevelClosure P he hn hr hr1 i ι C
  exact ⟨this, LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom⟩

theorem holomorphicAt_rmLevelClosure_point (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (C : RMLevelClosure P he hn hr hr1 i ι)
    {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
    HolomorphicAt
      (fun τ : InfinitePlace F → ℂ ↦ (C.point (fun w ↦ UpperHalfPlane.ofComplex (τ w))).left)
      τ₀ := by
  let := Fintype.ofFinite (RMLevelIndex P e (r ^ i * (r * r * n)))
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let u (τ : InfinitePlace F → ℂ) (ω : RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ :=
    (rmGaussFactor e (r * r * n) (fun w ↦ UpperHalfPlane.ofComplex (τ w))
      (rmLevelLift P e (r ^ i * (r * r * n)) (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω))⁻¹
  let coords (τ : InfinitePlace F → ℂ)
      (k : RMLevelIndex P e (r ^ i * (r * r * n)) → RMLevelIndex P e (r * r * n)) : ℂ :=
    ∏ ω, (u τ ω • fun s ↦ rmLevelThetaCoord P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) s
      (rmLevelLift P e (r ^ i * (r * r * n)) (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω)) (k ω)
  have h_analytic (k : RMLevelIndex P e (r ^ i * (r * r * n)) → RMLevelIndex P e (r * r * n)) :
      AnalyticAt ℂ (fun τ ↦ coords τ k) τ₀ :=
    Finset.analyticAt_fun_prod _ fun ω _ ↦
      rmLevelThetaCoord_levelLift_scaled_analyticAt_tau P he hn.pos.ne' (r ^ i * (r * r * n))
        ω (k ω) hτ₀
  refine .of_isHomogeneousCoords (isProjEmbedding_pi_rmLevelCoordBundle P he hn hr hr1 i ι C)
    h_analytic (Filter.Eventually.of_forall fun τ ↦ ?_) fun _ ↦ Over.w _
  dsimp only [coords]
  exact .pi fun ω ↦ (isHomogeneousCoords_rmLevelClosure_point P he hn hr hr1 i ι C
    (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω).smul
    (by unfold u rmGaussFactor; exact (inv_ne_zero (Complex.exp_ne_zero _)).isUnit)

theorem exists_generic_rmHalfSpace (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] [Countable O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (C : RMLevelClosure P he hn hr hr1 i ι) :
    ∃ τ₀ : HilbertHalfSpace F,
      (∀ τ : HilbertHalfSpace F,
        (C.point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
          (C.point τ).left (IsLocalRing.closedPoint ℂ)) ∧
      IsDenseFamily (fun _ : Unit ↦ (C.point τ₀).left) := by
  have : IsProper C.scheme.hom := isProper_rmLevelClosure P he hn hr hr1 i ι C
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member C.scheme.hom isOpen_halfSpaceSet
    isConnected_halfSpaceSet fun _ hτ ↦ holomorphicAt_rmLevelClosure_point P he hn hr hr1 i ι C hτ
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (τ : HilbertHalfSpace F) :
      (C.point τ₀).left (IsLocalRing.closedPoint ℂ) ⤳
        (C.point τ).left (IsLocalRing.closedPoint ℂ) := by
    have hτ_mem : (fun w ↦ (τ w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
    have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [τ₀, hτ_eq] using hb (fun w ↦ (τ w : ℂ)) hτ_mem
  exact ⟨τ₀, h_spec, C.isSeparatingFamily.2.of_specializes fun τ ↦ ⟨(), h_spec τ⟩⟩

end Lib.HilbertModularForms.Geometry.Engine
