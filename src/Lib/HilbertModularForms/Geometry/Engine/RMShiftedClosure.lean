module

public import Lib.HilbertModularForms.Geometry.Engine.RMOddPolTwoTorsionIso
public import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionShift
import Lib.Adelic.Hecke.ClassSums
import Lib.HilbertModularForms.Geometry.Engine.RMLevelCoordBasics
import Lib.HilbertModularForms.Geometry.Engine.RMShiftedRiemannAux
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Tactic.Lemma

/-!
# Shifted Symmetric-Bundle Theta Closure `C♯`

Constructs the concrete projective closure `RMShiftedLevelClosure` (`C♯ ⊆ ∏_ω (ℙ^T ⨯ Spec O)`)
of all `2 ^ (2 * g)` symmetric theta characteristics `(τ, δ)`, proves properness, Noetherianity,
existence of a finite dense complex family `δ ↦ (τ₀, δ)`, closed embedding `C ↪ C♯`, and
factorization of `rmTranslateLevelMap : A_U[2] ⟶ Π` through `C♯`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Projective point in `ProjSpace (RMLevelIndex P e (r² n)) ⨯ Spec O` attached to level point `ω`
and shifted symmetric characteristic `(τ, δ) : HilbertHalfSpace F × RMTwoTorsionIndex P`. -/
def rmShiftedCoordPoint (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (p : HilbertHalfSpace F × RMTwoTorsionIndex P) :
    Over.mk (Spec.map (CommRingCat.ofHom ι)) ⟶
      Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  have hnz := exists_rmShiftedThetaCoord_ne_zero P he hn hr hr1 p.1 p.2
    (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω)
  have hex := ProjSpace.exists_isHomogeneousCoords
    (v := fun s ↦ rmShiftedThetaCoord P e n r p.1 p.2 s
      (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω))
    (Spec.map (CommRingCat.ofHom ι)) (Classical.choose_spec hnz).isUnit
  Over.homMk (Classical.choose hex) (Classical.choose_spec hex).1

/-- Full shifted level-torsion projective closure `C♯ ⊆ ∏_ω (ℙ^T ⨯ Spec O)` over all `2^(2g)`
symmetric theta characteristics `δ : RMTwoTorsionIndex P`. -/
abbrev RMShiftedLevelClosure (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] : Type 1 :=
  LevelThetaClosure (rmShiftedCoordPoint P he hn hr hr1 i ι)

private lemma isProper_over_pi {S : Scheme.{0}} {J : Type} [Finite J] (X : J → Over S)
    (hX : ∀ j, IsProper (X j).hom) : IsProper (∏ᶜ X).hom := by
  let MProp : MorphismProperty Scheme.{0} := @IsProper
  let Q : ObjectProperty (Over S) := MorphismProperty.overObj MProp
  have : MProp.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : Q.IsClosedUnderIsomorphisms :=
    inferInstanceAs <| (MProp.overObj (X := S)).IsClosedUnderIsomorphisms
  have : Q.IsClosedUnderLimitsOfShape (Discrete PEmpty.{1}) :=
    inferInstanceAs <| (MProp.overObj (X := S)).IsClosedUnderLimitsOfShape _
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
  exact Q.prop_product hX

theorem rmShiftedLevelClosure_proper_and_noetherian (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (i : ℕ) {O : Type} [CommRing O] [IsNoetherianRing O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (Csh : RMShiftedLevelClosure P he hn hr hr1 i ι) :
    IsProper Csh.scheme.hom ∧ IsLocallyNoetherian Csh.scheme.left := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have h_prod := isProper_over_pi (fun _ : RMLevelIndex P e (r ^ i * (r * r * n)) ↦
    Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)))
    fun _ ↦ isProjEmbedding_projSpace.isProper
  have h_prop : IsProper Csh.scheme.hom := by
    rw [← Csh.incl.w]
    exact MorphismProperty.comp_mem @IsProper Csh.incl.left _ inferInstance h_prod
  exact ⟨h_prop, LocallyOfFiniteType.isLocallyNoetherian Csh.scheme.hom⟩

private lemma rmShiftedCoordPoint_isHomogeneousCoords (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (i : ℕ) {O : Type} [CommRing O] (ι : O →+* ℂ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (p : HilbertHalfSpace F × RMTwoTorsionIndex P) :
    ((hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).IsHomogeneousCoords
      (rmShiftedCoordPoint P he hn hr hr1 i ι ω p).left
      (fun s ↦ rmShiftedThetaCoord P e n r p.1 p.2 s
        (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω)) :=
  (Classical.choose_spec (ProjSpace.exists_isHomogeneousCoords
    (v := fun s ↦ rmShiftedThetaCoord P e n r p.1 p.2 s
      (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω))
    (Spec.map (CommRingCat.ofHom ι)) (Classical.choose_spec
      (exists_rmShiftedThetaCoord_ne_zero P he hn hr hr1 p.1 p.2
        (rmLevelLift P e (r ^ i * (r * r * n)) p.1 ω))).isUnit)).2

theorem exists_dense_family_rmShiftedLevelClosure (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (i : ℕ) {O : Type} [CommRing O] [Countable O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (Csh : RMShiftedLevelClosure P he hn hr hr1 i ι) :
    ∃ τ₀ : HilbertHalfSpace F,
      IsDenseFamily (fun δ : RMTwoTorsionIndex P ↦ (Csh.point (τ₀, δ)).left) := by
  let := Fintype.ofFinite (RMLevelIndex P e (r ^ i * (r * r * n)))
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P
  have h_prod_O := isProper_over_pi (fun _ : RMLevelIndex P e (r ^ i * (r * r * n)) ↦
    Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)))
    fun _ ↦ isProjEmbedding_projSpace.isProper
  have h_prop_Csh : IsProper Csh.scheme.hom := by
    rw [← Csh.incl.w]
    exact MorphismProperty.comp_mem @IsProper Csh.incl.left _ inferInstance h_prod_O
  have h_emb : (LineBundle.pi (levelCoordBundle Csh)).IsProjEmbedding Csh.scheme.hom :=
    isProjEmbedding_pi Csh.proj (fun _ ↦ isProjEmbedding_projSpace) Csh.hom_ext
  have : HasProjEmbedding Csh.scheme.hom := ⟨h_emb⟩
  have h_hol (δ : RMTwoTorsionIndex P) {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
      HolomorphicAt (fun τ : InfinitePlace F → ℂ ↦
        (Csh.point (fun w ↦ UpperHalfPlane.ofComplex (τ w), δ)).left) τ₀ := by
    let M := r ^ i * (r * r * n)
    let xω (ω : RMLevelIndex P e M) : Fin 2 → F := open Classical in
      ![if ω.1 = 0 then 0 else rmThetaLift P e M ω.1,
        if ω.2 = 0 then 0 else rmDualLift1 P e M ω.2]
    let yδ : Fin 2 → F := open Classical in
      if δ = 0 then 0 else
        ![(Quotient.out δ.1 : rmHalfIdeal0 F).1, (Quotient.out δ.2 : rmHalfIdeal1 P).1]
    have hyδ (τ' : HilbertHalfSpace F) : rmTwoTorsionLift P τ' δ = rmPeriodMap τ' yδ := by
      dsimp only [rmTwoTorsionLift, yδ]
      split_ifs <;> simp
    let u (τ : InfinitePlace F → ℂ) (ω : RMLevelIndex P e M) : ℂ :=
      let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
      Complex.exp (rmAutomorphyForm e (r * r * n) hτ (rmTwoTorsionLift P hτ δ)
        (rmLevelLift P e M hτ ω)) *
        (rmGaussFactor e (r * r * n) hτ
          (rmLevelLift P e M hτ ω + rmTwoTorsionLift P hτ δ))⁻¹
    let coords (τ : InfinitePlace F → ℂ)
        (k : RMLevelIndex P e M → RMLevelIndex P e (r * r * n)) : ℂ :=
      ∏ ω, (u τ ω • fun s ↦ rmShiftedThetaCoord P e n r
        (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ s
        (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω)) (k ω)
    have h_analytic (k : RMLevelIndex P e M → RMLevelIndex P e (r * r * n)) :
        AnalyticAt ℂ (fun τ ↦ coords τ k) τ₀ := by
      refine Finset.analyticAt_fun_prod _ fun ω _ ↦ ?_
      have heq : (fun τ : InfinitePlace F → ℂ ↦
          (u τ ω • fun s ↦ rmShiftedThetaCoord P e n r
            (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ s
            (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω)) (k ω)) =
          fun τ : InfinitePlace F → ℂ ↦
            let hτ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w)
            (rmGaussFactor e (r * r * n) hτ (rmPeriodMap hτ (xω ω + yδ)))⁻¹ *
              rmLevelThetaCoord P e n r hτ (k ω) (rmPeriodMap hτ (xω ω + yδ)) := by
        ext τ
        have hsum_pm : rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω +
            rmTwoTorsionLift P (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ =
            rmPeriodMap (fun w ↦ UpperHalfPlane.ofComplex (τ w)) (xω ω + yδ) := by
          rw [map_add, hyδ]; rfl
        simp only [u, Pi.smul_apply, smul_eq_mul, rmShiftedThetaCoord, Complex.exp_neg]
        rw [hsum_pm]
        have hnz : Complex.exp (rmAutomorphyForm e (r * r * n)
            (fun w ↦ UpperHalfPlane.ofComplex (τ w))
            (rmTwoTorsionLift P (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ)
            (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω)) ≠ 0 :=
          Complex.exp_ne_zero _
        field_simp [hnz]
      rw [heq]
      exact rmLevelThetaCoord_scaled_analyticAt_tau P he hn.pos.ne' (k ω) (xω ω + yδ) hτ₀
    refine .of_isHomogeneousCoords h_emb h_analytic (Filter.Eventually.of_forall fun τ ↦ ?_)
      fun _ ↦ Over.w _
    refine .pi fun ω ↦ ?_
    have hc_pt : (levelCoordBundle Csh ω).IsHomogeneousCoords
        (Csh.point (fun w ↦ UpperHalfPlane.ofComplex (τ w), δ)).left
        (fun s ↦ rmShiftedThetaCoord P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) δ s
          (rmLevelLift P e M (fun w ↦ UpperHalfPlane.ofComplex (τ w)) ω)) := by
      rw [levelCoordBundle, IsHomogeneousCoords.pull_iff, ← Over.comp_left, Csh.point_comp_proj]
      exact rmShiftedCoordPoint_isHomogeneousCoords P he hn hr hr1 i ι ω _
    exact hc_pt.smul ((mul_ne_zero (Complex.exp_ne_zero _)
      (inv_ne_zero (Complex.exp_ne_zero _))).isUnit)
  let W : Over (Spec (.of O)) := ∏ᶜ fun _ : RMTwoTorsionIndex P ↦ Csh.scheme
  have : IsProper W.hom := isProper_over_pi _ fun _ ↦ h_prop_Csh
  let φ (τ : InfinitePlace F → ℂ) : Spec (.of ℂ) ⟶ W.left :=
    (Pi.lift fun δ : RMTwoTorsionIndex P ↦
      Csh.point (fun w ↦ UpperHalfPlane.ofComplex (τ w), δ)).left
  have h_prod_hol {τ₀ : InfinitePlace F → ℂ} (hτ₀ : τ₀ ∈ halfSpaceSet F) :
      HolomorphicAt φ τ₀ :=
    HasGermAt.of_jointly_mono (Pi.π fun _ : RMTwoTorsionIndex P ↦ Csh.scheme)
      (Pi.hom_ext _ _)
      (fun δ ↦ by simpa only [φ, ← Over.comp_left, Pi.lift_comp_π] using h_hol δ hτ₀)
      fun _ ↦ Over.w _
  obtain ⟨b, -, hb⟩ := Variety.exists_generic_member W.hom isOpen_halfSpaceSet
    isConnected_halfSpaceSet fun _ hτ ↦ h_prod_hol hτ
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (b w)
  have h_spec (p : HilbertHalfSpace F × RMTwoTorsionIndex P) :
      (Csh.point (τ₀, p.2)).left (IsLocalRing.closedPoint ℂ) ⤳
        (Csh.point p).left (IsLocalRing.closedPoint ℂ) := by
    have hp_mem : (fun w ↦ (p.1 w : ℂ)) ∈ halfSpaceSet F := fun w ↦ (p.1 w).im_pos
    have hp_eq : (fun w ↦ UpperHalfPlane.ofComplex (p.1 w : ℂ)) = p.1 :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (p.1 w).im_pos
    have h1 := (hb (fun w ↦ (p.1 w : ℂ)) hp_mem).map
      (Pi.π (fun _ : RMTwoTorsionIndex P ↦ Csh.scheme) p.2).left.continuous
    have hπ (τ' : HilbertHalfSpace F) :
        (Pi.π (fun _ : RMTwoTorsionIndex P ↦ Csh.scheme) p.2).left
          ((Pi.lift fun δ ↦ Csh.point (τ', δ)).left (IsLocalRing.closedPoint ℂ)) =
        (Csh.point (τ', p.2)).left (IsLocalRing.closedPoint ℂ) := by
      calc _ = ((Pi.lift fun δ ↦ Csh.point (τ', δ)).left ≫
            (Pi.π (fun _ : RMTwoTorsionIndex P ↦ Csh.scheme) p.2).left)
              (IsLocalRing.closedPoint ℂ) := rfl
        _ = (Csh.point (τ', p.2)).left (IsLocalRing.closedPoint ℂ) := by
          rw [← Over.comp_left, Pi.lift_comp_π]
    dsimp only [φ] at h1
    rwa [hπ τ₀, hp_eq, hπ p.1] at h1
  exact ⟨τ₀, Csh.isSeparatingFamily.2.of_specializes (η := fun δ ↦ (Csh.point (τ₀, δ)).left)
    fun p ↦ ⟨p.2, h_spec p⟩⟩

theorem exists_closedImmersion_rmLevelClosure_rmShifted (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (i : ℕ) {O : Type} [CommRing O] (ι : O →+* ℂ)
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (C : RMLevelClosure P he hn hr hr1 i ι) (Csh : RMShiftedLevelClosure P he hn hr hr1 i ι) :
    ∃ j : C.scheme ⟶ Csh.scheme, IsClosedImmersion j.left ∧ j ≫ Csh.incl = C.incl := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have h_pt_eq (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e (r ^ i * (r * r * n))) :
      rmShiftedCoordPoint P he hn hr hr1 i ι ω (τ, 0) =
        rmLevelCoordPoint P he hn hr hr1 i ι ω τ := by
    refine Over.OverMorphism.ext (isProjEmbedding_projSpace.eq_of_isHomogeneousCoords
      (((rmShiftedCoordPoint P he hn hr hr1 i ι ω (τ, 0)).w).trans
        (rmLevelCoordPoint P he hn hr hr1 i ι ω τ).w.symm) ?_
      (rmLevelCoordPoint_isHomogeneousCoords P he hn hr hr1 i ι ω τ)
      (LineBundle.exists_landsIn _ _))
    simpa only [rmShiftedThetaCoord_zero_shift] using
      rmShiftedCoordPoint_isHomogeneousCoords P he hn hr hr1 i ι ω (τ, 0)
  have h_incl_eq (τ : HilbertHalfSpace F) : C.point τ ≫ C.incl = Csh.point (τ, 0) ≫ Csh.incl :=
    (C.point_incl τ).trans ((Pi.hom_ext _ _ fun ω ↦ by simp [h_pt_eq]).trans (Csh.point_incl (τ, 0)).symm)
  have : IsReduced C.scheme.left := C.isSeparatingFamily.1
  obtain ⟨j_left, hj⟩ := New.exists_lift_of_dense_preimage Csh.incl.left C.incl.left <|
    C.isSeparatingFamily.2.mono <| Set.range_subset_iff.2 fun τ ↦
      ⟨(Csh.point (τ, 0)).left (IsLocalRing.closedPoint ℂ),
        congrArg (fun f ↦ f.left (IsLocalRing.closedPoint ℂ)) (h_incl_eq τ).symm⟩
  let j : C.scheme ⟶ Csh.scheme := Over.homMk j_left (by rw [← Csh.incl.w, ← Category.assoc, hj, C.incl.w])
  have h_prop : IsProper (j.left ≫ Csh.incl.left) := by
    change IsProper (j_left ≫ Csh.incl.left); rw [hj]; infer_instance
  have h_cl : IsClosedImmersion j.left :=
    (IsClosedImmersion.iff_isProper_and_mono j.left).2
      ⟨IsProper.of_comp j.left Csh.incl.left, mono_of_mono_fac hj⟩
  exact ⟨j, h_cl, Over.OverMorphism.ext hj⟩

theorem exists_rmTranslateLevelMap_factors_rmShifted (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr1 : 1 < r) (i : ℕ) [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] (ι : O →+* ℂ)
    {C : RMLevelClosure P he hn hr hr1 i ι} (X : RMConcreteFamily P he hn hr hr1 i ι C)
    (Csh : RMShiftedLevelClosure P he hn hr hr1 i ι) :
    ∃ φ : Over.mk ((rmTwoTorsion X).structureMap ≫ X.U_ab.ι ≫ C.scheme.hom) ⟶ Csh.scheme,
      φ ≫ Csh.incl = rmTranslateLevelMap X := by
  obtain ⟨hred, I, pts, hpts_dense, hpts_over⟩ := rmTwoTorsion_isReduced_and_dense X
  have : IsReduced (rmTwoTorsion X).carrier := hred
  have : Finite (RMLevelIndex P e (r * r * n)) := inferInstance
  let M := r ^ i * (r * r * n)
  have h_mem (j : I) :
      (rmTranslateLevelMap X).left (pts j (IsLocalRing.closedPoint ℂ)) ∈ Set.range Csh.incl.left := by
    obtain ⟨τ, hτ⟩ := hpts_over j
    let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
    let yT : (Over.map (X.ηU τ)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ (rmTwoTorsion X).toOver :=
      Over.homMk (pts j) (by simp [hτ])
    let yA : (Over.map (X.ηU τ)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ X.A_U := yT ≫ rmTwoTorsionι X
    obtain ⟨v, hv⟩ := (X.u τ).surjective (gbc.pointEquiv.symm yA)
    have hv' : gbc.pointEquiv ((X.u τ).expMap v) =
        Over.homMk (pts j ≫ (rmTwoTorsionι X).left) (by rw [Category.assoc, Over.w]; exact hτ) := by
      rw [hv, gbc.pointEquiv.apply_symm_apply]; exact Over.OverMorphism.ext rfl
    have h2yA : (2 : ℕ) • yA = 0 := by
      dsimp [yA]
      rw [← comp_nsmul, rmTwoTorsionι_two_smul, AddMonObj.comp_zero]
    have h2v : (2 : ℕ) • v ∈ rmLattice P τ := by
      rw [← X.u_lattice τ, (X.u τ).eq_zero_iff, map_nsmul]
      apply gbc.pointEquiv.injective
      rw [map_nsmul, LinearEquiv.map_zero, hv, gbc.pointEquiv.apply_symm_apply, h2yA]
    obtain ⟨δ, hl⟩ := exists_rmTwoTorsionLift_sub_mem P τ h2v
    let l := v - rmTwoTorsionLift P τ δ
    have hv_eq : v = rmTwoTorsionLift P τ δ + l := by dsimp [l]; abel
    have h_comp (ω : RMLevelIndex P e M) :
        pts j ≫ (rmTranslateCoordMap X ω).left =
          (rmShiftedCoordPoint P he hn hr hr1 i ι ω (τ, δ)).left := by
      have h_tr := rmTranslateCoordMap_isHomogeneousCoords X ω τ (pts j) hτ hv'
      have h_sh := rmShiftedCoordPoint_isHomogeneousCoords P he hn hr hr1 i ι ω (τ, δ)
      let B := rmAutomorphyForm e (r * r * n) τ
      let zω := rmLevelLift P e M τ ω
      let c₁ : ℂ := rmMultiplier e (r * r * n) τ l *
        Complex.exp (B l (zω + rmTwoTorsionLift P τ δ) + B l l / 2)
      let c₂ : ℂ := Complex.exp (B (rmTwoTorsionLift P τ δ) zω)
      have h_scale : (fun s ↦ rmLevelThetaCoord P e n r τ s (zω + v)) =
          (c₁ * c₂) • fun s ↦ rmShiftedThetaCoord P e n r τ δ s zω := by
        ext s
        have h_add := New.apply_add_of_mem_thetaSpace
          (rmLevelThetaCoord_mem_rmThetaSpace P he hn hr τ s) hl (zω + rmTwoTorsionLift P τ δ)
        rw [show zω + v = zω + rmTwoTorsionLift P τ δ + l by rw [hv_eq, add_assoc], h_add]
        simp only [Pi.smul_apply, smul_eq_mul, rmShiftedThetaCoord, c₁, c₂, B, zω]
        have h_exp1 : Complex.exp (rmAutomorphyForm e (r * r * n) τ (rmTwoTorsionLift P τ δ)
              (rmLevelLift P e M τ ω)) *
            Complex.exp (-rmAutomorphyForm e (r * r * n) τ (rmTwoTorsionLift P τ δ)
              (rmLevelLift P e M τ ω)) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        calc _ = rmMultiplier e (r * r * n) τ l *
              Complex.exp (rmAutomorphyForm e (r * r * n) τ l
                (rmLevelLift P e M τ ω + rmTwoTorsionLift P τ δ) +
                rmAutomorphyForm e (r * r * n) τ l l / 2) *
              (Complex.exp (rmAutomorphyForm e (r * r * n) τ (rmTwoTorsionLift P τ δ)
                (rmLevelLift P e M τ ω)) *
              Complex.exp (-rmAutomorphyForm e (r * r * n) τ (rmTwoTorsionLift P τ δ)
                (rmLevelLift P e M τ ω))) *
              rmLevelThetaCoord P e n r τ s (rmLevelLift P e M τ ω + rmTwoTorsionLift P τ δ) := by
                rw [h_exp1, mul_one]
          _ = _ := by ring
      have h_unit : IsUnit (c₁ * c₂) :=
        mul_ne_zero (mul_ne_zero (by simp [rmMultiplier])
          (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _) |>.isUnit
      have h_base : (pts j ≫ (rmTranslateCoordMap X ω).left) ≫ prod.snd =
          (rmShiftedCoordPoint P he hn hr hr1 i ι ω (τ, δ)).left ≫ prod.snd := by
        calc (pts j ≫ (rmTranslateCoordMap X ω).left) ≫ prod.snd
            = pts j ≫ ((rmTranslateCoordMap X ω).left ≫ (Over.mk prod.snd).hom) :=
                Category.assoc _ _ _
          _ = pts j ≫ ((rmTwoTorsion X).structureMap ≫ X.U_ab.ι ≫ C.scheme.hom) := by
                rw [(rmTranslateCoordMap X ω).w]; rfl
          _ = Spec.map (CommRingCat.ofHom ι) := by
                rw [← Category.assoc, hτ, ← Category.assoc, X.ηU_eq]; exact (C.point τ).w
          _ = (rmShiftedCoordPoint P he hn hr hr1 i ι ω (τ, δ)).left ≫ prod.snd :=
                (rmShiftedCoordPoint P he hn hr hr1 i ι ω (τ, δ)).w.symm
      exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords h_base h_tr
        (h_scale ▸ h_sh.smul h_unit) (LineBundle.exists_landsIn _ _)
    have h_over : pts j ≫ (rmTwoTorsion X).structureMap ≫ X.U_ab.ι ≫ C.scheme.hom =
        Spec.map (CommRingCat.ofHom ι) := by
      rw [← Category.assoc, hτ, ← Category.assoc, X.ηU_eq]; exact (C.point τ).w
    let pt_O : Over.mk (Spec.map (CommRingCat.ofHom ι)) ⟶
        Over.mk ((rmTwoTorsion X).structureMap ≫ X.U_ab.ι ≫ C.scheme.hom) := Over.homMk (pts j) h_over
    have h_lift_eq : pt_O ≫ rmTranslateLevelMap X = Csh.point (τ, δ) ≫ Csh.incl :=
      Pi.hom_ext _ _ fun ω ↦ Over.OverMorphism.ext (by
        simp [rmTranslateLevelMap, pt_O, Csh.point_incl, h_comp])
    exact ⟨(Csh.point (τ, δ)).left (IsLocalRing.closedPoint ℂ),
      congrArg (fun f ↦ f (IsLocalRing.closedPoint ℂ)) (congrArg Over.Hom.left h_lift_eq).symm⟩
  let : IsReduced (Over.mk ((rmTwoTorsion X).structureMap ≫ X.U_ab.ι ≫ C.scheme.hom)).left := hred
  obtain ⟨φ_left, hφ⟩ := New.exists_lift_of_dense_preimage Csh.incl.left (rmTranslateLevelMap X).left
    (hpts_dense.mono (Set.range_subset_iff.2 h_mem))
  refine ⟨Over.homMk φ_left (by rw [← Csh.incl.w, reassoc_of% hφ, (rmTranslateLevelMap X).w]),
    Over.OverMorphism.ext hφ⟩

end Lib.HilbertModularForms.Geometry.Engine
