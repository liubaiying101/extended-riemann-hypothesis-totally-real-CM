module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaBoundary
public import Lib.HilbertModularForms.Geometry.RMModuli.OpenAbelianLocus
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge

/-!
# Complex RM Theta-Null Projective Points and Separated Theta-Null Closure `X_𝒫(m, ζ)`

Turns the concrete RM theta-nulls `rmThetaNull P e n a τ` into complex points of
`ProjSpace (RMThetaIndex P e n) ⨯ Spec O`, proves existence and projectivity of the separated
theta-null closure `ThetaNullClosure` (`X_𝒫(m, ζ)`), lifts projections from `LevelThetaClosure`,
and verifies nonvanishing at the principal chart `0` near `i∞`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Complex upper half-space points where at least one canonical RM theta-null coordinate is nonzero. -/
abbrev RMThetaGoodPts (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ) : Type :=
  {τ : HilbertHalfSpace F // ∃ a : RMThetaIndex P e n, rmThetaNull P e n a τ ≠ 0}

/-- Projective point in `ProjSpace (RMThetaIndex P e n) ⨯ Spec O` defined by the complex RM
theta-null vector `(rmThetaNull P e n a τ)_a` over a ring embedding `ι : O →+* ℂ`. -/
def rmThetaNullPoint (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : RMThetaGoodPts P e n) :
    Over.mk (Spec.map (CommRingCat.ofHom ι)) ⟶
      Over.mk (prod.snd : ProjSpace (RMThetaIndex P e n) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  let a₀ := Classical.choose τ.2
  have ha₀ : IsUnit (rmThetaNull P e n a₀ τ.1) := (Classical.choose_spec τ.2).isUnit
  have hex := ProjSpace.exists_isHomogeneousCoords (v := fun a ↦ rmThetaNull P e n a τ.1)
    (Spec.map (CommRingCat.ofHom ι)) ha₀
  Over.homMk (Classical.choose hex) (Classical.choose_spec hex).1

/-- Projective point defined by the shifted theta values `(rmThetaCoord P e n τ a z)_a` whenever
at least one coordinate is nonzero. -/
def rmThetaEvalPoint (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : HilbertHalfSpace F) (z : RMComplexSpace F)
    (hz : ∃ a : RMThetaIndex P e n, rmThetaCoord P e n τ a z ≠ 0) :
    Over.mk (Spec.map (CommRingCat.ofHom ι)) ⟶
      Over.mk (prod.snd : ProjSpace (RMThetaIndex P e n) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
  let a₀ := Classical.choose hz
  have ha₀ : IsUnit (rmThetaCoord P e n τ a₀ z) := (Classical.choose_spec hz).isUnit
  have hex := ProjSpace.exists_isHomogeneousCoords (v := fun a ↦ rmThetaCoord P e n τ a z)
    (Spec.map (CommRingCat.ofHom ι)) ha₀
  Over.homMk (Classical.choose hex) (Classical.choose_spec hex).1

theorem nonempty_rmThetaGoodPts (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) :
    Nonempty (RMThetaGoodPts P e n) := by
  have : Filter.NeBot (atImInfty (F := F)) := by
    rw [atImInfty]
    refine Filter.comap_neBot fun t ht ↦ ?_
    obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp ht
    choose m hm using fun w ↦ Filter.mem_atTop_sets.mp (hT w)
    let z : HilbertHalfSpace F := fun w ↦
      ⟨((max (1 : ℝ) (m w) : ℝ) : ℂ) * Complex.I, by simp⟩
    exact ⟨z, hTS fun w _ ↦ hm w _ (by simp [z])⟩
  obtain ⟨τ, hτ⟩ := (eventually_rmThetaNull_zero_ne_zero P he hn).exists
  exact ⟨⟨τ, ⟨0, hτ⟩⟩⟩

theorem rmThetaNullPoint_isHomogeneousCoords (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : RMThetaGoodPts P e n) :
    ((ProjSpace.hyperplaneBundle (RMThetaIndex P e n)).pull prod.fst).IsHomogeneousCoords
      (rmThetaNullPoint P e n ι τ).left (fun a ↦ rmThetaNull P e n a τ.1) := by
  let a₀ := Classical.choose τ.2
  have ha₀ : IsUnit (rmThetaNull P e n a₀ τ.1) := (Classical.choose_spec τ.2).isUnit
  have hex := ProjSpace.exists_isHomogeneousCoords (v := fun a ↦ rmThetaNull P e n a τ.1)
    (Spec.map (CommRingCat.ofHom ι)) ha₀
  change ((ProjSpace.hyperplaneBundle (RMThetaIndex P e n)).pull prod.fst).IsHomogeneousCoords
    (Classical.choose hex) (fun a ↦ rmThetaNull P e n a τ.1)
  exact (Classical.choose_spec hex).2

theorem rmThetaEvalPoint_isHomogeneousCoords (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    {O : Type} [CommRing O] (ι : O →+* ℂ) (τ : HilbertHalfSpace F) (z : RMComplexSpace F)
    (hz : ∃ a : RMThetaIndex P e n, rmThetaCoord P e n τ a z ≠ 0) :
    ((ProjSpace.hyperplaneBundle (RMThetaIndex P e n)).pull prod.fst).IsHomogeneousCoords
      (rmThetaEvalPoint P e n ι τ z hz).left (fun a ↦ rmThetaCoord P e n τ a z) := by
  let a₀ := Classical.choose hz
  have ha₀ : IsUnit (rmThetaCoord P e n τ a₀ z) := (Classical.choose_spec hz).isUnit
  have hex := ProjSpace.exists_isHomogeneousCoords (v := fun a ↦ rmThetaCoord P e n τ a z)
    (Spec.map (CommRingCat.ofHom ι)) ha₀
  change ((ProjSpace.hyperplaneBundle (RMThetaIndex P e n)).pull prod.fst).IsHomogeneousCoords
    (Classical.choose hex) (fun a ↦ rmThetaCoord P e n τ a z)
  exact (Classical.choose_spec hex).2

theorem exists_rmThetaNullClosure_projective (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p : ℕ} {e : F} (he : IsOddPolChoice P p e) {n : ℕ} (hn : n ≠ 0)
    {O : Type} [CommRing O] [IsNoetherianRing O] (ι : O →+* ℂ) :
    ∃ C0 : ThetaNullClosure (fun (_ : Unit) (τ : RMThetaGoodPts P e n) ↦
        rmThetaNullPoint P e n ι τ),
      letI : C0.scheme.left.Over (Spec (.of O)) := ⟨C0.scheme.hom⟩
      C0.scheme.left.IsProjectiveOver O ∧ IsProper C0.scheme.hom ∧
        IsLocallyNoetherian C0.scheme.left := by
  let C0 : ThetaNullClosure (fun (_ : Unit) (τ : RMThetaGoodPts P e n) ↦
      rmThetaNullPoint P e n ι τ) := Classical.arbitrary _
  let Z : Unit → Over (Spec (.of O)) := fun _ ↦
    Over.mk (prod.snd : ProjSpace (RMThetaIndex P e n) ⨯ Spec (.of O) ⟶ Spec (.of O))
  have : IsIso (Pi.π Z ()) :=
    ⟨⟨Pi.lift fun _ ↦ 𝟙 (Z ()), Pi.hom_ext _ _ fun _ ↦ by simp, by simp⟩⟩
  have : IsClosedImmersion (C0.proj ()).left := by
    change IsClosedImmersion (C0.incl.left ≫ (Pi.π Z ()).left)
    infer_instance
  have : Finite (RMThetaIndex P e n) := finite_rmThetaIndex P he hn
  let : C0.scheme.left.Over (Spec (.of O)) := ⟨C0.scheme.hom⟩
  have : C0.scheme.left.IsProjectiveOver O :=
    isProjectiveOver_of_closed_in_projSpace_prod O (RMThetaIndex P e n)
      (C0.proj ()).left (C0.proj ()).w
  exact ⟨C0, inferInstance, Scheme.IsProjectiveOver.isProper O,
    isLocallyNoetherian_of_isProjectiveOver O⟩

theorem exists_unique_thetaNullProjection_from_level {O : Type} [CommRing O] (ι : O →+* ℂ)
    {L T B : Type} [Finite L] (ω0 : L)
    {levelPts : (ω : L) → B →
      (Over.mk (Spec.map (CommRingCat.ofHom ι)) ⟶
        Over.mk (prod.snd : ProjSpace T ⨯ Spec (.of O) ⟶ Spec (.of O)))}
    (C : LevelThetaClosure levelPts)
    (C0 : ThetaNullClosure (fun (_ : Unit) a ↦ levelPts ω0 a)) :
    ∃! Θ₀ : C.scheme ⟶ C0.scheme,
      Θ₀ ≫ C0.proj () = C.proj ω0 ∧ ∀ a : B, C.point a ≫ Θ₀ = C0.point a := by
  obtain ⟨Θ₀, h_proj, h_pt⟩ := exists_thetaNullProjection ω0 C C0
  refine ⟨Θ₀, ⟨h_proj, h_pt⟩, fun Θ₁ ⟨_, h₁⟩ ↦ ?_⟩
  exact thetaNullProjection_unique_of_separating C0 C.isSeparatingFamily
    fun a ↦ by simp [← Over.comp_left, h₁ a, h_pt a]

theorem eventually_rmThetaNullPoint_landsIn_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0)
    {O : Type} [CommRing O] (ι : O →+* ℂ) :
    ∀ᶠ τ in atImInfty, ∃ hτ : ∃ a, rmThetaNull P e n a τ ≠ 0,
      LandsIn (rmThetaNullPoint P e n ι ⟨τ, hτ⟩).left
        (((ProjSpace.hyperplaneBundle (RMThetaIndex P e n)).pull prod.fst).opens 0) := by
  filter_upwards [eventually_rmThetaNull_zero_ne_zero P he hn] with τ h0
  refine ⟨⟨0, h0⟩, ?_⟩
  exact ((rmThetaNullPoint_isHomogeneousCoords P e n ι ⟨τ, ⟨0, h0⟩⟩).landsIn_iff_isUnit 0).2
    h0.isUnit

end Lib.HilbertModularForms.Geometry.Engine
