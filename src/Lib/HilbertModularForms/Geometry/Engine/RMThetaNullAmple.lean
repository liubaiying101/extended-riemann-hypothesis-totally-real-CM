module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import Lib.HilbertModularForms.Geometry.Engine.HyperplaneBundleBridge
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullPicCube

/-!
# Ampleness of the Theta-Null Line Bundle `Θ₀^* 𝒪(1)` on `U_ab`

Combines:
- `isAmple_hyperplaneBundle_projSpace`, `isAffineHom_projSpace_fst`, and `lineBundleToClass_pull`
  to show every `New.LineBundle.IsProjEmbedding` over `Spec O` has ample `lineBundleToClass`;
- `isProjEmbedding_pi_rmLevelCoordBundle` and `isAmple_pullback_of_isOpenImmersion` to show the
  Segre bundle `LineBundle.pi (levelCoordBundle C)` is ample on `X.U_ab.toScheme`;
- the Cube Lemma `rm_pi_levelCoordBundle_pow_eq_thetaNull` and `LineBundleClass.IsAmple.of_pow`
  to prove unconditionally that `Θ₀^* 𝒪(1)` is ample on `X.U_ab.toScheme` at all primes (including
  `p = 2` and `p ∣ d_F`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Any `New.LineBundle.IsProjEmbedding` over an affine base `Spec O` with finite index set has
ample `lineBundleToClass`. -/
theorem isAmple_of_isProjEmbedding {X : Scheme.{0}} {ι O : Type} [Finite ι] [CommRing O]
    {L : LineBundle X ι} {s : X ⟶ Spec (CommRingCat.of O)} (hL : L.IsProjEmbedding s) :
    (lineBundleToClass L).IsAmple := by
  obtain ⟨j, hj_closed, _, hj_pull⟩ := hL.exists_isClosedImmersion
  have : IsAffineHom (prod.fst : ProjSpace ι ⨯ Spec (CommRingCat.of O) ⟶ ProjSpace ι) :=
    isAffineHom_projSpace_fst ι O
  rw [← hj_pull, lineBundleToClass_pull, lineBundleToClass_pull]
  exact ((isAmple_hyperplaneBundle_projSpace ι).pullback prod.fst).pullback j

/-- The Segre bundle `LineBundle.pi (levelCoordBundle C)` is ample on `C.scheme.left`. -/
theorem isAmple_pi_levelCoordBundle {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    (C : RMLevelClosure P he hn hr hr1 i ιO) :
    (lineBundleToClass (LineBundle.pi (levelCoordBundle C))).IsAmple :=
  isAmple_of_isProjEmbedding (isProjEmbedding_pi_rmLevelCoordBundle P he hn hr hr1 i ιO C)

/-- The Segre bundle restricted to `X.U_ab` is ample whenever `O` is Noetherian. -/
theorem isAmple_pi_levelCoordBundle_U_ab {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    (lineBundleToClass ((LineBundle.pi (levelCoordBundle C)).pull X.U_ab.ι)).IsAmple := by
  have hC_amp := isAmple_pi_levelCoordBundle C
  have : CompactSpace C.scheme.left := hC_amp.compactSpace
  have : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).2
  have : IsNoetherian C.scheme.left := ⟨⟩
  have : TopologicalSpace.NoetherianSpace X.U_ab.toScheme :=
    X.U_ab.ι.isOpenEmbedding.isInducing.noetherianSpace
  rw [lineBundleToClass_pull]
  exact isAmple_pullback_of_isOpenImmersion X.U_ab.ι hC_amp

/-- **Unconditional ampleness of the theta-null bundle on `U_ab`** (valid at all primes, including
`p = 2` and `p ∣ d_F`): `levelCoordBundle C 0` restricted to `X.U_ab` is ample. -/
theorem isAmple_thetaNullBundle {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    (lineBundleToClass ((levelCoordBundle C 0).pull X.U_ab.ι)).IsAmple := by
  let K : ℕ := Fintype.card (RMLevelIndex P e (r ^ i * (r * r * n)))
  have hK : 0 < K := Fintype.card_pos_iff.mpr ⟨0⟩
  have h_pic := congrArg (fun c ↦ newPicToLineBundleClass X.U_ab.toScheme (Multiplicative.ofAdd c))
    (rm_pi_levelCoordBundle_pow_eq_thetaNull X)
  simp only [newPicToLineBundleClass_nsmul, newPicToLineBundleClass_picClass] at h_pic
  have h_pow : (lineBundleToClass ((levelCoordBundle C 0).pull X.U_ab.ι) ^ (2 * K * K)).IsAmple := by
    rw [← h_pic]
    exact (isAmple_pi_levelCoordBundle_U_ab X).pow (by positivity)
  exact h_pow.of_pow (by positivity)

/-- Pullback form of `isAmple_thetaNullBundle` along the theta-null projection `Θ₀ = X.U_ab.ι ≫ π.left`:
the pullback of `𝒪_{X_0}(1)` along `Θ₀` is ample on `X.U_ab.toScheme`. -/
theorem isAmple_pullback_thetaNullProj {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0) :
    (LineBundleClass.pullback (X.U_ab.ι ≫ π.left)
      (lineBundleToClass (((ProjSpace.hyperplaneBundle
        (RMLevelIndex P e (r * r * n))).pull prod.fst).pull (C0.proj ()).left))).IsAmple := by
  rw [← lineBundleToClass_pull, ← LineBundle.pull_comp, Category.assoc, ← Over.comp_left, hπ,
    LineBundle.pull_comp]
  exact isAmple_thetaNullBundle X

end Lib.HilbertModularForms.Geometry.Engine
