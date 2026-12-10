module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspFiberFiniteness
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullAmple
import TauCeti.AlgebraicGeometry.LineBundle.FinitePullback

/-!
# Integrality of `X^lev` / `X_0` and Proper-Implies-Finite Criterion for `Θ₀`

Establishes:
- `isIntegral_rmLevelClosure` and `isIntegral_rmNullClosure` (from the dense single complex point
  `τ₀` of `exists_generic_rmHalfSpace`, directly unlocking TauCeti `Normalization/Finite`);
- `isProper_thetaNullProj_of_eq_preimage` and `isFinite_thetaNullProj_of_eq_preimage`: whenever an
  open `V ⊆ C0.scheme.left` satisfies `X.U_ab = π.left ⁻¹ᵁ V`, the restricted theta-null morphism
  `π.left.resLE V X.U_ab h.le : X.U_ab.toScheme ⟶ V.toScheme` is proper and **finite** (via
  `isAmple_pullback_thetaNullProj` and TauCeti's `Scheme.Hom.isFinite_of_isAmple_pullback`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ProjSpace TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The level-torsion closure `X^lev = C.scheme.left` is an integral scheme. -/
theorem isIntegral_rmLevelClosure {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [Countable O] {ιO : O →+* ℂ}
    (C : RMLevelClosure P he hn hr hr1 i ιO) :
    IsIntegral C.scheme.left := by
  obtain ⟨τ₀, _, hτ₀⟩ := exists_generic_rmHalfSpace P he hn hr hr1 i ιO C
  have : IrreducibleSpace C.scheme.left := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hτ₀.closure_range]
    have h_range :
        Set.range (fun _ : Unit ↦ (C.point τ₀).left (IsLocalRing.closedPoint ℂ)) =
          {(C.point τ₀).left (IsLocalRing.closedPoint ℂ)} := by
      ext x; simp
    rw [h_range]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced C.scheme.left

/-- The theta-null closure `X_0 = C0.scheme.left` is an integral scheme. -/
theorem isIntegral_rmNullClosure {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [Countable O] {ιO : O →+* ℂ}
    (C : RMLevelClosure P he hn hr hr1 i ιO)
    (C0 : RMNullClosure P he hn hr hr1 i ιO) :
    IsIntegral C0.scheme.left := by
  have : IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  obtain ⟨π, -, hpt⟩ := exists_thetaNullProjection 0 C C0
  have h_closure : closure (Set.range π.left) = Set.univ := by
    refine Set.eq_univ_of_subset (closure_mono ?_) C0.isSeparatingFamily.2.closure_range
    rintro _ ⟨τ, rfl⟩
    let pt : (Over.mk (Spec.map (CommRingCat.ofHom ιO))).left := IsLocalRing.closedPoint ℂ
    refine ⟨(C.point τ).left pt, ?_⟩
    have h_comp := congrArg (fun m ↦ m.left pt) (hpt τ)
    rwa [Over.comp_left, Scheme.Hom.comp_apply] at h_comp
  have : IrreducibleSpace C0.scheme.left := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← h_closure, ← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ C.scheme.left).image π.left
      π.left.continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced C0.scheme.left

/-- The projection `π.left : C.scheme.left ⟶ C0.scheme.left` is proper. -/
theorem isProper_thetaNullProjection {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (π : C.scheme ⟶ C0.scheme) :
    IsProper π.left := by
  have hC : IsProper C.scheme.hom :=
    (rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C).1
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have h_snd : IsProper
      (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O)) :=
    isProjEmbedding_projSpace.isProper
  let Z : Unit → Over (Spec (.of O)) := fun _ ↦
    Over.mk (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ Spec (.of O) ⟶ Spec (.of O))
  have h_iso : IsIso (Pi.π Z ()).left := by
    have : IsIso (Pi.π Z ()) :=
      ⟨⟨Pi.lift fun _ ↦ 𝟙 (Z ()), Pi.hom_ext _ _ fun u ↦ by cases u; simp, by simp⟩⟩
    infer_instance
  have h_proj : IsProper (C0.proj ()).left := by
    change IsProper (C0.incl ≫ Pi.π Z ()).left
    rw [Over.comp_left]
    infer_instance
  have hC0 : IsProper C0.scheme.hom := by
    rw [← Over.w (C0.proj ())]
    exact MorphismProperty.comp_mem @IsProper _ _ h_proj h_snd
  have h_comp : IsProper (π.left ≫ C0.scheme.hom) := by
    rwa [Over.w π]
  exact IsProper.of_comp π.left C0.scheme.hom

/-- Whenever `X.U_ab = π.left ⁻¹ᵁ V` for an open `V ⊆ C0.scheme.left`, the restricted theta-null
projection `X.U_ab.toScheme ⟶ V.toScheme` is proper. -/
theorem isProper_thetaNullProj_of_eq_preimage {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (π : C.scheme ⟶ C0.scheme) {V : C0.scheme.left.Opens}
    (hV : X.U_ab = π.left ⁻¹ᵁ V) :
    IsProper (π.left.resLE V X.U_ab hV.le) := by
  have : IsProper π.left := isProper_thetaNullProjection π
  exact (π.left.resLE_congr hV.le rfl hV (@IsProper)).mpr
    (by rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance)

/-- **Proper-implies-finite criterion for `Θ₀`**: whenever `X.U_ab = π.left ⁻¹ᵁ V`, the restricted
theta-null projection `X.U_ab.toScheme ⟶ V.toScheme` is **finite**. -/
theorem isFinite_thetaNullProj_of_eq_preimage {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    {V : C0.scheme.left.Opens} (hV : X.U_ab = π.left ⁻¹ᵁ V) :
    IsFinite (π.left.resLE V X.U_ab hV.le) := by
  have : IsProper (π.left.resLE V X.U_ab hV.le) :=
    isProper_thetaNullProj_of_eq_preimage X π hV
  have h_ample :
      (LineBundleClass.pullback (π.left.resLE V X.U_ab hV.le)
        (LineBundleClass.pullback V.ι
          (lineBundleToClass (((ProjSpace.hyperplaneBundle
            (RMLevelIndex P e (r * r * n))).pull prod.fst).pull (C0.proj ()).left)))).IsAmple := by
    rw [LineBundleClass.pullback_comp, Scheme.Hom.resLE_comp_ι]
    exact isAmple_pullback_thetaNullProj X hπ
  exact Scheme.Hom.isFinite_of_isAmple_pullback (π.left.resLE V X.U_ab hV.le) h_ample

/-- Specialized to `V = rmCuspLocusCompl C0`: once `X.U_ab = π.left ⁻¹ᵁ rmCuspLocusCompl C0`,
`Θ₀` is finite over the complement of the cusp candidate locus. -/
theorem isFinite_thetaNullProj_on_cuspCompl {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMNullClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {π : C.scheme ⟶ C0.scheme} (hπ : π ≫ C0.proj () = C.proj 0)
    (hV : X.U_ab = π.left ⁻¹ᵁ rmCuspLocusCompl C0) :
    IsFinite (π.left.resLE (rmCuspLocusCompl C0) X.U_ab hV.le) :=
  isFinite_thetaNullProj_of_eq_preimage X hπ hV

end Lib.HilbertModularForms.Geometry.Engine
