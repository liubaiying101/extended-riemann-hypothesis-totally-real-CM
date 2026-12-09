module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugNullMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.CodimFrame.FiberClosed

/-!
# `FiniteClosedCovered` Property for the Augmented Cusp Locus

`finiteClosedCovered_rmAugCuspLocus`: the augmented cusp locus `rmAugCuspLocus C0` of a theta-null
closure `C0` is covered by closed subschemes of `C0.scheme.left` finite over `Spec O`
(from `exists_finite_closedImmersion_rmAugCuspCharLocus` and the closed immersion `C0.proj ()`).
Base-changed versions follow from `FiniteClosedCovered.baseChange`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The augmented cusp locus of `C0` is covered by closed subschemes finite over `Spec O`. -/
theorem finiteClosedCovered_rmAugCuspLocus {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    [Fintype (RMLevelIndex P e (r * r * n))]
    {O : Type} [CommRing O] {ι : O →+* ℂ}
    (C0 : RMAugNullClosure P he hn hr hr1 ι) :
    FiniteClosedCovered C0.scheme.hom (rmAugCuspLocus C0) := by
  have : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
  have h' : FiniteClosedCovered
      (prod.snd : New.ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of O) ⟶ _)
      (rmAugCuspCharLocus O (RMLevelIndex P e (r * r * n))) := by
    intro z hz
    obtain ⟨W, ι', h1, h2, h3⟩ :=
      exists_finite_closedImmersion_rmAugCuspCharLocus O (RMLevelIndex P e (r * r * n)) hz
    exact ⟨W, ι', h1, inferInstance, h3⟩
  have h := h'.preimage (C0.proj ()).left _
  have hw : (C0.proj ()).left ≫
      (prod.snd : New.ProjSpace (RMLevelIndex P e (r * r * n) ⊕ Unit) ⨯ Spec (.of O) ⟶ _) =
      C0.scheme.hom := Over.w (C0.proj ())
  rw [hw] at h
  exact h

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
