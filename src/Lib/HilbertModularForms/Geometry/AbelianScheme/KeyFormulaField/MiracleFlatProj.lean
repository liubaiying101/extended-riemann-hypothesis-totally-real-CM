module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Normal

/-!
# Miracle Flatness for Finite Surjective Projections from Abelian Varieties to `ℙ^g`

Given a finite surjective `Spec L`-morphism `f : B.toScheme ⟶ Proj (Sym_L (Fin (g + 1) → L))`
from an abelian variety `B`, proves `Flat f`, `LocallyOfFinitePresentation f`, and hence that
`f_* E` is finite locally free on `ℙ^g_L` for every finite locally free sheaf `E` on `B`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

/-- A finite surjective `Spec L`-morphism `f : B.toScheme ⟶ ℙ^d_L` from an abelian variety `B` is
locally of finite presentation and flat (by Miracle Flatness, as `B` and `ℙ^d_L` are smooth over
`Spec L` and `f` is quasi-finite and dominant). -/
theorem locallyOfFinitePresentation_and_flat_of_isFinite_of_surjective {L : Type} [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) {d : ℕ}
    (f : B.toScheme ⟶ Proj (homogeneousSubmodule L (Fin (d + 1) → L)))
    (hf_over : f.IsOver (Spec (.of L))) [IsFinite f] [Surjective f] :
    LocallyOfFinitePresentation f ∧ Flat f := by
  let 𝒜 := homogeneousSubmodule L (Fin (d + 1) → L)
  have hf_lfp : LocallyOfFinitePresentation f := by
    have : LocallyOfFinitePresentation (f ≫ Proj 𝒜 ↘ Spec (.of L)) := by
      rw [hf_over.1]; exact inferInstanceAs (LocallyOfFinitePresentation B.toOver.hom)
    exact locallyOfFinitePresentation_of_comp f (Proj 𝒜 ↘ Spec (.of L))
  have : IsDominant f := ⟨f.surjective.denseRange⟩
  have : IsIntegral (Proj 𝒜) := TauCeti.SymmetricAlgebra.instIsIntegralProj L _
  have : LocallyQuasiFinite f := inferInstance
  have hf_flat : Flat f := by
    rw [Flat.iff_flat_stalkMap]
    intro x
    have hx : f.QuasiFiniteAt x := f.quasiFiniteAt x
    have : IsRegularLocalRing (B.toScheme.presheaf.stalk x) :=
      isRegularLocalRing_stalk_of_smooth B.toOver.hom x
    have : IsRegularLocalRing ((Proj 𝒜).presheaf.stalk (f.base x)) :=
      isRegularLocalRing_stalk_of_smooth (projToSpec L _) (f.base x)
    have hcm : Module.IsCohenMacaulay (B.toScheme.presheaf.stalk x) (B.toScheme.presheaf.stalk x) :=
      IsRegularLocalRing.isCohenMacaulay
    have hdim : ringKrullDim (B.toScheme.presheaf.stalk x) =
        ringKrullDim ((Proj 𝒜).presheaf.stalk (f.base x)) :=
      f.ringKrullDim_stalk_eq_of_quasiFiniteAt hx
    exact f.flat_stalkMap_of_isCohenMacaulay_of_quasiFiniteAt hx hcm hdim
  exact ⟨hf_lfp, hf_flat⟩

/-- Pushforward of any finite locally free sheaf on an abelian variety `B` along a finite
surjective `Spec L`-morphism `f : B.toScheme ⟶ ℙ^d_L` is finite locally free on `ℙ^d_L`. -/
theorem isFiniteLocallyFree_pushforward_of_isFinite_of_surjective {L : Type} [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) {d : ℕ}
    (f : B.toScheme ⟶ Proj (homogeneousSubmodule L (Fin (d + 1) → L)))
    (hf_over : f.IsOver (Spec (.of L))) [IsFinite f] [Surjective f]
    (E : B.toScheme.Modules) [E.IsQuasicoherent] (hE : Scheme.Modules.isFiniteLocallyFree B.toScheme E) :
    Scheme.Modules.isFiniteLocallyFree (Proj (homogeneousSubmodule L (Fin (d + 1) → L)))
      ((Scheme.Modules.pushforward f).obj E) := by
  obtain ⟨hf_lfp, hf_flat⟩ :=
    locallyOfFinitePresentation_and_flat_of_isFinite_of_surjective B f hf_over
  exact Scheme.Modules.isFiniteLocallyFree_pushforward f hE

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
