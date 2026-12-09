module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import Lib.HilbertModularForms.Geometry.Engine.OpenImmersionAmple
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-!
# Bridge Between `New.ProjSpace.hyperplaneBundle` and `Proj.twistingSheaf 1`

Identifies `lineBundleToModule (ProjSpace.hyperplaneBundle T)` with TauCeti's
`Proj.twistingSheaf (homogeneousSubmodule T ℤ) 1` via `twistingSheaf.chartIso` and
`nonempty_iso_lineBundleToModule_of_trivializations`, deducing ampleness of
`lineBundleToClass (ProjSpace.hyperplaneBundle T)` for finite `T`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open New New.LineBundle New.ProjSpace TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

/-- On `New.ProjSpace T`, TauCeti's twisting sheaf `𝒪(1)` is isomorphic to
`lineBundleToModule (ProjSpace.hyperplaneBundle T)`. -/
theorem nonempty_iso_twistingSheafOne_hyperplaneBundle (T : Type) :
    Nonempty ((projSpaceTwistingSheafOne T).obj ≅
      lineBundleToModule (ProjSpace.hyperplaneBundle T)) := by
  let _ := MvPolynomial.gradedAlgebra (R := ℤ) (σ := T)
  refine nonempty_iso_lineBundleToModule_of_trivializations (ProjSpace.hyperplaneBundle T)
    (projSpaceTwistingSheafOne T).obj
    (fun i ↦ Proj.twistingSheaf.chartIso 1 (MvPolynomial.X i)
      (ProjSpace.X_mem_homogeneousSubmodule i)
      ((ProjSpace.hyperplaneBundle T).opens i) le_rfl)
    fun i j ↦ ?_
  dsimp only [projSpaceTwistingSheafOne]
  erw [Proj.twistingSheaf.chartIso_hom_app_apply, Proj.twistingSheaf.chartIso_hom_app_apply]
  simp only [Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul,
    lineBundleTransSection_hyperplaneBundle]
  erw [Proj.twistingSheaf.res_chartGenerator, Proj.twistingSheaf.res_chartGenerator]
  refine Proj.twistingSheaf.ext fun x ↦ ?_
  erw [Proj.twistingSheaf.smul_apply, Proj.twistingSheaf.chartGenerator_apply,
    Proj.twistingSheaf.chartGenerator_apply]
  have hcoord : (((ProjSpace T).presheaf.map (homOfLE (inf_le_left :
      (ProjSpace.hyperplaneBundle T).opens i ⊓ (ProjSpace.hyperplaneBundle T).opens j ≤
      (ProjSpace.hyperplaneBundle T).opens i)).op (ProjSpace.coordSection i j)).val x).val =
      Localization.mk (MvPolynomial.X (R := ℤ) j ^ 1) ⟨MvPolynomial.X (R := ℤ) i ^ 1,
        fun h ↦ x.2.1 (x.1.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
  erw [hcoord, Localization.mk_mul]
  refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
  simp [mul_comm]

/-- `lineBundleToClass (ProjSpace.hyperplaneBundle T)` equals the `LineBundleClass` of `𝒪(1)`. -/
theorem lineBundleToClass_hyperplaneBundle (T : Type) :
    lineBundleToClass (ProjSpace.hyperplaneBundle T) =
      LineBundleClass.mk (projSpaceTwistingSheafOne T) :=
  LineBundleClass.mk_eq_mk_iff.mpr
    ((nonempty_iso_twistingSheafOne_hyperplaneBundle T).elim fun e ↦ ⟨e.symm⟩)

/-- `lineBundleToClass (ProjSpace.hyperplaneBundle T)` is ample on `New.ProjSpace T` for finite `T`. -/
theorem isAmple_hyperplaneBundle_projSpace (T : Type) [Finite T] :
    (lineBundleToClass (ProjSpace.hyperplaneBundle T)).IsAmple := by
  rw [lineBundleToClass_hyperplaneBundle]
  exact isAmple_projSpaceTwistingSheafOne T

end Lib.HilbertModularForms.Geometry.Engine
