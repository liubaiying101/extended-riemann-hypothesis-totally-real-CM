module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxKernel8
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxVanishing
import Mathlib.AlgebraicGeometry.QuasiAffine
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange

/-!
# Field-Level `H¹(A, 𝒪_A)` Dimension for Abelian Schemes

Proves `dim_K H¹(A, 𝒪_A) = g` for an abelian scheme `A` of relative dimension `g` over a field
`K` (in all characteristics, including char `2`) by combining the upper bound
`AbelianH1FieldDimAuxVanishing.finrank_cohomology_one_abelian_field_le_aux` with the lower bound
`finrank_cohomology_one_abelian_field_ge` (via base change to `AlgebraicClosure K`, the finite
Mumford kernel subgroup scheme from `AuxKernel8`, and `AuxLowerBridge`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- Lower bound `g ≤ dim_K H¹(A, 𝒪_A)` for an abelian scheme `A` of dimension `g` over `Spec K`. -/
theorem finrank_cohomology_one_abelian_field_ge (K : Type u) [Field K]
    (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
    g ≤ Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) := by
  let : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
  let L := AlgebraicClosure K
  let fK : Spec (.of L) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let B : AbelianVariety L := (A.baseChange fK).toAbelianVariety
  let : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
  let : Module L (Cohomology (SheafOfModules.unit B.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule L B.toScheme (SheafOfModules.unit B.toScheme.ringCatSheaf) 1
  have _ : SmoothOfRelativeDimension g B.toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom fK))
  obtain ⟨U₀, hU₀, hz₀, H, _, ι, _, _, _, ℒ, hker, hinv⟩ :=
    exists_finite_mumfordKernel_of_algClosed L B
  have h_ge_L := finrank_cohomology_one_ge_of_finite_mumfordKernel L B g U₀ hU₀
    ⟨⟨B.zeroPoint, hz₀⟩⟩ H ι ℒ hker hinv
  let gPB : B.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom fK
  have Hpb : IsPullback gPB (B.toScheme ↘ Spec (.of L))
      (A.toScheme ↘ Spec (.of K)) fK := by
    change IsPullback (pullback.fst A.toOver.hom fK) (pullback.snd A.toOver.hom fK)
      A.toOver.hom fK
    exact IsPullback.of_hasPullback A.toOver.hom fK
  have _ : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have _ : QuasiSeparatedSpace A.toScheme := quasiSeparatedSpace_of_quasiSeparated A.toOver.hom
  have h_eq : Module.finrank L (Cohomology (SheafOfModules.unit B.toScheme.ringCatSheaf) 1) =
      Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
    (cohomologyBaseLinearEquivOfIso L (pullbackObjUnitIso gPB) 1).finrank_eq.symm.trans
      (finrank_cohomology_pullback_eq_of_isPullback Hpb
        (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)
  exact h_ge_L.trans_eq h_eq

/-- For an abelian scheme `A` of dimension `g` over `Spec K`, `H¹(A, 𝒪_A)` is `g`-dimensional
over `K`. -/
theorem finrank_cohomology_one_abelian_field (K : Type u) [Field K]
    (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
    Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) = g :=
  le_antisymm (finrank_cohomology_one_abelian_field_le_aux K A g)
    (finrank_cohomology_one_abelian_field_ge K A g)

end Lib.HilbertModularForms.Geometry.Crystalline
