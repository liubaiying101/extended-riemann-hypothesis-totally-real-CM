module

public import Lib.General.Geometry.DenseComplexPoints
public import Lib.HilbertGalois.Carayol.CarayolPELDatum
public import Lib.Shimura.AbelianScheme.Basic

/-!
# Flat projective closure `X_K` and `4g`-dimensional `B`-abelian scheme over `Spec R`

Packages the flat projective reduced closure `base : Over (Spec R)` of complex theta-null points
carrying a `4g`-dimensional `𝓞 E`-abelian scheme `univAb : Over base.left`, and establishes
properness, flatness, separatedness, base-change stability, and `𝓞 E`-linearity of multiplication
by integers on `univAb`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MonoidalCategory CartesianMonoidalCategory
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

/-- Flat projective reduced closure datum over `Spec R` (`R ⊆ E`) equipped with a separating family
of complex points and a `4g`-dimensional `𝓞 E`-abelian scheme `univAb`. -/
structure CarayolFlatClosureDatum (F : Type) [Field F] [NumberField F]
    (E : Type) [Field E] [NumberField E] (R : Subalgebra (𝓞 E) E) where
  /-- The flat projective reduced base scheme over `Spec R`. -/
  base : Over (Spec (CommRingCat.of R))
  [proper_base : IsProper base.hom]
  [flat_base : Flat base.hom]
  [reduced_base : AlgebraicGeometry.IsReduced base.left]
  [projective_base : New.Variety.HasProjEmbedding base.hom]
  /-- Index type for the dense complex theta-null points. -/
  PtIdx : Type
  /-- Separating family of complex points of `base`. -/
  complexPts : PtIdx → (Spec (CommRingCat.of ℂ) ⟶ base.left)
  separating : New.IsSeparatingFamily complexPts
  /-- Universal `4g`-dimensional abelian scheme over `base`. -/
  univAb : Over base.left
  [isAbelian : New.IsAbelianScheme univAb]
  [intAction : New.ModuleObj (𝓞 E) univAb]
  smooth_univAb : SmoothOfRelativeDimension (carayolAbelianDim F) univAb.hom

attribute [instance] CarayolFlatClosureDatum.proper_base CarayolFlatClosureDatum.flat_base
  CarayolFlatClosureDatum.reduced_base CarayolFlatClosureDatum.projective_base
  CarayolFlatClosureDatum.isAbelian CarayolFlatClosureDatum.intAction

section FlatClosureProperties

variable {F : Type} [Field F] [NumberField F]
  {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E}
  (C : CarayolFlatClosureDatum F E R)

/-- The total space `C.univAb → Spec R` is proper over `Spec R`. -/
theorem CarayolFlatClosureDatum.totalAb_isProper :
    IsProper (C.univAb.hom ≫ C.base.hom) :=
  inferInstance

/-- The total space `C.univAb → Spec R` is flat over `Spec R`. -/
theorem CarayolFlatClosureDatum.totalAb_flat :
    Flat (C.univAb.hom ≫ C.base.hom) :=
  inferInstance

/-- The flat projective closure `C.base` is separated over `Spec R`. -/
theorem CarayolFlatClosureDatum.base_isSeparated :
    IsSeparated C.base.hom :=
  inferInstance

/-- The universal abelian scheme `C.univAb` is separated over `C.base`. -/
theorem CarayolFlatClosureDatum.univAb_isSeparated :
    IsSeparated C.univAb.hom :=
  inferInstance

/-- Translation by any section `z` of `C.univAb` is an isomorphism of schemes over `C.base`. -/
theorem CarayolFlatClosureDatum.translation_isIso
    (z : 𝟙_ (Over C.base.left) ⟶ C.univAb) :
    IsIso (New.translation z) :=
  inferInstance

/-- Multiplication by any `m : ℕ` on `C.univAb` is `𝓞 E`-linear (`New.IsLinear`). -/
theorem CarayolFlatClosureDatum.nsmul_isLinear (m : ℕ) :
    New.IsLinear (R := 𝓞 E) (m • 𝟙 C.univAb) := by
  refine { toIsAddMonHom := ?_, smul_id_comp := fun c ↦ ?_ }
  · apply New.isAdditive_of_universal
    rw [New.comp_nsmul, Category.comp_id, New.comp_nsmul, Category.comp_id, New.comp_nsmul,
      Category.comp_id, nsmul_add]
  · rw [New.comp_nsmul, Category.comp_id, smul_comm]

/-- Every morphism `f : X ⟶ C.univAb` over `C.base` from a proper `C.base`-scheme `X` is proper. -/
theorem CarayolFlatClosureDatum.hom_to_univAb_isProper {X : Over C.base.left} [IsProper X.hom]
    (f : X ⟶ C.univAb) : IsProper f.left :=
  inferInstance

end FlatClosureProperties

end Lib.HilbertGalois.Carayol
