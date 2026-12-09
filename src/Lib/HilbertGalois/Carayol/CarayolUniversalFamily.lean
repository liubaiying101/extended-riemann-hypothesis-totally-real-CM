module

public import Lib.HilbertGalois.Carayol.CarayolModuliScheme
public import Lib.HilbertGalois.Carayol.KugaSatoBundle
import Lib.PadicComparison.CrystallineFrobenius
import Lib.Shimura.CongruenceRelation.EichlerShimura

/-!
# Universal `4g`-dimensional `B`-abelian scheme `A → M_{D, E_d}` and Kuga–Sato `A^ν`

Instantiates `CarayolIntegralCurve E R (carayolAbelianDim F)` from a `CarayolModuliCurveDatum`
equipped with its universal `4g`-dimensional `𝓞_E`-abelian scheme `A → M` (reusing
`New.IsAbelianScheme` and `New.ModuleObj` from `Lib.Shimura.AbelianScheme.Basic`), and derives
properness, smoothness, unramifiedness, and crystallinity of the Kuga–Sato fiber power
`A^ν` (`ν = ∑_τ (w.k τ - 2)`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField ModuleCat.Algebra
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

/-- Universal family datum over a smooth proper 1-dimensional Carayol Shimura curve `M`:
carries the universal `4g`-dimensional abelian scheme `A → M` with `𝓞 E`-endomorphisms. -/
structure CarayolUniversalData (F : Type) [Field F] [NumberField F]
    (E : Type) [Field E] [NumberField E] (R : Subalgebra (𝓞 E) E)
    extends CarayolModuliCurveDatum E R where
  /-- The universal abelian scheme `A → M`. -/
  univAb : Over curve.left
  /-- `A → M` is an abelian scheme. -/
  [isAbelian : New.IsAbelianScheme univAb]
  /-- `A → M` carries an `𝓞 E`-module action on `T`-points. -/
  [intAction : New.ModuleObj (𝓞 E) univAb]
  /-- `A → M` has relative dimension `4g = carayolAbelianDim F` (Audit B M2). -/
  smooth_univAb : SmoothOfRelativeDimension (carayolAbelianDim F) univAb.hom

attribute [instance] CarayolUniversalData.isAbelian CarayolUniversalData.intAction

/-- Canonical instantiation of `CarayolIntegralCurve E R (carayolAbelianDim F)` from
`CarayolUniversalData`. -/
def CarayolUniversalData.toIntegralCurve {F : Type} [Field F] [NumberField F]
    {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E}
    (U : CarayolUniversalData F E R) :
    CarayolIntegralCurve E R (carayolAbelianDim F) where
  curve := U.curve
  smooth_curve := U.smooth_curve
  proper_curve := U.proper_curve
  charted_curve := U.charted_curve
  univAb := U.univAb
  isAbelian := U.isAbelian
  smooth_univAb := U.smooth_univAb

/-- The Kuga–Sato variety `A^ν → Spec R` for a (possibly non-parallel) weight `w : QuatWeight F`,
with exponent `ν = kugaSatoExp w = ∑_τ (w.k τ - 2)`. -/
def CarayolUniversalData.kugaSatoForWeight {F : Type} [Field F] [NumberField F]
    {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E}
    (U : CarayolUniversalData F E R) (w : QuatWeight F) :
    Over (Spec (CommRingCat.of R)) :=
  U.toIntegralCurve.kugaSato (kugaSatoExp w)

section UniversalProperties

variable {F : Type} [Field F] [NumberField F]
  {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E}
  (U : CarayolUniversalData F E R)

/-- `U.kugaSatoForWeight w` is proper over `Spec R`. -/
theorem CarayolUniversalData.kugaSatoForWeight_isProper (w : QuatWeight F) :
    IsProper (U.kugaSatoForWeight w).hom :=
  U.toIntegralCurve.kugaSato_isProper (kugaSatoExp w)

/-- `U.kugaSatoForWeight w` is smooth over `Spec R`. -/
theorem CarayolUniversalData.kugaSatoForWeight_smooth (w : QuatWeight F) :
    Smooth (U.kugaSatoForWeight w).hom :=
  U.toIntegralCurve.kugaSato_smooth (kugaSatoExp w)

/-- For parallel weight `2` (`∀ τ, w.k τ = 2`), the Kuga–Sato variety `A^0` has the same
underlying scheme and structure morphism as the base curve `U.curve`. -/
theorem CarayolUniversalData.kugaSatoForWeight_weight_two {w : QuatWeight F}
    (hw : ∀ τ : InfinitePlace F, w.k τ = 2) :
    U.kugaSatoForWeight w = Over.mk (𝟙 U.curve.left ≫ U.curve.hom) := by
  dsimp [CarayolUniversalData.kugaSatoForWeight, CarayolIntegralCurve.kugaSato,
    CarayolUniversalData.toIntegralCurve]
  rw [(kugaSatoExp_eq_zero_of_weight_two hw).1]
  simp [kugaSatoFiberPower]

/-- Multiplication by any nonzero `m : ℕ` on the universal abelian scheme `U.univAb` is a
surjective additive endomorphism. -/
theorem CarayolUniversalData.nsmul_surjective_and_additive {m : ℕ} (hm : m ≠ 0) :
    Surjective (m • 𝟙 U.univAb).left ∧ New.IsAdditive (m • 𝟙 U.univAb) := by
  refine ⟨U.isAbelian.nsmul_surjective m hm, New.isAdditive_of_universal ?_⟩
  simp [New.comp_nsmul]

/-- Away from `ℓ`, inertia at any good place `A : New.ClosurePlace` (`R ⊆ A`, `ℓ` unit in `A`,
`p` in `A.nonunits`) acts trivially on `H^n((U.kugaSatoForWeight w)_Ω, ℚ_ℓ)` whenever the
Kuga–Sato variety is charted over `R`. -/
theorem CarayolUniversalData.kugaSato_unramified {ℓ p : ℕ} [New.ThePrime ℓ] [Fact p.Prime]
    [Algebra E New.Ω] (w : QuatWeight F)
    [New.Variety.IsCharted (U.kugaSatoForWeight w) (CommRingCat.of R)]
    {A : New.ClosurePlace}
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A)
    (hℓ : IsUnit (ℓ : A)) (hp : A.valuation p < 1) (n : ℕ)
    {g : Gal(New.Ω/E)} (hg : g ∈ New.inertiaGroup Gal(New.Ω/E) A) :
    New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
      Gal(New.Ω/E) (U.kugaSatoForWeight w) n g = 1 := by
  have : IsProper (U.kugaSatoForWeight w).hom := U.kugaSatoForWeight_isProper w
  exact New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia hR hℓ hp hg

/-- At a good place `A : New.ClosurePlace` above `ℓ` (`R` Noetherian, `R ⊆ A`, Kuga–Sato variety
charted over `R` and `New.Ω`), `H^n((U.kugaSatoForWeight w)_Ω, ℚ_ℓ)` is crystalline. -/
theorem CarayolUniversalData.kugaSato_crystalline {ℓ : ℕ} [New.ThePrime ℓ]
    [Algebra E New.Ω] [IsNoetherianRing R] (w : QuatWeight F)
    [New.Variety.IsCharted (U.kugaSatoForWeight w) (CommRingCat.of R)]
    [New.Variety.IsCharted (U.kugaSatoForWeight w) (CommRingCat.of New.Ω)]
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding E A ℓ]
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) (n : ℕ) :
    New.Period.IsCrystalline
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        (New.decompGroup Gal(New.Ω/E) A) (U.kugaSatoForWeight w) n) := by
  have : IsProper (U.kugaSatoForWeight w).hom := U.kugaSatoForWeight_isProper w
  exact (New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel E hR n
    (W := U.kugaSatoForWeight w) (ι := Empty) Empty.elim Empty.elim Empty.elim Empty.elim
    (fun _ _ _ _ _ ↦ Fintype.sum_empty _) (fun i ↦ Empty.elim i)).1

end UniversalProperties

end Lib.HilbertGalois.Carayol
