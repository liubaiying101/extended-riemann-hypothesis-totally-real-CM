module

public import Lib.HilbertGalois.Carayol.CarayolFlatClosure
public import Lib.HilbertGalois.Carayol.CarayolUniversalFamily
import Lib.General.Geometry.SmoothnessCriterion
import Lib.PadicComparison.CrystallineFrobenius
import Lib.Shimura.CongruenceRelation.EichlerShimura

/-!
# Smoothness of relative dimension 1 at `w_u` and instantiation of `CarayolUniversalData`

Formalizes the Carayol deformation dimension count (`∑_τ p_τ q_τ = 1`, with zero deformation
parameters at all étale signature-`(0, 2)` places `τ ≠ τ₀` including `w_{v₀}`), cotangent
generation by a single differential (`New.Variety.exists_span_differentials`), and the canonical
instantiation `CarayolGoodReductionDatum.toUniversalData : CarayolUniversalData F E R` carrying
unramified and crystalline `ℓ`-adic cohomology on both the curve and Kuga–Sato `A^ν`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField ModuleCat.Algebra
open scoped NumberField TensorProduct

namespace Lib.HilbertGalois.Carayol

/-- Total deformation tangent dimension `∑_τ p_τ q_τ` of Carayol's PEL moduli problem. -/
def carayolTangentDim {F : Type*} [Field F] [NumberField F] (τ₀ : InfinitePlace F) : ℕ :=
  letI := Classical.decEq (InfinitePlace F)
  ∑ τ : InfinitePlace F, (carayolSig τ₀ τ).1 * (carayolSig τ₀ τ).2

/-- A flat projective Carayol closure datum that is smooth of relative dimension `1` and charted
over `Spec R` (e.g., over `𝓞_{E_d, (w_u)}` where `A[w_{v₀}^∞]` is étale and `A[w_u^∞]` has
signature `(1, 1)`). -/
structure CarayolGoodReductionDatum (F : Type) [Field F] [NumberField F]
    (E : Type) [Field E] [NumberField E] (R : Subalgebra (𝓞 E) E)
    extends CarayolFlatClosureDatum F E R where
  smooth_base : SmoothOfRelativeDimension 1 base.hom
  [charted_base : New.Variety.IsCharted base (CommRingCat.of R)]

attribute [instance] CarayolGoodReductionDatum.charted_base

/-- Canonical instantiation of `CarayolUniversalData F E R` from `CarayolGoodReductionDatum`. -/
def CarayolGoodReductionDatum.toUniversalData {F : Type} [Field F] [NumberField F]
    {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E}
    (G : CarayolGoodReductionDatum F E R) : CarayolUniversalData F E R where
  curve := G.base
  smooth_curve := G.smooth_base
  proper_curve := G.proper_base
  projective_curve := G.projective_base
  reduced_curve := G.reduced_base
  charted_curve := G.charted_base
  univAb := G.univAb
  isAbelian := G.isAbelian
  intAction := G.intAction
  smooth_univAb := G.smooth_univAb

section GoodReductionProperties

/-- Carayol's deformation tangent dimension is identically `1` (smooth curve moduli). -/
theorem carayolTangentDim_eq_one {F : Type*} [Field F] [NumberField F] (τ₀ : InfinitePlace F) :
    carayolTangentDim τ₀ = 1 := by
  simpa [carayolTangentDim] using carayolShimuraDim_eq_one τ₀

open scoped Classical in
/-- At every non-split real place `τ ≠ τ₀` (signature `(0, 2)`), the deformation contribution
`p_τ · q_τ` vanishes identically (corresponding to étale `p`-divisible group summands). -/
theorem carayolDeformationParam_etale_vanish {F : Type*} [Field F] [NumberField F]
    {τ₀ τ : InfinitePlace F} (hτ : τ ≠ τ₀) :
    (carayolSig τ₀ τ).1 * (carayolSig τ₀ τ).2 = 0 := by
  simp [carayolSig, hτ]

/-- When the relative cotangent space `k ⊗_B Ω[B⁄R]` at a point has dimension `≤ 1`, a single
regular function `z : B` has differential spanning `k ⊗_B Ω[B⁄R]`. -/
theorem exists_single_differential_span {R k : Type*} {B : Type} [CommRing R] [CommRing B]
    [Field k] [Algebra R B] [Algebra B k] [Algebra.FiniteType R B]
    (h_le : Module.finrank k (k ⊗[B] KaehlerDifferential R B) ≤ 1) :
    ∃ z : B, Submodule.span k
      {TensorProduct.mk B k (KaehlerDifferential R B) 1 (KaehlerDifferential.D R B z)} = ⊤ := by
  obtain ⟨z, hz⟩ := New.Variety.exists_span_differentials (d := 1) h_le
  refine ⟨z 0, ?_⟩
  simpa [Set.range_unique] using hz

variable {F : Type} [Field F] [NumberField F]
  {E : Type} [Field E] [NumberField E] {R : Subalgebra (𝓞 E) E}
  (G : CarayolGoodReductionDatum F E R)

/-- Away from `ℓ`, inertia at a good place `A` acts trivially on `H^n(M_Ω, ℚ_ℓ)` for
`M = G.toUniversalData.curve`. -/
theorem CarayolGoodReductionDatum.curve_unramified {ℓ p : ℕ} [New.ThePrime ℓ] [Fact p.Prime]
    [Algebra E New.Ω] {A : New.ClosurePlace}
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A)
    (hℓ : IsUnit (ℓ : A)) (hp : A.valuation p < 1) (n : ℕ)
    {g : Gal(New.Ω/E)} (hg : g ∈ New.inertiaGroup Gal(New.Ω/E) A) :
    New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
      Gal(New.Ω/E) G.toUniversalData.curve n g = 1 := by
  have : IsProper G.toUniversalData.curve.hom := G.proper_base
  have : New.Variety.IsCharted G.toUniversalData.curve (CommRingCat.of R) := G.charted_base
  exact New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia hR hℓ hp hg

/-- At a good place `A` above `ℓ`, `H^n(M_Ω, ℚ_ℓ)` is crystalline for `M = G.toUniversalData.curve`. -/
theorem CarayolGoodReductionDatum.curve_crystalline {ℓ : ℕ} [New.ThePrime ℓ]
    [Algebra E New.Ω] [IsNoetherianRing R]
    [New.Variety.IsCharted G.toUniversalData.curve (CommRingCat.of New.Ω)]
    {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding E A ℓ]
    (hR : ∀ r : CommRingCat.of R, algebraMap (CommRingCat.of R) New.Ω r ∈ A) (n : ℕ) :
    New.Period.IsCrystalline
      (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) (CommRingCat.of R) New.Ω
        (New.decompGroup Gal(New.Ω/E) A) G.toUniversalData.curve n) := by
  have : IsProper G.toUniversalData.curve.hom := G.proper_base
  have : New.Variety.IsCharted G.toUniversalData.curve (CommRingCat.of R) := G.charted_base
  exact (New.Variety.ellAdicCohom.isCrystalline_and_linearFrob_rel E hR n
    (W := G.toUniversalData.curve) (ι := Empty) Empty.elim Empty.elim Empty.elim Empty.elim
    (fun _ _ _ _ _ ↦ Fintype.sum_empty _) (fun i ↦ Empty.elim i)).1

/-- For any weight `w : QuatWeight F`, the Kuga–Sato variety `G.toUniversalData.kugaSatoForWeight w`
is smooth and proper over `Spec R`. -/
theorem CarayolGoodReductionDatum.kugaSato_smooth_and_proper (w : QuatWeight F) :
    Smooth (G.toUniversalData.kugaSatoForWeight w).hom ∧
    IsProper (G.toUniversalData.kugaSatoForWeight w).hom :=
  ⟨G.toUniversalData.kugaSatoForWeight_smooth w, G.toUniversalData.kugaSatoForWeight_isProper w⟩

end GoodReductionProperties

end Lib.HilbertGalois.Carayol
