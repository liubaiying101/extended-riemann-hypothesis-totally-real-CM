module

public import Lib.HilbertGalois.Carayol.CarayolGoodReduction
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Lib.General.Geometry.PointsOfProperSchemes
import Lib.General.Geometry.SmoothnessCriterion

/-!
# Smooth 1-dimensional Shimura curve `M_{D, E_d}` and Kuga–Sato varieties `A^ν`

Combines `New.Variety.exists_landsIn_smoothOfRelativeDimension` (`d = 1`),
`New.Variety.HasAtlas.exists_isCharting`, `CarayolFlatClosureDatum`, `CarayolGoodReductionDatum`,
and `CarayolUniversalData` to assemble the smooth projective 1-dimensional charted Carayol Shimura
curve `M_{D, E_d} → Spec R` together with its universal `4g`-dimensional `𝒪_B`-abelian scheme
`A → M_{D, E_d}` and smooth proper Kuga–Sato varieties `A^ν → Spec R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section SmoothCurveAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Smoothness of relative dimension `1` from arcs + 1-parameter holomorphic immersions + tangent
bound `≤ 1`**: if `M → Spec R` (`R` Noetherian normal domain) is locally of finite type with every
point covered by an arc `Spec V ⟶ M` extending a 1-parameter holomorphic immersion whose
closed-point deformations have `finrank k T ≤ 1`, then `SmoothOfRelativeDimension 1 M.hom`. -/
theorem carayol_smoothOfRelativeDimension_one_of_arcs {R : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R]
    (M : Over (Spec (CommRingCat.of R))) [LocallyOfFiniteType M.hom]
    (emb : CommRingCat.of R ⟶ CommRingCat.of ℂ) (hemb : Function.Injective emb)
    (h_cover : ∀ s : M.left,
      ∃ (w₀ : Fin 1 → ℂ) (φ : (Fin 1 → ℂ) → (Spec (CommRingCat.of ℂ) ⟶ M.left))
        (V : ValuationSubring ℂ) (arc : Spec (CommRingCat.of V) ⟶ M.left)
        (k : Type) (_ : Field k) (ϑ : V →+* k) (_ : IsLocalHom ϑ),
        s ⤳ arc (closedPoint (CommRingCat.of V)) ∧
        New.IsHolomorphicImmersionAt φ w₀ ∧
        New.specMap V.subtype ≫ arc = φ w₀ ∧
        (∀ w : Fin 1 → ℂ, φ w ≫ M.hom = Spec.map emb) ∧
        (∀ᶠ w : Fin 1 → ℂ in nhds w₀, φ w₀ (closedPoint ℂ) ⤳ φ w (closedPoint ℂ)) ∧
        (∀ (T : ModuleCat k) (τ : Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k T))) ⟶ M.left),
          let t := New.specMap ϑ ≫ arc
          New.Variety.sqZeroReduction k (Module.Dual k T) ≫ τ = t →
          τ ≫ M.hom = New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k T))) ≫ t ≫ M.hom →
          (∀ l : T,
            New.specMap (TrivSqZeroExt.map (Module.Dual.eval k T l)).toRingHom ≫ τ =
              New.specMap (algebraMap k (TrivSqZeroExt k k)) ≫ t →
            l = 0) →
          Module.finrank k T ≤ 1)) :
    SmoothOfRelativeDimension 1 M.hom := by
  have h_loc : ∀ s : M.left, ∃ U : M.left.Opens, s ∈ U ∧
      SmoothOfRelativeDimension 1 (U.ι ≫ M.hom) := by
    intro s
    obtain ⟨w₀, φ, V, arc, k, _, ϑ, _, hs_spec, h_imm, h_ext, h_over, h_spec, h_tan⟩ := h_cover s
    obtain ⟨U, hU_lands, hU_smooth⟩ :=
      New.Variety.exists_landsIn_smoothOfRelativeDimension (d := 1) M.hom h_imm h_ext h_over hemb
        h_spec h_tan
    have h_arc_mem : arc (closedPoint (CommRingCat.of V)) ∈ U :=
      New.landsIn_iff_mem.1 hU_lands
    exact ⟨U, hs_spec.mem_open U.isOpen h_arc_mem, hU_smooth⟩
  choose U hU_mem hU_smooth using h_loc
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  exact IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension.{0} 1) U
    (top_le_iff.mp fun s _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hU_mem s⟩) hU_smooth

/-- Every smooth proper `1`-dimensional scheme `M → Spec R` over a Noetherian ring `R` admits a
finite étale atlas of dimension `1`, hence `New.Variety.IsCharted M (CommRingCat.of R)` via
`PointsOfProperSchemes` + `New.Variety.HasAtlas.exists_isCharting`. -/
theorem carayol_isCharted_of_smooth_proper {R : Type} [CommRing R] [IsNoetherianRing R]
    (M : Over (Spec (CommRingCat.of R)))
    [IsProper M.hom] (hsmooth : SmoothOfRelativeDimension 1 M.hom) :
    New.Variety.IsCharted M (CommRingCat.of R) :=
  ⟨New.Variety.HasAtlas.exists_isCharting (New.Variety.hasAtlas_algPointsOf 1)⟩

/-- **Wave `3C-2` End-to-End Assembly**: from a `CarayolFlatClosureDatum F E_d R` over a
Noetherian normal good-reduction ring `R ⊆ E_d` whose base satisfies `SmoothOfRelativeDimension 1`,
produces a `CarayolGoodReductionDatum F E_d R` together with `CarayolUniversalData F E_d R` whose
Kuga–Sato variety `A^ν → Spec R` is smooth and proper for every weight `w : QuatWeight F`. -/
theorem exists_carayol_goodReductionDatum_and_kugaSato {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)} [IsNoetherianRing R]
    (C : CarayolFlatClosureDatum F (cmCompositum F d) R)
    (hsmooth : SmoothOfRelativeDimension 1 C.base.hom) :
    ∃ G : CarayolGoodReductionDatum F (cmCompositum F d) R,
      G.toCarayolFlatClosureDatum = C ∧
      ∀ w : QuatWeight F,
        Smooth (G.toUniversalData.kugaSatoForWeight w).hom ∧
        IsProper (G.toUniversalData.kugaSatoForWeight w).hom := by
  let _ := ‹NumberField.IsTotallyReal F›
  let G : CarayolGoodReductionDatum F (cmCompositum F d) R :=
    { toCarayolFlatClosureDatum := C
      smooth_base := hsmooth
      charted_base := carayol_isCharted_of_smooth_proper C.base hsmooth }
  exact ⟨G, rfl, fun w ↦ G.kugaSato_smooth_and_proper w⟩

end SmoothCurveAssembly

end Lib.HilbertGalois.Carayol
