module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolChern
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFramePullback
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolUnitCocyclePullback
import Mathlib.Tactic.Lemma

/-!
# The Canonical Chern Contraction `polChern` and Its Pullback Compatibility (Link 7b)

1. `PolTrivAtlas M`: local trivializations of `M` on a cover `W` together with an affine
   refinement `U`; `nonempty_polTrivAtlas`: existence for invertible `M` on a separated scheme.
2. `polChern R X M : PolDer R X →ₗ[R] H¹(X, 𝒪_X)`: the canonical Chern-class contraction;
   `polChern_eq_chernMap`: it is computed by any frame atlas.
3. `cechPullbackHom_polChern`: for an affine morphism `f : Y ⟶ X` over `Spec R` and `f`-related
   derivations `D`, `D'`, `f^* (polChern M D) = polChern (f^* M) D'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.SheafOfModules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

/-- Local trivializations of `M` on a cover `W`, with a refinement `U` of `W` by opens with affine
finite intersections. -/
structure PolTrivAtlas {X : Scheme.{u}} (M : X.Modules) where
  /-- Index type of the trivializing cover. -/
  κ : Type u
  /-- The trivializing cover. -/
  W : κ → X.Opens
  /-- The trivializations. -/
  t : ∀ k, SheafOfModules.unit (W k).toScheme.ringCatSheaf ≅ M.restrict (W k).ι
  /-- Index type of the affine refinement. -/
  ι : Type u
  /-- The affine refinement. -/
  U : ι → X.Opens
  hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)
  hcov : ⨆ i, U i = ⊤
  /-- The refinement map. -/
  τ : ι → κ
  hle : ∀ i, U i ≤ W (τ i)

namespace PolTrivAtlas

variable {X Y : Scheme.{u}} {M : X.Modules}

/-- The frame atlas of a trivialization atlas. -/
def toAtlas (𝔗 : PolTrivAtlas M) : PolAtlas M :=
  ⟨𝔗.ι, 𝔗.U, 𝔗.hU, 𝔗.hcov, (PolFrames.ofTriv 𝔗.t).comap 𝔗.τ 𝔗.hle⟩

/-- The pullback of a trivialization atlas along an affine morphism. -/
def pullback (𝔗 : PolTrivAtlas M) (f : Y ⟶ X) [IsAffineHom f] :
    PolTrivAtlas ((Scheme.Modules.pullback f).obj M) where
  κ := 𝔗.κ
  W k := f ⁻¹ᵁ 𝔗.W k
  t := PolFrames.pullbackTriv f 𝔗.t
  ι := 𝔗.ι
  U i := f ⁻¹ᵁ 𝔗.U i
  hU := f.isAffineOpen_finset_inf_preimage 𝔗.hU
  hcov := by rw [← Scheme.Hom.preimage_iSup, 𝔗.hcov, Scheme.Hom.preimage_top]
  τ := 𝔗.τ
  hle i := f.preimage_mono (𝔗.hle i)

lemma cocycle_pullback (𝔗 : PolTrivAtlas M) (f : Y ⟶ X) [IsAffineHom f] :
    (𝔗.pullback f).toAtlas.F.cocycle = 𝔗.toAtlas.F.cocycle.pullback f := by
  change ((PolFrames.ofTriv (PolFrames.pullbackTriv f 𝔗.t)).comap 𝔗.τ
      (fun i ↦ f.preimage_mono (𝔗.hle i))).cocycle =
    ((PolFrames.ofTriv 𝔗.t).comap 𝔗.τ 𝔗.hle).cocycle.pullback f
  rw [PolFrames.cocycle_comap, PolFrames.cocycle_comap, PolFrames.cocycle_ofTriv_pullbackTriv,
    UnitCocycle.comap_pullback]

end PolTrivAtlas

section Canonical

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
  [IsSeparated (X ↘ Spec (.of R))] (M : X.Modules)

include R in
/-- An invertible sheaf on a separated scheme has a trivialization atlas. -/
lemma nonempty_polTrivAtlas [hM : isInvertible X M] : Nonempty (PolTrivAtlas M) := by
  obtain ⟨κ, W, hW, e⟩ := isInvertible_iff_exists_isOpenCover.mp hM
  refine ⟨⟨κ, W, fun k ↦ (e k).some, {p : X.affineOpens × κ // p.1.1 ≤ W p.2},
    fun p ↦ p.1.1.1, affine_intersections_of_affine R X _ (fun p ↦ p.1.1.2), ?_,
    fun p ↦ p.1.2, fun p ↦ p.2⟩⟩
  refine top_unique fun x _ ↦ ?_
  obtain ⟨k, hk⟩ := hW.exists_mem x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hk (W k).isOpen
  exact Opens.mem_iSup.mpr ⟨⟨(⟨V, hV⟩, k), hVW⟩, hxV⟩

/-- The canonical Chern-class contraction `D ↦ D ⌟ c₁(M) ∈ H¹(X, 𝒪_X)` of an invertible sheaf `M`
on a separated scheme `X` over `Spec R`. -/
def polChern [isInvertible X M] :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) 1
    PolDer R X →ₗ[R] Cohomology (SheafOfModules.unit X.ringCatSheaf) 1 :=
  (Classical.choice (nonempty_polTrivAtlas R X M)).toAtlas.chernMap R

variable {X M} in
/-- `polChern` is computed by any frame atlas. -/
theorem polChern_eq_chernMap [isInvertible X M] (𝔄 : PolAtlas M) :
    polChern R X M = 𝔄.chernMap R :=
  PolAtlas.chernMap_eq R _ 𝔄

end Canonical

section Pullback

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))]
  [IsSeparated (Y ↘ Spec (.of R))]

/-- **Pullback compatibility of the Chern contraction.** For an affine morphism `f : Y ⟶ X` over
`Spec R`, an invertible sheaf `M` on `X` and `f`-related derivations `D` on `X`, `D'` on `Y`:
`f^* (D ⌟ c₁(M)) = D' ⌟ c₁(f^* M)` in `H¹(Y, 𝒪_Y)`. -/
theorem cechPullbackHom_polChern (f : Y ⟶ X) [f.IsOver (Spec (.of R))] [IsAffineHom f]
    (M : X.Modules) [isInvertible X M] (D : PolDer R X) (D' : PolDer R Y)
    (hD : PolDer.IsRelated f D D') :
    cechPullbackHom R f 1 (polChern R X M D) =
      polChern R Y ((Scheme.Modules.pullback f).obj M) D' := by
  obtain ⟨𝔗⟩ := nonempty_polTrivAtlas R X M
  rw [polChern_eq_chernMap R 𝔗.toAtlas, polChern_eq_chernMap R (𝔗.pullback f).toAtlas,
    cechPullbackHom_eq R f 𝔗.U (fun i ↦ f ⁻¹ᵁ 𝔗.U i) 𝔗.hU (𝔗.pullback f).hU 𝔗.hcov
      (𝔗.pullback f).hcov (UnitCocycle.refineHom id (fun _ ↦ le_rfl)) 1,
    PolAtlas.chernMap_apply, PolAtlas.chernMap_apply, 𝔗.cocycle_pullback f]
  dsimp only [cechPullbackAlong, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change cechCohomologyLinearEquiv R Y (fun i ↦ f ⁻¹ᵁ 𝔗.U i) _ _ 1 _ = _
  have h1 : (cechCohomologyLinearEquiv R X 𝔗.U 𝔗.hU 𝔗.hcov 1).symm
      (cechCohomologyLinearEquiv R X 𝔗.toAtlas.U 𝔗.toAtlas.hU 𝔗.toAtlas.hcov 1
        (dlogClass R 𝔗.toAtlas.F.cocycle D)) = dlogClass R 𝔗.toAtlas.F.cocycle D :=
    LinearEquiv.symm_apply_apply _ _
  refine congrArg (cechCohomologyLinearEquiv R Y (fun i ↦ f ⁻¹ᵁ 𝔗.U i) (𝔗.pullback f).hU
    (𝔗.pullback f).hcov 1) ?_
  refine (congrArg (fun z ↦ (HomologicalComplex.homologyMap (cechComplexMap
      (structureAlgPresheaf R Y ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
      (UnitCocycle.refineHom id (fun i ↦ le_refl (f ⁻¹ᵁ 𝔗.U i)))) 1).hom
      ((HomologicalComplex.homologyMap (cechPullbackChain R f 𝔗.U) 1).hom z)) h1).trans ?_
  exact (congrArg (fun z ↦ (HomologicalComplex.homologyMap (cechComplexMap
      (structureAlgPresheaf R Y ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
      (UnitCocycle.refineHom id (fun i ↦ le_refl (f ⁻¹ᵁ 𝔗.U i)))) 1).hom z)
    (UnitCocycle.homologyMap_cechPullbackChain_dlogClass f D D' hD 𝔗.toAtlas.F.cocycle)).trans
    (UnitCocycle.homologyMap_cechComplexMap_dlogClass D' (𝔗.toAtlas.F.cocycle.pullback f) id
      (fun i ↦ le_refl (f ⁻¹ᵁ 𝔗.U i)))

end Pullback

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
