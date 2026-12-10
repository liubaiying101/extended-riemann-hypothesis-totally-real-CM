module

public import Lib.General.Geometry.EtaleCharts
public import Lib.General.Geometry.LineBundles
public import Lib.HilbertGalois.Carayol.HeckeCorrespondence
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Lib.Cohomology.Etale.ProperFunctors
import Lib.General.Geometry.GaloisCovers
import Lib.General.Geometry.PointsOfProperSchemes
import Mathlib.Tactic.TypeStar

/-!
# Galois covering chartedness over `Ω`, `π₁^*` injectivity & canonical correspondence operators

Applies `New.Variety.IsGaloisCovering.smoothOfRelativeDimension_baseChange` (`GaloisCovers.lean`)
and `New.Variety.ellAdicCohom.transfer` (`ProperFunctors.lean`, 100% PEL-free!) to Carayol Hecke
graph-closure covers `π₁ : W ⟶ Y`:
* `carayol_galoisCover_charted_over_Omega`: every proper reduced Galois cover `W ⟶ Y` of a smooth
  proper `d`-dim scheme over a domain `R ⊆ Ω` is smooth of relative dimension `d` over `Ω` and
  `New.Variety.IsCharted W (CommRingCat.of New.Ω)` (exact input for crystalline Eichler–Shimura),
* `carayol_galoisCover_ellAdicCohom_injective`: pull-back `π₁^*` on `H^n(Y_Ω, ℚ_ℓ)` is injective,
* `carayol_correspondenceOperator_of_galoisCover`: any `Δ`-invariant leg family `u : ι → (W ⟶ Y)`
  descends uniquely through `π₁^*` to a canonical `IsCorrespondenceOperator` on `H^n(Y_Ω, ℚ_ℓ)`!
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section GaloisCoverDescent

/-- Every proper reduced Galois cover `π₁ : W ⟶ Y` over a domain `R ⊆ Ω` (`Y` separated smooth of
relative dimension `d`) has smooth `d`-dimensional base change over `New.Ω` and is charted over
`New.Ω` (`New.Variety.IsCharted W (CommRingCat.of New.Ω)`). -/
theorem carayol_galoisCover_charted_over_Omega {R : CommRingCat} [IsDomain R]
    [Algebra R New.Ω] [FaithfulSMul R New.Ω]
    {W Y : Over (Spec R)} [IsProper W.hom] [AlgebraicGeometry.IsReduced W.left]
    [IsSeparated Y.hom] {d : ℕ} [SmoothOfRelativeDimension d Y.hom]
    {π₁ : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ.toGrp →* CategoryTheory.End W}
    (hG : New.Variety.IsGaloisCovering π₁ a) :
    SmoothOfRelativeDimension d (Limits.pullback.snd W.hom (New.specMap (algebraMap R New.Ω))) ∧
      New.Variety.IsCharted W (CommRingCat.of New.Ω) := by
  have hS : SmoothOfRelativeDimension d
      (Limits.pullback.snd W.hom (New.specMap (algebraMap R New.Ω))) :=
    hG.smoothOfRelativeDimension_baseChange d New.Ω
  have hA : New.Variety.HasAtlas d (New.Variety.algPointsOf (CommRingCat.of New.Ω) R W) :=
    New.Variety.hasAtlas_algPointsOf (k := CommRingCat.of New.Ω) (R := R) (W := W) d
  exact ⟨hS, ⟨hA.exists_isCharting⟩⟩

/-- For any finite Galois covering `π₁ : W ⟶ Y` of proper `R`-schemes, the pullback map `π₁^*` on
`ℓ`-adic cohomology `H^n(Y_Ω, ℚ_ℓ)` is injective (wrapping `New.Variety.ellAdicCohom.transfer`). -/
theorem carayol_galoisCover_ellAdicCohom_injective {ℓ : ℕ} [New.ThePrime ℓ]
    {R : CommRingCat} [Algebra R New.Ω]
    {W Y : Over (Spec R)} [IsProper W.hom] [IsProper Y.hom]
    {π₁ : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ.toGrp →* CategoryTheory.End W}
    (hG : New.Variety.IsGaloisCovering π₁ a) (n : ℕ) :
    Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).map π₁.op).hom :=
  (New.Variety.ellAdicCohom.transfer hG ℓ n).1

/-- **Canonical correspondence operator from a `Δ`-invariant leg family**: if `π₁ : W ⟶ Y` is a
Galois covering with finite group `Δ` acting via `a`, and `u : ι → (W ⟶ Y)` is permuted by every
`g ∈ Δ` (`∃ σ : ι ≃ ι, ∀ i, (a g).asHom ≫ u i = u (σ i)`), then there exists a unique linear
endomorphism `T` of `H^n(Y_Ω, ℚ_ℓ)` satisfying `IsCorrespondenceOperator R New.Ω n π₁ u T`. -/
theorem carayol_correspondenceOperator_of_galoisCover {ℓ : ℕ} [New.ThePrime ℓ]
    {R : CommRingCat} [Algebra R New.Ω]
    {W Y : Over (Spec R)} [IsProper W.hom] [IsProper Y.hom]
    {π₁ : W ⟶ Y} {Δ : FiniteGrp.{0}} {a : Δ.toGrp →* CategoryTheory.End W}
    (hG : New.Variety.IsGaloisCovering π₁ a) {ι : Type*} [Fintype ι]
    (u : ι → (W ⟶ Y))
    (hinv : ∀ g : Δ.toGrp, ∃ σ : ι ≃ ι, ∀ i : ι, (a g).asHom ≫ u i = u (σ i))
    (n : ℕ) :
    ∃! T : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n).obj (.op Y)),
      IsCorrespondenceOperator (ℓ := ℓ) R New.Ω n π₁ u T := by
  classical
  let H := New.Variety.ellAdicCohom (ℓ := ℓ) R New.Ω n
  let p₁ : H.obj (.op Y) →ₗ[ℚ_[ℓ]] H.obj (.op W) := (H.map π₁.op).hom
  let U : H.obj (.op Y) →ₗ[ℚ_[ℓ]] H.obj (.op W) := ∑ i : ι, (H.map (u i).op).hom
  obtain ⟨hp₁_inj, h_surj⟩ := New.Variety.ellAdicCohom.transfer hG ℓ n
  have hU_inv (x : H.obj (.op Y)) (g : Δ.toGrp) :
      (H.map (a g).asHom.op) (U x) = U x := by
    obtain ⟨σ, hσ⟩ := hinv g
    calc (H.map (a g).asHom.op) (U x)
      _ = ∑ i : ι, (H.map (a g).asHom.op).hom ((H.map (u i).op).hom x) := by
        simp [U, map_sum]
      _ = ∑ i : ι, (H.map ((a g).asHom ≫ u i).op).hom x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← H.map_comp, ← op_comp]
      _ = ∑ i : ι, (H.map (u (σ i)).op).hom x := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hσ i]
      _ = ∑ i : ι, (H.map (u i).op).hom x :=
        Fintype.sum_equiv σ _ (fun i ↦ (H.map (u i).op).hom x) fun _ ↦ rfl
      _ = U x := (LinearMap.sum_apply _ _ _).symm
  have h_lift (x : H.obj (.op Y)) : ∃ y : H.obj (.op Y), p₁ y = U x :=
    h_surj (U x) (hU_inv x)
  choose f hf using h_lift
  let T : Module.End ℚ_[ℓ] (H.obj (.op Y)) :=
    { toFun := f
      map_add' x y := hp₁_inj (by rw [hf, map_add, map_add, hf, hf])
      map_smul' c x := hp₁_inj (by rw [hf, map_smul, RingHom.id_apply, map_smul, hf]) }
  refine ⟨T, LinearMap.ext hf, fun T' hT' ↦ LinearMap.ext fun x ↦ hp₁_inj ?_⟩
  exact (LinearMap.congr_fun hT' x).trans (hf x).symm

end GaloisCoverDescent

end Lib.HilbertGalois.Carayol
