module

public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSep
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSepRing
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveFin
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Restrict
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates

/-!
# Normalized Curve `Y₀` and Finite Projection `ν₀ : Y₀ ⟶ ℙ¹_{B.RLoc}` (`g = 1`)

Constructs:
1. `yZero B hmN := projectiveLineNormalization B.RLoc (jUnit hmN)`.
2. Chart morphisms `yZeroToProjFin` and `yZeroToProjInf` via `projectiveLine.polynomialPoint`.
3. Glued `B.RLoc`-morphism `yZeroProj B hmN : yZero B hmN ⟶ projectiveLine B.RLoc`,
   `yZeroProj_over`, and `isFinite_yZeroProj : IsFinite (yZeroProj B hmN)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits CongruenceSubgroup IsLocalRing
  TauCeti TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section YZeroAndProjection

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

abbrev yZero (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    Scheme.{0} :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  projectiveLineNormalization B.RLoc (jUnit hmN)

def yZeroToProjFin_aux (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    [Algebra B.RLoc (LOneK N m hmN)] :
    Spec (.of (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))) ⟶
      projectiveLine B.RLoc :=
  projectiveLine.polynomialPoint B.RLoc
    (algebraMap B.RLoc (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)))
    0 ((jUnit hmN).integralClosureAdjoinGen B.RLoc)

def yZeroToProjInf_aux (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    [Algebra B.RLoc (LOneK N m hmN)] :
    Spec (.of (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))) ⟶
      projectiveLine B.RLoc :=
  projectiveLine.polynomialPoint B.RLoc
    (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)))
    1 (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc)

theorem yZeroToProj_glue_aux (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)] :
    Spec.map (CommRingCat.ofHom
        (projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)).toRingHom) ≫
        yZeroToProjFin_aux B hmN =
      Spec.map (CommRingCat.ofHom
        (projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)).toRingHom) ≫
        yZeroToProjInf_aux B hmN := by
  let 𝒜 := homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)
  let A_ov := projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN)
  let j_ov : A_ov := projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)
    ((jUnit hmN).integralClosureAdjoinGen B.RLoc)
  let j_ovInv : A_ov := projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)
    (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc)
  have hj_mul : j_ov * j_ovInv = 1 := Subtype.ext (by
    change (j_ov : LOneK N m hmN) * (j_ovInv : LOneK N m hmN) = 1
    dsimp only [j_ov, j_ovInv]
    rw [projectiveLineNormalization.coe_finiteChartRestriction,
      projectiveLineNormalization.coe_infinityChartRestriction,
      Units.coe_integralClosureAdjoinGen, Units.coe_integralClosureAdjoinGen]
    exact (Units.val_mul (jUnit hmN) (jUnit hmN)⁻¹).symm.trans
      ((congrArg Units.val (mul_inv_cancel (jUnit hmN))).trans Units.val_one))
  rw [yZeroToProjFin_aux, yZeroToProjInf_aux, projectiveLine.SpecMap_polynomialPoint,
    projectiveLine.SpecMap_polynomialPoint]
  have hf0 : (projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)).toRingHom.comp
      (algebraMap B.RLoc (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))) =
      algebraMap B.RLoc A_ov :=
    (projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)).comp_algebraMap
  have hf1 : (projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)).toRingHom.comp
      (algebraMap B.RLoc (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))) =
      algebraMap B.RLoc A_ov :=
    (projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)).comp_algebraMap
  simp only [hf0, hf1]
  change projectiveLine.polynomialPoint B.RLoc (algebraMap B.RLoc A_ov) 0 j_ov =
    projectiveLine.polynomialPoint B.RLoc (algebraMap B.RLoc A_ov) 1 j_ovInv
  rw [projectiveLine.polynomialPoint_eq_fromGlobalSections B.RLoc (algebraMap B.RLoc A_ov) 0 j_ov,
    projectiveLine.polynomialPoint_eq_fromGlobalSections B.RLoc (algebraMap B.RLoc A_ov) 1 j_ovInv]
  let u : Γ(Spec (.of A_ov), ⊤)ˣ :=
    ⟨(Scheme.ΓSpecIso (.of A_ov)).inv j_ov, (Scheme.ΓSpecIso (.of A_ov)).inv j_ovInv,
      by rw [← map_mul, hj_mul, map_one], by rw [← map_mul, mul_comm, hj_mul, map_one]⟩
  let _ : Algebra B.RLoc Γ(Spec (.of A_ov), ⊤) :=
    ((Scheme.ΓSpecIso (.of A_ov)).inv.hom.comp (algebraMap B.RLoc A_ov)).toAlgebra
  let mkAlg0 : _root_.SymmetricAlgebra B.RLoc (Fin 2 → B.RLoc) →ₐ[B.RLoc] Γ(Spec (.of A_ov), ⊤) :=
    { toRingHom := (Scheme.ΓSpecIso (.of A_ov)).inv.hom.comp
        (projectiveLine.pointCoordinates B.RLoc (algebraMap B.RLoc A_ov) 0 j_ov)
      commutes' := fun r ↦ by
        change (Scheme.ΓSpecIso (.of A_ov)).inv
            (projectiveLine.pointCoordinates B.RLoc (algebraMap B.RLoc A_ov) 0 j_ov
              (algebraMap B.RLoc (_root_.SymmetricAlgebra B.RLoc (Fin 2 → B.RLoc)) r)) =
          (Scheme.ΓSpecIso (.of A_ov)).inv (algebraMap B.RLoc A_ov r)
        rw [projectiveLine.pointCoordinates_algebraMap] }
  let mkAlg1 : _root_.SymmetricAlgebra B.RLoc (Fin 2 → B.RLoc) →ₐ[B.RLoc] Γ(Spec (.of A_ov), ⊤) :=
    { toRingHom := (Scheme.ΓSpecIso (.of A_ov)).inv.hom.comp
        (projectiveLine.pointCoordinates B.RLoc (algebraMap B.RLoc A_ov) 1 j_ovInv)
      commutes' := fun r ↦ by
        change (Scheme.ΓSpecIso (.of A_ov)).inv
            (projectiveLine.pointCoordinates B.RLoc (algebraMap B.RLoc A_ov) 1 j_ovInv
              (algebraMap B.RLoc (_root_.SymmetricAlgebra B.RLoc (Fin 2 → B.RLoc)) r)) =
          (Scheme.ΓSpecIso (.of A_ov)).inv (algebraMap B.RLoc A_ov r)
        rw [projectiveLine.pointCoordinates_algebraMap] }
  have hscale (v : Fin 2 → B.RLoc) :
      mkAlg0 (_root_.SymmetricAlgebra.ι B.RLoc _ v) =
        u.val * mkAlg1 (_root_.SymmetricAlgebra.ι B.RLoc _ v) := by
    have h00 : mkAlg0 (projectiveLine.coord B.RLoc 0) = 1 := by
      dsimp only [mkAlg0, AlgHom.coe_mk, RingHom.comp_apply, RingHom.coe_coe]
      rw [projectiveLine.pointCoordinates_coord_self, map_one]
    have h01 : mkAlg0 (projectiveLine.coord B.RLoc (0 : Fin 2).rev) =
        (Scheme.ΓSpecIso (.of A_ov)).inv j_ov := by
      dsimp only [mkAlg0, AlgHom.coe_mk, RingHom.comp_apply, RingHom.coe_coe]
      rw [projectiveLine.pointCoordinates_coord_rev]
    have h10 : mkAlg1 (projectiveLine.coord B.RLoc (1 : Fin 2).rev) =
        (Scheme.ΓSpecIso (.of A_ov)).inv j_ovInv := by
      dsimp only [mkAlg1, AlgHom.coe_mk, RingHom.comp_apply, RingHom.coe_coe]
      rw [projectiveLine.pointCoordinates_coord_rev]
    have h11 : mkAlg1 (projectiveLine.coord B.RLoc 1) = 1 := by
      dsimp only [mkAlg1, AlgHom.coe_mk, RingHom.comp_apply, RingHom.coe_coe]
      rw [projectiveLine.pointCoordinates_coord_self, map_one]
    conv_lhs =>
      rw [projectiveLine.ι_eq_smul_coord_add_smul_coord B.RLoc 0 v, map_add, map_smul, map_smul,
        h00, h01]
    conv_rhs =>
      rw [projectiveLine.ι_eq_smul_coord_add_smul_coord B.RLoc 1 v, map_add, map_smul, map_smul,
        h10, h11]
    rw [show (1 : Fin 2).rev = 0 from rfl, show (0 : Fin 2).rev = 1 from rfl]
    simp only [Algebra.smul_def]
    rw [mul_one, mul_one, mul_add, add_comm (u.val * _), mul_left_comm u.val]
    have hu_inv : u.val * (Scheme.ΓSpecIso (.of A_ov)).inv j_ovInv = 1 := u.mul_inv
    rw [hu_inv, mul_one, mul_comm u.val]
  exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling 𝒜 _ _ u
    (fun d a ha ↦ AlgHom.apply_eq_pow_mul_of_forall_ι_eq mkAlg1 mkAlg0 u.val hscale ha)
    (by rw [← Ideal.map_map, projectiveLine.pointCoordinates_irrelevant, Ideal.map_top])

def yZeroProj_aux (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N)
    [Algebra B.RLoc (LOneK N m hmN)] :
    projectiveLineNormalization B.RLoc (jUnit hmN) ⟶ projectiveLine B.RLoc :=
  (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).desc
    (yZeroToProjFin_aux B hmN) (yZeroToProjInf_aux B hmN) (yZeroToProj_glue_aux B hmN)

theorem ιFinite_comp_yZeroProj_aux (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)] :
    projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN) ≫ yZeroProj_aux B hmN =
      Spec.map (CommRingCat.ofHom (polyToFin_aux B hmN).toRingHom) ≫
        projectiveLine.polynomialChartι B.RLoc 0 := by
  rw [yZeroProj_aux, (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc,
    yZeroToProjFin_aux, projectiveLine.polynomialPoint_def]
  congr 2
  refine CommRingCat.hom_ext <| Polynomial.ringHom_ext (fun r ↦ Subtype.ext ?_) (Subtype.ext ?_)
  · simp [polyToFin_aux]
  · simp [polyToFin_aux]

theorem ιInfinity_comp_yZeroProj_aux (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)] :
    projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ yZeroProj_aux B hmN =
      Spec.map (CommRingCat.ofHom (polyToInf_aux B hmN).toRingHom) ≫
        projectiveLine.polynomialChartι B.RLoc 1 := by
  rw [yZeroProj_aux, (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc,
    yZeroToProjInf_aux, projectiveLine.polynomialPoint_def]
  congr 2
  refine CommRingCat.hom_ext <| Polynomial.ringHom_ext (fun r ↦ Subtype.ext ?_) (Subtype.ext ?_)
  · simp [polyToInf_aux]
  · simp [polyToInf_aux]

private lemma preimage_specMap_basicOpen_X {R S : Type} [CommRing R] [CommRing S]
    (φ : Polynomial R →+* S) (z : Spec (.of S))
    (hz : z ∈ (Spec.map (CommRingCat.ofHom φ) ⁻¹ᵁ PrimeSpectrum.basicOpen Polynomial.X :
      TopologicalSpace.Opens (PrimeSpectrum S))) :
    z ∈ PrimeSpectrum.basicOpen (φ Polynomial.X) := by
  rw [SpecMap_preimage_basicOpen] at hz
  exact hz

private lemma mem_range_specMap_of_mem_basicOpen {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (e : A) [IsLocalization.Away e B] {z : Spec (.of A)}
    (hz : z ∈ PrimeSpectrum.basicOpen e) :
    z ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  change z ∈ Set.range (PrimeSpectrum.comap (algebraMap A B))
  rwa [PrimeSpectrum.localization_away_comap_range B e]

private lemma isFinite_chart_restrict_aux {X₀ X Y₀ Y : Scheme.{0}}
    (ν : X ⟶ Y) (ιX : X₀ ⟶ X) [IsOpenImmersion ιX] (ιY : Y₀ ⟶ Y) [IsOpenImmersion ιY]
    (νChart : X₀ ⟶ Y₀) [IsFinite νChart]
    (hsq : ιX ≫ ν = νChart ≫ ιY) (hpre : ν ⁻¹ᵁ ιY.opensRange = ιX.opensRange) :
    IsFinite (ν ∣_ ιY.opensRange) :=
  (MorphismProperty.arrow_mk_iso_iff @IsFinite
    (Scheme.Hom.morphismRestrictArrowIso ν νChart hsq hpre)).mpr inferInstance

private lemma yZeroProj_preimage_opensRange0 (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)] :
    yZeroProj_aux B hmN ⁻¹ᵁ (projectiveLine.polynomialChartι B.RLoc 0).opensRange =
      (projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN)).opensRange := by
  let ι₀ := projectiveLine.polynomialChartι B.RLoc 0
  let ιFin := projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN)
  let ν := yZeroProj_aux B hmN
  let νFinChart := Spec.map (CommRingCat.ofHom (polyToFin_aux B hmN).toRingHom)
  have hrange0 : ι₀.opensRange =
      Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)) (projectiveLine.coord B.RLoc 0) :=
    projectiveLine.opensRange_polynomialChartι B.RLoc 0
  have hsq0 : ιFin ≫ ν = νFinChart ≫ ι₀ := ιFinite_comp_yZeroProj_aux B hmN
  have hFinTop : ∀ y, ιFin y ∈ ν ⁻¹ᵁ ι₀.opensRange := fun y ↦ by
    change (ιFin ≫ ν) y ∈ ι₀.opensRange
    rw [hsq0, Scheme.Hom.comp_apply]
    exact ⟨νFinChart y, rfl⟩
  ext x
  have hcov : x ∈ Set.range ιFin ∪
      Set.range (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN)) := by
    rw [projectiveLineNormalization.range_ιFinite_union_range_ιInfinity]; trivial
  rcases hcov with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · exact ⟨fun _ ↦ ⟨y, rfl⟩, fun _ ↦ hFinTop y⟩
  · refine ⟨fun hz ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ hFinTop y⟩
    change z ∈ (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ ν) ⁻¹ᵁ ι₀.opensRange at hz
    rw [ιInfinity_comp_yZeroProj_aux, hrange0, Scheme.Hom.comp_preimage,
      show (0 : Fin 2) = (1 : Fin 2).rev from rfl,
      projectiveLine.polynomialChartι_preimage_basicOpen_rev B.RLoc 1] at hz
    have hz' := preimage_specMap_basicOpen_X (polyToInf_aux B hmN).toRingHom z hz
    have hX : (polyToInf_aux B hmN) Polynomial.X =
        ((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc :=
      Subtype.ext (by simp [polyToInf_aux])
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX] at hz'
    let _ := (projectiveLineNormalization.infinityChartRestriction B.RLoc (jUnit hmN)).toRingHom.toAlgebra
    have _ := projectiveLineNormalization.isLocalization_away_infinityChartRestriction B.RLoc (jUnit hmN)
    obtain ⟨w, hw⟩ := mem_range_specMap_of_mem_basicOpen
      (B := projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN))
      (((jUnit hmN)⁻¹).integralClosureAdjoinGen B.RLoc) hz'
    rw [← hw, ← Scheme.Hom.comp_apply,
      ← projectiveLineNormalization.condition B.RLoc (jUnit hmN), Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩

private lemma yZeroProj_preimage_opensRange1 (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)] :
    yZeroProj_aux B hmN ⁻¹ᵁ (projectiveLine.polynomialChartι B.RLoc 1).opensRange =
      (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN)).opensRange := by
  let ι₁ := projectiveLine.polynomialChartι B.RLoc 1
  let ιInf := projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN)
  let ν := yZeroProj_aux B hmN
  let νInfChart := Spec.map (CommRingCat.ofHom (polyToInf_aux B hmN).toRingHom)
  have hrange1 : ι₁.opensRange =
      Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)) (projectiveLine.coord B.RLoc 1) :=
    projectiveLine.opensRange_polynomialChartι B.RLoc 1
  have hsq1 : ιInf ≫ ν = νInfChart ≫ ι₁ := ιInfinity_comp_yZeroProj_aux B hmN
  have hInfTop : ∀ z, ιInf z ∈ ν ⁻¹ᵁ ι₁.opensRange := fun z ↦ by
    change (ιInf ≫ ν) z ∈ ι₁.opensRange
    rw [hsq1, Scheme.Hom.comp_apply]
    exact ⟨νInfChart z, rfl⟩
  ext x
  have hcov : x ∈ Set.range (projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN)) ∪
      Set.range ιInf := by
    rw [projectiveLineNormalization.range_ιFinite_union_range_ιInfinity]; trivial
  rcases hcov with ⟨y, rfl⟩ | ⟨z, rfl⟩
  · refine ⟨fun hy ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ hInfTop z⟩
    change y ∈ (projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN) ≫ ν) ⁻¹ᵁ ι₁.opensRange at hy
    rw [ιFinite_comp_yZeroProj_aux, hrange1, Scheme.Hom.comp_preimage,
      show (1 : Fin 2) = (0 : Fin 2).rev from rfl,
      projectiveLine.polynomialChartι_preimage_basicOpen_rev B.RLoc 0] at hy
    have hy' := preimage_specMap_basicOpen_X (polyToFin_aux B hmN).toRingHom y hy
    have hX : (polyToFin_aux B hmN) Polynomial.X =
        (jUnit hmN).integralClosureAdjoinGen B.RLoc :=
      Subtype.ext (by simp [polyToFin_aux])
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX] at hy'
    let _ := (projectiveLineNormalization.finiteChartRestriction B.RLoc (jUnit hmN)).toRingHom.toAlgebra
    have _ := projectiveLineNormalization.isLocalization_away_finiteChartRestriction B.RLoc (jUnit hmN)
    obtain ⟨w, hw⟩ := mem_range_specMap_of_mem_basicOpen
      (B := projectiveLineNormalization.overlapChart B.RLoc (jUnit hmN))
      ((jUnit hmN).integralClosureAdjoinGen B.RLoc) hy'
    rw [← hw, ← Scheme.Hom.comp_apply,
      projectiveLineNormalization.condition B.RLoc (jUnit hmN), Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  · exact ⟨fun _ ↦ ⟨z, rfl⟩, fun _ ↦ hInfTop z⟩

private lemma isFinite_yZeroProj_chart0 (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    IsFinite (yZeroProj_aux B hmN ∣_
      Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)) (projectiveLine.coord B.RLoc 0)) := by
  let ι₀ := projectiveLine.polynomialChartι B.RLoc 0
  let ιFin := projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN)
  let νFinChart := Spec.map (CommRingCat.ofHom (polyToFin_aux B hmN).toRingHom)
  have hfin_poly : (polyToFin_aux B hmN).toRingHom.Finite := by
    let _ : Algebra (Polynomial B.RLoc)
        (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) :=
      (polyToFin_aux B hmN).toRingHom.toAlgebra
    exact moduleFinite_finiteChart_poly B hmN halg
  have _ : IsFinite νFinChart := (IsFinite.SpecMap_iff _).mpr hfin_poly
  rw [← projectiveLine.opensRange_polynomialChartι B.RLoc 0]
  exact isFinite_chart_restrict_aux (yZeroProj_aux B hmN) ιFin ι₀ νFinChart
    (ιFinite_comp_yZeroProj_aux B hmN) (yZeroProj_preimage_opensRange0 B hmN)

private lemma isFinite_yZeroProj_chart1 (B : RLocCyclotomicBridge p hm hcop E)
    {N : ℕ} [NeZero N] (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    IsFinite (yZeroProj_aux B hmN ∣_
      Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc)) (projectiveLine.coord B.RLoc 1)) := by
  let ι₁ := projectiveLine.polynomialChartι B.RLoc 1
  let ιInf := projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN)
  let νInfChart := Spec.map (CommRingCat.ofHom (polyToInf_aux B hmN).toRingHom)
  have hfin_poly : (polyToInf_aux B hmN).toRingHom.Finite := by
    let _ : Algebra (Polynomial B.RLoc)
        (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) :=
      (polyToInf_aux B hmN).toRingHom.toAlgebra
    exact moduleFinite_infinityChart_poly B hmN halg
  have _ : IsFinite νInfChart := (IsFinite.SpecMap_iff _).mpr hfin_poly
  rw [← projectiveLine.opensRange_polynomialChartι B.RLoc 1]
  exact isFinite_chart_restrict_aux (yZeroProj_aux B hmN) ιInf ι₁ νInfChart
    (ιInfinity_comp_yZeroProj_aux B hmN) (yZeroProj_preimage_opensRange1 B hmN)

theorem isFinite_yZeroProj_aux (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N]
    (hmN : m ∣ N) [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN) :
    IsFinite (yZeroProj_aux B hmN) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite)
    (fun i : Fin 2 ↦ Proj.basicOpen (homogeneousSubmodule B.RLoc (Fin 2 → B.RLoc))
      (projectiveLine.coord B.RLoc i))
    (projectiveLine.iSup_basicOpen_coord_eq_top B.RLoc) fun i ↦ ?_
  fin_cases i
  · exact isFinite_yZeroProj_chart0 B hmN halg
  · exact isFinite_yZeroProj_chart1 B hmN halg

/-- Finite projection `ν₀ : yZero B hmN ⟶ projectiveLine B.RLoc`. -/
def yZeroProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    yZero B hmN ⟶ projectiveLine B.RLoc :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  yZeroProj_aux B hmN

theorem yZeroProj_over (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    yZeroProj B hmN ≫ (projectiveLine B.RLoc ↘ Spec (.of B.RLoc)) =
      (yZero B hmN ↘ Spec (.of B.RLoc)) := by
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  refine (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).hom_ext ?_ ?_
  · rw [← Category.assoc]
    change (projectiveLineNormalization.ιFinite B.RLoc (jUnit hmN) ≫ yZeroProj_aux B hmN) ≫ _ = _
    rw [projectiveLineNormalization.ιFinite_over, yZeroProj_aux,
      (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inl_desc,
      yZeroToProjFin_aux, projectiveLine.polynomialPoint_over]
  · rw [← Category.assoc]
    change (projectiveLineNormalization.ιInfinity B.RLoc (jUnit hmN) ≫ yZeroProj_aux B hmN) ≫ _ = _
    rw [projectiveLineNormalization.ιInfinity_over, yZeroProj_aux,
      (projectiveLineNormalization.isPushout B.RLoc (jUnit hmN)).inr_desc,
      yZeroToProjInf_aux, projectiveLine.polynomialPoint_over]

/-- `yZeroProj B hmN` is a finite morphism. -/
instance isFinite_yZeroProj (B : RLocCyclotomicBridge p hm hcop E) {N : ℕ} [NeZero N] (hmN : m ∣ N) :
    IsFinite (yZeroProj B hmN) :=
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  isFinite_yZeroProj_aux B hmN rfl

end YZeroAndProjection

end Lib.HilbertModularForms.Silliman.DegreeOne
