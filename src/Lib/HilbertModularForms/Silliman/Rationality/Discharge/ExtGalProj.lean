module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtBaseQ0
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalCoord
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Ambient Projective Automorphism `galProjSpaceHom` (`ExtGalProj`)

Constructs the ambient Galois automorphism `galProjSpaceHom ep σ` on
`ProjSpace (ExtIndex ep) ⨯ Spec (.of (O_ext ep))` directly via
`New.LineBundle.exists_hom_isHomogeneousCoords_of_cover`, avoiding graded-module base-change
reduction.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits New New.LineBundle New.ProjSpace NumberField Opposite
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section AmbientGaloisProj

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Ambient projective space `ℙ^{ExtIndex ep}_{O_ext ep}`. -/
abbrev ambientProjSpace (ep : ExtParams P 𝔫 cl) : Scheme.{0} :=
  ProjSpace (ExtIndex ep) ⨯ Spec (.of (O_ext ep))

/-- Pullback of `𝒪(1)` on `ambientProjSpace ep`. -/
abbrev ambientBundle (ep : ExtParams P 𝔫 cl) :
    LineBundle (ambientProjSpace ep) (ExtIndex ep) :=
  (ProjSpace.hyperplaneBundle (ExtIndex ep)).pull Limits.prod.fst

lemma isLinearSystem_ambientBundle (ep : ExtParams P 𝔫 cl) :
    (ambientBundle ep).IsLinearSystem :=
  isLinearSystem_hyperplaneBundle.pull Limits.prod.fst

lemma isAffineOpen_ambientBundle (ep : ExtParams P 𝔫 cl) (i : ExtIndex ep) :
    IsAffineOpen ((ambientBundle ep).opens i) := by
  have : IsAffineHom (Limits.prod.fst : ambientProjSpace ep ⟶ ProjSpace (ExtIndex ep)) :=
    isAffineHom_projSpace_fst (ExtIndex ep) (O_ext ep)
  exact (ProjSpace.isAffineOpen_chart i).preimage Limits.prod.fst

/-- Pullback of an element of `O_ext ep` to sections over `U` on `ambientProjSpace ep`. -/
def ambientBaseMap (ep : ExtParams P 𝔫 cl) (U : (ambientProjSpace ep).Opens) :
    CommRingCat.of (O_ext ep) ⟶ Γ(ambientProjSpace ep, U) :=
  (Scheme.ΓSpecIso (.of (O_ext ep))).inv ≫
    (Limits.prod.snd : ambientProjSpace ep ⟶ Spec (.of (O_ext ep))).appLE ⊤ U le_top

lemma ofSection_ambientBaseMap (ep : ExtParams P 𝔫 cl) {U : (ambientProjSpace ep).Opens}
    (c : O_ext ep) (A : CommRingCat) (t : Spec A ⟶ ambientProjSpace ep) (ht : LandsIn t U) :
    PointFn.ofSection (ambientBaseMap ep U c) A t =
      PointFn.ofSection (ambientBaseMap ep ⊤ c) A t :=
  (PointFn.ofSection_appLE Limits.prod.snd le_top _ ht).trans
    (PointFn.ofSection_appLE Limits.prod.snd le_top _ landsIn_top).symm

/-- Coordinate ratio `X j / X i` pulled back to `ambientProjSpace ep`. -/
def ambientCoordSection (ep : ExtParams P 𝔫 cl) (i j : ExtIndex ep) :
    Γ(ambientProjSpace ep, (ambientBundle ep).opens i) :=
  (Limits.prod.fst : ambientProjSpace ep ⟶ ProjSpace (ExtIndex ep)).appLE
    ((ProjSpace.hyperplaneBundle (ExtIndex ep)).opens i) ((ambientBundle ep).opens i) le_rfl
    (ProjSpace.coordSection i j)

lemma ofSection_ambientCoordSection (ep : ExtParams P 𝔫 cl) (i j : ExtIndex ep)
    (A : CommRingCat) (t : Spec A ⟶ ambientProjSpace ep)
    (ht : LandsIn t ((ambientBundle ep).opens i)) :
    PointFn.ofSection (ambientCoordSection ep i j) A t = (ambientBundle ep).transition i j A t :=
  PointFn.ofSection_appLE Limits.prod.fst le_rfl (ProjSpace.coordSection i j) ht

/-- Global unit point function associated with `galPhaseUnit ep σ k`. -/
def galUnitFn (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) (k : ExtIndex ep) :
    PointFn (ambientProjSpace ep) :=
  PointFn.ofSection (ambientBaseMap ep ⊤ (galPhaseUnit ep σ k : O_ext ep))

lemma isRegularOn_galUnitFn (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (k i : ExtIndex ep) :
    (galUnitFn ep σ k).IsRegularOn ((ambientBundle ep).opens i) :=
  (PointFn.isRegularOn_ofSection _).mono le_top

lemma isUnit_galUnitFn (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) (k : ExtIndex ep)
    (A : CommRingCat) (t : Spec A ⟶ ambientProjSpace ep) :
    IsUnit (galUnitFn ep σ k A t) := by
  dsimp only [galUnitFn]
  rw [PointFn.ofSection_eq landsIn_top]
  exact ((galPhaseUnit ep σ k).isUnit).map
    (CommRingCat.Hom.hom (ambientBaseMap ep ⊤ ≫ PointFn.evalSection t landsIn_top))

/-- Shifted homogeneous coordinate section `galUnitFn k * transition i (π k)`. -/
def galSectionFn (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) (k i : ExtIndex ep) :
    PointFn (ambientProjSpace ep) :=
  galUnitFn ep σ k * (ambientBundle ep).transition i (galIndexPerm ep σ k)

lemma isSection_galSectionFn (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (k : ExtIndex ep) :
    (ambientBundle ep).IsSection (galSectionFn ep σ k) := by
  refine ⟨fun i A B φ t ht ↦ ?_, fun i j A t hi hj ↦ ?_⟩
  · dsimp only [galSectionFn]
    change galUnitFn ep σ k B (Spec.map φ ≫ t) *
        (ambientBundle ep).transition i (galIndexPerm ep σ k) B (Spec.map φ ≫ t) =
      φ (galUnitFn ep σ k A t * (ambientBundle ep).transition i (galIndexPerm ep σ k) A t)
    rw [isRegularOn_galUnitFn ep σ k i φ t ht,
      (isLinearSystem_ambientBundle ep).isRegularOn_transition i (galIndexPerm ep σ k) φ t ht,
      map_mul]
  · have hsec := ((isLinearSystem_ambientBundle ep).isSection (galIndexPerm ep σ k)).2 i j A t hi hj
    dsimp only at hsec
    dsimp only [galSectionFn]
    change galUnitFn ep σ k A t * (ambientBundle ep).transition i (galIndexPerm ep σ k) A t =
      (ambientBundle ep).transition i j A t *
        (galUnitFn ep σ k A t * (ambientBundle ep).transition j (galIndexPerm ep σ k) A t)
    rw [hsec, mul_left_comm]

/-- Auxiliary cover ensuring `galSectionFn a.2 a.1` is a unit on `opens (a.1, a.2)`. -/
def galCoverBundle (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    LineBundle (ambientProjSpace ep) (ExtIndex ep × ExtIndex ep) where
  opens a := if galIndexPerm ep σ a.2 = a.1 then (ambientBundle ep).opens a.1 else ⊥
  transition := 1
  cover := by
    refine eq_top_iff.mpr ((ambientBundle ep).cover ▸ iSup_le fun i ↦ ?_)
    refine le_iSup_of_le (i, (galIndexPerm ep σ).symm i) ?_
    simp [(galIndexPerm ep σ).apply_symm_apply i]

lemma exists_galProjSpaceProj (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    ∃ f : ambientProjSpace ep ⟶ ProjSpace (ExtIndex ep),
      ∀ (a : ExtIndex ep × ExtIndex ep) (A : CommRingCat) (t : Spec A ⟶ ambientProjSpace ep),
        LandsIn t ((galCoverBundle ep σ).opens a) →
        (ProjSpace.hyperplaneBundle (ExtIndex ep)).IsHomogeneousCoords (t ≫ f)
          fun k : ExtIndex ep ↦ galSectionFn ep σ k a.1 A t := by
  have : Finite (ExtIndex ep) := ep.instFiniteExt
  refine exists_hom_isHomogeneousCoords_of_cover (isSection_galSectionFn ep σ)
    (galCoverBundle ep σ) (fun {a A t} ht ↦ ?_) (fun {a A t} ht ↦ ?_)
  · by_cases h : galIndexPerm ep σ a.2 = a.1
    · simpa [galCoverBundle, h] using ht
    · have hbot : LandsIn t ⊥ := by simpa [galCoverBundle, h] using ht
      exact hbot.mono bot_le
  · by_cases h : galIndexPerm ep σ a.2 = a.1
    · have ht' : LandsIn t ((ambientBundle ep).opens a.1) := by simpa [galCoverBundle, h] using ht
      dsimp only [galSectionFn]
      change IsUnit (galUnitFn ep σ a.2 A t * (ambientBundle ep).transition a.1 (galIndexPerm ep σ a.2) A t)
      rw [h, (ambientBundle ep).transition_self a.1 A t ht', mul_one]
      exact isUnit_galUnitFn ep σ a.2 A t
    · have hbot : LandsIn t ⊥ := by simpa [galCoverBundle, h] using ht
      have hne : ¬ Nontrivial A := fun _ ↦ by
        obtain ⟨I, hI⟩ := Ideal.exists_le_maximal (⊥ : Ideal A) bot_ne_top
        have hx : (⟨I, hI.1.isPrime⟩ : PrimeSpectrum A) ∈ t ⁻¹ᵁ (⊥ : (ambientProjSpace ep).Opens) :=
          hbot trivial
        exact hx
      have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hne
      exact isUnit_of_subsingleton _

/-- Ambient projective Galois automorphism `galProjSpaceHom ep σ` over `Spec σ_O`. -/
def galProjSpaceHom (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    ambientProjSpace ep ⟶ ambientProjSpace ep :=
  Limits.prod.lift (Classical.choose (exists_galProjSpaceProj ep σ))
    (Limits.prod.snd ≫ Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom))

@[simp]
lemma galProjSpaceHom_snd (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galProjSpaceHom ep σ ≫ Limits.prod.snd =
      Limits.prod.snd ≫ Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom) := by
  dsimp only [galProjSpaceHom]
  exact Limits.prod.lift_snd _ _

private lemma galProjSpaceHom_isHomogeneousCoords_of_cover (ep : ExtParams P 𝔫 cl)
    (σ : Gal(K_ext ep/ℚ)) {a : ExtIndex ep × ExtIndex ep} {A : CommRingCat}
    {t : Spec A ⟶ ambientProjSpace ep} (ht : LandsIn t ((galCoverBundle ep σ).opens a)) :
    (ambientBundle ep).IsHomogeneousCoords (t ≫ galProjSpaceHom ep σ)
      fun k : ExtIndex ep ↦ galSectionFn ep σ k a.1 A t := by
  rw [IsHomogeneousCoords.pull_iff, Category.assoc]
  have hfst : galProjSpaceHom ep σ ≫ Limits.prod.fst = Classical.choose (exists_galProjSpaceProj ep σ) := by
    dsimp only [galProjSpaceHom]
    exact Limits.prod.lift_fst _ _
  rw [hfst]
  exact Classical.choose_spec (exists_galProjSpaceProj ep σ) a A t ht

theorem galProjSpaceHom_preimage_opens (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (k : ExtIndex ep) :
    galProjSpaceHom ep σ ⁻¹ᵁ (ambientBundle ep).opens k =
      (ambientBundle ep).opens (galIndexPerm ep σ k) := by
  refine le_antisymm ?_ ?_
  · refine le_of_cover (galCoverBundle ep σ).isOpenCover fun a A t ha ht ↦ ?_
    have ha' : LandsIn t ((ambientBundle ep).opens a.1) := by
      by_cases h : galIndexPerm ep σ a.2 = a.1
      · simpa [galCoverBundle, h] using ha
      · exact (show LandsIn t ⊥ by simpa [galCoverBundle, h] using ha).mono bot_le
    have h_unit : IsUnit (galSectionFn ep σ k a.1 A t) :=
      ((galProjSpaceHom_isHomogeneousCoords_of_cover ep σ ha).landsIn_iff_isUnit k).mp
        (landsIn_preimage.mp ht)
    have h_tr : IsUnit ((ambientBundle ep).transition a.1 (galIndexPerm ep σ k) A t) :=
      (IsUnit.mul_iff.mp h_unit).2
    exact (((isLinearSystem_ambientBundle ep).isHomogeneousCoords_transition ha').landsIn_iff_isUnit
      (galIndexPerm ep σ k)).mpr h_tr
  · refine le_of_cover (galCoverBundle ep σ).isOpenCover fun a A t ha ht ↦ ?_
    have ha' : LandsIn t ((ambientBundle ep).opens a.1) := by
      by_cases h : galIndexPerm ep σ a.2 = a.1
      · simpa [galCoverBundle, h] using ha
      · exact (show LandsIn t ⊥ by simpa [galCoverBundle, h] using ha).mono bot_le
    have h_tr : IsUnit ((ambientBundle ep).transition a.1 (galIndexPerm ep σ k) A t) :=
      (((isLinearSystem_ambientBundle ep).isHomogeneousCoords_transition ha').landsIn_iff_isUnit
        (galIndexPerm ep σ k)).mp ht
    have h_unit : IsUnit (galSectionFn ep σ k a.1 A t) :=
      (isUnit_galUnitFn ep σ k A t).mul h_tr
    exact landsIn_preimage.mpr
      (((galProjSpaceHom_isHomogeneousCoords_of_cover ep σ ha).landsIn_iff_isUnit k).mpr h_unit)

lemma galIndexPerm_zero (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galIndexPerm ep σ (Sum.inl (Sum.inl 0)) = Sum.inl (Sum.inl 0) :=
  congrArg (fun x ↦ Sum.inl (Sum.inl x)) (Prod.ext rfl (by
    change (galCycloChar ep σ : ℤ) • (0 : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)).2 = 0
    exact smul_zero _))

lemma galProjSpaceHom_preimage_opens_zero (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ)) :
    galProjSpaceHom ep σ ⁻¹ᵁ (ambientBundle ep).opens (Sum.inl (Sum.inl 0)) =
      (ambientBundle ep).opens (Sum.inl (Sum.inl 0)) := by
  rw [galProjSpaceHom_preimage_opens, galIndexPerm_zero]

theorem galProjSpaceHom_transition (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (k l : ExtIndex ep) {A : CommRingCat} {t : Spec A ⟶ ambientProjSpace ep}
    (ht : LandsIn t ((ambientBundle ep).opens (galIndexPerm ep σ k))) :
    (ambientBundle ep).transition k l A (t ≫ galProjSpaceHom ep σ) * galUnitFn ep σ k A t =
      galUnitFn ep σ l A t *
        (ambientBundle ep).transition (galIndexPerm ep σ k) (galIndexPerm ep σ l) A t := by
  have ha : LandsIn t ((galCoverBundle ep σ).opens (galIndexPerm ep σ k, k)) := by
    simpa [galCoverBundle] using ht
  have hc := galProjSpaceHom_isHomogeneousCoords_of_cover ep σ ha
  have hk_unit : IsUnit (galSectionFn ep σ k (galIndexPerm ep σ k) A t) := by
    dsimp only [galSectionFn]
    change IsUnit (galUnitFn ep σ k A t *
      (ambientBundle ep).transition (galIndexPerm ep σ k) (galIndexPerm ep σ k) A t)
    rw [(ambientBundle ep).transition_self (galIndexPerm ep σ k) A t ht, mul_one]
    exact isUnit_galUnitFn ep σ k A t
  have hm := hc.transition_mul_eq hk_unit l
  dsimp only [galSectionFn] at hm
  change (ambientBundle ep).transition k l A (t ≫ galProjSpaceHom ep σ) *
      (galUnitFn ep σ k A t *
        (ambientBundle ep).transition (galIndexPerm ep σ k) (galIndexPerm ep σ k) A t) =
    galUnitFn ep σ l A t *
      (ambientBundle ep).transition (galIndexPerm ep σ k) (galIndexPerm ep σ l) A t at hm
  have hself : (ambientBundle ep).transition (galIndexPerm ep σ k) (galIndexPerm ep σ k) A t = 1 :=
    (ambientBundle ep).transition_self (galIndexPerm ep σ k) A t ht
  rw [hself, mul_one] at hm
  exact hm

private lemma ofSection_galProjSpaceHom_coord (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (k l : ExtIndex ep) {A : CommRingCat} {t : Spec A ⟶ ambientProjSpace ep}
    (ht : LandsIn t ((ambientBundle ep).opens (galIndexPerm ep σ k))) :
    PointFn.ofSection ((galProjSpaceHom ep σ).appLE ((ambientBundle ep).opens k)
      ((ambientBundle ep).opens (galIndexPerm ep σ k))
      (galProjSpaceHom_preimage_opens ep σ k).ge (ambientCoordSection ep k l)) A t =
      (ambientBundle ep).transition k l A (t ≫ galProjSpaceHom ep σ) :=
  (PointFn.ofSection_appLE (galProjSpaceHom ep σ)
    (galProjSpaceHom_preimage_opens ep σ k).ge (ambientCoordSection ep k l) ht).trans
    (ofSection_ambientCoordSection ep k l A (t ≫ galProjSpaceHom ep σ)
      (landsIn_preimage.mpr (ht.mono (galProjSpaceHom_preimage_opens ep σ k).ge)))

private lemma ofSection_rhs_coord (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (k l : ExtIndex ep) {A : CommRingCat} {t : Spec A ⟶ ambientProjSpace ep}
    (ht : LandsIn t ((ambientBundle ep).opens (galIndexPerm ep σ k))) :
    PointFn.ofSection (ambientBaseMap ep ((ambientBundle ep).opens (galIndexPerm ep σ k))
      ((galPhaseUnit ep σ l * (galPhaseUnit ep σ k)⁻¹ : (O_ext ep)ˣ) : O_ext ep) *
      ambientCoordSection ep (galIndexPerm ep σ k) (galIndexPerm ep σ l)) A t =
      PointFn.ofSection (ambientBaseMap ep ⊤
        ((galPhaseUnit ep σ l * (galPhaseUnit ep σ k)⁻¹ : (O_ext ep)ˣ) : O_ext ep)) A t *
        (ambientBundle ep).transition (galIndexPerm ep σ k) (galIndexPerm ep σ l) A t := by
  have hm := congrFun (congrFun ((PointFn.ofSection (U := (ambientBundle ep).opens
      (galIndexPerm ep σ k))).map_mul
      (ambientBaseMap ep ((ambientBundle ep).opens (galIndexPerm ep σ k))
        ((galPhaseUnit ep σ l * (galPhaseUnit ep σ k)⁻¹ : (O_ext ep)ˣ) : O_ext ep))
      (ambientCoordSection ep (galIndexPerm ep σ k) (galIndexPerm ep σ l))) A) t
  exact hm.trans (congrArg₂ (· * ·) (ofSection_ambientBaseMap ep _ A t ht)
    (ofSection_ambientCoordSection ep _ _ A t ht))

private lemma ofSection_galProjSpaceHom_coord_eq (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (k l : ExtIndex ep) {A : CommRingCat} {t : Spec A ⟶ ambientProjSpace ep}
    (ht : LandsIn t ((ambientBundle ep).opens (galIndexPerm ep σ k))) :
    PointFn.ofSection ((galProjSpaceHom ep σ).appLE ((ambientBundle ep).opens k)
      ((ambientBundle ep).opens (galIndexPerm ep σ k))
      (galProjSpaceHom_preimage_opens ep σ k).ge (ambientCoordSection ep k l)) A t =
      PointFn.ofSection (ambientBaseMap ep ((ambientBundle ep).opens (galIndexPerm ep σ k))
        ((galPhaseUnit ep σ l * (galPhaseUnit ep σ k)⁻¹ : (O_ext ep)ˣ) : O_ext ep) *
        ambientCoordSection ep (galIndexPerm ep σ k) (galIndexPerm ep σ l)) A t := by
  rw [ofSection_galProjSpaceHom_coord ep σ k l ht, ofSection_rhs_coord ep σ k l ht]
  let φ : O_ext ep →+* A :=
    CommRingCat.Hom.hom (ambientBaseMap ep ⊤ ≫ PointFn.evalSection t landsIn_top)
  have hφ (c : O_ext ep) : PointFn.ofSection (ambientBaseMap ep ⊤ c) A t = φ c := by
    rw [PointFn.ofSection_eq landsIn_top]; rfl
  have hk_u : IsUnit (galUnitFn ep σ k A t) := isUnit_galUnitFn ep σ k A t
  refine hk_u.mul_right_cancel ?_
  rw [galProjSpaceHom_transition ep σ k l ht]
  change galUnitFn ep σ l A t * _ = _ * _ * galUnitFn ep σ k A t
  have hφ_k : galUnitFn ep σ k A t = φ (galPhaseUnit ep σ k : O_ext ep) := hφ _
  have hφ_l : galUnitFn ep σ l A t = φ (galPhaseUnit ep σ l : O_ext ep) := hφ _
  rw [hφ_k, hφ_l, hφ, mul_right_comm (φ _) _ (φ _), ← map_mul φ]
  have hu : ((galPhaseUnit ep σ l * (galPhaseUnit ep σ k)⁻¹ : (O_ext ep)ˣ) : O_ext ep) *
      (galPhaseUnit ep σ k : O_ext ep) = (galPhaseUnit ep σ l : O_ext ep) := by
    rw [← Units.val_mul, inv_mul_cancel_right]
  rw [hu]

theorem galProjSpaceHom_appLE_ambientCoordSection (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    (k l : ExtIndex ep) :
    (galProjSpaceHom ep σ).appLE ((ambientBundle ep).opens k)
        ((ambientBundle ep).opens (galIndexPerm ep σ k))
        (galProjSpaceHom_preimage_opens ep σ k).ge (ambientCoordSection ep k l) =
      ambientBaseMap ep ((ambientBundle ep).opens (galIndexPerm ep σ k))
          ((galPhaseUnit ep σ l * (galPhaseUnit ep σ k)⁻¹ : (O_ext ep)ˣ) : O_ext ep) *
        ambientCoordSection ep (galIndexPerm ep σ k) (galIndexPerm ep σ l) := by
  let U := (ambientBundle ep).opens (galIndexPerm ep σ k)
  have hU : IsAffineOpen U := isAffineOpen_ambientBundle ep (galIndexPerm ep σ k)
  have h_pt := ofSection_galProjSpaceHom_coord_eq ep σ k l (landsIn_fromSpec hU (𝟙 _))
  have h1 := PointFn.ofSection_map_fromSpec hU
    ((galProjSpaceHom ep σ).appLE ((ambientBundle ep).opens k) U
      (galProjSpaceHom_preimage_opens ep σ k).ge (ambientCoordSection ep k l)) (𝟙 _)
  have h2 := PointFn.ofSection_map_fromSpec hU
    (ambientBaseMap ep U
      ((galPhaseUnit ep σ l * (galPhaseUnit ep σ k)⁻¹ : (O_ext ep)ˣ) : O_ext ep) *
      ambientCoordSection ep (galIndexPerm ep σ k) (galIndexPerm ep σ l)) (𝟙 _)
  rw [Spec.map_id, Category.id_comp] at h1 h2
  exact h1.symm.trans (h_pt.trans h2)

private lemma galProjSpaceHom_appLE_coord_subst (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    {k k' : ExtIndex ep} (hk : galIndexPerm ep σ k = k') (l : ExtIndex ep)
    (hle : (ambientBundle ep).opens k' ≤ galProjSpaceHom ep σ ⁻¹ᵁ (ambientBundle ep).opens k) :
    (galProjSpaceHom ep σ).appLE ((ambientBundle ep).opens k) ((ambientBundle ep).opens k') hle
        (ambientCoordSection ep k l) =
      ambientBaseMap ep ((ambientBundle ep).opens k')
          ((galPhaseUnit ep σ l * (galPhaseUnit ep σ k)⁻¹ : (O_ext ep)ˣ) : O_ext ep) *
        ambientCoordSection ep k' (galIndexPerm ep σ l) := by
  subst hk
  exact galProjSpaceHom_appLE_ambientCoordSection ep σ k l

theorem galProjSpaceHom_appLE_ambientCoordSection_zero (ep : ExtParams P 𝔫 cl)
    (σ : Gal(K_ext ep/ℚ)) (l : ExtIndex ep) :
    (galProjSpaceHom ep σ).appLE ((ambientBundle ep).opens (Sum.inl (Sum.inl 0)))
        ((ambientBundle ep).opens (Sum.inl (Sum.inl 0)))
        (galProjSpaceHom_preimage_opens_zero ep σ).ge
        (ambientCoordSection ep (Sum.inl (Sum.inl 0)) l) =
      ambientBaseMap ep ((ambientBundle ep).opens (Sum.inl (Sum.inl 0)))
          (galPhaseUnit ep σ l : O_ext ep) *
        ambientCoordSection ep (Sum.inl (Sum.inl 0)) (galIndexPerm ep σ l) := by
  have h := galProjSpaceHom_appLE_coord_subst ep σ (galIndexPerm_zero ep σ) l
    (galProjSpaceHom_preimage_opens_zero ep σ).ge
  have hu : galPhaseUnit ep σ l * (galPhaseUnit ep σ (Sum.inl (Sum.inl 0)))⁻¹ =
      galPhaseUnit ep σ l := by rw [galPhaseUnit_denom, inv_one, mul_one]
  rw [hu] at h
  exact h

private lemma appLE_congr {X Y : Scheme} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) : f.appLE U V hf = g.appLE U V hg := by
  subst h; rfl

theorem galProjSpaceHom_appLE_ambientBaseMap (ep : ExtParams P 𝔫 cl) (σ : Gal(K_ext ep/ℚ))
    {U V : (ambientProjSpace ep).Opens} (hUV : V ≤ galProjSpaceHom ep σ ⁻¹ᵁ U) (c : O_ext ep) :
    (galProjSpaceHom ep σ).appLE U V hUV (ambientBaseMap ep U c) =
      ambientBaseMap ep V (ringOfIntegersAlgEquiv σ c) := by
  dsimp only [ambientBaseMap]
  change ((galProjSpaceHom ep σ).appLE U V hUV)
      (((Limits.prod.snd : ambientProjSpace ep ⟶ Spec (.of (O_ext ep))).appLE ⊤ U le_top)
        ((Scheme.ΓSpecIso (.of (O_ext ep))).inv c)) =
    ((Limits.prod.snd : ambientProjSpace ep ⟶ Spec (.of (O_ext ep))).appLE ⊤ V le_top)
      ((Scheme.ΓSpecIso (.of (O_ext ep))).inv (ringOfIntegersAlgEquiv σ c))
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE (galProjSpaceHom ep σ) Limits.prod.snd ⊤ U V le_top hUV,
    appLE_congr (galProjSpaceHom_snd ep σ) ⊤ V le_top le_top,
    ← Scheme.Hom.appLE_comp_appLE (Limits.prod.snd)
      (Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom)) ⊤ ⊤ V le_top le_top,
    CommRingCat.comp_apply]
  congr 1
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom)
  have h_app : (Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom)).appLE ⊤ ⊤ le_top =
      (Spec.map (CommRingCat.ofHom (ringOfIntegersAlgEquiv σ).toRingHom)).appTop := by
    dsimp [Scheme.Hom.appLE, Scheme.Hom.appTop]; simp; exact Category.comp_id _
  rw [h_app]
  exact congrArg (fun φ : CommRingCat.of (O_ext ep) ⟶ _ ↦ φ c) hnat.symm

end AmbientGaloisProj

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
