module

public import Lib.HilbertModularForms.Geometry.Engine.EquivariantPiSegre
public import Lib.HilbertModularForms.Geometry.Engine.ProjectivePermAction
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.Restrict

/-!
# Glued Invariant Morphism `Proj (homogeneousSubmodule κ O) ⟶ Proj (homogeneousSubmodule vg.T O)`

Glues `veroneseLift` on `vgOpenCover O κ G vg` into `projToVeronese O κ G vg`, proves
`projToVeronese_toSpecCoeff`, `projToVeronese_preimage_basicOpen`, `isFinite_projToVeronese`,
and `G`-invariance `projPermAction_hom_comp_projToVeronese`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization MvPolynomial
  TauCeti.MvPolynomial

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

section GluedMap

variable (O κ G : Type) [CommRing O] [Group G] [MulAction G κ] [Fintype G]
  (vg : GradedVeroneseData O κ G)

noncomputable def projToVeroneseChart (t : vg.T) :
    Spec (.of (Away (homogeneousSubmodule κ O) (vgElem O κ G vg t))) ⟶
      Proj (homogeneousSubmodule vg.T O) :=
  Spec.map (CommRingCat.ofHom (veroneseLift O κ G vg t)) ≫
    Proj.awayι (homogeneousSubmodule vg.T O) (X t) (mem_X O t) one_pos

lemma awayLift_comp_ringHom {σ A R S : Type} [CommRing A] [CommRing R] [CommRing S]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (φ : A →+* R) (hφ : IsUnit (φ f)) (θ : R →+* S) :
    θ.comp (Away.lift 𝒜 φ hφ) = Away.lift 𝒜 (θ.comp φ) (RingHom.isUnit_map θ hφ) := by
  ext z
  obtain ⟨k, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
  simp [Away.lift_mk]

private lemma toSpecΓ_specMap_ΓSpecIso_inv (R : Type) [CommRing R] :
    (Spec (.of R)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv = 𝟙 (Spec (.of R)) := by
  have h := Scheme.isoSpec_Spec_hom (.of R)
  rw [Scheme.isoSpec_hom] at h
  rw [h, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]

omit [Fintype G] in
private lemma projToVeroneseChart_eq_fromOfGlobalSections {t : vg.T} {R : Type} [CommRing R]
    (θ : Away (homogeneousSubmodule κ O) (vgElem O κ G vg t) →+* R) :
    let ψ : MvPolynomial vg.T O →+* Γ(Spec (.of R), ⊤) :=
      (Scheme.ΓSpecIso (.of R)).inv.hom.comp (θ.comp (veroneseEval O κ G vg t))
    Spec.map (CommRingCat.ofHom θ) ≫ projToVeroneseChart O κ G vg t =
      Proj.fromOfGlobalSections (homogeneousSubmodule vg.T O) ψ (by
        rw [irrelevant_eq_span_X, Ideal.map_span, Ideal.eq_top_iff_one]
        have hu : IsUnit (ψ (X t)) := by simp [ψ, veroneseEval_self]
        have h1 : (1 : Γ(Spec (.of R), ⊤)) = ↑(hu.unit⁻¹) * ψ (X t) := by
          calc (1 : Γ(Spec (.of R), ⊤)) = ↑(hu.unit⁻¹) * ↑hu.unit := (Units.inv_mul hu.unit).symm
            _ = ↑(hu.unit⁻¹) * ψ (X t) := by rw [hu.unit_spec]
        rw [h1]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨X t, ⟨t, rfl⟩, rfl⟩)) := by
  intro ψ
  have hu : IsUnit (ψ (X t)) := by simp [ψ, veroneseEval_self]
  have hfrom := Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift
    (𝒜 := homogeneousSubmodule vg.T O) ψ (by
      rw [irrelevant_eq_span_X, Ideal.map_span, Ideal.eq_top_iff_one]
      have h1 : (1 : Γ(Spec (.of R), ⊤)) = ↑(hu.unit⁻¹) * ψ (X t) := by
        calc (1 : Γ(Spec (.of R), ⊤)) = ↑(hu.unit⁻¹) * ↑hu.unit := (Units.inv_mul hu.unit).symm
          _ = ↑(hu.unit⁻¹) * ψ (X t) := by rw [hu.unit_spec]
      rw [h1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨X t, ⟨t, rfl⟩, rfl⟩))
    one_pos (mem_X O t) hu
  rw [hfrom]
  have hcomp : Away.lift (homogeneousSubmodule vg.T O) ψ hu =
      ((Scheme.ΓSpecIso (.of R)).inv.hom.comp θ).comp (veroneseLift O κ G vg t) := by
    rw [veroneseLift, awayLift_comp_ringHom (homogeneousSubmodule vg.T O) (d := 1) (mem_X O t)]
    rfl
  rw [hcomp, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc,
    CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, ← Category.assoc,
    ← Category.assoc, toSpecΓ_specMap_ΓSpecIso_inv, Category.id_comp, projToVeroneseChart,
    Category.assoc]

omit [Fintype G] in
private lemma mul_awayLift_mk {f g s x : MvPolynomial κ O} (hx : x = f * g)
    (hf : f ∈ homogeneousSubmodule κ O vg.D) (hs : s ∈ homogeneousSubmodule κ O (1 • vg.D)) :
    let L := Localization (Submonoid.powers x)
    have hfx : IsUnit (algebraMap (MvPolynomial κ O) L f) := by
      have hu := IsLocalization.map_units L ⟨x, Submonoid.mem_powers x⟩
      have heq : algebraMap (MvPolynomial κ O) L x =
          algebraMap (MvPolynomial κ O) L f * algebraMap (MvPolynomial κ O) L g := by
        rw [← map_mul, ← hx]
      rw [heq] at hu
      exact (IsUnit.mul_iff.mp hu).1
    algebraMap (MvPolynomial κ O) L f *
      Localization.awayLift (algebraMap (MvPolynomial κ O) L) f hfx
        (Away.mk (homogeneousSubmodule κ O) hf 1 s hs).val =
      algebraMap (MvPolynomial κ O) L s := by
  intro L hfx
  have hmk : algebraMap (MvPolynomial κ O) (Localization (Submonoid.powers f)) f *
      Localization.mk s ⟨f, Submonoid.mem_powers f⟩ =
      algebraMap (MvPolynomial κ O) (Localization (Submonoid.powers f)) s := by
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  calc algebraMap (MvPolynomial κ O) L f *
      Localization.awayLift (algebraMap (MvPolynomial κ O) L) f hfx
        (Away.mk (homogeneousSubmodule κ O) hf 1 s hs).val =
      Localization.awayLift (algebraMap (MvPolynomial κ O) L) f hfx
          (algebraMap (MvPolynomial κ O) _ f *
            Localization.mk s ⟨f, Submonoid.mem_powers f⟩) := by
        rw [map_mul, IsLocalization.Away.lift_eq, Away.val_mk]
        simp only [pow_one]
    _ = algebraMap (MvPolynomial κ O) L s := by rw [hmk, IsLocalization.Away.lift_eq]

lemma projToVeroneseChart_overlap (t₁ t₂ : vg.T) :
    Limits.pullback.fst ((vgOpenCover O κ G vg).f t₁) ((vgOpenCover O κ G vg).f t₂) ≫
        projToVeroneseChart O κ G vg t₁ =
      Limits.pullback.snd ((vgOpenCover O κ G vg).f t₁) ((vgOpenCover O κ G vg).f t₂) ≫
        projToVeroneseChart O κ G vg t₂ := by
  refine Proj.pullback_fst_awayι_comp_eq_snd_comp (vgElem_mem O κ G vg t₁) vg.hD
    (vgElem_mem O κ G vg t₂) vg.hD ?_
  let θ₁ := awayMap (homogeneousSubmodule κ O) (f := vgElem O κ G vg t₁)
    (vgElem_mem O κ G vg t₂) rfl
  let θ₂ := awayMap (homogeneousSubmodule κ O) (f := vgElem O κ G vg t₂)
    (vgElem_mem O κ G vg t₁) (mul_comm (vgElem O κ G vg t₁) (vgElem O κ G vg t₂))
  rw [projToVeroneseChart_eq_fromOfGlobalSections O κ G vg θ₁,
    projToVeroneseChart_eq_fromOfGlobalSections O κ G vg θ₂]
  have h12 : vgElem O κ G vg t₁ * vgElem O κ G vg t₂ ∈ homogeneousSubmodule κ O (vg.D + vg.D) :=
    SetLike.mul_mem_graded (vgElem_mem O κ G vg t₁) (vgElem_mem O κ G vg t₂)
  let R := Away (homogeneousSubmodule κ O) (vgElem O κ G vg t₁ * vgElem O κ G vg t₂)
  have hu_mem : vgElem O κ G vg t₁ ^ 2 ∈ homogeneousSubmodule κ O (1 • (vg.D + vg.D)) := by
    rw [one_smul, pow_two]
    exact SetLike.mul_mem_graded (vgElem_mem O κ G vg t₁) (vgElem_mem O κ G vg t₁)
  have hv_mem : vgElem O κ G vg t₂ ^ 2 ∈ homogeneousSubmodule κ O (1 • (vg.D + vg.D)) := by
    rw [one_smul, pow_two]
    exact SetLike.mul_mem_graded (vgElem_mem O κ G vg t₂) (vgElem_mem O κ G vg t₂)
  let u : R := Away.mk (homogeneousSubmodule κ O) h12 1 (vgElem O κ G vg t₁ ^ 2) hu_mem
  let v : R := Away.mk (homogeneousSubmodule κ O) h12 1 (vgElem O κ G vg t₂ ^ 2) hv_mem
  have huv : u * v = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, Away.val_mk,
      Away.val_mk, Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, pow_one]
    ring
  let cR : Rˣ := ⟨v, u, mul_comm u v ▸ huv, huv⟩
  let c : Γ(Spec (.of R), ⊤)ˣ := Units.map ((Scheme.ΓSpecIso (.of R)).inv.hom : R →* _) cR
  refine TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
    (homogeneousSubmodule vg.T O) _ _ c (fun n a ha ↦ ?_) _
  have hr (r : O) : θ₁ (veroneseEval O κ G vg t₁ (C r)) = θ₂ (veroneseEval O κ G vg t₂ (C r)) := by
    simp only [veroneseEval, eval₂Hom_C, θ₁, θ₂, HomogeneousLocalization.awayMap_algebraMap]
  have hx (s : vg.T) : θ₁ (veroneseEval O κ G vg t₁ (X s)) =
      v * θ₂ (veroneseEval O κ G vg t₂ (X s)) := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul]
    simp only [veroneseEval, eval₂Hom_X', HomogeneousLocalization.val_awayMap, θ₁, θ₂, v]
    set f₁₂ := vgElem O κ G vg t₁ * vgElem O κ G vg t₂
    set L := Localization (Submonoid.powers f₁₂)
    have hu₁₂ : IsUnit (algebraMap (MvPolynomial κ O) L f₁₂) :=
      IsLocalization.map_units L ⟨f₁₂, Submonoid.mem_powers f₁₂⟩
    apply (hu₁₂.pow 2).mul_left_cancel
    have hs_mem : vgElem O κ G vg s ∈ homogeneousSubmodule κ O (1 • vg.D) := by
      simpa [one_smul] using vgElem_mem O κ G vg s
    have hmul₁ := mul_awayLift_mk O κ G vg (g := vgElem O κ G vg t₂) rfl
      (vgElem_mem O κ G vg t₁) hs_mem
    have hmul₂ := mul_awayLift_mk O κ G vg (g := vgElem O κ G vg t₁)
      (mul_comm (vgElem O κ G vg t₁) (vgElem O κ G vg t₂)) (vgElem_mem O κ G vg t₂) hs_mem
    have hmulv : algebraMap (MvPolynomial κ O) L f₁₂ *
        (Away.mk (homogeneousSubmodule κ O) h12 1 (vgElem O κ G vg t₂ ^ 2) hv_mem).val =
        algebraMap (MvPolynomial κ O) L (vgElem O κ G vg t₂ ^ 2) := by
      rw [Away.val_mk, ← Localization.mk_one_eq_algebraMap,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      exact ⟨1, by simp [f₁₂]⟩
    set A := (Localization.awayLift (algebraMap (MvPolynomial κ O) L) (vgElem O κ G vg t₁) _)
      (Away.mk (homogeneousSubmodule κ O) (vgElem_mem O κ G vg t₁) 1 (vgElem O κ G vg s) hs_mem).val
    set B := (Localization.awayLift (algebraMap (MvPolynomial κ O) L) (vgElem O κ G vg t₂) _)
      (Away.mk (homogeneousSubmodule κ O) (vgElem_mem O κ G vg t₂) 1 (vgElem O κ G vg s) hs_mem).val
    set V := (Away.mk (homogeneousSubmodule κ O) h12 1 (vgElem O κ G vg t₂ ^ 2) hv_mem).val
    have hA : (algebraMap (MvPolynomial κ O) L f₁₂) ^ 2 * A =
        algebraMap (MvPolynomial κ O) L (vgElem O κ G vg t₂) *
          algebraMap (MvPolynomial κ O) L f₁₂ *
          algebraMap (MvPolynomial κ O) L (vgElem O κ G vg s) := by
      have hA' : (algebraMap _ L f₁₂) ^ 2 * A =
          (algebraMap _ L (vgElem O κ G vg t₂) * algebraMap _ L f₁₂) *
            (algebraMap _ L (vgElem O κ G vg t₁) * A) := by
        simp only [f₁₂, pow_two, map_mul]
        ring
      rw [hA', hmul₁]
    have hB : (algebraMap (MvPolynomial κ O) L f₁₂) ^ 2 * (V * B) =
        algebraMap (MvPolynomial κ O) L (vgElem O κ G vg t₂) *
          algebraMap (MvPolynomial κ O) L f₁₂ *
          algebraMap (MvPolynomial κ O) L (vgElem O κ G vg s) := by
      have hB1 : (algebraMap (MvPolynomial κ O) L f₁₂) ^ 2 * (V * B) =
          (algebraMap _ L f₁₂ * V) * (algebraMap _ L (vgElem O κ G vg t₂) * B) *
            algebraMap _ L (vgElem O κ G vg t₁) := by
        simp only [f₁₂, pow_two, map_mul]
        ring
      rw [hB1, hmulv, hmul₂]
      simp only [f₁₂, pow_two, map_mul]
      ring
    exact hA.trans hB.symm
  have hring : θ₁.comp (veroneseEval O κ G vg t₁) a =
      v ^ n * θ₂.comp (veroneseEval O κ G vg t₂) a := by
    rw [a.as_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdeg := ((mem_homogeneousSubmodule _ _).mp ha) (Finsupp.mem_support_iff.mp hd)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdeg
    rw [monomial_eq, map_mul, map_mul, Finsupp.prod]
    simp only [RingHom.comp_apply, map_prod, map_pow, hr]
    have hprod : (∏ i ∈ d.support, θ₁ (veroneseEval O κ G vg t₁ (X i)) ^ d i) =
        v ^ n * ∏ i ∈ d.support, θ₂ (veroneseEval O κ G vg t₂ (X i)) ^ d i := by
      rw [← hdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hx i, mul_pow]
    calc θ₂ (veroneseEval O κ G vg t₂ (C (a.coeff d))) *
          ∏ i ∈ d.support, θ₁ (veroneseEval O κ G vg t₁ (X i)) ^ d i =
        θ₂ (veroneseEval O κ G vg t₂ (C (a.coeff d))) *
          (v ^ n * ∏ i ∈ d.support, θ₂ (veroneseEval O κ G vg t₂ (X i)) ^ d i) := by rw [hprod]
      _ = v ^ n * (θ₂ (veroneseEval O κ G vg t₂ (C (a.coeff d))) *
          ∏ i ∈ d.support, θ₂ (veroneseEval O κ G vg t₂ (X i)) ^ d i) := by ring
  simpa [c, cR, R, RingHom.comp_apply] using congrArg ((Scheme.ΓSpecIso (.of R)).inv.hom) hring

/-- The finite `G`-invariant projective morphism
`Proj (homogeneousSubmodule κ O) ⟶ Proj (homogeneousSubmodule vg.T O)`. -/
noncomputable def projToVeronese :
    Proj (homogeneousSubmodule κ O) ⟶ Proj (homogeneousSubmodule vg.T O) :=
  (vgOpenCover O κ G vg).glueMorphisms (projToVeroneseChart O κ G vg)
    (projToVeroneseChart_overlap O κ G vg)

@[reassoc]
lemma awayι_comp_projToVeronese (t : vg.T) :
    Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t) (vgElem_mem O κ G vg t) vg.hD ≫
        projToVeronese O κ G vg =
      Spec.map (CommRingCat.ofHom (veroneseLift O κ G vg t)) ≫
        Proj.awayι (homogeneousSubmodule vg.T O) (X t) (mem_X O t) one_pos :=
  (vgOpenCover O κ G vg).ι_glueMorphisms _ _ t

/-- `projToVeronese` is a morphism over `Spec (.of O)`. -/
@[reassoc]
theorem projToVeronese_toSpecCoeff :
    projToVeronese O κ G vg ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O) =
      Proj.toSpecCoeff (homogeneousSubmodule κ O) := by
  refine (vgOpenCover O κ G vg).hom_ext _ _ fun (t : vg.T) ↦ ?_
  change Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t) (vgElem_mem O κ G vg t) vg.hD ≫
      projToVeronese O κ G vg ≫ Proj.toSpecCoeff (homogeneousSubmodule vg.T O) =
    Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t) (vgElem_mem O κ G vg t) vg.hD ≫
      Proj.toSpecCoeff (homogeneousSubmodule κ O)
  rw [awayι_comp_projToVeronese_assoc, Proj.awayι_toSpecCoeff, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, Proj.awayι_toSpecCoeff]
  congr 2
  refine RingHom.ext fun r ↦ ?_
  rw [RingHom.comp_apply, veroneseLift, HomogeneousLocalization.algebraMap_eq_comp,
    RingHom.comp_apply]
  change (Away.lift (homogeneousSubmodule vg.T O) (veroneseEval O κ G vg t) _)
      (algebraMap (homogeneousSubmodule vg.T O 0) _ (algebraMap O _ r)) = _
  rw [Away.lift_algebraMap, SetLike.GradeZero.coe_algebraMap]
  change veroneseEval O κ G vg t (C r) = _
  simp [veroneseEval]

/-- Preimage of `D₊(X t)` under `projToVeronese` is `D₊(vgElem t)`. -/
theorem projToVeronese_preimage_basicOpen (t : vg.T) :
    projToVeronese O κ G vg ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule vg.T O) (X t) =
      Proj.basicOpen (homogeneousSubmodule κ O) (vgElem O κ G vg t) := by
  have h1c (t' : vg.T) :
      (Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t')
          (vgElem_mem O κ G vg t') vg.hD ≫ projToVeronese O κ G vg) ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule vg.T O) (X t) =
      PrimeSpectrum.basicOpen (Away.mk (homogeneousSubmodule κ O) (vgElem_mem O κ G vg t') 1
        (vgElem O κ G vg t) (by simpa [one_smul] using vgElem_mem O κ G vg t)) := by
    rw [awayι_comp_projToVeronese, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen _ (mem_X O t') one_pos (mem_X O t) one_pos,
      isLocalizationElem_X, SpecMap_preimage_basicOpen]
    congr 1; simp [veroneseLift, veroneseEval, awayXRatio_def, Away.lift_mk]
  have h2c (t' : vg.T) :
      Proj.awayι (homogeneousSubmodule κ O) (vgElem O κ G vg t') (vgElem_mem O κ G vg t') vg.hD ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule κ O) (vgElem O κ G vg t) =
      PrimeSpectrum.basicOpen (Away.mk (homogeneousSubmodule κ O) (vgElem_mem O κ G vg t') 1
        (vgElem O κ G vg t) (by simpa [one_smul] using vgElem_mem O κ G vg t)) := by
    rw [Proj.awayι_preimage_basicOpen _ (vgElem_mem O κ G vg t') vg.hD
      (vgElem_mem O κ G vg t) vg.hD]
    have hpow : Away.isLocalizationElem (vgElem_mem O κ G vg t') (vgElem_mem O κ G vg t) =
        (Away.mk (homogeneousSubmodule κ O) (vgElem_mem O κ G vg t') 1
          (vgElem O κ G vg t) (by simpa [one_smul] using vgElem_mem O κ G vg t)) ^ vg.D := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_pow, Away.isLocalizationElem, Away.val_mk, Away.val_mk,
        Localization.mk_pow, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    rw [hpow, PrimeSpectrum.basicOpen_pow _ _ vg.hD]
  refine TopologicalSpace.Opens.ext (Set.ext fun x ↦ ?_)
  obtain ⟨y, hy⟩ := (vgOpenCover O κ G vg).covers x
  have hpre (t'' : vg.T) : (vgOpenCover O κ G vg).f t'' ⁻¹ᵁ
        (projToVeronese O κ G vg ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule vg.T O) (X t)) =
      (vgOpenCover O κ G vg).f t'' ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule κ O) (vgElem O κ G vg t) := by
    rw [← Scheme.Hom.comp_preimage]
    exact (h1c t'').trans (h2c t'').symm
  simpa [hy] using congrArg (fun U ↦ y ∈ U) (hpre ((vgOpenCover O κ G vg).idx x))

/-- `projToVeronese` is a finite morphism. -/
instance isFinite_projToVeronese [IsDomain O] [IsNoetherianRing O] [Fintype κ] :
    IsFinite (projToVeronese O κ G vg) := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite)
    (fun t : vg.T ↦ Proj.basicOpen (homogeneousSubmodule vg.T O) (X t))
    (Proj.iSup_basicOpen_eq_top _ _ (irrelevant_eq_span_X vg.T O).le) fun t ↦ ?_
  let e := Scheme.Hom.morphismRestrictArrowIso (projToVeronese O κ G vg)
    (Spec.map (CommRingCat.ofHom (veroneseLift O κ G vg t)))
    (awayι_comp_projToVeronese O κ G vg t)
    (by rw [Proj.opensRange_awayι, Proj.opensRange_awayι, projToVeronese_preimage_basicOpen])
  have hfin : IsFinite (Spec.map (CommRingCat.ofHom (veroneseLift O κ G vg t))) := by
    rw [IsFinite.SpecMap_iff]
    exact veroneseLift_finite O κ G vg t
  have hres : IsFinite (projToVeronese O κ G vg ∣_
      (Proj.awayι (homogeneousSubmodule vg.T O) (X t) (mem_X O t) one_pos).opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff @IsFinite e).mpr hfin
  rwa [Proj.opensRange_awayι] at hres

end GluedMap

end Lib.HilbertModularForms.Geometry.Engine
