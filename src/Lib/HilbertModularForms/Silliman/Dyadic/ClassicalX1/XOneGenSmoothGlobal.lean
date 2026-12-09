module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenScheme
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSmooth
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSmoothAlg
import Mathlib.Tactic.Lemma

/-!
# Global Smoothness of `X₁(M')_O ⟶ Spec O` (`M' ≥ 4`, odd)

Covers `xOneGen O hM'4 hM'` by the globally smooth finite chart `Y₁(M')_O` together with smooth
open neighborhoods around all cusp points on `infChartGenCuspLoc O hM'4 hM'`
(`infCuspLoc_exists_smooth_open`), concluding `smooth_xOneGen` and stalk regularity
`isRegularLocalRing_stalk_xOneGen`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma smooth_opensRange_of_openImmersion_gen
    (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[2] O]
    {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]
    (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    {S : Scheme} (sMap : S ⟶ Spec (.of O)) (ι : S ⟶ xOneGen O hM'4 hM') [IsOpenImmersion ι]
    (h_over : ι ≫ (xOneGen O hM'4 hM' ↘ Spec (.of O)) = sMap)
    (U : S.Opens) (q : S) (hq : q ∈ U) (hsm : Smooth (U.ι ≫ sMap)) :
    ∃ V : (xOneGen O hM'4 hM').Opens,
      ι.base q ∈ V ∧ Smooth (V.ι ≫ (xOneGen O hM'4 hM' ↘ Spec (.of O))) := by
  let f := U.ι ≫ ι
  refine ⟨f.opensRange, ⟨⟨q, hq⟩, rfl⟩, ?_⟩
  rw [← Scheme.Hom.isoOpensRange_inv_comp f, Category.assoc]
  change Smooth ((Scheme.Hom.isoOpensRange f).inv ≫ U.ι ≫ ι ≫ (xOneGen O hM'4 hM' ↘ Spec (.of O)))
  rw [h_over]
  infer_instance

section GlobalSmoothGen

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]
variable (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))

private lemma smooth_xOneGen_at_finChart
    (p : PrimeSpectrum (projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM'))) :
    ∃ V : (xOneGen O hM'4 hM').Opens,
      (projectiveLineNormalization.ιFinite O (xOneGenCoord O hM'4 hM')).base p ∈ V ∧
        Smooth (V.ι ≫ (xOneGen O hM'4 hM' ↘ Spec (.of O))) := by
  let ι := projectiveLineNormalization.ιFinite O (xOneGenCoord O hM'4 hM')
  refine smooth_opensRange_of_openImmersion_gen O hM'4 hM'
    (Spec.algebraMap O _) ι (projectiveLineNormalization.ιFinite_over O _) ⊤ p trivial ?_
  have _ : Smooth (Spec.algebraMap O (projectiveLineNormalization.finiteChart O
      (xOneGenCoord O hM'4 hM'))) := smooth_finiteChartGen O hM'4 hM'
  infer_instance

private lemma smooth_xOneGen_at_infChart (hM'5 : 5 ≤ M')
    (p' : PrimeSpectrum (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')))
    (hxFin : (projectiveLineNormalization.ιInfinity O (xOneGenCoord O hM'4 hM')).base p' ∉
      Set.range (projectiveLineNormalization.ιFinite O (xOneGenCoord O hM'4 hM')).base) :
    ∃ V : (xOneGen O hM'4 hM').Opens,
      (projectiveLineNormalization.ιInfinity O (xOneGenCoord O hM'4 hM')).base p' ∈ V ∧
        Smooth (V.ι ≫ (xOneGen O hM'4 hM' ↘ Spec (.of O))) := by
  let u := xOneGenCoord O hM'4 hM'
  have hs_mem : sInfGen O hM'4 hM' ∈ p'.asIdeal := by
    by_contra hs_not
    let infR := projectiveLineNormalization.infinityChartRestriction O u
    let _ : Algebra (projectiveLineNormalization.infinityChart O u)
        (projectiveLineNormalization.overlapChart O u) := infR.toRingHom.toAlgebra
    let _ : IsLocalization.Away (sInfGen O hM'4 hM')
        (projectiveLineNormalization.overlapChart O u) := by
      change IsLocalization.Away ((u⁻¹).integralClosureAdjoinGen O)
        (projectiveLineNormalization.overlapChart O u)
      exact projectiveLineNormalization.isLocalization_away_infinityChartRestriction O u
    obtain ⟨qov, hqov⟩ : p' ∈ Set.range (PrimeSpectrum.comap infR.toRingHom) := by
      change p' ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (projectiveLineNormalization.infinityChart O u)
          (projectiveLineNormalization.overlapChart O u)))
      rw [PrimeSpectrum.localization_away_comap_range
        (projectiveLineNormalization.overlapChart O u) (sInfGen O hM'4 hM')]
      exact hs_not
    let finR := projectiveLineNormalization.finiteChartRestriction O u
    have hcomp : Spec.map (CommRingCat.ofHom finR.toRingHom) ≫
        projectiveLineNormalization.ιFinite O u =
        Spec.map (CommRingCat.ofHom infR.toRingHom) ≫
          projectiveLineNormalization.ιInfinity O u :=
      projectiveLineNormalization.condition O u
    have hpt : (projectiveLineNormalization.ιFinite O u).base
        (Spec.map (CommRingCat.ofHom finR.toRingHom) qov) =
        (projectiveLineNormalization.ιInfinity O u).base p' := by
      change (Spec.map (CommRingCat.ofHom finR.toRingHom) ≫
          projectiveLineNormalization.ιFinite O u) qov = _
      rw [hcomp]
      change (projectiveLineNormalization.ιInfinity O u).base
        (Spec.map (CommRingCat.ofHom infR.toRingHom) qov) = _
      exact congrArg (projectiveLineNormalization.ιInfinity O u).base hqov
    exact hxFin ⟨_, hpt⟩
  have h1728_not : 1 + 1728 * sInfGen O hM'4 hM' ∉ p'.asIdeal := by
    intro hmem
    have h1 : (1 : projectiveLineNormalization.infinityChart O u) ∈ p'.asIdeal := by
      have hid : (1 + 1728 * sInfGen O hM'4 hM') - 1728 * sInfGen O hM'4 hM' = 1 := by ring
      rw [← hid]
      exact p'.asIdeal.sub_mem hmem (p'.asIdeal.mul_mem_left 1728 hs_mem)
    exact p'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨q, hq⟩ : p' ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (projectiveLineNormalization.infinityChart O u)
        (infChartGenCuspLoc O hM'4 hM'))) := by
    rw [PrimeSpectrum.localization_away_comap_range
      (infChartGenCuspLoc O hM'4 hM') (1 + 1728 * sInfGen O hM'4 hM')]
    exact h1728_not
  have hqf : algebraMap (projectiveLineNormalization.infinityChart O u)
      (infChartGenCuspLoc O hM'4 hM') (sInfGen O hM'4 hM') ∈ q.asIdeal := by
    change _ ∈ (PrimeSpectrum.comap _ q).asIdeal
    rw [hq]
    exact hs_mem
  obtain ⟨U, hqU, hsm⟩ := infCuspLoc_exists_smooth_open O hM'4 hM' hM'5 q hqf
  let ιInfLoc : Spec (.of (infChartGenCuspLoc O hM'4 hM')) ⟶ xOneGen O hM'4 hM' :=
    Spec.map (CommRingCat.ofHom (algebraMap _ (infChartGenCuspLoc O hM'4 hM'))) ≫
      projectiveLineNormalization.ιInfinity O u
  have _ : IsOpenImmersion ιInfLoc := by
    have _ : IsOpenImmersion
        (Spec.map (CommRingCat.ofHom (algebraMap (projectiveLineNormalization.infinityChart O u)
          (infChartGenCuspLoc O hM'4 hM')))) :=
      IsOpenImmersion.of_isLocalization (1 + 1728 * sInfGen O hM'4 hM')
    infer_instance
  have h_over : ιInfLoc ≫ (xOneGen O hM'4 hM' ↘ Spec (.of O)) =
      Spec.algebraMap O (infChartGenCuspLoc O hM'4 hM') := by
    dsimp only [ιInfLoc]
    rw [Category.assoc, projectiveLineNormalization.ιInfinity_over,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨V, hV_mem, hV_sm⟩ := smooth_opensRange_of_openImmersion_gen O hM'4 hM'
    (Spec.algebraMap O (infChartGenCuspLoc O hM'4 hM')) ιInfLoc h_over U q hqU hsm
  have hpt : ιInfLoc.base q = (projectiveLineNormalization.ιInfinity O u).base p' := by
    dsimp only [ιInfLoc]
    erw [Scheme.Hom.comp_apply]
    exact congrArg (projectiveLineNormalization.ιInfinity O u).base hq
  exact ⟨V, hpt ▸ hV_mem, hV_sm⟩

private lemma smooth_xOneGen_at_point (hM'5 : 5 ≤ M') (x : xOneGen O hM'4 hM') :
    ∃ V : (xOneGen O hM'4 hM').Opens, x ∈ V ∧ Smooth (V.ι ≫ (xOneGen O hM'4 hM' ↘ Spec (.of O))) := by
  by_cases hxFin : x ∈ Set.range (projectiveLineNormalization.ιFinite O (xOneGenCoord O hM'4 hM')).base
  · obtain ⟨p, rfl⟩ := hxFin
    exact smooth_xOneGen_at_finChart O hM'4 hM' p
  · have hxInf : x ∈ Set.range (projectiveLineNormalization.ιInfinity O (xOneGenCoord O hM'4 hM')).base := by
      have hu : x ∈ Set.range (projectiveLineNormalization.ιFinite O (xOneGenCoord O hM'4 hM')).base ∪
          Set.range (projectiveLineNormalization.ιInfinity O (xOneGenCoord O hM'4 hM')).base := by
        rw [projectiveLineNormalization.range_ιFinite_union_range_ιInfinity]; trivial
      exact hu.resolve_left hxFin
    obtain ⟨p', rfl⟩ := hxInf
    exact smooth_xOneGen_at_infChart O hM'4 hM' hM'5 p' hxFin

/-- `xOneGen O hM'4 hM' ⟶ Spec O` is globally smooth. -/
theorem smooth_xOneGen (hM'5 : 5 ≤ M') : Smooth (xOneGen O hM'4 hM' ↘ Spec (.of O)) := by
  let f := xOneGen O hM'4 hM' ↘ Spec (.of O)
  have haff : ∀ x : xOneGen O hM'4 hM', ∃ U : (xOneGen O hM'4 hM').affineOpens,
      x ∈ U.1 ∧ RingHom.Smooth (f.appLE ⊤ U.1 le_top).hom := by
    intro x
    obtain ⟨W, hxW, hsm⟩ := smooth_xOneGen_at_point O hM'4 hM' hM'5 x
    obtain ⟨v, ⟨U, hU_aff, rfl⟩, hxv, hvW⟩ :=
      (Scheme.isBasis_affineOpens (xOneGen O hM'4 hM')).exists_subset_of_mem_open hxW W.isOpen
    have _ : IsAffine (U : Scheme) := hU_aff
    have hle_UW : (U : (xOneGen O hM'4 hM').Opens) ≤ W := hvW
    have hU_sm : Smooth (Scheme.Opens.ι U ≫ f) := by
      rw [← Scheme.homOfLE_ι (xOneGen O hM'4 hM') hle_UW, Category.assoc]
      exact MorphismProperty.comp_mem @Smooth _ _
        (instSmoothOfIsOpenImmersion ((xOneGen O hM'4 hM').homOfLE hle_UW)) hsm
    have hcomp_sm : RingHom.Smooth ((Scheme.Opens.ι U ≫ f).appLE ⊤ ⊤ le_top).hom :=
      HasRingHomProperty.appLE @Smooth (Scheme.Opens.ι U ≫ f) hU_sm
        ⟨⊤, isAffineOpen_top (Spec (.of O))⟩ ⟨⊤, isAffineOpen_top (U : Scheme)⟩ le_top
    have hle : ⊤ ≤ Scheme.Opens.ι U ⁻¹ᵁ U := by simp
    have happ : (Scheme.Opens.ι U ≫ f).appLE ⊤ ⊤ le_top =
        f.appLE ⊤ U le_top ≫ (Scheme.Opens.ι U).appLE U ⊤ hle :=
      (Scheme.Hom.appLE_comp_appLE (Scheme.Opens.ι U) f ⊤ U ⊤ le_top hle).symm
    have hinv_sm : RingHom.Smooth (inv ((Scheme.Opens.ι U).appLE U ⊤ hle)).hom :=
      RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
    have hU_eq : f.appLE ⊤ U le_top =
        (Scheme.Opens.ι U ≫ f).appLE ⊤ ⊤ le_top ≫ inv ((Scheme.Opens.ι U).appLE U ⊤ hle) := by
      rw [happ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    refine ⟨⟨U, hU_aff⟩, hxv, ?_⟩
    rw [hU_eq]
    exact RingHom.Smooth.comp hcomp_sm hinv_sm
  choose U hU_mem hU_sm using haff
  have htop : (⨆ x : xOneGen O hM'4 hM', (U x : (xOneGen O hM'4 hM').Opens)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU_mem x⟩
  exact HasRingHomProperty.of_iSup_eq_top (P := @Smooth) U htop hU_sm

/-- Every stalk of `xOneGen O hM'4 hM'` is a regular local ring. -/
theorem isRegularLocalRing_stalk_xOneGen (hM'5 : 5 ≤ M') (x : xOneGen O hM'4 hM') :
    IsRegularLocalRing ((xOneGen O hM'4 hM').presheaf.stalk x) := by
  have _ := smooth_xOneGen O hM'4 hM' hM'5
  exact TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
    (xOneGen O hM'4 hM' ↘ Spec (.of O)) x

end GlobalSmoothGen

end Lib.HilbertModularForms.Geometry.Classical.X1
