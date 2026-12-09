module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneNormModel
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspSmoothOpens
import Mathlib.Tactic.Lemma

/-!
# Global Smoothness of `X₁(M')_O ⟶ Spec O`

Covers `xOne O h5M hM'` by the open image of `Y₁(M')_O` (`smooth_restrict_yOneToXOne`) together
with smooth open neighborhoods around all points in the three cusp loci (`cusp₁_exists_smooth_open`,
`cusp₂_exists_smooth_open`, `cusp₃_exists_smooth_open`), concluding `smooth_xOne` and stalk
regularity `isRegularLocalRing_stalk_xOne`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma smooth_opensRange_of_openImmersion
    (O : Type) [CommRing O] [IsDomain O] [CharZero O]
    {M' : ℕ} [NeZero M'] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))
    {S : Scheme} (sMap : S ⟶ Spec (.of O)) (ι : S ⟶ xOne O h5M hM') [IsOpenImmersion ι]
    (h_over : ι ≫ (xOne O h5M hM' ↘ Spec (.of O)) = sMap)
    (U : S.Opens) (q : S) (hq : q ∈ U) (hsm : Smooth (U.ι ≫ sMap)) :
    ∃ V : (xOne O h5M hM').Opens, ι.base q ∈ V ∧ Smooth (V.ι ≫ (xOne O h5M hM' ↘ Spec (.of O))) := by
  let f := U.ι ≫ ι
  refine ⟨f.opensRange, ⟨⟨q, hq⟩, rfl⟩, ?_⟩
  rw [← Scheme.Hom.isoOpensRange_inv_comp f, Category.assoc]
  change Smooth ((Scheme.Hom.isoOpensRange f).inv ≫ U.ι ≫ ι ≫ (xOne O h5M hM' ↘ Spec (.of O)))
  rw [h_over]
  infer_instance

section GlobalSmooth

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))

private lemma smooth_xOne_at_finChart
    (p : PrimeSpectrum (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))) :
    ∃ V : (xOne O h5M hM').Opens,
      (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base p ∈ V ∧
        Smooth (V.ι ≫ (xOne O h5M hM' ↘ Spec (.of O))) := by
  by_cases hxY :
      (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base p ∈
        (yOneToXOne O h5M hM').opensRange
  · exact ⟨(yOneToXOne O h5M hM').opensRange, hxY, smooth_restrict_yOneToXOne O h5M hM'⟩
  · have hdisc : finiteChartFiveDisc O h5M hM' ∈ p.asIdeal := by
      by_contra hnot
      let _ : Algebra (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))
          (yOneBaseRing O M') := (finiteChartToYOneRingHom O h5M hM').toAlgebra
      have _ := isLocalization_away_finiteChartToYOne O h5M hM'
      have hp_mem : p ∈ Set.range (PrimeSpectrum.comap
          (algebraMap (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))
            (yOneBaseRing O M'))) := by
        rw [PrimeSpectrum.localization_away_comap_range (yOneBaseRing O M') (finiteChartFiveDisc O h5M hM')]
        exact hnot
      obtain ⟨qY, hqY⟩ := hp_mem
      have _ : IsAffine (EllObj.yOne (Spec (.of O)) M').base := isAffine_yOneBase O hM'
      let y : (EllObj.yOne (Spec (.of O)) M').base :=
        (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv.base qY
      have hy_img : (yOneToXOne O h5M hM').base y =
          (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base p := by
        change (yOneToFiniteChart O h5M hM' ≫
            projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base y = _
        rw [Scheme.Hom.comp_apply]
        congr 1
        dsimp only [yOneToFiniteChart, y]
        change ((EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv ≫
          (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom ≫
            Spec.map (CommRingCat.ofHom (finiteChartToYOneRingHom O h5M hM'))).base qY = p
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        exact hqY
      exact hxY ⟨y, hy_img⟩
    have hnot_both : ¬ (polyToFinChart O h5M hM' X ∈ p.asIdeal ∧
        polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1) ∈ p.asIdeal) := by
      rintro ⟨hx_in, hq_in⟩
      have h_id : polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1) -
          polyToFinChart O h5M hM' X * polyToFinChart O h5M hM' (X + 11) = -1 := by
        rw [← map_mul, ← map_sub]
        have hpoly : (X ^ 2 + 11 * X - 1 : O[X]) - X * (X + 11) = -1 := by ring
        rw [hpoly, map_neg, map_one]
      have h1 : (1 : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) ∈ p.asIdeal := by
        rw [← neg_neg (1 : _), ← h_id]
        exact p.asIdeal.neg_mem (p.asIdeal.sub_mem hq_in (p.asIdeal.mul_mem_right _ hx_in))
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hsplit : polyToFinChart O h5M hM' X ^ 5 ∈ p.asIdeal ∨
        polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1) ∈ p.asIdeal := by
      have heq : finiteChartFiveDisc O h5M hM' = polyToFinChart O h5M hM' X ^ 5 *
          polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1) := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, polyToFinChart_val, polyToFinChart_val]
        simp only [polyToXOneField, map_sub, map_add, map_pow, map_mul, map_ofNat, map_one,
          Polynomial.aeval_X, finiteChartFiveDisc, Subalgebra.coe_mul, Subalgebra.coe_pow,
          Subalgebra.coe_sub, Subalgebra.coe_add, Units.coe_integralClosureAdjoinGen]
        erw [show ((11 : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) :
            xOneField O M') = 11 from rfl,
          show ((1 : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) :
            xOneField O M') = 1 from rfl]
      exact p.isPrime.mem_or_mem (heq ▸ hdisc)
    rcases hsplit with hx5 | hq_in
    · have hx_in : polyToFinChart O h5M hM' X ∈ p.asIdeal := p.isPrime.mem_of_pow_mem 5 hx5
      have hq_not : polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1) ∉ p.asIdeal :=
        fun hq_in ↦ hnot_both ⟨hx_in, hq_in⟩
      obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap
          (algebraMap _ (cuspChartRing₁ O h5M hM'))) := by
        rw [PrimeSpectrum.localization_away_comap_range (cuspChartRing₁ O h5M hM')
          (polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1))]
        exact hq_not
      have hqf : cuspParam₁ O ∈ Ideal.comap (IsLocalization.Away.map (cuspBase₁ O)
          (cuspChartRing₁ O h5M hM') (polyToFinChart O h5M hM') (X ^ 2 + 11 * X - 1)) q.asIdeal := by
        dsimp only [cuspParam₁]
        rw [Ideal.mem_comap, IsLocalization.Away.map, IsLocalization.map_eq]
        change polyToFinChart O h5M hM' X ∈
          (PrimeSpectrum.comap (algebraMap _ (cuspChartRing₁ O h5M hM')) q).asIdeal
        rw [hq]
        exact hx_in
      obtain ⟨U, hqU, hsm⟩ := cusp₁_exists_smooth_open O h5M hM' q hqf
      obtain ⟨V, hV_mem, hV_sm⟩ := smooth_opensRange_of_openImmersion O h5M hM'
        (Spec.algebraMap O (cuspChartRing₁ O h5M hM')) (cuspChartι₁ O h5M hM')
        (cuspChartι₁_over O h5M hM') U q hqU hsm
      have hpt : (cuspChartι₁ O h5M hM').base q =
          (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base p := by
        change (Spec.map (CommRingCat.ofHom (algebraMap _ (cuspChartRing₁ O h5M hM'))) ≫
            projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM'))
            (q : Spec (.of (cuspChartRing₁ O h5M hM'))) = _
        erw [Scheme.Hom.comp_apply]
        exact congrArg (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base hq
      exact ⟨V, hpt ▸ hV_mem, hV_sm⟩
    · have hx_not : polyToFinChart O h5M hM' X ∉ p.asIdeal :=
        fun hx_in ↦ hnot_both ⟨hx_in, hq_in⟩
      obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap
          (algebraMap _ (cuspChartRing₂ O h5M hM'))) := by
        rw [PrimeSpectrum.localization_away_comap_range (cuspChartRing₂ O h5M hM')
          (polyToFinChart O h5M hM' X)]
        exact hx_not
      have hqf : cuspParam₂ O ∈ Ideal.comap (IsLocalization.Away.map (cuspBase₂ O)
          (cuspChartRing₂ O h5M hM') (polyToFinChart O h5M hM') X) q.asIdeal := by
        dsimp only [cuspParam₂]
        rw [Ideal.mem_comap, IsLocalization.Away.map, IsLocalization.map_eq]
        change polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1) ∈
          (PrimeSpectrum.comap (algebraMap _ (cuspChartRing₂ O h5M hM')) q).asIdeal
        rw [hq]
        exact hq_in
      obtain ⟨U, hqU, hsm⟩ := cusp₂_exists_smooth_open O h5M hM' q hqf
      obtain ⟨V, hV_mem, hV_sm⟩ := smooth_opensRange_of_openImmersion O h5M hM'
        (Spec.algebraMap O (cuspChartRing₂ O h5M hM')) (cuspChartι₂ O h5M hM')
        (cuspChartι₂_over O h5M hM') U q hqU hsm
      have hpt : (cuspChartι₂ O h5M hM').base q =
          (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base p := by
        change (Spec.map (CommRingCat.ofHom (algebraMap _ (cuspChartRing₂ O h5M hM'))) ≫
            projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM'))
            (q : Spec (.of (cuspChartRing₂ O h5M hM'))) = _
        erw [Scheme.Hom.comp_apply]
        exact congrArg (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base hq
      exact ⟨V, hpt ▸ hV_mem, hV_sm⟩

private lemma smooth_xOne_at_infChart
    (p' : PrimeSpectrum (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM')))
    (hxFin : (projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')).base p' ∉
      Set.range (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base) :
    ∃ V : (xOne O h5M hM').Opens,
      (projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')).base p' ∈ V ∧
        Smooth (V.ι ≫ (xOne O h5M hM' ↘ Spec (.of O))) := by
  let infR := projectiveLineNormalization.infinityChartRestriction O (xOneCoord O h5M hM')
  have hs_gen : polyInvToInfChart O h5M hM' X =
      (xOneCoord O h5M hM')⁻¹.integralClosureAdjoinGen O := by
    apply Subtype.ext
    rw [polyInvToInfChart_val]
    simp [polyInvToXOneField]
  have hs_mem : polyInvToInfChart O h5M hM' X ∈ p'.asIdeal := by
    by_contra hs_not
    let _ := (infR.toRingHom).toAlgebra
    have _ := projectiveLineNormalization.isLocalization_away_infinityChartRestriction O
      (xOneCoord O h5M hM')
    have hp_mem : p' ∈ Set.range (PrimeSpectrum.comap (algebraMap
        (projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM'))
        (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM')))) := by
      rw [PrimeSpectrum.localization_away_comap_range
        (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM'))
        ((xOneCoord O h5M hM')⁻¹.integralClosureAdjoinGen O), ← hs_gen]
      exact hs_not
    obtain ⟨qov, hqov⟩ := hp_mem
    have _ := IsOpenImmersion.of_isLocalization
      (S := projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM'))
      ((xOneCoord O h5M hM')⁻¹.integralClosureAdjoinGen O)
    have him : (projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')).base p' ∈
        ((Spec.map (CommRingCat.ofHom infR.toRingHom) ≫
          projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')) ''ᵁ ⊤ :
          (xOne O h5M hM').Opens) := by
      refine ⟨(qov : Spec (.of (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM')))),
        trivial, ?_⟩
      change (Spec.map (CommRingCat.ofHom infR.toRingHom) ≫
          projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM'))
          (qov : Spec (.of (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM')))) = _
      erw [Scheme.Hom.comp_apply]
      exact congrArg (projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')).base hqov
    rw [projectiveLineNormalization.image_specMap_infinityChartRestriction_comp_ιInfinity_top] at him
    exact hxFin (by obtain ⟨y, _, hy⟩ := him.1; exact ⟨y, hy⟩)
  have hd3_not : polyInvToInfChart O h5M hM' (1 + 11 * X - X ^ 2) ∉ p'.asIdeal := by
    intro hd_in
    have h_id : polyInvToInfChart O h5M hM' (1 + 11 * X - X ^ 2) -
        polyInvToInfChart O h5M hM' X * polyInvToInfChart O h5M hM' (11 - X) = 1 := by
      rw [← map_mul, ← map_sub]
      have hpoly : (1 + 11 * X - X ^ 2 : O[X]) - X * (11 - X) = 1 := by ring
      rw [hpoly, map_one]
    have h1 : (1 : projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM')) ∈ p'.asIdeal := by
      rw [← h_id]
      exact p'.asIdeal.sub_mem hd_in (p'.asIdeal.mul_mem_right _ hs_mem)
    exact p'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨q, hq⟩ : p' ∈ Set.range (PrimeSpectrum.comap
      (algebraMap _ (cuspChartRing₃ O h5M hM'))) := by
    rw [PrimeSpectrum.localization_away_comap_range (cuspChartRing₃ O h5M hM')
      (polyInvToInfChart O h5M hM' (1 + 11 * X - X ^ 2))]
    exact hd3_not
  have hqf : cuspParam₃ O ∈ Ideal.comap (IsLocalization.Away.map (cuspBase₃ O)
      (cuspChartRing₃ O h5M hM') (polyInvToInfChart O h5M hM') (1 + 11 * X - X ^ 2)) q.asIdeal := by
    dsimp only [cuspParam₃]
    rw [Ideal.mem_comap, IsLocalization.Away.map, IsLocalization.map_eq]
    change polyInvToInfChart O h5M hM' X ∈
      (PrimeSpectrum.comap (algebraMap _ (cuspChartRing₃ O h5M hM')) q).asIdeal
    rw [hq]
    exact hs_mem
  obtain ⟨U, hqU, hsm⟩ := cusp₃_exists_smooth_open O h5M hM' q hqf
  obtain ⟨V, hV_mem, hV_sm⟩ := smooth_opensRange_of_openImmersion O h5M hM'
    (Spec.algebraMap O (cuspChartRing₃ O h5M hM')) (cuspChartι₃ O h5M hM')
    (cuspChartι₃_over O h5M hM') U q hqU hsm
  have hpt : (cuspChartι₃ O h5M hM').base q =
      (projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')).base p' := by
    change (Spec.map (CommRingCat.ofHom (algebraMap _ (cuspChartRing₃ O h5M hM'))) ≫
        projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM'))
        (q : Spec (.of (cuspChartRing₃ O h5M hM'))) = _
    erw [Scheme.Hom.comp_apply]
    exact congrArg (projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')).base hq
  exact ⟨V, hpt ▸ hV_mem, hV_sm⟩

lemma smooth_xOne_at_point (x : xOne O h5M hM') :
    ∃ V : (xOne O h5M hM').Opens, x ∈ V ∧ Smooth (V.ι ≫ (xOne O h5M hM' ↘ Spec (.of O))) := by
  by_cases hxFin : x ∈ Set.range (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base
  · obtain ⟨p, rfl⟩ := hxFin
    exact smooth_xOne_at_finChart O h5M hM' p
  · have hxInf : x ∈ Set.range (projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')).base := by
      have hu : x ∈ Set.range (projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')).base ∪
          Set.range (projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')).base := by
        rw [projectiveLineNormalization.range_ιFinite_union_range_ιInfinity]; trivial
      exact hu.resolve_left hxFin
    obtain ⟨p', rfl⟩ := hxInf
    exact smooth_xOne_at_infChart O h5M hM' p' hxFin

/-- `X₁(M')_O ⟶ Spec O` is smooth globally (across `Y₁(M')` and all three cusp loci). -/
theorem smooth_xOne : Smooth (xOne O h5M hM' ↘ Spec (.of O)) := by
  let f := xOne O h5M hM' ↘ Spec (.of O)
  have haff : ∀ x : xOne O h5M hM', ∃ U : (xOne O h5M hM').affineOpens,
      x ∈ U.1 ∧ RingHom.Smooth (f.appLE ⊤ U.1 le_top).hom := by
    intro x
    obtain ⟨W, hxW, hsm⟩ := smooth_xOne_at_point O h5M hM' x
    obtain ⟨v, ⟨U, hU_aff, rfl⟩, hxv, hvW⟩ :=
      (Scheme.isBasis_affineOpens (xOne O h5M hM')).exists_subset_of_mem_open hxW W.isOpen
    have _ : IsAffine (U : Scheme) := hU_aff
    have hle_UW : (U : (xOne O h5M hM').Opens) ≤ W := hvW
    have hU_sm : Smooth (Scheme.Opens.ι U ≫ f) := by
      rw [← Scheme.homOfLE_ι (xOne O h5M hM') hle_UW, Category.assoc]
      exact MorphismProperty.comp_mem @Smooth _ _
        (instSmoothOfIsOpenImmersion ((xOne O h5M hM').homOfLE hle_UW)) hsm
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
  have htop : (⨆ x : xOne O h5M hM', (U x : (xOne O h5M hM').Opens)) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU_mem x⟩
  exact HasRingHomProperty.of_iSup_eq_top (P := @Smooth) U htop hU_sm

/-- Every stalk of `X₁(M')_O` is a regular local ring. -/
theorem isRegularLocalRing_stalk_xOne (x : xOne O h5M hM') :
    IsRegularLocalRing ((xOne O h5M hM').presheaf.stalk x) := by
  have _ := smooth_xOne O h5M hM'
  have _ : ∀ y : Spec (.of O), IsRegularLocalRing ((Spec (.of O)).presheaf.stalk y) := fun y ↦
    IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (.of O) y).symm.commRingCatIsoToRingEquiv
  exact TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
    (xOne O h5M hM' ↘ Spec (.of O)) x

end GlobalSmooth

end Lib.HilbertModularForms.Geometry.Classical.X1
