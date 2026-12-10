module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DCoboundary
public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DCoboundaryBase
public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DOuterChart
public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DOuterLift
public import Lib.AlgebraicGeometry.Degeneration.DiskPerturbedCoords
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusRatPower
public import Lib.AlgebraicGeometry.Degeneration.TorusOpenSubgroup
import Lib.AlgebraicGeometry.Degeneration.BLExtend1DApproxBase
import Lib.AlgebraicGeometry.Degeneration.SwissCheeseGlue
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# 1D Thickened Approximate Extension via Swiss-Cheese Gluing

Constructs an approximate thickened 1D extension `u_til : Spec (Polyannulus K' 1 r₀) ⟶ A'`
of `u₁'` over a finite extension `K' / K`, matching `u₁' * D'.expPt β` on the unit circle with
`‖β i‖ ≤ r_cob`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

section Approx1D

private theorem approx_1D_extension_given_outer_chart {K κ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [Fintype κ] {g : ℕ}
    (A : Over (Spec (CommRingCat.of K))) [GrpObj A] [IsCommMonObj A] [SmoothOfRelativeDimension g A.hom]
    (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    (u₁ : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A)
    (F₁ : κ → Polyannulus K 1 (PolyannulusRadii.unit 1)) (hF₁_span : Ideal.span (Set.range F₁) = ⊤)
    (hF₁_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus K 1 (PolyannulusRadii.unit 1) →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₁.left) (fun j ↦ ψ (F₁ j)))
    {M : ℕ} (hM : 0 < M) (b : Fin M → K) (π_ε : Kˣ) (hb_norm : ∀ j, ‖b j‖ = 1)
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) (hπ1 : ‖(π_ε : K)‖ < 1)
    (j₀ : κ) (W' : A.left.Opens) (hW' : IsAffineOpen W') (hW'_le : W' ≤ L.opens j₀)
    (m' : ℕ) (C' : letI := A.hom.sectionsAlgebra W'; StandardSmoothChart K Γ(A.left, W') g m')
    (hFj₀_unit : IsUnit (algebraMap (Polyannulus K 1 (PolyannulusRadii.unit 1)) (SwissOuter b π_ε (PolyannulusRadii.unit 1)) (F₁ j₀)))
    (ψ₀ : letI := A.hom.sectionsAlgebra W'; Γ(A.left, W') →ₐ[K] SwissOuter b π_ε (PolyannulusRadii.unit 1))
    (hψ₀ : (overPtOfAffine A hW' ψ₀).left =
      Spec.map (CommRingCat.ofHom (algebraMap (Polyannulus K 1 (PolyannulusRadii.unit 1)) (SwissOuter b π_ε (PolyannulusRadii.unit 1)))) ≫ u₁.left) :
    let G := (exists_groupChart_at_one (g := g) A ⊤ (TopologicalSpace.Opens.mem_top _)).some
    let D := (nonempty_analyticGroupLogData G).some
    ∃ (r_cob : ℝ) (_ : ∀ (B : Type) [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]
        [CompleteSpace B] [NormedAlgebra K B] (t : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D.ε}),
        (∀ i, ‖t.1 i‖ ≤ r_cob) →
          (letI := A.hom.sectionsAlgebra G.W₀; ∀ j : Fin g, ‖D.expAlg t (D.C.evalHom (.X (.inl j))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inl j))))‖ < D.ε) ∧
          (letI := A.hom.sectionsAlgebra G.W₀; ∀ k : Fin D.m, ‖D.expAlg t (D.C.evalHom (.X (.inr k))) - algebraMap K B (G.eps (D.C.evalHom (.X (.inr k))))‖ < D.δ_rad))
        (_ : r_cob < D.ε) (r₀ : PolyannulusRadii 1) (hr₀_u : PolyannulusRadii.unit 1 ≤ r₀),
      (r₀.ρ 0 < 1 ∧ 1 < r₀.R 0) ∧
      ∃ (u_til : Over.mk (Spec.algebraMap K (Polyannulus K 1 r₀)) ⟶ A)
        (β : {t : Fin g → Polyannulus K 1 (PolyannulusRadii.unit 1) // ∀ i, ‖t i‖ ≤ D.ε}),
        (∀ i, ‖β.1 i‖ ≤ r_cob) ∧ specOver (Polyannulus.restrict hr₀_u) ≫ u_til = u₁ * D.expPt β := by
  let := A.hom.sectionsAlgebra W'
  let G := (exists_groupChart_at_one (g := g) A ⊤ (TopologicalSpace.Opens.mem_top _)).some
  let D := (nonempty_analyticGroupLogData G).some
  obtain ⟨r_cob, ⟨hr_cob0, hr_cob_lt⟩, hr_cob⟩ := exists_delta_coboundary_shrink D
  let P₁ := Polyannulus K 1 (PolyannulusRadii.unit 1); let O₁ := SwissOuter b π_ε (PolyannulusRadii.unit 1); let Ov := SwissOverlap K
  have hU_aff : IsAffinoidAlgebra K P₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)
  have _ : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := P₁) (fun _ : Fin M ↦ 1))) :=
    (hU_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  have _ : Nontrivial Ov := ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg norm h)⟩⟩
  have _ : Nontrivial O₁ := RingHom.domain_nontrivial (outerToOverlap hb_norm hb_sep hπ1 _ le_rfl hU_aff ⟨0, hM⟩).toRingHom
  have _ : NormOneClass O₁ := Ideal.Quotient.normOneClass
  obtain ⟨M_out, _, hLift⟩ := exists_swissOuter_algHom_lift hM hb_sep π_ε C' ψ₀
  let M_tot : ℝ := max M_out (max 1 ((∑ j : Fin g, ‖ψ₀ (C'.evalHom (.X (.inl j)))‖) + ∑ k : Fin m', ‖ψ₀ (C'.evalHom (.X (.inr k)))‖))
  have hM_tot : 0 ≤ M_tot := le_max_of_le_right (zero_le_one.trans (le_max_left _ _))
  have hψ0_inl (j : Fin g) : ‖ψ₀ (C'.evalHom (.X (.inl j)))‖ ≤ M_tot :=
    ((Finset.single_le_sum (f := fun i ↦ ‖ψ₀ (C'.evalHom (.X (.inl i)))‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).trans ((le_max_right 1 _).trans (le_max_right M_out _))
  have hψ0_inr (k : Fin m') : ‖ψ₀ (C'.evalHom (.X (.inr k)))‖ ≤ M_tot :=
    ((Finset.single_le_sum (f := fun i ↦ ‖ψ₀ (C'.evalHom (.X (.inr i)))‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).trans ((le_max_right 1 _).trans (le_max_right M_out _))
  let u₀ : O₁ˣ := hFj₀_unit.unit; let M_a : ℝ := max 1 ‖F₁ j₀‖; let R_exp := torusExpRadius K 1
  have hR_exp : 0 < R_exp := torusExpRadius_pos
  let ε_P : ℝ := min (1 / 2) (R_exp / (M_a * max 1 ‖((u₀⁻¹ : O₁ˣ) : O₁)‖ + 1))
  have hε_P : 0 < ε_P := lt_min (by norm_num) (div_pos hR_exp (by positivity))
  obtain ⟨M_P, _, δ_P, hδ_P, hP_lift⟩ := exists_swissOuter_unit_inv_lift hM hb_norm hb_sep hπ1 u₀ hε_P (min_le_left _ _)
  let ε_proj : ℝ := R_exp / max 1 M_P
  have hε_proj : 0 < ε_proj := div_pos hR_exp (zero_lt_one.trans_le (le_max_left _ _))
  let d_l (l : Fin M) := polyannulusToDisk hb_norm hπ1 (PolyannulusRadii.unit 1) le_rfl l
  let u₀_d (l : Fin M) : Over.mk (Spec.algebraMap K (SwissDisk K)) ⟶ A := specOver (d_l l) ≫ u₁
  let F₀_d (l : Fin M) (k : κ) : SwissDisk K := d_l l (F₁ k)
  have hF₀_d_span (l : Fin M) : Ideal.span (Set.range (F₀_d l)) = ⊤ := by
    change Ideal.span (Set.range ((d_l l).toRingHom ∘ F₁)) = ⊤; rw [Set.range_comp, ← Ideal.map_span, hF₁_span, Ideal.map_top]
  have hF₀_d_coords (l : Fin M) (B : Type) [CommRing B] (ψ : SwissDisk K →+* B) :
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ (u₀_d l).left) (fun k ↦ ψ (F₀_d l k)) := by
    rw [Over.comp_left, ← Category.assoc, show Spec.map (CommRingCat.ofHom ψ) ≫ (specOver (d_l l)).left =
      Spec.map (CommRingCat.ofHom (ψ.comp (d_l l).toRingHom)) by rw [CommRingCat.ofHom_comp, Spec.map_comp]; rfl]
    exact hF₁_coords B _
  choose η_disk hη_disk hDisk_pert using fun l : Fin M ↦
    exists_disk_perturbed_coords A L hL G D (u₀_d l) (F₀_d l) (hF₀_d_span l) (hF₀_d_coords l) hε_proj
  obtain ⟨r_exp_out, hr_exp_out, hMul_stay⟩ := exists_mul_stay_in_chart_of_norm_le A L hL G D hW' hW'_le C' hM_tot one_pos
  let η_target : ℝ := min r_cob (min r_exp_out (Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ η_disk))
  have hη_le_cob : η_target ≤ r_cob := min_le_left _ _
  have hη_le_exp : η_target ≤ r_exp_out := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_disk (l : Fin M) : η_target ≤ η_disk l := (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ l)))
  obtain ⟨r_in, δ_in, hr_in, hδ_in, hr_in_le, hδ_in_le, hLog⟩ :=
    D.exists_logOfAlg_norm_le (lt_min hr_cob0 (lt_min hr_exp_out.1 ((Finset.lt_inf'_iff _).mpr fun l _ ↦ (hη_disk l).1)))
  obtain ⟨ε_cl, hε_cl, hDiv⟩ := exists_div_in_groupChart_of_close A G D hW' C' hM_tot hr_in hδ_in
  obtain ⟨δ', hδ', hLift_r⟩ := hLift (lt_min hε_cl one_pos)
  let δ_max : ℝ := max δ' δ_P; have hδ_max1 : δ_max < 1 := max_lt hδ'.2 hδ_P.2
  obtain ⟨r₀, hr₀_rat, hr₀_bd⟩ := exists_ratPowerRadii_around_unit (K := K) (g := 1) (min (1 - δ_max) (δ_max⁻¹ - 1))
    (lt_min (sub_pos.mpr hδ_max1) (sub_pos.mpr ((one_lt_inv₀ (lt_max_of_lt_left hδ'.1)).mpr hδ_max1)))
  have hr₀_aff : IsAffinoidAlgebra K (Polyannulus K 1 r₀) := isAffinoidAlgebra_polyannulus_of_ratPower hr₀_rat
  have hr₀_u : PolyannulusRadii.unit 1 ≤ r₀ := fun i ↦ ⟨(hr₀_bd i).2.1.le, (hr₀_bd i).2.2.1.le⟩
  let O_r₀ := SwissOuter b π_ε r₀
  have _ : IsClosed (rationalIdeal (swissP b r₀) (swissPj b π_ε r₀) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r₀) (fun _ : Fin M ↦ 1))) :=
    (hr₀_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  have _ : Nontrivial O_r₀ := RingHom.domain_nontrivial (outerToOverlap hb_norm hb_sep hπ1 r₀ hr₀_u hr₀_aff ⟨0, hM⟩).toRingHom
  have _ : NormOneClass O_r₀ := Ideal.Quotient.normOneClass
  have hr₀_lo (i : Fin 1) : δ_max ≤ r₀.ρ i := by
    linarith [min_le_left (1 - δ_max) (δ_max⁻¹ - 1), (hr₀_bd i).1]
  have hr₀_hi (i : Fin 1) : r₀.R i ≤ δ_max⁻¹ := by
    linarith [min_le_right (1 - δ_max) (δ_max⁻¹ - 1), (hr₀_bd i).2.2.2]
  obtain ⟨ψ_r, hψ_inl, hψ_inr⟩ := hLift_r r₀ hr₀_u (fun i ↦
    ⟨(le_max_left δ' δ_P).trans (hr₀_lo i), (hr₀_hi i).trans (inv_anti₀ hδ'.1 (le_max_left δ' δ_P))⟩) hr₀_aff
  obtain ⟨P₀_r, hP₀_norm, hP₀_close⟩ := hP_lift r₀ hr₀_u (fun i ↦
    ⟨(le_max_right δ' δ_P).trans (hr₀_lo i), (hr₀_hi i).trans (inv_anti₀ hδ_P.1 (le_max_right δ' δ_P))⟩) hr₀_aff
  let π_r (l : Fin M) := outerToOverlap hb_norm hb_sep hπ1 r₀ hr₀_u hr₀_aff l
  let π_1 (l : Fin M) := outerToOverlap hb_norm hb_sep hπ1 (PolyannulusRadii.unit 1) le_rfl hU_aff l
  let π_d := diskToOverlap K
  have hOv_pt (l : Fin M) : (overPtOfAffine A hW' ((π_1 l).comp ψ₀)).left = Spec.map (CommRingCat.ofHom π_d.toRingHom) ≫ (u₀_d l).left := by
    rw [← specOver_comp_overPt A hW' (π_1 l) ψ₀, Over.comp_left]
    change Spec.map (CommRingCat.ofHom (π_1 l).toRingHom) ≫ (overPtOfAffine A hW' ψ₀).left = _
    dsimp only [u₀_d]; rw [Over.comp_left]
    change _ = Spec.map (CommRingCat.ofHom π_d.toRingHom) ≫ Spec.map (CommRingCat.ofHom (d_l l).toRingHom) ≫ u₁.left
    rw [hψ₀, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2; apply CommRingCat.hom_ext; ext a; simp [π_1, π_d, d_l, outerToOverlap_algebraMap]
  have hπ_comp (l : Fin M) (x : O_r₀) : π_r l x = π_1 l (outerRestrict b π_ε r₀ hr₀_u hr₀_aff x) :=
    AlgHom.congr_fun (outerToOverlap_comp_outerRestrict hM hb_norm hb_sep hπ1 r₀ hr₀_u hr₀_aff l).symm x
  choose p_l hp_l_eq hp_l_x hp_l_z using fun l : Fin M ↦ hDiv Ov ((π_r l).comp ψ_r) ((π_1 l).comp ψ₀)
    (fun j ↦ ⟨(norm_outerToOverlap_le hb_norm hb_sep hπ1 r₀ hr₀_u hr₀_aff l _).trans ((hψ_inl j).2.trans (le_max_left _ _)),
      (norm_outerToOverlap_le hb_norm hb_sep hπ1 _ le_rfl hU_aff l _).trans (hψ0_inl j)⟩)
    (fun k ↦ ⟨(norm_outerToOverlap_le hb_norm hb_sep hπ1 r₀ hr₀_u hr₀_aff l _).trans ((hψ_inr k).2.trans (le_max_left _ _)),
      (norm_outerToOverlap_le hb_norm hb_sep hπ1 _ le_rfl hU_aff l _).trans (hψ0_inr k)⟩)
    (fun j ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hπ_comp, norm_sub_rev, ← map_sub]
      exact (norm_outerToOverlap_le hb_norm hb_sep hπ1 _ le_rfl hU_aff l _).trans ((hψ_inl j).1.le.trans (min_le_left _ _)))
    (fun k ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hπ_comp, norm_sub_rev, ← map_sub]
      exact (norm_outerToOverlap_le hb_norm hb_sep hπ1 _ le_rfl hU_aff l _).trans ((hψ_inr k).1.le.trans (min_le_left _ _)))
  let β_l (l : Fin M) := D.logOfAlg (p_l l) (fun j ↦ (hp_l_x l j).trans hr_in_le) (fun k ↦ (hp_l_z l k).trans hδ_in_le)
  choose h0_arr hd_arr hh0_norm hhd_norm hsplit_arr using fun i : Fin g ↦
    swissCheese_cech1_split hM hb_norm hb_sep hπ1 r₀ hr₀_u hr₀_aff (fun l ↦ (β_l l).1 i) (fun l ↦ hLog (p_l l) (hp_l_x l) (hp_l_z l) i)
  let h0 : {t : Fin g → O_r₀ // ∀ i, ‖t i‖ ≤ D.ε} := ⟨h0_arr, fun i ↦ (hh0_norm i).trans (hη_le_exp.trans hr_exp_out.2.le)⟩
  let hd (l : Fin M) : {t : Fin g → SwissDisk K // ∀ i, ‖t i‖ ≤ D.ε} :=
    ⟨fun i ↦ hd_arr i l, fun i ↦ (hhd_norm i l).trans ((hη_le_disk l).trans (hη_disk l).2.le)⟩
  choose F'_d hF'_d_span hF'_d_dist hF'_d_coords using fun l : Fin M ↦ hDisk_pert l (hd l) (fun i ↦ (hhd_norm i l).trans (hη_le_disk l))
  obtain ⟨hu'_0_lands, _⟩ := hMul_stay O_r₀ ψ_r (fun j ↦ (hψ_inl j).2.trans (le_max_left _ _))
    (fun k ↦ (hψ_inr k).2.trans (le_max_left _ _)) h0 (fun i ↦ (hh0_norm i).trans hη_le_exp)
  let u'_0 := overPtOfAffine A hW' ψ_r * D.expPt h0
  let F'_0 (k : κ) : O_r₀ := L.transition j₀ k (.of O_r₀) u'_0.left
  have hF'_0_coords (B : Type) [CommRing B] (ψ : O_r₀ →+* B) :
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u'_0.left) (fun k ↦ ψ (F'_0 k)) := by
    have htr (k : κ) : L.transition j₀ k (.of B) (Spec.map (CommRingCat.ofHom ψ) ≫ u'_0.left) = ψ (F'_0 k) :=
      hL.isLinearSystem.isRegularOn_transition j₀ k (CommRingCat.ofHom ψ) u'_0.left hu'_0_lands
    have h1 : L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u'_0.left)
        (fun j ↦ L.transition j₀ j (.of B) (Spec.map (CommRingCat.ofHom ψ) ≫ u'_0.left)) :=
      hL.isLinearSystem.isHomogeneousCoords_transition (hu'_0_lands.comp (Spec.map (CommRingCat.ofHom ψ)))
    simpa only [htr] using h1
  let u'_d (l : Fin M) := u₀_d l * D.expPt (hd l)
  have h_agree (l : Fin M) : Spec.map (CommRingCat.ofHom (π_r l).toRingHom) ≫ u'_0.left = Spec.map (CommRingCat.ofHom π_d.toRingHom) ≫ (u'_d l).left := by
    change (specOver (π_r l)).left ≫ u'_0.left = (specOver π_d).left ≫ (u'_d l).left
    rw [← Over.comp_left, ← Over.comp_left]; congr 1
    dsimp only [u'_0, u'_d]
    rw [specOver_comp_mul, specOver_comp_overPt, specOver_comp_expPt D (π_r l) (norm_outerToOverlap_le hb_norm hb_sep hπ1 r₀ hr₀_u hr₀_aff l),
      specOver_comp_mul, specOver_comp_expPt D π_d norm_diskToOverlap_le,
      show specOver π_d ≫ u₀_d l = overPtOfAffine A hW' ((π_1 l).comp ψ₀) from Over.OverMorphism.ext (by rw [Over.comp_left]; exact (hOv_pt l).symm),
      ← inv_mul_cancel_right (overPtOfAffine A hW' ((π_r l).comp ψ_r)) (overPtOfAffine A hW' ((π_1 l).comp ψ₀)),
      hp_l_eq l, congrArg G.pointOfAlgHom (D.expAlg_logOfAlg (p_l l) _ _).symm, ← AnalyticGroupLogData.expPt,
      mul_comm (D.expPt _) (overPtOfAffine A hW' ((π_1 l).comp ψ₀)), mul_assoc, expPt_mul']
    congr 2; apply Subtype.ext; funext i
    change (β_l l).1 i + π_r l (h0_arr i) = π_d (hd_arr i l)
    rw [← hsplit_arr i l, sub_add_cancel]
  have h_close (l : Fin M) : ‖π_d (F'_d l j₀) * π_r l ((P₀_r⁻¹ : _ˣ) : _) - 1‖ ≤ R_exp := by
    have ha0_b0 : π_d (F₀_d l j₀) * π_1 l ((u₀⁻¹ : _ˣ) : _) = 1 := by
      have : π_d (F₀_d l j₀) = π_1 l (u₀ : O₁) := by simp [F₀_d, d_l, π_1, π_d, u₀, outerToOverlap_algebraMap]
      rw [this, ← map_mul, u₀.mul_inv, map_one]
    have hsp : ∀ x x0 y y0 : Ov, x0 * y0 = 1 → x * y - 1 = (x - x0) * y + x0 * (y - y0) := fun _ _ _ _ h ↦ by rw [← h]; ring
    rw [hsp _ (π_d (F₀_d l j₀)) _ (π_1 l ((u₀⁻¹ : _ˣ) : _)) ha0_b0, ← map_sub]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((norm_mul_le _ _).trans ((mul_le_mul ((norm_diskToOverlap_le _).trans (hF'_d_dist l j₀))
        ((norm_outerToOverlap_le hb_norm hb_sep hπ1 r₀ hr₀_u hr₀_aff l _).trans hP₀_norm) (norm_nonneg _)
        hε_proj.le).trans <| (mul_le_mul_of_nonneg_left (le_max_right 1 M_P) hε_proj.le).trans_eq
          (div_mul_cancel₀ _ (zero_lt_one.trans_le (le_max_left 1 M_P)).ne'))) ?_)
    have h1 : ‖π_d (F₀_d l j₀)‖ ≤ M_a := (norm_diskToOverlap_le _).trans ((norm_polyannulusToDisk_le hb_norm hπ1 _ le_rfl l _).trans (le_max_right 1 _))
    refine (norm_mul_le _ _).trans ((mul_le_mul h1 (hP₀_close l) (norm_nonneg _) (by positivity)).trans ?_)
    rw [show M_a * (max 1 ‖((u₀⁻¹ : O₁ˣ) : O₁)‖ * ε_P) = (M_a * max 1 ‖((u₀⁻¹ : O₁ˣ) : O₁)‖) * ε_P by ring]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith [hR_exp])
  obtain ⟨u_til, hu_til_0, hu_til_d⟩ := exists_swissCheese_proj_glue hM hb_norm hb_sep hπ1 r₀ hr₀_u hr₀_aff A L hL j₀
    u'_0 F'_0 (L.transition_self j₀ (.of O_r₀) u'_0.left hu'_0_lands) hF'_0_coords u'_d F'_d hF'_d_span hF'_d_coords h_agree P₀_r h_close
  let resO := outerRestrict b π_ε r₀ hr₀_u hr₀_aff
  obtain ⟨p_out, hp_out_eq, hp_out_x, hp_out_z⟩ := hDiv O₁ (resO.comp ψ_r) ψ₀
    (fun j ↦ ⟨(norm_outerRestrict_le hM hb_sep π_ε r₀ hr₀_u hr₀_aff _).trans ((hψ_inl j).2.trans (le_max_left _ _)), hψ0_inl j⟩)
    (fun k ↦ ⟨(norm_outerRestrict_le hM hb_sep π_ε r₀ hr₀_u hr₀_aff _).trans ((hψ_inr k).2.trans (le_max_left _ _)), hψ0_inr k⟩)
    (fun j ↦ by rw [AlgHom.comp_apply, norm_sub_rev]; exact (hψ_inl j).1.le.trans (min_le_left _ _))
    (fun k ↦ by rw [AlgHom.comp_apply, norm_sub_rev]; exact (hψ_inr k).1.le.trans (min_le_left _ _))
  let β_out := D.logOfAlg p_out (fun j ↦ (hp_out_x j).trans hr_in_le) (fun k ↦ (hp_out_z k).trans hδ_in_le)
  let γ₀ (i : Fin g) : O₁ := β_out.1 i + resO (h0.1 i)
  have hγ₀_le (i : Fin g) : ‖γ₀ i‖ ≤ r_cob := (IsUltrametricDist.norm_add_le_max _ _).trans <|
    max_le ((hLog p_out hp_out_x hp_out_z i).trans hη_le_cob)
      ((norm_outerRestrict_le hM hb_sep π_ε r₀ hr₀_u hr₀_aff _).trans ((hh0_norm i).trans hη_le_cob))
  let γ₀_vec : {t : Fin g → O₁ // ∀ i, ‖t i‖ ≤ D.ε} := ⟨γ₀, fun i ↦ (hγ₀_le i).trans hr_cob_lt.le⟩
  let u_res := specOver (Polyannulus.restrict hr₀_u) ≫ u_til
  have hres_O₁ : specOver (IsScalarTower.toAlgHom K P₁ O₁) ≫ u_res = (specOver (IsScalarTower.toAlgHom K P₁ O₁) ≫ u₁) * D.expPt γ₀_vec := by
    have hcomp_O : resO.comp (IsScalarTower.toAlgHom K (Polyannulus K 1 r₀) O_r₀) = (IsScalarTower.toAlgHom K P₁ O₁).comp (Polyannulus.restrict hr₀_u) := by
      ext a; dsimp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, resO]; exact outerRestrict_algebraMap b π_ε r₀ hr₀_u hr₀_aff a
    have h0_til : specOver resO ≫ u'_0 = specOver (IsScalarTower.toAlgHom K P₁ O₁) ≫ u_res := by
      dsimp only [u_res]
      rw [← Category.assoc, specOver_comp, ← hcomp_O, ← specOver_comp, Category.assoc]
      congr 1; exact Over.OverMorphism.ext (by rw [Over.comp_left]; exact hu_til_0.symm)
    rw [← h0_til]; dsimp only [u'_0]
    rw [specOver_comp_mul, specOver_comp_overPt, specOver_comp_expPt D resO (norm_outerRestrict_le hM hb_sep π_ε r₀ hr₀_u hr₀_aff),
      ← inv_mul_cancel_right (overPtOfAffine A hW' (resO.comp ψ_r)) (overPtOfAffine A hW' ψ₀),
      hp_out_eq, congrArg G.pointOfAlgHom (D.expAlg_logOfAlg p_out _ _).symm, ← AnalyticGroupLogData.expPt,
      show overPtOfAffine A hW' ψ₀ = specOver (IsScalarTower.toAlgHom K P₁ O₁) ≫ u₁ from Over.OverMorphism.ext (by rw [Over.comp_left]; exact hψ₀),
      mul_comm (D.expPt _) (specOver (IsScalarTower.toAlgHom K P₁ O₁) ≫ u₁), mul_assoc, expPt_mul']; rfl
  have hres_D (l : Fin M) : specOver (d_l l) ≫ u_res = (specOver (d_l l) ≫ u₁) * D.expPt (hd l) := by
    dsimp only [u_res]; rw [← Category.assoc, specOver_comp]; exact Over.OverMorphism.ext (by rw [Over.comp_left]; exact hu_til_d l)
  have hγ₀_compat (l : Fin M) : ∀ i, π_d ((hd l).1 i) = π_1 l (γ₀ i) := by
    have h_base : specOver π_d ≫ specOver (d_l l) ≫ u₁ = specOver (π_1 l) ≫ specOver (IsScalarTower.toAlgHom K P₁ O₁) ≫ u₁ := by
      rw [← Category.assoc, specOver_comp,
        show π_d.comp (d_l l) = (π_1 l).comp (IsScalarTower.toAlgHom K P₁ O₁) from
          AlgHom.ext fun a ↦ (outerToOverlap_algebraMap hb_norm hb_sep hπ1 _ le_rfl hU_aff l a).symm,
        ← specOver_comp, Category.assoc]
    have h_exp_eq : D.expPt ⟨fun i ↦ π_d ((hd l).1 i), fun i ↦ (norm_diskToOverlap_le _).trans ((hd l).2 i)⟩ =
        D.expPt ⟨fun i ↦ π_1 l (γ₀ i), fun i ↦ (norm_outerToOverlap_le hb_norm hb_sep hπ1 _ le_rfl hU_aff l _).trans (γ₀_vec.2 i)⟩ := by
      apply mul_left_cancel (a := specOver π_d ≫ (specOver (d_l l) ≫ u₁))
      rw [← specOver_comp_expPt D π_d norm_diskToOverlap_le, ← specOver_comp_mul, ← hres_D l,
        ← Category.assoc, specOver_comp, show π_d.comp (d_l l) = (π_1 l).comp (IsScalarTower.toAlgHom K P₁ O₁) from
          AlgHom.ext fun a ↦ (outerToOverlap_algebraMap hb_norm hb_sep hπ1 _ le_rfl hU_aff l a).symm,
        ← specOver_comp, Category.assoc, hres_O₁, specOver_comp_mul,
        specOver_comp_expPt D (π_1 l) (norm_outerToOverlap_le hb_norm hb_sep hπ1 _ le_rfl hU_aff l), ← h_base]
    exact fun i ↦ congrFun (congrArg Subtype.val (D.expPt_injective h_exp_eq)) i
  choose β_arr hβ_0 _ using fun i : Fin g ↦
    swissCheese_cech0_glue hM hb_norm hb_sep hπ1 (PolyannulusRadii.unit 1) le_rfl hU_aff (γ₀ i) (fun l ↦ (hd l).1 i) (hγ₀_compat · i)
  have hβ_cob (i : Fin g) : ‖β_arr i‖ ≤ r_cob := norm_le_of_swissCheese_norm_le hM hb_norm hb_sep hπ1 (β_arr i)
    (by rw [(hβ_0 i).1]; exact hγ₀_le i) (fun l ↦ by rw [(hβ_0 i).2 l]; exact (hhd_norm i l).trans hη_le_cob)
  let β : {t : Fin g → P₁ // ∀ i, ‖t i‖ ≤ D.ε} := ⟨β_arr, fun i ↦ (hβ_cob i).trans hr_cob_lt.le⟩
  refine ⟨r_cob, hr_cob, hr_cob_lt, r₀, hr₀_u, ⟨(hr₀_bd 0).2.1, (hr₀_bd 0).2.2.1⟩, u_til, β, hβ_cob, ?_⟩
  refine eq_of_swissCheese_restrict_eq hM hb_norm hb_sep hπ1 (PolyannulusRadii.unit 1) le_rfl hU_aff A L hL u_res (u₁ * D.expPt β) ?_ fun l ↦ ?_
  · change (specOver (IsScalarTower.toAlgHom K P₁ O₁)).left ≫ u_res.left =
      (specOver (IsScalarTower.toAlgHom K P₁ O₁)).left ≫ (u₁ * D.expPt β).left
    rw [← Over.comp_left, ← Over.comp_left]; congr 1
    rw [hres_O₁, specOver_comp_mul, specOver_comp_expPt D _ (fun x ↦ by
      change ‖algebraMap P₁ O₁ x‖ ≤ ‖x‖; rw [← Ideal.Quotient.mk_algebraMap]
      exact (Ideal.Quotient.norm_mk_le_norm _ _).trans_eq (_root_.MvPowerSeries.norm_algebraMap_isRestrictedSubring x))]
    congr 2; apply Subtype.ext; funext i; exact (hβ_0 i).1.symm
  · change (specOver (d_l l)).left ≫ u_res.left = (specOver (d_l l)).left ≫ (u₁ * D.expPt β).left
    rw [← Over.comp_left, ← Over.comp_left]; congr 1
    rw [hres_D l, specOver_comp_mul, specOver_comp_expPt D _ (norm_polyannulusToDisk_le hb_norm hπ1 _ le_rfl l)]
    congr 2; apply Subtype.ext; funext i; exact ((hβ_0 i).2 l).symm

end Approx1D

section MainTheorem

/-- **1D Thickened Approximate Extension over a Finite Extension**: extracts `K' / K`,
group chart `G'`, log data `D'`, coboundary radius `r_cob < D'.ε`, thickened radius `r₀` with
`unit 1 ≤ r₀` and `r₀.ρ 0 < 1 < r₀.R 0`, `u_til : Spec (Polyannulus K' 1 r₀) ⟶ A'`, and
`β` with `‖β i‖ ≤ r_cob` such that `specOver (restrict hr₀_u) ≫ u_til = u₁' * D'.expPt β`. -/
theorem exists_approx_1D_extension_over_ext {K κ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [Fintype κ]
    (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {g : ℕ} (A : Over (Spec (CommRingCat.of K)))
    [GrpObj A] [IsCommMonObj A] [SmoothOfRelativeDimension g A.hom]
    (L : New.LineBundle A.left κ) (hL : L.IsProjEmbedding A.hom)
    (u₁ : Over.mk (Spec.algebraMap K (Polyannulus K 1 (PolyannulusRadii.unit 1))) ⟶ A)
    (F₁ : κ → Polyannulus K 1 (PolyannulusRadii.unit 1)) (hF₁_span : Ideal.span (Set.range F₁) = ⊤)
    (hF₁_coords : ∀ (B : Type) [CommRing B] (ψ : Polyannulus K 1 (PolyannulusRadii.unit 1) →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u₁.left) (fun j ↦ ψ (F₁ j)))
    (hu₁_one : Spec.map (CommRingCat.ofHom (Polyannulus.eval (PolyannulusRadii.unit 1) 1
      (fun _ ↦ by simp [PolyannulusRadii.unit])).toRingHom) ≫ u₁.left = (MonObj.one (X := A)).left) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (_ : Module.Finite K K') (_ : CharZero K'),
      letI : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
      letI : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
      letI : CompleteSpace K' := completeSpace_spectralNorm K K'
      letI : NormedAlgebra K K' := spectralNorm.normedAlgebra K K'
      let A' := (Over.pullback (Spec.algebraMap K K')).obj A
      letI : SmoothOfRelativeDimension g A'.hom :=
        (inferInstance : SmoothOfRelativeDimension g (Limits.pullback.snd A.hom (Spec.algebraMap K K')))
      let L' := L.pull (Limits.pullback.fst A.hom (Spec.algebraMap K K'))
      let u₁' := baseChangeUnitTorusPt K K' A u₁
      let G' := (exists_groupChart_at_one (g := g) A' ⊤ (TopologicalSpace.Opens.mem_top _)).some
      let D' := (nonempty_analyticGroupLogData G').some
      L'.IsProjEmbedding A'.hom ∧
      ∃ (r_cob : ℝ) (_ : ∀ (B : Type) [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B]
          [CompleteSpace B] [NormedAlgebra K' B] (t : {t : Fin g → B // ∀ i, ‖t i‖ ≤ D'.ε}),
          (∀ i, ‖t.1 i‖ ≤ r_cob) →
            (letI := A'.hom.sectionsAlgebra G'.W₀; ∀ j : Fin g, ‖D'.expAlg t (D'.C.evalHom (.X (.inl j))) - algebraMap K' B (G'.eps (D'.C.evalHom (.X (.inl j))))‖ < D'.ε) ∧
            (letI := A'.hom.sectionsAlgebra G'.W₀; ∀ k : Fin D'.m, ‖D'.expAlg t (D'.C.evalHom (.X (.inr k))) - algebraMap K' B (G'.eps (D'.C.evalHom (.X (.inr k))))‖ < D'.δ_rad))
          (_ : r_cob < D'.ε) (r₀ : PolyannulusRadii 1) (hr₀_u : PolyannulusRadii.unit 1 ≤ r₀),
        (r₀.ρ 0 < 1 ∧ 1 < r₀.R 0) ∧
        ∃ (u_til : Over.mk (Spec.algebraMap K' (Polyannulus K' 1 r₀)) ⟶ A')
          (β : {t : Fin g → Polyannulus K' 1 (PolyannulusRadii.unit 1) // ∀ i, ‖t i‖ ≤ D'.ε}),
          (∀ i, ‖β.1 i‖ ≤ r_cob) ∧ specOver (Polyannulus.restrict hr₀_u) ≫ u_til = u₁' * D'.expPt β := by
  obtain ⟨K', hFK', hAlgK', hFinK', hcz, hL', hF₁'_span, hF₁'_coords, _, M, hM, b, π_ε,
      hb_norm, hb_sep, _, hπ1, j₀, W', hW', hW'_le, ⟨m', ⟨C'⟩⟩, hFj₀_unit, ψ₀, hψ₀⟩ :=
    exists_swissCheese_outer_chart (g := g) ϖ hϖ0 hϖ1 A L hL u₁ F₁ hF₁_span hF₁_coords hu₁_one
  let : NontriviallyNormedField K' := spectralNorm.nontriviallyNormedField K K'
  let : IsUltrametricDist K' := isUltrametricDist_spectralNorm K K'
  let : CompleteSpace K' := completeSpace_spectralNorm K K'
  let : NormedAlgebra K K' := spectralNorm.normedAlgebra K K'
  let : SmoothOfRelativeDimension g ((Over.pullback (Spec.algebraMap K K')).obj A).hom :=
    (inferInstance : SmoothOfRelativeDimension g (Limits.pullback.snd A.hom (Spec.algebraMap K K')))
  exact ⟨K', hFK', hAlgK', hFinK', hcz, hL',
    approx_1D_extension_given_outer_chart _ _ hL' _ _ hF₁'_span hF₁'_coords
      hM b π_ε hb_norm hb_sep hπ1 j₀ W' hW' hW'_le m' C' hFj₀_unit ψ₀ hψ₀⟩

end MainTheorem

end Lib.AlgebraicGeometry.Degeneration
