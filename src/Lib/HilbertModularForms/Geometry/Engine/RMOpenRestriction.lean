module

public import Lib.HilbertModularForms.Geometry.Engine.RMSmoothOpenLocus
import Lib.HilbertModularForms.Geometry.Engine.RMCutOutComplex
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Restriction of the Global RM Theta Closure to `U_ab` and Complex Fibre Points

Restricts the global reduced projective closure `z_glob : A_glob ⟶ C.scheme.left` to the open
abelian locus `U_ab := openAbelianLocus C ι (smoothFiberOpen z_glob)` and lifts every complex
parameter `τ : HilbertHalfSpace F` and every complex torus vector `v : RMComplexSpace F` to
`A_U := z_glob ∣_ U_ab`, establishing smoothness, flatness, projective embedding, global and
fibrewise separation, and reducedness of all geometric fibres over `U_ab`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem exists_rmOpenFamily_data (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] (ιO : O →+* ℂ)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (C : RMLevelClosure P he hn hr (by omega) i ιO)
    {τ₀ : HilbertHalfSpace F} (hτ₀ : IsDenseFamily fun _ : Unit ↦ (C.point τ₀).left)
    {A : Scheme.{0}} [IsReduced A] {z : A ⟶ C.scheme.left} [LocallyOfFinitePresentation z]
    {N : LineBundle A (RMLevelIndex P e (r * r * n))} (h_emb : N.IsProjEmbedding z)
    {x₀ : RMComplexSpace F → (Spec (CommRingCat.of ℂ) ⟶ A)} (hx₀_dense : IsDenseFamily x₀)
    (h_over : ∀ v : RMComplexSpace F, x₀ v ≫ z = (C.point τ₀).left)
    (h_coords : ∀ v : RMComplexSpace F,
      N.IsHomogeneousCoords (x₀ v) (fun s ↦ rmLevelThetaCoord P e n r τ₀ s v)) :
    haveI : IsProper z := h_emb.isProper
    let U_ab : C.scheme.left.Opens :=
      openAbelianLocus C (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)))
        (smoothFiberOpen z)
    let A_U : Over U_ab.toScheme := Over.mk (z ∣_ U_ab)
    let N_U : LineBundle A_U.left (RMLevelIndex P e (r * r * n)) := N.pull (z ⁻¹ᵁ U_ab).ι
    ∃ (ηU : HilbertHalfSpace F → (Spec (CommRingCat.of ℂ) ⟶ U_ab.toScheme))
      (eU : ∀ τ : HilbertHalfSpace F, RMComplexSpace F → (Over.mk (ηU τ) ⟶ A_U)),
      IsLocallyNoetherian U_ab.toScheme ∧
      IsReduced U_ab.toScheme ∧
      Smooth A_U.hom ∧
      N_U.IsProjEmbedding A_U.hom ∧
      (∀ τ : HilbertHalfSpace F, ηU τ ≫ U_ab.ι = (C.point τ).left) ∧
      IsDenseFamily (fun _ : Unit ↦ ηU τ₀) ∧
      (∀ (τ : HilbertHalfSpace F) (v : RMComplexSpace F),
        N_U.IsHomogeneousCoords (eU τ v).left (fun s ↦ rmLevelThetaCoord P e n r τ s v)) ∧
      (∀ τ : HilbertHalfSpace F,
        IsSeparatingFamily fun v : RMComplexSpace F ↦
          (lift (eU τ v) (𝟙 (Over.mk (ηU τ)))).left) ∧
      IsSeparatingFamily (fun s : HilbertHalfSpace F × RMComplexSpace F ↦
        (eU s.1 s.2).left) ∧
      New.Variety.AllSpecializeTo U_ab.toScheme
        (fun t ↦ AlgebraicGeometry.IsReduced (pullback A_U.hom t)) := by
  have : IsProper z := h_emb.isProper
  let ι := rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n))
  let U_ab : C.scheme.left.Opens := openAbelianLocus C ι (smoothFiberOpen z)
  let A_U : Over U_ab.toScheme := Over.mk (z ∣_ U_ab)
  let N_U : LineBundle A_U.left (RMLevelIndex P e (r * r * n)) := N.pull (z ⁻¹ᵁ U_ab).ι
  have : IsLocallyNoetherian C.scheme.left :=
    (rmLevelClosure_proper_and_noetherian P he hn hr (by omega) i ιO C).2
  have hU_noeth : IsLocallyNoetherian U_ab.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian U_ab.ι
  have hU_red : IsReduced U_ab.toScheme := isReduced_of_isOpenImmersion U_ab.ι
  have hle : U_ab ≤ smoothFiberOpen z := inf_le_right
  have hsm : Smooth (z ∣_ smoothFiberOpen z) := smooth_morphismRestrict_smoothFiberOpen z
  have hsq_sm : IsPullback (A.homOfLE (z.preimage_mono hle)) (z ∣_ U_ab)
      (z ∣_ smoothFiberOpen z) (C.scheme.left.homOfLE hle) :=
    IsPullback.of_right
      (by simpa [Scheme.homOfLE_ι] using (isPullback_morphismRestrict z U_ab).flip)
      (morphismRestrict_homOfLE z U_ab (smoothFiberOpen z) hle).symm
      (isPullback_morphismRestrict z (smoothFiberOpen z)).flip
  have hA_U_smooth : Smooth A_U.hom := MorphismProperty.of_isPullback hsq_sm hsm
  have hN_U_emb : N_U.IsProjEmbedding A_U.hom :=
    h_emb.of_isPullback (isPullback_morphismRestrict z U_ab).flip
  have hτ_mem (τ : HilbertHalfSpace F) :
      (C.point τ).left (IsLocalRing.closedPoint ℂ) ∈ U_ab :=
    rmLevelComplexPoint_mem_openAbelianLocus P he hn hr hr3 hpad i h_deg ιO hT C hτ₀ h_emb
      hx₀_dense h_over h_coords τ
  let ηU (τ : HilbertHalfSpace F) : Spec (CommRingCat.of ℂ) ⟶ U_ab.toScheme :=
    IsOpenImmersion.lift U_ab.ι (C.point τ).left fun _ ⟨x, hx⟩ ↦
      hx ▸ Subsingleton.elim x (IsLocalRing.closedPoint ℂ) ▸ ⟨⟨_, hτ_mem τ⟩, rfl⟩
  have hηU (τ : HilbertHalfSpace F) : ηU τ ≫ U_ab.ι = (C.point τ).left :=
    IsOpenImmersion.lift_fac _ _ _
  have hηU_dense : IsDenseFamily (fun _ : Unit ↦ ηU τ₀) := by
    rw [IsDenseFamily, denseRange_iff_closure_range,
      U_ab.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
      ← Set.range_comp]
    have h_img : (fun x : U_ab.toScheme ↦ U_ab.ι x) ∘
        (fun _ : Unit ↦ ηU τ₀ (IsLocalRing.closedPoint ℂ)) =
        fun _ : Unit ↦ (C.point τ₀).left (IsLocalRing.closedPoint ℂ) :=
      funext fun _ ↦ (Scheme.Hom.comp_apply (ηU τ₀) U_ab.ι _).symm.trans
        (congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ C.scheme.left ↦
          f (IsLocalRing.closedPoint ℂ)) (hηU τ₀))
    rw [h_img, hτ₀.closure_range, Set.preimage_univ]
  let J := RMLevelIndex P e (r * r * n)
  let θ : HilbertHalfSpace F → RMComplexSpace F → J → ℂ :=
    fun τ v s ↦ rmLevelThetaCoord P e n r τ s v
  have h_chart {R : CommRingCat} (b : Spec R ⟶ C.scheme.left) (c : J) :
      ∃ u, IsChartPresentation (N.pull (pullback.fst z b)) (pullback.snd z b) c u := by
    obtain ⟨h_aff, u, h_surj, h_snd, h_ev⟩ :=
      (h_emb.of_isPullback (.of_hasPullback z b)).exists_affine_chart c
    exact ⟨u, h_aff, h_surj, h_snd, h_ev⟩
  choose u hu using @h_chart
  have h_fib (τ : HilbertHalfSpace F) :
      IsCutOutAt r i (rmThetaRank P e n r) (levelCoordBundle C) (C.point τ).left
        (Set.range (θ τ)) :=
    rmIsCutOutAt_range_levelTheta P he hn hr τ (by omega) i
      (isHomogeneousCoords_rmLevelClosure_point P he hn hr (by omega) i ιO C τ)
  have hx₀_dense' : IsDenseFamily fun w : Unit × RMComplexSpace F ↦ x₀ w.2 := by
    change DenseRange ((fun v : RMComplexSpace F ↦ x₀ v (IsLocalRing.closedPoint ℂ)) ∘ Prod.snd)
    rw [DenseRange, Prod.snd_surjective.range_comp]
    exact hx₀_dense
  have h_fibre (τ : HilbertHalfSpace F) :
      Flat (pullback.snd z (C.scheme.left.fromSpecStalk ((C.point τ).left (IsLocalRing.closedPoint ℂ)))) ∧
        ∀ c : J, ⨅ v ∈ {v ∈ Set.range (θ τ) | v c ≠ 0},
          RingHom.ker (MvPolynomial.eval (v · / v c)) = RingHom.ker (u ((C.point τ).left) c) :=
    flat_snd_and_iInf_ker_eq_of_isCutOutAt (j := fun _ : Unit ↦ τ₀)
      (η := fun τ ↦ (C.point τ).left) hτ₀
      (isLinearSystem_rmLevelCoordBundle P he hn hr (by omega) i ιO C)
      (by omega) h_deg h_fib hx₀_dense' (fun w ↦ h_over w.2) (fun w ↦ h_coords w.2) hu
      (h_fib τ)
  have h_point (τ : HilbertHalfSpace F) (v : RMComplexSpace F) :
      ∃ x : Over.mk (C.point τ).left ⟶ Over.mk z, N.IsHomogeneousCoords x.left (θ τ v) := by
    obtain ⟨c, hc⟩ := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ (by omega) v
    have h_le : RingHom.ker (u ((C.point τ).left) c) ≤
        RingHom.ker (MvPolynomial.eval (θ τ v · / θ τ v c)) :=
      ((h_fibre τ).2 c).ge.trans (iInf₂_le _ ⟨⟨v, rfl⟩, hc⟩)
    exact exists_isHomogeneousCoords_of_ker_le_ker h_emb (hu ((C.point τ).left) c) hc h_le
  choose eGlob heGlob_coords using h_point
  let eU_left (τ : HilbertHalfSpace F) (v : RMComplexSpace F) :
      Spec (CommRingCat.of ℂ) ⟶ A_U.left :=
    (isPullback_morphismRestrict z U_ab).flip.lift (eGlob τ v).left (ηU τ)
      ((eGlob τ v).w.trans (hηU τ).symm)
  let eU (τ : HilbertHalfSpace F) (v : RMComplexSpace F) : Over.mk (ηU τ) ⟶ A_U :=
    Over.homMk (eU_left τ v) ((isPullback_morphismRestrict z U_ab).flip.lift_snd _ _ _)
  have heU_ι (τ : HilbertHalfSpace F) (v : RMComplexSpace F) :
      (eU τ v).left ≫ (z ⁻¹ᵁ U_ab).ι = (eGlob τ v).left :=
    (isPullback_morphismRestrict z U_ab).flip.lift_fst _ _ _
  have heU_coords (τ : HilbertHalfSpace F) (v : RMComplexSpace F) :
      N_U.IsHomogeneousCoords (eU τ v).left (θ τ v) := by
    rw [IsHomogeneousCoords.pull_iff, heU_ι]
    exact heGlob_coords τ v
  have heU_fibre (τ : HilbertHalfSpace F) :
      IsSeparatingFamily fun v : RMComplexSpace F ↦
        (lift (eU τ v) (𝟙 (Over.mk (ηU τ)))).left := by
    have h_red_glob : IsReduced (pullback z ((C.point τ).left)) := by
      refine isReduced_of_isChartPresentation (hu ((C.point τ).left)) fun c ↦ ?_
      rw [← (h_fibre τ).2 c]
      exact Ideal.isRadical_iInf _ fun v ↦ Ideal.isRadical_iInf _ fun _ ↦
        (RingHom.ker_isPrime _).isRadical
    have hw (v : RMComplexSpace F) :
        (eGlob τ v).left ≫ z = 𝟙 (Spec (CommRingCat.of ℂ)) ≫ (C.point τ).left :=
      (eGlob τ v).w.trans (Category.id_comp _).symm
    have h_dense_glob : IsDenseFamily fun v : RMComplexSpace F ↦
        pullback.lift (eGlob τ v).left (𝟙 (Spec (CommRingCat.of ℂ))) (hw v) := by
      refine isDenseFamily_of_isChartPresentation (hu ((C.point τ).left))
        (fun v ↦ pullback.lift_snd _ _ _) (fun v ↦ ?_) fun c ↦ ((h_fibre τ).2 c).le
      rw [IsHomogeneousCoords.pull_iff, pullback.lift_fst]
      exact heGlob_coords τ v
    have hsq_fib : IsPullback (pullback.fst A_U.hom (ηU τ) ≫ (z ⁻¹ᵁ U_ab).ι)
        (pullback.snd A_U.hom (ηU τ)) z ((C.point τ).left) := by
      simpa only [hηU τ] using
        (IsPullback.of_hasPullback A_U.hom (ηU τ)).paste_horiz
          (isPullback_morphismRestrict z U_ab).flip
    let e_iso : pullback A_U.hom (ηU τ) ≅ pullback z ((C.point τ).left) := hsq_fib.isoPullback
    have h_red : IsReduced (pullback A_U.hom (ηU τ)) :=
      isReduced_of_isOpenImmersion e_iso.hom
    have h_lift_eq (v : RMComplexSpace F) :
        (lift (eU τ v) (𝟙 (Over.mk (ηU τ)))).left ≫ e_iso.hom =
          pullback.lift (eGlob τ v).left (𝟙 (Spec (CommRingCat.of ℂ))) (hw v) := by
      apply pullback.hom_ext
      · rw [Category.assoc, hsq_fib.isoPullback_hom_fst, pullback.lift_fst, ← Category.assoc]
        have h_fst := congrArg Over.Hom.left
          (CartesianMonoidalCategory.lift_fst (eU τ v) (𝟙 (Over.mk (ηU τ))))
        change (lift (eU τ v) (𝟙 (Over.mk (ηU τ)))).left ≫ pullback.fst A_U.hom (ηU τ) =
            (eU τ v).left at h_fst
        rw [h_fst, heU_ι]
      · rw [Category.assoc, hsq_fib.isoPullback_hom_snd, pullback.lift_snd]
        exact congrArg Over.Hom.left
          (CartesianMonoidalCategory.lift_snd (eU τ v) (𝟙 (Over.mk (ηU τ))))
    refine ⟨h_red, ?_⟩
    rw [IsDenseFamily, denseRange_iff_closure_range,
      e_iso.hom.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
      ← Set.range_comp]
    have h_img : (fun x : ↥(pullback A_U.hom (ηU τ)) ↦ e_iso.hom x) ∘
        (fun v : RMComplexSpace F ↦
          (lift (eU τ v) (𝟙 (Over.mk (ηU τ)))).left (IsLocalRing.closedPoint ℂ)) =
        fun v : RMComplexSpace F ↦
          pullback.lift (eGlob τ v).left (𝟙 (Spec (CommRingCat.of ℂ))) (hw v)
            (IsLocalRing.closedPoint ℂ) :=
      funext fun v ↦ (Scheme.Hom.comp_apply _ e_iso.hom _).symm.trans
        (congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ pullback z ((C.point τ).left) ↦
          f (IsLocalRing.closedPoint ℂ)) (h_lift_eq v))
    rw [h_img, h_dense_glob.closure_range, Set.preimage_univ]
  have heU_sep : IsSeparatingFamily fun s : HilbertHalfSpace F × RMComplexSpace F ↦
      (eU s.1 s.2).left := by
    have h_red : IsReduced A_U.left := isReduced_of_isOpenImmersion (z ⁻¹ᵁ U_ab).ι
    have h_eq (v : RMComplexSpace F) : (eU τ₀ v).left ≫ (z ⁻¹ᵁ U_ab).ι = x₀ v :=
      h_emb.eq_of_isHomogeneousCoords
        (by rw [heU_ι]; exact (eGlob τ₀ v).w.trans (h_over v).symm)
        (by rw [heU_ι]; exact heGlob_coords τ₀ v)
        (h_coords v) (LineBundle.exists_landsIn _ _)
    have h_dense_τ₀ : IsDenseFamily fun v : RMComplexSpace F ↦ (eU τ₀ v).left := by
      rw [IsDenseFamily, denseRange_iff_closure_range,
        (z ⁻¹ᵁ U_ab).ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
        ← Set.range_comp]
      have h_img : (fun x : A_U.left ↦ (z ⁻¹ᵁ U_ab).ι x) ∘
          (fun v : RMComplexSpace F ↦ (eU τ₀ v).left (IsLocalRing.closedPoint ℂ)) =
          fun v : RMComplexSpace F ↦ x₀ v (IsLocalRing.closedPoint ℂ) :=
        funext fun v ↦ (Scheme.Hom.comp_apply _ (z ⁻¹ᵁ U_ab).ι _).symm.trans
          (congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ A ↦ f (IsLocalRing.closedPoint ℂ))
            (h_eq v))
      rw [h_img, hx₀_dense.closure_range, Set.preimage_univ]
    exact ⟨h_red, h_dense_τ₀.mono (Set.range_subset_iff.2 fun v ↦ ⟨(τ₀, v), rfl⟩)⟩
  have h_spec_red : New.Variety.AllSpecializeTo U_ab.toScheme
      (fun t ↦ AlgebraicGeometry.IsReduced (pullback A_U.hom t)) := by
    intro s
    let k := AlgebraicClosure (U_ab.toScheme.residueField s)
    let t : Spec (CommRingCat.of k) ⟶ U_ab.toScheme :=
      Spec.map (CommRingCat.ofHom (algebraMap (U_ab.toScheme.residueField s) k)) ≫
        U_ab.toScheme.fromSpecResidueField s
    refine ⟨k, inferInstance, inferInstance, t, ?_, ?_⟩
    · have h_pt : t (IsLocalRing.closedPoint k) = s := Scheme.fromSpecResidueField_apply s _
      rw [h_pt]
    · have : Smooth (pullback.snd A_U.hom t) :=
        MorphismProperty.of_isPullback (IsPullback.of_hasPullback A_U.hom t) hA_U_smooth
      exact (pullback.snd A_U.hom t).isReduced_of_smooth
  exact ⟨ηU, eU, hU_noeth, hU_red, hA_U_smooth, hN_U_emb, hηU, hηU_dense, heU_coords,
    heU_fibre, heU_sep, h_spec_red⟩

end Lib.HilbertModularForms.Geometry.Engine
