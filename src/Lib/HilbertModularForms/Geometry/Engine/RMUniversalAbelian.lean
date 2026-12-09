module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelClosure
public import Lib.HilbertModularForms.Geometry.Engine.RMLevelIndexMap
public import Lib.HilbertModularForms.Geometry.Engine.RMPadding
import Lib.HilbertModularForms.Geometry.Engine.RMConnectedAbelian
import Lib.HilbertModularForms.Geometry.Engine.RMCutOutComplex
import Lib.HilbertModularForms.Geometry.Engine.RMLevelSections
import Lib.HilbertModularForms.Geometry.Engine.RMOpenRestriction
import Lib.HilbertModularForms.Geometry.Engine.RMRiemannMaps
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Geometry.Engine.RMUniformisation
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.RingTheory.PiTensorProduct

/-!
# Concrete RM Universal Abelian Family over `U_ab` (Discharge of `A1`)

Constructs the concrete open abelian locus `U_ab ⊆ RMLevelClosure` and inhabits
`RMModuli.RMUniversalFamily F U_ab.toScheme C0.scheme.left` unconditionally:
- smooth, proper, geometrically connected abelian scheme `A → U_ab` of relative dimension `[F : ℚ]`
  with exact `𝓞_F`-action (`RMAction F`), projective theta embedding `N` with parallelogram law,
  `𝓞_F`-equivariant level sections `σ`, and theta-null projection `Θ₀ : U_ab ⟶ C0`;
- every complex fibre `τ : HilbertHalfSpace F` lands in `U_ab` and is uniformised by
  `RMComplexSpace F / rmLattice P τ` with theta coordinates `rmLevelThetaCoord`;
- every good-reduction arc (`HasGoodReduction` with `v |T| = 1`) lands in `U_ab`;
- unconditional `nonempty_rmUniversalFamily_away` over `Localization.Away |T|` of `ℤ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem exists_rmUniversalFamily (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] [Countable O] (ιO : O →+* ℂ)
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (C : RMLevelClosure P he hn hr (by omega) i ιO)
    (C0 : RMNullClosure P he hn hr (by omega) i ιO) :
    ∃ (U_ab : C.scheme.left.Opens)
      (fam : RMUniversalFamily F U_ab.toScheme C0.scheme.left)
      (_ : New.IsAbelianScheme fam.abelian.toOver)
      (_ : ModuleObj (𝓞 F) fam.abelian.toOver)
      (N : LineBundle fam.abelian.toOver.left (RMLevelIndex P e (r * r * n)))
      (ηU : HilbertHalfSpace F → (Spec (CommRingCat.of ℂ) ⟶ U_ab.toScheme)),
      U_ab ≤ peakChartsOpen (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)))
        (levelCoordBundle C) ∧
      SmoothOfRelativeDimension (Module.finrank ℚ F) fam.abelian.toOver.hom ∧
      N.IsProjEmbedding fam.abelian.toOver.hom ∧
      N.picClass.ParallelogramLaw ∧
      (∀ d : 𝓞 F,
        TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom (fam.rmAction.act d) =
          d • 𝟙 fam.abelian.toOver) ∧
      (∀ τ : HilbertHalfSpace F,
        ηU τ ≫ U_ab.ι = (C.point τ).left ∧ ηU τ ≫ fam.thetaNullProj = (C0.point τ).left) ∧
      (∀ τ : HilbertHalfSpace F,
        ∃ u : Uniformisation ((Over.pullback (ηU τ)).obj fam.abelian.toOver) (RMComplexSpace F),
          HasThetaCoords u.lattice (atGeneric u.expMap)
            (N.pull ((Over.mapPullbackAdj (ηU τ)).counit.app fam.abelian.toOver).left)
            (rmAutomorphyForm e (r * r * n) τ) (rmMultiplier e (r * r * n) τ)
            (flip (rmLevelThetaCoord P e n r τ)) ∧
          u.lattice = rmLattice P τ ∧
          ∀ (d : 𝓞 F) (z : RMComplexSpace F),
            u.expMap (rmIntAction d z) = d • u.expMap z) ∧
      (∃ σ : RMLevelIndex P e (r ^ i * (r * r * n)) →
          (𝟙_ (Over U_ab.toScheme) ⟶ fam.abelian.toOver),
        ∀ ω, N.pull (σ ω).left = (levelCoordBundle C ω).pull U_ab.ι) ∧
      (∀ (τ : HilbertHalfSpace F) {v : Valuation ℂ NNReal}
          (_ : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ)
            (rmMultiplier e (r * r * n) τ) v r),
          v (Nat.card (RMLevelIndex P e (r * r * n))) = 1 →
          ∀ α : Spec (CommRingCat.of v.valuationSubring) ⟶ C.scheme.left,
            specMap v.valuationSubring.subtype ≫ α = (C.point τ).left → LandsIn α U_ab) := by
  have hr1 : 1 < r := by omega
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  obtain ⟨hC_proper, hC_noeth⟩ := rmLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO C
  obtain ⟨τ₀, _, hτ₀_dense⟩ := exists_generic_rmHalfSpace P he hn hr hr1 i ιO C
  obtain ⟨A_glob, z_glob, N_glob, x₀, h_emb_glob, ⟨hA_red, hx₀_dense⟩, h_over_glob, h_coords_glob⟩ :=
    exists_reduced_projective_closure (fun _ : RMComplexSpace F ↦ (C.point τ₀).left)
      (fun v ↦ rmLevelTheta_vector_ne_zero P he hn hr τ₀ hr1 v)
  have : IsReduced A_glob := hA_red
  have : IsLocallyNoetherian C.scheme.left := hC_noeth
  have : LocallyOfFinitePresentation z_glob := by
    obtain ⟨j_cl, _, hj_snd, -⟩ := h_emb_glob.exists_isClosedImmersion
    have : IsProper (prod.snd : ProjSpace (RMLevelIndex P e (r * r * n)) ⨯ C.scheme.left ⟶
        C.scheme.left) :=
      isProjEmbedding_projSpace.isProper
    have : LocallyOfFiniteType z_glob := by rw [← hj_snd]; infer_instance
    exact inferInstance
  have : IsProper z_glob := h_emb_glob.isProper
  let U_ab : C.scheme.left.Opens :=
    openAbelianLocus C (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)))
      (smoothFiberOpen z_glob)
  let A_U : Over U_ab.toScheme := Over.mk (z_glob ∣_ U_ab)
  let N_U : LineBundle A_U.left (RMLevelIndex P e (r * r * n)) :=
    N_glob.pull (z_glob ⁻¹ᵁ U_ab).ι
  obtain ⟨ηU, eU, hU_noeth, hU_red, hA_smooth, hN_U, hηU_eq, hη₀_dense, heU_coords, heU_fibre,
      heU_sep, h_spec_red⟩ :=
    exists_rmOpenFamily_data P he hn hr hr3 hpad i h_deg ιO hT C hτ₀_dense h_emb_glob
      hx₀_dense h_over_glob h_coords_glob
  have : IsLocallyNoetherian U_ab.toScheme := hU_noeth
  have : IsReduced U_ab.toScheme := hU_red
  have : Smooth A_U.hom := hA_smooth
  have : IsProper A_U.hom := hN_U.isProper
  let cU : RMLevelIndex P e (r ^ i * (r * r * n)) →
      LineBundle U_ab.toScheme (RMLevelIndex P e (r * r * n)) :=
    fun ω ↦ (levelCoordBundle C ω).pull U_ab.ι
  have hcU : ∀ ω, (cU ω).IsLinearSystem :=
    fun ω ↦ (isLinearSystem_rmLevelCoordBundle P he hn hr hr1 i ιO C ω).pull U_ab.ι
  have hι0 : rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) 0 = 0 := by
    obtain ⟨ι_hom, hι_coe, _⟩ := exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0
    simpa [hι_coe] using map_zero ι_hom
  have hx_cU : ∀ (τ : HilbertHalfSpace F) (ω : RMLevelIndex P e (r ^ i * (r * r * n))),
      (cU ω).IsHomogeneousCoords (ηU τ) (fun s ↦ rmLevelThetaCoord P e n r τ s
        (rmLevelLift P e (r ^ i * (r * r * n)) τ ω)) := by
    intro τ ω
    rw [IsHomogeneousCoords.pull_iff, hηU_eq τ]
    exact isHomogeneousCoords_rmLevelClosure_point P he hn hr hr1 i ιO C τ ω
  have hx0_cU : ∀ τ : HilbertHalfSpace F,
      (cU (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n)) 0)).IsHomogeneousCoords (ηU τ)
        (fun s ↦ rmLevelThetaCoord P e n r τ s 0) := by
    intro τ
    rw [hι0]
    simpa [rmLevelLift_zero] using hx_cU τ 0
  have hηU_dense : IsDenseFamily ηU :=
    hη₀_dense.mono (Set.range_subset_iff.2 fun _ ↦ ⟨τ₀, rfl⟩)
  have hη_sep : IsSeparatingFamily fun τ : HilbertHalfSpace F ↦
      (toUnit (Over.mk (ηU τ))).left :=
    ⟨hU_red, hηU_dense⟩
  obtain ⟨o, ho, -⟩ := hη_sep.exists_map_of_coords (hcU 0) hN_U
    (fun τ ↦ by simpa [rmLevelLift_zero] using hx_cU τ 0) (fun τ ↦ heU_coords τ 0)
  have h_index : ∀ (t : U_ab.toScheme) (s : RMLevelIndex P e (r * r * n)),
      ∃ a : RMLevelIndex P e (r * r * n),
        RMIsNonvanishingIndex (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n))) cU t a ∧
        RMIsNonvanishingIndex (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n))) cU t (-a) ∧
        RMIsNonvanishingIndex (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n))) cU t (s - a) :=
    fun t s ↦ rmIsNonvanishingIndex_of_mem_peakChartsOpen
      (rmLevelIndexMap P e (r * r * n) (r ^ i * (r * r * n))) (levelCoordBundle C)
      (openAbelianLocus_le_peakCharts C _ (smoothFiberOpen z_glob) t.2) s
  have he_pairs : IsSeparatingFamily fun s :
      (HilbertHalfSpace F × RMComplexSpace F) × RMComplexSpace F ↦
        (lift (eU s.1.1 s.2) (eU s.1.1 s.1.2)).left :=
    heU_sep.prod (y := fun s : HilbertHalfSpace F × RMComplexSpace F ↦ eU s.1 s.2)
      (e := fun s ↦ eU s.1) hη₀_dense heU_sep.1 fun s ↦ (heU_fibre s.1).2
  let πU : U_ab.toScheme ⟶ Spec (CommRingCat.of O) := U_ab.ι ≫ C.scheme.hom
  obtain ⟨⟨add, h_add⟩, h_act⟩ := exists_rm_add_and_intAction P he hn hr hr3 hpad πU hT hcU
    hx0_cU h_index hN_U heU_coords he_pairs ho
  choose f hf using h_act
  let rmIntActionHom : 𝓞 F →+* (RMComplexSpace F →L[ℂ] RMComplexSpace F) :=
    { toFun := rmIntAction
      map_one' := by ext z w; simp [rmIntAction]
      map_mul' a b := by ext z w; simp [rmIntAction, map_mul, mul_assoc]
      map_zero' := by ext z w; simp [rmIntAction]
      map_add' a b := by ext z w; simp [rmIntAction, map_add, add_mul] }
  obtain ⟨hAb, hMod, eU_add, rfl, heU_smul⟩ :=
    New.exists_isAbelianScheme (fun _ : Unit ↦ τ₀) hη₀_dense heU_fibre heU_sep
      h_spec_red (F := fun _ ↦ rmIntActionHom) hf add o h_add ho
  beta_reduce at heU_coords heU_fibre heU_sep he_pairs heU_smul
  let _ : New.IsAbelianScheme A_U := hAb
  let _ : ModuleObj (𝓞 F) A_U := hMod
  have : GeometricallyConnected A_U.hom := geometricallyConnected_of_isAbelianScheme
  have h_par : N_U.picClass.ParallelogramLaw := rm_parallelogramLaw_picClass P he hn hr hr3 hpad
    πU hT hcU hx0_cU h_index hN_U heU_coords he_pairs heU_smul
  have h_dim : SmoothOfRelativeDimension (Module.finrank ℚ F) A_U.hom :=
    rmAbelian_smoothOfRelativeDimension P he hn hr hN_U h_par heU_coords heU_fibre heU_sep
  let grpObj : GrpObj A_U :=
    { one := AddMonObj.zero (X := A_U)
      mul := AddMonObj.add (X := A_U)
      inv := AddGrpObj.neg (X := A_U)
      one_mul := AddMonObj.zero_add (X := A_U)
      mul_one := AddMonObj.add_zero (X := A_U)
      mul_assoc := AddMonObj.add_assoc (X := A_U)
      left_inv := AddGrpObj.left_neg (X := A_U)
      right_inv := AddGrpObj.right_neg (X := A_U) }
  let Ab : TauCeti.AlgebraicGeometry.AbelianScheme U_ab.toScheme :=
    { toOver := A_U
      grpObj := grpObj
      isProper := inferInstance
      smooth := hAb.toSmooth
      geometricallyConnected := inferInstance }
  let rmAct : RMAction F Ab :=
    { act := fun a ↦
        TauCeti.AlgebraicGeometry.AbelianScheme.homMk (B := Ab) (a • 𝟙 A_U)
          (IsAddMonHom.zero_hom (a • 𝟙 A_U)) (IsAddMonHom.add_hom (a • 𝟙 A_U))
      act_one := TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom_injective (by
        simp only [TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom_homMk,
          TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom_id, one_smul]
        rfl)
      act_mul := fun a b ↦ TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom_injective (by
        simp only [TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom_comp,
          TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom_homMk, ModuleObj.comp_smul,
          mul_smul]
        rw [Category.comp_id])
      act_add := fun a b ↦ by
        simp only [TauCeti.AlgebraicGeometry.AbelianScheme.toOverHom_homMk, add_smul]
        rfl }
  obtain ⟨Θ₀, ⟨_, hΘ₀_pt⟩, -⟩ :=
    exists_unique_thetaNullProjection_from_level ιO (0 : RMLevelIndex P e (r ^ i * (r * r * n))) C C0
  let fam : RMUniversalFamily F U_ab.toScheme C0.scheme.left :=
    { abelian := Ab
      rmAction := rmAct
      thetaNullProj := U_ab.ι ≫ Θ₀.left }
  refine ⟨U_ab, fam, hAb, hMod, N_U, ηU, openAbelianLocus_le_peakCharts C _ _, h_dim, hN_U, h_par,
    fun d ↦ by simp [fam, rmAct, Ab], fun τ ↦ ⟨hηU_eq τ, ?_⟩, fun τ ↦ ?_, ?_, ?_⟩
  · rw [← Category.assoc, hηU_eq τ, ← Over.comp_left, hΘ₀_pt τ]
  · have h_smooth_pb :
        SmoothOfRelativeDimension (Module.finrank ℚ F) ((Over.pullback (ηU τ)).obj A_U).hom :=
      (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
        (IsPullback.of_hasPullback A_U.hom (ηU τ)) h_dim
    have h_lat : ∀ l ∈ rmLattice P τ, eU_add τ l = 0 := fun l hl ↦
      rmLevelThetaCoord_map_eq_zero_of_mem_rmLattice P he hn hr τ hN_U (heU_coords τ) hl
    obtain ⟨u, hu_theta, hu_exp, hu_lat, _⟩ :=
      exists_rmUniformisation_pullback P he hn hr τ hN_U h_par (heU_coords τ) (heU_fibre τ)
        h_lat (Module.finrank ℚ F) h_smooth_pb
    refine ⟨u, hu_theta, hu_lat, fun d z ↦ ?_⟩
    rw [hu_exp]
    change Variety.fibrePointMap (E := F) A_U (ηU τ) (eU_add τ (rmIntActionHom d z)) =
      d • Variety.fibrePointMap (E := F) A_U (ηU τ) (eU_add τ z)
    rw [← heU_smul d τ z, map_smul]
  · obtain ⟨σ, -, hσ_pull, -, -⟩ :=
      exists_rmLevelSections P he hn hr i hη_sep hcU hx_cU hN_U heU_coords heU_smul
    exact ⟨σ, hσ_pull⟩
  · intro τ v G hvT α hα
    exact rmGoodReductionArc_landsIn_openAbelianLocus P he hn hr hr3 hpad i h_deg ιO hT C
      hτ₀_dense h_emb_glob hx₀_dense h_over_glob h_coords_glob τ G hvT hα

theorem nonempty_rmUniversalFamily_away (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} (hp0 : p0 ≠ 0) {e : F} (he : IsOddPolChoice P p0 e) {n : ℕ} (hn : Odd n) :
    ∃ (r i : ℕ) (hr : Odd r) (hr1 : 1 < r)
      (_ : Finite (RMLevelIndex P e (r ^ i * (r * r * n)))),
      let O := Localization.Away (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ)
      ∃ (ιO : O →+* ℂ)
        (C : RMLevelClosure P he hn hr hr1 i ιO)
        (C0 : RMNullClosure P he hn hr hr1 i ιO)
        (U_ab : C.scheme.left.Opens),
        Nonempty (RMUniversalFamily F U_ab.toScheme C0.scheme.left) ∧
        ∀ τ : HilbertHalfSpace F, (C.point τ).left (IsLocalRing.closedPoint ℂ) ∈ U_ab := by
  obtain ⟨r, hr3, hrcop, hpad⟩ := exists_rmHasPadding_coprime (F := F) (p := p0) hp0 1
  have hr : Odd r := by
    rw [Nat.odd_iff]
    by_contra h
    have h2 : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
    have hg := Nat.dvd_gcd h2 (dvd_mul_right 2 p0)
    rw [Nat.coprime_iff_gcd_eq_one.mp hrcop] at hg
    omega
  have hr1 : 1 < r := by omega
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he hN0
  let : Fintype (RMLevelIndex P e (r * r * n)) := Fintype.ofFinite _
  obtain ⟨i, h_deg⟩ :=
    exists_isCutDegree_rmThetaRank P he hn hr (fun _ : InfinitePlace F ↦ ⟨Complex.I, by simp⟩)
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have hfinM : Finite (RMLevelIndex P e (r ^ i * (r * r * n))) := finite_rmLevelIndex P he hM0
  let T_card : ℤ := (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ)
  let O := Localization.Away T_card
  have : IsNoetherianRing O :=
    IsLocalization.isNoetherianRing (Submonoid.powers T_card) O inferInstance
  have : Countable O :=
    (show Function.Surjective (fun p : ℤ × Submonoid.powers T_card ↦
        Localization.mk p.1 p.2) from
      fun x ↦ Localization.induction_on x fun p ↦ ⟨p, rfl⟩).countable
  have hT_C : IsUnit (algebraMap ℤ ℂ T_card) :=
    IsUnit.mk0 _ (by simp [T_card])
  let ιO : O →+* ℂ := IsLocalization.Away.lift T_card hT_C
  have hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O) := by
    simpa [T_card, eq_intCast] using IsLocalization.Away.algebraMap_isUnit (S := O) T_card
  obtain ⟨C⟩ : Nonempty (RMLevelClosure P he hn hr hr1 i ιO) := inferInstance
  obtain ⟨C0⟩ : Nonempty (RMNullClosure P he hn hr hr1 i ιO) := inferInstance
  obtain ⟨U_ab, fam, _, _, _, ηU, _, _, _, _, _, h_pt, _, _, _⟩ :=
    exists_rmUniversalFamily P he hn hr hr3 hpad i h_deg ιO hT C C0
  refine ⟨r, i, hr, hr1, hfinM, ιO, C, C0, U_ab, ⟨fam⟩, fun τ ↦ ?_⟩
  rw [← (h_pt τ).1]
  exact (ηU τ (IsLocalRing.closedPoint ℂ)).2

end Lib.HilbertModularForms.Geometry.Engine
