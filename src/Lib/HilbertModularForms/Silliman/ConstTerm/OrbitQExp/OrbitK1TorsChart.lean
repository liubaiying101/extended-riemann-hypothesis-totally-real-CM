module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FactorCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondAlgebraicity
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionCover
import Mathlib.Tactic.Ext

/-!
# Per-Factor Torsion Affine Chart for `orbitK1Scheme`

For any `M : S7CommonGlobalModels P p m_aux hpm`, narrow class `c`,
`uab : FactorUabChart M c τ_c`, and `t : MuTorsIdx P 𝔫 c`, builds an affine chart
`FactorTorsChart M 𝔫 c uab t` on `rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)` over `uab.W_Uab`,
evaluating on `rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ` for any `t' : MuTorsIdx P 𝔫 c`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section TorsChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Per-torsion affine chart on `rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)` over `uab.W_Uab`. -/
structure FactorTorsChart (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {τ_c : HilbertHalfSpace F} (uab : FactorUabChart M c τ_c)
    (t : MuTorsIdx P 𝔫 c) where
  s₀ : OrbitT M c
  hs₀_ne : rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ_c s₀ (rmPeriodMap τ_c ![0, muTorsRep t]) ≠ 0
  U_tors : (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).toOver.left.Opens
  hU_tors_aff : IsAffineOpen U_tors
  hU_tors_le : U_tors ≤ (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap ⁻¹ᵁ uab.W_Uab
  π_tors : MvPolynomial (OrbitT M c) Γ((M.X c).U_ab.toScheme, uab.W_Uab) →+*
    Γ((rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).toOver.left, U_tors)
  hπ_tors_surj : Function.Surjective π_tors
  hπ_tors_C : ∀ b, π_tors (MvPolynomial.C b) =
    (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap.appLE uab.W_Uab U_tors hU_tors_le b
  hU_tors_iff : ∀ (t' : MuTorsIdx P 𝔫 c) (τ : HilbertHalfSpace F),
    LandsIn (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ).left U_tors ↔
      LandsIn ((M.X c).ηU τ) uab.W_Uab ∧
      rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s₀ (rmPeriodMap τ ![0, muTorsRep t']) ≠ 0
  hπ_tors_eval : ∀ (t' : MuTorsIdx P 𝔫 c) (τ : HilbertHalfSpace F)
      (_ : LandsIn (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ).left U_tors)
      (hτ_uab : LandsIn ((M.X c).ηU τ) uab.W_Uab) (Q),
    ofSection (π_tors Q) (.of ℂ) (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ).left =
      MvPolynomial.eval₂ (evalAtComplexPoint ((M.X c).ηU τ) hτ_uab)
        (fun s ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s (rmPeriodMap τ ![0, muTorsRep t']) *
          (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s₀ (rmPeriodMap τ ![0, muTorsRep t']))⁻¹) Q

/-- Existence of `FactorTorsChart M 𝔫 c uab t`. -/
theorem exists_factorTorsChart (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {τ_c : HilbertHalfSpace F} (uab : FactorUabChart M c τ_c)
    (t : MuTorsIdx P 𝔫 c) : Nonempty (FactorTorsChart M 𝔫 c uab t) := by
  classical
  let X := M.X c
  have hs₀_ex : ∃ s : OrbitT M c,
      rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ_c s (rmPeriodMap τ_c ![0, muTorsRep t]) ≠ 0 := by
    have hcoords := (X.u_theta τ_c).hasFieldCoords (rmPeriodMap τ_c ![0, muTorsRep t])
    obtain ⟨s, hs⟩ := (X.N_U.pull ((Over.mapPullbackAdj (X.ηU τ_c)).counit.app X.A_U).left).exists_landsIn
      (atGeneric (X.u τ_c).expMap (rmPeriodMap τ_c ![0, muTorsRep t]))
    exact ⟨s, ((hcoords s).1.mp hs).ne_zero⟩
  let s₀ := hs₀_ex.choose; have hs₀_ne := hs₀_ex.choose_spec
  let R₀ := Γ(X.U_ab.toScheme, uab.W_Uab)
  let A_W : Scheme.{0} := pullback X.A_U.hom uab.hW_Uab_aff.fromSpec
  let p_AW : A_W ⟶ X.A_U.left := pullback.fst X.A_U.hom uab.hW_Uab_aff.fromSpec
  let s_AW : A_W ⟶ Spec R₀ := pullback.snd X.A_U.hom uab.hW_Uab_aff.fromSpec
  have hp_AW_pb : IsPullback p_AW s_AW X.A_U.hom uab.hW_Uab_aff.fromSpec :=
    IsPullback.of_hasPullback X.A_U.hom uab.hW_Uab_aff.fromSpec
  have : IsOpenImmersion p_AW := MorphismProperty.of_isPullback hp_AW_pb.flip inferInstance
  let N_W : LineBundle A_W (OrbitT M c) := X.N_U.pull p_AW
  obtain ⟨hU_AW_aff, π_t, hπ_t_surj, hπ_t_base, hπ_t_eval⟩ := (X.embeds.of_isPullback hp_AW_pb).exists_affine_chart s₀
  let U_AW : A_W.Opens := N_W.opens s₀
  let U_A : X.A_U.left.Opens := p_AW ''ᵁ U_AW
  have hU_A_aff : IsAffineOpen U_A := hU_AW_aff.image_of_isOpenImmersion p_AW
  let ι_T := (rmMTorsionι X (torsNorm_ne_zero 𝔫)).left
  have : IsClosedImmersion ι_T := isClosedImmersion_rmMTorsionι X (torsNorm_ne_zero 𝔫)
  let U_tors := ι_T ⁻¹ᵁ U_A
  have hU_tors_aff : IsAffineOpen U_tors := hU_A_aff.preimage ι_T
  have hU_tors_le : U_tors ≤ (rmMTorsion X (torsNorm_ne_zero 𝔫)).structureMap ⁻¹ᵁ uab.W_Uab := by
    rintro x ⟨y, _, hy⟩
    have h1 : (rmMTorsion X (torsNorm_ne_zero 𝔫)).structureMap x = X.A_U.hom (ι_T x) := by
      change (rmMTorsion X (torsNorm_ne_zero 𝔫)).toOver.hom x = _
      rw [← Scheme.Hom.comp_apply, Over.w (rmMTorsionι X (torsNorm_ne_zero 𝔫))]
    change (rmMTorsion X (torsNorm_ne_zero 𝔫)).structureMap x ∈ (uab.W_Uab : Set _)
    rw [h1, ← hy]
    change (p_AW ≫ X.A_U.hom) y ∈ (uab.W_Uab : Set _)
    rw [pullback.condition, Scheme.Hom.comp_apply]
    have hr : Set.range uab.hW_Uab_aff.fromSpec = (uab.W_Uab : Set _) := by
      rw [← Scheme.Hom.coe_opensRange, uab.hW_Uab_aff.opensRange_fromSpec]
    exact hr ▸ Set.mem_range_self _
  let pull_AW : Γ(A_W, U_AW) →+* Γ((rmMTorsion X (torsNorm_ne_zero 𝔫)).toOver.left, U_tors) :=
    (ι_T.app U_A).hom.comp (p_AW.appIso U_AW).inv.hom
  let π_tors := pull_AW.comp π_t
  have hπ_tors_surj : Function.Surjective π_tors :=
    ((ι_T.app_surjective U_A hU_A_aff).comp
      (fun b ↦ ⟨(p_AW.appIso U_AW).hom b, (p_AW.appIso U_AW).hom_inv_id_apply b⟩)).comp hπ_t_surj
  have hpull_ev {A : CommRingCat} {q : Spec A ⟶ (rmMTorsion X (torsNorm_ne_zero 𝔫)).toOver.left}
      {q_AW : Spec A ⟶ A_W} (hq_eq : q ≫ ι_T = q_AW ≫ p_AW) (hq : LandsIn q U_tors)
      (hq_AW : LandsIn q_AW U_AW) (s : Γ(A_W, U_AW)) :
      ofSection (pull_AW s) A q = ofSection s A q_AW := by
    rw [show pull_AW s = ι_T.appLE (p_AW ''ᵁ U_AW) U_tors le_rfl ((p_AW.appIso U_AW).inv s) from by
        change (ι_T.app U_A) ((p_AW.appIso U_AW).inv s) = _; rw [Scheme.Hom.app_eq_appLE ι_T],
      ofSection_appLE ι_T le_rfl _ hq, hq_eq,
      ← ofSection_appLE p_AW (p_AW.preimage_image_eq U_AW).ge _ hq_AW]
    have hinv := (p_AW.appIso U_AW).inv_hom_id_apply s
    rw [Scheme.Hom.appIso_hom'] at hinv; exact congrArg (ofSection · A q_AW) hinv
  have hlift {A : CommRingCat} (q : Spec A ⟶ (rmMTorsion X (torsNorm_ne_zero 𝔫)).toOver.left)
      (hq : LandsIn q U_tors) : ∃ q_AW : Spec A ⟶ A_W,
        q_AW ≫ p_AW = q ≫ ι_T ∧ q_AW ≫ s_AW ≫ uab.hW_Uab_aff.fromSpec =
          q ≫ (rmMTorsion X (torsNorm_ne_zero 𝔫)).structureMap ∧ LandsIn q_AW U_AW := by
    have hφ_sub : Set.range (q ≫ (rmMTorsion X (torsNorm_ne_zero 𝔫)).structureMap) ⊆
        Set.range uab.hW_Uab_aff.fromSpec := by
      rintro _ ⟨z, rfl⟩; rw [← Scheme.Hom.coe_opensRange, uab.hW_Uab_aff.opensRange_fromSpec]
      exact hU_tors_le (hq trivial)
    let φ := IsOpenImmersion.lift uab.hW_Uab_aff.fromSpec (q ≫ (rmMTorsion X (torsNorm_ne_zero 𝔫)).structureMap) hφ_sub
    have hφ_fac : φ ≫ uab.hW_Uab_aff.fromSpec = q ≫ (rmMTorsion X (torsNorm_ne_zero 𝔫)).structureMap :=
      IsOpenImmersion.lift_fac uab.hW_Uab_aff.fromSpec _ hφ_sub
    have hq_comm : (q ≫ ι_T) ≫ X.A_U.hom = φ ≫ uab.hW_Uab_aff.fromSpec := by
      rw [hφ_fac, Category.assoc, Over.w (rmMTorsionι X (torsNorm_ne_zero 𝔫))]; rfl
    let q_AW : Spec A ⟶ A_W := pullback.lift (q ≫ ι_T) φ hq_comm
    refine ⟨q_AW, pullback.lift_fst _ _ hq_comm, by
      rw [← Category.assoc, pullback.lift_snd]; exact hφ_fac, ?_⟩
    intro z _; rw [← p_AW.preimage_image_eq U_AW]; change p_AW (q_AW z) ∈ p_AW ''ᵁ U_AW
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]; exact landsIn_preimage.1 hq trivial
  have hπ_tors_C (b : R₀) : π_tors (MvPolynomial.C b) =
      (rmMTorsion X (torsNorm_ne_zero 𝔫)).structureMap.appLE uab.W_Uab U_tors hU_tors_le b := by
    let q1 := hU_tors_aff.fromSpec
    have hq1 : LandsIn q1 U_tors := by simpa using landsIn_fromSpec hU_tors_aff (𝟙 _)
    obtain ⟨q_AW, hq_fst, hq_snd, hq_AW⟩ := hlift q1 hq1
    suffices h : ofSection (π_tors (MvPolynomial.C b)) _ q1 =
        ofSection ((rmMTorsion X (torsNorm_ne_zero 𝔫)).structureMap.appLE uab.W_Uab U_tors hU_tors_le b) _ q1 by
      rw [← Category.id_comp q1, ← Spec.map_id] at h
      simp only [q1, ofSection_map_fromSpec] at h
      exact h
    rw [show π_tors (MvPolynomial.C b) = pull_AW (π_t (MvPolynomial.C b)) from rfl,
      hpull_ev hq_fst.symm hq1 hq_AW, hπ_t_eval hq_AW (MvPolynomial.C b), MvPolynomial.eval₂Hom_C,
      ofSection_appLE _ hU_tors_le b hq1, ← hq_snd, ← Category.assoc]
    conv_rhs => rw [← Spec.map_preimage (q_AW ≫ s_AW)]
    exact (ofSection_map_fromSpec uab.hW_Uab_aff b (Spec.preimage (q_AW ≫ s_AW))).symm
  have hq_A (t' : MuTorsIdx P 𝔫 c) (τ : HilbertHalfSpace F) :
      (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ).left ≫ ι_T =
        ((X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t'])).left ≫ (X.toFamily (X.ηU τ)).left := by
    rw [rmTorsionComplexPt_comp_ι, expMap_torsIdxRep_muTors]
  have hU_tors_iff (t' : MuTorsIdx P 𝔫 c) (τ : HilbertHalfSpace F) :
      LandsIn (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ).left U_tors ↔
        LandsIn (X.ηU τ) uab.W_Uab ∧
        rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s₀ (rmPeriodMap τ ![0, muTorsRep t']) ≠ 0 := by
    constructor
    · intro hq
      have hτ_uab : LandsIn (X.ηU τ) uab.W_Uab := by
        rw [← rmTorsionComplexPt_comp_structureMap M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ]
        exact landsIn_preimage.1 (hq.mono hU_tors_le)
      obtain ⟨q_AW, hq_fst, _, hq_AW⟩ := hlift _ hq
      have hq_N : LandsIn (q_AW ≫ p_AW) (X.N_U.opens s₀) := landsIn_preimage.1 hq_AW
      rw [hq_fst, hq_A t' τ] at hq_N
      have h_eq : LandsIn (atGeneric (X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t']))
          ((X.N_U.pull ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left).opens s₀) := by
        rw [LineBundle.pull_opens, landsIn_preimage]; exact hq_N
      exact ⟨hτ_uab, (((X.u_theta τ).hasFieldCoords (rmPeriodMap τ ![0, muTorsRep t'])).landsIn_iff_isUnit s₀).mp h_eq |>.ne_zero⟩
    · rintro ⟨hτ_uab, hne⟩
      let q_A := ((X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t'])).left ≫ (X.toFamily (X.ηU τ)).left
      have hφ_sub : Set.range (X.ηU τ) ⊆ Set.range uab.hW_Uab_aff.fromSpec := by
        rintro _ ⟨z, rfl⟩; rw [← Scheme.Hom.coe_opensRange, uab.hW_Uab_aff.opensRange_fromSpec]; exact hτ_uab trivial
      let φ := IsOpenImmersion.lift uab.hW_Uab_aff.fromSpec (X.ηU τ) hφ_sub
      have hqA_eq : q_A ≫ X.A_U.hom = φ ≫ uab.hW_Uab_aff.fromSpec := by
        dsimp only [φ]; rw [IsOpenImmersion.lift_fac]
        change (_ ≫ ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left) ≫ X.A_U.hom = _
        erw [Category.assoc, Over.w ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U),
          Over.map_obj_hom, ← Category.assoc, Over.w ((X.u τ).expMap _), Category.id_comp]
      let q_W : Spec (.of ℂ) ⟶ A_W := pullback.lift q_A φ hqA_eq
      have hq_W_lands : LandsIn q_W U_AW := by
        rw [show U_AW = p_AW ⁻¹ᵁ X.N_U.opens s₀ from rfl, landsIn_preimage, pullback.lift_fst]
        have h_eq : LandsIn q_A (X.N_U.opens s₀) ↔
            LandsIn (atGeneric (X.u τ).expMap (rmPeriodMap τ ![0, muTorsRep t']))
              ((X.N_U.pull ((Over.mapPullbackAdj (X.ηU τ)).counit.app X.A_U).left).opens s₀) := by
          rw [LineBundle.pull_opens, landsIn_preimage]; rfl
        rw [h_eq]; exact (((X.u_theta τ).hasFieldCoords _).landsIn_iff_isUnit s₀).2 hne.isUnit
      refine landsIn_preimage.2 fun z _ ↦ ?_
      change ((rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ).left ≫ ι_T) z ∈ p_AW ''ᵁ U_AW
      rw [hq_A t' τ]; change q_A z ∈ p_AW ''ᵁ U_AW
      rw [← pullback.lift_fst q_A φ hqA_eq, Scheme.Hom.comp_apply]
      exact Set.mem_image_of_mem _ (hq_W_lands trivial)
  have hπ_tors_eval (t' : MuTorsIdx P 𝔫 c) (τ : HilbertHalfSpace F)
      (hlands : LandsIn (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ).left U_tors)
      (hτ_uab : LandsIn (X.ηU τ) uab.W_Uab) (Q) :
      ofSection (π_tors Q) (.of ℂ) (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ).left =
        MvPolynomial.eval₂ (evalAtComplexPoint (X.ηU τ) hτ_uab)
          (fun s ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s (rmPeriodMap τ ![0, muTorsRep t']) *
            (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s₀ (rmPeriodMap τ ![0, muTorsRep t']))⁻¹) Q := by
    obtain ⟨q_AW, hq_fst, hq_snd, hq_AW⟩ := hlift _ hlands
    rw [show π_tors Q = pull_AW (π_t Q) from rfl, hpull_ev hq_fst.symm hlands hq_AW,
      hπ_t_eval hq_AW Q, MvPolynomial.coe_eval₂Hom]
    have hbase : (Spec.preimage (q_AW ≫ s_AW)).hom = evalAtComplexPoint (X.ηU τ) hτ_uab := by
      ext b; change (Spec.preimage (q_AW ≫ s_AW)).hom b = ofSection b (.of ℂ) (X.ηU τ)
      rw [← ofSection_map_fromSpec uab.hW_Uab_aff b (Spec.preimage (q_AW ≫ s_AW)),
        Spec.map_preimage, Category.assoc, hq_snd,
        rmTorsionComplexPt_comp_structureMap M 𝔫 c (muTorsToTorsIdx P 𝔫 c t') τ]
    rw [hbase]
    refine congrArg (fun f ↦ MvPolynomial.eval₂ _ f Q) (funext fun s ↦ ?_)
    have h_hc_A : X.N_U.IsHomogeneousCoords (q_AW ≫ p_AW)
        (fun l ↦ rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ l (rmPeriodMap τ ![0, muTorsRep t'])) := by
      rw [hq_fst, hq_A t' τ, ← New.LineBundle.IsHomogeneousCoords.pull_iff]
      exact (X.u_theta τ).hasFieldCoords (rmPeriodMap τ ![0, muTorsRep t'])
    have hne : rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) τ s₀ (rmPeriodMap τ ![0, muTorsRep t']) ≠ 0 :=
      ((hU_tors_iff t' τ).mp hlands).2
    exact (New.LineBundle.IsHomogeneousCoords.pull_iff.mp h_hc_A).transition_eq_mul_inverse hne.isUnit s |>.trans
      (by rw [Ring.inverse_eq_inv'])
  exact ⟨⟨s₀, hs₀_ne, U_tors, hU_tors_aff, hU_tors_le, π_tors, hπ_tors_surj, hπ_tors_C, hU_tors_iff, hπ_tors_eval⟩⟩

end TorsChart

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
