module

public import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
import Lib.HilbertModularForms.Geometry.Engine.RMFiberMap
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Dense
import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionEtale
import Lib.HilbertModularForms.Geometry.Engine.RMUniformHol
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open DualNumber Matrix Module New.ProjSpace New.Variety New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open scoped Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShifted_isHolomorphicImmersionAt
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (τ : HilbertHalfSpace F) :
    IsHolomorphicImmersionAt
      (fun w : Fin (Module.finrank ℚ F) → ℂ ↦ Xsh.ηU (rmHalfSpaceOfFin w, 0))
      (rmFinOfHalfSpace τ) := by
  let τ₀ : InfinitePlace F → ℂ := fun p ↦ (τ p : ℂ)
  have hτ₀ : τ₀ ∈ halfSpaceSet F := fun p ↦ (τ p).im_pos
  let hτ_imm (τ' : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun p ↦ UpperHalfPlane.ofComplex (τ' p)
  let ψ (q : (InfinitePlace F → ℂ) × RMComplexSpace F) : Spec (CommRingCat.of ℂ) ⟶ Xsh.A_U.left :=
    atGeneric (Xsh.u (hτ_imm q.1, 0)).expMap q.2 ≫
      ((Over.mapPullbackAdj (Xsh.ηU (hτ_imm q.1, 0))).counit.app Xsh.A_U).left
  have h_hol (z : RMComplexSpace F) : HolomorphicAt ψ (τ₀, z) :=
    rmShiftedUniformisation_holomorphicAt Xsh hτ₀ z
  have h_over (τ' : InfinitePlace F → ℂ) (z : RMComplexSpace F) :
      ψ (τ', z) ≫ Xsh.A_U.hom = Xsh.ηU (hτ_imm τ', 0) := by
    dsimp [ψ]
    have hw1 := Over.w ((Over.mapPullbackAdj (Xsh.ηU (hτ_imm τ', 0))).counit.app Xsh.A_U)
    have hw2 := Over.w ((Xsh.u (hτ_imm τ', 0)).expMap z)
    dsimp at hw1 hw2
    rw [Category.assoc, hw1, ← Category.assoc, hw2, Category.id_comp]
  have h_imm_aux : IsHolomorphicImmersionAt (fun τ' : InfinitePlace F → ℂ ↦ Xsh.ηU (hτ_imm τ', 0)) τ₀ := by
    refine ⟨?_, fun v hv ↦ ?_⟩
    · simpa [h_over _ 0] using ((h_hol 0).comp (g := fun τ' ↦ (τ', (0 : RMComplexSpace F)))
        (ContDiffAt.analyticAt (by fun_prop))).comp_hom Xsh.A_U.hom
    let T (y : RMComplexSpace F) (τ' : InfinitePlace F → ℂ) : RMComplexSpace F :=
      rmPeriodTransport τ τ' y
    let T' (y : RMComplexSpace F) : RMComplexSpace F := fderiv ℂ (T y) τ₀ v
    have hT_self (y : RMComplexSpace F) : T y τ₀ = y := by
      ext w
      have him : (τ w).im ≠ 0 := (τ w).im_pos.ne'
      apply Complex.ext
      · simp [T, rmPeriodTransport, rmCoordX, rmCoordY, τ₀]
      · simp [T, rmPeriodTransport, rmCoordX, rmCoordY, τ₀, div_mul_cancel₀ _ him]
    have hT_diff (y : RMComplexSpace F) : HasFDerivAt (T y) (rmPeriodTransportCLM τ y) τ₀ :=
      hasFDerivAt_rmPeriodTransport τ y τ₀
    have h_torsion (l : RMComplexSpace F) (hl : l ∈ rmLattice P τ) (k : ℕ) (hk : k ≠ 0) :
        IsFirstOrderConst ψ (τ₀, (k : ℂ)⁻¹ • T l τ₀) (v, (k : ℂ)⁻¹ • T' l) := by
      have h_curve : HasFDerivAt (fun τ' : InfinitePlace F → ℂ ↦ (τ', (k : ℂ)⁻¹ • T l τ'))
          ((ContinuousLinearMap.id ℂ (InfinitePlace F → ℂ)).prod
            ((k : ℂ)⁻¹ • fderiv ℂ (T l) τ₀)) τ₀ := by
        rw [(hT_diff l).fderiv]
        exact (hasFDerivAt_id τ₀).prodMk ((hT_diff l).const_smul (k : ℂ)⁻¹)
      have h_mul_eq : ∀ᶠ τ' in 𝓝 τ₀,
          ψ (τ', (k : ℂ)⁻¹ • T l τ') ≫ (k • 𝟙 Xsh.A_U).left =
            Xsh.ηU (hτ_imm τ', 0) ≫ (0 : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶ Xsh.A_U).left := by
        filter_upwards [isOpen_halfSpaceSet.mem_nhds hτ₀] with τ' hτ'
        have h_lat : T l τ' ∈ (Xsh.u (hτ_imm τ', 0)).lattice := by
          rw [Xsh.u_lattice]
          exact rmPeriodTransport_mem_rmLattice P τ hτ' hl
        have h_exp0 : (Xsh.u (hτ_imm τ', 0)).expMap (T l τ') = 0 :=
          ((Xsh.u (hτ_imm τ', 0)).eq_zero_iff (T l τ')).mp h_lat
        have h_k : k • ((k : ℂ)⁻¹ • T l τ') = T l τ' := by
          rw [← Nat.cast_smul_eq_nsmul ℂ k, smul_smul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), one_smul]
        let bc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (hτ_imm τ', 0))
        calc ψ (τ', (k : ℂ)⁻¹ • T l τ') ≫ (k • 𝟙 Xsh.A_U).left
            = ((Xsh.u (hτ_imm τ', 0)).expMap ((k : ℂ)⁻¹ • T l τ')).left ≫
                ((Over.mapPullbackAdj (Xsh.ηU (hτ_imm τ', 0))).counit.app Xsh.A_U).left ≫
                  (k • 𝟙 Xsh.A_U).left := by
              simp [ψ, atGeneric_eq, Category.assoc]
          _ = ((Xsh.u (hτ_imm τ', 0)).expMap ((k : ℂ)⁻¹ • T l τ')).left ≫
                (k • 𝟙 ((Over.pullback (Xsh.ηU (hτ_imm τ', 0))).obj Xsh.A_U)).left ≫
                  ((Over.mapPullbackAdj (Xsh.ηU (hτ_imm τ', 0))).counit.app Xsh.A_U).left := by
              rw [← bc.nsmul_id_comp k]
          _ = ((Xsh.u (hτ_imm τ', 0)).expMap (k • ((k : ℂ)⁻¹ • T l τ'))).left ≫
                ((Over.mapPullbackAdj (Xsh.ηU (hτ_imm τ', 0))).counit.app Xsh.A_U).left := by
              rw [← Category.assoc, ← Over.comp_left, comp_nsmul, Category.comp_id, ← map_nsmul]
          _ = (bc.pullSection 0).left ≫
                ((Over.mapPullbackAdj (Xsh.ηU (hτ_imm τ', 0))).counit.app Xsh.A_U).left := by
              rw [h_k, h_exp0, map_zero]
          _ = Xsh.ηU (hτ_imm τ', 0) ≫ (0 : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶ Xsh.A_U).left :=
              bc.pullSection_comp 0
      have h_still :
          IsFirstOrderConst (fun τ' ↦ ψ (τ', (k : ℂ)⁻¹ • T l τ') ≫ (k • 𝟙 Xsh.A_U).left) τ₀ v := by
        have h_still0 :
            IsFirstOrderConst (fun τ' ↦ Xsh.ηU (hτ_imm τ', 0) ≫ (0 : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶ Xsh.A_U).left)
              τ₀ v :=
          hv.comp_hom (0 : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶ Xsh.A_U).left
        unfold IsFirstOrderConst at h_still0 ⊢
        dsimp only at h_still0 ⊢
        rw [Filter.Eventually.self_of_nhds h_mul_eq]
        exact h_still0.congr (Filter.Eventually.mono h_mul_eq fun _ h ↦ h.symm)
      have h_hol_pt : HolomorphicAt ψ (τ₀, (k : ℂ)⁻¹ • T l τ₀) := h_hol ((k : ℂ)⁻¹ • T l τ₀)
      have h_jet_mul :
          IsFirstOrderConst (fun q ↦ ψ q ≫ (k • 𝟙 Xsh.A_U).left) (τ₀, (k : ℂ)⁻¹ • T l τ₀)
            (v, (k : ℂ)⁻¹ • T' l) :=
        (isJet_comp_iff h_curve (h_hol_pt.comp_hom (k • 𝟙 Xsh.A_U).left)).mp h_still
      exact h_hol_pt.isFirstOrderConst_of_nsmul Xsh.relDim hk h_jet_mul
    obtain ⟨-, h_fibre_still⟩ :=
      (Xsh.u (hτ_imm τ₀, 0)).isHolomorphicImmersionAt_of_isPullback
        (isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (hτ_imm τ₀, 0))).isPullback 0
    refine rmPeriodTransport_fderiv_eq_zero_of_complexLinear τ v fun y ↦
      sub_eq_zero.mp (h_fibre_still _ ?_)
    refine (isJet_comp_iff (hasFDerivAt_prodMk_right τ₀ 0) (h_hol 0)).mpr
      (isFirstOrderConst_iff.mpr fun U r hU ↦ ?_)
    obtain ⟨h_near, h_analytic⟩ : (∀ᶠ w in 𝓝 (τ₀, 0), LandsIn (ψ w) U) ∧
        AnalyticAt ℂ (fun w ↦ PointFn.ofSection r (CommRingCat.of ℂ) (ψ w)) (τ₀, 0) :=
      h_hol 0 (PointFn.isRegularOn_ofSection r) hU
    obtain ⟨D₂, hD₂⟩ := h_analytic.fderiv.differentiableAt
    set i : RMComplexSpace F →L[ℂ] (InfinitePlace F → ℂ) × RMComplexSpace F := .inr ℂ _ _
    have h_fderiv_T'_eq (y : RMComplexSpace F) :
        fderiv ℂ (fun q ↦ PointFn.ofSection r _ (ψ q)) (τ₀, 0) (i (T' y)) = -D₂ (i y) (v, 0) := by
      have := rmLattice_discrete P τ
      have := rmLattice_isZLattice P τ
      have h_span : y ∈ Submodule.span ℝ (rmLattice P τ : Set (RMComplexSpace F)) := by
        simp [IsZLattice.span_top]
      induction h_span using Submodule.span_induction with
      | mem l hl =>
        refine fderiv_apply_eq_neg_of_eventually_eq_zero hD₂ ?_
        have h_curve_lim : Filter.Tendsto (fun k : ℕ ↦ (τ₀, (k : ℂ)⁻¹ • T l τ₀)) Filter.atTop (𝓝 (τ₀, 0)) :=
          tendsto_const_nhds.prodMk_nhds (tendsto_inv_atTop_nhds_zero_nat.zero_smul_const _)
        filter_upwards [Filter.eventually_ne_atTop 0, h_curve_lim.eventually h_near] with k hk h_in
        simpa [i, hT_self] using isFirstOrderConst_iff.mp (h_torsion l hl k hk) U r h_in
      | zero =>
        have h0 : T 0 = 0 := by
          ext τ' w
          simp [T, rmPeriodTransport, rmCoordX, rmCoordY]
        simp [T', h0]
      | add y y' _ _ hy hy' =>
        have h_T'_add : T' (y + y') = T' y + T' y' := by
          have h_add : T (y + y') = T y + T y' := by
            ext τ' w
            simp [T, rmPeriodTransport, rmCoordX, rmCoordY, Complex.add_im, Complex.add_re, add_div]
            ring
          have h_diff_add := (hT_diff y).add (hT_diff y')
          rw [← h_add] at h_diff_add
          simp [T', h_diff_add.fderiv, (hT_diff y).fderiv, (hT_diff y').fderiv]
        simp only [h_T'_add, map_add, add_apply, neg_add, hy, hy']
      | smul a y _ hy =>
        have h_T'_smul : T' (a • y) = a • T' y := by
          have h_smul : T (a • y) = (a : ℂ) • T y := by
            ext τ' w
            simp [T, rmPeriodTransport, rmCoordX, rmCoordY, Complex.real_smul]
            ring
          have h_diff_smul := (hT_diff y).const_smul (a : ℂ)
          rw [← h_smul] at h_diff_smul
          simp [T', h_diff_smul.fderiv, (hT_diff y).fderiv]
        simp [h_T'_smul, hy]
    have h_diff_arg :
        (0, T' (Complex.I • y) - Complex.I • T' y) = i (T' (Complex.I • y)) - Complex.I • i (T' y) := by
      simp [i]
    change (fderiv ℂ (fun q ↦ PointFn.ofSection r _ (ψ q)) (τ₀, 0))
      (0, T' (Complex.I • y) - Complex.I • T' y) = 0
    rw [h_diff_arg, map_sub, map_smul, h_fderiv_T'_eq, h_fderiv_T'_eq]
    simp
  let eFin : (Fin (Module.finrank ℚ F) → ℂ) →L[ℂ] (InfinitePlace F → ℂ) :=
    ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj (R := ℂ) ((rmPlaceEquiv F).symm p)
  have he_pt : eFin (rmFinOfHalfSpace τ) = τ₀ := by
    ext p
    simp [eFin, rmFinOfHalfSpace, τ₀]
  have he_inj : Function.Injective eFin := by
    intro w₁ w₂ h
    ext k
    simpa [eFin] using congrFun h (rmPlaceEquiv F k)
  rw [← he_pt] at h_imm_aux
  refine ⟨h_imm_aux.1.comp (eFin.analyticAt _), fun v hv ↦ ?_⟩
  have h_jet := (isJet_comp_iff (eFin.hasFDerivAt) h_imm_aux.1).mp hv
  exact he_inj ((h_imm_aux.2 (eFin v) h_jet).trans (map_zero eFin).symm)

lemma rmModuli2_complex_immersion_and_dense [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    let φ₂ (w : Fin (Module.finrank ℚ F) → ℂ) : Spec (.of ℂ) ⟶ rmModuli2 Xsh :=
      Xsh.ηU (rmHalfSpaceOfFin w, 0) ≫ rmModuli2π Xsh
    let w₀ : Fin (Module.finrank ℚ F) → ℂ := rmFinOfHalfSpace Xsh.τ₀
    IsHolomorphicImmersionAt φ₂ w₀ ∧
      IsDenseFamily (fun _ : Unit ↦ φ₂ w₀) ∧
      ∀ w : Fin (Module.finrank ℚ F) → ℂ,
        φ₂ w₀ (IsLocalRing.closedPoint ℂ) ⤳ φ₂ w (IsLocalRing.closedPoint ℂ) := by
  intro φ₂ w₀
  let φ (w : Fin (Module.finrank ℚ F) → ℂ) : Spec (.of ℂ) ⟶ Xsh.U_sh.toScheme :=
    Xsh.ηU (rmHalfSpaceOfFin w, 0)
  have h_imm := rmShifted_isHolomorphicImmersionAt Xsh Xsh.τ₀
  have h_w0 : rmHalfSpaceOfFin w₀ = Xsh.τ₀ := by
    ext pl
    simp [w₀, rmHalfSpaceOfFin, rmFinOfHalfSpace,
      UpperHalfPlane.ofComplex_apply_of_im_pos (Xsh.τ₀ pl).im_pos]
  have h_pi_eq (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) :
      Xsh.ηU (τ, δ) ≫ rmModuli2π Xsh = Xsh.ηU (τ, 0) ≫ rmModuli2π Xsh := by
    let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (τ, 0))
    let pt := hbc.pointEquiv ((Xsh.u (τ, 0)).expMap (rmTwoTorsionLift P τ δ))
    have h2 : (2 : ℕ) • pt = 0 := by
      dsimp only [pt]
      rw [← map_nsmul]
      have hlat : (2 : ℕ) • rmTwoTorsionLift P τ δ ∈ (Xsh.u (τ, 0)).lattice := by
        rw [Xsh.u_lattice]
        exact two_smul_rmTwoTorsionLift_mem P τ δ
      rw [← map_nsmul, ((Xsh.u (τ, 0)).eq_zero_iff _).mp hlat, map_zero]
    obtain ⟨y, hy⟩ := rmShiftedTwoTorsion_lift_exists Xsh pt h2
    have h_act : y.left ≫ rmShiftedAct Xsh = Xsh.ηU (τ, 0 + δ) :=
      (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.2.2.2 (τ, 0) δ y.left y.w
        (by
          apply Over.OverMorphism.ext
          simpa [pt] using congrArg Over.Hom.left hy.symm)
    have h_ker := (rmModuli2_quotient_props Xsh).2.2.2.2.1.w
    have hyw : y.left ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU (τ, 0) := y.w
    calc Xsh.ηU (τ, δ) ≫ rmModuli2π Xsh
        = Xsh.ηU (τ, 0 + δ) ≫ rmModuli2π Xsh := by simp
      _ = (y.left ≫ rmShiftedAct Xsh) ≫ rmModuli2π Xsh := by rw [h_act]
      _ = y.left ≫ (rmShiftedTwoTorsion Xsh).structureMap ≫ rmModuli2π Xsh := by
          rw [Category.assoc, ← h_ker]
      _ = Xsh.ηU (τ, 0) ≫ rmModuli2π Xsh := by rw [← Category.assoc, hyw]
  have h_dense : IsDenseFamily (fun _ : Unit ↦ φ₂ w₀) := by
    intro z
    have h_surj := (rmModuli2_quotient_props Xsh).2.2.1
    obtain ⟨u, rfl⟩ := h_surj.1 z
    have h_mem : rmModuli2π Xsh u ∈ closure (Set.range fun _ : Unit ↦ φ₂ w₀ (IsLocalRing.closedPoint ℂ)) :=
      Xsh.τ₀_dense.induction_on u (isClosed_closure.preimage (rmModuli2π Xsh).continuous) fun δ ↦ by
        change rmModuli2π Xsh (Xsh.ηU (Xsh.τ₀, δ) (IsLocalRing.closedPoint ℂ)) ∈
          closure (Set.range fun _ : Unit ↦ φ₂ w₀ (IsLocalRing.closedPoint ℂ))
        apply subset_closure
        refine ⟨(), ?_⟩
        change (Xsh.ηU (rmHalfSpaceOfFin w₀, 0) ≫ rmModuli2π Xsh) (IsLocalRing.closedPoint ℂ) =
          (Xsh.ηU (Xsh.τ₀, δ) ≫ rmModuli2π Xsh) (IsLocalRing.closedPoint ℂ)
        rw [h_w0, h_pi_eq Xsh.τ₀ δ]
    exact h_mem
  refine ⟨⟨h_imm.1.comp_hom (rmModuli2π Xsh), fun v hv ↦ ?_⟩, h_dense, fun w ↦ ?_⟩
  · obtain ⟨τ_φ, hτ_jet⟩ := h_imm.1.exists_isJet (M := ℂ) (.applyₗ v)
    let τ₁ : Spec (.of (TrivSqZeroExt ℂ ℂ)) ⟶ Xsh.U_sh.toScheme :=
      specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ φ w₀
    have h_eq_pi : τ_φ ≫ rmModuli2π Xsh = τ₁ ≫ rmModuli2π Xsh :=
      (hτ_jet.comp_hom (rmModuli2π Xsh)).unique (by simpa [φ₂, τ₁] using hv)
    let hkp := (rmModuli2_quotient_props Xsh).2.2.2.2.1
    let y : Spec (.of (TrivSqZeroExt ℂ ℂ)) ⟶ (rmShiftedTwoTorsion Xsh).carrier :=
      hkp.lift τ₁ τ_φ h_eq_pi.symm
    have hy_fst : y ≫ (rmShiftedTwoTorsion Xsh).structureMap = τ₁ := hkp.lift_fst _ _ _
    have hy_snd : y ≫ rmShiftedAct Xsh = τ_φ := hkp.lift_snd _ _ _
    let y₀ : Spec (.of (TrivSqZeroExt ℂ ℂ)) ⟶ (rmShiftedTwoTorsion Xsh).carrier :=
      specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ sqZeroReduction ℂ ℂ ≫ y
    have h_id : sqZeroReduction ℂ ℂ ≫ specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) = 𝟙 _ := by
      dsimp [sqZeroReduction, specMap]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))).trans (Spec.map_id _)
    have hy₀_fst : y₀ ≫ (rmShiftedTwoTorsion Xsh).structureMap = τ₁ := by
      dsimp only [y₀]
      rw [Category.assoc, Category.assoc, hy_fst]
      dsimp only [τ₁]
      rw [← Category.assoc (sqZeroReduction ℂ ℂ), h_id, Category.id_comp]
    have h_red_y : sqZeroReduction ℂ ℂ ≫ y = sqZeroReduction ℂ ℂ ≫ y₀ := by
      dsimp only [y₀]
      rw [← Category.assoc (sqZeroReduction ℂ ℂ), h_id, Category.id_comp]
    let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) τ₁
    let s₁ := hbc.pointEquiv.symm
      (Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left)
        (by change _ ≫ Xsh.A_U.hom = 𝟙 _ ≫ τ₁; erw [Category.assoc, Over.w, Category.id_comp]; exact hy_fst) :
        (Over.map τ₁).obj (𝟙_ (Over (Spec (.of (TrivSqZeroExt ℂ ℂ))))) ⟶ Xsh.A_U)
    let s₀ := hbc.pointEquiv.symm
      (Over.homMk (y₀ ≫ (rmShiftedTwoTorsionι Xsh).left)
        (by change _ ≫ Xsh.A_U.hom = 𝟙 _ ≫ τ₁; erw [Category.assoc, Over.w, Category.id_comp]; exact hy₀_fst) :
        (Over.map τ₁).obj (𝟙_ (Over (Spec (.of (TrivSqZeroExt ℂ ℂ))))) ⟶ Xsh.A_U)
    have h2s : (2 : ℕ) • (s₁ - s₀) = 0 := by
      rw [smul_sub, sub_eq_zero]
      apply hbc.pointEquiv.injective
      rw [map_nsmul, map_nsmul, hbc.pointEquiv.apply_symm_apply, hbc.pointEquiv.apply_symm_apply]
      have h_pt (z : Spec (.of (TrivSqZeroExt ℂ ℂ)) ⟶ (rmShiftedTwoTorsion Xsh).carrier)
          (hz : z ≫ (rmShiftedTwoTorsion Xsh).structureMap = τ₁) :
          (2 : ℕ) • (Over.homMk (z ≫ (rmShiftedTwoTorsionι Xsh).left)
            (by change _ ≫ Xsh.A_U.hom = 𝟙 _ ≫ τ₁; erw [Category.assoc, Over.w, Category.id_comp]; exact hz) :
            (Over.map τ₁).obj (𝟙_ (Over (Spec (.of (TrivSqZeroExt ℂ ℂ))))) ⟶ Xsh.A_U) = 0 := by
        let z' : (Over.map τ₁).obj (𝟙_ (Over (Spec (.of (TrivSqZeroExt ℂ ℂ))))) ⟶ (rmShiftedTwoTorsion Xsh).toOver :=
          Over.homMk z (by change z ≫ (rmShiftedTwoTorsion Xsh).structureMap = 𝟙 _ ≫ τ₁; rw [Category.id_comp]; exact hz)
        change (2 : ℕ) • (z' ≫ rmShiftedTwoTorsionι Xsh) = 0
        rw [← comp_nsmul, rmShiftedTwoTorsionι_two_smul Xsh, AddMonObj.comp_zero]
      rw [h_pt y hy_fst, h_pt y₀ hy₀_fst]
    have h_inf : New.IsInfinitesimal (CommRingCat.ofHom (fstHom ℂ ℂ ℂ).toRingHom) (s₁ - s₀) := by
      rw [New.IsInfinitesimal, AddGrpObj.comp_sub, sub_eq_zero]
      apply hbc.pointEquiv.injective
      rw [hbc.pointEquiv_apply, hbc.pointEquiv_apply, Functor.map_comp, Category.assoc,
        Functor.map_comp, Category.assoc, ← hbc.pointEquiv_apply, ← hbc.pointEquiv_apply,
        hbc.pointEquiv.apply_symm_apply, hbc.pointEquiv.apply_symm_apply]
      apply Over.OverMorphism.ext
      change (sqZeroReduction ℂ ℂ ≫ y) ≫ (rmShiftedTwoTorsionι Xsh).left =
        (sqZeroReduction ℂ ℂ ≫ y₀) ≫ (rmShiftedTwoTorsionι Xsh).left
      rw [h_red_y]
    have h2_unit : IsUnit ((2 : ℕ) : TrivSqZeroExt ℂ ℂ) := by
      simpa only [map_natCast] using (by norm_num : IsUnit ((2 : ℕ) : ℂ)).map
        (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))
    have hs_eq : s₁ = s₀ := sub_eq_zero.mp <|
      (h_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero
        (xshFiber_smoothOfRelativeDimension Xsh τ₁)
        (SemiCartesianMonoidalCategory.toUnit _) 2).1 h2_unit h2s
    have h_left_eq : y ≫ (rmShiftedTwoTorsionι Xsh).left = y₀ ≫ (rmShiftedTwoTorsionι Xsh).left := by
      have h := congrArg hbc.pointEquiv hs_eq
      rw [hbc.pointEquiv.apply_symm_apply, hbc.pointEquiv.apply_symm_apply] at h
      exact congrArg Over.Hom.left h
    have : Mono (rmShiftedTwoTorsionι Xsh) := mono_rmShiftedTwoTorsionι Xsh
    have : Mono (rmShiftedTwoTorsionι Xsh).left :=
      (Over.forget Xsh.U_sh.toScheme).map_mono (rmShiftedTwoTorsionι Xsh)
    have hy_eq : y = y₀ := (cancel_mono (rmShiftedTwoTorsionι Xsh).left).mp h_left_eq
    have hτ_eq : τ_φ = τ₁ := by
      calc τ_φ = y ≫ rmShiftedAct Xsh := hy_snd.symm
        _ = y₀ ≫ rmShiftedAct Xsh := by rw [hy_eq]
        _ = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ sqZeroReduction ℂ ℂ ≫ τ_φ := by
            simp [y₀, hy_snd, Category.assoc]
        _ = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ φ w₀ := by
            rw [show sqZeroReduction ℂ ℂ ≫ τ_φ = φ w₀ from hτ_jet.fst_comp]
    rw [hτ_eq] at hτ_jet
    exact h_imm.2 v hτ_jet
  · simpa [← Set.iUnion_singleton_eq_range, ← specializes_iff_mem_closure] using
      h_dense (φ₂ w (IsLocalRing.closedPoint ℂ))


end Lib.HilbertModularForms.Geometry.Engine
