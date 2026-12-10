module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherPull
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherPullFormula
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherTensor
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Local Analyticity & Monic Uniform Boundedness of `kConstRatioUnr` (`UnramifiedKoecherBound`)

Proves `exists_local_unramified_rel_and_bound`: around every `z₀ ∈ halfSpaceSet F`, on `{H_bir ≠ 0}`
`kConstRatioUnr` agrees with `ofSection a_unr * θ_fn^(2N) / det_fn^N`, which is locally bounded
near every `z₀` (via `cauchy_monic_root_norm_le`) and analytic at `z₀` whenever `B.H_bir z₀ ≠ 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section LocalAffineBound

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma norm_le_add_one_of_mem_ball {a b : ℂ} (h : a ∈ Metric.ball b 1) : ‖a‖ ≤ ‖b‖ + 1 := by
  have h1 : ‖a - b‖ ≤ 1 := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using h)
  calc ‖a‖ = ‖(a - b) + b‖ := by ring_nf
    _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
    _ ≤ ‖b‖ + 1 := by linarith

private noncomputable def unrTensorEvalHom
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (W : (U.G.X c).U_ab.toScheme.Opens) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) {z : InfinitePlace F → ℂ}
    (q_W : Spec (.of ℂ) ⟶ W.toScheme)
    (hqW : q_W ≫ W.ι = (U.G.X c).ηU (fun w ↦ UpperHalfPlane.ofComplex (z w))) :
    letI : Algebra U.G.OGlob Γ(W.toScheme, ⊤) :=
      ((unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom).toAlgebra
    Γ(W.toScheme, ⊤) ⊗[U.G.OGlob] OUnrAlg U →+* ℂ :=
  letI : Algebra U.G.OGlob Γ(W.toScheme, ⊤) :=
    ((unrWBaseHom U c W).appTop.hom.comp (Scheme.ΓSpecIso (.of U.G.OGlob)).inv.hom).toAlgebra
  letI : Algebra U.G.OGlob ℂ := U.G.ιO.toAlgebra
  (Algebra.TensorProduct.lift (unrEvalPtW U c W q_W hqW) (unrEvalPtAlg U φO hφO)
    (fun _ _ ↦ mul_comm _ _)).toRingHom

private lemma exists_local_unramified_rel_and_bound_aux
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F)
    (N : ℕ) (hN0 : N ≠ 0)
    (e_unr :
      TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj
          (rmHodgeLine (U.G.X c))) N ≅
        TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj
          (rmThetaNullLine (U.G.X c))) (2 * N))
    (kAt : ∀ (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) (τ : HilbertHalfSpace F),
      q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ → ℂ)
    (hkAt_spec : ∀ (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) (τ : HilbertHalfSpace F)
      (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ),
      let X := U.G.X c
      let iso_unr := unramifiedPullPowIso U c (rmHodgeLine X) N q_unr hq_ab ≪≫
        (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
        (unramifiedPullPowIso U c (rmThetaNullLine X) (2 * N) q_unr hq_ab).symm
      letI : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
          (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
        Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
      iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
          (by have := U.G.hr3 c; omega) (U.G.i c) X τ N) =
        kAt q_unr τ hq_ab • thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
          (rmThetaNull_isHomogeneousCoords X τ) (2 * N))
    (kBir : ∀ (τ : HilbertHalfSpace F), B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0 → ℂ)
    (hkBir_eq : ∀ (τ : HilbertHalfSpace F) (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0),
      kBir τ hτ = kAt (liftComplexPtBir U c B φO hφO τ hτ) τ
        (liftComplexPtBir_comp_uab U c B φO hφO τ hτ)) :
    let hτ (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    ∃ r M : ℝ, 0 < r ∧ Metric.ball z₀ r ⊆ halfSpaceSet F ∧
      (B.H_bir z₀ ≠ 0 →
        AnalyticAt ℂ (fun z ↦ if h : B.H_bir z ≠ 0 ∧ z ∈ halfSpaceSet F then
          kBir (hτ z)
            (by simpa only [hτ, UpperHalfPlane.ofComplex_apply_of_im_pos (h.2 _)] using h.1)
          else 0) z₀) ∧
      ∀ z ∈ Metric.ball z₀ r,
        ∀ (hτz : B.H_bir (fun w ↦ (hτ z w : ℂ)) ≠ 0),
          ‖kBir (hτ z) hτz‖ ≤ M := by
  let X := U.G.X c
  let L_H := rmHodgeLine X; let L_θ := rmThetaNullLine X
  let p_unr := unramifiedToUab U c
  let L_H_unr := (InvertibleSheaf.pullback p_unr).obj L_H
  let L_θ_unr := (InvertibleSheaf.pullback p_unr).obj L_θ
  let hτ (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  obtain ⟨V', σ_S, det_fn, hx₀_nv, hdet_an, hdet_ne, hev_all⟩ :=
    exists_rmHodge_localDet_analyticAt X hz₀
  obtain ⟨s₀, hs₀⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t c) (U.G.he c) odd_one
    (U.G.hr c) (hτ z₀) (by have := U.G.hr3 c; omega) 0
  let θ_glob := thetaNullCoordSection (rmThetaNullProj X) s₀
  let W₀ : X.U_ab.toScheme.Opens :=
    L_H.obj.nonvanishingLocus σ_S ⊓ L_θ.obj.nonvanishingLocus θ_glob
  have hx₀W₀ : X.ηU (hτ z₀) (closedPoint ℂ) ∈ W₀ := by
    refine ⟨hx₀_nv, ?_⟩
    rw [nonvanishingLocus_thetaNullCoordSection]
    exact ((rmThetaNull_isHomogeneousCoords X (hτ z₀) s₀).1.mpr hs₀.isUnit) (Set.mem_univ _)
  let W₁ : X.U_ab.toScheme.Opens := if B.H_bir z₀ = 0 then W₀ else W₀ ⊓ B.W_ab
  have hx₀W₁ : X.ηU (hτ z₀) (closedPoint ℂ) ∈ W₁ := by
    dsimp only [W₁]; split_ifs with h0
    · exact hx₀W₀
    · refine ⟨hx₀W₀, B.hH_lands (hτ z₀) ?_ (Set.mem_univ _)⟩
      simpa only [hτ, UpperHalfPlane.ofComplex_apply_of_im_pos (hz₀ _)] using h0
  obtain ⟨_, ⟨W', hW_aff, rfl⟩, hx₀W, hW_sub⟩ :=
    X.U_ab.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hx₀W₁ W₁.isOpen
  let W : X.U_ab.toScheme.Opens := W'
  have hW_le₁ : W ≤ W₁ := hW_sub
  have hW_le : W ≤ W₀ := by
    dsimp only [W₁] at hW_le₁; split_ifs at hW_le₁
    exacts [hW_le₁, le_trans hW_le₁ inf_le_left]
  have hW_H : W ≤ L_H.obj.nonvanishingLocus σ_S := hW_le.trans inf_le_left
  have hW_θ : W ≤ L_θ.obj.nonvanishingLocus θ_glob := hW_le.trans inf_le_right
  have hW_bir_fun : B.H_bir z₀ ≠ 0 → W ≤ B.W_ab := fun hne ↦ by
    dsimp only [W₁] at hW_le₁; split_ifs at hW_le₁ with h0
    · exact absurd h0 hne
    · exact hW_le₁.trans inf_le_right
  let σ_W : Γ(L_H.obj, W) :=
    L_H.obj.presheaf.map (homOfLE (hW_H.trans (L_H.obj.nonvanishingLocus_le σ_S))).op σ_S
  let θ_W : Γ(L_θ.obj, W) :=
    L_θ.obj.presheaf.map (homOfLE (hW_θ.trans (L_θ.obj.nonvanishingLocus_le θ_glob))).op θ_glob
  let σ_unr : Γ(L_H_unr.obj, p_unr ⁻¹ᵁ W) :=
    p_unr.pullbackSectionsLE L_H.obj W (p_unr ⁻¹ᵁ W) le_rfl σ_W
  let θ_glob_unr : Γ(L_θ_unr.obj, ⊤) :=
    p_unr.pullbackSectionsLE L_θ.obj ⊤ ⊤ (by simp) θ_glob
  have hW_θ_unr : p_unr ⁻¹ᵁ W ≤ L_θ_unr.obj.nonvanishingLocus θ_glob_unr := by
    rw [show L_θ_unr.obj.nonvanishingLocus θ_glob_unr = ⊤ ⊓ p_unr ⁻¹ᵁ L_θ.obj.nonvanishingLocus θ_glob from
      p_unr.nonvanishingLocus_pullbackSectionsLE (by simp) θ_glob, top_inf_eq]
    exact p_unr.preimage_mono hW_θ
  let θ_unr : Γ(L_θ_unr.obj, p_unr ⁻¹ᵁ W) :=
    L_θ_unr.obj.presheaf.map (homOfLE (hW_θ_unr.trans (L_θ_unr.obj.nonvanishingLocus_le θ_glob_unr))).op
      θ_glob_unr
  have hθ_unr_eq : θ_unr = p_unr.pullbackSectionsLE L_θ.obj W (p_unr ⁻¹ᵁ W) le_rfl θ_W := by
    dsimp only [θ_unr, θ_glob_unr, θ_W]
    erw [Scheme.Hom.presheaf_map_pullbackSectionsLE, Scheme.Hom.pullbackSectionsLE_map]
    rfl
  obtain ⟨a_unr, ha_unr⟩ := exists_smul_sectionTensorPow L_θ_unr θ_glob_unr hW_θ_unr (2 * N)
    (e_unr.hom.hom.app (p_unr ⁻¹ᵁ W) (sectionTensorPow L_H_unr N σ_unr))
  obtain ⟨P_pol, hP_monic, hP_bir, hP_poly⟩ :=
    exists_tensorProd_monic_and_bir_of_unramified U c B W hW_aff φO hφO a_unr
  let φO_alg : OUnrAlg U →+* ℂ := φO.comp (oUnrAlgEquiv U).toRingHom
  have hφO_alg : φO_alg.comp (algebraMap U.G.OGlob (OUnrAlg U)) = U.G.ιO := by ext r; exact RingHom.congr_fun hφO r
  let hnear_W := (analyticAt_ofSection_Uab U c hz₀ hx₀W (0 : Γ(X.U_ab.toScheme, W))).1
  let θ_fn : (InfinitePlace F → ℂ) → ℂ := fun z ↦ rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) (hτ z) s₀ 0
  have hθ_an : AnalyticAt ℂ θ_fn z₀ := by
    refine (rmLevelThetaCoord_levelLift_scaled_analyticAt_tau (P.t c) (U.G.he c) one_ne_zero
      (U.G.r c * U.G.r c * 1) 0 s₀ hz₀).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [θ_fn, hτ]
    rw [rmLevelLift_zero, show rmGaussFactor (U.G.e c) (U.G.r c * U.G.r c * 1)
        (fun w ↦ UpperHalfPlane.ofComplex (z w)) 0 = 1 from by simp [rmGaussFactor], inv_one, one_mul]
  have h_ratio_formula : ∀ᶠ z in 𝓝 z₀, z ∈ halfSpaceSet F → det_fn z ≠ 0 →
      ∀ (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
        (hq_ab : q_unr ≫ p_unr = X.ηU (hτ z)),
        kAt q_unr (hτ z) hq_ab =
          ofSection a_unr (.of ℂ) q_unr * θ_fn z ^ (2 * N) / det_fn z ^ N := by
    filter_upwards [hnear_W] with z hzW hzhalf hdetz q_unr hq_ab
    have ha_unr' :
        e_unr.hom.hom.app (p_unr ⁻¹ᵁ W) (sectionTensorPow L_H_unr N σ_unr) =
          a_unr • sectionTensorPow L_θ_unr (2 * N)
            (p_unr.pullbackSectionsLE L_θ.obj W (p_unr ⁻¹ᵁ W) le_rfl θ_W) := by
      rw [← hθ_unr_eq]; exact ha_unr
    have h_ev1 :
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        let q := X.ηU τ
        letI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
        letI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) q
        letI : New.AddObj ((rmAbelianScheme X).baseChange q).toOver := liftAddObjRM X q
        have hVq_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ q ⁻¹ᵁ V' :=
          ((landsIn_iff_preimage_eq_top q V').mp fun _ hx ↦
            (rmHodgeLine X).obj.nonvanishingLocus_le σ_S (hW_H (hzW hx))).ge
        hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F)
          (rmCardInfinitePlace F) 1
          (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange q) (Module.finrank ℚ F))).inv.hom.app ⊤)
            ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
                (Module.finrank ℚ F) ℂ q).hom.app ⊤
              (q.pullbackSectionsLE (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X)
                (Module.finrank ℚ F)).obj V' ⊤ hVq_le σ_S))) = det_fn z :=
      hev_all hzhalf fun _ hx ↦ hW_H (hzW hx)
    have h_sp := hkAt_spec q_unr (hτ z) hq_ab
    exact kConstRatio_local_formula_aux U c N e_unr V' σ_S s₀ W hW_H hW_θ a_unr ha_unr' hzW
      hdetz (by convert h_ev1 using 2) q_unr hq_ab (kAt q_unr (hτ z) hq_ab) (by convert h_sp using 2)
  have h_an_fn : B.H_bir z₀ ≠ 0 → AnalyticAt ℂ (fun z ↦ if h : B.H_bir z ≠ 0 ∧ z ∈ halfSpaceSet F then
      kBir (hτ z) (by simpa only [hτ, UpperHalfPlane.ofComplex_apply_of_im_pos (h.2 _)] using h.1) else 0) z₀ := fun hH₀ ↦ by
    obtain ⟨c_u, hc_u⟩ := hP_bir (hW_bir_fun hH₀)
    obtain ⟨eval_u, heval_u_an, heval_u_ev⟩ := analyticAt_tensorProd_ofSection U c W φO_alg hφO_alg hz₀ hx₀W c_u
    exact ((heval_u_an.mul (hθ_an.pow (2 * N))).div (hdet_an.pow N) (pow_ne_zero N hdet_ne)).congr (by
      filter_upwards [h_ratio_formula, hnear_W, heval_u_ev,
        hdet_an.continuousAt.eventually_ne hdet_ne,
        (B.hH_an z₀ hz₀).continuousAt.eventually_ne hH₀,
        isOpen_halfSpaceSet.mem_nhds hz₀] with z hrat hzW hevu hdetz hHz hzhalf
      change eval_u z * θ_fn z ^ (2 * N) / det_fn z ^ N = _
      split_ifs with hnot
      · obtain ⟨q_W, hqW⟩ := hzW.exists_lift
        have hHz' : B.H_bir (fun w ↦ (hτ z w : ℂ)) ≠ 0 := by
          simpa only [hτ, UpperHalfPlane.ofComplex_apply_of_im_pos (hzhalf _)] using hHz
        have h_spec := hc_u (hτ z) q_W hqW (liftComplexPtBir U c B φO hφO (hτ z) hHz')
          (liftComplexPtBir_comp_uab U c B φO hφO (hτ z) hHz')
          (liftComplexPtBir_comp_base U c B φO hφO (hτ z) hHz')
        have h_rat := hrat hzhalf hdetz (liftComplexPtBir U c B φO hφO (hτ z) hHz')
          (liftComplexPtBir_comp_uab U c B φO hφO (hτ z) hHz')
        have h_ev : unrTensorEvalHom U c W φO hφO q_W hqW c_u = eval_u z := hevu q_W hqW
        rw [hkBir_eq (hτ z) hHz', h_rat, h_spec]
        change eval_u z * θ_fn z ^ (2 * N) / det_fn z ^ N =
          unrTensorEvalHom U c W φO hφO q_W hqW c_u * θ_fn z ^ (2 * N) / det_fn z ^ N
        rw [h_ev]
      · exact absurd ⟨hHz, hzhalf⟩ hnot)
  have hcoeff_an : ∀ k : Fin P_pol.natDegree, ∃ eval_k : (InfinitePlace F → ℂ) → ℂ,
      AnalyticAt ℂ eval_k z₀ ∧
        ∀ᶠ z in 𝓝 z₀, ∀ (q_W : Spec (.of ℂ) ⟶ W.toScheme)
          (hqW : q_W ≫ W.ι = X.ηU (hτ z)),
          unrTensorEvalHom U c W φO hφO q_W hqW (P_pol.coeff k.1) = eval_k z := fun k ↦ by
    obtain ⟨eval_k, hev_an, hev_eq⟩ :=
      analyticAt_tensorProd_ofSection U c W φO_alg hφO_alg hz₀ hx₀W (P_pol.coeff k.1)
    exact ⟨eval_k, hev_an, hev_eq⟩
  choose eval_k heval_k_an heval_k_ev using hcoeff_an
  have hcoeff_bd : ∀ k : Fin P_pol.natDegree, ∀ᶠ z in 𝓝 z₀, ‖eval_k k z‖ ≤ ‖eval_k k z₀‖ + 1 :=
    fun k ↦ (heval_k_an k).continuousAt.eventually (Metric.ball_mem_nhds (eval_k k z₀) zero_lt_one)
      |>.mono fun _ hz ↦ norm_le_add_one_of_mem_ball hz
  have hθ_bd : ∀ᶠ z in 𝓝 z₀, ‖θ_fn z ^ (2 * N)‖ ≤ ‖θ_fn z₀ ^ (2 * N)‖ + 1 :=
    (hθ_an.pow (2 * N)).continuousAt.eventually
      (Metric.ball_mem_nhds (θ_fn z₀ ^ (2 * N)) zero_lt_one) |>.mono fun _ hz ↦
        norm_le_add_one_of_mem_ball hz
  have hdet_pos : 0 < ‖det_fn z₀ ^ N‖ := norm_pos_iff.mpr (pow_ne_zero N hdet_ne)
  have hdet_lb : ∀ᶠ z in 𝓝 z₀, ‖det_fn z₀ ^ N‖ / 2 ≤ ‖det_fn z ^ N‖ :=
    (hdet_an.pow N).continuousAt.eventually
      (Metric.ball_mem_nhds (det_fn z₀ ^ N) (half_pos hdet_pos)) |>.mono fun z hz ↦ by
        have hsub : ‖det_fn z₀ ^ N - det_fn z ^ N‖ < ‖det_fn z₀ ^ N‖ / 2 := by
          simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hz
        linarith [norm_sub_norm_le (det_fn z₀ ^ N) (det_fn z ^ N)]
  have hev_all_nb : ∀ᶠ z in 𝓝 z₀,
      z ∈ halfSpaceSet F ∧ New.LandsIn (X.ηU (hτ z)) W ∧
      (z ∈ halfSpaceSet F → det_fn z ≠ 0 → ∀ (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
        (hq_ab : q_unr ≫ p_unr = X.ηU (hτ z)),
        kAt q_unr (hτ z) hq_ab =
          ofSection a_unr (.of ℂ) q_unr * θ_fn z ^ (2 * N) / det_fn z ^ N) ∧
      ‖θ_fn z ^ (2 * N)‖ ≤ ‖θ_fn z₀ ^ (2 * N)‖ + 1 ∧
      ‖det_fn z₀ ^ N‖ / 2 ≤ ‖det_fn z ^ N‖ ∧
      ∀ k : Fin P_pol.natDegree,
        (∀ (q_W : Spec (.of ℂ) ⟶ W.toScheme) (hqW : q_W ≫ W.ι = X.ηU (hτ z)),
          unrTensorEvalHom U c W φO hφO q_W hqW (P_pol.coeff k.1) = eval_k k z) ∧
        ‖eval_k k z‖ ≤ ‖eval_k k z₀‖ + 1 :=
    Filter.Eventually.and (isOpen_halfSpaceSet.mem_nhds hz₀) <| hnear_W.and <| h_ratio_formula.and <|
      hθ_bd.and <| hdet_lb.and <| Filter.eventually_all.mpr fun k ↦
        (heval_k_ev k).and (hcoeff_bd k)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev_all_nb
  let M_a : ℝ := 1 + ∑ k : Fin P_pol.natDegree, (‖eval_k k z₀‖ + 1)
  let M : ℝ := M_a * (‖θ_fn z₀ ^ (2 * N)‖ + 1) / (‖det_fn z₀ ^ N‖ / 2)
  refine ⟨r, M, hr_pos, fun z hz ↦ (hr_sub hz).1, h_an_fn, fun z hz hHz ↦ ?_⟩
  obtain ⟨hzhalf, hzW, hrat, hθz, hdetz_lb, hkz⟩ := hr_sub hz
  have hdetz : det_fn z ≠ 0 := fun h0 ↦ by
    have h0' : ‖det_fn z ^ N‖ = 0 := by simp [h0, hN0]
    linarith [hdet_pos]
  obtain ⟨q_W, hqW⟩ := hzW.exists_lift
  let q_unr := liftComplexPtBir U c B φO hφO (hτ z) hHz
  let liftHom := unrTensorEvalHom U c W φO hφO q_W hqW
  let Q := P_pol.map liftHom
  have hQ_monic : Q.Monic := hP_monic.map liftHom
  have hQ_eval : Q.eval (ofSection a_unr (.of ℂ) q_unr) = 0 :=
    hP_poly (hτ z) q_W hqW q_unr (liftComplexPtBir_comp_uab U c B φO hφO (hτ z) hHz)
      (liftComplexPtBir_comp_base U c B φO hφO (hτ z) hHz)
  have ha_bd : ‖ofSection a_unr (.of ℂ) q_unr‖ ≤ M_a := by
    refine (cauchy_monic_root_norm_le Q hQ_monic _ hQ_eval).trans ?_
    rw [hP_monic.natDegree_map liftHom, ← Fin.sum_univ_eq_sum_range (fun k ↦ ‖Q.coeff k‖)]
    dsimp only [M_a, Q]; gcongr with k _
    rw [Polynomial.coeff_map]
    change ‖liftHom (P_pol.coeff k.1)‖ ≤ ‖eval_k k z₀‖ + 1
    rw [(hkz k).1 q_W hqW]; exact (hkz k).2
  have hMa_nn : 0 ≤ M_a := add_nonneg zero_le_one
    (Finset.sum_nonneg fun k _ ↦ add_nonneg (norm_nonneg _) zero_le_one)
  have hθ_nn : 0 ≤ ‖θ_fn z₀ ^ (2 * N)‖ + 1 := add_nonneg (norm_nonneg _) zero_le_one
  have hdet_pos2 : 0 < ‖det_fn z₀ ^ N‖ / 2 := half_pos hdet_pos
  rw [hkBir_eq (hτ z) hHz, hrat hzhalf hdetz q_unr (liftComplexPtBir_comp_uab U c B φO hφO (hτ z) hHz),
    norm_div, norm_mul]
  exact div_le_div₀ (mul_nonneg hMa_nn hθ_nn)
    (mul_le_mul ha_bd hθz (norm_nonneg _) hMa_nn) hdet_pos2 hdetz_lb

lemma exists_local_unramified_rel_and_bound (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    let hτ (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    ∃ r M : ℝ, 0 < r ∧ Metric.ball z₀ r ⊆ halfSpaceSet F ∧
      (B.H_bir z₀ ≠ 0 →
        AnalyticAt ℂ (fun z ↦ if h : B.H_bir z ≠ 0 ∧ z ∈ halfSpaceSet F then
          kConstRatioUnr hg U c B φO hφO (hτ z)
            (by simpa only [hτ, UpperHalfPlane.ofComplex_apply_of_im_pos (h.2 _)] using h.1)
          else 0) z₀) ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ (hτz : B.H_bir (fun w ↦ (hτ z w : ℂ)) ≠ 0),
        ‖kConstRatioUnr hg U c B φO hφO (hτ z) hτz‖ ≤ M :=
  exists_local_unramified_rel_and_bound_aux U c B φO hφO hz₀
    (unramifiedHodgeThetaExp hg U c) (unramifiedHodgeThetaExp_pos hg U c).ne'
    (unramifiedPullbackHodgeThetaIso hg U c)
    (kConstRatioUnrAt hg U c) (kConstRatioUnrAt_spec hg U c)
    (kConstRatioUnr hg U c B φO hφO) (fun _ _ ↦ rfl)

end LocalAffineBound

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
