module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.QSeriesEval
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitTwistedQExpDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspChartLanding
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.QExpAnalyticMatch
import Mathlib.Tactic.Choose
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal-Compactification Cusp-Tube `q`-Series

Proves `exists_minCompactAug_section_qSeries_on_tube`: for every even-cusp factor `k` and every
regular section `f ∈ Γ(U.G.Y c_k, rmMinCompactAugToNull ⁻¹ᵁ D₊(Sum.inl 0))`, evaluating `f` along
`q_Y τ = yOrbAbelianComplexPt (g • τ) ≫ orbToAug o k` yields a convergent `q`-series
`Q ∈ FormalQSeries F cp.M_big ℂ` on a cusp tube `{Im τ > Y₀}` matching
`td.qExpO (kAugToTwistedField k (ψ_Y_to_C_aug (germ f)))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Opposite Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.LineBundle
open scoped Asymptotics nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section MinCompactTube

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Cusp-tube convergent `q`-series for any section `f ∈ Γ(U.G.Y c_k, ν ⁻¹ᵁ D₊(Sum.inl 0))` along
an even-cusp factor `k`. -/
theorem exists_minCompactAug_section_qSeries_on_tube (hg : 2 ≤ Module.finrank ℚ F)
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (k : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hev : IsEvenCuspMat P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) k.2)
      (orbitElem U.G 𝔫 (orbitBaseClass 𝔫 o) k.1 k.2 * g)) :
    let c₀ := orbitBaseClass 𝔫 o
    let c_k := orbitClass 𝔫 c₀ k.2
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c_k) := isIntegral_Y_glob U.G c_k
    letI : AlgebraicGeometry.IsIntegral (U.G.C_aug c_k).scheme.left := isIntegral_C_aug_glob U.G c_k
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    let V₀ := (rmAugC0Bundle (U.G.C0_aug c_k)).opens (Sum.inl 0)
    let W_Y := rmMinCompactAugToNull (U.G.X c_k) (U.G.C_aug c_k) ⁻¹ᵁ V₀
    let U_Y := augMinCompactOpen (U.G.X c_k) (U.G.C_aug c_k)
    ∀ f : Γ(U.G.Y c_k, W_Y),
      ∃ (_hWY : Nonempty W_Y) (Q : FormalQSeries F cp.M_big ℂ) (Y₀ : ℝ), 0 ≤ Y₀ ∧
        mapFracFormalQSeriesRing cp.M_big U.G.hιO
            (td.qExpO (kAugToTwistedField U.G 𝔫 c₀ k
              ((ψ_Y_to_C_aug U.G c_k).hom (((U.G.Y c_k).germToFunctionField W_Y).hom f)))) =
          algebraMap (FormalQSeries F cp.M_big ℂ) _ Q ∧
        ∀ τ : HilbertHalfSpace F, (∀ w, Y₀ < (τ w).im) →
          LandsIn ((yOrbAbelianComplexPt U.G 𝔫 c₀ (g • τ) ≫ orbToAug U.G 𝔫 o k) ≫ U_Y.ι) W_Y ∧
          QSeriesEvalP3 Q τ
            (ofSection f (.of ℂ)
              ((yOrbAbelianComplexPt U.G 𝔫 c₀ (g • τ) ≫ orbToAug U.G 𝔫 o k) ≫ U_Y.ι)) := by
  classical
  intro c₀ c_k
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c_k) := isIntegral_Y_glob U.G c_k
  let : AlgebraicGeometry.IsIntegral (U.G.C_aug c_k).scheme.left := isIntegral_C_aug_glob U.G c_k
  let : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  intro V₀ W_Y U_Y f
  let X := U.G.X c_k; let C_aug := U.G.C_aug c_k; let C0 := U.G.C0_aug c_k
  let ν := rmMinCompactAugToNull X C_aug
  let p_ab := finiteToAbelianOfRmMinCompactAug X C_aug (U.G.hA3 c_k)
  let γ := orbitElem U.G 𝔫 c₀ k.1 k.2 * g
  have hγ_pos : γ ∈ GL2Plus F := hev.1
  let q_Y (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ U_Y.toScheme :=
    yOrbAbelianComplexPt U.G 𝔫 c₀ (g • τ) ≫ orbToAug U.G 𝔫 o k
  have hq_pab (τ : HilbertHalfSpace F) : q_Y τ ≫ p_ab = X.ηU (γ • τ) :=
    orbAugPt_comp_pab U.G 𝔫 o k g τ
  have hq_null (τ : HilbertHalfSpace F) : q_Y τ ≫ U_Y.ι ≫ ν = (C0.point (γ • τ)).left := by
    rw [← finiteToAbelianOfRmMinCompactAug_comp X C_aug (U.G.hA3 c_k), ← Category.assoc, hq_pab]
    exact rmAugNullMapToC0_comp_ηU_eq U.G c_k (γ • τ)
  obtain ⟨-, Y₀, hY₀, hV₀_l, -, -⟩ :=
    augNull_section_tendsto_of_evenCusp hg U.G c_k hev (0 : Γ(C0.scheme.left, V₀))
  have hWY_l (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₀ < (τ w).im) : LandsIn (q_Y τ ≫ U_Y.ι) W_Y :=
    fun pt _ ↦ by
      show ν ((q_Y τ ≫ U_Y.ι) pt) ∈ V₀
      rw [← Scheme.Hom.comp_apply, Category.assoc, hq_null τ]; exact hV₀_l τ hτ trivial
  let toH (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let Ffn (τ : HilbertHalfSpace F) : ℂ := ofSection f (.of ℂ) (q_Y τ ≫ U_Y.ι)
  -- 1. Holomorphicity on `cuspTubeSet F Y₀`.
  have hdiff : DifferentiableOn ℂ (fun z ↦ Ffn (toH z)) (cuspTubeSet F Y₀) := by
    let mob_g (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ := ((g • toH z) w : ℂ)
    let π_Y := orbToAug U.G 𝔫 o k ≫ U_Y.ι
    let f_orb := π_Y.appLE W_Y (π_Y ⁻¹ᵁ W_Y) le_rfl f
    intro z hz
    have hz_half : z ∈ halfSpaceSet F := cuspTubeSet_subset_halfSpaceSet hY₀ hz
    have hmob_an : AnalyticAt ℂ mob_g z := analyticAt_gl2Plus_mobius hg_gl2 hz_half
    have hmob_half : mob_g z ∈ halfSpaceSet F := fun w ↦ ((g • toH z) w).im_pos
    have hof_mob (x : InfinitePlace F → ℂ) : toH (mob_g x) = g • toH x :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((g • toH x) w).im_pos
    have hτz : ∀ w, Y₀ < (toH z w).im := fun w ↦ by
      change Y₀ < (UpperHalfPlane.ofComplex (z w) : ℂ).im
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz_half w)]; exact hz w
    have hLz : LandsIn (yOrbAbelianComplexPt U.G 𝔫 c₀ (toH (mob_g z))) (π_Y ⁻¹ᵁ W_Y) := by
      rw [hof_mob z]
      exact landsIn_preimage.mpr (by simpa only [π_Y, ← Category.assoc] using hWY_l _ hτz)
    have hhol := holomorphicAt_yOrbAbelianComplexPt U.G 𝔫 c₀ hmob_half (isRegularOn_ofSection f_orb) hLz
    refine ((hhol.2.comp hmob_an).congr ?_).differentiableAt.differentiableWithinAt
    filter_upwards [hmob_an.continuousAt.eventually hhol.1] with x hx
    dsimp only [Function.comp_apply, Ffn, q_Y]
    rw [ofSection_appLE (x := yOrbAbelianComplexPt U.G 𝔫 c₀ (toH (mob_g x))) π_Y le_rfl f hx,
      hof_mob x, ← Category.assoc]
  -- 2. Boundedness along `atImInfty` via finiteness of `ν` + Cauchy root bound.
  have hbdd : Ffn =O[atImInfty] fun _ ↦ (1 : ℂ) := by
    have : IsFinite ν := (isFinite_and_isProper_rmMinCompactAug X C_aug (U.G.hA3 c_k)).1
    have hV₀_aff : IsAffineOpen V₀ :=
      ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)).1
    obtain ⟨P_f, hPf_mon, hPf_ev⟩ := IsIntegralHom.isIntegral_app ν V₀ hV₀_aff f
    choose L_c _ _ _ _ hlim_c using
      fun i ↦ augNull_section_tendsto_of_evenCusp hg U.G c_k hev (P_f.coeff i)
    have hev_coeffs : ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        ∀ i ∈ Finset.range P_f.natDegree,
          ‖ofSection (P_f.coeff i) (.of ℂ) (C0.point (γ • τ)).left‖ ≤ ‖L_c i‖ + 1 :=
      (Filter.eventually_all_finset (Finset.range P_f.natDegree)).mpr fun i _ ↦
        (Metric.tendsto_nhds.mp (hlim_c i) 1 zero_lt_one).mono fun τ hτ ↦ by
          rw [dist_eq_norm] at hτ
          calc ‖ofSection (P_f.coeff i) (.of ℂ) (C0.point (γ • τ)).left‖
              = ‖(ofSection (P_f.coeff i) (.of ℂ) (C0.point (γ • τ)).left - L_c i) + L_c i‖ := by
                ring_nf
            _ ≤ ‖_‖ + ‖L_c i‖ := norm_add_le _ _
            _ ≤ ‖L_c i‖ + 1 := by linarith
    refine Asymptotics.IsBigO.of_bound (1 + ∑ i ∈ Finset.range P_f.natDegree, (‖L_c i‖ + 1)) ?_
    filter_upwards [eventually_atImInfty_of_tube hWY_l, eventually_atImInfty_of_tube hV₀_l, hev_coeffs]
      with τ hτW hτV hτc
    rw [norm_one, mul_one]
    let evY : Γ(U.G.Y c_k, W_Y) →+* ℂ := evalAtComplexPoint (q_Y τ ≫ U_Y.ι) hτW
    let ev0 : Γ(C0.scheme.left, V₀) →+* ℂ := evalAtComplexPoint (C0.point (γ • τ)).left hτV
    have hcomp_ev : evY.comp (ν.app V₀).hom = ev0 := RingHom.ext fun b ↦ by
      have happ : (ν.app V₀).hom b = (ν.appLE V₀ W_Y le_rfl).hom b := by
        change _ = (ν.app V₀ ≫ (U.G.Y c_k).presheaf.map (𝟙 _)) b
        rw [CategoryTheory.Functor.map_id, Category.comp_id]
      change ofSection ((ν.app V₀).hom b) (.of ℂ) (q_Y τ ≫ U_Y.ι) =
        ofSection b (.of ℂ) (C0.point (γ • τ)).left
      rw [happ, ofSection_appLE (x := q_Y τ ≫ U_Y.ι) ν le_rfl b hτW, Category.assoc, hq_null τ]
    have hroot : (P_f.map ev0).eval (Ffn τ) = 0 := by
      rw [Polynomial.eval_map, ← hcomp_ev]
      change Polynomial.eval₂ (evY.comp (ν.app V₀).hom) (evY f) P_f = 0
      rw [← Polynomial.hom_eval₂, hPf_ev, map_zero]
    have hcb := cauchy_monic_root_norm_le (P_f.map ev0) (hPf_mon.map ev0) (Ffn τ) hroot
    rw [hPf_mon.natDegree_map ev0] at hcb
    refine hcb.trans (add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_))
    rw [Polynomial.coeff_map]; exact hτc i hi
  -- 3. Birational descent + cleared-denominator match on `cuspTubeSet F Y₀`.
  let B := (exists_birational_open_finiteToAbelian U c_k).some
  let mob_γ (z : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ := ((γ • toH z) w : ℂ)
  have hB_diff : DifferentiableOn ℂ (fun z ↦ B.H_bir (mob_γ z)) (halfSpaceSet F) := fun z hz ↦
    ((B.hH_an (mob_γ z) (fun w ↦ ((γ • toH z) w).im_pos)).comp
      (analyticAt_gl2Plus_mobius hγ_pos hz)).differentiableAt.differentiableWithinAt
  let τB : HilbertHalfSpace F := γ⁻¹ • X.τ₀
  have hB_zB : B.H_bir (mob_γ (fun w ↦ (τB w : ℂ))) ≠ 0 := by
    have hof : toH (fun w ↦ (τB w : ℂ)) = τB :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τB w).im_pos
    have hγτB : γ • τB = X.τ₀ := by dsimp only [τB]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
    simpa only [mob_γ, hof, hγτB] using B.hH_τ₀
  obtain ⟨τ_w, hτ_zw, hB_zw⟩ :=
    exists_pt_in_tube_of_differentiableOn_ne_zero hY₀ hB_diff (fun w ↦ (τB w).im_pos) hB_zB
  have hB_zw' : B.H_bir (fun w ↦ ((γ • τ_w) w : ℂ)) ≠ 0 := by
    have hof : toH (fun w ↦ (τ_w w : ℂ)) = τ_w :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ_w w).im_pos
    simpa only [mob_γ, hof] using hB_zw
  have hWY_ne : Nonempty W_Y := ⟨⟨_, hWY_l τ_w hτ_zw (Set.mem_univ (closedPoint ℂ))⟩⟩
  obtain ⟨W_U, hWU_ne, x, hxf, hx_ev⟩ := descend_minCompact_section_to_C_aug U c_k B
    ⟨γ • τ_w, hB_zw', hV₀_l τ_w hτ_zw⟩ hWY_ne f
  let : Nonempty W_U := hWU_ne
  obtain ⟨N, D, fN, fD, hD_ne, hN_c, hD_c, hq_eq, hev_pt⟩ :=
    exists_cleared_denom_qExp_of_augLevel td k
      ((ψ_Y_to_C_aug U.G c_k).hom (((U.G.Y c_k).germToFunctionField W_Y).hom f))
  obtain ⟨H, z₀, hz₀, hHz₀, hH_an, hH_iff⟩ := exists_hol_detector_W_K1 td.qd.ch hg_gl2
  let G (z : InfinitePlace F → ℂ) : ℂ := fD (toH z) * Ffn (toH z) - fN (toH z)
  have hG_diff : DifferentiableOn ℂ G (cuspTubeSet F Y₀) :=
    (((differentiableOn_of_isConvergentQSeries hD_c).mono (cuspTubeSet_subset_halfSpaceSet hY₀)).mul
      hdiff).sub
      ((differentiableOn_of_isConvergentQSeries hN_c).mono (cuspTubeSet_subset_halfSpaceSet hY₀))
  have hBG_zero : Set.EqOn (fun z ↦ B.H_bir (mob_γ z) * G z) 0 (cuspTubeSet F Y₀) :=
    eqOn_tube_of_ne_zero_differentiableOn hY₀ hH_an.differentiableOn hz₀ hHz₀
      ((hB_diff.mono (cuspTubeSet_subset_halfSpaceSet hY₀)).mul hG_diff) fun z hz hHz ↦ by
        by_cases hBz : B.H_bir (mob_γ z) = 0
        · simp [hBz]
        · have hcoe : (fun w ↦ (toH z w : ℂ)) = z :=
            funext fun w ↦ congrArg UpperHalfPlane.coe
              (UpperHalfPlane.ofComplex_apply_of_im_pos (hY₀.trans_lt (hz w)))
          have hτz : ∀ w, Y₀ < (toH z w).im := fun w ↦ by
            change Y₀ < (toH z w : ℂ).im; rw [congrFun hcoe w]; exact hz w
          have hK1 := (hH_iff (toH z)).mp (by rwa [hcoe])
          obtain ⟨hWU_l, hsec⟩ := hx_ev (γ • toH z) (q_Y (toH z)) (hq_pab (toH z)) hBz (hV₀_l _ hτz)
          have hpt := hev_pt W_U x hxf (toH z) hK1 hWU_l
          rw [show G z = 0 from sub_eq_zero.mpr (by dsimp only [Ffn]; rwa [← hsec]), mul_zero]
  have hG_zero : Set.EqOn G 0 (cuspTubeSet F Y₀) :=
    eqOn_tube_of_ne_zero_differentiableOn hY₀ hB_diff (fun w ↦ (τB w).im_pos) hB_zB hG_diff
      fun z hz hBz ↦ (mul_eq_zero.mp (hBG_zero hz)).resolve_left hBz
  have heq_tube (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₀ < (τ w).im) : fD τ * Ffn τ = fN τ := by
    have h0 := hG_zero hτ
    have hof : toH (fun w ↦ (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    exact sub_eq_zero.mp (by simpa only [G, hof, Pi.zero_apply] using h0)
  obtain ⟨Q, hDQ, hQ_ev⟩ :=
    exists_qSeries_of_cleared_denom_on_tube hY₀ hD_ne hD_c hN_c hdiff hbdd heq_tube
  refine ⟨hWY_ne, Q, Y₀, hY₀, ?_, fun τ hτ ↦ ⟨hWY_l τ hτ, hQ_ev τ hτ⟩⟩
  rw [hq_eq, ← hDQ, map_mul, mul_div_cancel_left₀ _
    ((map_ne_zero_iff _ (IsFractionRing.injective (FormalQSeries F cp.M_big ℂ) _)).mpr hD_ne)]

end MinCompactTube

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
