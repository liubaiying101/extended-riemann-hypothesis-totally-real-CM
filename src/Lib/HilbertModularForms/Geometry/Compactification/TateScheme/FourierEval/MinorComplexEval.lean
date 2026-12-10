module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.MinorSeries.CotangentMinor
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeEval
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgePullback
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeSpan
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma

/-!
# `ℂ`-Evaluation of Projective-Chart Minors (`MinorComplexEval`)

Evaluates `ctx.localMinor m` at `X.ηU τ` via `hodgeLinePowComplexEval` as
`rmCoordSign F * det(∂_{z_i} (θ_{m_k}/θ_{m₀})|_0)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

private lemma hodgeLinePullbackModIso_eq_pullback_chart_ℂ_p3 {S : Scheme.{0}}
    (A : AbelianScheme S) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] {R : Type} [CommRing R]
    (p₁ : Spec (.of R) ⟶ S) (p₂ : Spec (.of ℂ) ⟶ S) (φ : Spec (.of ℂ) ⟶ Spec (.of R))
    (hφ : φ ≫ p₁ = p₂) [New.AddObj (A.baseChange p₂).toOver]
    (U : (A.baseChange p₁).toScheme.Opens) (f : Fin g → Γ((A.baseChange p₁).toScheme, U))
    (hV : New.LandsIn φ ((A.baseChange p₁).zeroSection ⁻¹ᵁ U)) :
    have := smooth_baseChange A g p₁
    have := smooth_baseChange A g p₂
    have hB_top : (A.baseChange p₂).zeroSection ⁻¹ᵁ (baseChangeLift A p₁ p₂ φ hφ ⁻¹ᵁ U) = ⊤ :=
      (landsIn_iff_preimage_eq_top (A.baseChange p₂).zeroSection
        (baseChangeLift A p₁ p₂ φ hφ ⁻¹ᵁ U)).mp
        (by rwa [New.landsIn_preimage, zeroSection_baseChangeLift, ← New.landsIn_preimage])
    (hodgeLinePullbackModIso A g p₁ p₂ φ hφ).hom.app ⊤
        (φ.pullbackSectionsLE (hodgeLine R (A.baseChange p₁) g).obj
          ((A.baseChange p₁).zeroSection ⁻¹ᵁ U) ⊤
          ((landsIn_iff_preimage_eq_top φ ((A.baseChange p₁).zeroSection ⁻¹ᵁ U)).mp hV).ge
          (chartHodgeSection R (A.baseChange p₁) g U f)) =
      hodgeAlternatingWedge (A.baseChange p₂) g fun j ↦
        (cotangentAtZero (A.baseChange p₂)).presheaf.map (eqToHom hB_top.symm).op
          (cotangentPullbackD (A.baseChange p₂) (baseChangeLift A p₁ p₂ φ hφ ⁻¹ᵁ U)
            ((baseChangeLift A p₁ p₂ φ hφ).app U (f j))) := by
  have := smooth_baseChange A g p₁
  have := smooth_baseChange A g p₂
  dsimp only [hodgeLinePullbackModIso, hodgeLinePullbackIso]
  exact pullback_chartHodgeSection (A.baseChange p₁) g U f φ hV (A.baseChange p₂)
    (baseChangeLift A p₁ p₂ φ hφ) (isPullback_baseChangeLift A p₁ p₂ φ hφ)
    (zeroSection_baseChangeLift A p₁ p₂ φ hφ)

namespace RMChartMinorCtx

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
  {X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C}
  {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMChartMinorCtx X ι_f)

private lemma localMinor_eq_chart_ℂ [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (p_τ : Spec (.of ℂ) ⟶ X.U_ab.toScheme)
    (φ_τ : Spec (.of ℂ) ⟶ Spec (.of Γ(X.U_ab.toScheme, ctx.V)))
    (hφ_τ : φ_τ ≫ ctx.hV.fromSpec = p_τ) (hW_V_τ : New.LandsIn φ_τ ctx.W_V)
    [New.AddObj ((rmAbelianScheme X).baseChange p_τ).toOver]
    (hB_top : ((rmAbelianScheme X).baseChange p_τ).zeroSection ⁻¹ᵁ
        ((baseChangeLift (rmAbelianScheme X) ctx.hV.fromSpec p_τ φ_τ hφ_τ) ⁻¹ᵁ ctx.N_V.opens ctx.m₀) = ⊤) :
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) p_τ
    (globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
        (Module.finrank ℚ F) ℂ p_τ).hom.app ⊤
        (p_τ.pullbackSectionsLE (globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X)
          (Module.finrank ℚ F)).obj ctx.V' ⊤
          ((landsIn_iff_preimage_eq_top_gen p_τ ctx.V').mp (by
            rw [← hφ_τ]; exact fun x _ ↦ ⟨φ_τ x, hW_V_τ (Set.mem_univ x), rfl⟩)).ge
          (ctx.localMinor m)) =
      hodgeAlternatingWedge ((rmAbelianScheme X).baseChange p_τ) (Module.finrank ℚ F) fun k ↦
        (cotangentAtZero ((rmAbelianScheme X).baseChange p_τ)).presheaf.map (eqToHom hB_top.symm).op
          (cotangentPullbackD ((rmAbelianScheme X).baseChange p_τ)
            ((baseChangeLift (rmAbelianScheme X) ctx.hV.fromSpec p_τ φ_τ hφ_τ) ⁻¹ᵁ ctx.N_V.opens ctx.m₀)
            ((baseChangeLift (rmAbelianScheme X) ctx.hV.fromSpec p_τ φ_τ hφ_τ).app (ctx.N_V.opens ctx.m₀)
              (ctx.π_V (MvPolynomial.X (m k))))) := by
  dsimp only
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) p_τ
  have := ctx.instSmooth_A_V
  have h_tr := ctx.localMinor_spec m p_τ φ_τ hφ_τ hW_V_τ
  have hgen := hodgeLinePullbackModIso_eq_pullback_chart_ℂ_p3 (rmAbelianScheme X)
    (Module.finrank ℚ F) ctx.hV.fromSpec p_τ φ_τ hφ_τ (ctx.N_V.opens ctx.m₀)
    (fun k ↦ ctx.π_V (MvPolynomial.X (m k))) hW_V_τ
  dsimp only at hgen
  refine (h_tr.trans ?_).trans hgen
  congr 1

/-- Complex `dz`-evaluation of `ctx.localMinor m` at `X.ηU τ` (with exact sign `rmCoordSign F`). -/
theorem hodgeLinePowComplexEval_localMinor [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (τ : HilbertHalfSpace F) (hτ_V' : New.LandsIn (X.ηU τ) ctx.V') :
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
    hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F)
      (rmCardInfinitePlace F) 1
      (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
          (Module.finrank ℚ F))).inv.hom.app ⊤)
        ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
          (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
          ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj ctx.V' ⊤
            ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ_V').ge (ctx.localMinor m)))) =
    (rmCoordSign F : ℂ) *
      Matrix.det (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
        fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ (m k) z /
          rmLevelThetaCoord (P.t cl) e_pol n r τ ctx.m₀ z) 0 (Pi.single (rmPlaceEquiv F i) 1)) := by
  dsimp only
  let g := Module.finrank ℚ F
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
  have := ctx.instSmooth_A_V
  let p_τ := X.ηU τ
  have hτ_V : New.LandsIn p_τ ctx.V := fun x hx ↦ by
    obtain ⟨w, _, hw⟩ := hτ_V' hx; change p_τ x ∈ ctx.V
    rw [← hw, ← SetLike.mem_coe, ← ctx.hV.range_fromSpec]; exact ⟨w, rfl⟩
  obtain ⟨t_τ, ht_τ⟩ := (landsIn_specLocalRing_of_closedPoint p_τ (hτ_V (Set.mem_univ _))).exists_lift
  let φ_τ : Spec (.of ℂ) ⟶ Spec (.of Γ(X.U_ab.toScheme, ctx.V)) := t_τ ≫ ctx.hV.isoSpec.hom
  have hφ_τ : φ_τ ≫ ctx.hV.fromSpec = p_τ := by
    dsimp only [φ_τ]; rw [Category.assoc, ctx.hV.isoSpec_hom_fromSpec]; exact ht_τ
  have hW_V_τ : New.LandsIn φ_τ ctx.W_V := fun x hx ↦ by
    obtain ⟨w, hw, hw_eq⟩ := hτ_V' hx
    have hweq : ctx.hV.fromSpec w = ctx.hV.fromSpec (φ_τ x) := by
      have h2 := congrArg (fun f : Spec (.of ℂ) ⟶ X.U_ab.toScheme ↦ f x) hφ_τ
      rw [Scheme.Hom.comp_apply] at h2; exact hw_eq.trans h2.symm
    change φ_τ x ∈ ctx.W_V
    rw [← ctx.hV.isOpenImmersion_fromSpec.base_open.injective hweq]; exact hw
  let p_φ := baseChangeLift (rmAbelianScheme X) ctx.hV.fromSpec p_τ φ_τ hφ_τ
  let f_k : Fin g → Γ(ctx.A_V.toScheme, ctx.N_V.opens ctx.m₀) :=
    fun k ↦ ctx.π_V (MvPolynomial.X (m k))
  have hB_top : ((rmAbelianScheme X).baseChange p_τ).zeroSection ⁻¹ᵁ
      (p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀) = ⊤ :=
    (landsIn_iff_preimage_eq_top _ _).mp (by
      rwa [New.landsIn_preimage, zeroSection_baseChangeLift, ← New.landsIn_preimage])
  have hσ' := ctx.localMinor_eq_chart_ℂ m p_τ φ_τ hφ_τ hW_V_τ hB_top
  dsimp only at hσ'
  dsimp only [p_τ, g] at hσ'
  have hσ'' := congrArg (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
    (Module.finrank ℚ F))).inv.hom.app ⊤)) hσ'
  erw [hσ'']
  erw [hodgeLinePowComplexEval_hodgeAlternatingWedge]
  have hW_pφ : New.LandsIn ((rmAbelianScheme X).baseChange p_τ).zeroSection
      (p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀) := by
    rwa [New.landsIn_preimage, zeroSection_baseChangeLift]
  have hθ₀ : rmLevelThetaCoord (P.t cl) e_pol n r τ ctx.m₀ 0 ≠ 0 := by
    have hm0 : ((rmAbelianScheme X).baseChange p_τ).zeroSection (IsLocalRing.closedPoint ℂ) ∈
        p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀ := hW_pφ (Set.mem_univ _)
    have hp_m0 : ctx.j_V (p_φ (((rmAbelianScheme X).baseChange p_τ).zeroSection
        (IsLocalRing.closedPoint ℂ))) ∈ X.N_U.opens ctx.m₀ := hm0
    have hpf : p_φ ≫ ctx.j_V = Limits.pullback.fst (rmAbelianScheme X).toOver.hom p_τ :=
      Limits.pullback.lift_fst _ _ _
    have hp0 : Limits.pullback.fst (rmAbelianScheme X).toOver.hom p_τ
        (((rmAbelianScheme X).baseChange p_τ).zeroSection (IsLocalRing.closedPoint ℂ)) ∈
        X.N_U.opens ctx.m₀ := by
      rw [← hpf]; exact hp_m0
    have hpt_at : (rmThetaNullProj X) (p_τ (IsLocalRing.closedPoint ℂ)) ∈
        (ProjSpace.hyperplaneBundle _).opens ctx.m₀ := by
      have hz0 : ((rmAbelianScheme X).baseChange p_τ).zeroSection ≫
          Limits.pullback.fst (rmAbelianScheme X).toOver.hom p_τ =
          p_τ ≫ (rmAbelianScheme X).zeroSection := by
        erw [AbelianScheme.zeroSection_baseChange, Limits.pullback.lift_fst]
      have hpt0 := congrArg (fun f : Spec (.of ℂ) ⟶ (rmAbelianScheme X).toScheme ↦
        f (IsLocalRing.closedPoint ℂ)) hz0
      erw [hpt0] at hp0
      change p_τ (IsLocalRing.closedPoint ℂ) ∈ (rmAbelianScheme X).zeroSection ⁻¹ᵁ X.N_U.opens ctx.m₀ at hp0
      rwa [rmZeroSection_preimage_opens_eq X ctx.m₀] at hp0
    exact ((rmThetaNull_isHomogeneousCoords X τ ctx.m₀).1.mp
      (landsIn_specLocalRing_of_closedPoint p_τ hpt_at)).ne_zero
  have hentry (w : InfinitePlace F) (k : Fin (Module.finrank ℚ F)) :
      fromUnitSpecℂ ((uniformisationCotangentHom (X.u τ) (rmZeroSectionEq X τ)
        (Pi.single w 1)).app ⊤ ((cotangentAtZero ((rmAbelianScheme X).baseChange p_τ)).presheaf.map
          (eqToHom hB_top.symm).op (cotangentPullbackD ((rmAbelianScheme X).baseChange p_τ)
            (p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀) (p_φ.app (ctx.N_V.opens ctx.m₀) (f_k k))))) =
      fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ (m k) z /
        rmLevelThetaCoord (P.t cl) e_pol n r τ ctx.m₀ z) 0 (Pi.single w 1) := by
    erw [uniformisationCotangentHom_chart_pullback_eq_fderiv (hW := hW_pφ)
      (hB_top := (landsIn_iff_preimage_eq_top _ _).mp hW_pφ)]
    refine congrArg (fun ψ : RMComplexSpace F →L[ℂ] ℂ ↦ ψ (Pi.single w 1))
      (Filter.EventuallyEq.fderiv_eq ?_)
    have h0_in : New.LandsIn ((X.u τ).expMap 0).left (p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀) := by
      rw [← rmZeroSectionEq X τ]; exact hW_pφ
    have hnear_in : ∀ᶠ y in 𝓝 (0 : RMComplexSpace F),
        New.LandsIn ((X.u τ).expMap y).left (p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀) :=
      ((X.u τ).immersive 0).1 (PointFn.isRegularOn_ofSection
        (p_φ.app (ctx.N_V.opens ctx.m₀) (f_k k))) h0_in |>.1
    have hθ_an : AnalyticAt ℂ (fun y ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ ctx.m₀ y) 0 := by
      let τ₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
      have han := rmLevelThetaCoord_scaled_joint_analyticAt (P.t cl) he hn hr ctx.m₀
        (fun w ↦ (τ w).im_pos) 0
      have hsec : AnalyticAt ℂ (fun z : RMComplexSpace F ↦
          (rmGaussFactor e_pol (r * r * n) τ z)⁻¹ *
            rmLevelThetaCoord (P.t cl) e_pol n r τ ctx.m₀ z) 0 := by
        refine (han.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).congr
          (Filter.Eventually.of_forall fun z ↦ ?_)
        have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w)) = τ :=
          funext fun w ↦ UpperHalfPlane.ext (by simp [τ₀])
        dsimp only [Function.comp_def]; rw [hτ_eq]; rfl
      have hgauss : AnalyticAt ℂ (rmGaussFactor e_pol (r * r * n) τ) 0 := by
        refine AnalyticAt.cexp (Finset.analyticAt_fun_sum _ fun w _ ↦ analyticAt_const.mul ?_)
        let pw : RMComplexSpace F →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) w
        exact (pw.analyticAt 0).pow 2
      refine (hgauss.mul hsec).congr (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only [Pi.mul_apply]
      have hnz : rmGaussFactor e_pol (r * r * n) τ z ≠ 0 := Complex.exp_ne_zero _
      field_simp [hnz]
    filter_upwards [hnear_in, hθ_an.continuousAt.eventually_ne hθ₀] with y hy hyθ
    let exp_y : Spec (CommRingCat.of ℂ) ⟶ ((rmAbelianScheme X).baseChange p_τ).toScheme :=
      ((X.u τ).expMap y).left
    have h_app_eq : ofSection (p_φ.app (ctx.N_V.opens ctx.m₀) (f_k k)) (.of ℂ)
          ((X.u τ).expMap y).left =
        ofSection (f_k k) (.of ℂ) (exp_y ≫ p_φ) := by
      have hy' : New.LandsIn exp_y (p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀) := hy
      have h1 := toSpecℂ_ofSection exp_y hy' (p_φ.app (ctx.N_V.opens ctx.m₀) (f_k k))
      have h2 := toSpecℂ_ofSection (exp_y ≫ p_φ) (New.landsIn_preimage.mp hy') (f_k k)
      change _ = (Scheme.Hom.app (exp_y ≫ p_φ) (ctx.N_V.opens ctx.m₀)) (f_k k) at h2
      rw [Scheme.Hom.comp_app] at h2
      have h_eq' : toSpecℂ (exp_y ⁻¹ᵁ (p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀)) _ =
          toSpecℂ (exp_y ⁻¹ᵁ (p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀)) _ := h1.trans h2.symm
      rw [(landsIn_iff_preimage_eq_top _ _).mp hy'] at h_eq'
      have h_res := congrArg fromSpecℂTop h_eq'
      simp only [fromSpecℂTop_toSpecℂ] at h_res
      exact h_res
    erw [h_app_eq]
    have h_in_NV : New.LandsIn (exp_y ≫ p_φ) (ctx.N_V.opens ctx.m₀) :=
      New.landsIn_preimage.mp hy
    rw [ctx.hπ_ev h_in_NV (MvPolynomial.X (m k)), MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    let j_V' : ((rmAbelianScheme X).baseChange ctx.hV.fromSpec).toScheme ⟶
        (rmAbelianScheme X).toScheme := ctx.j_V
    have hpf : p_φ ≫ j_V' = Limits.pullback.fst (rmAbelianScheme X).toOver.hom p_τ :=
      Limits.pullback.lift_fst _ _ _
    have h_assoc : (exp_y ≫ p_φ) ≫ j_V' =
        exp_y ≫ Limits.pullback.fst (rmAbelianScheme X).toOver.hom p_τ := by
      rw [Category.assoc, hpf]
    have h_tr_eq : ctx.N_V.transition ctx.m₀ (m k) (.of ℂ) (exp_y ≫ p_φ) =
        X.N_U.transition ctx.m₀ (m k) (.of ℂ)
          (exp_y ≫ Limits.pullback.fst (rmAbelianScheme X).toOver.hom p_τ) :=
      congrArg (X.N_U.transition ctx.m₀ (m k) (.of ℂ)) h_assoc
    have ht_eq := ((X.u_theta τ).hasFieldCoords y).transition_eq_mul_inverse hyθ.isUnit (m k)
    refine h_tr_eq.trans (Eq.trans rfl (ht_eq.trans ?_))
    simp only [flip, Ring.inverse_eq_inv', div_eq_mul_inv]
  let e₂ := (Fintype.equivFinOfCardEq (rmCardInfinitePlace F)).symm
  let σ : Equiv.Perm (Fin (Module.finrank ℚ F)) := (rmPlaceEquiv F).trans e₂.symm
  have hmat_eq : (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
        fromUnitSpecℂ ((uniformisationCotangentHom (X.u τ) (rmZeroSectionEq X τ)
          (Pi.single (e₂ i) 1)).app ⊤ ((cotangentAtZero ((rmAbelianScheme X).baseChange p_τ)).presheaf.map
            (eqToHom hB_top.symm).op (cotangentPullbackD ((rmAbelianScheme X).baseChange p_τ)
              (p_φ ⁻¹ᵁ ctx.N_V.opens ctx.m₀) (p_φ.app (ctx.N_V.opens ctx.m₀) (f_k k)))))) =
      (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
        fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ (m k) z /
          rmLevelThetaCoord (P.t cl) e_pol n r τ ctx.m₀ z) 0 (Pi.single (rmPlaceEquiv F i) 1)).submatrix
        σ.symm id := by
    ext i k
    rw [Matrix.of_apply, hentry (e₂ i) k, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    have hperm : rmPlaceEquiv F (σ.symm i) = e₂ i := by
      dsimp only [σ]; simp
    rw [hperm]
  rw [hmat_eq, Matrix.det_permute]
  have hsign_inv : Equiv.Perm.sign σ.symm = Equiv.Perm.sign σ :=
    Equiv.Perm.sign_inv σ
  have hsign : Equiv.Perm.sign σ =
      Equiv.Perm.sign (((Fintype.equivFinOfCardEq (rmCardInfinitePlace F)).symm).symm.trans
        (rmPlaceEquiv F)) := by
    rw [← Equiv.Perm.sign_permCongr e₂ σ]
    congr 1
    ext x
    simp [Equiv.permCongr_apply, σ, e₂]
  rw [hsign_inv, hsign]
  rfl

end RMChartMinorCtx

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
