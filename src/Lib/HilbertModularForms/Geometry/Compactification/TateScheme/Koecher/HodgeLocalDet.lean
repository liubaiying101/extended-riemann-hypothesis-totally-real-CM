module

public import Lib.HilbertModularForms.Geometry.Engine.RMTorsionTwoFlat
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgePowEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.GlobalHodgePullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Lib.HilbertModularForms.Geometry.Engine.RMHalfSpaceImmersion
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeEval
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgePullback
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeSpan
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local Chart Hodge Determinant Analyticity on `X.U_ab` (`HodgeLocalDet`)

Proves `exists_localDet_analyticAt_of_family` and its specialization
`exists_rmHodge_localDet_analyticAt` directly for `X : RMConcreteFamily P he hn hr hr1 i ιO C` over
any base ring `O` (requiring no `ℂ`-scheme compactification `Y`): at every `z₀ ∈ halfSpaceSet F`,
produces an open `V' ⊆ X.U_ab`, a local section `σ_S : Γ(ω, V')` nonvanishing at `X.ηU τ₀`, and an
analytic function `det_fn` near `z₀` matching the `dz`-evaluation of `σ_S` on
`nonvanishingLocus σ_S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section LocalDetAnalytic

private lemma analyticAt_matrix_det_p2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (M : E → Matrix (Fin m) (Fin m) ℂ) {x₀ : E}
    (hM : ∀ i j : Fin m, AnalyticAt ℂ (fun x ↦ M x i j) x₀) :
    AnalyticAt ℂ (fun x ↦ Matrix.det (M x)) x₀ := by
  classical
  have h_eq : (fun x ↦ Matrix.det (M x)) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M x (σ i) i :=
    funext fun x ↦ (Matrix.det_apply _).trans <|
      Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  rw [h_eq]
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hM _ _)

private lemma hodgeLinePullbackModIso_eq_pullback_chart_p2 {S : Scheme.{0}} (A : AbelianScheme S)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] {R : Type} [CommRing R]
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

private lemma mem_nonvanishingLocus_of_triv_ne_zero_p2 {S : Scheme.{0}} (L : InvertibleSheaf S)
    {V' : S.Opens} (σ : Γ(L.obj, V')) (p₀ : Spec (.of ℂ) ⟶ S) (hV' : ⊤ ≤ p₀ ⁻¹ᵁ V')
    {N : (Spec (.of ℂ)).Modules} (e₀ : (Scheme.Modules.pullback p₀).obj L.obj ≅ N)
    (e₁ : N ≅ 𝟙_ (Spec (.of ℂ)).Modules)
    (hne : e₀.hom.app ⊤ (p₀.pullbackSectionsLE L.obj V' ⊤ hV' σ) ≠ 0) :
    p₀ (IsLocalRing.closedPoint ℂ) ∈ L.obj.nonvanishingLocus σ := by
  let e_triv := e₀ ≪≫ e₁
  let s_top : Γ(Spec (.of ℂ), ⊤) := e_triv.hom.app ⊤ (p₀.pullbackSectionsLE L.obj V' ⊤ hV' σ)
  have hs_triv_ne : s_top ≠ 0 := fun h0 ↦ hne <| by
    have hinv := congrArg (e₁.inv.app ⊤) h0
    change e₁.inv.app ⊤ (e₁.hom.app ⊤ (e₀.hom.app ⊤ _)) = e₁.inv.app ⊤ 0 at hinv
    rwa [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e₁.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, map_zero] at hinv
  let eℂ : Γ(Spec (.of ℂ), ⊤) ≃+* ℂ := (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
  have hs_unit : IsUnit s_top := by
    have h := eℂ.symm.toRingHom.isUnit_map (Ne.isUnit (fun h0 ↦ hs_triv_ne (eℂ.map_eq_zero_iff.mp h0)))
    change IsUnit (eℂ.symm (eℂ s_top)) at h; rwa [eℂ.symm_apply_apply] at h
  have h_res_top : ((Scheme.Modules.pullback p₀).obj L.obj).nonvanishingLocus
      (p₀.pullbackSectionsLE L.obj V' ⊤ hV' σ) = ⊤ := by
    rw [← Scheme.Modules.nonvanishingLocus_hom_app e_triv]
    erw [Scheme.Modules.nonvanishingLocus_unit]; exact (Spec (.of ℂ)).basicOpen_of_isUnit hs_unit
  have h_eq : ((Scheme.Modules.pullback p₀).obj L.obj).nonvanishingLocus
      (p₀.pullbackSections L.obj V' σ) = ⊤ := by
    rw [← top_inf_eq (((Scheme.Modules.pullback p₀).obj L.obj).nonvanishingLocus _),
      ← Scheme.Modules.nonvanishingLocus_map (homOfLE hV'), ← Scheme.Hom.pullbackSectionsLE_apply,
      h_res_top]
  have hp_nv : (IsLocalRing.closedPoint ℂ : Spec (.of ℂ)) ∈ p₀ ⁻¹ᵁ L.obj.nonvanishingLocus σ := by
    rw [← Scheme.Hom.nonvanishingLocus_pullbackSections, h_eq]; trivial
  exact hp_nv

/-- Local chart Hodge determinant analyticity for any smooth abelian scheme `A / S` with jointly
holomorphic complex uniformisations `u τ` along `η : ℍ^F → S(ℂ)`. -/
theorem exists_localDet_analyticAt_of_family {F : Type} [Field F] [NumberField F]
    {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g)
    (η : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ S))
    (h_add : ∀ τ : HilbertHalfSpace F, New.AddObj (A.baseChange (η τ)).toOver)
    (u : ∀ τ : HilbertHalfSpace F,
      letI := h_add τ
      Uniformisation (A.baseChange (η τ)).toOver (RMComplexSpace F))
    (h0 : ∀ τ : HilbertHalfSpace F, (A.baseChange (η τ)).zeroSection = ((u τ).expMap 0).left)
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F)
    (h_u_hol : New.HolomorphicAt
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        let _ := h_add τ
        ((u τ).expMap q.2).left ≫ Limits.pullback.fst A.toOver.hom (η τ))
      (z₀, 0)) :
    ∃ (V' : S.Opens) (σ_S : Γ((globalHodgeLine S A g).obj, V'))
      (det_fn : (InfinitePlace F → ℂ) → ℂ),
      η (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) (IsLocalRing.closedPoint ℂ) ∈
          (globalHodgeLine S A g).obj.nonvanishingLocus σ_S ∧
      AnalyticAt ℂ det_fn z₀ ∧
      det_fn z₀ ≠ 0 ∧
      ∀ {z : InfinitePlace F → ℂ}, z ∈ halfSpaceSet F →
        (hW : New.LandsIn (η (fun w ↦ UpperHalfPlane.ofComplex (z w)))
          ((globalHodgeLine S A g).obj.nonvanishingLocus σ_S)) →
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        letI : New.AddObj (A.baseChange (η τ)).toOver := h_add τ
        haveI := smooth_baseChange A g (η τ)
        hodgeLinePowComplexEval (u τ) (h0 τ) g hg 1
          (((ρ_ (hodgeLine ℂ (A.baseChange (η τ)) g)).inv.hom.app ⊤)
            ((globalHodgeLinePullbackModIso S A g ℂ (η τ)).hom.app ⊤
              ((η τ).pullbackSectionsLE (globalHodgeLine S A g).obj V' ⊤
                ((landsIn_iff_preimage_eq_top _ V').mp (fun _ hx ↦
                  (globalHodgeLine S A g).obj.nonvanishingLocus_le σ_S (hW hx))).ge σ_S))) =
          det_fn z := by
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z₀ w)
  let p₀ : Spec (.of ℂ) ⟶ S := η τ₀; let x₀ : S := p₀ (IsLocalRing.closedPoint ℂ)
  obtain ⟨_, ⟨V, hV, rfl⟩, hx₀V, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  have hV₀ : New.LandsIn p₀ V := landsIn_iff_mem.mpr hx₀V
  let φ₀ : Spec (.of ℂ) ⟶ Spec (.of Γ(S, V)) := Spec.map (New.PointFn.evalSection p₀ hV₀)
  have hφ₀ : φ₀ ≫ hV.fromSpec = p₀ := New.PointFn.map_evalSection_fromSpec hV hV₀
  let A_V := A.baseChange hV.fromSpec
  have : SmoothOfRelativeDimension g A_V.toOver.hom := smooth_baseChange A g hV.fromSpec
  obtain ⟨_, ⟨U_V_val, hU_V_aff, rfl⟩, hy₀U, -⟩ :=
    A_V.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (A_V.zeroSection (φ₀ (IsLocalRing.closedPoint ℂ)))) isOpen_univ
  let U_V : A_V.toScheme.affineOpens := ⟨U_V_val, hU_V_aff⟩
  let W_V : (Spec (.of Γ(S, V))).Opens := A_V.zeroSection ⁻¹ᵁ U_V.val
  have hW_V₀ : New.LandsIn φ₀ W_V := landsIn_iff_mem.mpr hy₀U
  let p_φ₀ := baseChangeLift A hV.fromSpec p₀ φ₀ hφ₀; let _ := h_add τ₀
  have := smooth_baseChange A g p₀; have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  obtain ⟨f₀, hf₀_ne⟩ := exists_chart_wedge_ne_zero A_V g U_V φ₀ hW_V₀ (A.baseChange p₀) p_φ₀
    (isPullback_baseChangeLift A hV.fromSpec p₀ φ₀ hφ₀)
    (zeroSection_baseChangeLift A hV.fromSpec p₀ φ₀ hφ₀) hg (u τ₀) (h0 τ₀)
  obtain ⟨σ_S, hσ_S⟩ := transport_open_hodge_section A g V hV W_V
    (chartHodgeSection Γ(S, V) A_V g U_V.val f₀)
  let V' : S.Opens := hV.fromSpec ''ᵁ W_V
  let M := (globalHodgeLine S A g).obj; let W_S : S.Opens := M.nonvanishingLocus σ_S
  have hp₀V' : New.LandsIn p₀ V' := fun x hx ↦ ⟨φ₀ x, hW_V₀ hx, by
    have hxeq := congrArg (fun f : Spec (.of ℂ) ⟶ S ↦ f x) hφ₀
    rwa [Scheme.Hom.comp_apply] at hxeq⟩
  have h_top_V' : ⊤ ≤ p₀ ⁻¹ᵁ V' := ((landsIn_iff_preimage_eq_top p₀ V').mp hp₀V').ge
  have hp_eval_ev_ne : hodgeLinePowComplexEval (u τ₀) (h0 τ₀) g hg 1
      (((ρ_ (hodgeLine ℂ (A.baseChange p₀) g)).inv.hom.app ⊤)
        ((globalHodgeLinePullbackModIso S A g ℂ p₀).hom.app ⊤
          (p₀.pullbackSectionsLE M V' ⊤ h_top_V' σ_S))) ≠ 0 := by
    have hσ₀ := hσ_S p₀ φ₀ hφ₀ hW_V₀; dsimp only at hσ₀
    have hcomp := hσ₀.trans (hodgeLinePullbackModIso_eq_pullback_chart_p2 A g hV.fromSpec
      p₀ φ₀ hφ₀ U_V.val f₀ hW_V₀)
    rw [congrArg (fun ξ ↦ hodgeLinePowComplexEval (u τ₀) (h0 τ₀) g hg 1
      (((ρ_ (hodgeLine ℂ (A.baseChange p₀) g)).inv.hom.app ⊤) ξ)) hcomp]
    exact hf₀_ne
  have hx₀W_S : x₀ ∈ W_S :=
    mem_nonvanishingLocus_of_triv_ne_zero_p2 (globalHodgeLine S A g) σ_S p₀ h_top_V'
      (globalHodgeLinePullbackModIso S A g ℂ p₀)
      ((SheafOfModules.isInvertible _).ι.mapIso (hodgeLineComplexIso (u τ₀) (h0 τ₀) g hg)).symm
      (fun h0' ↦ hp_eval_ev_ne (by rw [h0', map_zero, map_zero]))
  let j_A : A_V.toScheme ⟶ A.toScheme := Limits.pullback.fst A.toOver.hom hV.fromSpec
  have : IsOpenImmersion j_A :=
    MorphismProperty.pullback_fst (P := @IsOpenImmersion) _ _ hV.isOpenImmersion_fromSpec
  let U_A : A.toScheme.Opens := j_A ''ᵁ U_V.val; let e_A := j_A.isoImage U_V.val
  let f_A : Fin g → Γ(A.toScheme, U_A) :=
    fun j ↦ U_A.topIso.hom (e_A.inv.appTop (U_V.val.topIso.inv (f₀ j)))
  let det_fn : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let _ := h_add τ
    Matrix.det (Matrix.of fun (i j : Fin g) ↦
      fderiv ℂ (fun y : RMComplexSpace F ↦
        ofSection (f_A j) (.of ℂ) (((u τ).expMap y).left ≫ Limits.pullback.fst A.toOver.hom (η τ)))
        0 (Pi.single ((Fintype.equivFinOfCardEq hg).symm i) 1))
  have hf_A_an (j : Fin g) :
      AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        let _ := h_add τ
        ofSection (f_A j) (.of ℂ) (((u τ).expMap q.2).left ≫
          Limits.pullback.fst A.toOver.hom (η τ))) (z₀, 0) := by
    have hlands : New.LandsIn (((u τ₀).expMap 0).left ≫ Limits.pullback.fst A.toOver.hom p₀) U_A := by
      have hfac : ((u τ₀).expMap 0).left ≫ Limits.pullback.fst A.toOver.hom p₀ =
          (A.baseChange p₀).zeroSection ≫ p_φ₀ ≫ j_A := by
        have hp : p_φ₀ ≫ j_A = Limits.pullback.fst A.toOver.hom p₀ := Limits.pullback.lift_fst _ _ _
        dsimp only [p₀] at hp ⊢
        rw [← h0 τ₀, ← hp, ← Category.assoc, zeroSection_baseChangeLift]
      rw [hfac, ← Category.assoc, zeroSection_baseChangeLift, Category.assoc]
      refine fun x hx ↦ ⟨A_V.zeroSection (φ₀ x), hW_V₀ hx, ?_⟩
      change (φ₀ ≫ A_V.zeroSection ≫ j_A) x = j_A (A_V.zeroSection (φ₀ x))
      simp only [Scheme.Hom.comp_apply]
    exact (h_u_hol (PointFn.isRegularOn_ofSection (f_A j)) hlands).2
  have hdet_an : AnalyticAt ℂ det_fn z₀ := by
    refine analyticAt_matrix_det_p2 _ fun i j ↦ ?_
    let G : (InfinitePlace F → ℂ) × RMComplexSpace F → ℂ := fun q ↦
      let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
      let _ := h_add τ
      ofSection (f_A j) (.of ℂ) (((u τ).expMap q.2).left ≫ Limits.pullback.fst A.toOver.hom (η τ))
    have hGf : AnalyticAt ℂ (fderiv ℂ G) (z₀, 0) := (hf_A_an j).fderiv
    have h_z0 : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦ (z, (0 : RMComplexSpace F))) z₀ :=
      analyticAt_id.prod analyticAt_const
    let v : RMComplexSpace F := Pi.single ((Fintype.equivFinOfCardEq hg).symm i) 1
    let eval_v : ((InfinitePlace F → ℂ) × RMComplexSpace F →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((0 : InfinitePlace F → ℂ), v)
    have h_ev : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦ fderiv ℂ G (z, 0) (0, v)) z₀ :=
      (eval_v.analyticAt _).comp (hGf.comp_of_eq h_z0 rfl)
    refine h_ev.congr ?_
    have hnear : ∀ᶠ q in 𝓝 (z₀, (0 : RMComplexSpace F)), AnalyticAt ℂ G q :=
      (hf_A_an j).eventually_analyticAt
    filter_upwards [h_z0.continuousAt.eventually hnear] with z hz_an
    have h_inr : HasFDerivAt (fun y : RMComplexSpace F ↦ (z, y))
        (ContinuousLinearMap.inr ℂ (InfinitePlace F → ℂ) (RMComplexSpace F)) 0 :=
      (hasFDerivAt_const (𝕜 := ℂ) z (0 : RMComplexSpace F)).prodMk (hasFDerivAt_id (0 : RMComplexSpace F))
    have hcomp := (hz_an.differentiableAt.hasFDerivAt.comp 0 h_inr).fderiv
    change fderiv ℂ G (z, 0) (ContinuousLinearMap.inr ℂ (InfinitePlace F → ℂ) (RMComplexSpace F) v) =
      fderiv ℂ (G ∘ Prod.mk z) 0 v
    rw [hcomp]; rfl
  have hev_all : ∀ {z : InfinitePlace F → ℂ}, z ∈ halfSpaceSet F →
      (hW : New.LandsIn (η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_S) →
      let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      letI : New.AddObj (A.baseChange (η τ)).toOver := h_add τ
      haveI := smooth_baseChange A g (η τ)
      hodgeLinePowComplexEval (u τ) (h0 τ) g hg 1
        (((ρ_ (hodgeLine ℂ (A.baseChange (η τ)) g)).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso S A g ℂ (η τ)).hom.app ⊤
            ((η τ).pullbackSectionsLE M V' ⊤
              ((landsIn_iff_preimage_eq_top _ V').mp (fun x hx ↦
                M.nonvanishingLocus_le σ_S (hW hx))).ge σ_S))) = det_fn z := by
    intro z _ hW_z; dsimp only
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let _ := h_add τ; have := smooth_baseChange A g (η τ); let p_τ := η τ
    have hV' : New.LandsIn p_τ V' := fun x hx ↦ M.nonvanishingLocus_le σ_S (hW_z hx)
    have hV_τ : New.LandsIn p_τ V := fun x hx ↦ by
      obtain ⟨w, _, hw⟩ := hV' hx; change p_τ x ∈ V
      rw [← hw, ← SetLike.mem_coe, ← hV.range_fromSpec]; exact ⟨w, rfl⟩
    let φ_τ : Spec (.of ℂ) ⟶ Spec (.of Γ(S, V)) := Spec.map (New.PointFn.evalSection p_τ hV_τ)
    have hφ_τ : φ_τ ≫ hV.fromSpec = p_τ := New.PointFn.map_evalSection_fromSpec hV hV_τ
    have hW_V_τ : New.LandsIn φ_τ W_V := fun x hx ↦ by
      obtain ⟨w, hw, hw_eq⟩ := hV' hx
      have hweq : hV.fromSpec w = hV.fromSpec (φ_τ x) := by
        have h2 := congrArg (fun f : Spec (.of ℂ) ⟶ S ↦ f x) hφ_τ
        rw [Scheme.Hom.comp_apply] at h2; exact hw_eq.trans h2.symm
      change φ_τ x ∈ W_V; rw [← hV.isOpenImmersion_fromSpec.base_open.injective hweq]; exact hw
    let p_φ := baseChangeLift A hV.fromSpec p_τ φ_τ hφ_τ
    have hσ' : (globalHodgeLinePullbackModIso S A g ℂ p_τ).hom.app ⊤
        (p_τ.pullbackSectionsLE M V' ⊤ ((landsIn_iff_preimage_eq_top p_τ V').mp hV').ge σ_S) =
        hodgeAlternatingWedge (A.baseChange p_τ) g fun j ↦
          (cotangentAtZero (A.baseChange p_τ)).presheaf.map
            (eqToHom ((landsIn_iff_preimage_eq_top (A.baseChange p_τ).zeroSection
              (p_φ ⁻¹ᵁ U_V.val)).mp (by
                rwa [New.landsIn_preimage, zeroSection_baseChangeLift, ← New.landsIn_preimage])).symm).op
            (cotangentPullbackD (A.baseChange p_τ) (p_φ ⁻¹ᵁ U_V.val) (p_φ.app U_V.val (f₀ j))) := by
      have h0' := hσ_S p_τ φ_τ hφ_τ hW_V_τ; dsimp only at h0'
      exact h0'.trans (hodgeLinePullbackModIso_eq_pullback_chart_p2 A g hV.fromSpec
        p_τ φ_τ hφ_τ U_V.val f₀ hW_V_τ)
    rw [hσ', hodgeLinePowComplexEval_hodgeAlternatingWedge]
    dsimp only [det_fn, p_τ]
    refine congrArg Matrix.det (congrArg Matrix.of (funext fun i ↦ funext fun j ↦ ?_))
    have hW_pφ : New.LandsIn (A.baseChange (η τ)).zeroSection (p_φ ⁻¹ᵁ U_V.val) := by
      change New.LandsIn (A.baseChange p_τ).zeroSection (p_φ ⁻¹ᵁ U_V.val)
      rwa [New.landsIn_preimage, zeroSection_baseChangeLift]
    rw [uniformisationCotangentHom_chart_pullback_eq_fderiv (hW := hW_pφ)
      (hB_top := (landsIn_iff_preimage_eq_top _ _).mp hW_pφ)]
    refine congrArg (fun φ : RMComplexSpace F →L[ℂ] ℂ ↦
      φ (Pi.single ((Fintype.equivFinOfCardEq hg).symm i) 1)) (Filter.EventuallyEq.fderiv_eq ?_)
    have h0_in : New.LandsIn ((u τ).expMap 0).left (p_φ ⁻¹ᵁ U_V.val) := by
      rw [← h0 τ]; exact hW_pφ
    have hnear : ∀ᶠ y in 𝓝 (0 : RMComplexSpace F),
        New.LandsIn ((u τ).expMap y).left (p_φ ⁻¹ᵁ U_V.val) :=
      ((u τ).immersive 0).1 (PointFn.isRegularOn_ofSection (p_φ.app U_V.val (f₀ j))) h0_in |>.1
    filter_upwards [hnear] with y hy
    have h_app_eq : ofSection (p_φ.app U_V.val (f₀ j)) (.of ℂ) ((u τ).expMap y).left =
        ofSection (f₀ j) (.of ℂ) (((u τ).expMap y).left ≫ p_φ) := by
      have h1 := toSpecℂ_ofSection ((u τ).expMap y).left hy (p_φ.app U_V.val (f₀ j))
      have h2 := toSpecℂ_ofSection (((u τ).expMap y).left ≫ p_φ) (New.landsIn_preimage.mp hy) (f₀ j)
      rw [Scheme.Hom.comp_app] at h2
      have h_eq' : toSpecℂ (((u τ).expMap y).left ⁻¹ᵁ (p_φ ⁻¹ᵁ U_V.val)) _ =
          toSpecℂ (((u τ).expMap y).left ⁻¹ᵁ (p_φ ⁻¹ᵁ U_V.val)) _ := h1.trans (by exact h2.symm)
      rw [(landsIn_iff_preimage_eq_top _ _).mp hy] at h_eq'
      simpa only [fromSpecℂTop_toSpecℂ] using congrArg fromSpecℂTop h_eq'
    rw [h_app_eq]
    obtain ⟨tU, htU⟩ := (New.landsIn_preimage.mp hy).exists_lift
    have hpt : ((u τ).expMap y).left ≫ Limits.pullback.fst A.toOver.hom (η τ) =
        (tU ≫ e_A.hom) ≫ U_A.ι := by
      have hp : p_φ ≫ j_A = Limits.pullback.fst A.toOver.hom (η τ) := by
        dsimp only [p_φ, baseChangeLift, j_A, p_τ]; exact Limits.pullback.lift_fst _ _ _
      rw [← hp, ← Category.assoc, ← htU, Category.assoc, Category.assoc, ← Scheme.Hom.isoImage_inv_ι, ← Category.assoc]
      change tU ≫ (U_V.val.ι ≫ j_A) = tU ≫ (e_A.hom ≫ e_A.inv) ≫ (U_V.val.ι ≫ j_A)
      rw [Iso.hom_inv_id, Category.id_comp]
    change _ = ofSection (f_A j) (.of ℂ) (((u (fun w ↦ UpperHalfPlane.ofComplex (z w))).expMap y).left ≫
      Limits.pullback.fst A.toOver.hom (η (fun w ↦ UpperHalfPlane.ofComplex (z w))))
    rw [show (fun w ↦ UpperHalfPlane.ofComplex (z w)) = τ from rfl, hpt, New.PointFn.ofSection_topIso_hom,
      New.PointFn.ofSection_appTop, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← New.PointFn.ofSection_topIso_hom,
      show U_V.val.topIso.hom (U_V.val.topIso.inv (f₀ j)) = f₀ j from ConcreteCategory.congr_hom U_V.val.topIso.inv_hom_id (f₀ j), htU]
  exact ⟨V', σ_S, det_fn, hx₀W_S, hdet_an, (hev_all hz₀ (landsIn_iff_mem.mpr hx₀W_S)).symm ▸ hp_eval_ev_ne, hev_all⟩

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

lemma rmCardInfinitePlace (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] :
    Fintype.card (InfinitePlace F) = Module.finrank ℚ F :=
  (Fintype.card_eq.mpr ⟨(rmPlaceEquiv F).symm⟩).trans (Fintype.card_fin _)

/-- The Hodge line bundle `ω = globalHodgeLine X.U_ab (rmAbelianScheme X) g` on `X.U_ab`. -/
def rmHodgeLine (X : RMConcreteFamily P he hn hr hr1 i ιO C) :
    InvertibleSheaf X.U_ab.toScheme :=
  haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  globalHodgeLine X.U_ab.toScheme (rmAbelianScheme X) (Module.finrank ℚ F)

lemma rmZeroSectionEq (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) :
    ((rmAbelianScheme X).baseChange (X.ηU τ)).zeroSection = ((X.u τ).expMap 0).left :=
  @rmAbelian_zeroSection_eq_expMap_zero F _ _ X.U_ab.toScheme (rmAbelianScheme X)
    X.isAbelian X.rmModule rfl (X.ηU τ) (X.u τ)

/-- Local chart Hodge determinant analyticity directly on `X.U_ab` (over any base ring `O`). -/
theorem exists_rmHodge_localDet_analyticAt (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    ∃ (V' : X.U_ab.toScheme.Opens) (σ_S : Γ((rmHodgeLine X).obj, V'))
      (det_fn : (InfinitePlace F → ℂ) → ℂ),
      X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) (IsLocalRing.closedPoint ℂ) ∈
          (rmHodgeLine X).obj.nonvanishingLocus σ_S ∧
      AnalyticAt ℂ det_fn z₀ ∧
      det_fn z₀ ≠ 0 ∧
      ∀ {z : InfinitePlace F → ℂ}, z ∈ halfSpaceSet F →
        (hW : New.LandsIn (X.ηU (fun w ↦ UpperHalfPlane.ofComplex (z w)))
          ((rmHodgeLine X).obj.nonvanishingLocus σ_S)) →
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
        haveI := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
        hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F)
          (rmCardInfinitePlace F) 1
          (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
              (Module.finrank ℚ F))).inv.hom.app ⊤)
            ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
                (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
              ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj V' ⊤
                ((landsIn_iff_preimage_eq_top _ V').mp (fun _ hx ↦
                  (rmHodgeLine X).obj.nonvanishingLocus_le σ_S (hW hx))).ge σ_S))) = det_fn z := by
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  exact exists_localDet_analyticAt_of_family (rmAbelianScheme X) (Module.finrank ℚ F)
    (rmCardInfinitePlace F) X.ηU (fun τ ↦ liftAddObjRM X (X.ηU τ)) X.u (rmZeroSectionEq X) hz₀
    (rmUniformisation_holomorphicAt P he hn hr hr1 i ιO X hz₀ 0)

end LocalDetAnalytic

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
