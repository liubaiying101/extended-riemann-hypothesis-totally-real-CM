module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.AnalyticEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgePullback
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgePowEval
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeSpan
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.GlobalHodgePullback
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorPowEval
public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartHodgeEval
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local Chart Jacobian Determinant Section & Analyticity (`ChartDetAnalytic`)

Constructs near any `z₀ ∈ halfSpaceSet F` a local section `σ_S : Γ((globalHodgeLine S A g).obj, V')`
nonvanishing at `D.η τ₀ ≫ p_U`, whose `hodgeLinePowComplexEval ... 1` pullback on
`chartOpen D (U.ι ''ᵁ (p_U ⁻¹ᵁ W_S))` agrees with a Jacobian determinant `det_fn z` satisfying
`AnalyticAt ℂ det_fn z₀` and `det_fn z₀ ≠ 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section HodgePullbackFamilyDef

/-- Family of abelian schemes over `S` pulled back along `D.η τ ≫ p_U` on `U ⊆ Y`, carrying
complex uniformisations `u τ` jointly holomorphic at `(z₀, 0)` for all `z₀ ∈ halfSpaceSet F`. -/
structure HodgePullbackFamily (F : Type) [Field F] [NumberField F] : Type 2 where
  S : Scheme.{0}
  A : AbelianScheme S
  g : ℕ
  [instSmoothA : SmoothOfRelativeDimension g A.toOver.hom]
  hg : Fintype.card (InfinitePlace F) = g
  Y : Scheme.{0}
  [instIntY : AlgebraicGeometry.IsIntegral Y]
  U : Y.Opens
  [instNonemptyU : Nonempty U]
  sY : Y ⟶ Spec (.of ℂ)
  D : ComplexUniformisationData F Y U sY
  p_U : U.toScheme ⟶ S
  h_add : ∀ τ : HilbertHalfSpace F, New.AddObj (A.baseChange (D.η τ ≫ p_U)).toOver
  u : ∀ τ : HilbertHalfSpace F,
    letI := h_add τ
    Uniformisation (A.baseChange (D.η τ ≫ p_U)).toOver (RMComplexSpace F)
  h0 : ∀ τ : HilbertHalfSpace F,
    (A.baseChange (D.η τ ≫ p_U)).zeroSection = ((u τ).expMap 0).left
  h_u_hol : ∀ z₀ ∈ halfSpaceSet F,
    New.HolomorphicAt
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        ((u τ).expMap q.2).left ≫ Limits.pullback.fst A.toOver.hom (D.η τ ≫ p_U))
      (z₀, 0)

attribute [instance] HodgePullbackFamily.instSmoothA HodgePullbackFamily.instIntY
  HodgePullbackFamily.instNonemptyU

end HodgePullbackFamilyDef

section ChartDetAnalytic

variable {F : Type} [Field F] [NumberField F]

private lemma analyticAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (M : E → Matrix (Fin n) (Fin n) ℂ) {x₀ : E}
    (hM : ∀ i j : Fin n, AnalyticAt ℂ (fun x ↦ M x i j) x₀) :
    AnalyticAt ℂ (fun x ↦ Matrix.det (M x)) x₀ := by
  classical
  have h_eq : (fun x ↦ Matrix.det (M x)) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [h_eq]
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ hM _ _)

lemma landsIn_image_comp {Y : Scheme.{0}} {U : Y.Opens} (e : Spec (.of ℂ) ⟶ U.toScheme)
    (W : U.toScheme.Opens) :
    New.LandsIn (e ≫ U.ι) (U.ι ''ᵁ W) ↔ New.LandsIn e W := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ⟨e x, h hx, rfl⟩⟩
  obtain ⟨y, hyW, hy_eq⟩ := h hx
  rw [Scheme.Hom.comp_apply] at hy_eq
  change e x ∈ W
  rw [← (U.ι.isOpenEmbedding.injective hy_eq)]
  exact hyW

private lemma hodgeLinePullbackModIso_eq_pullback_chart {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {R : Type} [CommRing R]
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

private lemma mem_nonvanishingLocus_of_triv_ne_zero {S : Scheme.{0}} (L : InvertibleSheaf S)
    {V' : S.Opens} (σ : Γ(L.obj, V')) (p₀ : Spec (.of ℂ) ⟶ S) (hV' : ⊤ ≤ p₀ ⁻¹ᵁ V')
    {N : (Spec (.of ℂ)).Modules} (e₀ : (Scheme.Modules.pullback p₀).obj L.obj ≅ N)
    (e₁ : N ≅ 𝟙_ (Spec (.of ℂ)).Modules)
    (hne : e₀.hom.app ⊤ (p₀.pullbackSectionsLE L.obj V' ⊤ hV' σ) ≠ 0) :
    p₀ (IsLocalRing.closedPoint ℂ) ∈ L.obj.nonvanishingLocus σ := by
  let e_triv := e₀ ≪≫ e₁
  let s_top : Γ(Spec (.of ℂ), ⊤) := e_triv.hom.app ⊤ (p₀.pullbackSectionsLE L.obj V' ⊤ hV' σ)
  have hs_triv_ne : s_top ≠ 0 := by
    intro h0
    apply hne
    have hinv := congrArg (e₁.inv.app ⊤) h0
    change e₁.inv.app ⊤ (e₁.hom.app ⊤ (e₀.hom.app ⊤ _)) = e₁.inv.app ⊤ 0 at hinv
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e₁.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, map_zero] at hinv
    exact hinv
  let eℂ : Γ(Spec (.of ℂ), ⊤) ≃+* ℂ := (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv
  have hsℂ_ne : eℂ s_top ≠ 0 := fun h0 ↦ hs_triv_ne (eℂ.map_eq_zero_iff.mp h0)
  have hs_unit : IsUnit s_top := by
    have h := (eℂ.symm.toRingHom.isUnit_map (Ne.isUnit hsℂ_ne))
    change IsUnit (eℂ.symm (eℂ s_top)) at h
    rwa [eℂ.symm_apply_apply] at h
  have h_res_top : ((Scheme.Modules.pullback p₀).obj L.obj).nonvanishingLocus
      (p₀.pullbackSectionsLE L.obj V' ⊤ hV' σ) = ⊤ := by
    rw [← Scheme.Modules.nonvanishingLocus_hom_app e_triv (p₀.pullbackSectionsLE L.obj V' ⊤ hV' σ)]
    erw [Scheme.Modules.nonvanishingLocus_unit]
    exact (Spec (.of ℂ)).basicOpen_of_isUnit hs_unit
  have h_eq : ((Scheme.Modules.pullback p₀).obj L.obj).nonvanishingLocus
      (p₀.pullbackSections L.obj V' σ) = ⊤ := by
    rw [← top_inf_eq (((Scheme.Modules.pullback p₀).obj L.obj).nonvanishingLocus _),
      ← Scheme.Modules.nonvanishingLocus_map (homOfLE hV'), ← Scheme.Hom.pullbackSectionsLE_apply,
      h_res_top]
  have hp_nv : (IsLocalRing.closedPoint ℂ : Spec (.of ℂ)) ∈ p₀ ⁻¹ᵁ L.obj.nonvanishingLocus σ := by
    rw [← Scheme.Hom.nonvanishingLocus_pullbackSections, h_eq]; trivial
  exact hp_nv

theorem exists_chartDet_section_at (F_fam : HodgePullbackFamily F)
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ halfSpaceSet F) :
    ∃ (V' : F_fam.S.Opens) (σ_S : Γ((globalHodgeLine F_fam.S F_fam.A F_fam.g).obj, V'))
      (det_fn : (InfinitePlace F → ℂ) → ℂ),
      (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) ≫ F_fam.p_U)
          (IsLocalRing.closedPoint ℂ) ∈
            (globalHodgeLine F_fam.S F_fam.A F_fam.g).obj.nonvanishingLocus σ_S ∧
      AnalyticAt ℂ det_fn z₀ ∧
      det_fn z₀ ≠ 0 ∧
      ∀ {z : InfinitePlace F → ℂ}
        (hz : z ∈ chartOpen F_fam.D (F_fam.U.ι ''ᵁ (F_fam.p_U ⁻¹ᵁ
          (globalHodgeLine F_fam.S F_fam.A F_fam.g).obj.nonvanishingLocus σ_S))),
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        let _ := F_fam.h_add τ
        have := smooth_baseChange F_fam.A F_fam.g (F_fam.D.η τ ≫ F_fam.p_U)
        hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg 1
          (((ρ_ (hodgeLine ℂ (F_fam.A.baseChange (F_fam.D.η τ ≫ F_fam.p_U)) F_fam.g)).inv.hom.app ⊤)
            ((globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ (F_fam.D.η τ ≫ F_fam.p_U)).hom.app ⊤
              ((F_fam.D.η τ ≫ F_fam.p_U).pullbackSectionsLE
                (globalHodgeLine F_fam.S F_fam.A F_fam.g).obj V' ⊤
                ((landsIn_iff_preimage_eq_top _ V').mp (fun x hx ↦
                  (globalHodgeLine F_fam.S F_fam.A F_fam.g).obj.nonvanishingLocus_le σ_S
                    (show (F_fam.D.η τ ≫ F_fam.p_U) x ∈
                      (globalHodgeLine F_fam.S F_fam.A F_fam.g).obj.nonvanishingLocus σ_S from
                      (landsIn_image_comp (F_fam.D.η τ) _).mp hz.2 hx))).ge σ_S))) = det_fn z := by
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z₀ w)
  let p₀ : Spec (.of ℂ) ⟶ F_fam.S := F_fam.D.η τ₀ ≫ F_fam.p_U; let x₀ : F_fam.S := p₀ (IsLocalRing.closedPoint ℂ)
  obtain ⟨_, ⟨V, hV, rfl⟩, hx₀V, -⟩ :=
    F_fam.S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
  have hV₀ : New.LandsIn p₀ V := landsIn_iff_mem.mpr hx₀V
  let φ₀ : Spec (.of ℂ) ⟶ Spec (.of Γ(F_fam.S, V)) := Spec.map (New.PointFn.evalSection p₀ hV₀)
  have hφ₀ : φ₀ ≫ hV.fromSpec = p₀ := New.PointFn.map_evalSection_fromSpec hV hV₀
  let A_V := F_fam.A.baseChange hV.fromSpec
  have : SmoothOfRelativeDimension F_fam.g A_V.toOver.hom := smooth_baseChange F_fam.A F_fam.g hV.fromSpec
  obtain ⟨_, ⟨U_V_val, hU_V_aff, rfl⟩, hy₀U, -⟩ :=
    A_V.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (A_V.zeroSection (φ₀ (IsLocalRing.closedPoint ℂ)))) isOpen_univ
  let U_V : A_V.toScheme.affineOpens := ⟨U_V_val, hU_V_aff⟩
  let W_V : (Spec (.of Γ(F_fam.S, V))).Opens := A_V.zeroSection ⁻¹ᵁ U_V.val
  have hW_V₀ : New.LandsIn φ₀ W_V := landsIn_iff_mem.mpr hy₀U
  let p_φ₀ := baseChangeLift F_fam.A hV.fromSpec p₀ φ₀ hφ₀; let _ := F_fam.h_add τ₀
  have := smooth_baseChange F_fam.A F_fam.g p₀; have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
  obtain ⟨f₀, hf₀_ne⟩ := exists_chart_wedge_ne_zero A_V F_fam.g U_V φ₀ hW_V₀
    (F_fam.A.baseChange p₀) p_φ₀ (isPullback_baseChangeLift F_fam.A hV.fromSpec p₀ φ₀ hφ₀)
    (zeroSection_baseChangeLift F_fam.A hV.fromSpec p₀ φ₀ hφ₀) F_fam.hg (F_fam.u τ₀) (F_fam.h0 τ₀)
  obtain ⟨σ_S, hσ_S⟩ := transport_open_hodge_section F_fam.A F_fam.g V hV W_V
    (chartHodgeSection Γ(F_fam.S, V) A_V F_fam.g U_V.val f₀)
  let V' : F_fam.S.Opens := hV.fromSpec ''ᵁ W_V
  let M := (globalHodgeLine F_fam.S F_fam.A F_fam.g).obj; let W_S : F_fam.S.Opens := M.nonvanishingLocus σ_S
  have hp₀V' : New.LandsIn p₀ V' := fun x hx ↦ ⟨φ₀ x, hW_V₀ hx, by
    have hxeq := congrArg (fun f : Spec (.of ℂ) ⟶ F_fam.S ↦ f x) hφ₀
    rwa [Scheme.Hom.comp_apply] at hxeq⟩
  have h_top_V' : ⊤ ≤ p₀ ⁻¹ᵁ V' := ((landsIn_iff_preimage_eq_top p₀ V').mp hp₀V').ge
  have hp_eval_ev_ne : hodgeLinePowComplexEval (F_fam.u τ₀) (F_fam.h0 τ₀) F_fam.g F_fam.hg 1
      (((ρ_ (hodgeLine ℂ (F_fam.A.baseChange p₀) F_fam.g)).inv.hom.app ⊤)
        ((globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ p₀).hom.app ⊤
          (p₀.pullbackSectionsLE M V' ⊤ h_top_V' σ_S))) ≠ 0 := by
    have hσ₀ := hσ_S p₀ φ₀ hφ₀ hW_V₀
    dsimp only at hσ₀
    have hcomp := hσ₀.trans (hodgeLinePullbackModIso_eq_pullback_chart F_fam.A F_fam.g hV.fromSpec
      p₀ φ₀ hφ₀ U_V.val f₀ hW_V₀)
    have h1 := congrArg (fun ξ ↦ hodgeLinePowComplexEval (F_fam.u τ₀) (F_fam.h0 τ₀)
      F_fam.g F_fam.hg 1 (((ρ_ (hodgeLine ℂ (F_fam.A.baseChange p₀) F_fam.g)).inv.hom.app ⊤) ξ))
      hcomp
    rw [h1]
    exact hf₀_ne
  have hp_eval_ne : (globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ p₀).hom.app ⊤
      (p₀.pullbackSectionsLE M V' ⊤ h_top_V' σ_S) ≠ 0 := fun h0 ↦
    hp_eval_ev_ne (by rw [h0, map_zero, map_zero])
  have hx₀W_S : x₀ ∈ W_S :=
    mem_nonvanishingLocus_of_triv_ne_zero (globalHodgeLine F_fam.S F_fam.A F_fam.g) σ_S p₀ h_top_V'
      (globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ p₀)
      ((SheafOfModules.isInvertible _).ι.mapIso
        (hodgeLineComplexIso (F_fam.u τ₀) (F_fam.h0 τ₀) F_fam.g F_fam.hg)).symm
      hp_eval_ne
  let j_A : A_V.toScheme ⟶ F_fam.A.toScheme := Limits.pullback.fst F_fam.A.toOver.hom hV.fromSpec
  have : IsOpenImmersion j_A :=
    MorphismProperty.pullback_fst (P := @IsOpenImmersion) _ _ hV.isOpenImmersion_fromSpec
  let U_A : F_fam.A.toScheme.Opens := j_A ''ᵁ U_V.val; let e_A := j_A.isoImage U_V.val
  let f_A : Fin F_fam.g → Γ(F_fam.A.toScheme, U_A) :=
    fun j ↦ (U_A.topIso.hom (e_A.inv.appTop (U_V.val.topIso.inv (f₀ j))))
  let det_fn : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let _ := F_fam.h_add τ
    Matrix.det (Matrix.of fun (i j : Fin F_fam.g) ↦
      fderiv ℂ (fun y : RMComplexSpace F ↦
        ofSection (f_A j) (.of ℂ) (((F_fam.u τ).expMap y).left ≫
          Limits.pullback.fst F_fam.A.toOver.hom (F_fam.D.η τ ≫ F_fam.p_U)))
        0 (Pi.single ((Fintype.equivFinOfCardEq F_fam.hg).symm i) 1))
  have hf_A_an (j : Fin F_fam.g) :
      AnalyticAt ℂ (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        let _ := F_fam.h_add τ
        ofSection (f_A j) (.of ℂ) (((F_fam.u τ).expMap q.2).left ≫
          Limits.pullback.fst F_fam.A.toOver.hom (F_fam.D.η τ ≫ F_fam.p_U))) (z₀, 0) := by
    have hlands : New.LandsIn
        (((F_fam.u τ₀).expMap 0).left ≫ Limits.pullback.fst F_fam.A.toOver.hom p₀) U_A := by
      have hfac : ((F_fam.u τ₀).expMap 0).left ≫ Limits.pullback.fst F_fam.A.toOver.hom p₀ =
          (F_fam.A.baseChange p₀).zeroSection ≫ p_φ₀ ≫ j_A := by
        have hp : p_φ₀ ≫ j_A = Limits.pullback.fst F_fam.A.toOver.hom p₀ :=
          Limits.pullback.lift_fst _ _ _
        dsimp only [p₀] at hp ⊢
        rw [← F_fam.h0 τ₀, ← hp, ← Category.assoc, zeroSection_baseChangeLift]
      rw [hfac, ← Category.assoc, zeroSection_baseChangeLift, Category.assoc]
      refine fun x hx ↦ ⟨A_V.zeroSection (φ₀ x), hW_V₀ hx, ?_⟩
      change (φ₀ ≫ A_V.zeroSection ≫ j_A) x = j_A (A_V.zeroSection (φ₀ x))
      simp only [Scheme.Hom.comp_apply]
    exact (F_fam.h_u_hol z₀ hz₀ (PointFn.isRegularOn_ofSection (f_A j)) hlands).2
  have hdet_an : AnalyticAt ℂ det_fn z₀ := by
    refine analyticAt_matrix_det _ fun i j ↦ ?_
    let G : (InfinitePlace F → ℂ) × RMComplexSpace F → ℂ := fun q ↦
      let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
      let _ := F_fam.h_add τ
      ofSection (f_A j) (.of ℂ) (((F_fam.u τ).expMap q.2).left ≫
        Limits.pullback.fst F_fam.A.toOver.hom (F_fam.D.η τ ≫ F_fam.p_U))
    have hGf : AnalyticAt ℂ (fderiv ℂ G) (z₀, 0) := (hf_A_an j).fderiv
    have h_z0 : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦ (z, (0 : RMComplexSpace F))) z₀ :=
      analyticAt_id.prod analyticAt_const
    let v : RMComplexSpace F := Pi.single ((Fintype.equivFinOfCardEq F_fam.hg).symm i) 1
    let eval_v : ((InfinitePlace F → ℂ) × RMComplexSpace F →L[ℂ] ℂ) →L[ℂ] ℂ :=
      ContinuousLinearMap.apply ℂ ℂ ((0 : InfinitePlace F → ℂ), v)
    have h_ev : AnalyticAt ℂ (fun z : InfinitePlace F → ℂ ↦ fderiv ℂ G (z, 0) (0, v)) z₀ :=
      (eval_v.analyticAt _).comp (hGf.comp_of_eq h_z0 rfl)
    refine h_ev.congr ?_
    have hnear : ∀ᶠ q in 𝓝 (z₀, (0 : RMComplexSpace F)), AnalyticAt ℂ G q :=
      (hf_A_an j).eventually_analyticAt
    filter_upwards [h_z0.continuousAt.eventually hnear] with z hz_an
    have hGz : DifferentiableAt ℂ G (z, 0) := hz_an.differentiableAt
    have h_inr : HasFDerivAt (fun y : RMComplexSpace F ↦ (z, y))
        (ContinuousLinearMap.inr ℂ (InfinitePlace F → ℂ) (RMComplexSpace F)) 0 :=
      (hasFDerivAt_const (𝕜 := ℂ) z (0 : RMComplexSpace F)).prodMk (hasFDerivAt_id (0 : RMComplexSpace F))
    have hcomp := (hGz.hasFDerivAt.comp 0 h_inr).fderiv
    change fderiv ℂ G (z, 0) (ContinuousLinearMap.inr ℂ (InfinitePlace F → ℂ) (RMComplexSpace F) v) =
      fderiv ℂ (G ∘ Prod.mk z) 0 v
    rw [hcomp]; rfl
  have hev_all : ∀ {z : InfinitePlace F → ℂ}
      (hz : z ∈ chartOpen F_fam.D (F_fam.U.ι ''ᵁ (F_fam.p_U ⁻¹ᵁ W_S))),
      let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      let _ := F_fam.h_add τ; have := smooth_baseChange F_fam.A F_fam.g (F_fam.D.η τ ≫ F_fam.p_U)
      hodgeLinePowComplexEval (F_fam.u τ) (F_fam.h0 τ) F_fam.g F_fam.hg 1
        (((ρ_ (hodgeLine ℂ (F_fam.A.baseChange (F_fam.D.η τ ≫ F_fam.p_U)) F_fam.g)).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ (F_fam.D.η τ ≫ F_fam.p_U)).hom.app ⊤
            ((F_fam.D.η τ ≫ F_fam.p_U).pullbackSectionsLE M V' ⊤
              ((landsIn_iff_preimage_eq_top _ V').mp (fun x hx ↦ M.nonvanishingLocus_le σ_S
                (show (F_fam.D.η τ ≫ F_fam.p_U) x ∈ M.nonvanishingLocus σ_S from
                  (landsIn_image_comp (F_fam.D.η τ) _).mp hz.2 hx))).ge σ_S))) = det_fn z := by
    intro z hz; dsimp only
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let _ := F_fam.h_add τ; have := smooth_baseChange F_fam.A F_fam.g (F_fam.D.η τ ≫ F_fam.p_U)
    have hV' : New.LandsIn (F_fam.D.η τ ≫ F_fam.p_U) V' := fun x hx ↦
      M.nonvanishingLocus_le σ_S (show (F_fam.D.η τ ≫ F_fam.p_U) x ∈ M.nonvanishingLocus σ_S from
        (landsIn_image_comp (F_fam.D.η τ) _).mp hz.2 hx)
    let p_τ := F_fam.D.η τ ≫ F_fam.p_U
    have hV_τ : New.LandsIn p_τ V := fun x hx ↦ by
      obtain ⟨w, _, hw⟩ := hV' hx; change p_τ x ∈ V
      rw [← hw, ← SetLike.mem_coe, ← hV.range_fromSpec]; exact ⟨w, rfl⟩
    let φ_τ : Spec (.of ℂ) ⟶ Spec (.of Γ(F_fam.S, V)) := Spec.map (New.PointFn.evalSection p_τ hV_τ)
    have hφ_τ : φ_τ ≫ hV.fromSpec = p_τ := New.PointFn.map_evalSection_fromSpec hV hV_τ
    have hW_V_τ : New.LandsIn φ_τ W_V := fun x hx ↦ by
      obtain ⟨w, hw, hw_eq⟩ := hV' hx
      have hweq : hV.fromSpec w = hV.fromSpec (φ_τ x) := by
        have h2 := congrArg (fun f : Spec (.of ℂ) ⟶ F_fam.S ↦ f x) hφ_τ
        rw [Scheme.Hom.comp_apply] at h2; exact hw_eq.trans h2.symm
      change φ_τ x ∈ W_V; rw [← hV.isOpenImmersion_fromSpec.base_open.injective hweq]; exact hw
    let p_φ := baseChangeLift F_fam.A hV.fromSpec p_τ φ_τ hφ_τ
    have hσ' : (globalHodgeLinePullbackModIso F_fam.S F_fam.A F_fam.g ℂ p_τ).hom.app ⊤
        (p_τ.pullbackSectionsLE M V' ⊤ ((landsIn_iff_preimage_eq_top p_τ V').mp hV').ge σ_S) =
        hodgeAlternatingWedge (F_fam.A.baseChange p_τ) F_fam.g fun j ↦
          (cotangentAtZero (F_fam.A.baseChange p_τ)).presheaf.map
            (eqToHom ((landsIn_iff_preimage_eq_top (F_fam.A.baseChange p_τ).zeroSection
              (p_φ ⁻¹ᵁ U_V.val)).mp (by
                rwa [New.landsIn_preimage, zeroSection_baseChangeLift, ← New.landsIn_preimage])).symm).op
            (cotangentPullbackD (F_fam.A.baseChange p_τ) (p_φ ⁻¹ᵁ U_V.val)
              (p_φ.app U_V.val (f₀ j))) := by
      have h0 := hσ_S p_τ φ_τ hφ_τ hW_V_τ
      dsimp only at h0
      exact h0.trans (hodgeLinePullbackModIso_eq_pullback_chart F_fam.A F_fam.g hV.fromSpec
        p_τ φ_τ hφ_τ U_V.val f₀ hW_V_τ)
    rw [hσ', hodgeLinePowComplexEval_hodgeAlternatingWedge]
    dsimp only [det_fn, p_τ]
    refine congrArg Matrix.det (congrArg Matrix.of (funext fun i ↦ funext fun j ↦ ?_))
    have hW_pφ : New.LandsIn (F_fam.A.baseChange (F_fam.D.η τ ≫ F_fam.p_U)).zeroSection
        (p_φ ⁻¹ᵁ U_V.val) := by
      change New.LandsIn (F_fam.A.baseChange p_τ).zeroSection (p_φ ⁻¹ᵁ U_V.val)
      rwa [New.landsIn_preimage, zeroSection_baseChangeLift]
    rw [uniformisationCotangentHom_chart_pullback_eq_fderiv (hW := hW_pφ)
      (hB_top := (landsIn_iff_preimage_eq_top _ _).mp hW_pφ)]
    refine congrArg (fun φ : RMComplexSpace F →L[ℂ] ℂ ↦
      φ (Pi.single ((Fintype.equivFinOfCardEq F_fam.hg).symm i) 1)) (Filter.EventuallyEq.fderiv_eq ?_)
    have h0_in : New.LandsIn ((F_fam.u τ).expMap 0).left (p_φ ⁻¹ᵁ U_V.val) := by
      rw [← F_fam.h0 τ]; exact hW_pφ
    have hnear : ∀ᶠ y in 𝓝 (0 : RMComplexSpace F),
        New.LandsIn ((F_fam.u τ).expMap y).left (p_φ ⁻¹ᵁ U_V.val) :=
      ((F_fam.u τ).immersive 0).1 (PointFn.isRegularOn_ofSection (p_φ.app U_V.val (f₀ j))) h0_in |>.1
    filter_upwards [hnear] with y hy
    have h_app_eq : ofSection (p_φ.app U_V.val (f₀ j)) (.of ℂ) ((F_fam.u τ).expMap y).left =
        ofSection (f₀ j) (.of ℂ) (((F_fam.u τ).expMap y).left ≫ p_φ) := by
      have h1 := toSpecℂ_ofSection ((F_fam.u τ).expMap y).left hy (p_φ.app U_V.val (f₀ j))
      have h2 := toSpecℂ_ofSection (((F_fam.u τ).expMap y).left ≫ p_φ) (New.landsIn_preimage.mp hy) (f₀ j)
      rw [Scheme.Hom.comp_app] at h2
      have h_eq' : toSpecℂ (((F_fam.u τ).expMap y).left ⁻¹ᵁ (p_φ ⁻¹ᵁ U_V.val))
            (ofSection (p_φ.app U_V.val (f₀ j)) (.of ℂ) ((F_fam.u τ).expMap y).left) =
          toSpecℂ (((F_fam.u τ).expMap y).left ⁻¹ᵁ (p_φ ⁻¹ᵁ U_V.val))
            (ofSection (f₀ j) (.of ℂ) (((F_fam.u τ).expMap y).left ≫ p_φ)) :=
        h1.trans (by exact h2.symm)
      rw [(landsIn_iff_preimage_eq_top _ _).mp hy] at h_eq'
      simpa only [fromSpecℂTop_toSpecℂ] using congrArg fromSpecℂTop h_eq'
    rw [h_app_eq]
    have hyU : New.LandsIn (((F_fam.u τ).expMap y).left ≫ p_φ) U_V.val := New.landsIn_preimage.mp hy
    obtain ⟨tU, htU⟩ := hyU.exists_lift
    have hpt : ((F_fam.u τ).expMap y).left ≫ Limits.pullback.fst F_fam.A.toOver.hom (F_fam.D.η τ ≫ F_fam.p_U) =
        (tU ≫ e_A.hom) ≫ U_A.ι := by
      have hp : p_φ ≫ j_A = Limits.pullback.fst F_fam.A.toOver.hom (F_fam.D.η τ ≫ F_fam.p_U) := by
        dsimp only [p_φ, baseChangeLift, j_A, p_τ]; exact Limits.pullback.lift_fst _ _ _
      rw [← hp, ← Category.assoc, ← htU, Category.assoc, Category.assoc, ← Scheme.Hom.isoImage_inv_ι, ← Category.assoc]
      change tU ≫ (U_V.val.ι ≫ j_A) = tU ≫ (e_A.hom ≫ e_A.inv) ≫ (U_V.val.ι ≫ j_A)
      rw [Iso.hom_inv_id, Category.id_comp]
    change _ = ofSection (f_A j) (.of ℂ) (((F_fam.u (fun w ↦ UpperHalfPlane.ofComplex (z w))).expMap y).left ≫
      Limits.pullback.fst F_fam.A.toOver.hom (F_fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≫ F_fam.p_U))
    rw [show (fun w ↦ UpperHalfPlane.ofComplex (z w)) = τ from rfl, hpt, New.PointFn.ofSection_topIso_hom,
      New.PointFn.ofSection_appTop, Category.assoc, Iso.hom_inv_id, Category.comp_id, ← New.PointFn.ofSection_topIso_hom,
      show U_V.val.topIso.hom (U_V.val.topIso.inv (f₀ j)) = f₀ j from ConcreteCategory.congr_hom U_V.val.topIso.inv_hom_id (f₀ j), htU]
  have hz₀_mem : z₀ ∈ chartOpen F_fam.D (F_fam.U.ι ''ᵁ (F_fam.p_U ⁻¹ᵁ W_S)) := ⟨hz₀, by
    change New.LandsIn (F_fam.D.η τ₀ ≫ F_fam.U.ι) (F_fam.U.ι ''ᵁ (F_fam.p_U ⁻¹ᵁ W_S))
    exact (landsIn_image_comp (F_fam.D.η τ₀) (F_fam.p_U ⁻¹ᵁ W_S)).mpr
      (landsIn_iff_mem.mpr (by change p₀ (IsLocalRing.closedPoint ℂ) ∈ W_S; exact hx₀W_S))⟩
  exact ⟨V', σ_S, det_fn, hx₀W_S, hdet_an, (hev_all hz₀_mem).symm ▸ hp_eval_ev_ne, hev_all⟩

end ChartDetAnalytic

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
