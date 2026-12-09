module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.FiberEval
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Complex Hodge Frame Evaluation on Open Charts & Global Sections (`ComplexHodgeAnalytic`)

1. `hodgePointEval`: pointwise complex Hodge-frame evaluation of `s : Γ(H.ℒ.obj, W)` at `z ∈ chartOpen H.fam.D W`.
2. `hodgeEvalOpen`: `AddMonoidHom` `Γ(H.ℒ.obj, W) →+ HolomorphicOnOpen F (chartOpen H.fam.D W)`.
3. `hodgeEvalOpen_smul`, `hodgeEvalOpen_map`, `hodgeEvalOpen_ne_zero_of_le_nonvanishingLocus`:
   `evChartOpenRing`-linearity, restriction compatibility, and nonvanishing over `nonvanishingLocus`.
4. `hodgeEval`: `ℂ`-linear evaluation `Γ(H.ℒ.obj, ⊤) →ₗ[ℂ] HolomorphicHalfSpaceRing F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section GlobalHodgeAnalytic

variable {F : Type} [Field F] [NumberField F]

lemma chartOpen_landsIn {Y : Scheme.{0}} {U : Y.Opens} {sY : Y ⟶ Spec (.of ℂ)}
    (D : ComplexUniformisationData F Y U sY) {W : Y.Opens}
    {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen D W) :
    New.LandsIn (D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) (U.ι ⁻¹ᵁ W) :=
  fun _ hx ↦ hz.2 hx

lemma chartOpen_mono {Y : Scheme.{0}} {U : Y.Opens} {sY : Y ⟶ Spec (.of ℂ)}
    (D : ComplexUniformisationData F Y U sY) {W₁ W₂ : Y.Opens} (hle : W₁ ≤ W₂)
    {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen D W₁) :
    z ∈ chartOpen D W₂ :=
  ⟨hz.1, fun _ hx ↦ hle (hz.2 hx)⟩

/-- Pointwise complex Hodge-frame evaluation of `s : Γ(H.ℒ.obj, W)` at `z ∈ chartOpen H.fam.D W`. -/
def hodgePointEval (H : HodgeSectionFamily F) {W : H.fam.Y.Opens} (s : Γ(H.ℒ.obj, W))
    {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen H.fam.D W) : ℂ :=
  hodgePullbackFiberEval H.fam H.k (chartOpen_landsIn H.fam.D hz)
    (H.eU.hom.app (H.fam.U.ι ⁻¹ᵁ W) (H.fam.U.ι.pullbackSections H.ℒ.obj W s))

lemma hodgePointEval_smul (H : HodgeSectionFamily F) {W : H.fam.Y.Opens}
    (a : Γ(H.fam.Y, W)) (s : Γ(H.ℒ.obj, W)) {z : InfinitePlace F → ℂ}
    (hz : z ∈ chartOpen H.fam.D W) :
    hodgePointEval H (a • s) hz =
      ofSection a (.of ℂ) (H.fam.D.family z) * hodgePointEval H s hz := by
  dsimp only [hodgePointEval]
  have h_ps : H.fam.U.ι.pullbackSections H.ℒ.obj W (a • s) =
      (H.fam.U.ι.app W).hom a • H.fam.U.ι.pullbackSections H.ℒ.obj W s :=
    (H.fam.U.ι.pullbackSections H.ℒ.obj W).map_smulₛₗ a s
  have h_app : H.eU.hom.app (H.fam.U.ι ⁻¹ᵁ W)
        ((H.fam.U.ι.app W).hom a • H.fam.U.ι.pullbackSections H.ℒ.obj W s) =
      (H.fam.U.ι.app W).hom a •
        H.eU.hom.app (H.fam.U.ι ⁻¹ᵁ W) (H.fam.U.ι.pullbackSections H.ℒ.obj W s) :=
    H.eU.hom.app_smul ((H.fam.U.ι.app W).hom a) _
  rw [h_ps, h_app, hodgePullbackFiberEval_smul]
  let ηz := H.fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))
  have h1 := toSpecℂ_ofSection ηz (chartOpen_landsIn H.fam.D hz) ((H.fam.U.ι.app W).hom a)
  have h2 := toSpecℂ_ofSection (H.fam.D.family z) hz.2 a
  rw [show H.fam.D.family z = ηz ≫ H.fam.U.ι from rfl, Scheme.Hom.comp_app] at h2
  have h_top := (landsIn_iff_preimage_eq_top _ _).mp (chartOpen_landsIn H.fam.D hz)
  have heq : toSpecℂ ⊤ (ofSection ((H.fam.U.ι.app W).hom a) (.of ℂ) ηz) =
      toSpecℂ ⊤ (ofSection a (.of ℂ) (H.fam.D.family z)) := by
    rw [← h_top]
    exact h1.trans h2.symm
  have hsc := congrArg fromSpecℂTop heq
  rw [fromSpecℂTop_toSpecℂ, fromSpecℂTop_toSpecℂ] at hsc
  exact congrArg (· * _) hsc

private lemma modIso_inv_hom_app_apply {Y : Scheme.{0}} {M₁ M₂ : InvertibleSheaf Y}
    (e : M₁ ≅ M₂) (V : Y.Opens) (x : Γ(M₁.obj, V)) :
    e.inv.hom.app V (e.hom.hom.app V x) = x := by
  have hcomp : e.hom.hom ≫ e.inv.hom = 𝟙 M₁.obj := congrArg (·.hom) e.hom_inv_id
  have happ := congrArg (fun φ : M₁.obj ⟶ M₁.obj ↦ φ.app V x) hcomp
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using happ

/-- Holomorphic chart evaluation `Γ(H.ℒ.obj, W) →+ HolomorphicOnOpen F (chartOpen H.fam.D W)`. -/
def hodgeEvalOpen (H : HodgeSectionFamily F) (W : H.fam.Y.Opens) :
    Γ(H.ℒ.obj, W) →+ HolomorphicOnOpen F (chartOpen H.fam.D W) where
  toFun s := ⟨fun z ↦ hodgePointEval H s z.2, fun z₀ hz₀ ↦ by
    obtain ⟨V', σ_S, det_fn, hx₀W_S, hdet_an, _, hev_all⟩ :=
      exists_chartDet_section_at H.fam hz₀.1
    let L_S := globalHodgeLine H.fam.S H.fam.A H.fam.g
    let W_S := L_S.obj.nonvanishingLocus σ_S
    let W_U : H.fam.U.toScheme.Opens := (H.fam.U.ι ⁻¹ᵁ W) ⊓ (H.fam.p_U ⁻¹ᵁ W_S)
    let W_loc : H.fam.Y.Opens := H.fam.U.ι ''ᵁ W_U
    have hz₀_loc : z₀ ∈ chartOpen H.fam.D W_loc := by
      refine ⟨hz₀.1, (landsIn_image_comp _ _).mpr fun x hx ↦ ⟨?_, ?_⟩⟩
      · exact chartOpen_landsIn H.fam.D hz₀ hx
      · change (H.fam.D.η _ ≫ H.fam.p_U) x ∈ W_S
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        exact hx₀W_S
    let mU := monoidalTensorPowIso (InvertibleSheaf.pullback H.fam.p_U) L_S H.k
    let iWU : W_U ⟶ H.fam.U.ι ⁻¹ᵁ W := homOfLE inf_le_left
    let t_loc : Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback H.fam.p_U).obj L_S) H.k).obj, W_U) :=
      mU.hom.hom.app W_U (((Scheme.Modules.pullback H.fam.p_U).obj
        (globalHodgeLinePow H.fam.S H.fam.A H.fam.g H.k).obj).presheaf.map iWU.op
        (H.eU.hom.app (H.fam.U.ι ⁻¹ᵁ W) (H.fam.U.ι.pullbackSections H.ℒ.obj W s)))
    let σ_U : Γ(((InvertibleSheaf.pullback H.fam.p_U).obj L_S).obj, H.fam.p_U ⁻¹ᵁ V') :=
      H.fam.p_U.pullbackSections L_S.obj V' σ_S
    have hW_U_nv : W_U ≤ ((InvertibleSheaf.pullback H.fam.p_U).obj L_S).obj.nonvanishingLocus σ_U := by
      change W_U ≤ ((Scheme.Modules.pullback H.fam.p_U).obj L_S.obj).nonvanishingLocus σ_U
      rw [Scheme.Hom.nonvanishingLocus_pullbackSections]
      exact inf_le_right
    obtain ⟨a_U, ha_U⟩ := exists_smul_sectionTensorPow ((InvertibleSheaf.pullback H.fam.p_U).obj L_S)
      σ_U hW_U_nv H.k t_loc
    have h_res_eq : ((Scheme.Modules.pullback H.fam.p_U).obj
          (globalHodgeLinePow H.fam.S H.fam.A H.fam.g H.k).obj).presheaf.map iWU.op
          (H.eU.hom.app (H.fam.U.ι ⁻¹ᵁ W) (H.fam.U.ι.pullbackSections H.ℒ.obj W s)) =
        mU.inv.hom.app W_U (a_U • sectionTensorPow ((InvertibleSheaf.pullback H.fam.p_U).obj L_S) H.k
          (((InvertibleSheaf.pullback H.fam.p_U).obj L_S).obj.presheaf.map
            (homOfLE (hW_U_nv.trans (((InvertibleSheaf.pullback H.fam.p_U).obj L_S).obj.nonvanishingLocus_le σ_U))).op
            σ_U)) := by
      have h1 := congrArg (mU.inv.hom.app W_U) ha_U
      dsimp only [t_loc] at h1
      let x₀ : Γ(((InvertibleSheaf.pullback H.fam.p_U).obj (TauCeti.tensorPow L_S H.k)).obj, W_U) :=
        ((Scheme.Modules.pullback H.fam.p_U).obj
          (globalHodgeLinePow H.fam.S H.fam.A H.fam.g H.k).obj).presheaf.map iWU.op
          (H.eU.hom.app (H.fam.U.ι ⁻¹ᵁ W) (H.fam.U.ι.pullbackSections H.ℒ.obj W s))
      exact (modIso_inv_hom_app_apply mU W_U x₀).symm.trans h1
    let e_loc := H.fam.U.ι.isoImage W_U
    let a_Y : Γ(H.fam.Y, W_loc) := W_loc.topIso.hom (e_loc.inv.appTop (W_U.topIso.inv a_U))
    have h_ev_loc : ∀ z ∈ chartOpen H.fam.D W_loc,
        extendZero F (chartOpen H.fam.D W) (fun u ↦ hodgePointEval H s u.2) z =
          ofSection a_Y (.of ℂ) (H.fam.D.family z) * (det_fn z) ^ H.k := by
      intro z hz_loc
      have hz_W : z ∈ chartOpen H.fam.D W := ⟨hz_loc.1, fun x hx ↦ by
        obtain ⟨y, hyU, hy_eq⟩ := hz_loc.2 hx
        change (H.fam.D.family z) x ∈ W
        rw [← hy_eq]
        exact (inf_le_left (a := H.fam.U.ι ⁻¹ᵁ W) (b := H.fam.p_U ⁻¹ᵁ W_S)) hyU⟩
      have hz_S : z ∈ chartOpen H.fam.D (H.fam.U.ι ''ᵁ (H.fam.p_U ⁻¹ᵁ W_S)) :=
        ⟨hz_loc.1, (landsIn_image_comp _ _).mpr fun x hx ↦ ((landsIn_image_comp _ _).mp hz_loc.2 hx).2⟩
      rw [extendZero_apply_of_mem (chartOpen H.fam.D W) hz_W]
      have hz_U : New.LandsIn (H.fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) W_U :=
        (landsIn_image_comp _ _).mp hz_loc.2
      dsimp only [hodgePointEval]
      rw [← hodgePullbackFiberEval_map H.fam H.k iWU hz_U (chartOpen_landsIn H.fam.D hz_W),
        h_res_eq, mU.inv.hom.app_smul]
      erw [hodgePullbackFiberEval_smul]
      have ha_eq : ofSection a_U (.of ℂ) (H.fam.D.η (fun w ↦ UpperHalfPlane.ofComplex (z w))) =
          ofSection a_Y (.of ℂ) (H.fam.D.family z) := by
        obtain ⟨tU, htU⟩ := hz_U.exists_lift
        have hfac : H.fam.D.family z = (tU ≫ e_loc.hom) ≫ W_loc.ι := by
          change H.fam.D.η _ ≫ H.fam.U.ι = _
          rw [← htU, Category.assoc, ← Scheme.Hom.isoImage_inv_ι, ← Category.assoc]
          change tU ≫ (W_U.ι ≫ H.fam.U.ι) = tU ≫ (e_loc.hom ≫ e_loc.inv) ≫ (W_U.ι ≫ H.fam.U.ι)
          rw [Iso.hom_inv_id, Category.id_comp]
        rw [hfac, New.PointFn.ofSection_topIso_hom, New.PointFn.ofSection_appTop, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, ← New.PointFn.ofSection_topIso_hom,
          show W_U.topIso.hom (W_U.topIso.inv a_U) = a_U from
            ConcreteCategory.congr_hom W_U.topIso.inv_hom_id a_U, htU]
      rw [ha_eq]
      congr 1
      have h_map_pb : ((InvertibleSheaf.pullback H.fam.p_U).obj L_S).obj.presheaf.map
          (homOfLE (hW_U_nv.trans (((InvertibleSheaf.pullback H.fam.p_U).obj L_S).obj.nonvanishingLocus_le σ_U))).op
          σ_U =
          H.fam.p_U.pullbackSectionsLE L_S.obj V' W_U
            (inf_le_right.trans fun _ h ↦ L_S.obj.nonvanishingLocus_le σ_S h) σ_S := by
        dsimp only [σ_U]
        rw [← Scheme.Hom.pullbackSectionsLE_self H.fam.p_U L_S.obj V' σ_S]
        erw [Scheme.Hom.presheaf_map_pullbackSectionsLE]
        rfl
      rw [h_map_pb, monoidal_pullbackComp_sectionTensorPow H.fam H.k
        (inf_le_right.trans fun _ h ↦ L_S.obj.nonvanishingLocus_le σ_S h) σ_S hz_U]
      congr 1
      dsimp only [L_S]
      exact hev_all hz_S
    have ha_an : AnalyticAt ℂ (fun z ↦ ofSection a_Y (.of ℂ) (H.fam.D.family z)) z₀ :=
      (H.fam.D.h_hol z₀ hz₀.1 (PointFn.isRegularOn_ofSection a_Y) hz₀_loc.2).2
    have hprod_diff : DifferentiableAt ℂ
        (fun z ↦ ofSection a_Y (.of ℂ) (H.fam.D.family z) * (det_fn z) ^ H.k) z₀ :=
      (ha_an.mul (hdet_an.pow H.k)).differentiableAt
    exact hprod_diff.differentiableWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem
        (mem_nhdsWithin_of_mem_nhds ((isOpen_chartOpen H.fam.D W_loc).mem_nhds hz₀_loc)) h_ev_loc)
      (h_ev_loc z₀ hz₀_loc)⟩
  map_zero' := by
    ext z hz
    rw [HolomorphicOnOpen.eval_zero]
    change hodgePointEval H 0 hz = 0
    dsimp only [hodgePointEval, hodgePullbackFiberEval]
    rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
  map_add' s₁ s₂ := by
    ext z hz
    change hodgePointEval H (s₁ + s₂) hz = hodgePointEval H s₁ hz + hodgePointEval H s₂ hz
    dsimp only [hodgePointEval]
    rw [map_add, map_add, hodgePullbackFiberEval_add]

@[simp]
lemma hodgeEvalOpen_eval (H : HodgeSectionFamily F) {W : H.fam.Y.Opens} (s : Γ(H.ℒ.obj, W))
    {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen H.fam.D W) :
    (hodgeEvalOpen H W s).eval hz = hodgePointEval H s hz := rfl

lemma hodgeEvalOpen_smul (H : HodgeSectionFamily F) {W : H.fam.Y.Opens}
    (a : Γ(H.fam.Y, W)) (s : Γ(H.ℒ.obj, W)) :
    hodgeEvalOpen H W (a • s) = evChartOpenRing H.fam.D W a * hodgeEvalOpen H W s := by
  ext z hz
  rw [hodgeEvalOpen_eval, HolomorphicOnOpen.eval_mul, hodgeEvalOpen_eval]
  exact hodgePointEval_smul H a s hz

lemma hodgeEvalOpen_map (H : HodgeSectionFamily F) {W₁ W₂ : H.fam.Y.Opens} (i : W₁ ⟶ W₂)
    (s : Γ(H.ℒ.obj, W₂)) {z : InfinitePlace F → ℂ} (hz₁ : z ∈ chartOpen H.fam.D W₁) :
    (hodgeEvalOpen H W₁ (H.ℒ.obj.presheaf.map i.op s)).eval hz₁ =
      (hodgeEvalOpen H W₂ s).eval (chartOpen_mono H.fam.D i.le hz₁) := by
  rw [hodgeEvalOpen_eval, hodgeEvalOpen_eval]
  dsimp only [hodgePointEval]
  rw [← H.fam.U.ι.pullbackSections_restrict H.ℒ.obj W₂ i s, H.eU.hom.naturality_apply]
  exact hodgePullbackFiberEval_map H.fam H.k ((TopologicalSpace.Opens.map H.fam.U.ι.base).map i)
    (chartOpen_landsIn H.fam.D hz₁) (chartOpen_landsIn H.fam.D (chartOpen_mono H.fam.D i.le hz₁)) _

lemma hodgeEvalOpen_ne_zero_of_le_nonvanishingLocus (H : HodgeSectionFamily F) {W : H.fam.Y.Opens}
    (s : Γ(H.ℒ.obj, W)) (h_nv : W ≤ H.ℒ.obj.nonvanishingLocus s) {z : InfinitePlace F → ℂ}
    (hz : z ∈ chartOpen H.fam.D W) :
    (hodgeEvalOpen H W s).eval hz ≠ 0 := by
  rw [hodgeEvalOpen_eval]
  dsimp only [hodgePointEval]
  refine hodgePullbackFiberEval_ne_zero_of_le_nonvanishingLocus H.fam H.k _ ?_
    (chartOpen_landsIn H.fam.D hz)
  rw [Scheme.Modules.nonvanishingLocus_hom_app H.eU (H.fam.U.ι.pullbackSections H.ℒ.obj W s),
    Scheme.Hom.nonvanishingLocus_pullbackSections]
  exact Set.preimage_mono h_nv

/-- Global `ℂ`-linear Hodge-frame evaluation `Γ(H.ℒ.obj, ⊤) →ₗ[ℂ] HolomorphicHalfSpaceRing F`. -/
def hodgeEval (H : HodgeSectionFamily F)
    [Module ℂ Γ(H.ℒ.obj, ⊤)]
    (hMod : letI : H.fam.Y.Over (Spec (.of ℂ)) := ⟨H.fam.sY⟩
      ∀ (c : ℂ) (s : Γ(H.ℒ.obj, ⊤)),
        c • s = ((H.fam.Y.baseRingToStructurePresheaf ℂ).app (op ⊤)).hom c • s) :
    Γ(H.ℒ.obj, ⊤) →ₗ[ℂ] HolomorphicHalfSpaceRing F where
  toFun s := ⟨fun τ ↦ (hodgeEvalOpen H ⊤ s).eval
      ((chartOpen_top H.fam.D).symm.subset fun w ↦ (τ w).im_pos), by
    intro z₀ hz₀
    have hf := ((hodgeEvalOpen H ⊤ s).2 z₀ ((chartOpen_top H.fam.D).symm.subset hz₀)).mono
      (chartOpen_top H.fam.D).ge
    refine hf.congr (fun w hw ↦ ?_) ?_
    · have hcoe : (fun p ↦ (UpperHalfPlane.ofComplex (w p) : ℂ)) = w :=
        funext fun p ↦ by rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hw p)]
      have hw' : (fun p ↦ (UpperHalfPlane.ofComplex (w p) : ℂ)) ∈ chartOpen H.fam.D ⊤ := by
        rw [hcoe, chartOpen_top H.fam.D]; exact hw
      rw [extendZero_apply_of_mem _ ((chartOpen_top H.fam.D).symm.subset hw)]
      change (hodgeEvalOpen H ⊤ s).eval hw' = (hodgeEvalOpen H ⊤ s).eval _
      congr 1
    · have hcoe : (fun p ↦ (UpperHalfPlane.ofComplex (z₀ p) : ℂ)) = z₀ :=
        funext fun p ↦ by rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz₀ p)]
      rw [extendZero_apply_of_mem _ ((chartOpen_top H.fam.D).symm.subset hz₀)]
      change (hodgeEvalOpen H ⊤ s).eval _ = (hodgeEvalOpen H ⊤ s).eval _
      congr 1⟩
  map_add' s₁ s₂ := Subtype.ext <| funext fun τ ↦ by
    change (hodgeEvalOpen H ⊤ (s₁ + s₂)).eval _ =
      (hodgeEvalOpen H ⊤ s₁).eval _ + (hodgeEvalOpen H ⊤ s₂).eval _
    rw [map_add, HolomorphicOnOpen.eval_add]
  map_smul' c s := Subtype.ext <| funext fun τ ↦ by
    let z : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
    have hz_top : z ∈ chartOpen H.fam.D ⊤ :=
      (chartOpen_top H.fam.D).symm.subset fun w ↦ (τ w).im_pos
    change (hodgeEvalOpen H ⊤ (c • s)).eval hz_top = c * (hodgeEvalOpen H ⊤ s).eval hz_top
    let _ : H.fam.Y.Over (Spec (.of ℂ)) := ⟨H.fam.sY⟩
    rw [hMod c s, hodgeEvalOpen_smul, HolomorphicOnOpen.eval_mul]
    exact congrArg (· * _) (H.fam.D.algebraMap_eval ⊤ c hz_top)

end GlobalHodgeAnalytic

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
