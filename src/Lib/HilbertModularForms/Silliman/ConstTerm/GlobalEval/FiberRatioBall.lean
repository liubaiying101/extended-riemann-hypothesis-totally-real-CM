module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberRatioOpenEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.SpecHodgeBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.TorsionSpread
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.ZeroSectionClosed
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.HaveI

/-!
# Complex Fiber Determinant Identity on an Open Ball (`GlobalEval/FiberRatioBall`)

Combines `exists_openExtension_of_autInvariant`, `invertibleHom_ext_of_genericComplexPt`,
`holomorphicAt_lift_openImmersion`, `fiberMorphOfOver_openExtPsi_eq`, `torsion_spread_ball`, and
`eval_openExt_at_pt` to spread the fiber determinant formula from `τ₁` to an entire open ball
`Metric.ball z₁ ε ⊆ halfSpaceSet F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits Metric
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular TopologicalSpace Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section FiberRatioBall

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Ball-Spread Theorem:** spreads the complex fiber determinant identity from `τ₁` (where
`yPt τ₁ = genericComplexPt eSpec`) to an entire open ball `Metric.ball z₁ ε ⊆ halfSpaceSet F`. -/
theorem hodgeIso_fiber_det_on_ball
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr1₁ : 1 < r₁}
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr1₂ : 1 < r₂} {i₁ i₂ : ℕ}
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ hr1₁ i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ hr1₂ i₂ ιO C₂)
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormalScheme W]
    {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K))
    (u₁ : W ⟶ X₁.U_ab.toScheme) (u₂ : W ⟶ X₂.U_ab.toScheme)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hlat : ∀ v : Fin 2 → F, v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) →
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
        polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    (Q₀_quot : AbelianScheme W)
    [SmoothOfRelativeDimension (Module.finrank ℚ F) Q₀_quot.toOver.hom]
    (πQ : (rmAbelianScheme X₁).baseChange u₁ ⟶ Q₀_quot)
    [Etale (AbelianScheme.toOverHom πQ).left]
    (eℂ : Q₀_quot.baseChange (genericComplexPt eSpec) ≅
      ((rmAbelianScheme X₂).baseChange u₂).baseChange (genericComplexPt eSpec))
    (heℂ_aut : ∀ σ : ℂ ≃ₐ[K] ℂ,
      semilinearFiberAut Q₀_quot (autSpec_comp_genericComplexPt eSpec σ) ≫
          (AbelianScheme.toOverHom eℂ.hom).left =
        (AbelianScheme.toOverHom eℂ.hom).left ≫
          semilinearFiberAut ((rmAbelianScheme X₂).baseChange u₂)
            (autSpec_comp_genericComplexPt eSpec σ))
    (yPt : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ W))
    (τ₁ : HilbertHalfSpace F) (hτ₁ : yPt τ₁ = genericComplexPt eSpec)
    (hη₁ : ∀ τ, yPt τ ≫ u₁ = X₁.ηU τ)
    (hη₂ : ∀ τ, yPt τ ≫ u₂ = X₂.ηU (γ • τ))
    (h_hol_W : ∀ z ∈ halfSpaceSet F,
      New.HolomorphicAt (fun w ↦ yPt (fun j ↦ UpperHalfPlane.ofComplex (w j))) z)
    (h_exp_τ₁ :
      let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ (genericComplexPt eSpec) ≪≫
        eqToIso (congrArg (rmAbelianScheme X₁).baseChange (by rw [← hτ₁]; exact hη₁ τ₁))
      let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ (genericComplexPt eSpec) ≪≫
        eqToIso (congrArg (rmAbelianScheme X₂).baseChange (by rw [← hτ₁]; exact hη₂ τ₁))
      ∀ v : RMComplexSpace F,
        (X₁.u τ₁).expMap v ≫
            AbelianScheme.toOverHom (eA₁.inv ≫
              BoundaryFrame.baseChangeMap (genericComplexPt eSpec) πQ ≫ eℂ.hom ≫ eA₂.hom) =
          (X₂.u (γ • τ₁)).expMap (rmMoebiusMap 1 γ τ₁ v))
    (e_iso :
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₁).toOver.hom := X₁.relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X₂).toOver.hom := X₂.relDim
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F)
        ((rmAbelianScheme X₁).baseChange u₁).toOver.hom := smooth_baseChange _ _ u₁
      haveI : SmoothOfRelativeDimension (Module.finrank ℚ F)
        ((rmAbelianScheme X₂).baseChange u₂).toOver.hom := smooth_baseChange _ _ u₂
      globalHodgeLine W ((rmAbelianScheme X₂).baseChange u₂) (Module.finrank ℚ F) ≅
        globalHodgeLine W ((rmAbelianScheme X₁).baseChange u₁) (Module.finrank ℚ F))
    (he_at_τ₁ :
      let g := Module.finrank ℚ F
      haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
      haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
      haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X₁).baseChange u₁).toOver.hom :=
        smooth_baseChange _ g u₁
      haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X₂).baseChange u₂).toOver.hom :=
        smooth_baseChange _ g u₂
      (InvertibleSheaf.pullback (genericComplexPt eSpec)).map e_iso.hom ≫
          (rmPullbackTriv X₁ u₁ (genericComplexPt eSpec) τ₁ (by rw [← hτ₁]; exact hη₁ τ₁)).hom =
        (rmPullbackTriv X₂ u₂ (genericComplexPt eSpec) (γ • τ₁)
            (by rw [← hτ₁]; exact hη₂ τ₁)).hom ≫
          ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
            (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ₁).toLinearMap.det))) :
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
    haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X₁).baseChange u₁).toOver.hom :=
      smooth_baseChange _ g u₁
    haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X₂).baseChange u₂).toOver.hom :=
      smooth_baseChange _ g u₂
    let z₁ : InfinitePlace F → ℂ := fun w ↦ (τ₁ w : ℂ)
    ∃ ε > 0, Metric.ball z₁ ε ⊆ halfSpaceSet F ∧
      ∀ z ∈ Metric.ball z₁ ε,
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
        (InvertibleSheaf.pullback (yPt τ)).map e_iso.hom ≫
            (rmPullbackTriv X₁ u₁ (yPt τ) τ (hη₁ τ)).hom =
          (rmPullbackTriv X₂ u₂ (yPt τ) (γ • τ) (hη₂ τ)).hom ≫
            ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
              (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) := by
  let g := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g (rmAbelianScheme X₁).toOver.hom := X₁.relDim
  have : SmoothOfRelativeDimension g (rmAbelianScheme X₂).toOver.hom := X₂.relDim
  have : SmoothOfRelativeDimension g ((rmAbelianScheme X₁).baseChange u₁).toOver.hom :=
    smooth_baseChange _ g u₁
  have : SmoothOfRelativeDimension g ((rmAbelianScheme X₂).baseChange u₂).toOver.hom :=
    smooth_baseChange _ g u₂
  let A₂ := (rmAbelianScheme X₂).baseChange u₂
  obtain ⟨U, hgen, φU, H, hzU, e_ext, heU, he_gen⟩ :=
    exists_openExtension_of_autInvariant eSpec A₂ Q₀_quot g eℂ heℂ_aut
  let z₁ : InfinitePlace F → ℂ := fun w ↦ (τ₁ w : ℂ)
  let τOf : (InfinitePlace F → ℂ) → HilbertHalfSpace F :=
    fun w j ↦ UpperHalfPlane.ofComplex (w j)
  have hτOf_z₁ : τOf z₁ = τ₁ := funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ w).im_pos
  have hz₁ : z₁ ∈ halfSpaceSet F := fun w ↦ (τ₁ w).im_pos
  have hrange_gen : Set.range (genericComplexPt eSpec) ⊆ Set.range U.ι := by
    rintro _ ⟨q, rfl⟩; rw [Scheme.Opens.range_ι, genericComplexPt_apply]; exact hgen
  let p₁ : Spec (.of ℂ) ⟶ U.toScheme := IsOpenImmersion.lift U.ι (genericComplexPt eSpec) hrange_gen
  have hp₁ : p₁ ≫ U.ι = genericComplexPt eSpec := IsOpenImmersion.lift_fac ..
  have he_p₁_eq : fiberAbelianIsoOfPullback φU H hzU p₁ =
      eqToIso (congrArg Q₀_quot.baseChange hp₁) ≪≫ eℂ ≪≫
        (eqToIso (congrArg A₂.baseChange hp₁)).symm := by
    apply Iso.ext; apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext
    have hL := fiberAbelianIsoOfPullback_he_left φU H hzU p₁
    have hR := he_gen p₁ hp₁
    have : IsIso (AbelianScheme.toOverHom (abelianBaseChangeCompIso Q₀_quot U.ι p₁).hom).left :=
      isIso_left_of_abelianIso _
    have h_eq := (cancel_epi (AbelianScheme.toOverHom (abelianBaseChangeCompIso Q₀_quot U.ι p₁).hom).left).mp
      (hL.trans hR.symm)
    refine bc_hom_ext ?_ ?_
    · have hA₂_fst : ∀ {k₁ k₂ : Spec (.of ℂ) ⟶ W} (hk : k₁ = k₂),
          (AbelianScheme.toOverHom (eqToIso (congrArg A₂.baseChange hk)).inv).left ≫
            BoundaryFrame.bcFst A₂ k₁ = BoundaryFrame.bcFst A₂ k₂ := by
        intro _ _ hk; subst hk; exact Category.id_comp _
      rw [h_eq]; dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp, Over.comp_left, Over.comp_left,
        Category.assoc, Category.assoc, hA₂_fst hp₁]
      congr 1
      exact (fun {k₁ k₂ : Spec (.of ℂ) ⟶ W} (hk : k₁ = k₂) ↦ by
        subst hk; rfl : ∀ {k₁ k₂ : Spec (.of ℂ) ⟶ W} (hk : k₁ = k₂),
          eqToHom (congrArg (fun k ↦ (Q₀_quot.baseChange k).toScheme) hk) =
            (AbelianScheme.toOverHom (eqToIso (congrArg Q₀_quot.baseChange hk)).hom).left) hp₁
    · exact (Over.w (AbelianScheme.toOverHom (fiberAbelianIsoOfPullback φU H hzU p₁).hom)).trans
        (Over.w (AbelianScheme.toOverHom _)).symm
  have h_p₁_exp : ∀ (h1_p₁ : (p₁ ≫ U.ι) ≫ u₁ = X₁.ηU τ₁) (h2_p₁ : (p₁ ≫ U.ι) ≫ u₂ = X₂.ηU (γ • τ₁))
      (v : RMComplexSpace F),
      (X₁.u τ₁).expMap v ≫
        AbelianScheme.toOverHom ((abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ (p₁ ≫ U.ι) ≪≫
          eqToIso (congrArg (rmAbelianScheme X₁).baseChange h1_p₁)).inv ≫
          BoundaryFrame.baseChangeMap (p₁ ≫ U.ι) πQ ≫
          (fiberAbelianIsoOfPullback φU H hzU p₁).hom ≫
          (abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ (p₁ ≫ U.ι) ≪≫
            eqToIso (congrArg (rmAbelianScheme X₂).baseChange h2_p₁)).hom) =
        (X₂.u (γ • τ₁)).expMap (rmMoebiusMap 1 γ τ₁ v) := by
    intro h1_p₁ h2_p₁ v; rw [he_p₁_eq]
    have hsub : ∀ {η : Spec (.of ℂ) ⟶ W} (hη : η = genericComplexPt eSpec)
        (h1' : η ≫ u₁ = X₁.ηU τ₁) (h2' : η ≫ u₂ = X₂.ηU (γ • τ₁)),
        (X₁.u τ₁).expMap v ≫
          AbelianScheme.toOverHom ((abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ η ≪≫
            eqToIso (congrArg (rmAbelianScheme X₁).baseChange h1')).inv ≫
            BoundaryFrame.baseChangeMap η πQ ≫
            (eqToIso (congrArg Q₀_quot.baseChange hη) ≪≫ eℂ ≪≫
              (eqToIso (congrArg A₂.baseChange hη)).symm).hom ≫
            (abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ η ≪≫
              eqToIso (congrArg (rmAbelianScheme X₂).baseChange h2')).hom) =
          (X₂.u (γ • τ₁)).expMap (rmMoebiusMap 1 γ τ₁ v) := by
      intro η hη; subst hη; intro _ _
      simp only [eqToIso_refl, Iso.refl_trans]; exact h_exp_τ₁ v
    exact hsub hp₁ h1_p₁ h2_p₁
  have h_eiso_eq : e_iso.hom = e_ext.hom ≫ (hodgeIso_of_etaleIsog W g πQ).hom := by
    refine invertibleHom_ext_of_genericComplexPt eSpec ?_
    have h1_p₁ : (p₁ ≫ U.ι) ≫ u₁ = X₁.ηU τ₁ := by rw [hp₁, ← hτ₁]; exact hη₁ τ₁
    have h2_p₁ : (p₁ ≫ U.ι) ≫ u₂ = X₂.ηU (γ • τ₁) := by rw [hp₁, ← hτ₁]; exact hη₂ τ₁
    have hev_p₁ := eval_openExt_at_pt X₁ X₂ u₁ u₂ Q₀_quot πQ φU H hzU e_ext heU p₁
      h1_p₁ h2_p₁ (h_p₁_exp h1_p₁ h2_p₁)
    have hev_gen : (InvertibleSheaf.pullback (genericComplexPt eSpec)).map
          (e_ext.hom ≫ (hodgeIso_of_etaleIsog W g πQ).hom) ≫
          (rmPullbackTriv X₁ u₁ (genericComplexPt eSpec) τ₁ (by rw [← hτ₁]; exact hη₁ τ₁)).hom =
        (rmPullbackTriv X₂ u₂ (genericComplexPt eSpec) (γ • τ₁)
            (by rw [← hτ₁]; exact hη₂ τ₁)).hom ≫
          ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
            (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ₁).toLinearMap.det)) := by
      revert hev_p₁ h1_p₁ h2_p₁; rw [hp₁]; intro _ _ h; exact h
    exact (cancel_mono (rmPullbackTriv X₁ u₁ (genericComplexPt eSpec) τ₁ _).hom).mp
      (he_at_τ₁.trans hev_gen.symm)
  obtain ⟨V_W, hV_W, hgen_V, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := U) hgen
  have hmem_V : yPt (τOf z₁) specCPt ∈ V_W := by
    rw [hτOf_z₁, hτ₁, genericComplexPt_apply]; exact hgen_V
  have h_near_U : ∀ᶠ z in 𝓝 z₁, z ∈ halfSpaceSet F ∧ LandsIn (yPt (τOf z)) U := by
    have hV := (h_hol_W z₁ hz₁ (isRegularOn_ofSection (0 : Γ(W, V_W)))
      (landsIn_iff_mem.mpr hmem_V)).1
    filter_upwards [isOpen_halfSpaceSet.mem_nhds hz₁, hV] with z hz hzV
    exact ⟨hz, landsIn_iff_mem.mpr (hVU (landsIn_iff_mem.mp hzV))⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h_near_U
  have hB_sub : Metric.ball z₁ ε ⊆ halfSpaceSet F := fun z hz ↦ (hball hz).1
  let f : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ U.toScheme) := fun z ↦
    if hz : z ∈ Metric.ball z₁ ε then
      IsOpenImmersion.lift U.ι (yPt (τOf z)) (by
        rintro _ ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]
        have hq : q = specCPt := Subsingleton.elim q specCPt
        rw [hq]; exact landsIn_iff_mem.mp (hball hz).2)
    else p₁
  have hf_ι (z : InfinitePlace F → ℂ) (hz : z ∈ Metric.ball z₁ ε) : f z ≫ U.ι = yPt (τOf z) := by
    simp only [f, hz, ↓reduceDIte]; exact IsOpenImmersion.lift_fac ..
  have hf_hol (z : InfinitePlace F → ℂ) (hz : z ∈ Metric.ball z₁ ε) : New.HolomorphicAt f z :=
    holomorphicAt_lift_openImmersion <| holomorphicAt_congr (h_hol_W z (hB_sub hz)) (by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw; exact (hf_ι w hw).symm)
  have hf_p₁ (z : InfinitePlace F → ℂ) (hz : z ∈ Metric.ball z₁ ε) :
      f z ≫ (U.ι ≫ u₁) = X₁.ηU (τOf z) := by rw [← Category.assoc, hf_ι z hz, hη₁]
  have hf_p₂ (z : InfinitePlace F → ℂ) (hz : z ∈ Metric.ball z₁ ε) :
      f z ≫ (U.ι ≫ u₂) = X₂.ηU (γ • τOf z) := by rw [← Category.assoc, hf_ι z hz, hη₂]
  have h_at_z₁ : ∀ v : RMComplexSpace F,
      (X₁.u (τOf z₁)).expMap v ≫
          fiberMorphOfOver X₁ X₂ (openExtPsi X₁ X₂ πQ φU) (openExtPsi_over X₁ X₂ πQ φU H)
            (hf_p₁ z₁ (mem_ball_self hε)) (hf_p₂ z₁ (mem_ball_self hε)) =
        (X₂.u (γ • τOf z₁)).expMap (rmMoebiusMap 1 γ (τOf z₁) v) := by
    intro v
    rw [fiberMorphOfOver_openExtPsi_eq X₁ X₂ πQ φU H hzU]
    have hf_z₁ : f z₁ = p₁ := (cancel_mono U.ι).mp (by rw [hf_ι z₁ (mem_ball_self hε), hτOf_z₁, hτ₁, hp₁])
    have hsub : ∀ {τ' : HilbertHalfSpace F} (hτ : τ' = τ₁)
        {q' : Spec (.of ℂ) ⟶ U.toScheme} (hq' : q' = p₁)
        (h1' : (q' ≫ U.ι) ≫ u₁ = X₁.ηU τ') (h2' : (q' ≫ U.ι) ≫ u₂ = X₂.ηU (γ • τ')),
        (X₁.u τ').expMap v ≫
          AbelianScheme.toOverHom ((abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ (q' ≫ U.ι) ≪≫
            eqToIso (congrArg (rmAbelianScheme X₁).baseChange h1')).inv ≫
            BoundaryFrame.baseChangeMap (q' ≫ U.ι) πQ ≫
            (fiberAbelianIsoOfPullback φU H hzU q').hom ≫
            (abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ (q' ≫ U.ι) ≪≫
              eqToIso (congrArg (rmAbelianScheme X₂).baseChange h2')).hom) =
          (X₂.u (γ • τ')).expMap (rmMoebiusMap 1 γ τ' v) := by
      intro τ' hτ q' hq'; subst hτ; subst hq'; intro h1' h2'; exact h_p₁_exp h1' h2' v
    exact hsub hτOf_z₁ hf_z₁ (by rw [Category.assoc]; exact hf_p₁ z₁ (mem_ball_self hε))
      (by rw [Category.assoc]; exact hf_p₂ z₁ (mem_ball_self hε))
  refine ⟨ε, hε, hB_sub, fun z hz ↦ ?_⟩
  intro τ
  have hexp_z : ∀ v : RMComplexSpace F,
      (X₁.u τ).expMap v ≫
          AbelianScheme.toOverHom ((abelianBaseChangeCompIso (rmAbelianScheme X₁) u₁ (f z ≫ U.ι) ≪≫
            eqToIso (congrArg (rmAbelianScheme X₁).baseChange (by rw [Category.assoc]; exact hf_p₁ z hz))).inv ≫
            BoundaryFrame.baseChangeMap (f z ≫ U.ι) πQ ≫
            (fiberAbelianIsoOfPullback φU H hzU (f z)).hom ≫
            (abelianBaseChangeCompIso (rmAbelianScheme X₂) u₂ (f z ≫ U.ι) ≪≫
              eqToIso (congrArg (rmAbelianScheme X₂).baseChange (by rw [Category.assoc]; exact hf_p₂ z hz))).hom) =
        (X₂.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ v) := fun v ↦ by
    rw [← fiberMorphOfOver_openExtPsi_eq X₁ X₂ πQ φU H hzU (hf_p₁ z hz) (hf_p₂ z hz)]
    exact torsion_spread_ball X₁ X₂ hγ hlat (openExtPsi X₁ X₂ πQ φU)
      (openExtPsi_over X₁ X₂ πQ φU H) (openExtPsi_zero X₁ X₂ πQ φU hzU)
      hε hB_sub f hf_hol hf_p₁ hf_p₂ h_at_z₁ hz v
  have h1_fz : (f z ≫ U.ι) ≫ u₁ = X₁.ηU τ := by rw [Category.assoc]; exact hf_p₁ z hz
  have h2_fz : (f z ≫ U.ι) ≫ u₂ = X₂.ηU (γ • τ) := by rw [Category.assoc]; exact hf_p₂ z hz
  have hev_z := eval_openExt_at_pt X₁ X₂ u₁ u₂ Q₀_quot πQ φU H hzU e_ext heU (f z)
    h1_fz h2_fz hexp_z
  rw [h_eiso_eq]
  revert hev_z h1_fz h2_fz; rw [hf_ι z hz]; intro _ _ h; exact h

end FiberRatioBall

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
