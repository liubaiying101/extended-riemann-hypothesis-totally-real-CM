module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.SubopenLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.OrbitStdIntegrality
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ChartOrbPunctured
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexPointSheet
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelHelpers

/-!
# Subopen-to-Orbit Open Immersion and Chart Pullback

Connects each sheet subopen `Ws := (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme` with `yOrbUnr U 𝔫 o`:
1. `subOpenToYOrbUnr`, `subOpenToYOrbUnr_comp`, `isOpenImmersion_subOpenToYOrbUnr`,
   `isIntegral_levelCoverTrueSubOpen`.
2. `ηSub_unconditional_comp_subOpenToYOrbUnr`.
3. `top_le_ι_sub_preimage_chartW`, `ι_sub_appLE_chartW_eq_puncturedFun`.
4. Orbit-chart section transport via `chartOrbSectionIso` (general-`c` via `yOrbUnrAct`, and
   `OC.cuspStepG c = 1` directly along `subOpenToYOrbUnr`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section SubOpenImmersion

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Canonical open immersion `(levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme ⟶ yOrbUnr U 𝔫 o`. -/
def subOpenToYOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme ⟶ yOrbUnr U 𝔫 o :=
  IsOpenImmersion.lift (yTrueUnrι U 𝔫 o q)
    ((levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι) (by
      rintro _ ⟨x, rfl⟩
      let y_sub : (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).toScheme := ⟨levelCoverTrueOpenProj U 𝔫 x.1, x.2⟩
      let z : yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o) :=
        ((yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).hom ≫
          (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι) y_sub
      have hglob : levelCoverTrueToGlobal U 𝔫 (((levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι) x) = yTrueιμ U.G 𝔫 o q z := by
        have hp : levelCoverTrueOpenProj U 𝔫 ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
            (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 :=
          Scheme.Hom.resLE_comp_ι _ _
        exact (congrArg (fun f ↦ f x.1) hp.symm).trans
          (congrArg (fun f ↦ f y_sub) (yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q⟩)).symm
      let e := (isPullback_yTrueUnrι U 𝔫 o q).isoPullback
      have he : e.hom ≫ pullback.snd (yTrueιμ U.G 𝔫 o q) (levelCoverTrueToGlobal U 𝔫) =
          yTrueUnrι U 𝔫 o q := by simp [e]
      rw [← he]
      have hrng : ((levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι) x ∈
          Set.range (pullback.snd (yTrueιμ U.G 𝔫 o q) (levelCoverTrueToGlobal U 𝔫)) := by
        rw [Scheme.Pullback.range_snd]; exact ⟨z, hglob.symm⟩
      obtain ⟨w, hw⟩ := hrng
      refine ⟨e.inv w, ?_⟩
      change (e.inv ≫ e.hom ≫ pullback.snd _ _) w = _
      rw [Iso.inv_hom_id_assoc]; exact hw)

theorem subOpenToYOrbUnr_comp (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    subOpenToYOrbUnr U 𝔫 o q ≫ yTrueUnrι U 𝔫 o q =
      (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι :=
  IsOpenImmersion.lift_fac _ _ _

instance isOpenImmersion_subOpenToYOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    IsOpenImmersion (subOpenToYOrbUnr U 𝔫 o q) := by
  have : IsOpenImmersion (subOpenToYOrbUnr U 𝔫 o q ≫ yTrueUnrι U 𝔫 o q) := by
    rw [subOpenToYOrbUnr_comp]; infer_instance
  exact IsOpenImmersion.of_comp (subOpenToYOrbUnr U 𝔫 o q) (yTrueUnrι U 𝔫 o q)

theorem isIntegral_levelCoverTrueSubOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    [Nonempty (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme] :
    AlgebraicGeometry.IsIntegral (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme := by
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  exact isIntegral_of_isOpenImmersion (subOpenToYOrbUnr U 𝔫 o q)

end SubOpenImmersion

section ComplexPointCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `ηSub_unconditional` followed by `subOpenToYOrbUnr` equals `yOrbUnrComplexPt` at `γ_q • τ`. -/
theorem ηSub_unconditional_comp_subOpenToYOrbUnr
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    ηSub_unconditional P p 𝔫 o q γ_q φO hφO τ ≫
        subOpenToYOrbUnr (mkTrueSetup P p 𝔫) 𝔫 o q =
      yOrbUnrComplexPt (mkTrueSetup P p 𝔫) 𝔫 o φO hφO (γ_q • τ) := by
  apply (cancel_mono (yTrueUnrι (mkTrueSetup P p 𝔫) 𝔫 o q)).mp
  rw [Category.assoc, subOpenToYOrbUnr_comp, ← Category.assoc,
    ηSub_unconditional_comp_ι, η_unr_unconditional_comp_ι]

end ComplexPointCompat

section ChartPullbackAndTransport

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma appLE_eq_of_hom_eq {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂)
    {U : Y.Opens} {V : X.Opens} (h₁ : V ≤ f₁ ⁻¹ᵁ U) (h₂ : V ≤ f₂ ⁻¹ᵁ U) (a : Γ(Y, U)) :
    (f₁.appLE U V h₁).hom a = (f₂.appLE U V h₂).hom a := by
  cases h; rfl

theorem ι_sub_comp_subOpen_comp_ab (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    [U_fin : (OC.chart c).U.FiniteIndex] (hL_ne : (OC.chart c).L ≠ ⊥)
    (B : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint) :
    ι_sub_of_ι_cl hg OC c hL_ne B hbdry_c ≫
        ((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι) =
      (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
        Spec.map (CommRingCat.ofHom (OC.chart c).φ) ≫ (OC.chart c).hW.fromSpec := by
  let _ : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
  rw [← Category.assoc, ι_sub_comp_eq_ι_cl hg OC c hL_ne B hbdry_c]
  exact puncturedClosedMor_comp_eq_specMap_φ hg (OC.chart c) hL_ne B
    (levelCoverTrueAbelianOpen U 𝔫) hbdry_c

/-- The image of the punctured cusp map `ι_sub_of_ι_cl` lands in `j ⁻¹ᵁ (OC.chart c).W`. -/
theorem top_le_ι_sub_preimage_chartW (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    [U_fin : (OC.chart c).U.FiniteIndex] (hL_ne : (OC.chart c).L ≠ ⊥)
    (B : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint) :
    (⊤ : (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
      ι_sub_of_ι_cl hg OC c hL_ne B hbdry_c ⁻¹ᵁ
        (((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι) ⁻¹ᵁ (OC.chart c).W) := by
  intro x _
  change (ι_sub_of_ι_cl hg OC c hL_ne B hbdry_c ≫
      ((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι)) x ∈ (OC.chart c).W
  rw [ι_sub_comp_subOpen_comp_ab hg OC c hL_ne B hbdry_c]
  exact (OC.chart c).hW.range_fromSpec.le ⟨_, rfl⟩

/-- Pulling back `a ∈ Γ(Y', (OC.chart c).W)` along `j` and then `ι_sub` yields
`puncturedFun T I ((OC.chart c).φ a)`. -/
theorem ι_sub_appLE_chartW_eq_puncturedFun (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    [U_fin : (OC.chart c).U.FiniteIndex] (hL_ne : (OC.chart c).L ≠ ⊥)
    (B : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (W₁ : (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).toScheme.Opens)
    (hle : W₁ ≤ ((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
      (levelCoverTrueAbelianOpen U 𝔫).ι) ⁻¹ᵁ (OC.chart c).W)
    (hη : (⊤ : (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
      ι_sub_of_ι_cl hg OC c hL_ne B hbdry_c ⁻¹ᵁ W₁)
    (a : Γ((levelCoverTrue U 𝔫).Y', (OC.chart c).W)) :
    ((ι_sub_of_ι_cl hg OC c hL_ne B hbdry_c).appLE W₁ ⊤ hη).hom
        ((((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι).appLE (OC.chart c).W W₁ hle).hom a) =
      puncturedFun (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O') ((OC.chart c).φ a) := by
  let D := OC.chart c
  let jP := (formalPuncturedSpec D.T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι
  let mT : Spec (.of D.T) ⟶ (levelCoverTrue U 𝔫).Y' :=
    Spec.map (CommRingCat.ofHom D.φ) ≫ D.hW.fromSpec
  have hmT_le : (⊤ : (Spec (.of D.T)).Opens) ≤ mT ⁻¹ᵁ D.W := fun _ _ ↦ D.hW.range_fromSpec.le ⟨_, rfl⟩
  have h1 : (mT.appLE D.W ⊤ hmT_le).hom a = (Scheme.ΓSpecIso (.of D.T)).inv (D.φ a) := by
    have h2 : (D.hW.fromSpec.appLE D.W ⊤ (fun _ _ ↦ D.hW.range_fromSpec.le ⟨_, rfl⟩)).hom a =
        (Scheme.ΓSpecIso Γ((levelCoverTrue U 𝔫).Y', D.W)).inv a := by
      have hc := appLE_comp_theta D.hW.isoSpec.inv D.W.ι (U := D.W) (V := ⊤) (W := ⊤)
        (fun x _ ↦ x.2) (fun _ _ ↦ Set.mem_univ _) a
      have hi : D.W.topIso.hom.hom ((D.W.ι.appLE D.W ⊤ (fun x _ ↦ x.2)).hom a) = a := by
        change (D.W.ι.appLE D.W ⊤ (fun x _ ↦ x.2) ≫ D.W.topIso.hom) a = a
        have : D.W.ι.appLE D.W ⊤ (fun x _ ↦ x.2) = D.W.topIso.inv :=
          ((levelCoverTrue U 𝔫).Y'.presheaf.map_comp _ _).symm
        rw [this, Iso.inv_hom_id]; rfl
      exact hc.symm.trans ((ConcreteCategory.congr_hom D.hW.isoSpec_inv_appTop _).trans
        (congrArg (Scheme.ΓSpecIso Γ((levelCoverTrue U 𝔫).Y', D.W)).inv.hom hi))
    rw [← appLE_comp_theta (Spec.map (CommRingCat.ofHom D.φ)) D.hW.fromSpec (V := ⊤)
      (fun _ _ ↦ D.hW.range_fromSpec.le ⟨_, rfl⟩) (fun _ _ ↦ Set.mem_univ _) a, h2]
    exact (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom D.φ)) a).symm
  rw [appLE_comp_theta _ _ hle hη a,
    appLE_eq_of_hom_eq (ι_sub_comp_subOpen_comp_ab hg OC c hL_ne B hbdry_c)
      _ (fun _ _ ↦ hmT_le (Set.mem_univ _)) a,
    ← appLE_comp_theta jP mT hmT_le (fun _ _ ↦ Set.mem_univ _) a, h1]
  rfl

variable {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
  {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}

theorem cuspCompQ_eq_compQ_of_cuspStepG_eq_one
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) (hstep : OC.cuspStepG c = 1) :
    cuspCompQ OC c = OC.compQ ⟦c⟧ := by
  simp only [cuspCompQ, hstep]; exact one_smul _ _

private lemma preimage_chartW_eq_chartOrbW
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) :
    (yTrueUnrι U 𝔫 (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧) ≫
      ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom) ⁻¹ᵁ (OC.chart c).W =
      (OC.chartOrb ⟦c⟧).W := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let o := cuspCompOrbIdx OC c; let q₀ := OC.compQ ⟦c⟧
  let D := OC.chartOrb ⟦c⟧; let D₁ := chartOfYOrbUnr U 𝔫 o q₀ D
  let α := ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
  have hpre₁ : α ⁻¹ᵁ (OC.chart c).W = D₁.W := openImmersion_preimage_opensRange α D₁.hW
  have hpre₀ : yTrueUnrι U 𝔫 o q₀ ⁻¹ᵁ D₁.W = D.W :=
    openImmersion_preimage_opensRange (yTrueUnrι U 𝔫 o q₀) D.hW
  rw [Scheme.Hom.comp_preimage]; exact (congrArg _ hpre₁).trans hpre₀

private lemma appLE_chartOrbSectionIso_inv_of_fac
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    {φ : (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).toScheme ⟶
      yOrbUnr U 𝔫 (cuspCompOrbIdx OC c)}
    (hfac : φ ≫ (yTrueUnrι U 𝔫 (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧) ≫
      ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom) =
      (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι)
    (W₁ : (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).toScheme.Opens)
    (hle_j : W₁ ≤ ((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
      (levelCoverTrueAbelianOpen U 𝔫).ι) ⁻¹ᵁ (OC.chart c).W)
    (hle_φ : W₁ ≤ φ ⁻¹ᵁ (OC.chartOrb ⟦c⟧).W)
    (a' : Γ(yOrbUnr U 𝔫 (cuspCompOrbIdx OC c), (OC.chartOrb ⟦c⟧).W)) :
    (((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι).appLE (OC.chart c).W W₁ hle_j).hom
        ((chartOrbSectionIso OC c).inv.hom a') =
      (φ.appLE (OC.chartOrb ⟦c⟧).W W₁ hle_φ).hom a' := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let o := cuspCompOrbIdx OC c; let q₀ := OC.compQ ⟦c⟧
  let D := OC.chartOrb ⟦c⟧; let D₁ := chartOfYOrbUnr U 𝔫 o q₀ D
  let α := ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
  have hpre₁ : α ⁻¹ᵁ (OC.chart c).W = D₁.W := openImmersion_preimage_opensRange α D₁.hW
  have hpre₀ : yTrueUnrι U 𝔫 o q₀ ⁻¹ᵁ D₁.W = D.W :=
    openImmersion_preimage_opensRange (yTrueUnrι U 𝔫 o q₀) D.hW
  have hpre : D.W ≤ (yTrueUnrι U 𝔫 o q₀ ≫ α) ⁻¹ᵁ (OC.chart c).W :=
    hpre₀.ge.trans ((yTrueUnrι U 𝔫 o q₀).preimage_mono hpre₁.ge)
  have hiso : (chartOrbSectionIso OC c).hom =
      (yTrueUnrι U 𝔫 o q₀ ≫ α).appLE (OC.chart c).W D.W hpre :=
    Scheme.Hom.appLE_comp_appLE (yTrueUnrι U 𝔫 o q₀) α (OC.chart c).W D₁.W D.W hpre₁.ge hpre₀.ge
  have hid : ((yTrueUnrι U 𝔫 o q₀ ≫ α).appLE (OC.chart c).W D.W hpre).hom
      ((chartOrbSectionIso OC c).inv.hom a') = a' := by
    rw [← hiso]; exact ConcreteCategory.congr_hom (chartOrbSectionIso OC c).inv_hom_id a'
  have hrhs := (congrArg (φ.appLE D.W W₁ hle_φ).hom hid.symm).trans
    (appLE_comp_theta φ (yTrueUnrι U 𝔫 o q₀ ≫ α) hpre hle_φ ((chartOrbSectionIso OC c).inv.hom a'))
  exact (appLE_eq_of_hom_eq hfac.symm hle_j _ _).trans hrhs.symm

/-- General-`c` preimage equality relating `j ⁻¹ᵁ (OC.chart c).W` to `(OC.chartOrb ⟦c⟧).W` via
`subOpenToYOrbUnr ≫ (yOrbUnrAct _ _ h_c).asIso.inv`. -/
theorem subOpen_preimage_chartW_eq_act_preimage_chartOrbW
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) :
    let o := cuspCompOrbIdx OC c; let q_c := cuspCompQ OC c
    let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
    ((levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι) ⁻¹ᵁ
        (OC.chart c).W =
      (subOpenToYOrbUnr U 𝔫 o q_c ≫ (yOrbUnrAct U 𝔫 o h_c).asIso.inv) ⁻¹ᵁ
        (OC.chartOrb ⟦c⟧).W := by
  intro o q_c h_c
  have hfac : (subOpenToYOrbUnr U 𝔫 o q_c ≫ (yOrbUnrAct U 𝔫 o h_c).asIso.inv) ≫
      (yTrueUnrι U 𝔫 o (OC.compQ ⟦c⟧) ≫ ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom) =
      (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι := by
    rw [yTrueUnrι_act U 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧), Category.assoc,
      Iso.inv_hom_id_assoc, subOpenToYOrbUnr_comp]
  rw [← hfac, Scheme.Hom.comp_preimage, preimage_chartW_eq_chartOrbW OC c]

/-- General-`c` section transport along `subOpenToYOrbUnr ≫ (yOrbUnrAct _ _ h_c).asIso.inv`. -/
theorem subOpen_appLE_chartOrbSectionIso_inv_act
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (W₁ : (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).toScheme.Opens)
    (hle_j : W₁ ≤ ((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
      (levelCoverTrueAbelianOpen U 𝔫).ι) ⁻¹ᵁ (OC.chart c).W)
    (hle_act : W₁ ≤ (subOpenToYOrbUnr U 𝔫 (cuspCompOrbIdx OC c) (cuspCompQ OC c) ≫
      (yOrbUnrAct U 𝔫 (cuspCompOrbIdx OC c)
        (yTrueActElem U.G 𝔫 (OC.cuspStepG c) (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧))).asIso.inv) ⁻¹ᵁ
      (OC.chartOrb ⟦c⟧).W)
    (a' : Γ(yOrbUnr U 𝔫 (cuspCompOrbIdx OC c), (OC.chartOrb ⟦c⟧).W)) :
    (((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι).appLE (OC.chart c).W W₁ hle_j).hom
        ((chartOrbSectionIso OC c).inv.hom a') =
      ((subOpenToYOrbUnr U 𝔫 (cuspCompOrbIdx OC c) (cuspCompQ OC c) ≫
        (yOrbUnrAct U 𝔫 (cuspCompOrbIdx OC c)
          (yTrueActElem U.G 𝔫 (OC.cuspStepG c) (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧))).asIso.inv).appLE
        (OC.chartOrb ⟦c⟧).W W₁ hle_act).hom a' :=
  appLE_chartOrbSectionIso_inv_of_fac OC c (by
    rw [yTrueUnrι_act U 𝔫 (OC.cuspStepG c) (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧), Category.assoc,
      Iso.inv_hom_id_assoc, subOpenToYOrbUnr_comp]) W₁ hle_j hle_act a'

/-- Under `hstep : OC.cuspStepG c = 1`, `j ⁻¹ᵁ (OC.chart c).W = subOpenToYOrbUnr ⁻¹ᵁ (OC.chartOrb ⟦c⟧).W`. -/
theorem subOpen_preimage_chartW_eq_chartOrbW_of_cuspStepG_eq_one
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) (hstep : OC.cuspStepG c = 1) :
    ((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι) ⁻¹ᵁ (OC.chart c).W =
      subOpenToYOrbUnr U 𝔫 (cuspCompOrbIdx OC c) (cuspCompQ OC c) ⁻¹ᵁ (OC.chartOrb ⟦c⟧).W := by
  have hfac : subOpenToYOrbUnr U 𝔫 (cuspCompOrbIdx OC c) (cuspCompQ OC c) ≫
      (yTrueUnrι U 𝔫 (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧) ≫
        ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom) =
      (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι := by
    rw [show ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom = 𝟙 _ by rw [hstep, map_one]; rfl,
      Category.comp_id, ← cuspCompQ_eq_compQ_of_cuspStepG_eq_one OC c hstep, subOpenToYOrbUnr_comp]
  rw [← hfac, Scheme.Hom.comp_preimage, preimage_chartW_eq_chartOrbW OC c]

/-- Under `hstep : OC.cuspStepG c = 1`, restricting `(chartOrbSectionIso OC c).inv.hom a'` along `j`
equals restricting `a'` along `subOpenToYOrbUnr`. -/
theorem subOpen_appLE_chartOrbSectionIso_inv_of_cuspStepG_eq_one
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) (hstep : OC.cuspStepG c = 1)
    (W₁ : (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).toScheme.Opens)
    (hle_j : W₁ ≤ ((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
      (levelCoverTrueAbelianOpen U 𝔫).ι) ⁻¹ᵁ (OC.chart c).W)
    (hle_sub : W₁ ≤ subOpenToYOrbUnr U 𝔫 (cuspCompOrbIdx OC c) (cuspCompQ OC c) ⁻¹ᵁ
      (OC.chartOrb ⟦c⟧).W)
    (a' : Γ(yOrbUnr U 𝔫 (cuspCompOrbIdx OC c), (OC.chartOrb ⟦c⟧).W)) :
    (((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι).appLE (OC.chart c).W W₁ hle_j).hom
        ((chartOrbSectionIso OC c).inv.hom a') =
      ((subOpenToYOrbUnr U 𝔫 (cuspCompOrbIdx OC c) (cuspCompQ OC c)).appLE
        (OC.chartOrb ⟦c⟧).W W₁ hle_sub).hom a' :=
  appLE_chartOrbSectionIso_inv_of_fac OC c (by
    rw [show ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom = 𝟙 _ by rw [hstep, map_one]; rfl,
      Category.comp_id, ← cuspCompQ_eq_compQ_of_cuspStepG_eq_one OC c hstep, subOpenToYOrbUnr_comp])
    W₁ hle_j hle_sub a'

/-- Specialization of `subOpen_appLE_chartOrbSectionIso_inv_of_cuspStepG_eq_one` to
`W₁' := subOpenToYOrbUnr ⁻¹ᵁ (OC.chartOrb ⟦c⟧).W ⊓ j ⁻¹ᵁ (OC.chart c).W`. -/
theorem subOpen_appLE_chartOrbSectionIso_inv_inf_of_cuspStepG_eq_one
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) (hstep : OC.cuspStepG c = 1)
    (a' : Γ(yOrbUnr U 𝔫 (cuspCompOrbIdx OC c), (OC.chartOrb ⟦c⟧).W)) :
    let o := cuspCompOrbIdx OC c; let q_c := cuspCompQ OC c
    let j := (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι
    let W₁' := subOpenToYOrbUnr U 𝔫 o q_c ⁻¹ᵁ (OC.chartOrb ⟦c⟧).W ⊓ j ⁻¹ᵁ (OC.chart c).W
    (j.appLE (OC.chart c).W W₁' inf_le_right).hom ((chartOrbSectionIso OC c).inv.hom a') =
      ((subOpenToYOrbUnr U 𝔫 o q_c).appLE (OC.chartOrb ⟦c⟧).W W₁' inf_le_left).hom a' :=
  subOpen_appLE_chartOrbSectionIso_inv_of_cuspStepG_eq_one OC c hstep _ inf_le_right inf_le_left a'

/-- Combined chart-transport pullback along `ι_sub` under `hstep : OC.cuspStepG c = 1`. -/
theorem ι_sub_appLE_subOpen_chartOrbW_of_cuspStepG_eq_one (hg : 2 ≤ Module.finrank ℚ F)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) (hstep : OC.cuspStepG c = 1)
    [U_fin : (OC.chart c).U.FiniteIndex] (hL_ne : (OC.chart c).L ≠ ⊥)
    (B : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint)
    (W₁ : (levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).toScheme.Opens)
    (hle_sub : W₁ ≤ subOpenToYOrbUnr U 𝔫 (cuspCompOrbIdx OC c) (cuspCompQ OC c) ⁻¹ᵁ
      (OC.chartOrb ⟦c⟧).W)
    (hη : (⊤ : (formalPuncturedSpec (OC.chart c).T
        (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme.Opens) ≤
      ι_sub_of_ι_cl hg OC c hL_ne B hbdry_c ⁻¹ᵁ W₁)
    (a' : Γ(yOrbUnr U 𝔫 (cuspCompOrbIdx OC c), (OC.chartOrb ⟦c⟧).W)) :
    ((ι_sub_of_ι_cl hg OC c hL_ne B hbdry_c).appLE W₁ ⊤ hη).hom
        (((subOpenToYOrbUnr U 𝔫 (cuspCompOrbIdx OC c) (cuspCompQ OC c)).appLE
          (OC.chartOrb ⟦c⟧).W W₁ hle_sub).hom a') =
      puncturedFun (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')
        ((OC.chart c).φ ((chartOrbSectionIso OC c).inv.hom a')) := by
  have hle_j : W₁ ≤ ((levelCoverTrueSubOpen U 𝔫 ⟨cuspCompOrbIdx OC c, cuspCompQ OC c⟩).ι ≫
      (levelCoverTrueAbelianOpen U 𝔫).ι) ⁻¹ᵁ (OC.chart c).W := by
    rwa [subOpen_preimage_chartW_eq_chartOrbW_of_cuspStepG_eq_one OC c hstep]
  rw [← subOpen_appLE_chartOrbSectionIso_inv_of_cuspStepG_eq_one OC c hstep W₁ hle_j hle_sub a']
  exact ι_sub_appLE_chartW_eq_puncturedFun hg OC c hL_ne B hbdry_c W₁ hle_j hη
    ((chartOrbSectionIso OC c).inv.hom a')

end ChartPullbackAndTransport

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
