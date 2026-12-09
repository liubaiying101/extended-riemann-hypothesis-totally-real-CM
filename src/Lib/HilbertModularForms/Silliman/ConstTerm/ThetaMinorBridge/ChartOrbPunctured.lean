module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspChartCtx
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinCompactQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaMinorRelHelpers
import Mathlib.Tactic.HaveI

/-!
# Orbit-Chart Punctured Map and `qExp_Y` Compatibility

1. `openImmersion_fromSpec_eq_specMap_inv` & `puncturedClosedMor_comp_eq_specMap_φ`: identifies
   `B_c.puncturedClosedMor ≫ U.ι` with `jP ≫ Spec.map D_c.φ ≫ D_c.hW.fromSpec` and factors
   `D_c.hW.fromSpec` through `D.hW.fromSpec ≫ yTrueUnrι ≫ σY'` via the ring isomorphism `e_tr`
   (avoiding `CommRing (OC.chart c).T` vs `CommRing (OC.chartOrb ⟦c⟧).T` unfolding).
2. `ι_Y_of_OC` & `ι_Y_comp_ι_eq_chartOrb`: factors `ι_Y ≫ U_Y.ι` through `D.hW.fromSpec` and
   `yOrbUnrToGlobal U 𝔫 o ≫ yOrbμToMinCompact U.G 𝔫 c₀ k_ev` under `HLinOrbCompat`.
3. `qExp_pullback_mul_rel`: proves `φ_c t = φ_c (s ^ N) * qExp_Y f` and `germ t = germ s ^ N * dom π (germ f)`
   via basic-open localization.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField Opposite Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.LineBundle
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section PuncturedFactor

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Section-ring isomorphism `Γ(Y₂, (hW₁.fromSpec ≫ ι).opensRange) ≅ Γ(Y₁, W₁)` for an open
immersion `ι : Y₁ ⟶ Y₂` and affine open `W₁ ⊆ Y₁`. -/
def openImmersionAppLEIso {Y₁ Y₂ : Scheme.{0}} {W₁ : Y₁.Opens} (hW₁ : IsAffineOpen W₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] :
    Γ(Y₂, (hW₁.fromSpec ≫ ι).opensRange) ≅ Γ(Y₁, W₁) := by
  let W₂ := (hW₁.fromSpec ≫ ι).opensRange
  have hpre : ι ⁻¹ᵁ W₂ = W₁ := openImmersion_preimage_opensRange ι hW₁
  have hle : W₂ ≤ ι.opensRange := by
    rintro _ ⟨x, rfl⟩; exact ⟨hW₁.fromSpec x, rfl⟩
  have : IsIso (ι.app W₂) := ι.isIso_app W₂ hle
  have : IsIso (ι.appLE W₂ W₁ hpre.ge) := by
    have heq : ι.appLE W₂ W₁ hpre.ge = ι.app W₂ ≫ Y₁.presheaf.map (eqToHom hpre.symm).op := by
      dsimp only [Scheme.Hom.appLE]; congr 1
    rw [heq]; infer_instance
  exact asIso (ι.appLE W₂ W₁ hpre.ge)

lemma openImmersionAppLEIso_hom {Y₁ Y₂ : Scheme.{0}} {W₁ : Y₁.Opens} (hW₁ : IsAffineOpen W₁)
    (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] :
    (openImmersionAppLEIso hW₁ ι).hom =
      ι.appLE (hW₁.fromSpec ≫ ι).opensRange W₁ (openImmersion_preimage_opensRange ι hW₁).ge := rfl

lemma openImmersion_fromSpec_eq_specMap_inv {Y₁ Y₂ : Scheme.{0}} {W₁ : Y₁.Opens}
    (hW₁ : IsAffineOpen W₁) (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι] :
    (isAffineOpen_opensRange (hW₁.fromSpec ≫ ι)).fromSpec =
      Spec.map (openImmersionAppLEIso hW₁ ι).inv ≫ hW₁.fromSpec ≫ ι := by
  have hW₂ : IsAffineOpen (hW₁.fromSpec ≫ ι).opensRange :=
    isAffineOpen_opensRange (hW₁.fromSpec ≫ ι)
  have hpre := openImmersion_preimage_opensRange ι hW₁
  have hs := hW₂.SpecMap_appLE_fromSpec ι hW₁ hpre.ge
  exact ((congrArg (Spec.map (openImmersionAppLEIso hW₁ ι).inv ≫ ·) hs.symm).trans (by
    rw [← Category.assoc, ← Spec.map_comp, ← openImmersionAppLEIso_hom hW₁ ι,
      Iso.hom_inv_id, Spec.map_id, Category.id_comp])).symm

lemma puncturedClosedMor_comp_eq_specMap_φ (hg : 2 ≤ Module.finrank ℚ F)
    {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {toBase : Y ⟶ Spec (.of O)} (D : FormalCuspChartData (F := F) O toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) (B : CompletedStalkHFracBundle D)
    (U_open : Y.Opens)
    (hbdry : ∀ y : Y, y ∉ U_open → y ⤳ D.c → y = D.c ∨ y = D.genericPoint) :
    B.puncturedClosedMor hg hL_ne U_open hbdry ≫ U_open.ι =
      (formalPuncturedSpec D.T (FormalRingQ0Lat.augIdeal O)).ι ≫
        Spec.map (CommRingCat.ofHom D.φ) ≫ D.hW.fromSpec := by
  refine (B.puncturedClosedMor_comp hg hL_ne U_open hbdry).trans ?_
  dsimp only [formalPuncturedCusp]
  congr 1
  rw [← D.hW.fromSpecStalk_eq_fromSpecStalk D.hc_mem, IsAffineOpen.fromSpecStalk,
    ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext; apply RingHom.ext; intro a
  change B.e_cl (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk D.c))
    (Y.presheaf.stalk D.c) (Y.presheaf.germ D.W D.c D.hc_mem a)) = D.φ a
  rw [B.e_cl_of, D.hψ_germ]

lemma puncturedFun_injective_of_hcodim {T : Type} [CommRing T] [IsNoetherianRing T] [IsDomain T]
    [IsIntegrallyClosed T] (I : Ideal T)
    (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x) :
    Function.Injective (puncturedFun T I) := by
  have heq : puncturedFun T I = (TateScheme.formalPuncturedTopEquiv T I hcodim).symm := by
    funext t
    change (formalPuncturedSpec T I).ι.appTop.hom ((Scheme.ΓSpecIso (.of T)).inv t) = _
    exact ConcreteCategory.congr_hom ((formalPuncturedSpec T I).ι_appTop)
      ((Scheme.ΓSpecIso (.of T)).inv t)
  rw [heq]
  exact (TateScheme.formalPuncturedTopEquiv T I hcodim).symm.injective

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Section-ring isomorphism `Γ(Y', (OC.chart c).W) ≅ Γ(yOrbUnr U 𝔫 o, (OC.chartOrb ⟦c⟧).W)`. -/
def chartOrbSectionIso {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) :
    Γ((levelCoverTrue U 𝔫).Y', (OC.chart c).W) ≅
      Γ(yOrbUnr U 𝔫 (cuspCompOrbIdx OC c), (OC.chartOrb ⟦c⟧).W) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  haveI : IsOpenImmersion (yTrueUnrι U 𝔫 (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧)) :=
    isOpenImmersion_yTrueUnrι U 𝔫 _ _
  let D := OC.chartOrb ⟦c⟧
  let D₁ := chartOfYOrbUnr U 𝔫 (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧) D
  openImmersionAppLEIso D₁.hW ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom ≪≫
    openImmersionAppLEIso D.hW (yTrueUnrι U 𝔫 (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧))

lemma chart_fromSpec_eq_chartOrb {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫) :
    (OC.chart c).hW.fromSpec =
      Spec.map (chartOrbSectionIso OC c).inv ≫ (OC.chartOrb ⟦c⟧).hW.fromSpec ≫
        yTrueUnrι U 𝔫 (cuspCompOrbIdx OC c) (OC.compQ ⟦c⟧) ≫
        ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let o := cuspCompOrbIdx OC c; let q₀ := OC.compQ ⟦c⟧
  have : IsOpenImmersion (yTrueUnrι U 𝔫 o q₀) := isOpenImmersion_yTrueUnrι U 𝔫 o q₀
  let D := OC.chartOrb ⟦c⟧; let D₁ := chartOfYOrbUnr U 𝔫 o q₀ D
  let α := ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom
  have h1 : (OC.chart c).hW.fromSpec =
      Spec.map (openImmersionAppLEIso D₁.hW α).inv ≫ D₁.hW.fromSpec ≫ α :=
    openImmersion_fromSpec_eq_specMap_inv D₁.hW α
  have h2 : D₁.hW.fromSpec =
      Spec.map (openImmersionAppLEIso D.hW (yTrueUnrι U 𝔫 o q₀)).inv ≫
        D.hW.fromSpec ≫ yTrueUnrι U 𝔫 o q₀ :=
    openImmersion_fromSpec_eq_specMap_inv D.hW (yTrueUnrι U 𝔫 o q₀)
  have hstep : ∀ {A B C : CommRingCat.{0}} {X Y Z : Scheme.{0}}
      (f : B ⟶ A) (g : C ⟶ B) (a : Spec C ⟶ X) (b : X ⟶ Y) (d : Y ⟶ Z),
      Spec.map f ≫ ((Spec.map g ≫ a ≫ b) ≫ d) = Spec.map (g ≫ f) ≫ a ≫ b ≫ d := by
    intros; simp only [Spec.map_comp, Category.assoc]
  exact h1.trans ((congrArg (fun m ↦ Spec.map (openImmersionAppLEIso D₁.hW α).inv ≫ m ≫ α) h2).trans
    (hstep _ _ _ _ _))

lemma chart_φ_comp_sectionIso_inv {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (a : Γ(yOrbUnr U 𝔫 (cuspCompOrbIdx OC c), (OC.chartOrb ⟦c⟧).W)) :
    ((OC.chart c).φ ((chartOrbSectionIso OC c).inv.hom a)).1.1 =
      ((OC.chartOrb ⟦c⟧).φ a).1.1 := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have h1 : ((OC.chart c).φ ((chartOrbSectionIso OC c).inv.hom a)).1.1 =
      ((OC.chartOrb ⟦c⟧).φ ((chartOrbSectionIso OC c).hom.hom
        ((chartOrbSectionIso OC c).inv.hom a))).1.1 := rfl
  rw [h1, show (chartOrbSectionIso OC c).hom.hom ((chartOrbSectionIso OC c).inv.hom a) = a from
    ConcreteCategory.congr_hom (chartOrbSectionIso OC c).inv_hom_id a]

/-- Punctured morphism `ι_Y` into `augMinCompactOpen (U.G.X c_j) (U.G.C_aug c_j)`. -/
def ι_Y_of_OC (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (j_c : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) × OrbitQ 𝔫)
    (hL_ne : (OC.chart c).L ≠ ⊥) [(OC.chart c).U.FiniteIndex]
    (B_c : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) j_c.2
    (formalPuncturedSpec (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).toScheme ⟶
      (augMinCompactOpen (U.G.X c_j) (U.G.C_aug c_j)).toScheme :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  ι_sub_of_ι_cl hg OC c hL_ne B_c hbdry_c ≫
    levelCoverTrueSubOpenProj U 𝔫 (cuspCompOrbIdx OC c) (cuspCompQ OC c) ≫
    H_lin.factorToAugOpen (cuspCompOrbIdx OC c) (cuspCompQ OC c) j_c

lemma ι_Y_comp_ι_eq_chartOrb (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (hLin : HLinOrbCompat U.G 𝔫 H_lin)
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (c : CuspPUnramFin p 𝔫)
    (j_c : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (cuspCompOrbIdx OC c)) × OrbitQ 𝔫)
    (hL_ne : (OC.chart c).L ≠ ⊥) [(OC.chart c).U.FiniteIndex]
    (B_c : CompletedStalkHFracBundle (OC.chart c))
    (hbdry_c : ∀ y : (levelCoverTrue U 𝔫).Y', y ∉ levelCoverTrueAbelianOpen U 𝔫 →
      y ⤳ (OC.chart c).c → y = (OC.chart c).c ∨ y = (OC.chart c).genericPoint) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    let o := cuspCompOrbIdx OC c
    let c₀ := orbitBaseClass 𝔫 o
    let h_c := yTrueActElem U.G 𝔫 (OC.cuspStepG c) o (OC.compQ ⟦c⟧)
    let c_j := orbitClass 𝔫 c₀ j_c.2
    let φ_c : Γ(yOrbUnr U 𝔫 o, (OC.chartOrb ⟦c⟧).W) →+* (OC.chart c).T :=
      (OC.chart c).φ.comp (chartOrbSectionIso OC c).inv.hom
    ι_Y_of_OC hg H_lin OC c j_c hL_ne B_c hbdry_c ≫
        (augMinCompactOpen (U.G.X c_j) (U.G.C_aug c_j)).ι =
      (formalPuncturedSpec (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι ≫
        Spec.map (CommRingCat.ofHom φ_c) ≫ (OC.chartOrb ⟦c⟧).hW.fromSpec ≫
        yOrbUnrToGlobal U 𝔫 o ≫ yOrbμToMinCompact U.G 𝔫 c₀ (j_c.1 * h_c, j_c.2) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let : IsLocallyNoetherian (levelCoverTrue U 𝔫).Y' := isLocallyNoetherian_levelCoverTrue U 𝔫
  intro o c₀ h_c c_j φ_c
  let q₀ := OC.compQ ⟦c⟧; let q_c := cuspCompQ OC c
  let ι_sub := ι_sub_of_ι_cl hg OC c hL_ne B_c hbdry_c
  let jP := (formalPuncturedSpec (OC.chart c).T (FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O')).ι
  let p_orb := ι_sub ≫ levelCoverTrueSubOpenProj U 𝔫 o q_c ≫
    (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q_c⟩).hom ≫ (yOrbAbelianOpenμ U.G 𝔫 c₀).ι
  have h1 : ι_Y_of_OC hg H_lin OC c j_c hL_ne B_c hbdry_c ≫
        (augMinCompactOpen (U.G.X c_j) (U.G.C_aug c_j)).ι =
      p_orb ≫ yOrbμToMinCompact U.G 𝔫 c₀ j_c := by
    dsimp only [ι_Y_of_OC, p_orb]
    rw [hLin.factorToAugOpen_eq o q_c j_c, Category.assoc, Category.assoc, Category.assoc,
      orbToAug_comp_ι U.G 𝔫 o j_c]
    simp only [Category.assoc]; rfl
  have h2 : p_orb =
      jP ≫ Spec.map (CommRingCat.ofHom φ_c) ≫ (OC.chartOrb ⟦c⟧).hW.fromSpec ≫
        yOrbUnrToGlobal U 𝔫 o ≫ (yOrbActμ U.G 𝔫 c₀ h_c).asIso.hom := by
    apply (cancel_mono (yTrueιμ U.G 𝔫 o q_c)).mp
    have hproj : levelCoverTrueSubOpenProj U 𝔫 o q_c ≫
          (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q_c⟩).hom ≫
          (yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yTrueιμ U.G 𝔫 o q_c =
        (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
          levelCoverTrueToGlobal U 𝔫 := by
      rw [yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q_c⟩, ← Category.assoc,
        show levelCoverTrueSubOpenProj U 𝔫 o q_c ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q_c⟩).ι =
          (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫ levelCoverTrueOpenProj U 𝔫 from
          Scheme.Hom.resLE_comp_ι _ _,
        Category.assoc,
        show levelCoverTrueOpenProj U 𝔫 ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
          (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 from
          Scheme.Hom.resLE_comp_ι _ _]
    have hL : p_orb ≫ yTrueιμ U.G 𝔫 o q_c =
        (B_c.puncturedClosedMor hg hL_ne (levelCoverTrueAbelianOpen U 𝔫) hbdry_c ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι) ≫ levelCoverTrueToGlobal U 𝔫 := by
      have h1' : p_orb ≫ yTrueιμ U.G 𝔫 o q_c =
          ι_sub ≫ (levelCoverTrueSubOpen U 𝔫 ⟨o, q_c⟩).ι ≫
            (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 := by
        dsimp only [p_orb]; rw [Category.assoc, Category.assoc, Category.assoc, hproj]
      exact h1'.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ((levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫))
          (ι_sub_comp_eq_ι_cl hg OC c hL_ne B_c hbdry_c)).trans (Category.assoc _ _ _).symm))
    have hD_tr : Spec.map (CommRingCat.ofHom (OC.chart c).φ) ≫ (OC.chart c).hW.fromSpec =
        Spec.map (CommRingCat.ofHom φ_c) ≫ (OC.chartOrb ⟦c⟧).hW.fromSpec ≫
          yTrueUnrι U 𝔫 o q₀ ≫ ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom := by
      rw [chart_fromSpec_eq_chartOrb OC c, ← Category.assoc, ← Spec.map_comp]; rfl
    have hact_g : (yTrueUnrι U 𝔫 o q₀ ≫ ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom) ≫
          levelCoverTrueToGlobal U 𝔫 =
        yOrbUnrToGlobal U 𝔫 o ≫ (yOrbActμ U.G 𝔫 c₀ h_c).asIso.hom ≫ yTrueιμ U.G 𝔫 o q_c := by
      rw [yTrueUnrι_act U 𝔫 (OC.cuspStepG c) o q₀, Category.assoc, yTrueUnrι_toGlobal U 𝔫 o q_c,
        ← Category.assoc, yOrbUnrAct_toGlobal U 𝔫 o h_c, Category.assoc]
    have hpc := puncturedClosedMor_comp_eq_specMap_φ hg (OC.chart c) hL_ne B_c
      (levelCoverTrueAbelianOpen U 𝔫) hbdry_c
    calc p_orb ≫ yTrueιμ U.G 𝔫 o q_c
        = (jP ≫ (Spec.map (CommRingCat.ofHom (OC.chart c).φ) ≫ (OC.chart c).hW.fromSpec)) ≫
            levelCoverTrueToGlobal U 𝔫 := hL.trans (congrArg (· ≫ _) hpc)
      _ = jP ≫ Spec.map (CommRingCat.ofHom φ_c) ≫ (OC.chartOrb ⟦c⟧).hW.fromSpec ≫
            ((yTrueUnrι U 𝔫 o q₀ ≫ ((levelCoverTrue U 𝔫).σY' (OC.cuspStepG c)).asIso.hom) ≫
              levelCoverTrueToGlobal U 𝔫) := by
          rw [hD_tr, Category.assoc, Category.assoc, Category.assoc]
      _ = (jP ≫ Spec.map (CommRingCat.ofHom φ_c) ≫ (OC.chartOrb ⟦c⟧).hW.fromSpec ≫
            yOrbUnrToGlobal U 𝔫 o ≫ (yOrbActμ U.G 𝔫 c₀ h_c).asIso.hom) ≫ yTrueιμ U.G 𝔫 o q_c := by
          rw [hact_g]; simp only [Category.assoc]
  rw [h1, h2]
  simp only [Category.assoc]
  exact congrArg (fun m ↦ jP ≫ Spec.map (CommRingCat.ofHom φ_c) ≫
    (OC.chartOrb ⟦c⟧).hW.fromSpec ≫ yOrbUnrToGlobal U 𝔫 o ≫ m)
    (yOrbActHomμ_comp_yOrbμToMinCompact U.G 𝔫 c₀ h_c j_c)

/-- Abstract basic-open pullback relation connecting `mkPuncturedQExpHom` to `φ_c` and
`dominantFunctionFieldMap π`. -/
lemma qExp_pullback_mul_rel {Y Z : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    [AlgebraicGeometry.IsIntegral Z] {W_D : Y.Opens} (hWD : IsAffineOpen W_D)
    {c₀ : Y} (hc₀ : c₀ ∈ W_D)
    {T : Type} [CommRing T] [IsNoetherianRing T] [IsDomain T] [IsIntegrallyClosed T]
    (I : Ideal T) (hcodim : ∀ x ∉ formalPuncturedSpec T I, 2 ≤ Order.coheight x)
    (φ_c : Γ(Y, W_D) →+* T)
    (hφ_unit : ∀ s : Γ(Y, W_D), c₀ ∈ Y.basicOpen s → IsUnit (φ_c s))
    (π : Y ⟶ Z) [IsDominant π] (W : Z.Opens) (hcW : π c₀ ∈ W)
    (ι : (formalPuncturedSpec T I).toScheme ⟶ Z)
    (hι : ι = (formalPuncturedSpec T I).ι ≫ Spec.map (CommRingCat.ofHom φ_c) ≫ hWD.fromSpec ≫ π)
    (hle : (⊤ : (formalPuncturedSpec T I).toScheme.Opens) ≤ ι ⁻¹ᵁ W)
    (_hW_ne : Nonempty W) (f : Γ(Z, W)) :
    letI : Nonempty W_D := ⟨⟨c₀, hc₀⟩⟩
    ∃ (s t : Γ(Y, W_D)) (N : ℕ),
      IsUnit (φ_c s) ∧
      φ_c t = φ_c (s ^ N) * mkPuncturedQExpHom I hcodim ι W hle f ∧
      (Y.germToFunctionField W_D).hom t =
        (Y.germToFunctionField W_D).hom s ^ N *
          (dominantFunctionFieldMap π).hom ((Z.germToFunctionField W).hom f) := by
  let : Nonempty W_D := ⟨⟨c₀, hc₀⟩⟩
  obtain ⟨s, hs_le, hc_s⟩ := hWD.exists_basicOpen_le (V := W_D ⊓ π ⁻¹ᵁ W) ⟨c₀, hc₀, hcW⟩ hc₀
  have hs_W : Y.basicOpen s ≤ W_D := Y.basicOpen_le s
  have hs_πW : Y.basicOpen s ≤ π ⁻¹ᵁ W := hs_le.trans inf_le_right
  have : Nonempty (Y.basicOpen s) := ⟨⟨c₀, hc_s⟩⟩
  let f_pull : Γ(Y, Y.basicOpen s) := π.appLE W _ hs_πW f
  obtain ⟨t, N, hmul_bo⟩ : ∃ (t : Γ(Y, W_D)) (N : ℕ),
      Y.presheaf.map (homOfLE hs_W).op t = Y.presheaf.map (homOfLE hs_W).op (s ^ N) * f_pull := by
    have hloc := hWD.isLocalization_basicOpen s
    let : Algebra Γ(Y, W_D) Γ(Y, Y.basicOpen s) := (Y.presheaf.map (homOfLE hs_W).op).hom.toAlgebra
    obtain ⟨⟨t, s_pow⟩, ht_eq⟩ := @IsLocalization.surj _ _ _ _ _ _ hloc f_pull
    obtain ⟨N, hN_eq⟩ : ∃ n : ℕ, s ^ n = (s_pow : Γ(Y, W_D)) := s_pow.2
    exact ⟨t, N, ht_eq.symm.trans ((mul_comm f_pull _).trans
      (congrArg (fun x ↦ Y.presheaf.map (homOfLE hs_W).op x * f_pull) hN_eq.symm))⟩
  have hφs_u : IsUnit (φ_c s) := hφ_unit s hc_s
  let mT : Spec (.of T) ⟶ Y := Spec.map (CommRingCat.ofHom φ_c) ≫ hWD.fromSpec
  have hspec_s : (⊤ : (Spec (.of T)).Opens) ≤ mT ⁻¹ᵁ Y.basicOpen s := fun q _ ↦ by
    let p_q : Spec Γ(Y, W_D) := Spec.map (CommRingCat.ofHom φ_c) q
    change hWD.fromSpec p_q ∈ Y.basicOpen s
    rw [← Scheme.Hom.mem_preimage, hWD.fromSpec_preimage_basicOpen]
    change φ_c s ∉ q.asIdeal
    exact fun hmem ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hmem hφs_u)
  refine ⟨s, t, N, hφs_u, ?_, ?_⟩
  · apply puncturedFun_injective_of_hcodim I hcodim
    let jP := (formalPuncturedSpec T I).ι
    have hle_j : (⊤ : (formalPuncturedSpec T I).toScheme.Opens) ≤ (jP ≫ mT) ⁻¹ᵁ Y.basicOpen s :=
      fun x _ ↦ hspec_s (Set.mem_univ (jP x))
    have hφ_eq (u : Γ(Y, W_D)) :
        ((jP ≫ mT).appLE _ ⊤ hle_j).hom (Y.presheaf.map (homOfLE hs_W).op u) =
          puncturedFun T I (φ_c u) := by
      have h1 : (mT.appLE W_D ⊤ (fun x _ ↦ hWD.range_fromSpec.le ⟨_, rfl⟩)).hom u =
          (Scheme.ΓSpecIso (.of T)).inv (φ_c u) := by
        have h2 : (hWD.fromSpec.appLE W_D ⊤ (fun x _ ↦ hWD.range_fromSpec.le ⟨_, rfl⟩)).hom u =
            (Scheme.ΓSpecIso Γ(Y, W_D)).inv u := by
          have hc := appLE_comp_theta hWD.isoSpec.inv W_D.ι (U := W_D) (V := ⊤) (W := ⊤)
            (fun x _ ↦ x.2) (fun _ _ ↦ Set.mem_univ _) u
          have hi : W_D.topIso.hom.hom ((W_D.ι.appLE W_D ⊤ (fun x _ ↦ x.2)).hom u) = u := by
            change (W_D.ι.appLE W_D ⊤ (fun x _ ↦ x.2) ≫ W_D.topIso.hom) u = u
            have : W_D.ι.appLE W_D ⊤ (fun x _ ↦ x.2) = W_D.topIso.inv :=
              (Y.presheaf.map_comp _ _).symm
            rw [this, Iso.inv_hom_id]; rfl
          exact hc.symm.trans ((ConcreteCategory.congr_hom hWD.isoSpec_inv_appTop _).trans
            (congrArg (Scheme.ΓSpecIso Γ(Y, W_D)).inv.hom hi))
        rw [← appLE_comp_theta (Spec.map (CommRingCat.ofHom φ_c)) hWD.fromSpec (V := ⊤)
          (fun x _ ↦ hWD.range_fromSpec.le ⟨_, rfl⟩) (fun _ _ ↦ Set.mem_univ _) u, h2]
        exact (ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ_c)) u).symm
      rw [← appLE_comp_theta jP mT (V := ⊤) hspec_s (fun _ _ ↦ Set.mem_univ _)]
      have hres : (mT.appLE _ ⊤ hspec_s).hom (Y.presheaf.map (homOfLE hs_W).op u) =
          (mT.appLE W_D ⊤ (fun x _ ↦ hWD.range_fromSpec.le ⟨_, rfl⟩)).hom u :=
        ConcreteCategory.congr_hom (mT.map_appLE hspec_s (homOfLE hs_W).op) u
      rw [hres, h1]; rfl
    have hf_eq : ((jP ≫ mT).appLE _ ⊤ hle_j).hom f_pull =
        puncturedFun T I (mkPuncturedQExpHom I hcodim ι W hle f) := by
      rw [← puncturedFun_mkPuncturedQExpHom I hcodim ι W hle f,
        appLE_comp_theta (jP ≫ mT) π hs_πW hle_j f]
      have hι' : (jP ≫ mT) ≫ π = ι := by rw [hι]; simp only [jP, mT, Category.assoc]
      exact (fun {m₁ m₂ : (formalPuncturedSpec T I).toScheme ⟶ Z} (h : m₁ = m₂)
          (l₁ : _ ≤ m₁ ⁻¹ᵁ W) (l₂ : _ ≤ m₂ ⁻¹ᵁ W) ↦
          show (m₁.appLE W ⊤ l₁).hom f = (m₂.appLE W ⊤ l₂).hom f by cases h; rfl) hι' _ _
    have hm := congrArg ((jP ≫ mT).appLE _ ⊤ hle_j).hom hmul_bo
    rw [map_mul, hφ_eq t, hφ_eq (s ^ N), hf_eq] at hm
    have hpm : ∀ a b : T, puncturedFun T I (a * b) = puncturedFun T I a * puncturedFun T I b := by
      intro a b; change jP.appTop.hom ((Scheme.ΓSpecIso (.of T)).inv.hom (a * b)) = _
      rw [map_mul, map_mul]; rfl
    exact hm.trans (hpm _ _).symm
  · have hres (u : Γ(Y, W_D)) :
        (Y.germToFunctionField (Y.basicOpen s)).hom (Y.presheaf.map (homOfLE hs_W).op u) =
          (Y.germToFunctionField W_D).hom u :=
      ConcreteCategory.congr_hom (Y.presheaf.germ_res (homOfLE hs_W) (genericPoint Y)
        (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)) u
    have hpull : (Y.germToFunctionField (Y.basicOpen s)).hom f_pull =
        (dominantFunctionFieldMap π).hom ((Z.germToFunctionField W).hom f) := by
      have : Nonempty (π ⁻¹ᵁ W : Y.Opens) := ⟨⟨c₀, hcW⟩⟩
      exact (ConcreteCategory.congr_hom (Y.presheaf.germ_res (homOfLE hs_πW) (genericPoint Y)
        (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem _)) _).trans
        (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap π W).symm f)
    have h1 := congrArg (Y.germToFunctionField (Y.basicOpen s)).hom hmul_bo
    rw [map_mul, hres, hres, map_pow, hpull] at h1; exact h1

end PuncturedFactor

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
