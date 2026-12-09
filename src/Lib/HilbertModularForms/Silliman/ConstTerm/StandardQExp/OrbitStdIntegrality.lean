module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.LocalFiniteness
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitGenericPt
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CanonTameCuspLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChartHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameChartEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameChartGeom
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrStdCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.HartogsHelpers
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Unconditional Integrality on `yOrbUnr` Near Standard `∞` (`OrbitStdIntegrality`)

Without assuming global finiteness of `yOrbμToMinCompact`:
1. Defines the abelian open `yOrbUnrAbOpen U 𝔫 o`, projections `yOrbUnrAbToGlobal`,
   `yOrbUnrAbToTrueAb`, and `yOrbUnrAbToUnramified : yOrbUnrAbOpen ⟶ unramifiedCurve U c_q`.
2. Proves `yOrbUnrAb_hartogs_bijective` (extending sections from `yOrbUnrAbOpen` across the
   codimension-`≥ 2` boundary of `yOrbUnr U 𝔫 o`).
3. Uses `canonYTameUnrChart_c_mem_cuspLocus` + `finite_preimage_yOrbUnrToTame_of_cusp` +
   `exists_isFinite_morphismRestrict_of_finite_preimage_singleton` to prove
   `yOrbUnrQExpO_mem_formalQSeries_of_tameW`: every section on `yOrbUnrToTame ⁻¹ᵁ D_Z.W` maps into
   `FormalQSeries F (yOrbUnrChartRefine U 𝔫 o j).M_hi U.S.OUnr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section AbelianOpenMaps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma primeToPNorm_dvd_orbitDGlob_trueSetup (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (U : TrueSetup P p 𝔫) :
    primeToPNorm p 𝔫 ∣ orbitDGlob U.G :=
  (primeToPNorm_dvd_mAuxTrue p 𝔫).trans (dvd_mul_left _ _)

/-- Abelian open `U'_orb ⊆ yOrbUnr U 𝔫 o` pulled back from `yOrbAbelianOpenμ`. -/
abbrev yOrbUnrAbOpen (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : (yOrbUnr U 𝔫 o).Opens :=
  yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)

/-- Restricted projection `U'_orb ⟶ (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme`. -/
def yOrbUnrAbToGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    (yOrbUnrAbOpen U 𝔫 o).toScheme ⟶ (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).toScheme :=
  (yOrbUnrToGlobal U 𝔫 o).resLE (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o))
    (yOrbUnrAbOpen U 𝔫 o) le_rfl

lemma yOrbUnrAbToGlobal_comp_ι (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    yOrbUnrAbToGlobal U 𝔫 o ≫ (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι =
      (yOrbUnrAbOpen U 𝔫 o).ι ≫ yOrbUnrToGlobal U 𝔫 o :=
  Scheme.Hom.resLE_comp_ι _ _

lemma yOrbUnrAbOpen_eq_preimage_yTrueUnrι (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yTrueUnrι U 𝔫 o q ⁻¹ᵁ levelCoverTrueAbelianOpen U 𝔫 = yOrbUnrAbOpen U 𝔫 o := by
  ext y
  change (yTrueUnrι U 𝔫 o q ≫ levelCoverTrueToGlobal U 𝔫) y ∈ yTrueAbelianOpenμ U.G 𝔫 ↔
    yOrbUnrToGlobal U 𝔫 o y ∈ yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  rw [yTrueUnrι_toGlobal, Scheme.Hom.comp_apply]
  exact mem_yTrueAbelianOpenμ_comp U.G 𝔫 o q (yOrbUnrToGlobal U 𝔫 o y)

/-- Component inclusion of abelian opens `U'_orb ⟶ (levelCoverTrueAbelianOpen U 𝔫).toScheme`. -/
def yOrbUnrAbToTrueAb (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    (yOrbUnrAbOpen U 𝔫 o).toScheme ⟶ (levelCoverTrueAbelianOpen U 𝔫).toScheme :=
  (yTrueUnrι U 𝔫 o q).resLE (levelCoverTrueAbelianOpen U 𝔫) (yOrbUnrAbOpen U 𝔫 o)
    (yOrbUnrAbOpen_eq_preimage_yTrueUnrι U 𝔫 o q).ge

lemma yOrbUnrAbToTrueAb_comp_ι (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yOrbUnrAbToTrueAb U 𝔫 o q ≫ (levelCoverTrueAbelianOpen U 𝔫).ι =
      (yOrbUnrAbOpen U 𝔫 o).ι ≫ yTrueUnrι U 𝔫 o q :=
  Scheme.Hom.resLE_comp_ι _ _

lemma yOrbUnrAbToTrueAb_comp_proj (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    yOrbUnrAbToTrueAb U 𝔫 o q ≫ levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫) =
      yOrbUnrAbToGlobal U 𝔫 o ≫
        (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι := by
  apply (cancel_mono (yTrueAbelianOpenμ U.G 𝔫).ι).mp
  have hinv : (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫
      (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
      (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ yTrueιμ U.G 𝔫 o q := by
    rw [← yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q⟩, Iso.inv_hom_id_assoc]
  have hp : levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫) ≫
      (yTrueAbelianOpenμ U.G 𝔫).ι =
      (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverOfFieldToGlobal U 𝔫 (orbitFieldFamμ U.G 𝔫) :=
    Scheme.Hom.resLE_comp_ι _ _
  calc (yOrbUnrAbToTrueAb U 𝔫 o q ≫ levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)) ≫
        (yTrueAbelianOpenμ U.G 𝔫).ι
      = yOrbUnrAbToTrueAb U 𝔫 o q ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
          levelCoverOfFieldToGlobal U 𝔫 (orbitFieldFamμ U.G 𝔫) :=
        (Category.assoc _ _ _).trans (congrArg _ hp)
    _ = ((yOrbUnrAbOpen U 𝔫 o).ι ≫ yTrueUnrι U 𝔫 o q) ≫
          levelCoverOfFieldToGlobal U 𝔫 (orbitFieldFamμ U.G 𝔫) :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (yOrbUnrAbToTrueAb_comp_ι U 𝔫 o q))
    _ = (yOrbUnrAbOpen U 𝔫 o).ι ≫ yOrbUnrToGlobal U 𝔫 o ≫ yTrueιμ U.G 𝔫 o q :=
        (Category.assoc _ _ _).trans (congrArg _ (yTrueUnrι_toGlobal U 𝔫 o q))
    _ = yOrbUnrAbToGlobal U 𝔫 o ≫
          (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ yTrueιμ U.G 𝔫 o q := by
        rw [← Category.assoc, ← yOrbUnrAbToGlobal_comp_ι, Category.assoc]
    _ = _ := by rw [← hinv, Category.assoc, Category.assoc]

/-- Canonical factor morphism `U'_orb ⟶ unramifiedCurve U c_q` lifting `orbToAug` over `U.S.OUnr`. -/
def yOrbUnrAbToUnramified (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    (yOrbUnrAbOpen U 𝔫 o).toScheme ⟶ unramifiedCurve U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let c₀ := orbitBaseClass 𝔫 o
  let c_q := orbitClass 𝔫 c₀ j.2
  pullback.lift
    (yOrbUnrAbToGlobal U 𝔫 o ≫ orbToAug U.G 𝔫 o j)
    ((yOrbUnrAbOpen U 𝔫 o).ι ≫ yOrbUnrBase U 𝔫 o)
    (by
      rw [Category.assoc, ← Category.assoc (orbToAug U.G 𝔫 o j), orbToAug_comp_ι,
        Category.assoc, yOrbμToMinCompact_base, ← Category.assoc, yOrbUnrAbToGlobal_comp_ι,
        Category.assoc, Category.assoc]
      exact congrArg ((yOrbUnrAbOpen U 𝔫 o).ι ≫ ·)
        (pullback.condition (f := yOrbBaseμ U.G 𝔫 c₀) (g := gUnr U)))

lemma yOrbUnrAbToUnramified_comp_uab (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    yOrbUnrAbToUnramified U 𝔫 o j ≫ unramifiedToUab U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) =
      yOrbUnrAbToGlobal U 𝔫 o ≫ orbToAbelian U.G 𝔫 o j := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

lemma yOrbUnrAbToUnramified_comp_toYTame (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    yOrbUnrAbToUnramified U 𝔫 o j ≫ unramifiedToYTame U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) =
      (yOrbUnrAbOpen U 𝔫 o).ι ≫ yOrbUnrToTame U 𝔫 o j := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  apply pullback.hom_ext
  · rw [Category.assoc, unramifiedToYTame_comp_prY]
    exact (pullback.lift_fst_assoc _ _ _ _).trans (by
      rw [Category.assoc, orbToAug_comp_ι, ← Category.assoc, yOrbUnrAbToGlobal_comp_ι,
        Category.assoc, Category.assoc, yOrbUnrToTame_toGlobal])
  · rw [Category.assoc, unramifiedToYTame_comp_sY]
    exact (pullback.lift_snd _ _ _).trans (by rw [Category.assoc, yOrbUnrToTame_base])

lemma yOrbUnrAbToUnramified_preimage_thetaOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    yOrbUnrAbToUnramified U 𝔫 o j ⁻¹ᵁ (unramifiedToUab U c_q ⁻¹ᵁ rmThetaOpen (U.G.X c_q) 0) =
      (yOrbUnrAbOpen U 𝔫 o).ι ⁻¹ᵁ (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ (canonYTameUnrChart U hg c_q).W) := by
  intro c_q
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  rw [← unramifiedToYTame_preimage_W U hg c_q, ← Scheme.Hom.comp_preimage,
    ← Scheme.Hom.comp_preimage, yOrbUnrAbToUnramified_comp_toYTame]

lemma two_le_coheight_yOrbUnrAbOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    ∀ x ∉ yOrbUnrAbOpen U 𝔫 o, 2 ≤ Order.coheight x := by
  intro x hx
  have hx' : yTrueUnrι U 𝔫 o q x ∉ levelCoverTrueAbelianOpen U 𝔫 := by
    change x ∉ yTrueUnrι U 𝔫 o q ⁻¹ᵁ levelCoverTrueAbelianOpen U 𝔫
    rwa [yOrbUnrAbOpen_eq_preimage_yTrueUnrι]
  have h2 := two_le_coheight_levelCoverTrueAbelianOpen hg U 𝔫 (yTrueUnrι U 𝔫 o q x) hx'
  rwa [coheight_eq_of_isOpenImmersion (yTrueUnrι U 𝔫 o q)] at h2

lemma yOrbUnrAb_hartogs_bijective (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (W : (yOrbUnr U 𝔫 o).Opens) :
    Function.Bijective
      (((yOrbUnrAbOpen U 𝔫 o).ι.appLE W ((yOrbUnrAbOpen U 𝔫 o).ι ⁻¹ᵁ W) le_rfl).hom) := by
  have _ : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  have _ : IsNormalScheme (yOrbUnr U 𝔫 o) := isNormalScheme_yOrbUnr U 𝔫 o
  have _ : IsLocallyNoetherian W.toScheme := isLocallyNoetherian_of_isOpenImmersion W.ι
  have _ : IsNormalScheme W.toScheme := IsNormalScheme.of_isOpenImmersion W.ι
  refine openImmersion_appLE_bijective_of_codim_two (yOrbUnrAbOpen U 𝔫 o).ι W
    ((yOrbUnrAbOpen U 𝔫 o).ι ⁻¹ᵁ W) rfl fun x hx ↦ ?_
  have hx_not : W.ι x ∉ yOrbUnrAbOpen U 𝔫 o := fun hmem ↦
    hx (by change W.ι x ∈ Set.range (yOrbUnrAbOpen U 𝔫 o).ι; exact ⟨⟨W.ι x, hmem⟩, rfl⟩)
  have h2 := two_le_coheight_yOrbUnrAbOpen U hg 𝔫 o q (W.ι x) hx_not
  rwa [coheight_eq_of_isOpenImmersion W.ι] at h2

end AbelianOpenMaps

section LocalFiniteIntegrality

private lemma isFinite_morphismRestrict_of_le {X Y : Scheme.{0}} (f : X ⟶ Y)
    {W V : Y.Opens} (hWV : W ≤ V) [IsFinite (f ∣_ V)] : IsFinite (f ∣_ W) := by
  let iY : W.toScheme ⟶ V.toScheme := Y.homOfLE hWV
  let iX : (f ⁻¹ᵁ W).toScheme ⟶ (f ⁻¹ᵁ V).toScheme := X.homOfLE (f.preimage_mono hWV)
  have hcomm : iX ≫ (f ∣_ V) = (f ∣_ W) ≫ iY := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι,
      Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
  have hpb_W : IsPullback (iX ≫ (f ⁻¹ᵁ V).ι) (f ∣_ W) f (iY ≫ V.ι) := by
    rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]; exact (isPullback_morphismRestrict f W).flip
  have hpb : IsPullback iX (f ∣_ W) (f ∣_ V) iY :=
    IsPullback.of_right hpb_W hcomm (isPullback_morphismRestrict f V).flip
  exact MorphismProperty.of_isPullback hpb inferInstance

private lemma isIntegral_app_of_isFinite_restrict {X Y : Scheme.{0}} (f : X ⟶ Y)
    {W : Y.Opens} (hW : IsAffineOpen W) [IsFinite (f ∣_ W)] (a : Γ(X, f ⁻¹ᵁ W)) :
    ∃ P_pol : Polynomial Γ(Y, W), P_pol.Monic ∧
      Polynomial.eval₂ (f.app W).hom a P_pol = 0 := by
  have _ : IsAffine W.toScheme := hW
  let g : (f ⁻¹ᵁ W).toScheme ⟶ W.toScheme := f ∣_ W
  let _ : Algebra Γ(W.toScheme, ⊤) Γ((f ⁻¹ᵁ W).toScheme, ⊤) := g.appTop.hom.toAlgebra
  obtain ⟨Q, hQ_mon, hQ_ev⟩ := (g.finite_appTop).to_isIntegral ((f ⁻¹ᵁ W).topIso.inv.hom a)
  refine ⟨Q.map W.topIso.hom.hom, hQ_mon.map W.topIso.hom.hom, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (f ⁻¹ᵁ W).topIso.inv).1
  rw [map_zero]
  change (f ⁻¹ᵁ W).topIso.inv.hom (Polynomial.eval₂ (f.app W).hom a (Q.map W.topIso.hom.hom)) = 0
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  have hring : ((f ⁻¹ᵁ W).topIso.inv.hom.comp (f.app W).hom).comp W.topIso.hom.hom = g.appTop.hom := by
    ext x
    have h1 : g.appTop (W.topIso.inv (W.topIso.hom x)) =
        (f ⁻¹ᵁ W).topIso.inv ((f.app W) (W.topIso.hom x)) := by
      have hsq : W.topIso.inv ≫ g.appTop = f.app W ≫ (f ⁻¹ᵁ W).topIso.inv := by
        have hW_ι : W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv := by
          rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
        have hV_ι : (f ⁻¹ᵁ W).ι.appLE (f ⁻¹ᵁ W) ⊤ (f ⁻¹ᵁ W).ι_preimage_self.ge =
            (f ⁻¹ᵁ W).topIso.inv := by
          rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
        have h1' : W.ι.appLE W ⊤ W.ι_preimage_self.ge ≫ g.appLE ⊤ ⊤ (g.preimage_top).ge =
            (g ≫ W.ι).appLE W ⊤ (by rw [Scheme.Hom.comp_preimage]; exact le_top.trans (g.preimage_mono W.ι_preimage_self.ge)) :=
          Scheme.Hom.appLE_comp_appLE g W.ι W ⊤ ⊤ W.ι_preimage_self.ge g.preimage_top.ge
        have h2' : f.appLE W (f ⁻¹ᵁ W) le_rfl ≫
              (f ⁻¹ᵁ W).ι.appLE (f ⁻¹ᵁ W) ⊤ (f ⁻¹ᵁ W).ι_preimage_self.ge =
            ((f ⁻¹ᵁ W).ι ≫ f).appLE W ⊤ (by rw [Scheme.Hom.comp_preimage]; exact (f ⁻¹ᵁ W).ι_preimage_self.ge) :=
          Scheme.Hom.appLE_comp_appLE (f ⁻¹ᵁ W).ι f W (f ⁻¹ᵁ W) ⊤ le_rfl (f ⁻¹ᵁ W).ι_preimage_self.ge
        have hcongr : ∀ {h₁ h₂ : (f ⁻¹ᵁ W).toScheme ⟶ Y} (hh : h₁ = h₂)
            (p₁ : ⊤ ≤ h₁ ⁻¹ᵁ W) (p₂ : ⊤ ≤ h₂ ⁻¹ᵁ W),
            h₁.appLE W ⊤ p₁ = h₂.appLE W ⊤ p₂ := by rintro _ _ rfl _ _; rfl
        rw [← hW_ι, ← hV_ι,
          show g.appTop = g.appLE ⊤ ⊤ g.preimage_top.ge from (Scheme.Hom.appLE_eq_app g).symm,
          show f.app W = f.appLE W (f ⁻¹ᵁ W) le_rfl from Scheme.Hom.app_eq_appLE f]
        exact h1'.trans ((hcongr (morphismRestrict_ι f W) _ _).trans h2'.symm)
      exact ConcreteCategory.congr_hom hsq (W.topIso.hom x)
    have hinv : W.topIso.inv (W.topIso.hom x) = x := ConcreteCategory.congr_hom W.topIso.hom_inv_id x
    rw [hinv] at h1
    exact h1.symm
  rw [hring]; exact hQ_ev

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **Local-Finiteness Integrality at Standard `∞`**: for ANY section `a` of `yOrbUnr U 𝔫 o` over
`yOrbUnrToTame ⁻¹ᵁ D_Z.W`, its standard-`∞` `q`-expansion lies in `FormalQSeries F ref.M_hi U.S.OUnr`
(unconditionally, without assuming global finiteness of `yOrbμToMinCompact`). -/
theorem yOrbUnrQExpO_mem_formalQSeries_of_tameW (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G) :
    let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
      @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
    let ref := yOrbUnrChartRefine U 𝔫 o j
    let cp := yOrbUnrStdCuspParams U 𝔫 o j
    let td := yOrbUnrStdTwistedQExp U 𝔫 o j hpr
    let D_Z := canonYTameUnrChart U hg c_q
    let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
    letI : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
    ∀ a : Γ(yOrbUnr U 𝔫 o, W_Y),
      ∃ q : FormalQSeries F ref.M_hi U.S.OUnr,
        algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _ q =
          formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
            (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom a)) := by
  intro c_q ref cp td D_Z W_Y a
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  have _ : IsIntegrallyClosed (FormalQSeries F ref.M_hi U.S.OUnr) :=
    isIntegrallyClosed_formalQSeries_of_dvr
  let π := yOrbUnrToTame U 𝔫 o j
  have _ : IsProper π := isProper_yOrbUnrToTame U 𝔫 o j
  have hfib : (π ⁻¹' {D_Z.c}).Finite :=
    finite_preimage_yOrbUnrToTame_of_cusp U 𝔫 o j (canonYTameUnrChart_c_mem_cuspLocus U hg c_q)
  obtain ⟨V, hcV, hfin_V⟩ :=
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton π D_Z.c hfib
  obtain ⟨r, hr_le, hcr⟩ :=
    D_Z.hW.exists_basicOpen_le (V := V ⊓ D_Z.W) ⟨D_Z.c, hcV, D_Z.hc_mem⟩ D_Z.hc_mem
  let W_r : (Y_tame_unr U c_q).Opens := (Y_tame_unr U c_q).basicOpen r
  have hW_r_aff : IsAffineOpen W_r := D_Z.hW.basicOpen r
  have hW_r_le_W : W_r ≤ D_Z.W := (Y_tame_unr U c_q).basicOpen_le r
  have hW_r_le_V : W_r ≤ V := hr_le.trans inf_le_left
  let _ : IsFinite (π ∣_ V) := hfin_V
  have _ : IsFinite (π ∣_ W_r) := isFinite_morphismRestrict_of_le π hW_r_le_V
  let W_Yr : (yOrbUnr U 𝔫 o).Opens := π ⁻¹ᵁ W_r
  have hW_Yr_le : W_Yr ≤ W_Y := π.preimage_mono hW_r_le_W
  let _ : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  let _ : Nonempty W_Yr := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, hcr⟩⟩
  let a_r : Γ(yOrbUnr U 𝔫 o, W_Yr) := (yOrbUnr U 𝔫 o).presheaf.map (homOfLE hW_Yr_le).op a
  obtain ⟨P_pol, hP_mon, hP_ev⟩ := isIntegral_app_of_isFinite_restrict π hW_r_aff a_r
  let ψ_Z : Γ(Y_tame_unr U c_q, D_Z.W) →+* FormalQSeries F ref.M_hi U.S.OUnr :=
    (formalQSeriesOfLe ref.hM₀_le U.S.OUnr).comp (tameChartQSeries U hg c_q)
  have hψ_r_unit : IsUnit (ψ_Z r) := by
    have hgerm_u : IsUnit ((Y_tame_unr U c_q).presheaf.germ D_Z.W D_Z.c D_Z.hc_mem r) :=
      ((Y_tame_unr U c_q).mem_basicOpen r D_Z.c D_Z.hc_mem).mp hcr
    have hφ_u : IsUnit (D_Z.φ r) := by
      rw [← D_Z.hψ_germ r]; exact hgerm_u.map D_Z.ψ
    have ht_u : IsUnit (tameChartQSeries U hg c_q r) := by
      let incl : D_Z.T →+* FormalQSeries F D_Z.M_hi U.S.OUnr :=
        (FormalRingQ0 _ _ _ U.S.OUnr).subtype.comp (FormalRingQ0Lat _ _ _ _ _ _ U.S.OUnr).subtype
      exact hφ_u.map incl
    exact ht_u.map (formalQSeriesOfLe ref.hM₀_le U.S.OUnr)
  let resZ : Γ(Y_tame_unr U c_q, D_Z.W) →+* Γ(Y_tame_unr U c_q, W_r) :=
    ((Y_tame_unr U c_q).presheaf.map (homOfLE hW_r_le_W).op).hom
  let _ : Algebra Γ(Y_tame_unr U c_q, D_Z.W) Γ(Y_tame_unr U c_q, W_r) := resZ.toAlgebra
  let _ : IsLocalization.Away r Γ(Y_tame_unr U c_q, W_r) := D_Z.hW.isLocalization_basicOpen r
  let ψ_r : Γ(Y_tame_unr U c_q, W_r) →+* FormalQSeries F ref.M_hi U.S.OUnr :=
    IsLocalization.Away.lift (x := r) (g := ψ_Z) hψ_r_unit
  let Φ := (formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr).comp (yOrbUnrQExpO U 𝔫 o td)
  have hcomp_eq : (algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _).comp ψ_r =
      (Φ.comp ((yOrbUnr U 𝔫 o).germToFunctionField W_Yr).hom).comp (π.app W_r).hom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers r) (RingHom.ext fun b ↦ ?_)
    change algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _ (ψ_r (resZ b)) =
      Φ (((yOrbUnr U 𝔫 o).germToFunctionField W_Yr).hom ((π.app W_r).hom (resZ b)))
    have hlift : ψ_r (resZ b) = ψ_Z b := IsLocalization.Away.lift_eq (x := r) (g := ψ_Z) hψ_r_unit b
    have hnat : (π.app W_r).hom (resZ b) =
        ((yOrbUnr U 𝔫 o).presheaf.map (homOfLE hW_Yr_le).op).hom ((π.app D_Z.W).hom b) :=
      ConcreteCategory.congr_hom (π.naturality (homOfLE hW_r_le_W).op) b
    have hgerm : ((yOrbUnr U 𝔫 o).germToFunctionField W_Yr).hom
          (((yOrbUnr U 𝔫 o).presheaf.map (homOfLE hW_Yr_le).op).hom ((π.app D_Z.W).hom b)) =
        ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom ((π.app D_Z.W).hom b) :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [hlift, hnat, hgerm]
    exact (yOrbUnrQExpO_comp_yOrbUnrToTame U hg 𝔫 o j td ref.hM₁_le ref.hM₀_le b).symm
  have hgerm_a : ((yOrbUnr U 𝔫 o).germToFunctionField W_Yr).hom a_r =
      ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom a :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hint : IsIntegral (FormalQSeries F ref.M_hi U.S.OUnr)
      (Φ (((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom a)) := by
    rw [← hgerm_a]
    refine ⟨P_pol.map ψ_r, hP_mon.map ψ_r, ?_⟩
    rw [Polynomial.eval₂_map, hcomp_eq]
    change Polynomial.eval₂ _ ((Φ.comp ((yOrbUnr U 𝔫 o).germToFunctionField W_Yr).hom) a_r) P_pol = 0
    rw [← Polynomial.hom_eval₂]
    exact (congrArg (Φ.comp ((yOrbUnr U 𝔫 o).germToFunctionField W_Yr).hom) hP_ev).trans (map_zero _)
  exact (isIntegrallyClosed_iff (FractionRing (FormalQSeries F ref.M_hi U.S.OUnr))).mp
    inferInstance hint

end LocalFiniteIntegrality

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
