module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.TameCuspLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.OrbitIndexDia
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperSecCuspLocusHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.AugIdealPrime
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Tame Cusp Section Membership in `rmAugCuspLocus`

Isolates `tameCusp_sec_mem_cuspLocus` and its abstract scheme-section helpers
from `ProperSecCuspLocus.lean`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence New New.Variety.ThetaNull
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section ProperSecCuspLocusTame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma mem_rmAugCuspCharLocus_of_fst_eq {O₁ O₂ T : Type} [CommRing O₁] [CommRing O₂]
    [AddCommGroup T] [Fintype T]
    {x₁ : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₁) : Scheme.{0})}
    {x₂ : (ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₂) : Scheme.{0})}
    (hfst : (Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₁) ⟶ _) x₁ =
      (Limits.prod.fst : ProjSpace (T ⊕ Unit) ⨯ Spec (.of O₂) ⟶ _) x₂)
    (hx : x₁ ∈ rmAugCuspCharLocus O₁ T) : x₂ ∈ rmAugCuspCharLocus O₂ T := by
  let _ := MvPolynomial.gradedAlgebra (R := ℤ) (σ := T ⊕ Unit)
  rcases hx with hx_star | hx_even
  · exact Or.inl (by change _ ∈ ProjectiveSpectrum.zeroLocus _ _; rw [← hfst]; exact hx_star)
  · right
    simp only [Set.mem_iUnion] at hx_even ⊢
    obtain ⟨H, hH, a, ha⟩ := hx_even
    exact ⟨H, hH, a, by change _ ∈ ProjectiveSpectrum.zeroLocus _ _; rw [← hfst]; exact ha⟩

private lemma specMap_equiv_genericPoint {O₁ O₂ : Type} [CommRing O₁] [CommRing O₂]
    [IsDomain O₁] [IsDomain O₂] (e : O₁ ≃+* O₂) :
    Spec.map (CommRingCat.ofHom e.toRingHom) (genericPoint (Spec (.of O₂))) =
      genericPoint (Spec (.of O₁)) := by
  rw [genericPoint_eq_bot_of_affine (.of O₂), genericPoint_eq_bot_of_affine (.of O₁)]
  apply PrimeSpectrum.ext
  change Ideal.comap e.toRingHom ⊥ = ⊥
  ext z
  simp only [Ideal.mem_comap, Ideal.mem_bot]
  exact map_eq_zero_iff e.toRingHom e.injective

private lemma specMap_comp_eval_genericPoint {O₁ O₂ R : Type}
    [CommRing O₁] [CommRing O₂] [CommRing R] [IsDomain O₁] [IsDomain O₂]
    (toUnr : O₁ →+* O₂) (htoinj : Function.Injective toUnr) (ev : R →+* O₁) :
    Spec.map (CommRingCat.ofHom (toUnr.comp ev)) (genericPoint (Spec (.of O₂))) =
      (⟨RingHom.ker ev, Ideal.comap_isPrime ev ⊥⟩ : PrimeSpectrum R) := by
  apply PrimeSpectrum.ext; ext b
  change toUnr (ev b) ∈ (genericPoint (Spec (.of O₂))).asIdeal ↔ ev b = 0
  rw [congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of O₂))]
  change toUnr (ev b) ∈ (⊥ : Ideal O₂) ↔ ev b = 0
  rw [Ideal.mem_bot]
  exact ⟨fun h ↦ htoinj (h.trans (map_zero toUnr).symm), fun h ↦ by rw [h, map_zero]⟩

private lemma chartMapBaseRing_section {O₁ O₂ : Type} [CommRing O₁] [CommRing O₂]
    [IsDomain O₁] [IsDomain O₂] [IsDiscreteValuationRing O₁] [IsDiscreteValuationRing O₂]
    [IsAdicComplete (maximalIdeal O₁) O₁] [IsAdicComplete (maximalIdeal O₂) O₂]
    {X : Scheme.{0}} [IsLocallyNoetherian X] {toBase : X ⟶ Spec (.of O₁)}
    (D : FormalCuspChartData (F := F) O₁ toBase) (e : O₁ ≃+* O₂)
    {toBase' : X ⟶ Spec (.of O₂)}
    (h : toBase' = toBase ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)) :
    (chartMapBaseRing D e h).section_ = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ D.section_ := by
  change Spec.map (CommRingCat.ofHom (e.toRingHom.comp D.evalHom)) ≫ D.hW.fromSpec =
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom D.evalHom) ≫ D.hW.fromSpec
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

theorem tameCusp_sec_mem_cuspLocus
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ((standardCuspChart_Y_tame_unr_cusp U hg c).section_ ≫ prY_tame_unr U c ≫
        rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)) (genericPoint (Spec (.of U.S.OUnr))) ∈
      rmAugCuspLocus (U.G.C0_aug c) := by
  classical
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let D_Z := standardCuspChart_Y_tame_unr_cusp U hg c
  let Sc := tameLocalSetupOfSetup U c
  have : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  have : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway _ _
  have : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := isNoetherianRing_cycAway _ _
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  have : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let hpb : IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase Gc.X Gc.C_aug)
      (Spec.map (CommRingCat.ofHom Sc.toUnr)) := IsPullback.of_hasPullback _ _
  let exζ₁ := exists_zetaLevelTorsionComplex_in_oGlob (P.t c) (U.G.he c) odd_one (U.G.hr c)
    (U.G.i c) U.G.M_glob m_aux ((U.G.hM_dvd_lev c).trans (dvd_mul_right U.G.M_glob m_aux))
  let exζT := exists_zetaLevelComplex_in_oGlob (P.t c) (U.G.e c) 1 (U.G.r c) U.G.M_glob m_aux
    (U.G.hM_dvd_base c)
  let d : PkgStandardCuspData pkg :=
    (exists_pkgStandardCuspData pkg hpb exζ₁.choose exζ₁.choose_spec exζT.choose exζT.choose_spec).some
  let D_pkg := FormalCuspChartData.ofPkgStandardCuspData pkg hpb d exζT.choose exζT.choose_spec
  let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let D_pkg_U := chartMapBaseRing D_pkg eUnr.symm rfl
  let w := exists_yTameUnr_iso_witness U hg c
  let eY := w.choose
  let eY_glob := w.choose_spec.choose
  let eC0 := w.choose_spec.choose_spec.choose
  obtain ⟨heY_base, heY_pr, heY_null, heC0_proj⟩ := w.choose_spec.choose_spec.choose_spec
  have hDZ_eq : D_Z.section_ = Spec.map (CommRingCat.ofHom eUnr.symm.toRingHom) ≫ D_pkg.section_ ≫ eY.hom := by
    have heY_base' : eY.hom ≫ sY_tame_unr U c =
        pkg.toBase_unr ≫ Spec.map (CommRingCat.ofHom eUnr.symm.symm.toRingHom) := heY_base
    change (chartOfOpenImmersion D_pkg_U eY.hom heY_base').section_ = _
    rw [chartOfOpenImmersion_section, chartMapBaseRing_section D_pkg eUnr.symm rfl, Category.assoc]
  have hcomp_gen : (D_Z.section_ ≫ prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))
        (genericPoint (Spec (.of U.S.OUnr))) =
      eC0.hom ((D_pkg.section_ ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
        (genericPoint (Spec (.of Sc.OUnr)))) := by
    rw [hDZ_eq, Category.assoc, Category.assoc, ← Category.assoc eY.hom, heY_pr,
      Category.assoc pkg.p_unr, heY_null]
    simp only [Scheme.Hom.comp_apply]
    rw [specMap_equiv_genericPoint eUnr.symm]
  change ((U.G.C0_aug c).proj ()).left ((D_Z.section_ ≫ prY_tame_unr U c ≫
      rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)) (genericPoint (Spec (.of U.S.OUnr)))) ∈
    rmAugCuspCharLocus U.G.OGlob _
  rw [hcomp_gen, ← Scheme.Hom.comp_apply, heC0_proj, Scheme.Hom.comp_apply]
  let hU_glob := (isProjEmbedding_rmAugC0Bundle Gc.C0_aug).exists_affine_chart (Sum.inl 0) |>.choose
  let ev := FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ _).subtype.comp
    (rmAugNullChartToFormalRingQ0 Gc.hιO exζT.choose exζT.choose_spec Gc.C0_aug))
  let c₀ : PrimeSpectrum Γ(Gc.C0_aug.scheme.left, (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) :=
    ⟨RingHom.ker ev, Ideal.comap_isPrime ev ⊥⟩
  have hmem_pt : (D_pkg.section_ ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
      (genericPoint (Spec (.of Sc.OUnr))) = hU_glob.fromSpec c₀ := by
    have hev_eq : (D_pkg.evalHom.comp ((pkg.p_unr.app _).hom.comp
        ((rmMinCompactAugToNull Gc.X Gc.C_aug).app _).hom)) = Sc.toUnr.comp ev := by
      refine RingHom.ext fun b ↦ ?_
      change FormalRingQ0Lat.constCoeffHom Sc.OUnr (d.φ_unr (pkg.p_unr.app _ _)) = Sc.toUnr (ev b)
      rw [d.hφ_C0 exζT.choose exζT.choose_spec b]
      change (if _ : (0 : F) ∈ (rmAugQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) :
          FractionalIdeal (𝓞 F)⁰ F) then Sc.toUnr (ev b) else 0) = Sc.toUnr (ev b)
      exact dite_eq_left (FractionalIdeal.zero_mem _)
    let f_pkg : Γ(Gc.C0_aug.scheme.left, (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) →+*
        Γ(pkg.Y_unr, D_pkg.W) :=
      ((pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug).app _).hom
    have hW1 : Spec.map (CommRingCat.ofHom f_pkg) ≫ hU_glob.fromSpec =
        D_pkg.hW.fromSpec ≫ (pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug) :=
      specMap_fromSpec_eq (pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug)
        hU_glob D_pkg.hW rfl f_pkg HEq.rfl
    have hsec_eq : D_pkg.section_ ≫ pkg.p_unr ≫ rmMinCompactAugToNull Gc.X Gc.C_aug =
        Spec.map (CommRingCat.ofHom (Sc.toUnr.comp ev)) ≫ hU_glob.fromSpec := by
      dsimp only [FormalCuspChartData.section_]
      rw [Category.assoc, ← hW1, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hf_eq : D_pkg.evalHom.comp f_pkg = Sc.toUnr.comp ev := by
        dsimp only [f_pkg]; rw [Scheme.Hom.comp_app]; exact hev_eq
      rw [hf_eq]
    rw [hsec_eq, Scheme.Hom.comp_apply]
    exact congrArg hU_glob.fromSpec (specMap_comp_eval_genericPoint Sc.toUnr Sc.toUnr_injective ev)
  rw [hmem_pt]
  have hfst : (Limits.prod.fst : ProjSpace _ ⨯ Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux)) ⟶ _)
        ((Gc.C0_aug.proj ()).left (hU_glob.fromSpec c₀)) =
      (Limits.prod.fst : ProjSpace _ ⨯ Spec (.of U.G.OGlob) ⟶ _) ((Limits.prod.map (𝟙 _)
        (specIsoOfRingEquiv eO).hom) ((Gc.C0_aug.proj ()).left (hU_glob.fromSpec c₀))) := by
    rw [← Scheme.Hom.comp_apply (Limits.prod.map (𝟙 _) (specIsoOfRingEquiv eO).hom) Limits.prod.fst,
      Limits.prod.map_fst, Category.comp_id]
  exact mem_rmAugCuspCharLocus_of_fst_eq hfst
    (genericCuspPoint_mem_rmAugCuspLocus (hr3 := U.G.hr3 c)
      Gc.hιO exζT.choose exζT.choose_spec Gc.C0_aug)

end ProperSecCuspLocusTame

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
