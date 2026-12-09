module

public import Lib.HilbertModularForms.Geometry.Engine.QuotientOverVeroneseProj
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullbackBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitSegreQuotient
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Veronese

/-!
# Exact Norm-Bundle Pullback Identity

Proves the three twisting-sheaf pullback identities establishing that the descended ample line
bundle `ℒ_base := qDesc^* 𝒪_{Proj(vg.T)}(1)` on `Y_base := M / G` pulls back along `π : M ⟶ Y_base`
to the `vg.D`-th power of the `G`-equivariant norm bundle (without assuming `|G| ∈ Oˣ`):
1. `pullback_piSegre_mvProjTwistingOne`: `piSegre^* [𝒪_{Proj(G → σ)}(1)] = ∏_g π_g^* [𝒪_{Proj(σ)}(1)]`.
2. `pullback_projToVeronese_mvProjTwistingOne`: `projToVeronese^* [𝒪_{Proj(vg.T)}(1)] = [𝒪(1)]^{vg.D}`.
3. `pullback_projection_ℒ_base_eq`: `π^* [ℒ_base] = (∏_g (σM g⁻¹)^* [f^* 𝒪_σ(1)])^{vg.D}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Limits MonoidalCategory
  MvPolynomial New New.PointFn TauCeti TauCeti.AlgebraicGeometry TauCeti.GradedAlgebra
  TauCeti.InvariantQuotient TauCeti.MvPolynomial Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Segre pullback formula:**
`piSegre^* [𝒪_{Proj(G → σ)}(1)] = ∏_{g : G} π_g^* [𝒪_{Proj(σ)}(1)]`. -/
theorem pullback_piSegre_mvProjTwistingOne (O G σ : Type) [CommRing O] [Fintype G] :
    LineBundleClass.pullback (piSegre O G σ) (LineBundleClass.mk (mvProjTwistingOne O (G → σ))) =
      ∏ g : G, LineBundleClass.pullback ((Pi.π _ g : piProj O G σ ⟶ _).left)
        (LineBundleClass.mk (mvProjTwistingOne O σ)) := by
  rw [← lineBundleToClass_mvProjHyperplane O (G → σ), ← lineBundleToClass_pull]
  simp_rw [← lineBundleToClass_mvProjHyperplane O σ, ← lineBundleToClass_pull]
  let L_seg := (mvProjHyperplane O (G → σ)).pull (piSegre O G σ)
  let L_fac : G → New.LineBundle (piProj O G σ).left σ :=
    fun g ↦ (mvProjHyperplane O σ).pull ((Pi.π _ g : piProj O G σ ⟶ _).left)
  let L_prod := New.LineBundle.pi L_fac
  have hprod_cls : ∏ g : G, lineBundleToClass (L_fac g) = lineBundleToClass L_prod := by
    have h1 := congrArg (fun p ↦ newPicToLineBundleClass _ (Multiplicative.ofAdd p))
      (New.LineBundle.picClass_pi (N := L_fac) Finset.univ)
    rw [newPicToLineBundleClass_picClass] at h1
    change ∏ g : G, newPicToLineBundleClass _ (Multiplicative.ofAdd (L_fac g).picClass) =
      lineBundleToClass L_prod
    rw [h1, ← map_prod, ofAdd_sum]
  rw [hprod_cls]
  refine lineBundleToClass_eq_of_isIsomorphic (New.LineBundle.picClass_eq_iff.mp ?_)
  refine New.LineBundle.picClass_eq_of_le id (fun i ↦ ?_) (fun i k A t ht ↦ ?_)
  · change (⨅ g : G, (Pi.π _ g : piProj O G σ ⟶ _).left ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule σ O) (X (i g))) ≤
      piSegre O G σ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (G → σ) O) (X i)
    rw [piSegre_preimage_basicOpen]
    intro x hx
    rw [mem_piSegreChartOpen_iff]
    intro g
    exact (iInf_le (fun g : G ↦ (Pi.π _ g : piProj O G σ ⟶ _).left ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule σ O) (X (i g))) g) hx
  · have ht_open : New.LandsIn t ((piSegreCover O G σ).f i).opensRange := by
      rw [opensRange_piSegreCoverF]
      intro x _
      change t x ∈ piSegreChartOpen O i
      rw [mem_piSegreChartOpen_iff]
      intro g
      exact (iInf_le (fun g : G ↦ (Pi.π _ g : piProj O G σ ⟶ _).left ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule σ O) (X (i g))) g) (ht (Set.mem_univ x))
    let t' : Spec A ⟶ (piSegreChart O i).left :=
      IsOpenImmersion.lift ((piSegreCover O G σ).f i) t (by
        rintro _ ⟨x, rfl⟩
        exact ht_open (Set.mem_univ x))
    have ht'_fac : t' ≫ (piSegreCover O G σ).f i = t :=
      IsOpenImmersion.lift_fac ((piSegreCover O G σ).f i) t _
    have hlhs : L_prod.transition i k A t =
        ((t'.appTop ≫ (Scheme.ΓSpecIso A).hom).hom) (piSegreChartSection O i k) := by
      simp only [L_prod, L_fac, New.LineBundle.pi_transition, New.LineBundle.pull_transition,
        mvProjHyperplane, Finset.prod_apply]
      rw [piSegreChartSection, map_prod]
      refine Finset.prod_congr rfl fun g _ ↦ ?_
      change New.PointFn.ofSection
        (Proj.awayToSection (homogeneousSubmodule σ O) (X (i g))
          (Away.isLocalizationElem (mem_X O (i g)) (mem_X O (k g))))
        A (t ≫ (Pi.π _ g : piProj O G σ ⟶ _).left) = _
      have hcomp : t ≫ (Pi.π _ g : piProj O G σ ⟶ _).left =
          (t' ≫ (Pi.π _ g : piSegreChart O i ⟶ _).left) ≫
            Proj.awayι (homogeneousSubmodule σ O) (X (i g)) (mem_X O (i g)) one_pos := by
        rw [← ht'_fac, Category.assoc, Category.assoc]
        congr 1
        change ((piSegreCoverF O i) ≫ Pi.π _ g).left = _
        simp [piSegreCoverF]
      rw [hcomp, ofSection_awayToSection_comp_awayι, isLocalizationElem_X]
      simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
    have hrhs : L_seg.transition i k A t =
        ((t'.appTop ≫ (Scheme.ΓSpecIso A).hom).hom) (piSegreChartSection O i k) := by
      change New.PointFn.ofSection
        (Proj.awayToSection (homogeneousSubmodule (G → σ) O) (X i)
          (Away.isLocalizationElem (mem_X O i) (mem_X O k)))
        A (t ≫ piSegre O G σ) = _
      have hu_i : IsUnit (piSegreChartEval O i (X i)) := by simp [piSegreChartEval]
      have hcomp : t ≫ piSegre O G σ =
          (t' ≫ (piSegreChart O i).left.toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule (G → σ) O)
              (piSegreChartEval O i) (f := X i) hu_i))) ≫
            Proj.awayι (homogeneousSubmodule (G → σ) O) (X i) (mem_XI O i) one_pos := by
        rw [← ht'_fac, Category.assoc, piSegreCover_f_piSegre, piSegreChartHom]
        simpa [Category.assoc] using congrArg (t' ≫ ·)
          (Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (𝒜 := homogeneousSubmodule (G → σ) O)
            (piSegreChartEval O i) (piSegreChartEval_irrelevant O i) one_pos (mem_XI O i) hu_i)
      rw [hcomp, ofSection_awayToSection_comp_awayι]
      have hspec : (Scheme.ΓSpecIso _).inv ≫
            (t' ≫ (piSegreChart O i).left.toSpecΓ ≫
              Spec.map (CommRingCat.ofHom (Away.lift (homogeneousSubmodule (G → σ) O)
                (piSegreChartEval O i) (f := X i) hu_i))).appTop ≫
            (Scheme.ΓSpecIso A).hom =
          CommRingCat.ofHom (Away.lift (homogeneousSubmodule (G → σ) O)
            (piSegreChartEval O i) (f := X i) hu_i) ≫
            t'.appTop ≫ (Scheme.ΓSpecIso A).hom := by
        simp only [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc,
          Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc]
      rw [hspec]
      change (t'.appTop ≫ (Scheme.ΓSpecIso A).hom).hom
        (Away.lift (homogeneousSubmodule (G → σ) O) (piSegreChartEval O i) (f := X i) hu_i
          (Away.isLocalizationElem (mem_X O i) (mem_X O k))) = _
      rw [isLocalizationElem_X, awayXRatio_def, Away.lift_mk]
      simp [piSegreChartEval]
    exact hlhs.trans hrhs.symm

/-- **Veronese quotient pullback formula:**
`projToVeronese^* [𝒪_{Proj(vg.T)}(1)] = [𝒪_{Proj(κ)}(1)] ^ vg.D`. -/
theorem pullback_projToVeronese_mvProjTwistingOne (O κ G : Type) [CommRing O] [Group G]
    [MulAction G κ] [Fintype G] (vg : GradedVeroneseData O κ G) :
    LineBundleClass.pullback (projToVeronese O κ G vg)
        (LineBundleClass.mk (mvProjTwistingOne O vg.T)) =
      (LineBundleClass.mk (mvProjTwistingOne O κ)) ^ vg.D := by
  let 𝒜 := homogeneousSubmodule κ O
  have : NeZero vg.D := ⟨vg.hD.ne'⟩
  let v := (Proj.veroneseIso 𝒜 vg.D).hom
  let vInv := (Proj.veroneseIso 𝒜 vg.D).inv
  let gVer (t : vg.T) : veronese 𝒜 vg.D :=
    ⟨vgElem O κ G vg t, mem_veronese_of_mem (k := 1) (show vgElem O κ G vg t ∈ 𝒜 (vg.D * 1) from by
      rw [mul_one]; exact vgElem_mem O κ G vg t)⟩
  have hgVer_mem (t : vg.T) : gVer t ∈ veroneseGrading 𝒜 vg.D 1 := by
    rw [mem_veroneseGrading, mul_one]; exact vgElem_mem O κ G vg t
  let L_ver := (mvProjHyperplane O vg.T).pull (v ≫ projToVeronese O κ G vg)
  have hopen_eq (t : vg.T) : L_ver.opens t = Proj.basicOpen (veroneseGrading 𝒜 vg.D) (gVer t) := by
    change (v ≫ projToVeronese O κ G vg) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule vg.T O) (X t) = _
    rw [Scheme.Hom.comp_preimage, projToVeronese_preimage_basicOpen]
    exact Proj.veroneseIso_hom_preimage_basicOpen 𝒜 vg.D (gVer t)
  have hiso_ver : Nonempty ((Proj.twistingSheaf (veroneseGrading 𝒜 vg.D) 1) ≅
      lineBundleToModule L_ver) := by
    refine nonempty_iso_lineBundleToModule_of_trivializations L_ver
      (Proj.twistingSheaf (veroneseGrading 𝒜 vg.D) 1)
      (fun t ↦ Proj.twistingSheaf.chartIso 1 (gVer t) (hgVer_mem t)
        (L_ver.opens t) (hopen_eq t).le)
      fun t₁ t₂ ↦ ?_
    have htrans : lineBundleTransSection L_ver t₁ t₂ =
        (Proj (veroneseGrading 𝒜 vg.D)).presheaf.map
          (homOfLE (inf_le_left.trans (hopen_eq t₁).le :
            L_ver.opens t₁ ⊓ L_ver.opens t₂ ≤
              Proj.basicOpen (veroneseGrading 𝒜 vg.D) (gVer t₁))).op
          (Proj.awayToSection (veroneseGrading 𝒜 vg.D) (gVer t₁)
            (Away.isLocalizationElem (hgVer_mem t₁) (hgVer_mem t₂))) := by
      refine ofSection_injective_on fun A pt hpt ↦ ?_
      rw [ofSection_lineBundleTransSection L_ver t₁ t₂ A pt hpt,
        New.PointFn.ofSection_map _ _ hpt]
      have hpt1 : New.LandsIn pt
          (Proj.awayι (veroneseGrading 𝒜 vg.D) (gVer t₁) (hgVer_mem t₁) one_pos).opensRange := by
        rw [Proj.opensRange_awayι, ← hopen_eq t₁]
        exact (New.landsIn_inf.1 hpt).1
      let pt' : Spec A ⟶ Spec (.of (Away (veroneseGrading 𝒜 vg.D) (gVer t₁))) :=
        IsOpenImmersion.lift (Proj.awayι (veroneseGrading 𝒜 vg.D) (gVer t₁) (hgVer_mem t₁) one_pos)
          pt (by rintro _ ⟨x, rfl⟩; exact hpt1 (Set.mem_univ x))
      have hpt'_fac :
          pt' ≫ Proj.awayι (veroneseGrading 𝒜 vg.D) (gVer t₁) (hgVer_mem t₁) one_pos = pt :=
        IsOpenImmersion.lift_fac _ _ _
      have hcomp_v : pt ≫ v ≫ projToVeronese O κ G vg =
          (pt' ≫ Spec.map (CommRingCat.ofHom (awayVeroneseEquiv (gVer t₁)).symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (veroneseLift O κ G vg t₁))) ≫
            Proj.awayι (homogeneousSubmodule vg.T O) (X t₁) (mem_X O t₁) one_pos := by
        rw [← hpt'_fac, Category.assoc, Category.assoc]
        congr 1
        rw [← Category.assoc, Proj.awayι_veroneseIso_hom 𝒜 vg.D (hgVer_mem t₁) one_pos,
          Category.assoc, Category.assoc]
        congr 1
        have h1 : Proj.awayι 𝒜 (gVer t₁ : MvPolynomial κ O)
              (mem_veroneseGrading.1 (hgVer_mem t₁)) (Nat.mul_pos vg.hD one_pos) =
            Proj.awayι 𝒜 (vgElem O κ G vg t₁) (vgElem_mem O κ G vg t₁) vg.hD := by
          congr 2; exact mul_one vg.D
        rw [h1, awayι_comp_projToVeronese O κ G vg t₁]
      change New.PointFn.ofSection
        (Proj.awayToSection (homogeneousSubmodule vg.T O) (X t₁)
          (Away.isLocalizationElem (mem_X O t₁) (mem_X O t₂)))
        A (pt ≫ v ≫ projToVeronese O κ G vg) =
        New.PointFn.ofSection (Proj.awayToSection (veroneseGrading 𝒜 vg.D) (gVer t₁)
          (Away.isLocalizationElem (hgVer_mem t₁) (hgVer_mem t₂))) A pt
      rw [hcomp_v, ofSection_awayToSection_comp_awayι, ← hpt'_fac,
        ofSection_awayToSection_comp_awayι]
      have hspec : (Scheme.ΓSpecIso _).inv ≫
            (pt' ≫ Spec.map (CommRingCat.ofHom (awayVeroneseEquiv (gVer t₁)).symm.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (veroneseLift O κ G vg t₁))).appTop ≫
            (Scheme.ΓSpecIso A).hom =
          CommRingCat.ofHom (veroneseLift O κ G vg t₁) ≫
            CommRingCat.ofHom (awayVeroneseEquiv (gVer t₁)).symm.toRingHom ≫
            (Scheme.ΓSpecIso _).inv ≫ pt'.appTop ≫ (Scheme.ΓSpecIso A).hom := by
        simp only [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc]
      rw [hspec]
      change ((Scheme.ΓSpecIso _).inv ≫ pt'.appTop ≫ (Scheme.ΓSpecIso A).hom).hom
        ((awayVeroneseEquiv (gVer t₁)).symm
          (veroneseLift O κ G vg t₁ (Away.isLocalizationElem (mem_X O t₁) (mem_X O t₂)))) =
        ((Scheme.ΓSpecIso _).inv ≫ pt'.appTop ≫ (Scheme.ΓSpecIso A).hom).hom
          (Away.isLocalizationElem (hgVer_mem t₁) (hgVer_mem t₂))
      congr 1
      rw [isLocalizationElem_X, awayXRatio_def]
      have hlift : veroneseLift O κ G vg t₁ (Away.mk (homogeneousSubmodule vg.T O)
            (mem_X O t₁) 1 (X t₂) (by simpa [one_smul] using mem_X O t₂)) =
          Away.mk 𝒜 (vgElem_mem O κ G vg t₁) 1 (vgElem O κ G vg t₂)
            (show vgElem O κ G vg t₂ ∈ 𝒜 (1 • vg.D) from by
              simpa [𝒜, one_smul] using vgElem_mem O κ G vg t₂) := by
        dsimp only [𝒜]
        simp [veroneseLift, veroneseEval, Away.lift_mk]
      rw [hlift]
      apply (awayVeroneseEquiv (gVer t₁)).injective
      rw [AlgEquiv.apply_symm_apply]
      apply HomogeneousLocalization.val_injective
      rw [val_awayVeroneseEquiv]
      simp only [Away.isLocalizationElem, Away.val_mk, pow_one, Localization.mk_eq_mk']
      erw [IsLocalization.map_mk']
      rfl
    have hgen_v (t : vg.T) : (Proj.twistingSheaf.chartIso 1 (gVer t) (hgVer_mem t)
        (L_ver.opens t) (hopen_eq t).le).hom.val.app
          (Opposite.op (Over.mk (𝟙 (L_ver.opens t))))
          (1 : Γ(Proj (veroneseGrading 𝒜 vg.D), L_ver.opens t)) =
        Proj.twistingSheaf.chartGenerator 1 (gVer t) (hgVer_mem t)
          (L_ver.opens t) (hopen_eq t).le := by
      erw [Proj.twistingSheaf.chartIso_hom_app_apply]
      simp only [Proj.twistingSheaf.chartSectionsLinearEquiv_apply, one_smul]
      rfl
    rw [hgen_v t₂, hgen_v t₁, htrans, Proj.twistingSheaf.res_chartGenerator,
      Proj.twistingSheaf.res_chartGenerator]
    refine Proj.twistingSheaf.ext fun x ↦ ?_
    erw [Proj.twistingSheaf.smul_apply, Proj.twistingSheaf.chartGenerator_apply,
      Proj.twistingSheaf.chartGenerator_apply]
    have hcoord : (((Proj (veroneseGrading 𝒜 vg.D)).presheaf.map
        (homOfLE (inf_le_left.trans (hopen_eq t₁).le :
          L_ver.opens t₁ ⊓ L_ver.opens t₂ ≤
            Proj.basicOpen (veroneseGrading 𝒜 vg.D) (gVer t₁))).op
        (Proj.awayToSection (veroneseGrading 𝒜 vg.D) (gVer t₁)
          (Away.isLocalizationElem (hgVer_mem t₁) (hgVer_mem t₂)))).val x).val =
        Localization.mk (gVer t₂ ^ 1) ⟨gVer t₁ ^ 1,
          fun h ↦ ((hopen_eq t₁).le x.2.1) (x.1.isPrime.mem_of_pow_mem 1 h)⟩ := rfl
    erw [hcoord, Localization.mk_mul]
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
    simp only [Submonoid.coe_mul, show (-1 : ℤ).toNat = 0 from rfl,
      show (1 : ℤ).toNat = 1 from rfl, pow_zero, pow_one, mul_one, one_mul]
    exact mul_comm _ _
  obtain ⟨e_ver⟩ := hiso_ver
  have h1 : LineBundleClass.pullback (projToVeronese O κ G vg)
      (LineBundleClass.mk (mvProjTwistingOne O vg.T)) =
      LineBundleClass.pullback vInv (lineBundleToClass L_ver) := by
    rw [← lineBundleToClass_mvProjHyperplane O vg.T, ← lineBundleToClass_pull,
      ← lineBundleToClass_pull]
    congr 1
    dsimp only [L_ver]
    rw [← New.LineBundle.pull_comp, ← Category.assoc]
    have hid : vInv ≫ v = 𝟙 (Proj 𝒜) := (Proj.veroneseIso 𝒜 vg.D).inv_hom_id
    rw [hid, Category.id_comp]
  rw [h1]
  have hinv_tw : SheafOfModules.isInvertible (Proj (veroneseGrading 𝒜 vg.D))
      (Proj.twistingSheaf (veroneseGrading 𝒜 vg.D) 1) :=
    (SheafOfModules.isInvertible (Proj (veroneseGrading 𝒜 vg.D))).prop_of_iso e_ver.symm
      (isInvertible_lineBundleToModule L_ver)
  have hL_ver : lineBundleToClass L_ver =
      LineBundleClass.mk ⟨Proj.twistingSheaf (veroneseGrading 𝒜 vg.D) 1, hinv_tw⟩ :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨e_ver.symm⟩
  rw [hL_ver, LineBundleClass.pullback_mk]
  have hpb_ver : ((InvertibleSheaf.pullback vInv).obj
      ⟨Proj.twistingSheaf (veroneseGrading 𝒜 vg.D) 1, hinv_tw⟩).obj ≅
      Proj.twistingSheaf 𝒜 (vg.D : ℤ) := by
    have h := Proj.pullbackVeroneseTwistingSheafIso 𝒜 vg.D 1
    simpa [vInv, mul_one] using h
  have hinv_D := Proj.isInvertible_twistingSheaf_of_iSup_eq_top (X : κ → MvPolynomial κ O)
    (mem_X O) (Proj.iSup_basicOpen_eq_top _ _ (irrelevant_eq_span_X κ O).le) (vg.D : ℤ)
  have h2 : LineBundleClass.mk ((InvertibleSheaf.pullback vInv).obj
      ⟨Proj.twistingSheaf (veroneseGrading 𝒜 vg.D) 1, hinv_tw⟩) =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 (vg.D : ℤ), hinv_D⟩ :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨hpb_ver⟩
  rw [h2]
  have hzpow := Proj.lineBundleClass_twistingSheaf_eq_zpow (X : κ → MvPolynomial κ O)
    (mem_X O) (Proj.iSup_basicOpen_eq_top _ _ (irrelevant_eq_span_X κ O).le) (vg.D : ℤ)
  rw [zpow_natCast] at hzpow
  exact hzpow

attribute [local instance] funLeftMulAction

/-- **Exact Norm-Bundle Pullback Identity (`π^* [ℒ_base] = (∏_g (σM g⁻¹)^* [f^* 𝒪(1)])^{vg.D}`):**
pulling back the descended ample line bundle `ℒ_base := qDesc^* 𝒪_{Proj(vg.T)}(1)` along the finite
quotient projection `π : M ⟶ quotient σM` yields the `vg.D`-th power of the `G`-equivariant norm
bundle `⊗_{g : G} (σM g⁻¹)^* (f^* 𝒪_{Proj(σ)}(1))`, with ZERO `|G| ∈ Oˣ` hypothesis. -/
theorem pullback_projection_ℒ_base_eq
    (O G σ : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O]
    [Group G] [Fintype G] [DecidableEq G] [Fintype σ]
    {M : Scheme.{0}} [IsReduced M] {sM : M ⟶ Spec (.of O)}
    (σM : G →* Aut M) (hσM_over : ∀ g : G, (σM g).asIso.hom ≫ sM = sM)
    (f : M ⟶ Proj (homogeneousSubmodule σ O)) [IsFinite f]
    (hf_over : f ≫ Proj.toSpecCoeff (homogeneousSubmodule σ O) = sM)
    (vg : GradedVeroneseData O (G → σ) G) :
    letI := vg.fintypeT
    let ν := orbitSegreHom O G σ σM hσM_over f hf_over
    haveI : IsFinite ν := isFinite_orbitSegreHom O G σ σM hσM_over f hf_over
    let hσM := hasInvariantAffineCover_of_veronese O (G → σ) G σM vg ν
      (orbitSegreHom_equivariant O G σ σM hσM_over f hf_over)
    let qDesc := quotProjDesc O (G → σ) G σM vg ν
      (orbitSegreHom_equivariant O G σ σM hσM_over f hf_over)
    let ℒ_base : InvertibleSheaf (quotient σM) :=
      (InvertibleSheaf.pullback (qDesc ≫ (projSpaceProdSpecIsoProjMvPoly O vg.T).inv ≫
        Limits.prod.fst)).obj (projSpaceTwistingSheafOne vg.T)
    LineBundleClass.pullback (projection σM hσM) (LineBundleClass.mk ℒ_base) =
      (∏ g : G, LineBundleClass.pullback ((σM g⁻¹).asIso.hom ≫ f)
        (LineBundleClass.mk (mvProjTwistingOne O σ))) ^ vg.D := by
  intro ν hσM qDesc ℒ_base
  have : IsFinite ν := isFinite_orbitSegreHom O G σ σM hσM_over f hf_over
  have hℒ : LineBundleClass.mk ℒ_base =
      LineBundleClass.pullback qDesc (LineBundleClass.mk (mvProjTwistingOne O vg.T)) := by
    rw [mvProjTwistingOne_eq_projSpacePullback O vg.T]
    dsimp only [ℒ_base]
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp]
  rw [hℒ, LineBundleClass.pullback_comp,
    projection_quotProjDesc O (G → σ) G σM vg ν
      (orbitSegreHom_equivariant O G σ σM hσM_over f hf_over),
    ← LineBundleClass.pullback_comp, pullback_projToVeronese_mvProjTwistingOne O (G → σ) G vg,
    LineBundleClass.pullback_pow]
  congr 1
  dsimp only [ν, orbitSegreHom]
  rw [← LineBundleClass.pullback_comp, pullback_piSegre_mvProjTwistingOne O G σ,
    ← LineBundleClass.pullbackHom_apply, map_prod]
  refine Finset.prod_congr rfl fun g _ ↦ ?_
  rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
  have hcomp : (orbitProdHom O G σ σM hσM_over f hf_over).left ≫
      (Pi.π _ g : piProj O G σ ⟶ _).left = (σM g⁻¹).asIso.hom ≫ f := by
    change (orbitProdHom O G σ σM hσM_over f hf_over ≫ Pi.π _ g).left = _
    simp [orbitProdHom]
  rw [hcomp]

end Lib.HilbertModularForms.Silliman.ConstTerm
