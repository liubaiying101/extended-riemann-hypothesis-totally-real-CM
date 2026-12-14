module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertAmpleAffine
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1BaseChange
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Global Sections of Abelian Schemes and Orthogonal Idempotent Splitting

1. `abelian_appTop_zeroSection_inv`: for a reduced locally Noetherian scheme `S`, an abelian scheme
   `A → S`, and `M` with `RelProjEmbedding A M`, `A.toOver.hom.appTop : Γ(S, ⊤) ⟶ Γ(A, ⊤)` is
   bijective with two-sided inverse `A.zeroSection.appTop`. Consequently every `S`-endomorphism
   `t : A ⟶ A` acts as the identity on `Γ(A, ⊤)` (`abelian_endo_appTop_eq_id`).
2. `isFiniteLocallyFree_image_idempotent`: for any idempotent `e : E.obj ⟶ E.obj` on a finite
   locally free sheaf `E`, `image e` is finite locally free, split-retract of `E.obj`.
3. `biproductIso_of_orthogonalIdempotents`: a finite family of orthogonal idempotents summing to
   `𝟙 E` in `X.Modules` yields `E ≅ ⨁ i, image (e i)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private def pullbackFstIsoOfIsIso {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsIso g] :
    pullback f g ≅ X where
  hom := pullback.fst f g
  inv := pullback.lift (𝟙 X) (f ≫ inv g) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · simp [← cancel_mono g, pullback.condition]
  inv_hom_id := by simp

private lemma abelian_isProjectiveOver_of_relProj {R : Type} [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (M : InvertibleSheaf A.toScheme)
    (hproj : RelProjEmbedding A M) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    A.toScheme.IsProjectiveOver R := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  obtain ⟨V, _, _, _, j, hj_cl, hj_spec, -⟩ := hproj R (𝟙 (Spec (.of R)))
  let e1 : (A.baseChange (𝟙 (Spec (.of R)))).toScheme ≅ A.toScheme :=
    pullbackFstIsoOfIsIso A.toOver.hom (𝟙 (Spec (.of R)))
  have he1_hom : e1.inv ≫ (A.baseChange (𝟙 (Spec (.of R)))).toOver.hom = A.toOver.hom := by
    change pullback.lift (𝟙 A.toScheme) (A.toOver.hom ≫ inv (𝟙 _)) _ ≫
      pullback.snd A.toOver.hom (𝟙 (Spec (.of R))) = A.toOver.hom
    simp
  let j' : A.toScheme ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) := e1.inv ≫ j
  have : IsClosedImmersion j' := inferInstance
  have hj'_spec : j' ≫ (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R V) ↘ Spec (.of R)) =
      A.toScheme ↘ Spec (.of R) := by
    rw [Category.assoc, hj_spec]; exact he1_hom
  exact ⟨V, inferInstance, inferInstance, inferInstance, j', inferInstance, ⟨hj'_spec⟩⟩

private lemma abelian_affine_appTop_surjective {R : Type} [CommRing R]
    [IsNoetherianRing R] [_root_.IsReduced R]
    (A : AbelianScheme (Spec (.of R))) (M : InvertibleSheaf A.toScheme)
    (hproj : RelProjEmbedding A M) :
    Function.Surjective A.toOver.hom.appTop.hom := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have hP : A.toScheme.IsProjectiveOver R := abelian_isProjectiveOver_of_relProj A M hproj
  have hfin := abelian_cohomology_finite_of_isProjectiveOver R A hP
  obtain ⟨eH0⟩ := abelianH0_free_baseChange R R A hfin
  let idSpec : Spec (.of R) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R))
  have hid : idSpec = 𝟙 (Spec (.of R)) := by
    have : CommRingCat.ofHom (algebraMap R R) = 𝟙 (CommRingCat.of R) := rfl
    dsimp only [idSpec]; rw [this, Spec.map_id]
  have : IsIso idSpec := by rw [hid]; infer_instance
  let e1 : (A.baseChange idSpec).toScheme ≅ A.toScheme :=
    pullbackFstIsoOfIsIso A.toOver.hom idSpec
  have he1_over : e1.hom ≫ A.toOver.hom = (A.baseChange idSpec).toOver.hom := by
    change pullback.fst A.toOver.hom idSpec ≫ A.toOver.hom = pullback.snd A.toOver.hom idSpec
    rw [pullback.condition, hid, Category.comp_id]
  let A' := A.baseChange idSpec
  let _ : A'.toScheme.Over (Spec (.of R)) := ⟨A'.toOver.hom⟩
  let _ : Algebra R Γ(A'.toScheme, ⊤) :=
    ((A'.toScheme.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let eΓ' : Γ(A'.toScheme, ⊤) ≃ₗ[R] R :=
    ((cohomologyZeroBaseLinearEquiv R A'.toScheme _).trans
      (structureSheafSectionsBaseLinearEquiv R A'.toScheme)).symm.trans eH0
  let π0 : Γ(A'.toScheme, ⊤) ⟶ CommRingCat.of R := A'.zeroSection.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom
  have hπ0 (r : R) : π0.hom (algebraMap R Γ(A'.toScheme, ⊤) r) = r := by
    change ((A'.toScheme.baseRingToStructurePresheaf R).app (op ⊤) ≫ π0) r = r
    rw [Scheme.baseRingToStructurePresheaf_app_top]
    have hcomp : A'.toOver.hom.appTop ≫ A'.zeroSection.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, A'.zeroSection_comp_toOver_hom, Scheme.Hom.id_appTop]
    have hbase : CommRingCat.ofHom (baseRingToGlobalSections R A'.toScheme) =
        (Scheme.ΓSpecIso (.of R)).inv ≫ A'.toOver.hom.appTop := by
      ext c; exact baseRingToGlobalSections_apply R A'.toScheme c
    change (CommRingCat.ofHom (baseRingToGlobalSections R A'.toScheme) ≫ π0) r = r
    rw [hbase, Category.assoc]; dsimp only [π0]
    rw [← Category.assoc A'.toOver.hom.appTop, hcomp, Category.id_comp, Iso.inv_hom_id]; rfl
  let ι : R →ₗ[R] Γ(A'.toScheme, ⊤) := Algebra.linearMap R Γ(A'.toScheme, ⊤)
  let π : Γ(A'.toScheme, ⊤) →ₗ[R] R :=
    { toFun := π0.hom, map_add' := map_add π0.hom
      map_smul' r x := by rw [Algebra.smul_def, map_mul, hπ0 r, smul_eq_mul, RingHom.id_apply] }
  let f : R →ₗ[R] R := eΓ'.toLinearMap.comp ι
  let g : R →ₗ[R] R := π.comp eΓ'.symm.toLinearMap
  have hgf : g (f 1) = 1 := by
    change π (eΓ'.symm (eΓ' (ι 1))) = 1
    rw [eΓ'.symm_apply_apply]; exact hπ0 1
  have hu : IsUnit (f 1) := by
    refine isUnit_iff_exists_inv.mpr ⟨g 1, ?_⟩
    have h1 : g (f 1) = f 1 * g 1 := by
      calc g (f 1) = g (f 1 • (1 : R)) := by rw [smul_eq_mul, mul_one]
        _ = f 1 * g 1 := by rw [_root_.map_smul, smul_eq_mul]
    rw [← h1, hgf]
  have hf_surj : Function.Surjective f := fun y ↦ by
    refine ⟨(hu.unit⁻¹ : Rˣ) * y, ?_⟩
    calc f ((hu.unit⁻¹ : Rˣ) * y) = ((hu.unit⁻¹ : Rˣ) * y) • f 1 := by
          rw [← _root_.map_smul, smul_eq_mul, mul_one]
      _ = y * ((hu.unit⁻¹ : Rˣ) * f 1) := by rw [smul_eq_mul]; ring
      _ = y := by rw [hu.val_inv_mul, mul_one]
  have hι_surj : Function.Surjective ι := fun x ↦ by
    obtain ⟨r, hr⟩ := hf_surj (eΓ' x)
    exact ⟨r, eΓ'.injective hr⟩
  have hA'_surj : Function.Surjective A'.toOver.hom.appTop.hom := by
    intro s
    obtain ⟨r, hr⟩ := hι_surj s
    refine ⟨(Scheme.ΓSpecIso (.of R)).inv r, ?_⟩
    have hbase : CommRingCat.ofHom (baseRingToGlobalSections R A'.toScheme) =
        (Scheme.ΓSpecIso (.of R)).inv ≫ A'.toOver.hom.appTop := by
      ext c; exact baseRingToGlobalSections_apply R A'.toScheme c
    have hact : ι r = ((Scheme.ΓSpecIso (.of R)).inv ≫ A'.toOver.hom.appTop).hom r := by
      rw [← hbase]; exact congrArg (fun φ : CommRingCat.of R ⟶ _ ↦ φ.hom r)
        (Scheme.baseRingToStructurePresheaf_app_top R A'.toScheme)
    exact (hact.symm.trans hr)
  intro s
  obtain ⟨r, hr⟩ := hA'_surj (e1.hom.appTop s)
  refine ⟨r, ?_⟩
  have he1_app : A.toOver.hom.appTop ≫ e1.hom.appTop = A'.toOver.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop, he1_over]
  have hinj : Function.Injective e1.hom.appTop.hom := by
    intro a b hab
    have hl : e1.hom.appTop ≫ e1.inv.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, e1.inv_hom_id, Scheme.Hom.id_appTop]
    have h1 := congrArg e1.inv.appTop.hom hab
    have ha := ConcreteCategory.congr_hom hl a
    have hb := ConcreteCategory.congr_hom hl b
    exact ha.symm.trans (h1.trans hb)
  apply hinj
  change (A.toOver.hom.appTop ≫ e1.hom.appTop).hom r = e1.hom.appTop.hom s
  rw [he1_app]; exact hr

/-- **Global sections of an abelian scheme:** on a reduced locally Noetherian scheme `S` with
`RelProjEmbedding A M`, `A.toOver.hom.appTop : Γ(S, ⊤) ⟶ Γ(A, ⊤)` is bijective with two-sided
inverse `A.zeroSection.appTop`. -/
theorem abelian_appTop_zeroSection_inv {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme) (hproj : RelProjEmbedding A M) :
    A.zeroSection.appTop ≫ A.toOver.hom.appTop = 𝟙 Γ(A.toScheme, ⊤) := by
  ext s
  change A.toOver.hom.appTop (A.zeroSection.appTop s) = s
  refine TopCat.Presheaf.section_ext A.toScheme.sheaf ⊤ _ _ fun x _ ↦ ?_
  obtain ⟨U₀, hU₀, hxU₀, -⟩ := exists_isAffineOpen_mem_and_subset (x := A.toOver.hom x) (U := ⊤) trivial
  have hxpre : x ∈ A.toOver.hom ⁻¹ᵁ U₀ := hxU₀
  suffices hres : A.toScheme.presheaf.map (A.toOver.hom ⁻¹ᵁ U₀).leTop.op
      (A.toOver.hom.appTop (A.zeroSection.appTop s)) =
      A.toScheme.presheaf.map (A.toOver.hom ⁻¹ᵁ U₀).leTop.op s by
    have h1 := TopCat.Presheaf.germ_res_apply A.toScheme.presheaf (A.toOver.hom ⁻¹ᵁ U₀).leTop x hxpre
    exact (h1 _).symm.trans ((congrArg (A.toScheme.presheaf.germ _ x hxpre) hres).trans (h1 _))
  let R : Type := Γ(S, U₀)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U₀, hU₀⟩
  have : _root_.IsReduced R := IsReduced.component_reduced U₀
  let AU := A.baseChange hU₀.fromSpec
  let MU := (InvertibleSheaf.pullback (pullback.fst A.toOver.hom hU₀.fromSpec)).obj M
  have hAU_surj : Function.Surjective AU.toOver.hom.appTop.hom :=
    abelian_affine_appTop_surjective AU MU (hproj.baseChange hU₀.fromSpec)
  have hpb1 : IsPullback (A.toOver.hom ⁻¹ᵁ U₀).ι (A.toOver.hom ∣_ U₀) A.toOver.hom U₀.ι :=
    (isPullback_morphismRestrict A.toOver.hom U₀).flip
  have hfrom : hU₀.isoSpec.inv ≫ U₀.ι = hU₀.fromSpec := IsAffineOpen.isoSpec_inv_ι hU₀
  let gHom : pullback A.toOver.hom hU₀.fromSpec ⟶ (A.toOver.hom ⁻¹ᵁ U₀).toScheme :=
    hpb1.lift (pullback.fst A.toOver.hom hU₀.fromSpec) (pullback.snd A.toOver.hom hU₀.fromSpec ≫ hU₀.isoSpec.inv)
      (by rw [Category.assoc, hfrom]; exact pullback.condition)
  let gInv : (A.toOver.hom ⁻¹ᵁ U₀).toScheme ⟶ pullback A.toOver.hom hU₀.fromSpec :=
    pullback.lift (A.toOver.hom ⁻¹ᵁ U₀).ι ((A.toOver.hom ∣_ U₀) ≫ hU₀.isoSpec.hom)
      (by rw [Category.assoc, show hU₀.isoSpec.hom ≫ hU₀.fromSpec = U₀.ι by
            rw [← hfrom, Iso.hom_inv_id_assoc]]; exact hpb1.w)
  let g' : AU.toScheme ≅ (A.toOver.hom ⁻¹ᵁ U₀).toScheme :=
    { hom := gHom
      inv := gInv
      hom_inv_id := by
        apply pullback.hom_ext
        · calc (gHom ≫ gInv) ≫ pullback.fst _ _
              = gHom ≫ (gInv ≫ pullback.fst _ _) := Category.assoc _ _ _
            _ = gHom ≫ (A.toOver.hom ⁻¹ᵁ U₀).ι := by rw [pullback.lift_fst]
            _ = pullback.fst _ _ := hpb1.lift_fst _ _ _
            _ = 𝟙 _ ≫ pullback.fst _ _ := (Category.id_comp _).symm
        · calc (gHom ≫ gInv) ≫ pullback.snd _ _
              = gHom ≫ (gInv ≫ pullback.snd _ _) := Category.assoc _ _ _
            _ = gHom ≫ (A.toOver.hom ∣_ U₀) ≫ hU₀.isoSpec.hom := by rw [pullback.lift_snd]
            _ = (gHom ≫ A.toOver.hom ∣_ U₀) ≫ hU₀.isoSpec.hom := (Category.assoc _ _ _).symm
            _ = (pullback.snd _ _ ≫ hU₀.isoSpec.inv) ≫ hU₀.isoSpec.hom := by rw [hpb1.lift_snd]
            _ = pullback.snd _ _ := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            _ = 𝟙 _ ≫ pullback.snd _ _ := (Category.id_comp _).symm
      inv_hom_id := by
        apply hpb1.hom_ext
        · calc (gInv ≫ gHom) ≫ (A.toOver.hom ⁻¹ᵁ U₀).ι
              = gInv ≫ (gHom ≫ (A.toOver.hom ⁻¹ᵁ U₀).ι) := Category.assoc _ _ _
            _ = gInv ≫ pullback.fst _ _ := by rw [hpb1.lift_fst]
            _ = (A.toOver.hom ⁻¹ᵁ U₀).ι := pullback.lift_fst _ _ _
            _ = 𝟙 _ ≫ (A.toOver.hom ⁻¹ᵁ U₀).ι := (Category.id_comp _).symm
        · calc (gInv ≫ gHom) ≫ (A.toOver.hom ∣_ U₀)
              = gInv ≫ (gHom ≫ A.toOver.hom ∣_ U₀) := Category.assoc _ _ _
            _ = gInv ≫ pullback.snd _ _ ≫ hU₀.isoSpec.inv := by rw [hpb1.lift_snd]
            _ = (gInv ≫ pullback.snd _ _) ≫ hU₀.isoSpec.inv := (Category.assoc _ _ _).symm
            _ = ((A.toOver.hom ∣_ U₀) ≫ hU₀.isoSpec.hom) ≫ hU₀.isoSpec.inv := by rw [pullback.lift_snd]
            _ = A.toOver.hom ∣_ U₀ := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            _ = 𝟙 _ ≫ (A.toOver.hom ∣_ U₀) := (Category.id_comp _).symm }
  have hg'_snd : g'.hom ≫ (A.toOver.hom ∣_ U₀) = AU.toOver.hom ≫ hU₀.isoSpec.inv :=
    hpb1.lift_snd _ _ _
  have hsurj_U : Function.Surjective (A.toOver.hom.app U₀).hom := by
    intro t
    have hUimg : U₀.ι ''ᵁ (⊤ : U₀.toScheme.Opens) = U₀ :=
      U₀.ι.image_top_eq_opensRange.trans U₀.opensRange_ι
    have hPimg : (A.toOver.hom ⁻¹ᵁ U₀).ι ''ᵁ (⊤ : (A.toOver.hom ⁻¹ᵁ U₀).toScheme.Opens) =
        A.toOver.hom ⁻¹ᵁ U₀ :=
      (A.toOver.hom ⁻¹ᵁ U₀).ι.image_top_eq_opensRange.trans (A.toOver.hom ⁻¹ᵁ U₀).opensRange_ι
    let t' : Γ((A.toOver.hom ⁻¹ᵁ U₀).toScheme, ⊤) :=
      A.toScheme.presheaf.map (eqToHom hPimg).op t
    obtain ⟨r, hr⟩ := hAU_surj (g'.hom.appTop t')
    refine ⟨S.presheaf.map (eqToHom hUimg.symm).op (hU₀.isoSpec.hom.appTop r), ?_⟩
    have hsq : hU₀.isoSpec.hom.appTop ≫ (A.toOver.hom ∣_ U₀).appTop ≫ g'.hom.appTop =
        AU.toOver.hom.appTop := by
      have h1 : (g'.hom ≫ A.toOver.hom ∣_ U₀) ≫ hU₀.isoSpec.hom = AU.toOver.hom := by
        rw [hg'_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h1]
    have hg'_inj : Function.Injective g'.hom.appTop.hom := by
      intro a b hab
      have hl : g'.hom.appTop ≫ g'.inv.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, g'.inv_hom_id, Scheme.Hom.id_appTop]
      exact (ConcreteCategory.congr_hom hl a).symm.trans
        ((congrArg g'.inv.appTop.hom hab).trans (ConcreteCategory.congr_hom hl b))
    have hres : (A.toOver.hom ∣_ U₀).appTop.hom (hU₀.isoSpec.hom.appTop.hom r) = t' := by
      apply hg'_inj
      change (hU₀.isoSpec.hom.appTop ≫ (A.toOver.hom ∣_ U₀).appTop ≫ g'.hom.appTop).hom r = _
      rw [hsq]; exact hr
    have hEqApp : S.presheaf.map (eqToHom hUimg.symm).op ≫ A.toOver.hom.app U₀ =
        (A.toOver.hom ∣_ U₀).appTop ≫ A.toScheme.presheaf.map (eqToHom hPimg.symm).op := by
      have hnat_img := A.toOver.hom.naturality (eqToHom hUimg.symm).op
      rw [morphismRestrict_appTop]
      refine hnat_img.trans ?_
      change A.toOver.hom.app (U₀.ι ''ᵁ ⊤) ≫ A.toScheme.presheaf.map _ =
        (A.toOver.hom.app (U₀.ι ''ᵁ ⊤) ≫ A.toScheme.presheaf.map _) ≫
          A.toScheme.presheaf.map (eqToHom hPimg.symm).op
      rw [Category.assoc]
      congr 1
      exact ((A.toScheme.presheaf.map_comp _ _).symm.trans
        (congrArg A.toScheme.presheaf.map (Subsingleton.elim _ _))).symm
    have h2 := ConcreteCategory.congr_hom hEqApp (hU₀.isoSpec.hom.appTop.hom r)
    change (A.toOver.hom.app U₀).hom (S.presheaf.map (eqToHom hUimg.symm).op (hU₀.isoSpec.hom.appTop.hom r)) =
      A.toScheme.presheaf.map (eqToHom hPimg.symm).op
        ((A.toOver.hom ∣_ U₀).appTop.hom (hU₀.isoSpec.hom.appTop.hom r)) at h2
    rw [h2, hres]
    dsimp only [t']
    rw [← ConcreteCategory.comp_apply, ← A.toScheme.presheaf.map_comp, ← op_comp,
      eqToHom_trans, eqToHom_refl, op_id, A.toScheme.presheaf.map_id]; rfl
  obtain ⟨rU, hrU⟩ := hsurj_U (A.toScheme.presheaf.map (A.toOver.hom ⁻¹ᵁ U₀).leTop.op s)
  have hnat_top : A.toScheme.presheaf.map (A.toOver.hom ⁻¹ᵁ U₀).leTop.op
      (A.toOver.hom.appTop (A.zeroSection.appTop s)) =
      A.toOver.hom.app U₀ (S.presheaf.map U₀.leTop.op (A.zeroSection.appTop s)) :=
    (ConcreteCategory.congr_hom (A.toOver.hom.naturality U₀.leTop.op)
      (A.zeroSection.appTop s)).symm
  rw [hnat_top, ← hrU]
  congr 1
  have hpreEq : A.zeroSection ⁻¹ᵁ (A.toOver.hom ⁻¹ᵁ U₀) = U₀ := by
    rw [← Scheme.Hom.comp_preimage, A.zeroSection_comp_toOver_hom]; rfl
  have hz_nat : S.presheaf.map U₀.leTop.op (A.zeroSection.appTop s) =
      (A.zeroSection.app (A.toOver.hom ⁻¹ᵁ U₀) ≫ S.presheaf.map (eqToHom hpreEq.symm).op)
        (A.toScheme.presheaf.map (A.toOver.hom ⁻¹ᵁ U₀).leTop.op s) := by
    have h1 := ConcreteCategory.congr_hom
      (A.zeroSection.naturality (A.toOver.hom ⁻¹ᵁ U₀).leTop.op) s
    have h2 := congrArg (S.presheaf.map (eqToHom hpreEq.symm).op) h1.symm
    change (A.zeroSection.appTop ≫
        S.presheaf.map (A.zeroSection ⁻¹ᵁ (A.toOver.hom ⁻¹ᵁ U₀)).leTop.op ≫
        S.presheaf.map (eqToHom hpreEq.symm).op) s =
      (A.toScheme.presheaf.map (A.toOver.hom ⁻¹ᵁ U₀).leTop.op ≫
        A.zeroSection.app (A.toOver.hom ⁻¹ᵁ U₀) ≫ S.presheaf.map (eqToHom hpreEq.symm).op) s at h2
    rw [← S.presheaf.map_comp, ← op_comp,
      show eqToHom hpreEq.symm ≫ (A.zeroSection ⁻¹ᵁ (A.toOver.hom ⁻¹ᵁ U₀)).leTop = U₀.leTop
        from Subsingleton.elim _ _] at h2
    exact h2
  rw [hz_nat, ← hrU]
  have hcompU : A.toOver.hom.app U₀ ≫ A.zeroSection.app (A.toOver.hom ⁻¹ᵁ U₀) ≫
      S.presheaf.map (eqToHom hpreEq.symm).op = 𝟙 Γ(S, U₀) := by
    have hpreEq' : (A.zeroSection ≫ A.toOver.hom) ⁻¹ᵁ U₀ = U₀ := hpreEq
    have h1 : (A.zeroSection ≫ A.toOver.hom) ⁻¹ᵁ U₀ = (𝟙 S : S ⟶ S) ⁻¹ᵁ U₀ := by
      rw [A.zeroSection_comp_toOver_hom]
    have hc := Scheme.Hom.congr_app A.zeroSection_comp_toOver_hom U₀
    have hc' := congrArg (· ≫ S.presheaf.map (eqToHom hpreEq'.symm).op) hc
    change (A.zeroSection ≫ A.toOver.hom).app U₀ ≫ S.presheaf.map (eqToHom hpreEq'.symm).op =
      (Scheme.Hom.app (𝟙 S) U₀ ≫ S.presheaf.map (eqToHom h1).op) ≫
        S.presheaf.map (eqToHom hpreEq'.symm).op at hc'
    rw [Scheme.Hom.comp_app, Category.assoc] at hc'
    refine (Category.assoc _ _ _).symm.trans (hc'.trans ?_)
    simp only [Scheme.Hom.id_app, ← S.presheaf.map_comp, ← op_comp]
    have hid : (eqToHom hpreEq'.symm ≫ eqToHom h1 ≫ eqToHom (by simp : (𝟙 S : S ⟶ S) ⁻¹ᵁ U₀ = U₀) :
        U₀ ⟶ U₀) = 𝟙 U₀ := Subsingleton.elim _ _
    exact (congrArg (fun φ ↦ S.presheaf.map φ.op) hid).trans (S.presheaf.map_id _)
  exact ConcreteCategory.congr_hom hcompU rU

/-- Every `S`-endomorphism of `A` acts trivially on `Γ(A, ⊤)`. -/
theorem abelian_endo_appTop_eq_id {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme) (hproj : RelProjEmbedding A M)
    (t : A.toScheme ⟶ A.toScheme) (ht : t ≫ A.toOver.hom = A.toOver.hom) :
    t.appTop = 𝟙 Γ(A.toScheme, ⊤) := by
  have hinv := abelian_appTop_zeroSection_inv A M hproj
  calc t.appTop = 𝟙 _ ≫ t.appTop := (Category.id_comp _).symm
    _ = (A.zeroSection.appTop ≫ A.toOver.hom.appTop) ≫ t.appTop := by rw [hinv]
    _ = A.zeroSection.appTop ≫ (t ≫ A.toOver.hom).appTop := by
        rw [Category.assoc, ← Scheme.Hom.comp_appTop]
    _ = A.zeroSection.appTop ≫ A.toOver.hom.appTop := by rw [ht]
    _ = 𝟙 _ := hinv

/-- Every idempotent `e : E.obj ⟶ E.obj` on a finite locally free sheaf `E` splits with
`image e` finite locally free. -/
theorem isFiniteLocallyFree_image_idempotent {X : Scheme.{0}} (E : FiniteLocallyFreeSheaf X)
    (e : E.obj ⟶ E.obj) (he : e ≫ e = e) :
    Scheme.Modules.isFiniteLocallyFree X (image e) ∧
      image.ι e ≫ factorThruImage e = 𝟙 (image e) ∧
      factorThruImage e ≫ image.ι e = e := by
  have hfac : factorThruImage e ≫ image.ι e = e := image.fac e
  have hsec : image.ι e ≫ factorThruImage e = 𝟙 (image e) := by
    rw [← cancel_mono (image.ι e), Category.assoc, hfac, Category.id_comp,
      ← cancel_epi (factorThruImage e), ← Category.assoc, hfac]
    exact he
  have : E.obj.IsQuasicoherent := inferInstance
  have : (image e).IsQuasicoherent := inferInstance
  refine ⟨(image e).isFiniteLocallyFree_iff_forall_isAffineOpen.mpr fun U hU ↦ ?_, hsec, hfac⟩
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property U hU
  let iU : Γ(image e, U) →ₗ[Γ(X, U)] Γ(E.obj, U) := ((image.ι e).val.app (op U)).hom
  let pU : Γ(E.obj, U) →ₗ[Γ(X, U)] Γ(image e, U) := ((factorThruImage e).val.app (op U)).hom
  have hpi : pU.comp iU = LinearMap.id := by
    ext x
    have hUeq := congrArg (fun φ : image e ⟶ image e ↦ φ.val.app (op U)) hsec
    exact ConcreteCategory.congr_hom hUeq x
  have hp_surj : Function.Surjective pU := Function.RightInverse.surjective (LinearMap.congr_fun hpi)
  exact ⟨Module.Finite.of_surjective pU hp_surj, Module.Projective.of_split iU pU hpi⟩

/-- A finite family of orthogonal idempotents summing to `𝟙 E` in `X.Modules` gives
`E ≅ ⨁ i, image (e i)`. -/
def biproductIso_of_orthogonalIdempotents {X : Scheme.{0}} {ι : Type} [Fintype ι]
    (E : X.Modules) (e : ι → (E ⟶ E))
    (hidem : ∀ i, e i ≫ e i = e i) (horth : ∀ i j, i ≠ j → e i ≫ e j = 0)
    (hsum : ∑ i, e i = 𝟙 E) :
    E ≅ ⨁ (fun i : ι ↦ image (e i)) := by
  have hsec (i : ι) : image.ι (e i) ≫ factorThruImage (e i) = 𝟙 (image (e i)) := by
    rw [← cancel_mono (image.ι (e i)), Category.assoc, image.fac, Category.id_comp,
      ← cancel_epi (factorThruImage (e i)), ← Category.assoc, image.fac]
    exact hidem i
  have horth' (i j : ι) (hij : i ≠ j) : image.ι (e i) ≫ factorThruImage (e j) = 0 := by
    rw [← cancel_mono (image.ι (e j)), Category.assoc, image.fac, zero_comp,
      ← cancel_epi (factorThruImage (e i)), ← Category.assoc, image.fac, comp_zero, horth i j hij]
  exact
    { hom := biproduct.lift fun i ↦ factorThruImage (e i)
      inv := biproduct.desc fun i ↦ image.ι (e i)
      hom_inv_id := by
        rw [biproduct.lift_desc]
        simp only [image.fac, hsum]
      inv_hom_id := by
        apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
        simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id]
        by_cases hij : i = j
        · subst hij; simp [hsec i]
        · simp [hij, horth' i j hij] }

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
