module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ExposedCechOps
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeH1Aux
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.OpenImmersionCech
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeCoh
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.LocalScalars
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-!
# Affine-Open Sections of `R¹ π_* 𝒪_A`

Identifies `Γ(R¹ π_* 𝒪_A, U)` `Γ(S, U)`-linearly with `H¹(A_U, 𝒪_{A_U})` via `affineH1Equiv`,
and shows `affineH1Equiv_res` compatibility with restriction `V ≤ U` via `exposedCechPullbackHom`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

def affineH1RawMap {S : Scheme.{0}} (A : AbelianScheme S) (U : S.affineOpens) :
    cohomologyOn (SheafOfModules.unit A.toScheme.ringCatSheaf) 1 (A.toOver.hom ⁻¹ᵁ U.1) →+
      Cohomology (SheafOfModules.unit (A.baseChange U.2.fromSpec).toScheme.ringCatSheaf) 1 :=
  let M := SheafOfModules.unit A.toScheme.ringCatSheaf
  let p_U := pullback.fst A.toOver.hom U.2.fromSpec
  have hpre : p_U ⁻¹ᵁ (A.toOver.hom ⁻¹ᵁ U.1) = ⊤ := preimage_fst_preimage_eq_top A U
  (cohomologyMap (Scheme.Modules.pullbackObjUnitIso p_U).hom 1).comp
    ((Scheme.Modules.cohomologyOnTopIso _ 1).hom.hom.comp
      ((cohomologyOnRes _ 1 hpre.ge).hom.comp
        (p_U.cohomologyOnPullback M 1 (A.toOver.hom ⁻¹ᵁ U.1)).hom))

private lemma baseRingToGlobalSections_over {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (g : X ⟶ Y) [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [hg : g.IsOver (Spec (.of R))]
    (r : R) :
    g.appTop (baseRingToGlobalSections R Y r) = baseRingToGlobalSections R X r := by
  rw [Scheme.Modules.baseRingToGlobalSections_apply, Scheme.Modules.baseRingToGlobalSections_apply,
    ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hg.comp_over]

private lemma cohomologyMap_bijective_of_isIso {X : Scheme.{0}} {M N : X.Modules}
    (e : M ≅ N) (n : ℕ) : Function.Bijective (cohomologyMap e.hom n) := by
  have hfun : (cohomologyMap e.hom n : _ → _) = (cohomologyFunctor X n).map e.hom := by
    ext z; rw [Scheme.Modules.cohomologyFunctor_map]; rfl
  rw [hfun]
  exact ConcreteCategory.bijective_of_isIso ((cohomologyFunctor X n).mapIso e).hom

private lemma cohomologyMap_base_smul (R : Type) [CommRing R] {X : Scheme.{0}}
    [X.Over (Spec (.of R))] {M N : X.Modules} (f : M ⟶ N) (n : ℕ) (r : R)
    (x : Cohomology M n) :
    cohomologyMap f n (r • x) = r • cohomologyMap f n x := by
  have h := (Scheme.Modules.cohomologyMapBaseLinear R X f n).map_smul r x
  simpa only [Scheme.Modules.coe_cohomologyMapBaseLinear] using h

lemma affineH1RawMap_bijective_and_smul {S : Scheme.{0}} (A : AbelianScheme S)
    (U : S.affineOpens) :
    letI : (A.baseChange U.2.fromSpec).toScheme.Over (Spec (.of Γ(S, U.1))) :=
      ⟨(A.baseChange U.2.fromSpec).toOver.hom⟩
    letI : Module Γ(S, U.1)
        (Cohomology (SheafOfModules.unit (A.baseChange U.2.fromSpec).toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule Γ(S, U.1) (A.baseChange U.2.fromSpec).toScheme _ 1
    Function.Bijective (affineH1RawMap A U) ∧
      ∀ (r : Γ(S, U.1)) (s : Γ((A.toOver.hom.higherDirectImage 1).obj
          (SheafOfModules.unit A.toScheme.ringCatSheaf), U.1)),
        affineH1RawMap A U ((A.toOver.hom.higherDirectImageSectionsAddEquiv
            (SheafOfModules.unit A.toScheme.ringCatSheaf) 1 U.2).symm (r • s)) =
          r • affineH1RawMap A U ((A.toOver.hom.higherDirectImageSectionsAddEquiv
            (SheafOfModules.unit A.toScheme.ringCatSheaf) 1 U.2).symm s) := by
  let π := A.toOver.hom
  let M : A.toScheme.Modules := SheafOfModules.unit A.toScheme.ringCatSheaf
  let A_U := A.baseChange U.2.fromSpec
  let p_U : A_U.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom U.2.fromSpec
  let _ : A_U.toScheme.Over (Spec (.of Γ(S, U.1))) := ⟨A_U.toOver.hom⟩
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have : IsOpenImmersion p_U := isOpenImmersion_fromSpec_pullback_fst A U
  have hpre : p_U ⁻¹ᵁ (π ⁻¹ᵁ U.1) = ⊤ := preimage_fst_preimage_eq_top A U
  let hpbRest := (isPullback_morphismRestrict π U.1).flip
  let g_U : A_U.toScheme ⟶ (π ⁻¹ᵁ U.1).toScheme :=
    hpbRest.lift p_U (A_U.toOver.hom ≫ U.2.isoSpec.inv)
      (by rw [Category.assoc]; exact pullback.condition)
  have hgU_fst : g_U ≫ (π ⁻¹ᵁ U.1).ι = p_U := hpbRest.lift_fst _ _ _
  have hgU_snd : g_U ≫ (π ∣_ U.1) = A_U.toOver.hom ≫ U.2.isoSpec.inv := hpbRest.lift_snd _ _ _
  have hpb_gU : IsPullback g_U A_U.toOver.hom (π ∣_ U.1) U.2.isoSpec.inv :=
    IsPullback.of_right (by rw [hgU_fst]; exact IsPullback.of_hasPullback π U.2.fromSpec)
      hgU_snd hpbRest
  have : IsIso g_U := MorphismProperty.of_isPullback hpb_gU.flip inferInstance
  let _ : (π ⁻¹ᵁ U.1).toScheme.Over (Spec (.of Γ(S, U.1))) :=
    ⟨π.resLE U.1 (π ⁻¹ᵁ U.1) le_rfl ≫ U.2.isoSpec.hom⟩
  have hgU_over : g_U.IsOver (Spec (.of Γ(S, U.1))) := ⟨by
    change g_U ≫ (π.resLE U.1 (π ⁻¹ᵁ U.1) le_rfl ≫ U.2.isoSpec.hom) = A_U.toOver.hom
    rw [← Category.assoc, Scheme.Hom.resLE_eq_morphismRestrict, hgU_snd,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  let α_gU : (Scheme.Modules.pullback g_U).obj ((Scheme.Modules.pullback (π ⁻¹ᵁ U.1).ι).obj M) ≅
      SheafOfModules.unit A_U.toScheme.ringCatSheaf :=
    (Scheme.Modules.pullbackComp g_U (π ⁻¹ᵁ U.1).ι).app M ≪≫
      (Scheme.Modules.pullbackCongr hgU_fst).app M ≪≫
      Scheme.Modules.pullbackObjUnitIso p_U
  have hfac : ∀ c : cohomologyOn M 1 (π ⁻¹ᵁ U.1),
      affineH1RawMap A U c =
        cohomologyMap α_gU.hom 1
          (g_U.cohomologyPullback ((Scheme.Modules.pullback (π ⁻¹ᵁ U.1).ι).obj M) 1
            ((Scheme.Modules.cohomologyOnTopIso _ 1).hom
              ((π ⁻¹ᵁ U.1).cohomologyOnPullbackι M 1 c))) := by
    intro c
    have hcomp := cohomologyOnPullback_comp_eq g_U (π ⁻¹ᵁ U.1).ι p_U hgU_fst M 1 le_rfl
      (π ⁻¹ᵁ U.1).ι_preimage_self.ge hpre.ge c
    have h1 := congrArg (cohomologyMap (Scheme.Modules.pullbackObjUnitIso p_U).hom 1) hcomp
    have hcomp_coho : ∀ z, cohomologyMap (Scheme.Modules.pullbackObjUnitIso p_U).hom 1
          (cohomologyMap ((Scheme.Modules.pullbackComp g_U (π ⁻¹ᵁ U.1).ι).app M ≪≫
            (Scheme.Modules.pullbackCongr hgU_fst).app M).hom 1 z) =
        cohomologyMap α_gU.hom 1 z := fun z ↦
      (cohomologyMap_comp_apply _ _ 1 z).symm
    have hι : ((π ⁻¹ᵁ U.1).cohomologyOnPullbackι M 1) c =
        cohomologyOnRes ((Scheme.Modules.pullback (π ⁻¹ᵁ U.1).ι).obj M) 1
          (π ⁻¹ᵁ U.1).ι_preimage_self.ge ((π ⁻¹ᵁ U.1).ι.cohomologyOnPullback M 1 (π ⁻¹ᵁ U.1) c) :=
      (π ⁻¹ᵁ U.1).cohomologyOnPullbackι_apply M 1 c
    dsimp only [affineH1RawMap, AddMonoidHom.coe_comp, Function.comp_apply]
    change cohomologyMap (Scheme.Modules.pullbackObjUnitIso p_U).hom 1
        ((Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback p_U).obj M) 1).hom
          (cohomologyOnRes ((Scheme.Modules.pullback p_U).obj M) 1 hpre.ge
            (p_U.cohomologyOnPullback M 1 (π ⁻¹ᵁ U.1) c))) = _
    rw [← hcomp_coho, hι]
    rw [Scheme.Modules.cohomologyOnRes_refl, ConcreteCategory.id_apply] at h1
    exact h1.symm
  refine ⟨?_, fun r s ↦ ?_⟩
  · have hfun : (affineH1RawMap A U : _ → _) =
        (cohomologyMap α_gU.hom 1) ∘
          (g_U.cohomologyPullback ((Scheme.Modules.pullback (π ⁻¹ᵁ U.1).ι).obj M) 1) ∘
          (Scheme.Modules.cohomologyOnTopIso _ 1).hom ∘
          ((π ⁻¹ᵁ U.1).cohomologyOnPullbackι M 1) :=
      funext hfac
    rw [hfun]
    have h1 := (π ⁻¹ᵁ U.1).cohomologyOnPullbackι_bijective M 1
    have h2 := ConcreteCategory.bijective_of_isIso
      (Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback (π ⁻¹ᵁ U.1).ι).obj M) 1).hom
    have h3 := bijective_cohomologyPullback_of_isIso g_U
      ((Scheme.Modules.pullback (π ⁻¹ᵁ U.1).ι).obj M) 1
    have h4 := cohomologyMap_bijective_of_isIso α_gU 1
    exact h4.comp (h3.comp (h2.comp h1))
  · rw [hfac, hfac]
    have hι := Scheme.Hom.cohomologyOnPullbackι_higherDirectImageSectionsAddEquiv_symm_smul
      π M 1 U.2 r s
    have hbase := Scheme.Hom.baseRingToGlobalSections_preimage π U.2 r
    rw [hι, ← hbase]
    let eTop := Scheme.Modules.cohomologyOnTopBaseLinearEquiv
      ((Scheme.Modules.pullback (π ⁻¹ᵁ U.1).ι).obj M) Γ(S, U.1) 1
    have htop_smul : (Scheme.Modules.cohomologyOnTopIso _ 1).hom
          (baseRingToGlobalSections Γ(S, U.1) (π ⁻¹ᵁ U.1) r •
            (π ⁻¹ᵁ U.1).cohomologyOnPullbackι M 1
              ((π.higherDirectImageSectionsAddEquiv M 1 U.2).symm s)) =
        r • (Scheme.Modules.cohomologyOnTopIso _ 1).hom
          ((π ⁻¹ᵁ U.1).cohomologyOnPullbackι M 1
            ((π.higherDirectImageSectionsAddEquiv M 1 U.2).symm s)) := by
      have htop := eTop.map_smul r ((π ⁻¹ᵁ U.1).cohomologyOnPullbackι M 1
        ((π.higherDirectImageSectionsAddEquiv M 1 U.2).symm s))
      rw [Scheme.Modules.cohomologyOnTopBaseLinearEquiv_apply,
        Scheme.Modules.cohomologyOnTopBaseLinearEquiv_apply] at htop
      exact htop
    rw [htop_smul]
    have hg_smul : g_U.cohomologyPullback ((Scheme.Modules.pullback (π ⁻¹ᵁ U.1).ι).obj M) 1
          (r • (Scheme.Modules.cohomologyOnTopIso _ 1).hom
            ((π ⁻¹ᵁ U.1).cohomologyOnPullbackι M 1
              ((π.higherDirectImageSectionsAddEquiv M 1 U.2).symm s))) =
        r • g_U.cohomologyPullback ((Scheme.Modules.pullback (π ⁻¹ᵁ U.1).ι).obj M) 1
          ((Scheme.Modules.cohomologyOnTopIso _ 1).hom
            ((π ⁻¹ᵁ U.1).cohomologyOnPullbackι M 1
              ((π.higherDirectImageSectionsAddEquiv M 1 U.2).symm s))) := by
      rw [Scheme.Modules.base_smul_cohomology, Scheme.Modules.base_smul_cohomology,
        g_U.cohomologyPullback_smul, baseRingToGlobalSections_over g_U r]
    rw [hg_smul]
    exact cohomologyMap_base_smul Γ(S, U.1) α_gU.hom 1 r _

/-- The `Γ(S, U)`-linear isomorphism `Γ(R¹ π_* 𝒪_A, U) ≃ₗ[Γ(S, U)] H¹(A_U, 𝒪_{A_U})`. -/
def affineH1Equiv {S : Scheme.{0}} (A : AbelianScheme S) (U : S.affineOpens) :
    letI : (A.baseChange U.2.fromSpec).toScheme.Over (Spec (.of Γ(S, U.1))) :=
      ⟨(A.baseChange U.2.fromSpec).toOver.hom⟩
    letI : Module Γ(S, U.1)
        (Cohomology (SheafOfModules.unit (A.baseChange U.2.fromSpec).toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule Γ(S, U.1) (A.baseChange U.2.fromSpec).toScheme _ 1
    Γ((A.toOver.hom.higherDirectImage 1).obj (SheafOfModules.unit A.toScheme.ringCatSheaf), U.1) ≃ₗ[Γ(S, U.1)]
      Cohomology (SheafOfModules.unit (A.baseChange U.2.fromSpec).toScheme.ringCatSheaf) 1 :=
  let _ : (A.baseChange U.2.fromSpec).toScheme.Over (Spec (.of Γ(S, U.1))) :=
    ⟨(A.baseChange U.2.fromSpec).toOver.hom⟩
  let _ : Module Γ(S, U.1)
      (Cohomology (SheafOfModules.unit (A.baseChange U.2.fromSpec).toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule Γ(S, U.1) (A.baseChange U.2.fromSpec).toScheme _ 1
  let h := affineH1RawMap_bijective_and_smul A U
  LinearEquiv.ofBijective
    { toFun := fun s ↦ affineH1RawMap A U
        ((A.toOver.hom.higherDirectImageSectionsAddEquiv
          (SheafOfModules.unit A.toScheme.ringCatSheaf) 1 U.2).symm s)
      map_add' := fun s₁ s₂ ↦ by simp only [map_add]
      map_smul' := h.2 }
    (h.1.comp (A.toOver.hom.higherDirectImageSectionsAddEquiv
      (SheafOfModules.unit A.toScheme.ringCatSheaf) 1 U.2).symm.bijective)

private lemma affineH1_cohomologyPullback_res {W Y X : Scheme.{0}}
    (q : W ⟶ Y) (p : Y ⟶ X) (r : W ⟶ X) (hq : q ≫ p = r)
    (hq_im : IsOpenImmersion q) (hp_im : IsOpenImmersion p) (hr_im : IsOpenImmersion r)
    {U V : X.Opens} (hVU : V ≤ U)
    (hU : (⊤ : Y.Opens) ≤ p ⁻¹ᵁ U) (hV : (⊤ : W.Opens) ≤ r ⁻¹ᵁ V)
    (c : cohomologyOn (SheafOfModules.unit X.ringCatSheaf) 1 U) :
    cohomologyMap (Scheme.Modules.pullbackObjUnitIso r).hom 1
        ((Scheme.Modules.cohomologyOnTopIso _ 1).hom
          (cohomologyOnRes _ 1 hV
            (r.cohomologyOnPullback (SheafOfModules.unit X.ringCatSheaf) 1 V
              (cohomologyOnRes _ 1 hVU c)))) =
      cohomologyMap (Scheme.Modules.pullbackObjUnitIso q).hom 1
        (q.cohomologyPullback (SheafOfModules.unit Y.ringCatSheaf) 1
          (cohomologyMap (Scheme.Modules.pullbackObjUnitIso p).hom 1
            ((Scheme.Modules.cohomologyOnTopIso _ 1).hom
              (cohomologyOnRes _ 1 hU
                (p.cohomologyOnPullback (SheafOfModules.unit X.ringCatSheaf) 1 U c))))) := by
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hc_nat : q.cohomologyPullback (SheafOfModules.unit Y.ringCatSheaf) 1
        (cohomologyMap (Scheme.Modules.pullbackObjUnitIso p).hom 1
          ((Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback p).obj M) 1).hom
            (cohomologyOnRes ((Scheme.Modules.pullback p).obj M) 1 hU
              (p.cohomologyOnPullback M 1 U c)))) =
      cohomologyMap ((Scheme.Modules.pullback q).map (Scheme.Modules.pullbackObjUnitIso p).hom) 1
        (q.cohomologyPullback ((Scheme.Modules.pullback p).obj M) 1
          ((Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback p).obj M) 1).hom
            (cohomologyOnRes ((Scheme.Modules.pullback p).obj M) 1 hU
              (p.cohomologyOnPullback M 1 U c)))) :=
    q.cohomologyPullback_cohomologyMap (Scheme.Modules.pullbackObjUnitIso p).hom 1 _
  erw [hc_nat]
  have hcomp := cohomologyOnPullback_comp_eq q p r hq M 1 hVU hU hV c
  have hunit := pullbackObjUnitIso_comp_congr q p r hq
  have h_eq := congrArg (cohomologyMap (Scheme.Modules.pullbackObjUnitIso r).hom 1) hcomp
  have hcomp_l : ∀ z, cohomologyMap (Scheme.Modules.pullbackObjUnitIso r).hom 1
        (cohomologyMap ((Scheme.Modules.pullbackComp q p).app M ≪≫
          (Scheme.Modules.pullbackCongr hq).app M).hom 1 z) =
      cohomologyMap (((Scheme.Modules.pullbackComp q p).hom.app M ≫
          (Scheme.Modules.pullbackCongr hq).hom.app M) ≫
          (Scheme.Modules.pullbackObjUnitIso r).hom) 1 z := fun z ↦
    (cohomologyMap_comp_apply _ _ 1 z).symm
  have hcomp_r : ∀ z : Cohomology ((Scheme.Modules.pullback q).obj
        ((Scheme.Modules.pullback p).obj M)) 1,
      cohomologyMap (Scheme.Modules.pullbackObjUnitIso q).hom 1
        (cohomologyMap ((Scheme.Modules.pullback q).map
          (Scheme.Modules.pullbackObjUnitIso p).hom) 1 z) =
      cohomologyMap ((Scheme.Modules.pullback q).map
          (Scheme.Modules.pullbackObjUnitIso p).hom ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom) 1 z := fun z ↦
    (cohomologyMap_comp_apply _ _ 1 z).symm
  rw [hcomp_l, hunit] at h_eq
  rw [hcomp_r]
  exact h_eq.symm

lemma affineH1Equiv_res {S : Scheme.{0}} (A : AbelianScheme S) {U V : S.affineOpens}
    (hVU : V.1 ≤ U.1)
    (s : Γ((A.toOver.hom.higherDirectImage 1).obj (SheafOfModules.unit A.toScheme.ringCatSheaf), U.1)) :
    let q_VU := affineBaseChangeLift A hVU
    let _ : (A.baseChange U.2.fromSpec).toScheme.Over (Spec (.of Γ(S, U.1))) :=
      ⟨(A.baseChange U.2.fromSpec).toOver.hom⟩
    let _ : (A.baseChange V.2.fromSpec).toScheme.Over (Spec (.of Γ(S, U.1))) :=
      ⟨(A.baseChange V.2.fromSpec).toOver.hom ≫ Spec.map (S.presheaf.map (homOfLE hVU).op)⟩
    let _ : q_VU.IsOver (Spec (.of Γ(S, U.1))) := ⟨affineBaseChangeLift_snd A hVU⟩
    let _ : CompactSpace (A.baseChange U.2.fromSpec).toScheme :=
      QuasiCompact.compactSpace_of_compactSpace (A.baseChange U.2.fromSpec).toOver.hom
    let _ : CompactSpace (A.baseChange V.2.fromSpec).toScheme :=
      QuasiCompact.compactSpace_of_compactSpace (A.baseChange V.2.fromSpec).toOver.hom
    let _ : IsAffineHom q_VU := isAffineHom_affineBaseChangeLift A hVU
    let _ : IsSeparated ((A.baseChange U.2.fromSpec).toScheme ↘ Spec (.of Γ(S, U.1))) :=
      inferInstanceAs (IsSeparated (A.baseChange U.2.fromSpec).toOver.hom)
    let _ : IsSeparated ((A.baseChange V.2.fromSpec).toScheme ↘ Spec (.of Γ(S, U.1))) := by
      change IsSeparated ((A.baseChange V.2.fromSpec).toOver.hom ≫
        Spec.map (S.presheaf.map (homOfLE hVU).op))
      infer_instance
    affineH1Equiv A V
        (((A.toOver.hom.higherDirectImage 1).obj
          (SheafOfModules.unit A.toScheme.ringCatSheaf)).presheaf.map (homOfLE hVU).op s) =
      exposedCechPullbackHom Γ(S, U.1) q_VU 1 (affineH1Equiv A U s) := by
  intro q_VU _ _ _ _ _ _ _ _
  let π := A.toOver.hom
  let M := SheafOfModules.unit A.toScheme.ringCatSheaf
  let p_U := pullback.fst A.toOver.hom U.2.fromSpec
  let p_V := pullback.fst A.toOver.hom V.2.fromSpec
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  have hpU_im : IsOpenImmersion p_U := isOpenImmersion_fromSpec_pullback_fst A U
  have hpV_im : IsOpenImmersion p_V := isOpenImmersion_fromSpec_pullback_fst A V
  have hqVU_im : IsOpenImmersion q_VU := isOpenImmersion_affineBaseChangeLift A hVU
  rw [← openImmersion_cohomologyPullback_eq_exposedCechPullbackHom Γ(S, U.1) q_VU 1]
  let c := (π.higherDirectImageSectionsAddEquiv M 1 U.2).symm s
  have hres : (π.higherDirectImageSectionsAddEquiv M 1 V.2).symm
        (((π.higherDirectImage 1).obj M).presheaf.map (homOfLE hVU).op s) =
      cohomologyOnRes M 1 (π.preimage_mono hVU) c := by
    apply (π.higherDirectImageSectionsAddEquiv M 1 V.2).injective
    rw [AddEquiv.apply_symm_apply, π.higherDirectImageSectionsAddEquiv_eq_presheafToSheaf M 1 V.2,
      ← (AddEquiv.apply_symm_apply (π.higherDirectImageSectionsAddEquiv M 1 U.2) s),
      π.higherDirectImageSectionsAddEquiv_eq_presheafToSheaf M 1 U.2]
    have h₁ := PresheafOfModules.naturality_apply
      ((π.higherDirectImagePresheafToSheaf 1).app M) (homOfLE hVU).op
    have h₂ := NatTrans.naturality_apply
      (π.higherDirectImagePresheafToPresheafIso M 1).inv (homOfLE hVU).op
    exact ((congrArg _ (h₂ _)).trans (h₁ _)).symm
  change affineH1RawMap A V ((π.higherDirectImageSectionsAddEquiv M 1 V.2).symm _) = _
  rw [hres]
  exact affineH1_cohomologyPullback_res q_VU p_U p_V (affineBaseChangeLift_fst A hVU)
    hqVU_im hpU_im hpV_im (π.preimage_mono hVU) (preimage_fst_preimage_eq_top A U).ge
    (preimage_fst_preimage_eq_top A V).ge c

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
