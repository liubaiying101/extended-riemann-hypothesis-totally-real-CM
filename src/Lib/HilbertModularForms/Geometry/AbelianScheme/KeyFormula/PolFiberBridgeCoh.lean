module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.Resolution

/-!
# Composition Compatibility of Open Cohomology Pullback

Proves `cohomologyOnPullback_comp_eq` (via `CategoryTheory.Sheaf.H'.resolutionClass` and
`Functor.mapInjectiveResolution`) and `pullbackObjUnitIso_comp_congr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory Opposite
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma cohomologyOnTopIso_hom_eq_cohomologyOnRes_top {X : Scheme.{0}} (M : X.Modules) (n : ℕ)
    (x : cohomologyOn M n ⊤) :
    (Scheme.Modules.cohomologyOnTopIso M n).hom x =
      (Scheme.Modules.cohomologyOnTopIso M n).hom (cohomologyOnRes M n le_rfl x) := by
  simp [cohomologyOnRes_refl]

lemma cohomologyOnPullback_comp_eq {W Y X : Scheme.{0}}
    (q : W ⟶ Y) (p : Y ⟶ X) (r : W ⟶ X) (hq : q ≫ p = r)
    [IsOpenImmersion q] [IsOpenImmersion p] [IsOpenImmersion r]
    (M : X.Modules) (n : ℕ) {U V : X.Opens} (hVU : V ≤ U)
    (hU : (⊤ : Y.Opens) ≤ p ⁻¹ᵁ U) (hV : (⊤ : W.Opens) ≤ r ⁻¹ᵁ V)
    (c : cohomologyOn M n U) :
    let α : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p).obj M) ≅
        (Scheme.Modules.pullback r).obj M :=
      (Scheme.Modules.pullbackComp q p).app M ≪≫ (Scheme.Modules.pullbackCongr hq).app M
    cohomologyMap α.hom n
        (q.cohomologyPullback ((Scheme.Modules.pullback p).obj M) n
          ((Scheme.Modules.cohomologyOnTopIso _ n).hom
            (cohomologyOnRes _ n hU (p.cohomologyOnPullback M n U c)))) =
      (Scheme.Modules.cohomologyOnTopIso _ n).hom
        (cohomologyOnRes _ n hV (r.cohomologyOnPullback M n V (cohomologyOnRes M n hVU c))) := by
  intro α
  let P := injectiveResolution M
  have hflasque : ∀ j k, Subsingleton
      ((((Scheme.Modules.toSheaf X).mapHomologicalComplex _).obj P.cocomplex).X j |>.H' (k + 1) U) :=
    fun j k ↦ Scheme.Modules.subsingleton_cohomologyOn_succ_of_isFlasque (P.cocomplex.X j) k U
  obtain ⟨s, hs, rfl⟩ := CategoryTheory.Sheaf.H'.resolutionClass_surjective
    (K := ((Scheme.Modules.toSheaf X).mapHomologicalComplex _).obj P.cocomplex)
    ((Scheme.Modules.toSheaf X).map (P.ι.f 0))
    (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact _ P.exact₀)
    (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) U hflasque c
  let _ : (Scheme.Modules.pullback p).PreservesInjectiveObjects :=
    ⟨fun {I} _ ↦ Scheme.Modules.injective_pullback_obj_of_isOpenImmersion p I⟩
  let P_p : InjectiveResolution ((Scheme.Modules.pullback p).obj M) :=
    (Scheme.Modules.pullback p).mapInjectiveResolution P
  have hs_p : ((Scheme.Modules.pullback p).map (P.cocomplex.d n (n + 1))).app ⊤
      (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s) = 0 := by
    erw [p.pullbackSectionsLE_naturality]
    rw [show (P.cocomplex.d n (n + 1)).app U s = 0 from hs, map_zero]
  have hp_res : cohomologyOnRes _ n hU (p.cohomologyOnPullback M n U
        (CategoryTheory.Sheaf.H'.resolutionClass
          (K := ((Scheme.Modules.toSheaf X).mapHomologicalComplex _).obj P.cocomplex)
          ((Scheme.Modules.toSheaf X).map (P.ι.f 0))
          (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
          (CochainComplex.map_augmentation_exact _ P.exact₀)
          (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) U s hs)) =
      CategoryTheory.Sheaf.H'.resolutionClass
        (K := ((Scheme.Modules.pullback p ⋙ Scheme.Modules.toSheaf Y).mapHomologicalComplex _).obj
          P.cocomplex)
        ((Scheme.Modules.pullback p ⋙ Scheme.Modules.toSheaf Y).map (P.ι.f 0))
        (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
        (CochainComplex.map_augmentation_exact _ P.exact₀)
        (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ)
        ⊤ (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s) hs_p := by
    rw [Scheme.Hom.cohomologyOnPullback_resolutionClass p P U s hs]
    refine (CategoryTheory.Sheaf.H'.cohomologyPresheaf_map_resolutionClass
      (K := ((Scheme.Modules.pullback p ⋙ Scheme.Modules.toSheaf Y).mapHomologicalComplex _).obj
        P.cocomplex)
      ((Scheme.Modules.pullback p ⋙ Scheme.Modules.toSheaf Y).map (P.ι.f 0)) _ _ _ _
      (homOfLE hU) _ _).trans ?_
    congr 1
    exact (p.pullbackSectionsLE_apply (P.cocomplex.X n) U ⊤ hU s).symm
  erw [← Scheme.Hom.cohomologyOnTopIso_hom_cohomologyOnPullback q ((Scheme.Modules.pullback p).obj M) n]
  rw [hp_res]
  have hq_pull := Scheme.Hom.cohomologyOnPullback_resolutionClass q P_p ⊤
    (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s) hs_p
  erw [hq_pull]
  have htop_q : (q ⁻¹ᵁ (⊤ : Y.Opens)) = ⊤ := q.preimage_top
  erw [cohomologyOnTopIso_hom_eq_cohomologyOnRes_top _ n]
  have hs_qp : ((Scheme.Modules.pullback q).map (P_p.cocomplex.d n (n + 1))).app (q ⁻¹ᵁ ⊤)
      (q.pullbackSections (P_p.cocomplex.X n) ⊤
        (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s)) = 0 := by
    erw [q.pullbackSections_naturality (M := P_p.cocomplex.X n) (U := ⊤)
      (P_p.cocomplex.d n (n + 1)) (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s)]
    have hd : (P_p.cocomplex.d n (n + 1)).app ⊤
        (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s) = 0 := hs_p
    rw [hd, map_zero]
  have hq_res : cohomologyOnRes ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p).obj M))
        n htop_q.ge
        (CategoryTheory.Sheaf.H'.resolutionClass
          (K := ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
            P_p.cocomplex)
          ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).map (P_p.ι.f 0))
          (CochainComplex.map_augmentation_comp_d _ P_p.ι_f_zero_comp_complex_d)
          (CochainComplex.map_augmentation_exact _ P_p.exact₀)
          (CochainComplex.map_exactAt_succ _ P_p.cocomplex_exactAt_succ)
          (q ⁻¹ᵁ ⊤) (q.pullbackSections (P_p.cocomplex.X n) ⊤
            (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s)) hs_qp) =
      CategoryTheory.Sheaf.H'.resolutionClass
        (K := ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
          P_p.cocomplex)
        ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).map (P_p.ι.f 0))
        (CochainComplex.map_augmentation_comp_d _ P_p.ι_f_zero_comp_complex_d)
        (CochainComplex.map_augmentation_exact _ P_p.exact₀)
        (CochainComplex.map_exactAt_succ _ P_p.cocomplex_exactAt_succ)
        ⊤ (q.pullbackSectionsLE _ ⊤ ⊤ htop_q.ge (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s))
        (by
          change ((Scheme.Modules.pullback q).map (P_p.cocomplex.d n (n + 1))).app ⊤ _ = 0
          erw [q.pullbackSectionsLE_naturality]
          have hd : (P_p.cocomplex.d n (n + 1)).app ⊤
              (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s) = 0 := hs_p
          rw [hd, map_zero]) := by
    refine (CategoryTheory.Sheaf.H'.cohomologyPresheaf_map_resolutionClass
      (K := ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
        P_p.cocomplex)
      ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).map (P_p.ι.f 0)) _ _ _ _
      (homOfLE htop_q.ge) _ _).trans ?_
    congr 1
    exact (q.pullbackSectionsLE_apply _ ⊤ ⊤ htop_q.ge _).symm
  let ψ : (((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
        P_p.cocomplex) ⟶
      ((Scheme.Modules.pullback r ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
        P.cocomplex :=
    (NatTrans.mapHomologicalComplex
      (Functor.whiskerRight ((Scheme.Modules.pullbackComp q p).hom ≫
        (Scheme.Modules.pullbackCongr hq).hom) (Scheme.Modules.toSheaf W)) _).app P.cocomplex
  have hψ : ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).map (P_p.ι.f 0)) ≫ ψ.f 0 =
      ((Scheme.Modules.toSheaf W).map α.hom) ≫
        ((Scheme.Modules.pullback r ⋙ Scheme.Modules.toSheaf W).map (P.ι.f 0)) := by
    dsimp only [ψ, α]
    rw [CategoryTheory.Functor.mapInjectiveResolution_ι_f_zero]
    change (Scheme.Modules.toSheaf W).map
        ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullback p).map (P.ι.f 0))) ≫
      (Scheme.Modules.toSheaf W).map
        (((Scheme.Modules.pullbackComp q p).hom.app (P.cocomplex.X 0) ≫
          (Scheme.Modules.pullbackCongr hq).hom.app (P.cocomplex.X 0))) =
      (Scheme.Modules.toSheaf W).map (α.hom ≫ (Scheme.Modules.pullback r).map (P.ι.f 0))
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    dsimp only [α]
    rw [Iso.trans_hom, Category.assoc]
    erw [(Scheme.Modules.pullbackComp q p).hom.naturality_assoc (P.ι.f 0),
      (Scheme.Modules.pullbackCongr hq).hom.naturality (P.ι.f 0)]
    rfl
  erw [hq_res]
  have hm := Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap
    ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback p).obj M)) α.hom n
    (CategoryTheory.Sheaf.H'.resolutionClass
      (K := ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
        P_p.cocomplex)
      ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).map (P_p.ι.f 0))
      (CochainComplex.map_augmentation_comp_d _ P_p.ι_f_zero_comp_complex_d)
      (CochainComplex.map_augmentation_exact _ P_p.exact₀)
      (CochainComplex.map_exactAt_succ _ P_p.cocomplex_exactAt_succ)
      ⊤ (q.pullbackSectionsLE _ ⊤ ⊤ htop_q.ge (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s))
      (by
        change ((Scheme.Modules.pullback q).map (P_p.cocomplex.d n (n + 1))).app ⊤ _ = 0
        erw [q.pullbackSectionsLE_naturality]
        have hd : (P_p.cocomplex.d n (n + 1)).app ⊤
            (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s) = 0 := hs_p
        rw [hd, map_zero]))
  rw [Scheme.Modules.cohomologyFunctor_map] at hm
  refine hm.symm.trans ?_
  congr 1
  have hL := CategoryTheory.Sheaf.H'.cohomologyPresheafFunctor_map_app_resolutionClass
    (K := ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
      P_p.cocomplex)
    (K' := ((Scheme.Modules.pullback r ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
      P.cocomplex)
    ((Scheme.Modules.pullback q ⋙ Scheme.Modules.toSheaf W).map (P_p.ι.f 0))
    (CochainComplex.map_augmentation_comp_d _ P_p.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact _ P_p.exact₀)
    (CochainComplex.map_exactAt_succ _ P_p.cocomplex_exactAt_succ)
    ⊤ ((Scheme.Modules.pullback r ⋙ Scheme.Modules.toSheaf W).map (P.ι.f 0))
    (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
    (CochainComplex.map_augmentation_exact _ P.exact₀)
    (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ)
    (ψ := ψ) hψ
    (q.pullbackSectionsLE _ ⊤ ⊤ htop_q.ge (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s))
    (by
      change ((Scheme.Modules.pullback q).map (P_p.cocomplex.d n (n + 1))).app ⊤ _ = 0
      erw [q.pullbackSectionsLE_naturality]
      have hd : (P_p.cocomplex.d n (n + 1)).app ⊤
          (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s) = 0 := by
        change ((Scheme.Modules.pullback p).map (P.cocomplex.d n (n + 1))).app ⊤ _ = 0
        erw [p.pullbackSectionsLE_naturality]
        rw [show (P.cocomplex.d n (n + 1)).app U s = 0 from hs, map_zero]
      rw [hd, map_zero])
  have hr_res : cohomologyOnRes _ n hV (r.cohomologyOnPullback M n V (cohomologyOnRes M n hVU
        (CategoryTheory.Sheaf.H'.resolutionClass
          (K := ((Scheme.Modules.toSheaf X).mapHomologicalComplex _).obj P.cocomplex)
          ((Scheme.Modules.toSheaf X).map (P.ι.f 0))
          (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
          (CochainComplex.map_augmentation_exact _ P.exact₀)
          (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ) U s hs))) =
      CategoryTheory.Sheaf.H'.resolutionClass
        (K := ((Scheme.Modules.pullback r ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
          P.cocomplex)
        ((Scheme.Modules.pullback r ⋙ Scheme.Modules.toSheaf W).map (P.ι.f 0))
        (CochainComplex.map_augmentation_comp_d _ P.ι_f_zero_comp_complex_d)
        (CochainComplex.map_augmentation_exact _ P.exact₀)
        (CochainComplex.map_exactAt_succ _ P.cocomplex_exactAt_succ)
        ⊤ (r.pullbackSectionsLE (P.cocomplex.X n) V ⊤ hV
          ((P.cocomplex.X n).presheaf.map (homOfLE hVU).op s)) (by
          change ((Scheme.Modules.pullback r).map (P.cocomplex.d n (n + 1))).app ⊤ _ = 0
          erw [r.pullbackSectionsLE_naturality]
          have hds := ConcreteCategory.congr_hom
            ((P.cocomplex.d n (n + 1)).mapPresheaf.naturality (homOfLE hVU).op) s
          change (P.cocomplex.d n (n + 1)).app V
              ((P.cocomplex.X n).presheaf.map (homOfLE hVU).op s) =
            (P.cocomplex.X (n + 1)).presheaf.map (homOfLE hVU).op
              ((P.cocomplex.d n (n + 1)).app U s) at hds
          rw [show (P.cocomplex.d n (n + 1)).app U s = 0 from hs, map_zero] at hds
          rw [hds, map_zero]) := by
    erw [CategoryTheory.Sheaf.H'.cohomologyPresheaf_map_resolutionClass
        (K := ((Scheme.Modules.toSheaf X).mapHomologicalComplex _).obj P.cocomplex)
        ((Scheme.Modules.toSheaf X).map (P.ι.f 0)) _ _ _ _ (homOfLE hVU) _ _]
    rw [Scheme.Hom.cohomologyOnPullback_resolutionClass r P V _ _]
    refine (CategoryTheory.Sheaf.H'.cohomologyPresheaf_map_resolutionClass
      (K := ((Scheme.Modules.pullback r ⋙ Scheme.Modules.toSheaf W).mapHomologicalComplex _).obj
        P.cocomplex)
      ((Scheme.Modules.pullback r ⋙ Scheme.Modules.toSheaf W).map (P.ι.f 0)) _ _ _ _
      (homOfLE hV) _ _).trans ?_
    congr 1
    exact (r.pullbackSectionsLE_apply (P.cocomplex.X n) V ⊤ hV _).symm
  have hsec : (ψ.f n).hom.app (op ⊤)
        (q.pullbackSectionsLE _ ⊤ ⊤ htop_q.ge (p.pullbackSectionsLE (P.cocomplex.X n) U ⊤ hU s)) =
      r.pullbackSectionsLE (P.cocomplex.X n) V ⊤ hV
        ((P.cocomplex.X n).presheaf.map (homOfLE hVU).op s) := by
    have hV' : (⊤ : W.Opens) ≤ r ⁻¹ᵁ U := fun x _ ↦ hVU (hV (Set.mem_univ x))
    have hW : (⊤ : W.Opens) ≤ (q ≫ p) ⁻¹ᵁ U := by rw [hq]; exact hV'
    rw [r.pullbackSectionsLE_map _ U ⊤ hV' (homOfLE hVU) hV s]
    have e1 := p.pullbackSectionsLE_comp_hom (P.cocomplex.X n) U q ⊤ hU (W := ⊤) htop_q.ge s
    have e2 := Scheme.Hom.pullbackSectionsLE_congr (q ≫ p) (P.cocomplex.X n) U ⊤ hW hq s
    exact (congrArg (((Scheme.Modules.pullbackCongr hq).hom.app _).app ⊤) e1).trans e2
  change ((CategoryTheory.Sheaf.cohomologyPresheafFunctor _ n).map
      ((Scheme.Modules.toSheaf W).map α.hom)).app (op ⊤) _ = _
  refine hL.trans ?_
  rw [hr_res]
  congr 1

lemma pullbackObjUnitIso_comp_congr {W Y X : Scheme.{0}} (q : W ⟶ Y) (p : Y ⟶ X)
    (r : W ⟶ X) (hq : q ≫ p = r) :
    ((Scheme.Modules.pullbackComp q p).hom.app (SheafOfModules.unit X.ringCatSheaf) ≫
        (Scheme.Modules.pullbackCongr hq).hom.app (SheafOfModules.unit X.ringCatSheaf)) ≫
      (Scheme.Modules.pullbackObjUnitIso r).hom =
      (Scheme.Modules.pullback q).map (Scheme.Modules.pullbackObjUnitIso p).hom ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom := by
  subst hq
  rw [← Scheme.Modules.pullbackObjUnitIso_comp q p]
  dsimp only [Scheme.Modules.pullbackCongr]
  erw [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id, ← Category.assoc,
    Iso.hom_inv_id_app]
  rw [Category.id_comp]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
