module

public import Lib.General.Groups.RationalGL2.NormUCochainsMap
import Lib.General.Groups.RationalGL2.BorelNormComparisonHelper
import Lib.General.Groups.RationalGL2.BorelNormZero
import Lib.General.Groups.RationalGL2.CofreeAcyclicity
import Lib.General.Groups.RationalGL2.NormUCofreeAcyclic
import Mathlib.Tactic.Lemma

/-!
# Quasi-isomorphism `Hⁱ(B, M) ≅ Hⁱ(C̄•(U, M)^T)`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

open BorelNormComparisonHelper

private lemma uCochainComplexTInvFunctor_mapShortComplex_shortExact
    {X : ShortComplex (BMod R)} (hX : X.ShortExact) :
    (X.map (uCochainComplexTInvFunctor R)).ShortExact := by
  have hfg : Function.Exact ((resU R).map X.f) ((resU R).map X.g) :=
    X.comoduleCat_exact_iff_function_exact.1 hX.exact
  have hf : Function.Injective ((resU R).map X.f) := hX.comoduleCat_injective_f
  have hg : Function.Surjective ((resU R).map X.g) := hX.comoduleCat_surjective_g
  refine shortExact_of_degreewise_shortExact R _ fun n ↦ ?_
  let _ := uCochainsTComodule R X.X₁ n; let _ := uCochainsTComodule R X.X₂ n
  let _ := uCochainsTComodule R X.X₃ n
  refine fixedMap_shortExact R (uCochainsMapTHom R X.f n) (uCochainsMapTHom R X.g n) ?_ ?_ ?_
  · change Function.Injective (uCochainsMapTHom R X.f n).toLinearMap; rw [uCochainsMapTHom_toLinearMap]
    exact TauCeti.Comodule.Cohomology.cochainsMap_injective hf n
  · change Function.Exact (uCochainsMapTHom R X.f n).toLinearMap (uCochainsMapTHom R X.g n).toLinearMap
    rw [uCochainsMapTHom_toLinearMap, uCochainsMapTHom_toLinearMap]
    exact TauCeti.Comodule.Cohomology.cochainsMap_exact hfg hg n
  · change Function.Surjective (uCochainsMapTHom R X.g n).toLinearMap; rw [uCochainsMapTHom_toLinearMap]
    exact TauCeti.Comodule.Cohomology.cochainsMap_surjective hg n

private lemma normUCochainComplexTInvFunctor_mapShortComplex_shortExact
    {X : ShortComplex (BMod R)} (hX : X.ShortExact) :
    (X.map (normUCochainComplexTInvFunctor R)).ShortExact := by
  have hfg : Function.Exact X.f X.g := X.comoduleCat_exact_iff_function_exact.1 hX.exact
  have hf : Function.Injective X.f := hX.comoduleCat_injective_f
  have hg : Function.Surjective X.g := hX.comoduleCat_surjective_g
  have _ : Module.Flat R (ouPos R) :=
    Module.Flat.of_retract (ouPosIncl R) (ouPosProj R) (ouPosProj_comp_incl R)
  refine shortExact_of_degreewise_shortExact R _ fun n ↦ ?_
  let _ := normUCochainsTComodule R X.X₁ n; let _ := normUCochainsTComodule R X.X₂ n
  let _ := normUCochainsTComodule R X.X₃ n
  have hdeg : ∀ k, Function.Exact (normUCochainsMap R X.f k) (normUCochainsMap R X.g k) ∧
      Function.Injective (normUCochainsMap R X.f k) ∧
      Function.Surjective (normUCochainsMap R X.g k) := by
    intro k; induction k with
    | zero => exact ⟨hfg, hf, hg⟩
    | succ k ih =>
      exact ⟨rTensor_exact (ouPos R) ih.1 ih.2.2,
        Module.Flat.rTensor_preserves_injective_linearMap _ ih.2.1,
        LinearMap.rTensor_surjective (ouPos R) ih.2.2⟩
  have hse := fixedMap_shortExact R (normUCochainsMapTHom R X.f n) (normUCochainsMapTHom R X.g n)
    (by change Function.Injective (normUCochainsMapTHom R X.f n).toLinearMap
        rw [normUCochainsMapTHom_toLinearMap]; exact (hdeg n).2.1)
    (by change Function.Exact (normUCochainsMapTHom R X.f n).toLinearMap
          (normUCochainsMapTHom R X.g n).toLinearMap
        rw [normUCochainsMapTHom_toLinearMap, normUCochainsMapTHom_toLinearMap]; exact (hdeg n).1)
    (by change Function.Surjective (normUCochainsMapTHom R X.g n).toLinearMap
        rw [normUCochainsMapTHom_toLinearMap]; exact (hdeg n).2.2)
  have he : ShortComplex.mk (ModuleCat.ofHom (normUCochainsMapTHom R X.f n).fixedMap)
        (ModuleCat.ofHom (normUCochainsMapTHom R X.g n).fixedMap) (by
          apply ModuleCat.hom_ext; ext x
          exact (TauCeti.Comodule.Hom.fixedMap_apply (normUCochainsMapTHom R X.g n) _).trans
            ((congrArg (normUCochainsMapTHom R X.g n)
              (TauCeti.Comodule.Hom.fixedMap_apply (normUCochainsMapTHom R X.f n) x)).trans
              (by change (normUCochainsMapTHom R X.g n).toLinearMap
                    ((normUCochainsMapTHom R X.f n).toLinearMap x.1) = 0
                  rw [normUCochainsMapTHom_toLinearMap, normUCochainsMapTHom_toLinearMap]
                  exact (hdeg n).1 _ |>.mpr ⟨x.1, rfl⟩))) ≅
      (X.map (normUCochainComplexTInvFunctor R)).map (HomologicalComplex.eval _ _ n) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by apply ModuleCat.hom_ext; ext x
          simp only [ShortComplex.map_f, HomologicalComplex.eval_map, Iso.refl_hom]
          apply Subtype.ext
          change normUCochainsMap R X.f n x.1 = ((normUCochainsMapTHom R X.f n).fixedMap x).1
          exact (LinearMap.congr_fun (normUCochainsMapTHom_toLinearMap R X.f n).symm x.1).trans
            (TauCeti.Comodule.Hom.fixedMap_apply (normUCochainsMapTHom R X.f n) x).symm)
      (by apply ModuleCat.hom_ext; ext x
          simp only [ShortComplex.map_g, HomologicalComplex.eval_map, Iso.refl_hom]
          apply Subtype.ext
          change normUCochainsMap R X.g n x.1 = ((normUCochainsMapTHom R X.g n).fixedMap x).1
          exact (LinearMap.congr_fun (normUCochainsMapTHom_toLinearMap R X.g n).symm x.1).trans
            (TauCeti.Comodule.Hom.fixedMap_apply (normUCochainsMapTHom R X.g n) x).symm)
  exact ShortComplex.shortExact_of_iso he hse

private lemma isIso_homologyMap_of_dimShift
    (F G : BMod R ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (η : F ⟶ G)
    (hF_exact : ∀ M : BMod R, ((borelCofreeShortComplex R M).map F).ShortExact)
    (hG_exact : ∀ M : BMod R, ((borelCofreeShortComplex R M).map G).ShortExact)
    (hF_acyclic : ∀ (N : ModuleCat.{u} R) (k : ℕ),
      Limits.IsZero ((F.obj ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)).homology (k + 1)))
    (hG_acyclic : ∀ (N : ModuleCat.{u} R) (k : ℕ),
      Limits.IsZero ((G.obj ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)).homology (k + 1)))
    (h0 : ∀ M : BMod R, IsIso (HomologicalComplex.homologyMap (η.app M) 0))
    (M : BMod R) (i : ℕ) :
    IsIso (HomologicalComplex.homologyMap (η.app M) i) := by
  induction i generalizing M with
  | zero => exact h0 M
  | succ i ih =>
    let S := borelCofreeShortComplex R M
    have hSF := hF_exact M; have hSG := hG_exact M
    let φ : S.map F ⟶ S.map G :=
      { τ₁ := η.app S.X₁, τ₂ := η.app S.X₂, τ₃ := η.app S.X₃
        comm₁₂ := (η.naturality S.f).symm, comm₂₃ := (η.naturality S.g).symm }
    have hx2_i : IsIso (HomologicalComplex.homologyMap φ.τ₂ i) := ih S.X₂
    have hx3_i : IsIso (HomologicalComplex.homologyMap φ.τ₃ i) := ih S.X₃
    have hzF : Limits.IsZero ((S.map F).X₂.homology (i + 1)) := hF_acyclic _ i
    have hzG : Limits.IsZero ((S.map G).X₂.homology (i + 1)) := hG_acyclic _ i
    have hx2_succ : IsIso (HomologicalComplex.homologyMap φ.τ₂ (i + 1)) :=
      ⟨⟨0, hzF.eq_of_src _ _, hzG.eq_of_src _ _⟩⟩
    have hepi_δG : Epi (hSG.δ i (i + 1) rfl) := hSG.epi_δ i (i + 1) rfl hzG
    have hnat := HomologicalComplex.HomologySequence.δ_naturality φ hSF hSG i (i + 1) rfl
    have hepi : Epi (HomologicalComplex.homologyMap φ.τ₁ (i + 1)) := epi_of_epi_fac hnat
    let Ψ := (ComposableArrows.δ₀Functor ⋙ ComposableArrows.δlastFunctor).map
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hSF hSG i (i + 1) rfl)
    have hmono : Mono (HomologicalComplex.homologyMap φ.τ₁ (i + 1)) :=
      Abelian.mono_of_epi_of_mono_of_mono Ψ
        (HomologicalComplex.HomologySequence.composableArrows₅_exact hSF i (i + 1) rfl).δ₀.δlast
        (HomologicalComplex.HomologySequence.composableArrows₅_exact hSG i (i + 1) rfl).δ₀.δlast
        (inferInstance : Epi (HomologicalComplex.homologyMap φ.τ₂ i))
        (inferInstance : Mono (HomologicalComplex.homologyMap φ.τ₃ i))
        (inferInstance : Mono (HomologicalComplex.homologyMap φ.τ₂ (i + 1)))
    exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap φ.τ₁ (i + 1))

/-- `borelToUCochainComplexMap R M : C•(B, M) ⟶ C•(U, M)^T` is a quasi-isomorphism for every `M`. -/
theorem borelToUCochainsTInv_isQuasiIso (M : BMod R) (i : ℕ) :
    IsIso (HomologicalComplex.homologyMap (borelToUCochainComplexMap R M) i) :=
  isIso_homologyMap_of_dimShift R
    (TauCeti.Comodule.Cohomology.cochainComplexFunctor R (OB R)) (uCochainComplexTInvFunctor R)
    (borelToUCochainComplexNatTrans R)
    (fun X ↦ TauCeti.Comodule.Cohomology.map_cochainComplexFunctor_shortExact
      (borelCofreeShortComplex_shortExact R X))
    (fun X ↦ uCochainComplexTInvFunctor_mapShortComplex_shortExact R
      (borelCofreeShortComplex_shortExact R X))
    (fun N k ↦ isZero_cohomology_cofree_succ R (OB R) N k)
    (fun N k ↦ (exactAt_uCochainComplexTInv_cofree R N k).isZero_homology)
    (isIso_borelToUCochainComplexMap_zero R) M i

/-- `normUToUCochainComplexMap R M : C̄•(U, M)^T ⟶ C•(U, M)^T` is a quasi-isomorphism for every `M`. -/
theorem normUToUCochainsTInv_isQuasiIso (M : BMod R) (i : ℕ) :
    IsIso (HomologicalComplex.homologyMap (normUToUCochainComplexMap R M) i) :=
  isIso_homologyMap_of_dimShift R
    (normUCochainComplexTInvFunctor R) (uCochainComplexTInvFunctor R)
    (normUToUCochainComplexNatTrans R)
    (fun X ↦ normUCochainComplexTInvFunctor_mapShortComplex_shortExact R
      (borelCofreeShortComplex_shortExact R X))
    (fun X ↦ uCochainComplexTInvFunctor_mapShortComplex_shortExact R
      (borelCofreeShortComplex_shortExact R X))
    (fun N k ↦ (exactAt_normUCochainComplexTInv_cofree R N k).isZero_homology)
    (fun N k ↦ (exactAt_uCochainComplexTInv_cofree R N k).isZero_homology)
    (isIso_normUToUCochainComplexMap_zero R) M i

/-- Canonical isomorphism `Hⁱ(B, M) ≅ Hⁱ(C̄•(U, M)^T)` obtained from the quasi-isomorphism zig-zag
`C•(B, M) → C•(U, M)^T ← C̄•(U, M)^T`. -/
noncomputable def borelCohomologyIsoNormU (M : BMod R) (i : ℕ) :
    borelCohomology R M i ≅ (normUCochainComplexTInv R M).homology i :=
  haveI := borelToUCochainsTInv_isQuasiIso R M i
  haveI := normUToUCochainsTInv_isQuasiIso R M i
  (asIso (HomologicalComplex.homologyMap (borelToUCochainComplexMap R M) i)).trans
    (asIso (HomologicalComplex.homologyMap (normUToUCochainComplexMap R M) i)).symm

/-- Naturality of `borelCohomologyIsoNormU` with respect to `B`-module morphisms `f : M ⟶ N`. -/
theorem borelCohomologyIsoNormU_naturality {M N : BMod R} (f : M ⟶ N) (i : ℕ) :
    (borelCohomologyFunctor R i).map f ≫ (borelCohomologyIsoNormU R N i).hom =
      (borelCohomologyIsoNormU R M i).hom ≫
        HomologicalComplex.homologyMap (normUCochainComplexTInvMap R f) i := by
  have _ := borelToUCochainsTInv_isQuasiIso R M i
  have _ := normUToUCochainsTInv_isQuasiIso R M i
  have _ := borelToUCochainsTInv_isQuasiIso R N i
  have _ := normUToUCochainsTInv_isQuasiIso R N i
  dsimp only [borelCohomologyFunctor]
  erw [Functor.comp_map, TauCeti.Comodule.Cohomology.cochainComplexFunctor_map,
    HomologicalComplex.homologyFunctor_map]
  have h1 : HomologicalComplex.homologyMap (TauCeti.Comodule.Cohomology.cochainComplexMap f) i ≫
      HomologicalComplex.homologyMap (borelToUCochainComplexMap R N) i =
      HomologicalComplex.homologyMap (borelToUCochainComplexMap R M) i ≫
        HomologicalComplex.homologyMap (uCochainComplexTInvMap R f) i := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · i)
      ((borelToUCochainComplexNatTrans R).naturality f)
  have h2 : HomologicalComplex.homologyMap (normUCochainComplexTInvMap R f) i ≫
      HomologicalComplex.homologyMap (normUToUCochainComplexMap R N) i =
      HomologicalComplex.homologyMap (normUToUCochainComplexMap R M) i ≫
        HomologicalComplex.homologyMap (uCochainComplexTInvMap R f) i := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · i)
      ((normUToUCochainComplexNatTrans R).naturality f)
  simp only [borelCohomologyIsoNormU, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  erw [← Category.assoc, h1, IsIso.comp_inv_eq, Category.assoc, h2, ← Category.assoc,
    Category.assoc (HomologicalComplex.homologyMap (borelToUCochainComplexMap R M) i),
    IsIso.inv_hom_id, Category.comp_id]; rfl

end RationalGL2
