module

public import Lib.General.Groups.RationalGL2.LerayDegZero
public import Lib.General.Groups.RationalGL2.RightDerivedLES
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Shifted injective resolutions and degree-1 `fixedFunctor` homology isomorphisms
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

noncomputable def fixedIndComplexIso (K : CochainComplex (BMod R) ℕ) :
    ((fixedFunctor R (OGL2 R)).mapHomologicalComplex _).obj
      (((indBToGL2 R).mapHomologicalComplex _).obj K) ≅
    ((fixedFunctor R (OB R)).mapHomologicalComplex _).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (fixedIndIso R).app (K.X n))
    (fun n m _ ↦ ((fixedIndIso R).hom.naturality (K.d n m)).symm)

lemma fixedIndComplexIso_naturality {K L : CochainComplex (BMod R) ℕ} (φ : K ⟶ L) :
    ((fixedFunctor R (OGL2 R)).mapHomologicalComplex _).map
        (((indBToGL2 R).mapHomologicalComplex _).map φ) ≫
      (fixedIndComplexIso R L).hom =
      (fixedIndComplexIso R K).hom ≫ ((fixedFunctor R (OB R)).mapHomologicalComplex _).map φ := by
  ext n : 1
  exact (fixedIndIso R).hom.naturality (φ.f n)

noncomputable def shiftOne {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    (K : CochainComplex C ℕ) : CochainComplex C ℕ where
  X n := K.X (n + 1)
  d i j := if h : i + 1 = j then K.d (i + 1) (j + 1) else 0
  shape _ _ h := by
    change ¬(_ + 1 = _) at h
    simp [h]
  d_comp_d' i j k hij hjk := by
    change (ComplexShape.up ℕ).Rel i j at hij
    change (ComplexShape.up ℕ).Rel j k at hjk
    subst hij; subst hjk
    simp [K.d_comp_d]

@[simp]
lemma shiftOne_X {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    (K : CochainComplex C ℕ) (n : ℕ) : (shiftOne K).X n = K.X (n + 1) := rfl

@[simp]
lemma shiftOne_d {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    (K : CochainComplex C ℕ) (n : ℕ) :
    (shiftOne K).d n (n + 1) = K.d (n + 1) (n + 2) := by
  simp [shiftOne]

noncomputable def shiftOneMap {C : Type*} [Category* C] [Preadditive C]
    [Limits.HasZeroObject C] {K L : CochainComplex C ℕ} (φ : K ⟶ L) :
    shiftOne K ⟶ shiftOne L where
  f n := φ.f (n + 1)
  comm' i j h := by
    change (ComplexShape.up ℕ).Rel i j at h
    subst h
    rw [shiftOne_d, shiftOne_d]
    exact φ.comm (i + 1) (i + 2)

@[simp]
lemma shiftOneMap_f {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    {K L : CochainComplex C ℕ} (φ : K ⟶ L) (n : ℕ) :
    (shiftOneMap φ).f n = φ.f (n + 1) := rfl

noncomputable def shiftOneHomologyIso {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) (k : ℕ) :
    (shiftOne K).homology (k + 1) ≅ K.homology (k + 2) :=
  ShortComplex.homologyMapIso ((shiftOne K).isoSc' k (k + 1) (k + 2) (by simp) (by simp)) ≪≫
    ShortComplex.homologyMapIso
      (ShortComplex.isoMk
        (S₁ := (shiftOne K).sc' k (k + 1) (k + 2))
        (S₂ := K.sc' (k + 1) (k + 2) (k + 3))
        (Iso.refl (K.X (k + 1))) (Iso.refl (K.X (k + 2))) (Iso.refl (K.X (k + 3)))
        (by dsimp; rw [shiftOne_d, Category.id_comp, Category.comp_id])
        (by dsimp; rw [shiftOne_d, Category.id_comp, Category.comp_id])) ≪≫
    (ShortComplex.homologyMapIso (K.isoSc' (k + 1) (k + 2) (k + 3) (by simp) (by simp))).symm

lemma shiftOneHomologyIso_naturality {C : Type*} [Category* C] [Abelian C]
    {K L : CochainComplex C ℕ} (φ : K ⟶ L) (k : ℕ) :
    HomologicalComplex.homologyMap (shiftOneMap φ) (k + 1) ≫ (shiftOneHomologyIso L k).hom =
      (shiftOneHomologyIso K k).hom ≫ HomologicalComplex.homologyMap φ (k + 2) := by
  simp only [shiftOneHomologyIso, Iso.trans_hom, Iso.symm_hom,
    ShortComplex.homologyMapIso_hom, ShortComplex.homologyMapIso_inv, Category.assoc]
  have h1 : HomologicalComplex.homologyMap (shiftOneMap φ) (k + 1) ≫
      ShortComplex.homologyMap ((shiftOne L).isoSc' k (k + 1) (k + 2) (by simp) (by simp)).hom =
      ShortComplex.homologyMap ((shiftOne K).isoSc' k (k + 1) (k + 2) (by simp) (by simp)).hom ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℕ)
          k (k + 1) (k + 2)).map (shiftOneMap φ)) := by
    change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ =
      ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact ((HomologicalComplex.natIsoSc' C (ComplexShape.up ℕ) k (k + 1) (k + 2)
      (by simp) (by simp)).hom.naturality (shiftOneMap φ))
  have h2 : ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℕ)
        k (k + 1) (k + 2)).map (shiftOneMap φ)) ≫
      ShortComplex.homologyMap (ShortComplex.isoMk
        (S₁ := (shiftOne L).sc' k (k + 1) (k + 2)) (S₂ := L.sc' (k + 1) (k + 2) (k + 3))
        (Iso.refl (L.X (k + 1))) (Iso.refl (L.X (k + 2))) (Iso.refl (L.X (k + 3)))
        (by dsimp; rw [shiftOne_d, Category.id_comp, Category.comp_id])
        (by dsimp; rw [shiftOne_d, Category.id_comp, Category.comp_id])).hom =
      ShortComplex.homologyMap (ShortComplex.isoMk
        (S₁ := (shiftOne K).sc' k (k + 1) (k + 2)) (S₂ := K.sc' (k + 1) (k + 2) (k + 3))
        (Iso.refl (K.X (k + 1))) (Iso.refl (K.X (k + 2))) (Iso.refl (K.X (k + 3)))
        (by dsimp; rw [shiftOne_d, Category.id_comp, Category.comp_id])
        (by dsimp; rw [shiftOne_d, Category.id_comp, Category.comp_id])).hom ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℕ)
          (k + 1) (k + 2) (k + 3)).map φ) := by
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1; ext <;> simp [ShortComplex.isoMk]
  have h3 : ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℕ)
        (k + 1) (k + 2) (k + 3)).map φ) ≫
      ShortComplex.homologyMap (L.isoSc' (k + 1) (k + 2) (k + 3) (by simp) (by simp)).inv =
      ShortComplex.homologyMap (K.isoSc' (k + 1) (k + 2) (k + 3) (by simp) (by simp)).inv ≫
        HomologicalComplex.homologyMap φ (k + 2) := by
    change ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _ =
      ShortComplex.homologyMap _ ≫ ShortComplex.homologyMap _
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact ((HomologicalComplex.natIsoSc' C (ComplexShape.up ℕ) (k + 1) (k + 2) (k + 3)
      (by simp) (by simp)).inv.naturality φ)
  rw [← Category.assoc, h1, Category.assoc]
  congr 1
  rw [← Category.assoc, h2, Category.assoc, h3]

noncomputable def shiftOneRes {C : Type*} [Category* C] [Abelian C]
    (J : CochainComplex C ℕ) (hI : ∀ n, Injective (J.X n))
    (hex : ∀ n, J.ExactAt (n + 2)) :
    InjectiveResolution (J.cycles 1) :=
  injectiveResolutionOfExact (shiftOne J) (fun n ↦ hI (n + 1)) (J.iCycles 1)
    (by change J.iCycles 1 ≫ (shiftOne J).d 0 1 = 0; rw [shiftOne_d]; exact J.iCycles_d 1 2)
    (inferInstanceAs (Mono (J.iCycles 1)))
    (by
      change (ShortComplex.mk (J.iCycles 1) ((shiftOne J).d 0 1) _).Exact
      simp only [shiftOne_d]
      exact ShortComplex.exact_of_f_is_kernel _ (J.cyclesIsKernel 1 2 (by simp)))
    (fun n ↦ by
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact Limits.IsZero.of_iso (by
        rw [← HomologicalComplex.exactAt_iff_isZero_homology]; exact hex n)
        (shiftOneHomologyIso J n))

noncomputable def shiftOneResRightDerivedIso {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions C] [HasInjectiveResolutions D]
    (F : C ⥤ D) [F.Additive] (J : CochainComplex C ℕ)
    (hI : ∀ n, Injective (J.X n)) (hex : ∀ n, J.ExactAt (n + 2)) (n : ℕ) :
    (F.rightDerived n).obj (J.cycles 1) ≅
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (shiftOne J)) :=
  (shiftOneRes J hI hex).isoRightDerivedObj F n

lemma mono_d_zero_one_of_isZero {M : BMod R}
    (hM : Limits.IsZero ((indBToGL2 R).obj M)) (I : InjectiveResolution M) :
    Mono (((indBToGL2 R).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex |>.d 0 1) := by
  have hlim : Limits.IsLimit (Limits.KernelFork.ofι ((indBToGL2 R).map (I.ι.f 0)) (by
      rw [← (indBToGL2 R).map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero])) :=
    (Limits.isLimitMapConeForkEquiv' (indBToGL2 R) I.ι_f_zero_comp_complex_d).toFun
      (Limits.isLimitOfPreserves (indBToGL2 R) I.isLimitKernelFork)
  refine ⟨fun {Z} f g hfg ↦ ?_⟩
  have h1 : hlim.lift (Limits.KernelFork.ofι (f - g) (by
      rw [Preadditive.sub_comp]; exact sub_eq_zero.mpr hfg)) ≫
      (indBToGL2 R).map (I.ι.f 0) = f - g :=
    hlim.fac _ Limits.WalkingParallelPair.zero
  have h2 : hlim.lift (Limits.KernelFork.ofι (f - g) (by
      rw [Preadditive.sub_comp]; exact sub_eq_zero.mpr hfg)) = 0 :=
    hM.eq_of_tgt _ 0
  rw [h2, Limits.zero_comp] at h1
  exact sub_eq_zero.mp h1.symm

lemma indShortExact (J : CochainComplex (GL2Mod R) ℕ) (hd : Mono (J.d 0 1)) :
    (ShortComplex.mk (J.toCycles 0 1) (J.homologyπ 1) (J.toCycles_comp_homologyπ 0 1)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (J.homologyIsCokernel 0 1 (by simp))
  mono_f := mono_of_mono_fac (J.toCycles_i 0 1)
  epi_g := inferInstance

noncomputable def fixedCyclesOneIso (J : CochainComplex (GL2Mod R) ℕ) :
    (((fixedFunctor R (OGL2 R)).mapHomologicalComplex (ComplexShape.up ℕ)).obj J).cycles 1 ≅
      (fixedFunctor R (OGL2 R)).obj (J.cycles 1) :=
  let F := fixedFunctor R (OGL2 R)
  let FJ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J
  have hlimF : Limits.IsLimit (Limits.KernelFork.ofι (F.map (J.iCycles 1)) (by
      rw [← F.map_comp, J.iCycles_d 1 2, F.map_zero])) :=
    (Limits.isLimitMapConeForkEquiv' F (J.iCycles_d 1 2)).toFun
      (Limits.isLimitOfPreserves F (J.cyclesIsKernel 1 2 (by simp)))
  Limits.IsLimit.conePointUniqueUpToIso (FJ.cyclesIsKernel 1 2 (by simp)) hlimF

lemma fixedCyclesOneIso_i (J : CochainComplex (GL2Mod R) ℕ) :
    (fixedCyclesOneIso R J).hom ≫ (fixedFunctor R (OGL2 R)).map (J.iCycles 1) =
      (((fixedFunctor R (OGL2 R)).mapHomologicalComplex (ComplexShape.up ℕ)).obj J).iCycles 1 := by
  dsimp [fixedCyclesOneIso]
  exact Limits.IsLimit.conePointUniqueUpToIso_hom_comp _ _ Limits.WalkingParallelPair.zero

noncomputable def fixedHomologyOneIso (J : CochainComplex (GL2Mod R) ℕ)
    (h0 : Injective (J.X 0)) (hd : Mono (J.d 0 1)) :
    (((fixedFunctor R (OGL2 R)).mapHomologicalComplex _).obj J).homology 1 ≅
      (fixedFunctor R (OGL2 R)).obj (J.homology 1) :=
  let F := fixedFunctor R (OGL2 R)
  let FJ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J
  have hS : (ShortComplex.mk (J.toCycles 0 1) (J.homologyπ 1)
      (J.toCycles_comp_homologyπ 0 1)).ShortExact := indShortExact R J hd
  have hSF := map_shortExact_of_isZero_rightDerived_one F hS
    (Functor.isZero_rightDerived_obj_injective_succ F 0 (J.X 0))
  let cIso := fixedCyclesOneIso R J
  have hc : cIso.hom ≫ F.map (J.iCycles 1) = FJ.iCycles 1 := fixedCyclesOneIso_i R J
  have hto : FJ.toCycles 0 1 ≫ cIso.hom = F.map (J.toCycles 0 1) := by
    rw [← cancel_mono (F.map (J.iCycles 1)), Category.assoc, hc, ← F.map_comp,
      J.toCycles_i 0 1, FJ.toCycles_i 0 1]; rfl
  let cc : Limits.CokernelCofork (FJ.toCycles 0 1) :=
    Limits.CokernelCofork.ofπ (cIso.hom ≫ F.map (J.homologyπ 1)) (by
      rw [← Category.assoc, hto, ← F.map_comp, J.toCycles_comp_homologyπ, F.map_zero])
  have hcc : Limits.IsColimit cc :=
    Limits.CokernelCofork.IsColimit.ofπ _ _
      (fun s hs ↦ hSF.gIsCokernel.desc (Limits.CokernelCofork.ofπ (cIso.inv ≫ s) (by
        have h1 : F.map (J.toCycles 0 1) ≫ cIso.inv = FJ.toCycles 0 1 := by
          rw [Iso.comp_inv_eq, hto]
        change (F.map (J.toCycles 0 1) ≫ cIso.inv) ≫ s = 0
        rw [h1, hs])))
      (fun s hs ↦ by
        simp only [Category.assoc]
        refine (congrArg (cIso.hom ≫ ·) (hSF.gIsCokernel.fac _ Limits.WalkingParallelPair.one)).trans
          ?_
        change cIso.hom ≫ (cIso.inv ≫ s) = s
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp])
      (fun s hs m hm ↦ by
        apply hSF.gIsCokernel.hom_ext
        intro j
        rcases j with _ | _
        · dsimp; simp [← F.map_comp]
        · erw [hSF.gIsCokernel.fac _ Limits.WalkingParallelPair.one]
          rw [← cancel_epi cIso.hom]
          change (cIso.hom ≫ F.map (J.homologyπ 1)) ≫ m = cIso.hom ≫ (cIso.inv ≫ s)
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
          exact hm)
  { hom := (FJ.homologyIsCokernel 0 1 (by simp)).desc cc
    inv := hcc.desc (Limits.CokernelCofork.ofπ (FJ.homologyπ 1) (FJ.toCycles_comp_homologyπ 0 1))
    hom_inv_id := by
      rw [← cancel_epi (FJ.homologyπ 1), ← Category.assoc]
      have hfac : FJ.homologyπ 1 ≫ (FJ.homologyIsCokernel 0 1 (by simp)).desc cc =
          cIso.hom ≫ F.map (J.homologyπ 1) :=
        Limits.IsColimit.fac (FJ.homologyIsCokernel 0 1 (by simp)) cc Limits.WalkingParallelPair.one
      rw [hfac]
      exact (Limits.IsColimit.fac hcc _ Limits.WalkingParallelPair.one).trans
        (Category.comp_id _).symm
    inv_hom_id := by
      have : Epi (F.map (J.homologyπ 1)) := hSF.epi_g
      rw [← cancel_epi (cIso.hom ≫ F.map (J.homologyπ 1)), ← Category.assoc]
      have hfac : (cIso.hom ≫ F.map (J.homologyπ 1)) ≫
          hcc.desc (Limits.CokernelCofork.ofπ (FJ.homologyπ 1) (FJ.toCycles_comp_homologyπ 0 1)) =
          FJ.homologyπ 1 :=
        Limits.IsColimit.fac hcc _ Limits.WalkingParallelPair.one
      rw [hfac]
      exact (Limits.IsColimit.fac (FJ.homologyIsCokernel 0 1 (by simp)) cc
        Limits.WalkingParallelPair.one).trans (Category.comp_id _).symm }

lemma fixedHomologyOneIso_π (J : CochainComplex (GL2Mod R) ℕ)
    (h0 : Injective (J.X 0)) (hd : Mono (J.d 0 1)) :
    (((fixedFunctor R (OGL2 R)).mapHomologicalComplex _).obj J).homologyπ 1 ≫
        (fixedHomologyOneIso R J h0 hd).hom =
      (fixedCyclesOneIso R J).hom ≫ (fixedFunctor R (OGL2 R)).map (J.homologyπ 1) := by
  dsimp [fixedHomologyOneIso]
  exact Limits.IsColimit.fac
    ((((fixedFunctor R (OGL2 R)).mapHomologicalComplex _).obj J).homologyIsCokernel 0 1 (by simp))
    _ Limits.WalkingParallelPair.one

lemma fixedHomologyOneIso_naturality {J₁ J₂ : CochainComplex (GL2Mod R) ℕ}
    (h1 : Injective (J₁.X 0)) (hd1 : Mono (J₁.d 0 1))
    (h2 : Injective (J₂.X 0)) (hd2 : Mono (J₂.d 0 1)) (ψ : J₁ ⟶ J₂) :
    HomologicalComplex.homologyMap
        (((fixedFunctor R (OGL2 R)).mapHomologicalComplex _).map ψ) 1 ≫
        (fixedHomologyOneIso R J₂ h2 hd2).hom =
      (fixedHomologyOneIso R J₁ h1 hd1).hom ≫
        (fixedFunctor R (OGL2 R)).map (HomologicalComplex.homologyMap ψ 1) := by
  let F := fixedFunctor R (OGL2 R)
  let FJ₁ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J₁
  let FJ₂ := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj J₂
  rw [← cancel_epi (FJ₁.homologyπ 1), HomologicalComplex.homologyπ_naturality_assoc]
  erw [fixedHomologyOneIso_π R J₂ h2 hd2]
  rw [← Category.assoc _ (fixedHomologyOneIso R J₁ h1 hd1).hom]
  erw [fixedHomologyOneIso_π R J₁ h1 hd1]
  rw [Category.assoc, ← F.map_comp, HomologicalComplex.homologyπ_naturality, F.map_comp]
  have hCyc : HomologicalComplex.cyclesMap ((F.mapHomologicalComplex _).map ψ) 1 ≫
        (fixedCyclesOneIso R J₂).hom =
      (fixedCyclesOneIso R J₁).hom ≫ F.map (HomologicalComplex.cyclesMap ψ 1) := by
    rw [← cancel_mono (F.map (J₂.iCycles 1)), Category.assoc, fixedCyclesOneIso_i R J₂,
      Category.assoc, ← F.map_comp, HomologicalComplex.cyclesMap_i ψ 1, F.map_comp,
      ← Category.assoc]
    erw [fixedCyclesOneIso_i R J₁,
      HomologicalComplex.cyclesMap_i ((F.mapHomologicalComplex _).map ψ) 1]
    rfl
  rw [← Category.assoc, hCyc, Category.assoc]

noncomputable def cohZeroIso (M : GL2Mod R) :
    (fixedFunctor R (OGL2 R)).obj M ≅
      (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) 0).obj M :=
  (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) M).symm

lemma cohZeroIso_naturality {M N : GL2Mod R} (f : M ⟶ N) :
    (fixedFunctor R (OGL2 R)).map f ≫ (cohZeroIso R N).hom =
      (cohZeroIso R M).hom ≫
        (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) 0).map f := by
  dsimp only [cohZeroIso, Iso.symm_hom]
  erw [Iso.comp_inv_eq, Category.assoc,
    TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rfl

end RationalGL2
