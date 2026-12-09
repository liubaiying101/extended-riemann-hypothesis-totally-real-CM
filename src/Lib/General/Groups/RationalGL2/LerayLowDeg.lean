module

public import Lib.General.Groups.RationalGL2.LerayShiftOne
import Lib.General.Groups.RationalGL2.BigCellCech
import Lib.General.Groups.RationalGL2.HochschildDerivedComparison
import Lib.General.Groups.RationalGL2.RightDerivedLES
import Mathlib.Tactic.HaveI

/-!
# Degree-1 Leray degeneration `H^{i+1}(B, M) ≅ Hⁱ(GL₂, R¹ Ind(M))`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

/-- **Degree-1 Leray degeneration (natural)**: for every `i : ℕ`, there is a natural isomorphism
`H^{i+1}(B, M) ≅ Hⁱ(GL₂, R¹ Ind_B^{GL₂}(M))` on all `B`-modules `M` with `Ind_B^{GL₂}(M) = 0`. -/
theorem leray_deg_one (i : ℕ) :
    ∃ e : ∀ (M : BMod R), Limits.IsZero ((indBToGL2 R).obj M) →
        (borelCohomology R M (i + 1) ≅ gl2Cohomology R ((rightDerivedInd R 1).obj M) i),
      ∀ {M N : BMod R} (hM : Limits.IsZero ((indBToGL2 R).obj M))
        (hN : Limits.IsZero ((indBToGL2 R).obj N)) (f : M ⟶ N),
        (borelCohomologyFunctor R (i + 1)).map f ≫ (e N hN).hom =
          (e M hM).hom ≫ (gl2CohomologyFunctor R i).map ((rightDerivedInd R 1).map f) := by
  obtain ⟨eG, _⟩ := exists_hochschildIsoRightDerived R (OGL2 R)
  obtain ⟨eB, _⟩ := exists_hochschildIsoRightDerived R (OB R)
  let F := fixedFunctor R (OGL2 R)
  let FB := fixedFunctor R (OB R)
  let Jof (M : BMod R) := ((indBToGL2 R).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (CategoryTheory.injectiveResolution M).cocomplex
  let hInj (M : BMod R) : ∀ n, Injective ((Jof M).X n) := fun n ↦
    indBToGL2_preserves_injectives R ((CategoryTheory.injectiveResolution M).cocomplex.X n)
  let hex (M : BMod R) : ∀ n, (Jof M).ExactAt (n + 2) := fun n ↦ by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact Limits.IsZero.of_iso (rightDerivedInd_isZero_of_gt_one R M (by omega))
      ((CategoryTheory.injectiveResolution M).isoRightDerivedObj (indBToGL2 R) (n + 2)).symm
  cases i with
  | zero =>
    let midIso (M : BMod R) (hM : Limits.IsZero ((indBToGL2 R).obj M)) :=
      fixedHomologyOneIso R (Jof M) (hInj M 0) (mono_d_zero_one_of_isZero R hM _) ≪≫
        cohZeroIso R ((Jof M).homology 1)
    let eFn (M : BMod R) (hM : Limits.IsZero ((indBToGL2 R).obj M)) :=
      let I := CategoryTheory.injectiveResolution M
      (eB 1).symm.app M ≪≫ I.isoRightDerivedObj FB 1 ≪≫
        HomologicalComplex.homologyMapIso (fixedIndComplexIso R I.cocomplex).symm 1 ≪≫
        midIso M hM ≪≫
        (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) 0).mapIso
          (I.isoRightDerivedObj (indBToGL2 R) 1).symm
    refine ⟨fun M hM ↦ eFn M hM, fun {M N} hM hN f ↦ ?_⟩
    let IM := CategoryTheory.injectiveResolution M
    let IN := CategoryTheory.injectiveResolution N
    let φ := InjectiveResolution.desc f IN IM
    let ψ := ((indBToGL2 R).mapHomologicalComplex (ComplexShape.up ℕ)).map φ
    have hB₁ : (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OB R) 1).map f ≫
          ((eB 1).symm.app N).hom =
        ((eB 1).symm.app M).hom ≫ (FB.rightDerived 1).map f := (eB 1).inv.naturality f
    have hB₂ : (FB.rightDerived 1).map f ≫ (IN.isoRightDerivedObj FB 1).hom =
        (IM.isoRightDerivedObj FB 1).hom ≫
          HomologicalComplex.homologyMap ((FB.mapHomologicalComplex _).map φ) 1 :=
      InjectiveResolution.isoRightDerivedObj_hom_naturality f IM IN φ
        (InjectiveResolution.desc_commutes_zero f IN IM) FB 1
    have hFix_nat : HomologicalComplex.homologyMap ((FB.mapHomologicalComplex _).map φ) 1 ≫
          (HomologicalComplex.homologyMapIso (fixedIndComplexIso R IN.cocomplex).symm 1).hom =
        (HomologicalComplex.homologyMapIso (fixedIndComplexIso R IM.cocomplex).symm 1).hom ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map ψ) 1 := by
      simp only [HomologicalComplex.homologyMapIso, Iso.symm_hom,
        ← HomologicalComplex.homologyMap_comp]
      congr 1
      rw [← cancel_mono (fixedIndComplexIso R IN.cocomplex).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.assoc, fixedIndComplexIso_naturality R φ, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    have hMid_nat : HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map ψ) 1 ≫
          (midIso N hN).hom =
        (midIso M hM).hom ≫
          (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) 0).map
            (HomologicalComplex.homologyMap ψ 1) := by
      dsimp only [midIso]
      rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
        fixedHomologyOneIso_naturality R (hInj M 0) (mono_d_zero_one_of_isZero R hM IM)
          (hInj N 0) (mono_d_zero_one_of_isZero R hN IN) ψ,
        Category.assoc, cohZeroIso_naturality, Category.assoc]
    have hInd_nat : (IM.isoRightDerivedObj (indBToGL2 R) 1).inv ≫ (rightDerivedInd R 1).map f =
        HomologicalComplex.homologyMap ψ 1 ≫ (IN.isoRightDerivedObj (indBToGL2 R) 1).inv :=
      InjectiveResolution.isoRightDerivedObj_inv_naturality f IM IN φ
        (InjectiveResolution.desc_commutes_zero f IN IM) (indBToGL2 R) 1
    have h_main : (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OB R) 1).map f ≫
          (eFn N hN).hom =
        (eFn M hM).hom ≫
          (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) 0).map
            ((indBToGL2 R).rightDerived 1 |>.map f) := by
      dsimp only [eFn, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      simp only [Category.assoc]
      rw [← Category.assoc _ ((eB 1).symm.app N).hom, hB₁, Category.assoc]
      congr 1
      rw [← Category.assoc _ (IN.isoRightDerivedObj FB 1).hom, hB₂, Category.assoc]
      congr 1
      rw [← Category.assoc _ (HomologicalComplex.homologyMapIso _ 1).hom, hFix_nat, Category.assoc]
      congr 1
      rw [← Category.assoc _ (midIso N hN).hom, hMid_nat, Category.assoc]
      congr 1
      rw [← (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) 0).map_comp,
        ← (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) 0).map_comp]
      congr 1
      exact hInd_nat.symm
    exact h_main
  | succ k =>
    let mIso (X : BMod R) :
        (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) (k + 1)).obj
            ((F.mapHomologicalComplex _).obj (shiftOne (Jof X))) ≅
          (shiftOne ((F.mapHomologicalComplex _).obj (Jof X))).homology (k + 1) :=
      HomologicalComplex.homologyMapIso (HomologicalComplex.Hom.isoOfComponents
        (fun n ↦ Iso.refl (F.obj ((Jof X).X (n + 1))))
        (fun n m h ↦ by obtain rfl : n + 1 = m := h; simp)) (k + 1)
    let midIso (M : BMod R) (hM : Limits.IsZero ((indBToGL2 R).obj M)) :=
      let hd : Mono ((Jof M).d 0 1) := mono_d_zero_one_of_isZero R hM _
      let JR := shiftOneRes (Jof M) (hInj M) (hex M)
      have hS := indShortExact R (Jof M) hd
      have hZ₁ : Limits.IsZero ((F.rightDerived (k + 1)).obj ((Jof M).X 0)) :=
        Functor.isZero_rightDerived_obj_injective_succ F k ((Jof M).X 0)
      have hZ₂ : Limits.IsZero ((F.rightDerived (k + 2)).obj ((Jof M).X 0)) :=
        Functor.isZero_rightDerived_obj_injective_succ F (k + 1) ((Jof M).X 0)
      haveI : IsIso ((F.rightDerived (k + 1)).map ((Jof M).homologyπ 1)) := by
        obtain ⟨_, hex2⟩ := rightDerived_shortExact_exact₂ F hS (k + 1)
        obtain ⟨δ, _, _, hex3, _⟩ := exists_rightDerived_connecting F hS (k + 1)
        have : Mono ((F.rightDerived (k + 1)).map ((Jof M).homologyπ 1)) :=
          hex2.mono_g (hZ₁.eq_of_src _ _)
        have : Epi ((F.rightDerived (k + 1)).map ((Jof M).homologyπ 1)) :=
          hex3.epi_f (hZ₂.eq_of_tgt _ _)
        exact isIso_of_mono_of_epi _
      (mIso M ≪≫ shiftOneHomologyIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (Jof M)) k).symm ≪≫
        (shiftOneResRightDerivedIso F (Jof M) (hInj M) (hex M) (k + 1)).symm ≪≫
        asIso ((F.rightDerived (k + 1)).map ((Jof M).homologyπ 1)) ≪≫
        (eG (k + 1)).app ((Jof M).homology 1)
    let eFn (M : BMod R) (hM : Limits.IsZero ((indBToGL2 R).obj M)) :=
      let I := CategoryTheory.injectiveResolution M
      (eB (k + 2)).symm.app M ≪≫ I.isoRightDerivedObj FB (k + 2) ≪≫
        HomologicalComplex.homologyMapIso (fixedIndComplexIso R I.cocomplex).symm (k + 2) ≪≫
        midIso M hM ≪≫
        (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) (k + 1)).mapIso
          (I.isoRightDerivedObj (indBToGL2 R) 1).symm
    refine ⟨fun M hM ↦ eFn M hM, fun {M N} hM hN f ↦ ?_⟩
    let IM := CategoryTheory.injectiveResolution M
    let IN := CategoryTheory.injectiveResolution N
    let φ := InjectiveResolution.desc f IN IM
    let ψ := ((indBToGL2 R).mapHomologicalComplex (ComplexShape.up ℕ)).map φ
    have hB₁ : (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OB R) (k + 2)).map f ≫
          ((eB (k + 2)).symm.app N).hom =
        ((eB (k + 2)).symm.app M).hom ≫ (FB.rightDerived (k + 2)).map f :=
      (eB (k + 2)).inv.naturality f
    have hB₂ : (FB.rightDerived (k + 2)).map f ≫ (IN.isoRightDerivedObj FB (k + 2)).hom =
        (IM.isoRightDerivedObj FB (k + 2)).hom ≫
          HomologicalComplex.homologyMap ((FB.mapHomologicalComplex _).map φ) (k + 2) :=
      InjectiveResolution.isoRightDerivedObj_hom_naturality f IM IN φ
        (InjectiveResolution.desc_commutes_zero f IN IM) FB (k + 2)
    have hFix_nat : HomologicalComplex.homologyMap ((FB.mapHomologicalComplex _).map φ) (k + 2) ≫
          (HomologicalComplex.homologyMapIso (fixedIndComplexIso R IN.cocomplex).symm (k + 2)).hom =
        (HomologicalComplex.homologyMapIso (fixedIndComplexIso R IM.cocomplex).symm (k + 2)).hom ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map ψ) (k + 2) := by
      simp only [HomologicalComplex.homologyMapIso, Iso.symm_hom,
        ← HomologicalComplex.homologyMap_comp]
      congr 1
      rw [← cancel_mono (fixedIndComplexIso R IN.cocomplex).hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.assoc, fixedIndComplexIso_naturality R φ, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    have hMid_nat : HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map ψ) (k + 2) ≫
          (midIso N hN).hom =
        (midIso M hM).hom ≫
          (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) (k + 1)).map
            (HomologicalComplex.homologyMap ψ 1) := by
      let JRM := shiftOneRes (Jof M) (hInj M) (hex M)
      let JRN := shiftOneRes (Jof N) (hInj N) (hex N)
      let cψ := HomologicalComplex.cyclesMap ψ 1
      have hS₁ : HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map ψ) (k + 2) ≫
          (shiftOneHomologyIso ((F.mapHomologicalComplex _).obj (Jof N)) k).inv =
          (shiftOneHomologyIso ((F.mapHomologicalComplex _).obj (Jof M)) k).inv ≫
            HomologicalComplex.homologyMap
              (shiftOneMap ((F.mapHomologicalComplex _).map ψ)) (k + 1) := by
        rw [Iso.comp_inv_eq, Category.assoc, shiftOneHomologyIso_naturality,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      have hS₂ : HomologicalComplex.homologyMap
            (shiftOneMap ((F.mapHomologicalComplex _).map ψ)) (k + 1) ≫ (mIso N).inv =
          (mIso M).inv ≫
            HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map (shiftOneMap ψ))
              (k + 1) := by
        rw [Iso.comp_inv_eq, Category.assoc, ← cancel_epi (mIso M).hom, Iso.hom_inv_id_assoc]
        simp only [mIso, HomologicalComplex.homologyMapIso, ← HomologicalComplex.homologyMap_comp]
        congr 1
      have hF_nat : (shiftOneResRightDerivedIso F (Jof M) (hInj M) (hex M) (k + 1)).inv ≫
            (F.rightDerived (k + 1)).map cψ =
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map (shiftOneMap ψ))
            (k + 1) ≫ (shiftOneResRightDerivedIso F (Jof N) (hInj N) (hex N) (k + 1)).inv :=
        InjectiveResolution.isoRightDerivedObj_inv_naturality cψ JRM JRN (shiftOneMap ψ)
          (by
            simp only [JRM, JRN, shiftOneRes, injectiveResolutionOfExact, shiftOneMap_f]
            erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero,
              CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
            exact (HomologicalComplex.cyclesMap_i ψ 1).symm)
          F (k + 1)
      dsimp only [midIso]
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, asIso_hom, Category.assoc]
      rw [← Category.assoc _ (shiftOneHomologyIso _ k).inv, hS₁, Category.assoc]
      congr 1
      rw [← Category.assoc _ (mIso N).inv, hS₂, Category.assoc]
      congr 1
      rw [← Category.assoc _ (shiftOneResRightDerivedIso F (Jof N) (hInj N) (hex N) (k + 1)).inv,
        ← hF_nat, Category.assoc]
      congr 1
      rw [← Category.assoc _ ((F.rightDerived (k + 1)).map ((Jof N).homologyπ 1)),
        ← (F.rightDerived (k + 1)).map_comp, ← HomologicalComplex.homologyπ_naturality,
        (F.rightDerived (k + 1)).map_comp, Category.assoc]
      congr 1
      exact (eG (k + 1)).hom.naturality (HomologicalComplex.homologyMap ψ 1)
    have hInd_nat : (IM.isoRightDerivedObj (indBToGL2 R) 1).inv ≫ (rightDerivedInd R 1).map f =
        HomologicalComplex.homologyMap ψ 1 ≫ (IN.isoRightDerivedObj (indBToGL2 R) 1).inv :=
      InjectiveResolution.isoRightDerivedObj_inv_naturality f IM IN φ
        (InjectiveResolution.desc_commutes_zero f IN IM) (indBToGL2 R) 1
    have h_main : (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OB R) (k + 2)).map f ≫
          (eFn N hN).hom =
        (eFn M hM).hom ≫
          (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) (k + 1)).map
            ((indBToGL2 R).rightDerived 1 |>.map f) := by
      dsimp only [eFn, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      simp only [Category.assoc]
      rw [← Category.assoc _ ((eB (k + 2)).symm.app N).hom, hB₁, Category.assoc]
      congr 1
      rw [← Category.assoc _ (IN.isoRightDerivedObj FB (k + 2)).hom, hB₂, Category.assoc]
      congr 1
      rw [← Category.assoc _ (HomologicalComplex.homologyMapIso _ (k + 2)).hom, hFix_nat,
        Category.assoc]
      congr 1
      rw [← Category.assoc _ (midIso N hN).hom, hMid_nat, Category.assoc]
      congr 1
      rw [← (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) (k + 1)).map_comp,
        ← (TauCeti.Comodule.Cohomology.cohomologyFunctor R (OGL2 R) (k + 1)).map_comp]
      congr 1
      exact hInd_nat.symm
    exact h_main


end RationalGL2
