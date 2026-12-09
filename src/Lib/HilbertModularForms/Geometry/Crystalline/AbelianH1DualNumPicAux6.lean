module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux4
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux5
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis

/-!
# Dual Number Deformation Picard Kernel Helpers (6/6)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite DualNumber TrivSqZeroExt
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section MainMap

def dualNumberPicKerToH1Fun (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsSeparated]
    (x : (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker) :
    Cohomology (SheafOfModules.unit X.ringCatSheaf) 1 :=
  let L := (LineBundleClass.mk_surjective x.1).choose
  have hL : LineBundleClass.mk L = x.1 := (LineBundleClass.mk_surjective x.1).choose_spec
  have hpull : LineBundleClass.pullback (dualNumberIncl K X) (LineBundleClass.mk L) = 1 := by
    have hx2 := x.2
    rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply] at hx2
    rwa [hL]
  have h1 : Nonempty ((𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj) := by
    obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp (by rwa [← LineBundleClass.pullback_mk])
    exact ⟨e.symm⟩
  let α := h1.some
  let F := (exists_normalizedFrame K X L hpull α).some
  (Scheme.Modules.homologyCechComplexLinearEquiv (coverU X) (hU_cech X) (hcoverU X)
    (SheafOfModules.unit X.ringCatSheaf) 1)
    (((cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)).homologyπ 1 (cech1Cocycle F))

lemma dualNumberPicKerToH1Fun_eq_of_frame {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSeparated]
    {x : (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker}
    {L : InvertibleSheaf (dualNumberDeformationScheme K X)} (hL : LineBundleClass.mk L = x.1)
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    (F : NormalizedFrame K X L α) :
    dualNumberPicKerToH1Fun K X x =
      (Scheme.Modules.homologyCechComplexLinearEquiv (coverU X) (hU_cech X) (hcoverU X)
        (SheafOfModules.unit X.ringCatSheaf) 1)
        (((cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)).homologyπ 1
          (cech1Cocycle F)) := by
  dsimp only [dualNumberPicKerToH1Fun]
  have hL0 : LineBundleClass.mk (LineBundleClass.mk_surjective x.1).choose = LineBundleClass.mk L :=
    (LineBundleClass.mk_surjective x.1).choose_spec.trans hL.symm
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hL0
  congr 1
  exact cech1Cocycle_cohomologous e _ F

lemma dualNumberPicKerToH1Fun_eq_one_of_eq_zero {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSeparated]
    {x : (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker}
    (hx : dualNumberPicKerToH1Fun K X x = 0) : x = 1 := by
  let Xε := dualNumberDeformationScheme K X
  let π := dualNumberDeformationProj K X
  let ι := dualNumberIncl K X
  let C := (cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective x.1
  have hpull : LineBundleClass.pullback ι (LineBundleClass.mk L) = 1 := by
    have hx2 := x.2
    rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply] at hx2
    rwa [hL]
  obtain ⟨eα⟩ := LineBundleClass.mk_eq_one_iff.mp (by rwa [← LineBundleClass.pullback_mk])
  let α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback ι).obj L.obj := eα.symm
  obtain ⟨F⟩ := exists_normalizedFrame K X L hpull α
  rw [dualNumberPicKerToH1Fun_eq_of_frame hL F] at hx
  have hπ0 : C.homologyπ 1 (cech1Cocycle F) = 0 :=
    (Scheme.Modules.homologyCechComplexLinearEquiv (coverU X) (hU_cech X) (hcoverU X)
      (SheafOfModules.unit X.ringCatSheaf) 1).injective (hx.trans (map_zero _).symm)
  obtain ⟨b, hb⟩ := (C.moduleCat_homologyπ_eq_zero_iff (m := 0) (by simp) (cech1Cocycle F)).mp hπ0
  have hd_eq : C.d 0 1 b = C.iCycles 1 (cech1Cocycle F) := by
    rw [← hb, HomologicalComplex.moduleCat_iCycles_toCycles_apply]
  let b0 (i : X.affineOpens) : Γ(X, i.1) :=
    X.presheaf.map (homOfLE (show i.1 ≤ ∏ᶜ fun _ : Fin 1 ↦ coverU X i from
      (Limits.Pi.lift fun _ : Fin 1 ↦ (𝟙 i.1 : i.1 ⟶ i.1)).le)).op
      (((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 0).hom ≫
        Limits.Pi.π _ (fun _ : Fin 1 ↦ i)) b)
  let liftUnit (i : X.affineOpens) : Γ(Xε, preU K X i.1)ˣ :=
    Units.map (dualNumberToSections K X i.1).toMonoidHom (dualNumberUnit (- b0 i))
  let s' (i : X.affineOpens) : Γ(L.obj, preU K X i.1) :=
    (liftUnit i : Γ(Xε, preU K X i.1)) • frameSection L.obj (F.triv i)
  have hs'_basis (i : X.affineOpens) (W : Xε.Opens) (j : W ⟶ preU K X i.1) :
      Function.Bijective fun r : Γ(Xε, W) ↦ r • L.obj.presheaf.map j.op (s' i) := by
    rw [show s' i = frameSection L.obj (unitSmulIso (preU K X i.1) (liftUnit i) ≪≫ F.triv i) from
      (frameSection_unitSmulIso L.obj (F.triv i) (liftUnit i)).symm]
    exact bijective_smul_frameSection L.obj _ j
  let coverXε : X.affineOpens → Xε.Opens := fun i ↦ preU K X i.1
  have hcoverXε : (⊤ : Xε.Opens) ≤ iSup coverXε := by
    change (⊤ : Xε.Opens) ≤ ⨆ i : X.affineOpens, π ⁻¹ᵁ coverU X i
    rw [← Scheme.Hom.preimage_iSup, hcoverU X, Scheme.Hom.preimage_top]
  have hcompat : TopCat.Presheaf.IsCompatible L.obj.presheaf coverXε s' := by
    intro i j
    let k : Fin 2 → X.affineOpens := ![i, j]
    have hk_eq : cechOpen X k = i.1 ⊓ j.1 := by
      dsimp only [cechOpen, k, coverU]
      exact le_antisymm
        (le_inf (Limits.Pi.π (fun m : Fin 2 ↦ (![i, j] m).1) 0).le
          (Limits.Pi.π (fun m : Fin 2 ↦ (![i, j] m).1) 1).le)
        (Limits.Pi.lift fun m : Fin 2 ↦ match m with
          | ⟨0, _⟩ => homOfLE inf_le_left
          | ⟨1, _⟩ => homOfLE inf_le_right).le
    have hpre_eq : coverXε i ⊓ coverXε j = preU K X (cechOpen X k) := by
      rw [hk_eq]; rfl
    let isoPre := eqToIso hpre_eq
    apply (ConcreteCategory.bijective_of_isIso (L.obj.presheaf.map isoPre.inv.op)).injective
    have hmap_iso (a : X.affineOpens) (h1 : coverXε i ⊓ coverXε j ≤ coverXε a)
        (pa : cechOpen X k ⟶ a.1) :
        L.obj.presheaf.map isoPre.inv.op (L.obj.presheaf.map (homOfLE h1).op (s' a)) =
          L.obj.presheaf.map (preMap K X pa).op (s' a) := by
      rw [← ConcreteCategory.comp_apply, ← L.obj.presheaf.map_comp, ← op_comp]
      rfl
    let p0 : cechOpen X k ⟶ i.1 := Limits.Pi.π (fun m ↦ coverU X (k m)) 0
    let p1 : cechOpen X k ⟶ j.1 := Limits.Pi.π (fun m ↦ coverU X (k m)) 1
    rw [show TopologicalSpace.Opens.infLELeft (coverXε i) (coverXε j) = homOfLE inf_le_left from rfl,
      show TopologicalSpace.Opens.infLERight (coverXε i) (coverXε j) = homOfLE inf_le_right from rfl,
      hmap_iso i inf_le_left p0, hmap_iso j inf_le_right p1]
    dsimp only [s']
    rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, ← cechTransitionUnit_spec F p0 p1,
      ← mul_smul]
    congr 1
    have hc_eq : cechCocycleEntry F k =
        X.presheaf.map p1.op (b0 j) - X.presheaf.map p0.op (b0 i) := by
      have hk := congrArg
        ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 1).hom ≫
          Limits.Pi.π _ k) hd_eq
      dsimp only [cech1Cocycle] at hk
      rw [HomologicalComplex.iCycles_moduleCatCyclesMk, pi_mkCech] at hk
      rw [← hk, ← ConcreteCategory.comp_apply,
        TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_cechXIso_hom_π
          (coverU X) (unitBasePresheaf K X) 0 k]
      simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply,
        ConcreteCategory.comp_apply]
      have hterm0 (m : Fin 2) :
          ((unitBasePresheaf K X).map
              (Limits.Pi.lift fun x ↦ Limits.Pi.π (fun j ↦ coverU X (k j)) (m.succAbove x)).op)
            ((Limits.Pi.π (fun a ↦ (unitBasePresheaf K X).obj (op (∏ᶜ fun j ↦ coverU X (a j))))
                (k ∘ m.succAbove))
              ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 0).hom b)) =
          X.presheaf.map (Limits.Pi.π (fun j ↦ coverU X (k j)) (m.succAbove 0)).op
            (b0 (k (m.succAbove 0))) := by
        dsimp only [b0]
        change ((unitBasePresheaf K X).map _).hom _ = _
        have heq_idx : (k ∘ m.succAbove) = fun _ : Fin 1 ↦ k (m.succAbove 0) :=
          funext fun z ↦ by fin_cases z; rfl
        have hpi_eq {a₁ a₂ : Fin 1 → X.affineOpens} (ha : a₁ = a₂)
            {p₁ : cechOpen X k ⟶ cechOpen X a₁} {p₂ : cechOpen X k ⟶ cechOpen X a₂} :
            X.presheaf.map p₁.op
                (((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 0).hom ≫
                  Limits.Pi.π _ a₁) b) =
              X.presheaf.map p₂.op
                (((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 0).hom ≫
                  Limits.Pi.π _ a₂) b) := by
          subst ha
          rw [Subsingleton.elim p₁ p₂]
        let q : cechOpen X k ⟶ cechOpen X (fun _ : Fin 1 ↦ k (m.succAbove 0)) :=
          Limits.Pi.π (fun j ↦ coverU X (k j)) (m.succAbove 0) ≫
            homOfLE (show coverU X (k (m.succAbove 0)) ≤
                ∏ᶜ fun _ : Fin 1 ↦ coverU X (k (m.succAbove 0)) from
              (Limits.Pi.lift fun _ : Fin 1 ↦ (𝟙 _ : _ ⟶ _)).le)
        have hrhs : X.presheaf.map (Limits.Pi.π (fun j ↦ coverU X (k j)) (m.succAbove 0)).op
            (X.presheaf.map (homOfLE (show coverU X (k (m.succAbove 0)) ≤
                ∏ᶜ fun _ : Fin 1 ↦ coverU X (k (m.succAbove 0)) from
              (Limits.Pi.lift fun _ : Fin 1 ↦ (𝟙 _ : _ ⟶ _)).le)).op
              (((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 0).hom ≫
                Limits.Pi.π _ (fun _ : Fin 1 ↦ k (m.succAbove 0))) b)) =
            X.presheaf.map q.op
              (((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 0).hom ≫
                Limits.Pi.π _ (fun _ : Fin 1 ↦ k (m.succAbove 0))) b) := by
          erw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp, ← op_comp]
        change X.presheaf.map
            (Limits.Pi.lift fun x ↦ Limits.Pi.π (fun j ↦ coverU X (k j)) (m.succAbove x)).op
            (((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 0).hom ≫
              Limits.Pi.π _ (k ∘ m.succAbove)) b) = _
        rw [hrhs]
        exact hpi_eq heq_idx
      rw [Fin.sum_univ_two]
      erw [hterm0 0, hterm0 1]
      simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.zero_succAbove,
        Fin.succ_zero_eq_one, Fin.one_succAbove_zero]
      rw [sub_eq_add_neg]
      congr 1
      · exact one_zsmul _
      · exact (neg_zsmul _ 1).trans (congrArg Neg.neg (one_zsmul _))
    have hdu0 : (Xε.presheaf.map (preMap K X p0).op).hom (liftUnit i : Γ(Xε, preU K X i.1)) =
        dualNumberToSections K X (cechOpen X k) (dualNumberUnit (- X.presheaf.map p0.op (b0 i))) := by
      refine (RingHom.congr_fun (dualNumberToSections_natural K X p0)
        (dualNumberUnit (- b0 i) : (Γ(X, i.1))[ε])).trans ?_
      dsimp only [RingHom.comp_apply]
      congr 1; ext <;> simp
    have hdu1 : (Xε.presheaf.map (preMap K X p1).op).hom (liftUnit j : Γ(Xε, preU K X j.1)) =
        dualNumberToSections K X (cechOpen X k) (dualNumberUnit (- X.presheaf.map p1.op (b0 j))) := by
      refine (RingHom.congr_fun (dualNumberToSections_natural K X p1)
        (dualNumberUnit (- b0 j) : (Γ(X, j.1))[ε])).trans ?_
      dsimp only [RingHom.comp_apply]
      congr 1; ext <;> simp
    have hduF : (cechTransitionUnit F p0 p1 : Γ(Xε, preU K X (cechOpen X k))) =
        dualNumberToSections K X (cechOpen X k) (dualNumberUnit (cechCocycleEntry F k)) :=
      (dualNumberToSections_dualNumberUnit_coord K X (isAffineOpen_cechOpen X k)
        (cechTransitionUnit F p0 p1) (appLE_incl_cechTransitionUnit F p0 p1)).symm
    change ((Xε.presheaf.map (preMap K X p0).op).hom (liftUnit i : Γ(Xε, preU K X i.1))) =
      ((Xε.presheaf.map (preMap K X p1).op).hom (liftUnit j : Γ(Xε, preU K X j.1))) *
        (cechTransitionUnit F p0 p1 : Γ(Xε, preU K X (cechOpen X k)))
    rw [hdu0, hdu1, hduF, ← map_mul, ← Units.val_mul, dualNumberUnit_mul, hc_eq]
    congr 2; rw [← add_sub_assoc, neg_add_cancel, zero_sub]
  obtain ⟨s_glob, hs_glob, -⟩ :=
    TopCat.Sheaf.existsUnique_gluing' (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat Xε)
      coverXε ⊤ (fun i ↦ (coverXε i).leTop) hcoverXε s' hcompat
  let σ : (𝟙_ Xε.Modules) ⟶ L.obj := L.obj.unitHomEquiv.symm (L.obj.sectionsEquivTop.symm s_glob)
  have hIsIso : IsIso σ := by
    refine Scheme.Modules.isIso_of_forall_exists_bijective_smul σ fun y ↦ ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcoverXε (Set.mem_univ y))
    refine ⟨coverXε i, hi, (1 : Γ(Xε, coverXε i)), fun W j ↦ ?_⟩
    have hσi : σ.app (coverXε i) (1 : Γ(Xε, coverXε i)) = s' i := by
      have h1 := TauCeti.SheafOfModules.unitHomEquiv_symm_val_app (L.obj.sectionsEquivTop.symm s_glob)
        (op (coverXε i)) (1 : Γ(Xε, coverXε i))
      rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val] at h1
      change (((SheafOfModules.unitHomEquiv L.obj).symm
        (L.obj.sectionsEquivTop.symm s_glob)).val.app (op (coverXε i))).hom
        (1 : Γ(Xε, coverXε i)) = s' i
      rw [h1]
      exact (one_smul (Γ(Xε, coverXε i)) _).trans (hs_glob i)
    rw [hσi]
    exact hs'_basis i W j
  exact Subtype.ext (hL.symm.trans (LineBundleClass.mk_eq_one_iff.mpr ⟨(asIso σ).symm⟩))

lemma dualNumberPicKerToH1Fun_scale {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSeparated] (c : K)
    (x : (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker) :
    letI : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      Scheme.Modules.cohomologyBaseModule K X (SheafOfModules.unit X.ringCatSheaf) 1
    dualNumberPicKerToH1Fun K X (dualNumberPicKerScale K X c x) =
      c • dualNumberPicKerToH1Fun K X x := by
  let _ : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    Scheme.Modules.cohomologyBaseModule K X (SheafOfModules.unit X.ringCatSheaf) 1
  let ι := dualNumberIncl K X
  let s := dualNumberDeformationScale K X c
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective x.1
  have hpull : LineBundleClass.pullback ι (LineBundleClass.mk L) = 1 := by
    have hx2 := x.2
    rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply] at hx2
    rwa [hL]
  obtain ⟨eα⟩ := LineBundleClass.mk_eq_one_iff.mp (by rwa [← LineBundleClass.pullback_mk])
  let α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback ι).obj L.obj := eα.symm
  obtain ⟨F⟩ := exists_normalizedFrame K X L hpull α
  let Ls : InvertibleSheaf (dualNumberDeformationScheme K X) := (InvertibleSheaf.pullback s).obj L
  have hLs : LineBundleClass.mk Ls = (dualNumberPicKerScale K X c x).1 := by
    change LineBundleClass.mk ((InvertibleSheaf.pullback s).obj L) =
      LineBundleClass.pullback s x.1
    rw [← LineBundleClass.pullback_mk, hL]
  have h_pre_le (W : X.Opens) : preU K X W ≤ s ⁻¹ᵁ preU K X W := by
    rw [← Scheme.Hom.comp_preimage, dualNumberDeformationScale_proj]
  let αs : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback ι).obj Ls.obj :=
    α ≪≫ ((Scheme.Modules.pullbackCongr (dualNumberIncl_comp_scale K X c).symm).app L.obj) ≪≫
      ((Scheme.Modules.pullbackComp ι s).app L.obj).symm
  let Fs : NormalizedFrame K X Ls αs :=
    { triv := fun i ↦ pullbackUnitIso s L.obj (h_pre_le i.1) (F.triv i)
      hnorm := fun i ↦ by
        have hp : s.pullbackSectionsLE L.obj (preU K X i.1) (preU K X i.1) (h_pre_le i.1)
            (frameSection L.obj (F.triv i)) =
            frameSection Ls.obj (pullbackUnitIso s L.obj (h_pre_le i.1) (F.triv i)) :=
          pullbackSectionsLE_frameSection s L.obj (h_pre_le i.1) (F.triv i)
        rw [← hp]
        have hcomp := Scheme.Hom.pullbackSectionsLE_comp s L.obj (preU K X i.1) ι
          (preU K X i.1) (h_pre_le i.1) (le_preimage_preU K X i.1) (frameSection L.obj (F.triv i))
        have hcongr := Scheme.Hom.pullbackSectionsLE_congr ι L.obj (preU K X i.1) i.1
          (le_preimage_preU K X i.1) (dualNumberIncl_comp_scale K X c).symm
          (frameSection L.obj (F.triv i))
        change ι.pullbackSectionsLE ((Scheme.Modules.pullback s).obj L.obj) (preU K X i.1) i.1
            (le_preimage_preU K X i.1)
            (s.pullbackSectionsLE L.obj (preU K X i.1) (preU K X i.1) (h_pre_le i.1)
              (frameSection L.obj (F.triv i))) = _
        rw [← hcomp, ← hcongr, F.hnorm i]
        simp only [αs, Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] }
  rw [dualNumberPicKerToH1Fun_eq_of_frame hLs Fs, dualNumberPicKerToH1Fun_eq_of_frame hL F,
    ← _root_.map_smul, ← _root_.map_smul]
  congr 2
  let C := (cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)
  refine (ModuleCat.mono_iff_injective (C.iCycles 1)).mp inferInstance (cech_ext K X fun k ↦ ?_)
  conv_lhs =>
    dsimp only [cech1Cocycle]
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, pi_mkCech]
  have hsm : ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 1).hom ≫
      Limits.Pi.π _ k) (C.iCycles 1 (c • cech1Cocycle F)) =
      ((X.baseRingToStructurePresheaf K).app (op (cechOpen X k))).hom c *
        cechCocycleEntry F k := by
    rw [_root_.map_smul, _root_.map_smul]
    conv_lhs =>
      arg 2; arg 2
      dsimp only [cech1Cocycle]
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, pi_mkCech]
    rfl
  rw [hsm]
  let W := cechOpen X k
  let p0 : W ⟶ (k 0).1 := Pi.π (fun j ↦ coverU X (k j)) 0
  let p1 : W ⟶ (k 1).1 := Pi.π (fun j ↦ coverU X (k j)) 1
  let u' : Γ(dualNumberDeformationScheme K X, preU K X W)ˣ :=
    Units.map (s.appLE (preU K X W) (preU K X W) (h_pre_le W)).hom.toMonoidHom
      (cechTransitionUnit F p0 p1)
  have hu' : u' = cechTransitionUnit Fs p0 p1 := by
    refine cechTransitionUnit_unique Fs p0 p1 u' ?_
    have hpull_map {a : X.affineOpens} (pa : W ⟶ a.1) :
        Ls.obj.presheaf.map (preMap K X pa).op (frameSection Ls.obj (Fs.triv a)) =
          s.pullbackSectionsLE L.obj (preU K X W) (preU K X W) (h_pre_le W)
            (L.obj.presheaf.map (preMap K X pa).op (frameSection L.obj (F.triv a))) := by
      have h1 := congrArg (Ls.obj.presheaf.map (preMap K X pa).op)
        (pullbackSectionsLE_frameSection s L.obj (h_pre_le a.1) (F.triv a))
      change Ls.obj.presheaf.map (preMap K X pa).op
          (s.pullbackSectionsLE L.obj (preU K X a.1) (preU K X a.1) (h_pre_le a.1)
            (frameSection L.obj (F.triv a))) = _ at h1
      change Ls.obj.presheaf.map (preMap K X pa).op
          (frameSection ((Scheme.Modules.pullback s).obj L.obj)
            (pullbackUnitIso s L.obj (h_pre_le a.1) (F.triv a))) = _
      rw [← h1]
      erw [Scheme.Hom.presheaf_map_pullbackSectionsLE]
      exact (Scheme.Hom.pullbackSectionsLE_map s L.obj (preU K X a.1) (preU K X W) _
        (preMap K X pa) (h_pre_le W) (frameSection L.obj (F.triv a))).symm
    rw [hpull_map p0, hpull_map p1]
    have hsp := congrArg (s.pullbackSectionsLE L.obj (preU K X W) (preU K X W) (h_pre_le W))
      (cechTransitionUnit_spec F p0 p1)
    rw [map_smulₛₗ] at hsp
    exact hsp
  have hc_entry : cechCocycleEntry Fs k =
      ((X.baseRingToStructurePresheaf K).app (op W)).hom c * cechCocycleEntry F k := by
    dsimp only [cechCocycleEntry]
    rw [← hu']
    exact dualNumberSectionCoord_scale K X c (isAffineOpen_cechOpen X k)
      (cechTransitionUnit F p0 p1) (appLE_incl_cechTransitionUnit F p0 p1) u' (h_pre_le W) rfl
  rw [hc_entry]


end MainMap

end Lib.HilbertModularForms.Geometry.Crystalline
