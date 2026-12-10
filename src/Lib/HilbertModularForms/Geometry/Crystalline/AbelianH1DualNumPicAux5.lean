module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux4
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Dual Number Deformation Picard Kernel Helpers (5/6)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite DualNumber TrivSqZeroExt
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section CechFrames

lemma cech1Cocycle_cohomologous {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSeparated]
    {L L' : InvertibleSheaf (dualNumberDeformationScheme K X)} (e : L.obj ≅ L'.obj)
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    {α' : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L'.obj}
    (F : NormalizedFrame K X L α) (F' : NormalizedFrame K X L' α') :
    ((cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)).homologyπ 1 (cech1Cocycle F) =
      ((cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)).homologyπ 1 (cech1Cocycle F') := by
  let ι := dualNumberIncl K X
  let π := dualNumberDeformationProj K X
  let C := (cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)
  let β : (𝟙_ X.Modules) ≅ (𝟙_ X.Modules) :=
    α' ≪≫ ((Scheme.Modules.pullback ι).mapIso e).symm ≪≫ α.symm
  let r0Val : Γ(X, ⊤) := β.hom.app ⊤ (unitOne X ⊤)
  let r0InvVal : Γ(X, ⊤) := β.inv.app ⊤ (unitOne X ⊤)
  have hr0_inv : r0Val * r0InvVal = 1 := by
    have hs := (β.hom.app_smul (U := ⊤) r0InvVal (unitOne X ⊤)).symm
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ ⊤) β.inv_hom_id) (unitOne X ⊤)
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h1
    have hsm : r0InvVal • (unitOne X ⊤) = r0InvVal := by erw [smul_eq_mul, mul_one]
    have hs' := congrArg (β.hom.app ⊤) hsm
    dsimp only [r0InvVal] at hs' ⊢
    rw [hs', h1] at hs
    erw [smul_eq_mul, mul_comm] at hs
    exact hs
  let r0 : Γ(X, ⊤)ˣ := ⟨r0Val, r0InvVal, hr0_inv, mul_comm r0Val r0InvVal ▸ hr0_inv⟩
  let Rinv : Γ(dualNumberDeformationScheme K X, ⊤)ˣ :=
    Units.map (π.appLE ⊤ ⊤ (by simp)).hom.toMonoidHom r0⁻¹
  have hRinv_incl : (ι.appLE ⊤ ⊤ (by simp)).hom
      (Rinv : Γ(dualNumberDeformationScheme K X, ⊤)) = ((r0⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) := by
    change (ι.appLE ⊤ ⊤ (by simp)).hom ((π.appLE ⊤ ⊤ (by simp)).hom ((r0⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) =
      ((r0⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp,
      Scheme.Hom.appLE_comp_appLE ι π ⊤ ⊤ ⊤ (by simp) (by simp),
      Scheme.Hom.appLE_eq_id_of_eq_id (dualNumberIncl_comp_proj K X)]
    rfl
  have hv_ex : ∀ a : X.affineOpens,
      ∃! v : Γ(dualNumberDeformationScheme K X, preU K X a.1)ˣ,
        (v : Γ(dualNumberDeformationScheme K X, preU K X a.1)) • frameSection L.obj (F.triv a) =
          e.inv.app (preU K X a.1) (frameSection L'.obj (F'.triv a)) := by
    intro a
    let u' : SheafOfModules.unit (preU K X a.1).toScheme.ringCatSheaf ≅
        L.obj.restrict (preU K X a.1).ι :=
      F'.triv a ≪≫ (Scheme.Modules.restrictFunctor (preU K X a.1).ι).mapIso e.symm
    have hfs : frameSection L.obj u' =
        e.inv.app (preU K X a.1) (frameSection L'.obj (F'.triv a)) := by
      have : IsIso (homOfLE ((preU K X a.1).ι_image_le ⊤)) :=
        isIso_homOfLE_of_eq (by simp : (preU K X a.1).ι ''ᵁ ⊤ = preU K X a.1)
      apply (ConcreteCategory.bijective_of_isIso
        (L.obj.presheaf.map (homOfLE ((preU K X a.1).ι_image_le ⊤)).op)).injective
      apply (ConcreteCategory.bijective_of_isIso
        (L.obj.restrictAppIso (preU K X a.1).ι ⊤).inv).injective
      rw [restrictAppIso_inv_frameSection]
      have hnat := (e.inv.mapPresheaf.naturality_apply
        (homOfLE ((preU K X a.1).ι_image_le ⊤)).op (frameSection L'.obj (F'.triv a))).symm
      change L.obj.presheaf.map (homOfLE ((preU K X a.1).ι_image_le ⊤)).op (e.inv.app (preU K X a.1) _) =
        e.inv.app ((preU K X a.1).ι ''ᵁ ⊤)
          (L'.obj.presheaf.map (homOfLE ((preU K X a.1).ι_image_le ⊤)).op _) at hnat
      rw [hnat]
      have he1 : (L.obj.restrictAppIso (preU K X a.1).ι ⊤).inv
            (e.inv.app ((preU K X a.1).ι ''ᵁ ⊤)
              (L'.obj.presheaf.map (homOfLE ((preU K X a.1).ι_image_le ⊤)).op
                (frameSection L'.obj (F'.triv a)))) =
          ((Scheme.Modules.restrictFunctor (preU K X a.1).ι).map e.inv).app ⊤
            ((L'.obj.restrictAppIso (preU K X a.1).ι ⊤).inv
              (L'.obj.presheaf.map (homOfLE ((preU K X a.1).ι_image_le ⊤)).op
                (frameSection L'.obj (F'.triv a)))) := rfl
      rw [he1, restrictAppIso_inv_frameSection]
      have h1 : (F'.triv a ≪≫ (Scheme.Modules.restrictFunctor (preU K X a.1).ι).mapIso e.symm).hom.val.app
            (op ⊤) (1 : Γ((preU K X a.1).toScheme, ⊤)) =
          ((Scheme.Modules.restrictFunctor (preU K X a.1).ι).map e.inv).app ⊤
            ((F'.triv a).hom.val.app (op ⊤) (1 : Γ((preU K X a.1).toScheme, ⊤))) := rfl
      exact h1.symm
    have hbij : Function.Bijective fun r : Γ(dualNumberDeformationScheme K X, preU K X a.1) ↦
        r • (e.inv.app (preU K X a.1) (frameSection L'.obj (F'.triv a))) := by
      rw [← hfs]
      simpa using bijective_smul_frameSection L.obj u' (𝟙 (preU K X a.1))
    have hu := existsUnique_unit_smul_frameSection L.obj (F.triv a) (𝟙 (preU K X a.1))
      (e.inv.app (preU K X a.1) (frameSection L'.obj (F'.triv a))) hbij
    simpa [op_id, L.obj.presheaf.map_id, ConcreteCategory.id_apply] using hu
  let v (a : X.affineOpens) : Γ(dualNumberDeformationScheme K X, preU K X a.1)ˣ := (hv_ex a).choose
  have hv_spec (a : X.affineOpens) :
      (v a : Γ(dualNumberDeformationScheme K X, preU K X a.1)) • frameSection L.obj (F.triv a) =
        e.inv.app (preU K X a.1) (frameSection L'.obj (F'.triv a)) :=
    (hv_ex a).choose_spec.1
  let w (a : X.affineOpens) : Γ(dualNumberDeformationScheme K X, preU K X a.1)ˣ :=
    Units.map ((dualNumberDeformationScheme K X).presheaf.map
      (preU K X a.1).leTop.op).hom.toMonoidHom Rinv * v a
  have hw_incl (a : X.affineOpens) :
      (ι.appLE (preU K X a.1) a.1 (le_preimage_preU K X a.1)).hom
        (w a : Γ(dualNumberDeformationScheme K X, preU K X a.1)) = 1 := by
    have hp := congrArg (ι.pullbackSectionsLE L.obj (preU K X a.1) a.1 (le_preimage_preU K X a.1))
      (hv_spec a)
    rw [map_smulₛₗ, F.hnorm a, ← Scheme.Hom.pullbackSectionsLE_naturality, F'.hnorm a] at hp
    have hβ_eq : ((Scheme.Modules.pullback ι).map e.inv).app a.1 (α'.hom.app a.1 (unitOne X a.1)) =
        (X.presheaf.map a.1.leTop.op r0Val) • α.hom.app a.1 (unitOne X a.1) := by
      have hβa : ((Scheme.Modules.pullback ι).map e.inv).app a.1 (α'.hom.app a.1 (unitOne X a.1)) =
          α.hom.app a.1 (β.hom.app a.1 (unitOne X a.1)) := by
        dsimp only [β]
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv,
          Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        have h_id := ConcreteCategory.congr_hom
          (congrArg (fun φ ↦ Scheme.Modules.Hom.app φ a.1) α.inv_hom_id)
          (((α'.hom ≫ (Scheme.Modules.pullback ι).map e.inv).app a.1) (unitOne X a.1))
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h_id
        exact h_id.symm
      have hnat_β := (β.hom.mapPresheaf.naturality_apply a.1.leTop.op (unitOne X ⊤)).symm
      change (𝟙_ X.Modules).presheaf.map a.1.leTop.op r0Val =
          β.hom.app a.1 (X.presheaf.map a.1.leTop.op (1 : Γ(X, ⊤))) at hnat_β
      rw [map_one] at hnat_β
      rw [hβa, ← hnat_β]
      have hs := α.hom.app_smul (U := a.1) (X.presheaf.map a.1.leTop.op r0Val) (unitOne X a.1)
      have h1 : (X.presheaf.map a.1.leTop.op r0Val) • (unitOne X a.1) =
          (𝟙_ X.Modules).presheaf.map a.1.leTop.op r0Val := by erw [smul_eq_mul, mul_one]; rfl
      rwa [h1] at hs
    have hv_incl : (ι.appLE (preU K X a.1) a.1 (le_preimage_preU K X a.1)).hom
        (v a : Γ(dualNumberDeformationScheme K X, preU K X a.1)) =
        X.presheaf.map a.1.leTop.op r0Val :=
      (bijective_smul_iso_one α a.1).1 (hp.trans hβ_eq)
    have hR_incl : (ι.appLE (preU K X a.1) a.1 (le_preimage_preU K X a.1)).hom
        (((dualNumberDeformationScheme K X).presheaf.map (preU K X a.1).leTop.op).hom
          (Rinv : Γ(dualNumberDeformationScheme K X, ⊤))) =
        X.presheaf.map a.1.leTop.op ((r0⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) := by
      have hc' : (dualNumberDeformationScheme K X).presheaf.map (preU K X a.1).leTop.op ≫
            ι.appLE (preU K X a.1) a.1 (le_preimage_preU K X a.1) =
          ι.appLE ⊤ ⊤ (by simp) ≫ X.presheaf.map a.1.leTop.op :=
        (Scheme.Hom.map_appLE ι (le_preimage_preU K X a.1) (preU K X a.1).leTop.op).trans
          (Scheme.Hom.appLE_map ι (by simp : (⊤ : X.Opens) ≤ ι ⁻¹ᵁ ⊤) a.1.leTop.op).symm
      have hc'' := ConcreteCategory.congr_hom hc' (Rinv : Γ(dualNumberDeformationScheme K X, ⊤))
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hc''
      rw [hc'', hRinv_incl]
    change (ι.appLE (preU K X a.1) a.1 (le_preimage_preU K X a.1)).hom
        (((dualNumberDeformationScheme K X).presheaf.map (preU K X a.1).leTop.op).hom
          (Rinv : Γ(dualNumberDeformationScheme K X, ⊤)) *
          (v a : Γ(dualNumberDeformationScheme K X, preU K X a.1))) = 1
    rw [map_mul, hR_incl, hv_incl, ← map_mul]
    have hmul : ((r0⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) * r0Val = 1 := Units.inv_mul r0
    rw [hmul, map_one]
  let d (a : X.affineOpens) : Γ(X, a.1) := dualNumberSectionCoord K X a.2 (w a)
  let b : C.X 0 := mkCech K X fun a ↦
    X.presheaf.map (Limits.Pi.π (fun j ↦ coverU X (a j)) 0).op (d (a 0))
  refine (HomologicalComplex.moduleCat_homologyπ_eq_of_iCycles_sub_eq_d (K := C)
    (m := 0) b ?_).symm
  refine cech_ext K X fun k ↦ ?_
  dsimp only [cech1Cocycle]
  rw [map_sub, HomologicalComplex.iCycles_moduleCatCyclesMk,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  have hpi_sub : ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 1).hom ≫
        Limits.Pi.π _ k) (mkCech K X (cechCocycleEntry F') - mkCech K X (cechCocycleEntry F)) =
      cechCocycleEntry F' k - cechCocycleEntry F k := by
    rw [map_sub, pi_mkCech, pi_mkCech]; rfl
  -- Wait: `map_sub` on `((cechXIso ... 1).hom ≫ Pi.π _ k) (x - y)` uses `_root_.map_sub`.
  have hd : ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 1).hom ≫
        Limits.Pi.π _ k) (C.d 0 1 b) =
      X.presheaf.map (Limits.Pi.π (fun j ↦ coverU X (k j)) 1).op (d (k 1)) -
        X.presheaf.map (Limits.Pi.π (fun j ↦ coverU X (k j)) 0).op (d (k 0)) := by
    rw [← ConcreteCategory.comp_apply,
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
          (d (k (m.succAbove 0))) := by
      have hp := pi_mkCech K X (fun a : Fin 1 → X.affineOpens ↦
        X.presheaf.map (Limits.Pi.π (fun j ↦ coverU X (a j)) 0).op (d (a 0))) (k ∘ m.succAbove)
      rw [ConcreteCategory.comp_apply] at hp
      change ((unitBasePresheaf K X).map _).hom _ = _
      rw [hp]
      change X.presheaf.map _ (X.presheaf.map _ (d (k (m.succAbove 0)))) = _
      rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp, ← op_comp]
      congr 2
    rw [Fin.sum_univ_two]
    erw [hterm0 0, hterm0 1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.zero_succAbove, Fin.succ_zero_eq_one,
      Fin.one_succAbove_zero]
    rw [sub_eq_add_neg]
    congr 1
    · exact one_zsmul _
    · exact (neg_zsmul _ 1).trans (congrArg Neg.neg (one_zsmul _))
  rw [hd]
  let p0 : cechOpen X k ⟶ (k 0).1 := Limits.Pi.π (fun j ↦ coverU X (k j)) 0
  let p1 : cechOpen X k ⟶ (k 1).1 := Limits.Pi.π (fun j ↦ coverU X (k j)) 1
  let w0 := Units.map ((dualNumberDeformationScheme K X).presheaf.map (preMap K X p0).op).hom.toMonoidHom
    (w (k 0))
  let w1 := Units.map ((dualNumberDeformationScheme K X).presheaf.map (preMap K X p1).op).hom.toMonoidHom
    (w (k 1))
  let uF := cechTransitionUnit F p0 p1
  let uF' := cechTransitionUnit F' p0 p1
  have hw0_coord : X.presheaf.map p0.op (d (k 0)) =
      dualNumberSectionCoord K X (isAffineOpen_cechOpen X k) w0 :=
    (dualNumberSectionCoord_restrict K X (k 0).2 (isAffineOpen_cechOpen X k) p0 (w (k 0))
      (hw_incl (k 0)) w0 rfl).symm
  have hw1_coord : X.presheaf.map p1.op (d (k 1)) =
      dualNumberSectionCoord K X (isAffineOpen_cechOpen X k) w1 :=
    (dualNumberSectionCoord_restrict K X (k 1).2 (isAffineOpen_cechOpen X k) p1 (w (k 1))
      (hw_incl (k 1)) w1 rfl).symm
  have hw1_incl : (ι.appLE (preU K X (cechOpen X k)) (cechOpen X k)
      (le_preimage_preU K X (cechOpen X k))).hom
      (w1 : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) = 1 := by
    have hc := (Scheme.Hom.map_appLE ι (le_preimage_preU K X (cechOpen X k)) (preMap K X p1).op).trans
      (Scheme.Hom.appLE_map ι (le_preimage_preU K X (k 1).1) p1.op).symm
    have hce := ConcreteCategory.congr_hom hc
      (w (k 1) : Γ(dualNumberDeformationScheme K X, preU K X (k 1).1))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hce
    change (ι.appLE (preU K X (cechOpen X k)) (cechOpen X k) _).hom
        (w1 : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) =
      (X.presheaf.map p1.op).hom ((ι.appLE (preU K X (k 1).1) (k 1).1 _).hom
        (w (k 1) : Γ(dualNumberDeformationScheme K X, preU K X (k 1).1))) at hce
    rw [hce, hw_incl (k 1), map_one]
  have hw0_incl : (ι.appLE (preU K X (cechOpen X k)) (cechOpen X k)
      (le_preimage_preU K X (cechOpen X k))).hom
      (w0 : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) = 1 := by
    have hc := (Scheme.Hom.map_appLE ι (le_preimage_preU K X (cechOpen X k)) (preMap K X p0).op).trans
      (Scheme.Hom.appLE_map ι (le_preimage_preU K X (k 0).1) p0.op).symm
    have hce := ConcreteCategory.congr_hom hc
      (w (k 0) : Γ(dualNumberDeformationScheme K X, preU K X (k 0).1))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hce
    change (ι.appLE (preU K X (cechOpen X k)) (cechOpen X k) _).hom
        (w0 : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) =
      (X.presheaf.map p0.op).hom ((ι.appLE (preU K X (k 0).1) (k 0).1 _).hom
        (w (k 0) : Γ(dualNumberDeformationScheme K X, preU K X (k 0).1))) at hce
    rw [hce, hw_incl (k 0), map_one]
  have hrel : w1 * uF = w0 * uF' := by
    apply Units.ext
    apply (bijective_smul_frameSection L.obj (F.triv (k 0)) (preMap K X p0)).1
    dsimp only
    let Rw := ((dualNumberDeformationScheme K X).presheaf.map
      (preU K X (cechOpen X k)).leTop.op).hom
      (Rinv : Γ(dualNumberDeformationScheme K X, ⊤))
    have hcomp_R (a : X.affineOpens) (pa : cechOpen X k ⟶ a.1) :
        (dualNumberDeformationScheme K X).presheaf.map (preMap K X pa).op
          ((dualNumberDeformationScheme K X).presheaf.map (preU K X a.1).leTop.op
            (Rinv : Γ(dualNumberDeformationScheme K X, ⊤))) = Rw := by
      rw [← ConcreteCategory.comp_apply, ← (dualNumberDeformationScheme K X).presheaf.map_comp]
      rfl
    have hnat_e (a : X.affineOpens) (pa : cechOpen X k ⟶ a.1) :
        L.obj.presheaf.map (preMap K X pa).op
          (e.inv.app (preU K X a.1) (frameSection L'.obj (F'.triv a))) =
        e.inv.app (preU K X (cechOpen X k))
          (L'.obj.presheaf.map (preMap K X pa).op (frameSection L'.obj (F'.triv a))) := by
      have hn := e.inv.mapPresheaf.naturality_apply (preMap K X pa).op
        (frameSection L'.obj (F'.triv a))
      exact hn.symm
    have h_lhs : (w1 * uF : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) •
          L.obj.presheaf.map (preMap K X p0).op (frameSection L.obj (F.triv (k 0))) =
        Rw • e.inv.app (preU K X (cechOpen X k))
          (L'.obj.presheaf.map (preMap K X p1).op (frameSection L'.obj (F'.triv (k 1)))) := by
      rw [mul_smul, cechTransitionUnit_spec F p0 p1]
      have hv1 := congrArg (L.obj.presheaf.map (preMap K X p1).op) (hv_spec (k 1))
      rw [Scheme.Modules.map_smul, hnat_e (k 1) p1] at hv1
      have hw1_eq : (w1 : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) =
          Rw * (dualNumberDeformationScheme K X).presheaf.map (preMap K X p1).op
            (v (k 1) : Γ(dualNumberDeformationScheme K X, preU K X (k 1).1)) := by
        dsimp only [w1, w]
        rw [Units.coe_map]
        erw [Units.val_mul, map_mul, Units.coe_map, hcomp_R (k 1) p1]
        rfl
      rw [hw1_eq, mul_smul, hv1]
    have h_rhs : (w0 * uF' : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) •
          L.obj.presheaf.map (preMap K X p0).op (frameSection L.obj (F.triv (k 0))) =
        Rw • e.inv.app (preU K X (cechOpen X k))
          (L'.obj.presheaf.map (preMap K X p1).op (frameSection L'.obj (F'.triv (k 1)))) := by
      have hv0 := congrArg (L.obj.presheaf.map (preMap K X p0).op) (hv_spec (k 0))
      rw [Scheme.Modules.map_smul, hnat_e (k 0) p0] at hv0
      have hw0_eq : (w0 : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) =
          Rw * (dualNumberDeformationScheme K X).presheaf.map (preMap K X p0).op
            (v (k 0) : Γ(dualNumberDeformationScheme K X, preU K X (k 0).1)) := by
        dsimp only [w0, w]
        rw [Units.coe_map]
        erw [Units.val_mul, map_mul, Units.coe_map, hcomp_R (k 0) p0]
        rfl
      rw [hw0_eq, mul_assoc, mul_smul,
        mul_comm ((dualNumberDeformationScheme K X).presheaf.map (preMap K X p0).op
          (v (k 0) : Γ(dualNumberDeformationScheme K X, preU K X (k 0).1)))
          (uF' : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))),
        mul_smul, hv0, ← e.inv.app_smul, cechTransitionUnit_spec F' p0 p1]
    exact h_lhs.trans h_rhs.symm
  have hcoord_eq := congrArg (dualNumberSectionCoord K X (isAffineOpen_cechOpen X k)) hrel
  rw [dualNumberSectionCoord_mul K X (isAffineOpen_cechOpen X k) w1 uF hw1_incl
      (appLE_incl_cechTransitionUnit F p0 p1),
    dualNumberSectionCoord_mul K X (isAffineOpen_cechOpen X k) w0 uF' hw0_incl
      (appLE_incl_cechTransitionUnit F' p0 p1)] at hcoord_eq
  rw [hw0_coord, hw1_coord]
  have hdiff : cechCocycleEntry F' k - cechCocycleEntry F k =
      dualNumberSectionCoord K X (isAffineOpen_cechOpen X k) w1 -
        dualNumberSectionCoord K X (isAffineOpen_cechOpen X k) w0 := by
    change dualNumberSectionCoord K X (isAffineOpen_cechOpen X k) uF' -
      dualNumberSectionCoord K X (isAffineOpen_cechOpen X k) uF = _
    linear_combination -hcoord_eq
  rw [← hdiff, ← map_sub]
  exact hpi_sub

end CechFrames

end Lib.HilbertModularForms.Geometry.Crystalline
