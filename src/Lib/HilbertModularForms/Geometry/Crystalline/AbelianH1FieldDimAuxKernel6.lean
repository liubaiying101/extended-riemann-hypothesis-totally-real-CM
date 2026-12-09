module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw2
import Mathlib.Tactic.Lemma

/-!
# Global-Section and Rigidification Transfer Helpers for Affine Charts

Provides small standalone helpers used by `AbelianH1FieldDimAuxKernel7`:
- `isPullback_fst_tensor_over'`: pullback square for `(T ⊗ G).left` over `T.hom` and `G.hom`.
- `isUnit_of_bijective_appTop`: transfers unitness along a bijective zero-section restriction.
- `nv_top_of_equiv` and `pullback_globalSections_trivial_of_sections`: triviality on a base
  change `Y` of `X_V` from sections of `M_Y` and `M_Y.dual` normalizing to `1` at `zY`.
- `exists_eval_one_of_trivial`: extracts a functional evaluating to `1` at `qbar` from triviality.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma isPullback_fst_tensor_over' {S : Scheme.{u}} (T G : Over S) :
    IsPullback (fst T G).left (snd T G).left T.hom G.hom :=
  ⟨⟨by rw [Over.w (fst T G), Over.w (snd T G)]⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s ↦
      let f : Over.mk (s.fst ≫ T.hom) ⟶ T := Over.homMk s.fst rfl
      let g : Over.mk (s.fst ≫ T.hom) ⟶ G :=
        Over.homMk s.snd (by rw [← s.condition]; simp)
      (lift f g).left)
      (fun s ↦ by dsimp only; rw [← Over.comp_left, lift_fst]; rfl)
      (fun s ↦ by dsimp only; rw [← Over.comp_left, lift_snd]; rfl)
      (fun s m hm₁ hm₂ ↦ by
        let f : Over.mk (s.fst ≫ T.hom) ⟶ T := Over.homMk s.fst rfl
        let g : Over.mk (s.fst ≫ T.hom) ⟶ G :=
          Over.homMk s.snd (by rw [← s.condition]; simp)
        let mO : Over.mk (s.fst ≫ T.hom) ⟶ T ⊗ G := Over.homMk m (by rw [← hm₁]; simp)
        have hmO : mO = lift f g := by
          apply CartesianMonoidalCategory.hom_ext
          · apply Over.OverMorphism.ext
            change m ≫ (fst T G).left = (lift f g).left ≫ (fst T G).left
            rw [← Over.comp_left, lift_fst]; exact hm₁
          · apply Over.OverMorphism.ext
            change m ≫ (snd T G).left = (lift f g).left ≫ (snd T G).left
            rw [← Over.comp_left, lift_snd]; exact hm₂
        exact congrArg CommaMorphism.left hmO)⟩⟩

lemma isUnit_of_bijective_appTop {S' : Type u} [CommRing S'] {Y : Scheme.{u}}
    (zY : Spec (.of S') ⟶ Y) (hbij : Function.Bijective (zY.pullbackSections (𝟙_ Y.Modules) ⊤))
    (u : Γ(𝟙_ Y.Modules, ⊤))
    (hz : (𝟙_ (Spec (.of S')).Modules).nonvanishingLocus
      ((pullbackObjUnitIso zY).hom.app ⊤ (zY.pullbackSections (𝟙_ Y.Modules) ⊤ u)) = ⊤) :
    (𝟙_ Y.Modules).nonvanishingLocus u = ⊤ := by
  have hz_eq : ((pullbackObjUnitIso zY).hom.app ⊤).hom
      (zY.pullbackSections (𝟙_ Y.Modules) ⊤ u) = zY.appTop u := by
    have hε := zY.pullbackObjUnitIso_hom_app_pullbackSections_ε ⊤ (u : Γ(Y, ⊤))
    simp only [Scheme.Modules.sectionsFunctor_ε] at hε
    exact hε
  have hz_u : (𝟙_ (Spec (.of S')).Modules).nonvanishingLocus (zY.appTop u) = ⊤ := by
    rwa [hz_eq] at hz
  let oneSpec' : Γ(Spec (.of S'), ⊤) := 1
  let oneSpec : Γ(𝟙_ (Spec (.of S')).Modules, ⊤) := oneSpec'
  obtain ⟨v_z, hv_z⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hz_u.ge oneSpec
  have hv_z' : v_z * zY.appTop u = oneSpec' := by
    change v_z • zY.appTop u = oneSpec
    exact hv_z
  have hzu : IsUnit (zY.appTop u) := IsUnit.of_mul_eq_one v_z (by rw [mul_comm]; exact hv_z')
  have hbij_app : Function.Bijective zY.appTop.hom := by
    have heq_fn : (zY.appTop.hom : Γ(Y, ⊤) → Γ(Spec (.of S'), ⊤)) =
        fun x ↦ ((pullbackObjUnitIso zY).hom.app ⊤).hom
          (zY.pullbackSections (𝟙_ Y.Modules) ⊤ x) := by
      ext x
      have hε := zY.pullbackObjUnitIso_hom_app_pullbackSections_ε ⊤ (x : Γ(Y, ⊤))
      simp only [Scheme.Modules.sectionsFunctor_ε] at hε
      exact hε.symm
    rw [heq_fn]
    have h_iso_bij : Function.Bijective ((pullbackObjUnitIso zY).hom.app ⊤).hom :=
      ConcreteCategory.bijective_of_isIso ((pullbackObjUnitIso zY).hom.app ⊤)
    exact h_iso_bij.comp hbij
  let eApp : Γ(Y, ⊤) ≃+* Γ(Spec (.of S'), ⊤) := RingEquiv.ofBijective zY.appTop.hom hbij_app
  let uR : Γ(Y, ⊤) := u
  have hu_unit : IsUnit uR := by
    have h1 : IsUnit (eApp.symm (zY.appTop uR)) := hzu.map eApp.symm
    have h2 : eApp.symm (eApp uR) = uR := eApp.symm_apply_apply uR
    change IsUnit (eApp.symm (eApp uR)) at h1
    rwa [h2] at h1
  exact (Scheme.Modules.nonvanishingLocus_unit uR).trans (Y.basicOpen_of_isUnit hu_unit)

lemma nv_top_of_equiv {S' : Type u} [CommRing S'] (N_z : (Spec (.of S')).Modules)
    [SheafOfModules.isInvertible (Spec (.of S')) N_z] (iso_N : N_z ≅ 𝟙_ (Spec (.of S')).Modules)
    (eN : let _ := globalSectionsBaseModule S' (Spec (.of S')) N_z; Γ(N_z, ⊤) ≃ₗ[S'] S')
    (σ : Γ(N_z, ⊤)) (hσ : eN σ = 1) : N_z.nonvanishingLocus σ = ⊤ := by
  let _ := globalSectionsBaseModule S' (Spec (.of S')) N_z
  let _ := globalSectionsBaseModule S' (Spec (.of S')) (𝟙_ (Spec (.of S')).Modules)
  have hsurj : ∀ y : Γ(𝟙_ (Spec (.of S')).Modules, ⊤),
      ∃ r : Γ(Spec (.of S'), ⊤), r • (iso_N.hom.app ⊤).hom σ = y := by
    intro y
    let y₀ : Γ(N_z, ⊤) := (iso_N.inv.app ⊤).hom y
    let c : S' := eN y₀
    let r : Γ(Spec (.of S'), ⊤) := baseRingToGlobalSections S' (Spec (.of S')) c
    have hcσ : c • σ = y₀ := eN.injective (by rw [eN.map_smul, hσ, smul_eq_mul, _root_.mul_one])
    refine ⟨r, ?_⟩
    rw [(iso_N.hom.app_smul r σ).symm]
    have hc_eq : (r : Γ(Spec (.of S'), ⊤)) • σ = c • σ := rfl
    rw [hc_eq, hcσ]
    change ((iso_N.inv ≫ iso_N.hom).app ⊤).hom y = y
    rw [iso_N.inv_hom_id]; rfl
  let oneSpec' : Γ(Spec (.of S'), ⊤) := 1
  let oneSpec : Γ(𝟙_ (Spec (.of S')).Modules, ⊤) := oneSpec'
  obtain ⟨r, hr⟩ := hsurj oneSpec
  let σ0 : Γ(Spec (.of S'), ⊤) := (iso_N.hom.app ⊤).hom σ
  have hr' : r * σ0 = oneSpec' := by
    change r • (iso_N.hom.app ⊤).hom σ = oneSpec
    exact hr
  have hunit : IsUnit σ0 := IsUnit.of_mul_eq_one r (by rw [mul_comm]; exact hr')
  rw [← Scheme.Modules.nonvanishingLocus_hom_app iso_N σ]
  exact (Scheme.Modules.nonvanishingLocus_unit σ0).trans
    ((Spec (.of S')).basicOpen_of_isUnit hunit)

lemma pullback_globalSections_trivial_of_sections {R S' : Type u} [CommRing R] [CommRing S']
    [Algebra R S'] {X_V Y : Scheme.{u}} [X_V.Over (Spec (.of R))] [Y.Over (Spec (.of S'))]
    (M_V : InvertibleSheaf X_V) (g : Y ⟶ X_V) (zY : Spec (.of S') ⟶ Y)
    (hbij : Function.Bijective (zY.pullbackSections (𝟙_ Y.Modules) ⊤))
    (iso_z : (Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj) ≅
      𝟙_ (Spec (.of S')).Modules)
    (e_zP :
      let _ := globalSectionsBaseModule S' (Spec (.of S'))
        ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj))
      Γ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj), ⊤) ≃ₗ[S'] S')
    (e_zQ :
      let _ := globalSectionsBaseModule S' (Spec (.of S'))
        ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.dual.obj))
      Γ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.dual.obj), ⊤) ≃ₗ[S'] S')
    (s : Γ((Scheme.Modules.pullback g).obj M_V.obj, ⊤))
    (t : Γ((Scheme.Modules.pullback g).obj M_V.dual.obj, ⊤))
    (hs : e_zP (zY.pullbackSections ((Scheme.Modules.pullback g).obj M_V.obj) ⊤ s) = 1)
    (ht : e_zQ (zY.pullbackSections ((Scheme.Modules.pullback g).obj M_V.dual.obj) ⊤ t) = 1) :
    Nonempty ((Scheme.Modules.pullback g).obj M_V.obj ≅ 𝟙_ Y.Modules) := by
  let MY : InvertibleSheaf Y := (InvertibleSheaf.pullback g).obj M_V
  let MYD : InvertibleSheaf Y := (InvertibleSheaf.pullback g).obj M_V.dual
  let s' : Γ(MY.obj, ⊤) := s
  let t0 : Γ(MYD.obj, ⊤) := t
  let eDual : MYD.obj ≅ MY.dual.obj := by
    refine Nonempty.some ((LineBundleClass.mk_eq_mk_iff (L := MYD) (K := MY.dual)).mp ?_)
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv]
    exact (congrArg Inv.inv (LineBundleClass.pullback_mk g M_V)).trans (LineBundleClass.inv_mk MY)
  let t' : Γ(MY.dual.obj, ⊤) := (eDual.hom.app ⊤).hom t0
  let st : Γ(MY.obj ⊗ MY.dual.obj, ⊤) := tmulRight MY.obj t' s'
  let u : Γ(𝟙_ Y.Modules, ⊤) := ((InvertibleSheaf.evaluationDualIso MY).hom.app ⊤).hom st
  have hnv_s : ((Scheme.Modules.pullback zY).obj MY.obj).nonvanishingLocus
      (zY.pullbackSections MY.obj ⊤ s') = ⊤ :=
    nv_top_of_equiv ((Scheme.Modules.pullback zY).obj MY.obj) iso_z e_zP
      (zY.pullbackSections MY.obj ⊤ s') hs
  have iso_zD : (Scheme.Modules.pullback zY).obj MYD.obj ≅ 𝟙_ (Spec (.of S')).Modules :=
    ((Scheme.Modules.pullback zY).mapIso eDual) ≪≫
      (by
        have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback zY).obj MY.dual) = 1 := by
          rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
            inv_eq_one, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff]
          exact ⟨iso_z⟩
        exact (LineBundleClass.mk_eq_one_iff.mp hmk).some)
  have hnv_t_raw : ((Scheme.Modules.pullback zY).obj MYD.obj).nonvanishingLocus
      (zY.pullbackSectionsLE MYD.obj ⊤ ⊤ zY.preimage_top.ge t0) = ⊤ := by
    rw [Scheme.Hom.pullbackSectionsLE_top]
    exact nv_top_of_equiv ((Scheme.Modules.pullback zY).obj MYD.obj) iso_zD e_zQ
      (zY.pullbackSections MYD.obj ⊤ t0) ht
  have hnv_t' : ((Scheme.Modules.pullback zY).obj MY.dual.obj).nonvanishingLocus
      (zY.pullbackSectionsLE MY.dual.obj ⊤ ⊤ zY.preimage_top.ge t') = ⊤ := by
    have hnat : zY.pullbackSectionsLE MY.dual.obj ⊤ ⊤ zY.preimage_top.ge t' =
        (((Scheme.Modules.pullback zY).map eDual.hom).app ⊤).hom
          (zY.pullbackSectionsLE MYD.obj ⊤ ⊤ zY.preimage_top.ge t0) :=
      (zY.pullbackSectionsLE_naturality MYD.obj ⊤ ⊤ zY.preimage_top.ge eDual.hom t0).symm
    change ((Scheme.Modules.pullback zY).obj MY.dual.obj).nonvanishingLocus
      (zY.pullbackSectionsLE MY.dual.obj ⊤ ⊤ zY.preimage_top.ge t') = ⊤
    rw [hnat]
    exact (Scheme.Modules.nonvanishingLocus_hom_app ((Scheme.Modules.pullback zY).mapIso eDual)
      (zY.pullbackSectionsLE MYD.obj ⊤ ⊤ zY.preimage_top.ge t0)).trans hnv_t_raw
  have hpre_s : zY ⁻¹ᵁ MY.obj.nonvanishingLocus s' = ⊤ := by
    rw [← Scheme.Hom.nonvanishingLocus_pullbackSections]
    exact hnv_s
  have hpre_t' : zY ⁻¹ᵁ MY.dual.obj.nonvanishingLocus t' = ⊤ := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq] at hnv_t'
    exact hnv_t'
  have hpre_u : zY ⁻¹ᵁ (𝟙_ Y.Modules).nonvanishingLocus u = ⊤ := by
    change zY ⁻¹ᵁ (𝟙_ Y.Modules).nonvanishingLocus
      (((InvertibleSheaf.evaluationDualIso MY).hom.app ⊤).hom st) = ⊤
    rw [Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.evaluationDualIso MY),
      Scheme.Modules.nonvanishingLocus_tmulRight, Scheme.Hom.preimage_inf, hpre_s, hpre_t',
      top_inf_eq]
  have hu_z_top : (𝟙_ (Spec (.of S')).Modules).nonvanishingLocus
      ((pullbackObjUnitIso zY).hom.app ⊤ (zY.pullbackSections (𝟙_ Y.Modules) ⊤ u)) = ⊤ := by
    have heq := Scheme.Modules.nonvanishingLocus_hom_app (pullbackObjUnitIso zY)
      (zY.pullbackSections (𝟙_ Y.Modules) ⊤ u)
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections] at heq
    exact heq.trans hpre_u
  have hu_top : (𝟙_ Y.Modules).nonvanishingLocus u = ⊤ := isUnit_of_bijective_appTop zY hbij u hu_z_top
  have hinf_top : MY.obj.nonvanishingLocus s' ⊓ MY.dual.obj.nonvanishingLocus t' = ⊤ := by
    have heq : (𝟙_ Y.Modules).nonvanishingLocus u =
        MY.obj.nonvanishingLocus s' ⊓ MY.dual.obj.nonvanishingLocus t' := by
      change (𝟙_ Y.Modules).nonvanishingLocus
        (((InvertibleSheaf.evaluationDualIso MY).hom.app ⊤).hom st) = _
      rw [Scheme.Modules.nonvanishingLocus_hom_app (InvertibleSheaf.evaluationDualIso MY),
        Scheme.Modules.nonvanishingLocus_tmulRight]
    exact heq.symm.trans hu_top
  exact trivialObj_of_nonvanishingLocus_eq_top MY s' (inf_eq_top_iff.mp hinf_top).1

lemma exists_eval_one_of_trivial {R S' : Type u} [CommRing R] [CommRing S'] [Algebra R S']
    {X_V Y : Scheme.{u}} [X_V.Over (Spec (.of R))] [Y.Over (Spec (.of S'))]
    (M_V : InvertibleSheaf X_V) (g : Y ⟶ X_V) (zY : Spec (.of S') ⟶ Y)
    (hzY : zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _)
    {M_P : Type u} [AddCommGroup M_P] [Module R M_P] (qbar : M_P)
    (eΓ : let _ := globalSectionsBaseModule S' Y ((Scheme.Modules.pullback g).obj M_V.obj);
      (M_P →ₗ[R] S') ≃ₗ[S'] Γ((Scheme.Modules.pullback g).obj M_V.obj, ⊤))
    (e_zY :
      let _ := globalSectionsBaseModule S' (Spec (.of S'))
        ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj))
      Γ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj), ⊤) ≃ₗ[S'] S')
    (hcompat : ∀ α : M_P →ₗ[R] S',
      e_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M_V.obj) ⊤ (eΓ α)) = α qbar)
    (htriv : Nonempty ((Scheme.Modules.pullback g).obj M_V.obj ≅ 𝟙_ Y.Modules)) :
    ∃ α : M_P →ₗ[R] S', α qbar = 1 := by
  obtain ⟨eM⟩ := htriv
  let MY : InvertibleSheaf Y := (InvertibleSheaf.pullback g).obj M_V
  have _ : SheafOfModules.isInvertible Y ((Scheme.Modules.pullback g).obj M_V.obj) := MY.property
  have _ : SheafOfModules.isInvertible (Spec (.of S'))
      ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj)) :=
    ((InvertibleSheaf.pullback zY).obj MY).property
  let _ := globalSectionsBaseModule S' Y ((Scheme.Modules.pullback g).obj M_V.obj)
  let _ := globalSectionsBaseModule S' (Spec (.of S'))
    ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj))
  let oneY' : Γ(Y, ⊤) := 1
  let oneY : Γ(𝟙_ Y.Modules, ⊤) := oneY'
  let s₁ : Γ((Scheme.Modules.pullback g).obj M_V.obj, ⊤) := (eM.inv.app ⊤).hom oneY
  have hs₁_top : ((Scheme.Modules.pullback g).obj M_V.obj).nonvanishingLocus s₁ = ⊤ :=
    (Scheme.Modules.nonvanishingLocus_hom_app eM.symm oneY).trans
      ((Scheme.Modules.nonvanishingLocus_unit oneY').trans Y.basicOpen_one)
  have hzs₁_top : ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj)).nonvanishingLocus
      (zY.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M_V.obj) ⊤ ⊤ zY.preimage_top.ge s₁) =
        ⊤ := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, hs₁_top, Scheme.Hom.preimage_top,
      inf_idem]
  let d_z : Γ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj), ⊤) :=
    e_zY.symm (1 : S')
  obtain ⟨f, hf⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hzs₁_top.ge d_z
  let r : S' := (Scheme.ΓSpecIso (.of S')).hom.hom f
  have hr_eq : baseRingToGlobalSections S' (Spec (.of S')) r = f := by
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    change ((Scheme.ΓSpecIso (.of S')).inv ≫ (Spec (.of S') ↘ Spec (.of S')).appTop).hom r = f
    rw [show (Spec (.of S') ↘ Spec (.of S')) = 𝟙 _ by simp [specOverSpec_over], Scheme.Hom.id_appTop,
      Category.comp_id]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of S')).hom_inv_id f
  have hfz : r • zY.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M_V.obj)
      ⊤ ⊤ zY.preimage_top.ge s₁ = d_z := by
    change baseRingToGlobalSections S' (Spec (.of S')) r • _ = d_z
    rw [hr_eq]; exact hf
  have hmap_eval : e_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M_V.obj) ⊤
      (r • s₁)) = 1 := by
    have hz_base : zY.appTop (baseRingToGlobalSections S' Y r) =
        baseRingToGlobalSections S' (Spec (.of S')) r := by
      rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop]
      have heq : zY ≫ (Y ↘ Spec (.of S')) = Spec (.of S') ↘ Spec (.of S') := by
        rw [hzY]; simp [specOverSpec_over]
      rw [heq]
    have h_z_smul : zY.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M_V.obj)
          ⊤ ⊤ zY.preimage_top.ge (r • s₁) =
        r • zY.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M_V.obj)
          ⊤ ⊤ zY.preimage_top.ge s₁ := by
      change zY.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M_V.obj)
          ⊤ ⊤ zY.preimage_top.ge (baseRingToGlobalSections S' Y r • s₁) =
        baseRingToGlobalSections S' (Spec (.of S')) r •
          zY.pullbackSectionsLE ((Scheme.Modules.pullback g).obj M_V.obj) ⊤ ⊤ zY.preimage_top.ge s₁
      rw [map_smulₛₗ]
      change zY.appTop (baseRingToGlobalSections S' Y r) • _ = _
      rw [hz_base]
    rw [← Scheme.Hom.pullbackSectionsLE_top]
    rw [h_z_smul, hfz]
    exact e_zY.apply_symm_apply 1
  exact ⟨eΓ.symm (r • s₁), by rw [← hcompat, eΓ.apply_symm_apply, hmap_eval]⟩

end Lib.HilbertModularForms.Geometry.Crystalline
