module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw1
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw3
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-!
# Base-change bijectivity of global sections of the trivial bundle along the zero section
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

private lemma bijective_zeroSection_pullbackSections_unit {L : Type u} [Field L]
    (B : AbelianVariety L) :
    Function.Bijective (B.zeroSection.pullbackSections (𝟙_ B.toScheme.Modules) ⊤) := by
  have _ : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  have _ : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
  have h1_B_ne : B.zeroSection.pullbackSections (𝟙_ B.toScheme.Modules) ⊤
      ((1 : Γ(B.toScheme, ⊤)) : Γ(𝟙_ B.toScheme.Modules, ⊤)) ≠ 0 := by
    intro h0
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε (g := B.zeroSection)
      (U := ⊤) (1 : Γ(B.toScheme, ⊤))
    rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε] at hε
    change ((pullbackObjUnitIso B.zeroSection).hom.app (B.zeroSection ⁻¹ᵁ ⊤)).hom
        (B.zeroSection.pullbackSections (𝟙_ B.toScheme.Modules) ⊤
          ((1 : Γ(B.toScheme, ⊤)) : Γ(𝟙_ B.toScheme.Modules, ⊤))) =
      ((B.zeroSection.app ⊤).hom (1 : Γ(B.toScheme, ⊤)) : Γ(𝟙_ (Spec (.of L)).Modules, B.zeroSection ⁻¹ᵁ ⊤)) at hε
    rw [h0, _root_.map_zero, _root_.map_one] at hε
    change (0 : Γ(Spec (.of L), B.zeroSection ⁻¹ᵁ ⊤)) = 1 at hε
    have htop := congrArg (fun x ↦ (Spec (.of L)).presheaf.map (homOfLE B.zeroSection.preimage_top.symm.le).op x) hε.symm
    rw [map_one, map_zero] at htop
    exact (one_ne_zero : (1 : L) ≠ 0) (by simpa using congrArg (Scheme.ΓSpecIso (.of L)).hom.hom htop)
  let _ := globalSectionsBaseModule L B.toScheme (𝟙_ B.toScheme.Modules)
  let _ := globalSectionsBaseModule L (Spec (.of L))
    ((Scheme.Modules.pullback B.zeroSection).obj (𝟙_ B.toScheme.Modules))
  let fBL_hom : L →ₗ[L] Γ(𝟙_ B.toScheme.Modules, ⊤) :=
    { toFun c := (baseRingToGlobalSections L B.toScheme c : Γ(𝟙_ B.toScheme.Modules, ⊤))
      map_add' _ _ := _root_.map_add _ _ _
      map_smul' c d := by
        simp only [RingHom.id_apply, smul_eq_mul, _root_.map_mul]
        exact (base_smul_globalSections L B.toScheme (𝟙_ B.toScheme.Modules) c
          (baseRingToGlobalSections L B.toScheme d)).symm }
  let eBL : L ≃ₗ[L] Γ(𝟙_ B.toScheme.Modules, ⊤) := LinearEquiv.ofBijective fBL_hom
    (B.toScheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral L)
  let eSL : Γ((Scheme.Modules.pullback B.zeroSection).obj (𝟙_ B.toScheme.Modules), ⊤) ≃ₗ[L] L :=
    specUnitTopEquiv _ (pullbackObjUnitIso B.zeroSection)
  let fLin : Γ(𝟙_ B.toScheme.Modules, ⊤) →ₗ[L]
      Γ((Scheme.Modules.pullback B.zeroSection).obj (𝟙_ B.toScheme.Modules), ⊤) :=
    { toFun s := B.zeroSection.pullbackSections (𝟙_ B.toScheme.Modules) ⊤ s
      map_add' _ _ := _root_.map_add _ _ _
      map_smul' c s := by
        simp only [RingHom.id_apply]
        rw [base_smul_globalSections L B.toScheme (𝟙_ B.toScheme.Modules) c s,
          (B.zeroSection.pullbackSections (𝟙_ B.toScheme.Modules) ⊤).map_smulₛₗ]
        have hR := base_smul_globalSections L (Spec (.of L))
          ((Scheme.Modules.pullback B.zeroSection).obj (𝟙_ B.toScheme.Modules)) c
          (B.zeroSection.pullbackSections (𝟙_ B.toScheme.Modules) ⊤ s)
        rw [hR]; congr 1
        have _ : B.zeroSection.IsOver (Spec (.of L)) := ⟨by simp [B.zeroSection_comp_toOver_hom, specOverSpec_over]⟩
        have h1 := Scheme.Modules.app_baseRingToStructurePresheaf L B.zeroSection ⊤ c
        rw [Scheme.baseRingToStructurePresheaf_app_top] at h1
        refine h1.trans ?_
        change ((Spec (.of L)).baseRingToStructurePresheaf L).app (op ⊤) c = _
        rw [Scheme.baseRingToStructurePresheaf_app_top]; rfl }
  let φ : L →ₗ[L] L := eSL.toLinearMap.comp (fLin.comp eBL.toLinearMap)
  have hφ1 : φ 1 ≠ 0 := fun h0 ↦ h1_B_ne (by
    have h1 : (baseRingToGlobalSections L B.toScheme 1 : Γ(𝟙_ B.toScheme.Modules, ⊤)) =
        ((1 : Γ(B.toScheme, ⊤)) : Γ(𝟙_ B.toScheme.Modules, ⊤)) := _root_.map_one _
    have heBL1 : eBL 1 = ((1 : Γ(B.toScheme, ⊤)) : Γ(𝟙_ B.toScheme.Modules, ⊤)) := by
      dsimp only [eBL, LinearEquiv.ofBijective_apply, fBL_hom, LinearMap.coe_mk, AddHom.coe_mk]; exact h1
    have h0' := eSL.injective (h0.trans (_root_.map_zero eSL).symm)
    change B.zeroSection.pullbackSections (𝟙_ B.toScheme.Modules) ⊤ (eBL 1) = 0 at h0'
    rwa [heBL1] at h0')
  have hbij_comp : Function.Bijective φ :=
    ⟨fun a b hab ↦ by
      have h1 : φ (a - b) = 0 := by rw [_root_.map_sub, hab, sub_self]
      rw [show a - b = (a - b) • (1 : L) by simp, φ.map_smul, smul_eq_mul, mul_eq_zero] at h1
      exact sub_eq_zero.mp (h1.resolve_right hφ1),
     fun y ↦ ⟨(φ 1)⁻¹ * y, by
      rw [show (φ 1)⁻¹ * y = ((φ 1)⁻¹ * y) • (1 : L) by simp, φ.map_smul, smul_eq_mul, mul_comm,
        ← mul_assoc, mul_inv_cancel₀ hφ1, one_mul]⟩⟩
  have hfBL : Function.Bijective (fLin.comp eBL.toLinearMap) :=
    ⟨fun a b h ↦ hbij_comp.1 (congrArg eSL h),
     fun y ↦ by obtain ⟨x, hx⟩ := hbij_comp.2 (eSL y); exact ⟨x, eSL.injective hx⟩⟩
  exact ⟨fun a b h ↦ by
      rw [← eBL.apply_symm_apply a, ← eBL.apply_symm_apply b]
      exact congrArg eBL (hfBL.1 (by
        change B.zeroSection.pullbackSections _ ⊤ (eBL (eBL.symm a)) =
          B.zeroSection.pullbackSections _ ⊤ (eBL (eBL.symm b))
        rw [eBL.apply_symm_apply, eBL.apply_symm_apply, h])),
    fun y ↦ by obtain ⟨x, hx⟩ := hfBL.2 y; exact ⟨eBL x, hx⟩⟩

private lemma bijective_left_of_comp_eq {α β γ δ : Type*} {f : α → β} {g : β → γ} {T : δ → γ} {h : α → δ}
    (hg : Function.Injective g) (hT : Function.Bijective T) (hh : Function.Bijective h)
    (heq : ∀ a, g (f a) = T (h a)) : Function.Bijective f :=
  ⟨fun a₁ a₂ hab ↦ hh.1 (hT.1 (by rw [← heq a₁, ← heq a₂, hab])), fun b ↦ by
    obtain ⟨d, hd⟩ := hT.2 (g b); obtain ⟨a, rfl⟩ := hh.2 d
    exact ⟨a, hg (by rw [heq a, hd])⟩⟩

private lemma hbc_compat_field {L : Type u} [Field L]
    {X_V : Scheme.{u}} [X_V.Over (Spec (.of L))] (M : InvertibleSheaf X_V)
    (zV : Spec (.of L) ⟶ X_V) (iso_zV : (Scheme.Modules.pullback zV).obj M.obj ≅ 𝟙_ (Spec (.of L)).Modules)
    (P : CochainComplex (ModuleCat.{u} L) ℤ)
    (qtilde : P.X 0 →ₗ[L] Γ((Scheme.Modules.pullback zV).obj M.obj, ⊤))
    (hP : ∀ i, Module.Finite L (P.X i) ∧ Module.Projective L (P.X i))
    (hbc : ∀ (S' : Type u) [CommRing S'] [Algebra L S'] (Y : Scheme.{u}) [Y.Over (Spec (.of S'))]
      (g : Y ⟶ X_V), IsPullback g (Y ↘ Spec (.of S')) (X_V ↘ Spec (.of L))
        (Spec.map (CommRingCat.ofHom (algebraMap L S'))) →
      ∀ (zY : Spec (.of S') ⟶ Y), zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _ →
      ∀ (hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap L S')) ≫ zV),
      ∃ e : LinearMap.ker ((((ModuleCat.extendScalars.{u, u, u} (algebraMap L S')).mapHomologicalComplex
          _).obj P).d 0 1).hom ≃ₗ[S'] Γ((Scheme.Modules.pullback g).obj M.obj, ⊤),
        ∀ x, zY.pullbackSections ((Scheme.Modules.pullback g).obj M.obj) ⊤ (e x) =
          (((Scheme.Modules.pullbackComp zY g ≪≫ Scheme.Modules.pullbackCongr hzg ≪≫
            (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap L S'))) zV).symm).app
              M.obj).inv.app ⊤) (baseChangeGlobalSectionsMap ((Scheme.Modules.pullback zV).obj M.obj)
              ((LinearMap.baseChange S' qtilde) ((ModuleCat.extendScalarsAlgebraMapIso (P.X 0)).hom x.1)))) :
    let _ := globalSectionsBaseModule L (Spec (.of L)) ((Scheme.Modules.pullback zV).obj M.obj)
    let d₀ : P.X 0 →ₗ[L] P.X 1 := (P.d 0 1).hom
    let H_d := LinearMap.ker d₀
    let φ : H_d →ₗ[L] L := (specUnitTopEquiv _ iso_zV).toLinearMap.comp (qtilde.comp (LinearMap.ker d₀).subtype)
    Module.Finite L H_d ∧
    ∀ (S' : Type u) [CommRing S'] [Algebra L S'] (Y : Scheme.{u}) [Y.Over (Spec (.of S'))]
      (g : Y ⟶ X_V), IsPullback g (Y ↘ Spec (.of S')) (X_V ↘ Spec (.of L))
        (Spec.map (CommRingCat.ofHom (algebraMap L S'))) →
      ∀ (zY : Spec (.of S') ⟶ Y), zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _ →
      ∀ (_hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap L S')) ≫ zV),
      ∃ (eY : S' ⊗[L] H_d ≃ₗ[S'] Γ((Scheme.Modules.pullback g).obj M.obj, ⊤))
        (e_zY : Γ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M.obj), ⊤) ≃ₗ[S'] S'),
        ∀ t, e_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M.obj) ⊤ (eY t)) =
          TensorProduct.AlgebraTensorModule.rid L S' S' ((LinearMap.baseChange S' φ) t) := by
  intro _ d₀ H_d φ
  have _ : Module.Finite L (P.X 0) := (hP 0).1
  refine ⟨inferInstance, fun S' _ _ Y _ g H zY hzY hzg ↦ ?_⟩
  let π' := Spec.map (CommRingCat.ofHom (algebraMap L S'))
  obtain ⟨e_raw, he_raw⟩ := hbc S' Y g H zY hzY hzg
  let eKerS' := fieldKernelBaseChangeEquiv (R' := S') d₀
  let eY := eKerS'.trans ((extendScalarsKerEquiv P).symm.trans e_raw)
  let iso_base := (Scheme.Modules.pullbackComp zY g ≪≫ Scheme.Modules.pullbackCongr hzg ≪≫
    (Scheme.Modules.pullbackComp π' zV).symm).app M.obj
  let iso_π := (Scheme.Modules.pullback π').mapIso iso_zV ≪≫ pullbackObjUnitIso π'
  let _ : Module S' Γ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback zY).obj M.obj, ⊤) :=
    globalSectionsBaseModule S' (Spec (.of S')) _
  let e_zY := specUnitTopEquiv ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback zY).obj M.obj)
    (iso_base ≪≫ iso_π)
  refine ⟨eY, e_zY, fun t ↦ ?_⟩
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    rw [_root_.map_add, _root_.map_add]; erw [e_zY.map_add]; rw [_root_.map_add, _root_.map_add, h₁, h₂]
  | tmul s' x =>
    dsimp only [eY, LinearEquiv.trans_apply]
    have h_val : ((ModuleCat.extendScalarsAlgebraMapIso (S := S') (P.X 0)).hom
        ((extendScalarsKerEquiv P).symm (eKerS' (s' ⊗ₜ[L] x))).1) = s' ⊗ₜ[L] x.1 := by
      have h_ext := congrArg Subtype.val ((extendScalarsKerEquiv P).apply_symm_apply (eKerS' (s' ⊗ₜ[L] x)))
      exact h_ext.trans rfl
    have he_eval : e_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M.obj) ⊤
        (e_raw ((extendScalarsKerEquiv P).symm (eKerS' (s' ⊗ₜ[L] x))))) =
        s' * algebraMap L S' (φ x) := by
      let qL : P.X 0 →ₗ[L] L := (specUnitTopEquiv _ iso_zV).toLinearMap.comp qtilde
      have hq_comp : (LinearMap.baseChange S' qL) (s' ⊗ₜ[L] x.1) =
          (LinearMap.baseChange S' (specUnitTopEquiv _ iso_zV).toLinearMap)
            ((LinearMap.baseChange S' qtilde) (s' ⊗ₜ[L] x.1)) := by
        rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
      have hφ_eq : s' * algebraMap L S' (φ x) =
          TensorProduct.AlgebraTensorModule.rid L S' S' ((LinearMap.baseChange S' qL) (s' ⊗ₜ[L] x.1)) := by
        rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]; rfl
      rw [he_raw, h_val, hφ_eq, hq_comp]
      induction ((LinearMap.baseChange S' qtilde) (s' ⊗ₜ[L] x.1)) using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        rw [_root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, h₁, h₂]
      | tmul r' γ =>
        rw [LinearMap.baseChange_tmul, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.rid_tmul,
          Algebra.smul_def, mul_comm]
        convert specUnitTopEquiv_pullbackSections_eq M.obj zV iso_zV g zY hzg r' γ
    rw [he_eval, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]

private lemma bijective_of_hcompat_unit {L : Type u} [Field L]
    {X_V : Scheme.{u}} [X_V.Over (Spec (.of L))] (M : InvertibleSheaf X_V)
    (zV : Spec (.of L) ⟶ X_V) (hzV : zV ≫ (X_V ↘ Spec (.of L)) = 𝟙 _)
    (hzV_bij : Function.Bijective (zV.pullbackSections M.obj ⊤))
    (H_d : Type u) [AddCommGroup H_d] [Module L H_d] (φ : H_d →ₗ[L] L)
    (hbc_compat : ∀ (S' : Type u) [CommRing S'] [Algebra L S'] (Y : Scheme.{u}) [Y.Over (Spec (.of S'))]
      (g : Y ⟶ X_V), IsPullback g (Y ↘ Spec (.of S')) (X_V ↘ Spec (.of L))
        (Spec.map (CommRingCat.ofHom (algebraMap L S'))) →
      ∀ (zY : Spec (.of S') ⟶ Y), zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _ →
      ∀ (_hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap L S')) ≫ zV),
      ∃ (eY : S' ⊗[L] H_d ≃ₗ[S'] Γ((Scheme.Modules.pullback g).obj M.obj, ⊤))
        (e_zY : Γ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M.obj), ⊤) ≃ₗ[S'] S'),
        ∀ t, e_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M.obj) ⊤ (eY t)) =
          TensorProduct.AlgebraTensorModule.rid L S' S' ((LinearMap.baseChange S' φ) t))
    {S' : Type u} [CommRing S'] [Algebra L S']
    {Y : Scheme.{u}} [Y.Over (Spec (.of S'))] (g : Y ⟶ X_V)
    (hg : IsPullback g (Y ↘ Spec (.of S')) (X_V ↘ Spec (.of L)) (Spec.map (CommRingCat.ofHom (algebraMap L S'))))
    (zY : Spec (.of S') ⟶ Y) (hzY : zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _)
    (hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap L S')) ≫ zV) :
    Function.Bijective (zY.pullbackSections ((Scheme.Modules.pullback g).obj M.obj) ⊤) := by
  let iso_id := (Scheme.Modules.pullbackId X_V).app M.obj
  have hbij_z_id : Function.Bijective (zV.pullbackSections
      ((Scheme.Modules.pullback (𝟙 X_V)).obj M.obj) ⊤) :=
    bijective_left_of_comp_eq
      (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullback zV).map iso_id.hom).app (zV ⁻¹ᵁ ⊤))).1
      hzV_bij (ConcreteCategory.bijective_of_isIso (iso_id.hom.app ⊤))
      fun s ↦ Scheme.Hom.pullbackSections_naturality zV _ ⊤ iso_id.hom s
  have hzg_id : zV ≫ 𝟙 X_V = Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ zV := by simp
  have hsq_id : IsPullback (𝟙 X_V) (X_V ↘ Spec (.of L)) (X_V ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L L))) := by
    rw [show algebraMap L L = RingHom.id L from rfl, CommRingCat.ofHom_id, Spec.map_id]; exact IsPullback.of_id_fst
  obtain ⟨eVL, e_zL, hcompat_L⟩ := hbc_compat L X_V (𝟙 X_V) hsq_id zV hzV hzg_id
  have h1_L : Function.Bijective (fun t : L ⊗[L] H_d ↦
      TensorProduct.AlgebraTensorModule.rid L L L ((LinearMap.baseChange L φ) t)) := by
    simp_rw [← hcompat_L]
    exact e_zL.bijective.comp (hbij_z_id.comp eVL.bijective)
  have hbij_bcL : Function.Bijective (LinearMap.baseChange L φ) :=
    ⟨fun a b h ↦ h1_L.1 (congrArg _ h), fun y ↦ by
      obtain ⟨t, ht⟩ := h1_L.2 (TensorProduct.AlgebraTensorModule.rid L L L y)
      exact ⟨t, (TensorProduct.AlgebraTensorModule.rid L L L).injective ht⟩⟩
  have hbij_φ : Function.Bijective φ :=
    ⟨fun a b h ↦ by
      have h' : (1 : L) ⊗ₜ[L] a = (1 : L) ⊗ₜ[L] b := hbij_bcL.1 (by
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, h])
      have h'' := congrArg (TensorProduct.lid L H_d) h'
      simpa using h'',
     fun y ↦ by
      obtain ⟨t, ht⟩ := hbij_bcL.2 ((1 : L) ⊗ₜ[L] y)
      refine ⟨(TensorProduct.lid L H_d) t, ?_⟩
      have h1 : ∀ u : L ⊗[L] H_d, (TensorProduct.lid L L) ((LinearMap.baseChange L φ) u) =
          φ ((TensorProduct.lid L H_d) u) := fun u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul c x => simp [LinearMap.baseChange_tmul, _root_.map_smul]
        | add _ _ h₁ h₂ => rw [_root_.map_add, _root_.map_add, _root_.map_add, _root_.map_add, h₁, h₂]
      rw [← h1 t, ht]; simp⟩
  let φ_eq : H_d ≃ₗ[L] L := LinearEquiv.ofBijective φ hbij_φ
  obtain ⟨eY, e_zY, hcompat_Y⟩ := hbc_compat S' Y g hg zY hzY hzg
  have h1_Y : Function.Bijective (fun t : S' ⊗[L] H_d ↦
      e_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M.obj) ⊤ (eY t))) := by
    simp_rw [hcompat_Y]
    exact (TensorProduct.AlgebraTensorModule.rid L S' S').bijective.comp (φ_eq.baseChange L S' _ _).bijective
  exact ⟨fun x y h ↦ by
      obtain ⟨tx, rfl⟩ := eY.surjective x; obtain ⟨ty, rfl⟩ := eY.surjective y
      exact congrArg eY (h1_Y.1 (congrArg e_zY h)),
    fun y ↦ by obtain ⟨t, ht⟩ := h1_Y.2 (e_zY y); exact ⟨eY t, e_zY.injective ht⟩⟩

/-- For every base change `Y = B ×_L Spec S'` of an abelian variety, pulling back along the zero section is a
bijection on global sections of the structure sheaf. -/
lemma baseChange_trivial_globalSections_bijective {L : Type u} [Field L]
    (B : AbelianVariety L) (hfin : ProperCohomologyFinite.{u}) {S' : Type u} [CommRing S'] [Algebra L S']
    {Y : Scheme.{u}} [Y.Over (Spec (.of S'))] (g : Y ⟶ B.toScheme)
    (hg : IsPullback g (Y ↘ Spec (.of S')) B.toOver.hom (Spec.map (CommRingCat.ofHom (algebraMap L S'))))
    (zY : Spec (.of S') ⟶ Y) (hzY : zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _)
    (hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap L S')) ≫ B.zeroSection) :
    Function.Bijective (zY.pullbackSections (𝟙_ Y.Modules) ⊤) := by
  let 𝒰 := B.toScheme.affineCover.finiteSubcover
  let _ : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  let U : 𝒰.I₀ → B.toScheme.Opens := fun i ↦ (𝒰.f i).opensRange
  have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := by
    have _ : IsSeparated (terminal.from B.toScheme) := by rw [← terminal.comp_from B.toOver.hom]; infer_instance
    exact IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  have hcov : ⨆ i, U i = ⊤ := 𝒰.iSup_opensRange
  obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.symm ▸ TopologicalSpace.Opens.mem_top B.zeroPoint)
  have hzU : Set.range B.zeroSection.base ⊆ (U i₀ : Set B.toScheme) := by
    rintro _ ⟨p, rfl⟩; rw [Subsingleton.elim p (IsLocalRing.closedPoint L)]; exact B.zeroPoint_def ▸ hi₀
  have _ : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  have _ : Flat (B.toScheme ↘ Spec (.of L)) := inferInstance
  let 𝒪B : InvertibleSheaf B.toScheme := ⟨𝟙_ B.toScheme.Modules, inferInstance⟩
  obtain ⟨P, qtilde, -, hP, hbc⟩ := exists_finite_projective_complex_h0_eval U hU hcov 𝒪B.obj
    (flat_stalk_of_isInvertible 𝒪B) (fun n ↦ hfin L B.toScheme 𝒪B.obj n) i₀
    B.zeroSection B.zeroSection_comp_toOver_hom hzU
  let _ := globalSectionsBaseModule L (Spec (.of L)) ((Scheme.Modules.pullback B.zeroSection).obj 𝒪B.obj)
  obtain ⟨-, hcompat⟩ := hbc_compat_field 𝒪B B.zeroSection (pullbackObjUnitIso B.zeroSection) P qtilde hP hbc
  have hbij_z_pb := bijective_of_hcompat_unit 𝒪B B.zeroSection B.zeroSection_comp_toOver_hom
    (bijective_zeroSection_pullbackSections_unit B) _ _ hcompat g hg zY hzY hzg
  let iso_g := (pullbackObjUnitIso g).symm
  exact bijective_left_of_comp_eq
    (f := zY.pullbackSections (𝟙_ Y.Modules) ⊤)
    (g := ConcreteCategory.hom (((Scheme.Modules.pullback zY).map iso_g.hom).app (zY ⁻¹ᵁ ⊤)))
    (T := zY.pullbackSections ((Scheme.Modules.pullback g).obj 𝒪B.obj) ⊤)
    (h := ConcreteCategory.hom (iso_g.hom.app ⊤))
    (ConcreteCategory.bijective_of_isIso (((Scheme.Modules.pullback zY).map iso_g.hom).app (zY ⁻¹ᵁ ⊤))).1
    hbij_z_pb (ConcreteCategory.bijective_of_isIso (iso_g.hom.app ⊤))
    fun s ↦ Scheme.Hom.pullbackSections_naturality zY (𝟙_ Y.Modules) ⊤ iso_g.hom s

end Lib.HilbertModularForms.Geometry.Crystalline
