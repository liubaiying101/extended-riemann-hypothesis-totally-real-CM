module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw1
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw2
public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Spectrum.Prime.Grauert

/-!
# Seesaw cohomology base-change compatibility, dual base-change, and Mumford stabilizer lemmas
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma specUnitTopEquiv_pullbackSections_eq {R S' : Type u} [CommRing R] [CommRing S'] [Algebra R S']
    {X_V Y : Scheme.{u}} [X_V.Over (Spec (.of R))] [Y.Over (Spec (.of S'))]
    (M : X_V.Modules) (zV : Spec (.of R) ⟶ X_V)
    (iso_zV : (Scheme.Modules.pullback zV).obj M ≅ 𝟙_ (Spec (.of R)).Modules)
    (g : Y ⟶ X_V) (zY : Spec (.of S') ⟶ Y)
    (hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R S')) ≫ zV)
    (s' : S') (γ : Γ((Scheme.Modules.pullback zV).obj M, ⊤)) :
    let π' := Spec.map (CommRingCat.ofHom (algebraMap R S'))
    let iso_base := (Scheme.Modules.pullbackComp zY g ≪≫ Scheme.Modules.pullbackCongr hzg ≪≫
      (Scheme.Modules.pullbackComp π' zV).symm).app M
    let iso_π := (Scheme.Modules.pullback π').mapIso iso_zV ≪≫ pullbackObjUnitIso π'
    let _ := globalSectionsBaseModule R (Spec (.of R)) ((Scheme.Modules.pullback zV).obj M)
    let _ := globalSectionsBaseModule S' (Spec (.of S'))
      ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M))
    specUnitTopEquiv _ (iso_base ≪≫ iso_π) ((iso_base.inv.app ⊤).hom
      (baseChangeGlobalSectionsMap ((Scheme.Modules.pullback zV).obj M) (s' ⊗ₜ[R] γ))) =
      s' * algebraMap R S' (specUnitTopEquiv _ iso_zV γ) := by
  intro π' iso_base iso_π _ _
  have hcancel : ((iso_base ≪≫ iso_π).hom.app ⊤).hom ((iso_base.inv.app ⊤).hom
      (baseChangeGlobalSectionsMap ((Scheme.Modules.pullback zV).obj M) (s' ⊗ₜ[R] γ))) =
      (iso_π.hom.app ⊤).hom (s' • π'.pullbackSectionsLE ((Scheme.Modules.pullback zV).obj M)
        ⊤ ⊤ π'.preimage_top.ge γ) := by
    rw [baseChangeGlobalSectionsMap_tmul, Iso.trans_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply]
    have h0 : (iso_base.hom.app ⊤).hom ((iso_base.inv.app ⊤).hom
        (s' • π'.pullbackSectionsLE _ ⊤ ⊤ π'.preimage_top.ge γ)) =
        s' • π'.pullbackSectionsLE _ ⊤ ⊤ π'.preimage_top.ge γ := by
      change (iso_base.inv.app ⊤ ≫ iso_base.hom.app ⊤).hom _ = _
      rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id]; rfl
    exact congrArg (iso_π.hom.app ⊤).hom h0
  have h_nat : (iso_π.hom.app ⊤).hom (s' • π'.pullbackSectionsLE _ ⊤ ⊤ π'.preimage_top.ge γ) =
      baseRingToGlobalSections S' (Spec (.of S')) s' •
        ((pullbackObjUnitIso π').hom.app ⊤).hom (π'.pullbackSectionsLE (𝟙_ (Spec (.of R)).Modules)
          ⊤ ⊤ π'.preimage_top.ge ((iso_zV.hom.app ⊤).hom γ)) := by
    change (iso_π.hom.app ⊤).hom (baseRingToGlobalSections S' (Spec (.of S')) s' • _) = _
    rw [iso_π.hom.app_smul]; congr 1
    change ((pullbackObjUnitIso π').hom.app ⊤).hom ((((Scheme.Modules.pullback π').map iso_zV.hom).app ⊤).hom _) = _
    rw [← π'.pullbackSectionsLE_naturality (M := (Scheme.Modules.pullback zV).obj M)
      (N := 𝟙_ (Spec (.of R)).Modules) (U := ⊤) (V := ⊤) (hV := π'.preimage_top.ge) (φ := iso_zV.hom) γ]
  have h_eps : ((pullbackObjUnitIso π').hom.app ⊤).hom (π'.pullbackSectionsLE (𝟙_ (Spec (.of R)).Modules)
      ⊤ ⊤ π'.preimage_top.ge ((iso_zV.hom.app ⊤).hom γ)) =
      (Scheme.ΓSpecIso (.of S')).inv.hom (algebraMap R S' (specUnitTopEquiv _ iso_zV γ)) := by
    have hinv : (iso_zV.hom.app ⊤).hom γ =
        ((Scheme.ΓSpecIso (.of R)).inv.hom (specUnitTopEquiv _ iso_zV γ) : Γ(𝟙_ (Spec (.of R)).Modules, ⊤)) := by
      have h0 := specUnitTopEquiv_eq _ iso_zV γ; simp only [Scheme.Modules.sectionsFunctor_ε] at h0; exact h0
    rw [hinv, pullbackObjUnitIso_hom_app_pullbackSectionsLE]
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R S'))) (specUnitTopEquiv _ iso_zV γ)
    have happ : (π'.appLE ⊤ ⊤ π'.preimage_top.ge).hom
          ((Scheme.ΓSpecIso (.of R)).inv.hom (specUnitTopEquiv _ iso_zV γ)) =
        (π'.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom (specUnitTopEquiv _ iso_zV γ)) := rfl
    rw [happ]; exact hnat.symm
  change (Scheme.ΓSpecIso (.of S')).hom.hom (((iso_base ≪≫ iso_π).hom.app ⊤).hom
    ((iso_base.inv.app ⊤).hom _)) = _
  rw [hcancel, h_nat, h_eps]
  have h2 : baseRingToGlobalSections S' (Spec (.of S')) s' = (Scheme.ΓSpecIso (.of S')).inv.hom s' := by
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    change ((Scheme.ΓSpecIso (.of S')).inv ≫ (Spec (.of S') ↘ Spec (.of S')).appTop).hom s' = _
    rw [show (Spec (.of S') ↘ Spec (.of S')) = 𝟙 _ by simp [specOverSpec_over], Scheme.Hom.id_appTop,
      Category.comp_id]
  rw [h2]
  let a' : Γ(Spec (.of S'), ⊤) := (Scheme.ΓSpecIso (.of S')).inv.hom s'
  let b' : Γ(Spec (.of S'), ⊤) := (Scheme.ΓSpecIso (.of S')).inv.hom
    (algebraMap R S' (specUnitTopEquiv _ iso_zV γ))
  change (Scheme.ΓSpecIso (.of S')).hom.hom ((a' • (b' : Γ(𝟙_ (Spec (.of S')).Modules, ⊤)) :
    Γ(𝟙_ (Spec (.of S')).Modules, ⊤)) : Γ(Spec (.of S'), ⊤)) = _
  rw [show ((a' • (b' : Γ(𝟙_ (Spec (.of S')).Modules, ⊤)) : Γ(𝟙_ (Spec (.of S')).Modules, ⊤)) :
    Γ(Spec (.of S'), ⊤)) = (Scheme.ΓSpecIso (.of S')).inv.hom (s' * algebraMap R S' _) from
    (map_mul _ _ _).symm]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of S')).inv_hom_id _

lemma seesaw_hbc_compat (hfin : ProperCohomologyFinite.{u})
    {L R : Type u} [Field L] [IsAlgClosed L] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra L R] [Algebra.FiniteType L R]
    {S : Scheme.{u}} [S.Over (Spec (.of L))] (B : AbelianVariety L)
    (N : InvertibleSheaf (pullback (S ↘ Spec (.of L)) B.toOver.hom))
    (fromV : Spec (.of R) ⟶ S)
    (z₀ : S ⟶ pullback (S ↘ Spec (.of L)) B.toOver.hom)
    (hz₀_fst : z₀ ≫ pullback.fst (S ↘ Spec (.of L)) B.toOver.hom = 𝟙 S)
    (hz₀_snd : z₀ ≫ pullback.snd (S ↘ Spec (.of L)) B.toOver.hom = (S ↘ Spec (.of L)) ≫ B.zeroSection)
    (ez₀ : (Scheme.Modules.pullback z₀).obj N.obj ≅ 𝟙_ S.Modules)
    (hclosed : ∀ (p : PrimeSpectrum R), p.asIdeal.IsMaximal →
      let fV := fromV ≫ (S ↘ Spec (.of L))
      let X_V := pullback fV B.toOver.hom
      let gV : X_V ⟶ pullback (S ↘ Spec (.of L)) B.toOver.hom :=
        pullback.lift (pullback.fst fV B.toOver.hom ≫ fromV) (pullback.snd fV B.toOver.hom)
          (by rw [Category.assoc]; exact pullback.condition)
      let M_V : InvertibleSheaf X_V := (InvertibleSheaf.pullback gV).obj N
      let κ := p.asIdeal.ResidueField
      let πp := Spec.map (CommRingCat.ofHom (algebraMap R κ))
      let Xp := pullback (pullback.fst fV B.toOver.hom) πp
      let _ : Xp.Over (Spec (.of κ)) := ⟨pullback.snd _ _⟩
      Module.finrank κ (Cohomology ((Scheme.Modules.pullback (pullback.fst (pullback.fst fV B.toOver.hom) πp)).obj
        M_V.obj) 0) = 1) :
    let fV := fromV ≫ (S ↘ Spec (.of L))
    let X_V := pullback fV B.toOver.hom
    let gV : X_V ⟶ pullback (S ↘ Spec (.of L)) B.toOver.hom :=
      pullback.lift (pullback.fst fV B.toOver.hom ≫ fromV) (pullback.snd fV B.toOver.hom)
        (by rw [Category.assoc]; exact pullback.condition)
    let M_V : InvertibleSheaf X_V := (InvertibleSheaf.pullback gV).obj N
    let zV : Spec (.of R) ⟶ X_V := pullback.lift (𝟙 _) (fV ≫ B.zeroSection)
      (by simp [fV, Category.assoc, B.zeroSection_comp_toOver_hom])
    let _ : X_V.Over (Spec (.of R)) := ⟨pullback.fst fV B.toOver.hom⟩
    ∃ (H_d : Type u) (_ : AddCommGroup H_d) (_ : Module R H_d) (_ : Module.Finite R H_d) (φ : H_d →ₗ[R] R),
      ∀ (S' : Type u) [CommRing S'] [Algebra R S'] (Y : Scheme.{u}) [Y.Over (Spec (.of S'))]
        (g : Y ⟶ X_V), IsPullback g (Y ↘ Spec (.of S')) (X_V ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R S'))) →
        ∀ (zY : Spec (.of S') ⟶ Y), zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _ →
        ∀ (_hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R S')) ≫ zV),
        ∃ (eY : S' ⊗[R] H_d ≃ₗ[S'] Γ((Scheme.Modules.pullback g).obj M_V.obj, ⊤))
          (e_zY : Γ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj), ⊤) ≃ₗ[S'] S'),
          ∀ t, e_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M_V.obj) ⊤ (eY t)) =
            TensorProduct.AlgebraTensorModule.rid R S' S' ((LinearMap.baseChange S' φ) t) := by
  intro fV X_V gV M_V zV _
  let 𝒰 := B.toScheme.affineCover.finiteSubcover
  let _ : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  let U : 𝒰.I₀ → B.toScheme.Opens := fun i ↦ (𝒰.f i).opensRange
  have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := by
    have _ : IsSeparated (terminal.from B.toScheme) := by rw [← terminal.comp_from B.toOver.hom]; infer_instance
    exact IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  obtain ⟨i₀, hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp (𝒰.iSup_opensRange.symm ▸
    TopologicalSpace.Opens.mem_top B.zeroPoint)
  let πB_V : X_V ⟶ B.toScheme := pullback.snd fV B.toOver.hom
  have _ : IsProper (X_V ↘ Spec (.of R)) := show IsProper (pullback.fst fV B.toOver.hom) from inferInstance
  have _ : Flat (X_V ↘ Spec (.of R)) := show Flat (pullback.fst fV B.toOver.hom) from inferInstance
  let UV : 𝒰.I₀ → X_V.Opens := fun i ↦ πB_V ⁻¹ᵁ U i
  have hUV_aff (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf UV) := by
    rw [show s.inf UV = πB_V ⁻¹ᵁ (s.inf U) by ext x; simp [UV]]
    have _ : IsAffineHom fV := isAffineHom_of_isAffine fV
    have _ : IsAffineHom πB_V := MorphismProperty.of_isPullback (IsPullback.of_hasPullback fV B.toOver.hom) inferInstance
    exact (hU s hs).preimage πB_V
  have hUV_cov : ⨆ i, UV i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, 𝒰.iSup_opensRange, Scheme.Hom.preimage_top]
  have hzV_sec : zV ≫ (X_V ↘ Spec (.of R)) = 𝟙 _ := pullback.lift_fst _ _ _
  have hzV_U : Set.range zV.base ⊆ (UV i₀ : Set X_V) := by
    rintro _ ⟨p, rfl⟩; simp only [SetLike.mem_coe, UV, Scheme.Hom.mem_preimage]
    change (zV ≫ πB_V) p ∈ U i₀
    rw [pullback.lift_snd, Scheme.Hom.comp_apply, Subsingleton.elim (fV.base p) (IsLocalRing.closedPoint L)]
    exact B.zeroPoint_def ▸ hi₀
  have hfinM : ∀ n, Module.Finite R (Cohomology M_V.obj n) := fun n ↦ hfin R X_V M_V.obj n
  obtain ⟨P, qtilde, -, hP, hbc⟩ := exists_finite_projective_complex_h0_eval UV hUV_aff hUV_cov M_V.obj
    (flat_stalk_of_isInvertible M_V) hfinM i₀ zV hzV_sec hzV_U
  let d₀ : P.X 0 →ₗ[R] P.X 1 := (P.d 0 1).hom; let f₀ : R →ₗ[R] P.X 0 := 0
  have hd₀f : d₀ ∘ₗ f₀ = 0 := LinearMap.comp_zero _
  let eBot (S' : Type u) [CommRing S'] [Algebra R S'] :
      (LinearMap.ker (d₀.baseChange S')).map (LinearMap.range (f₀.baseChange S')).mkQ ≃ₗ[S']
        LinearMap.ker (d₀.baseChange S') := by
    have hinj : Function.Injective (LinearMap.range (f₀.baseChange S')).mkQ :=
      LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ, show f₀ = 0 from rfl, LinearMap.baseChange_zero,
        LinearMap.range_zero])
    exact (Submodule.equivMapOfInjective _ hinj (LinearMap.ker (d₀.baseChange S'))).symm
  have hlc : IsLocallyConstant fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
      ((LinearMap.ker (d₀.baseChange p.asIdeal.ResidueField)).map
        (LinearMap.range (f₀.baseChange p.asIdeal.ResidueField)).mkQ) := by
    have heq : (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField
        ((LinearMap.ker (d₀.baseChange p.asIdeal.ResidueField)).map
          (LinearMap.range (f₀.baseChange p.asIdeal.ResidueField)).mkQ)) = fun _ ↦ 1 := funext fun p ↦ by
      let κ := p.asIdeal.ResidueField
      let Xp := pullback (X_V ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R κ)))
      let _ : Xp.Over (Spec (.of κ)) := ⟨pullback.snd _ _⟩
      let zp : Spec (.of κ) ⟶ Xp := pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap R κ)) ≫ zV) (𝟙 _)
        (by simp [hzV_sec])
      obtain ⟨ep, -⟩ := hbc κ Xp (pullback.fst _ _) (IsPullback.of_hasPullback _ _) zp
        (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
      rw [← finrank_fiber_eq_one_of_algClosed (L := L) M_V hfinM hclosed p]
      let eCoh : Γ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R κ))))).obj M_V.obj, ⊤) ≃ₗ[κ]
          Cohomology ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R κ))))).obj M_V.obj) 0 :=
        { (cohomologyZeroLinearEquiv _).symm with
          map_smul' r x := (cohomologyZeroLinearEquiv _).symm.map_smul (baseRingToGlobalSections κ Xp r) x }
      exact ((eBot κ).trans ((extendScalarsKerEquiv P).symm.trans (ep.trans eCoh))).finrank_eq
    rw [heq]; exact IsLocallyConstant.const 1
  have _ : Module.Finite R (P.X 0) := (hP 0).1; have _ : Module.Finite R (P.X 1) := (hP 1).1
  have _ : Module.Projective R (P.X 1) := (hP 1).2
  have hbc_bij (S' : Type u) [CommRing S'] [Algebra R S'] :=
    LinearMap.homologyBaseChange_bijective_of_isLocallyConstant_finrank_fiber_homology S' hd₀f hlc
  have hzVgV : zV ≫ gV = fromV ≫ z₀ := by ext1 <;> simp [zV, gV, hz₀_fst, hz₀_snd, fV, Category.assoc]
  let iso_zV : (Scheme.Modules.pullback zV).obj M_V.obj ≅ 𝟙_ (Spec (.of R)).Modules :=
    (Scheme.Modules.pullbackComp zV gV).app N.obj ≪≫ (Scheme.Modules.pullbackCongr hzVgV).app N.obj ≪≫
      (Scheme.Modules.pullbackComp fromV z₀).symm.app N.obj ≪≫
      (Scheme.Modules.pullback fromV).mapIso ez₀ ≪≫ pullbackObjUnitIso fromV
  let _ : Module R Γ((Scheme.Modules.pullback zV).obj M_V.obj, ⊤) :=
    globalSectionsBaseModule R (Spec (.of R)) ((Scheme.Modules.pullback zV).obj M_V.obj)
  let hinj₀ : Function.Injective (LinearMap.range f₀).mkQ :=
    LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ, show f₀ = 0 from rfl, LinearMap.range_zero])
  let eBot₀ : (LinearMap.ker d₀).map (LinearMap.range f₀).mkQ ≃ₗ[R] LinearMap.ker d₀ :=
    (Submodule.equivMapOfInjective _ hinj₀ (LinearMap.ker d₀)).symm
  let φ : (LinearMap.ker d₀).map (LinearMap.range f₀).mkQ →ₗ[R] R :=
    ((specUnitTopEquiv ((Scheme.Modules.pullback zV).obj M_V.obj) iso_zV).toLinearMap ∘ₗ qtilde).comp
      ((LinearMap.ker d₀).subtype.comp eBot₀.toLinearMap)
  have _ : Module.Finite R (LinearMap.ker d₀) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have _ : Module.Finite R ((LinearMap.ker d₀).map (LinearMap.range f₀).mkQ) := Module.Finite.map _ _
  refine ⟨(LinearMap.ker d₀).map (LinearMap.range f₀).mkQ, inferInstance, inferInstance, inferInstance, φ,
    fun S' _ _ Y _ g H zY hzY hzg ↦ ?_⟩
  let π' := Spec.map (CommRingCat.ofHom (algebraMap R S')); obtain ⟨e_raw, he_raw⟩ := hbc S' Y g H zY hzY hzg
  let e_bc := LinearEquiv.ofBijective (LinearMap.homologyBaseChange S' f₀ d₀) (hbc_bij S')
  let eY := e_bc.trans ((eBot S').trans ((extendScalarsKerEquiv P).symm.trans e_raw))
  let iso_base := (Scheme.Modules.pullbackComp zY g ≪≫ Scheme.Modules.pullbackCongr hzg ≪≫
    (Scheme.Modules.pullbackComp π' zV).symm).app M_V.obj
  let iso_π := (Scheme.Modules.pullback π').mapIso iso_zV ≪≫ pullbackObjUnitIso π'
  let _ : Module S' Γ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj), ⊤) :=
    globalSectionsBaseModule S' (Spec (.of S')) _
  let e_zY := specUnitTopEquiv ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj))
    (iso_base ≪≫ iso_π)
  refine ⟨eY, e_zY, fun t ↦ ?_⟩
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add]; erw [e_zY.map_add]; rw [map_add, map_add, h₁, h₂]
  | tmul s' x =>
    dsimp only [eY, e_bc, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
    have h_val : ((ModuleCat.extendScalarsAlgebraMapIso (S := S') (P.X 0)).hom
        (((eBot S').trans (extendScalarsKerEquiv P).symm)
          (LinearMap.homologyBaseChange S' f₀ d₀ (s' ⊗ₜ[R] x))).1) = s' ⊗ₜ[R] ((eBot₀ x).1) := by
      let y := (eBot₀ x).1
      let w := (eBot S') (LinearMap.homologyBaseChange S' f₀ d₀ (s' ⊗ₜ[R] x))
      have h_eExt : (ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S') (P.X 0)).toLinearEquiv
          ((extendScalarsKerEquiv P).symm w).1 = w.1 :=
        congrArg Subtype.val ((extendScalarsKerEquiv P).apply_symm_apply w)
      rw [LinearEquiv.trans_apply]; erw [h_eExt]
      have hinj' : Function.Injective (LinearMap.range (f₀.baseChange S')).mkQ :=
        LinearMap.ker_eq_bot.mp (by rw [Submodule.ker_mkQ, show f₀ = 0 from rfl, LinearMap.baseChange_zero,
          LinearMap.range_zero])
      refine hinj' ?_
      rw [Submodule.map_equivMapOfInjective_symm_apply _ _ (LinearMap.ker (d₀.baseChange S'))
        (LinearMap.homologyBaseChange S' f₀ d₀ (s' ⊗ₜ[R] x)), LinearMap.coe_homologyBaseChange_tmul]
      change f₀.cokernelBaseChangeEquiv (s' ⊗ₜ[R] x.1) = _
      rw [(Submodule.map_equivMapOfInjective_symm_apply (LinearMap.range f₀).mkQ hinj₀ (LinearMap.ker d₀) x).symm]
      exact f₀.cokernelBaseChangeEquiv_tmul s' y
    have he_eval : e_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M_V.obj) ⊤
        (e_raw (((eBot S').trans (extendScalarsKerEquiv P).symm)
          (LinearMap.homologyBaseChange S' f₀ d₀ (s' ⊗ₜ[R] x))))) =
        s' * algebraMap R S' (φ x) := by
      rw [he_raw, h_val, LinearMap.baseChange_tmul]
      exact specUnitTopEquiv_pullbackSections_eq M_V.obj zV iso_zV g zY hzg s' (qtilde (eBot₀ x).1)
    dsimp only [LinearEquiv.trans_apply] at he_eval
    rw [he_eval, LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_comm]

def dualBaseChangeEquiv {R S' P : Type u} [CommRing R] [CommRing S'] [Algebra R S']
    [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P] :
    S' ⊗[R] P ≃ₗ[S'] (Module.Dual R P →ₗ[R] S') := by
  let h := Module.Finite.exists_comp_eq_id_of_projective R P; let n := h.choose
  let π := h.choose_spec.choose; let ι := h.choose_spec.choose_spec.choose
  have hπι : π.comp ι = LinearMap.id := h.choose_spec.choose_spec.choose_spec.2.2
  let toFun : S' ⊗[R] P →ₗ[S'] (Module.Dual R P →ₗ[R] S') :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun s' :=
          { toFun p :=
              { toFun f := f p • s', map_add' _ _ := by simp [add_smul]
                map_smul' _ _ := by simp [Algebra.smul_def, smul_eq_mul, mul_assoc] }
            map_add' _ _ := LinearMap.ext fun _ ↦ by simp [_root_.map_add, add_smul]
            map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [_root_.map_smul, Algebra.smul_def, smul_eq_mul, mul_assoc] }
        map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add]
        map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_eq_mul] }
  let invFun : (Module.Dual R P →ₗ[R] S') →ₗ[S'] S' ⊗[R] P :=
    { toFun α := ∑ i : Fin n, α (LinearMap.proj i |>.comp ι) ⊗ₜ[R] π (Pi.single i 1)
      map_add' _ _ := by simp [add_tmul, Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Finset.smul_sum, smul_tmul'] }
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · ext α f
    simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, LinearMap.coe_mk, AddHom.coe_mk,
      _root_.map_sum, LinearMap.sum_apply]
    have hsum (i : Fin n) : toFun (α (LinearMap.proj i |>.comp ι) ⊗ₜ[R] π (Pi.single i 1)) f =
        α (f (π (Pi.single i 1)) • (LinearMap.proj i |>.comp ι)) := by
      simp only [toFun, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk]
      exact (α.map_smul _ _).symm
    simp_rw [hsum, ← _root_.map_sum]; congr 1; ext p
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [show (∑ i : Fin n, f (π (Pi.single i 1)) * (ι p) i) = f (π (∑ i : Fin n, (ι p) i • Pi.single i 1)) by
      simp [_root_.map_sum, _root_.map_smul, smul_eq_mul, mul_comm],
      show (∑ i : Fin n, (ι p) i • Pi.single i 1) = ι p from funext fun j ↦ by simp [Pi.single_apply]]
    exact congrArg f (LinearMap.congr_fun hπι p)
  · refine LinearMap.ext fun z ↦ ?_; induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => simp [map_add, hx, hy]
    | tmul s' p =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, invFun, LinearMap.coe_mk, AddHom.coe_mk,
        toFun, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.proj_apply]
      rw [show (∑ i : Fin n, ((ι p) i • s') ⊗ₜ[R] π (Pi.single i 1)) =
          ∑ i : Fin n, s' ⊗ₜ[R] ((ι p) i • π (Pi.single i 1)) from
        Finset.sum_congr rfl fun i _ ↦ TensorProduct.smul_tmul _ _ _,
        ← TensorProduct.tmul_sum,
        show (∑ i : Fin n, (ι p) i • π (Pi.single i 1)) = π (∑ i : Fin n, (ι p) i • Pi.single i 1) by
          simp [_root_.map_sum, _root_.map_smul],
        show (∑ i : Fin n, (ι p) i • Pi.single i 1) = ι p from funext fun j ↦ by simp [Pi.single_apply],
        show π (ι p) = p from LinearMap.congr_fun hπι p]

section MumfordStabilizer
open MonObj
open scoped MonObj

lemma mumfordPicardMap_mul_eq_of_eq_one {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G]
    (L : InvertibleSheaf G.left) {T : Over S} (a b : T ⟶ G)
    (hb : (TauCeti.GroupScheme.mumfordPicardMap L).app (op T) ⟨b⟩ = 1) :
    (TauCeti.GroupScheme.mumfordPicardMap L).app (op T) ⟨a * b⟩ =
      (TauCeti.GroupScheme.mumfordPicardMap L).app (op T) ⟨a⟩ := by
  apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id (p := pullback.fst T.hom G.hom)
    (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)
  let x := LineBundleClass.mk L; let e := LineBundleClass.pullback (toUnit (T ⊗ G) ≫ η[G]).left x
  have hb' : LineBundleClass.pullback ((fst T G ≫ b) * snd T G).left x * e =
      LineBundleClass.pullback (fst T G ≫ b).left x * LineBundleClass.pullback (snd T G).left x := by
    have h := congrArg (RigidifiedLineBundleClass.toLineBundleClass (s :=
      baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) hb
    change RigidifiedLineBundleClass.toLineBundleClass ((TauCeti.GroupScheme.mumfordPicardMap L).app (op T) ⟨b⟩) =
      RigidifiedLineBundleClass.toLineBundleClass (1 : RigidifiedLineBundleClass _) at h
    rwa [TauCeti.GroupScheme.toLineBundleClass_mumfordPicardMap_app,
      RigidifiedLineBundleClass.toLineBundleClass_one, div_mul_eq_mul_div, div_eq_one] at h
  let τ : T ⊗ G ⟶ T ⊗ G := lift (fst T G) ((fst T G ≫ a) * snd T G)
  have h1 : LineBundleClass.pullback ((fst T G ≫ (a * b)) * snd T G).left x * e =
      LineBundleClass.pullback (fst T G ≫ b).left x * LineBundleClass.pullback ((fst T G ≫ a) * snd T G).left x := by
    have hτ_fst : τ ≫ fst T G ≫ b = fst T G ≫ b := by rw [← Category.assoc, lift_fst]
    have hτ_snd : τ ≫ snd T G = (fst T G ≫ a) * snd T G := lift_snd _ _
    have hτ_mul : τ ≫ ((fst T G ≫ b) * snd T G) = (fst T G ≫ (a * b)) * snd T G := by
      rw [MonObj.comp_mul, hτ_fst, hτ_snd, ← _root_.mul_assoc, mul_comm (fst T G ≫ b), ← MonObj.comp_mul]
    have hτ_unit : (τ ≫ toUnit (T ⊗ G)) ≫ η[G] = toUnit (T ⊗ G) ≫ η[G] := by
      rw [Subsingleton.elim (τ ≫ toUnit (T ⊗ G)) (toUnit (T ⊗ G))]
    have h := congrArg (LineBundleClass.pullback τ.left) hb'; dsimp only [e] at h
    simpa only [LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, ← Over.comp_left,
      ← Category.assoc, hτ_mul, hτ_unit, hτ_fst, hτ_snd] using h
  let σ : T ⟶ T ⊗ G := lift (𝟙 T) a
  have h2 : LineBundleClass.pullback (fst T G ≫ (a * b)).left x * e =
      LineBundleClass.pullback (fst T G ≫ b).left x * LineBundleClass.pullback (fst T G ≫ a).left x := by
    have h := congrArg (fun c ↦ LineBundleClass.pullback (fst T G).left (LineBundleClass.pullback σ.left c)) hb'
    dsimp only [e] at h
    have hσ1 : (fst T G ≫ σ) ≫ ((fst T G ≫ b) * snd T G) = fst T G ≫ (a * b) := by
      rw [Category.assoc, MonObj.comp_mul, ← Category.assoc, lift_fst, Category.id_comp, lift_snd, mul_comm b a]
    have hσ2 : ((fst T G ≫ σ) ≫ toUnit (T ⊗ G)) ≫ η[G] = toUnit (T ⊗ G) ≫ η[G] := by
      rw [Subsingleton.elim ((fst T G ≫ σ) ≫ toUnit (T ⊗ G)) (toUnit (T ⊗ G))]
    have hσ3 : ((fst T G ≫ σ) ≫ fst T G) ≫ b = fst T G ≫ b := by simp [σ]
    have hσ4 : (fst T G ≫ σ) ≫ snd T G = fst T G ≫ a := by simp [σ]
    simpa only [LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, ← Over.comp_left,
      ← Category.assoc, hσ1, hσ2, hσ3, hσ4] using h
  rw [TauCeti.GroupScheme.toLineBundleClass_mumfordPicardMap_app,
    TauCeti.GroupScheme.toLineBundleClass_mumfordPicardMap_app]
  apply mul_right_cancel (b := LineBundleClass.pullback (fst T G ≫ (a * b)).left x *
    LineBundleClass.pullback (fst T G ≫ a).left x * LineBundleClass.pullback (snd T G).left x)
  let P_ab := LineBundleClass.pullback ((fst T G ≫ (a * b)) * snd T G).left x
  let Q_ab := LineBundleClass.pullback (fst T G ≫ (a * b)).left x
  let P_a := LineBundleClass.pullback ((fst T G ≫ a) * snd T G).left x
  let Q_a := LineBundleClass.pullback (fst T G ≫ a).left x
  let Q_b := LineBundleClass.pullback (fst T G ≫ b).left x
  let Z := LineBundleClass.pullback (snd T G).left x
  change (P_ab / (Q_ab * Z) * e) * (Q_ab * Q_a * Z) = (P_a / (Q_a * Z) * e) * (Q_ab * Q_a * Z)
  calc (P_ab / (Q_ab * Z) * e) * (Q_ab * Q_a * Z)
      = (P_ab * e) * Q_a * ((Q_ab * Z)⁻¹ * (Q_ab * Z)) := by simp only [div_eq_mul_inv]; ac_rfl
    _ = (Q_b * P_a) * Q_a := by rw [inv_mul_cancel, _root_.mul_one, h1]
    _ = P_a * (Q_ab * e) := by rw [show (Q_b * P_a) * Q_a = P_a * (Q_b * Q_a) by ac_rfl, ← h2]
    _ = (P_a * e) * Q_ab * ((Q_a * Z)⁻¹ * (Q_a * Z)) := by rw [inv_mul_cancel, _root_.mul_one]; ac_rfl
    _ = (P_a / (Q_a * Z) * e) * (Q_ab * Q_a * Z) := by simp only [div_eq_mul_inv]; ac_rfl

lemma mumfordPicardMap_inv_eq_one {S : Scheme.{u}} {G : Over S} [GrpObj G] [IsCommMonObj G]
    (L : InvertibleSheaf G.left) {T : Over S} {a : T ⟶ G}
    (ha : (TauCeti.GroupScheme.mumfordPicardMap L).app (op T) ⟨a⟩ = 1) :
    (TauCeti.GroupScheme.mumfordPicardMap L).app (op T) ⟨(a⁻¹ : T ⟶ G)⟩ = 1 := by
  have h := mumfordPicardMap_mul_eq_of_eq_one L (a⁻¹ : T ⟶ G) a ha
  rw [inv_mul_cancel, TauCeti.GroupScheme.mumfordPicardMap_app_one] at h; exact h.symm

end MumfordStabilizer

end Lib.HilbertModularForms.Geometry.Crystalline
