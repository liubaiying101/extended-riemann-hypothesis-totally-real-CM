module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw2
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.RingTheory.LocalProperties.Fiber

/-!
# Seesaw bijectivity along the zero section and unique affine trivialization
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma seesaw_bij_zV {L R : Type u} [Field L] [IsAlgClosed L] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra L R] [Algebra.FiniteType L R]
    {X_V : Scheme.{u}} [X_V.Over (Spec (.of R))] [IsProper (X_V ↘ Spec (.of R))] [Flat (X_V ↘ Spec (.of R))]
    (M_V : InvertibleSheaf X_V) (zV : Spec (.of R) ⟶ X_V) (hzV_sec : zV ≫ (X_V ↘ Spec (.of R)) = 𝟙 _)
    (hfinM : ∀ n, Module.Finite R (Cohomology M_V.obj n))
    (hclosed_iso : ∀ (p : PrimeSpectrum R), p.asIdeal.IsMaximal →
      let κ := p.asIdeal.ResidueField
      let πp := Spec.map (CommRingCat.ofHom (algebraMap R κ))
      let Xp := pullback (X_V ↘ Spec (.of R)) πp
      let _ : Xp.Over (Spec (.of κ)) := ⟨pullback.snd _ _⟩
      Module.finrank κ (Cohomology ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R)) πp)).obj
        M_V.obj) 0) = 1 ∧
      Nonempty ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R)) πp)).obj M_V.obj ≅ 𝟙_ Xp.Modules))
    (H_d : Type u) [AddCommGroup H_d] [Module R H_d] [Module.Finite R H_d] (φ : H_d →ₗ[R] R)
    (hbc_compat : ∀ (S' : Type u) [CommRing S'] [Algebra R S'] (Y : Scheme.{u}) [Y.Over (Spec (.of S'))]
      (g : Y ⟶ X_V), IsPullback g (Y ↘ Spec (.of S')) (X_V ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R S'))) →
      ∀ (zY : Spec (.of S') ⟶ Y), zY ≫ (Y ↘ Spec (.of S')) = 𝟙 _ →
      ∀ (_hzg : zY ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R S')) ≫ zV),
      ∃ (eY : S' ⊗[R] H_d ≃ₗ[S'] Γ((Scheme.Modules.pullback g).obj M_V.obj, ⊤))
        (e_zY : Γ((Scheme.Modules.pullback zY).obj ((Scheme.Modules.pullback g).obj M_V.obj), ⊤) ≃ₗ[S'] S'),
        ∀ t, e_zY (zY.pullbackSections ((Scheme.Modules.pullback g).obj M_V.obj) ⊤ (eY t)) =
          TensorProduct.AlgebraTensorModule.rid R S' S' ((LinearMap.baseChange S' φ) t)) :
    Function.Bijective (zV.pullbackSections M_V.obj ⊤) := by
  have hclosed (p : PrimeSpectrum R) (hp : p.asIdeal.IsMaximal) := (hclosed_iso p hp).1
  have hsurj_φ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    have _ : Module.Finite R (R ⧸ LinearMap.range φ) := Module.Finite.quotient R (LinearMap.range φ)
    rw [Module.subsingleton_iff_forall_subsingleton_residueField_tensorProduct (R := R)]
    intro p; by_contra hnontriv
    have hsupp := (Module.mem_support_iff_nontrivial_residueField_tensorProduct p).mpr
      (not_subsingleton_iff_nontrivial.mp hnontriv)
    obtain ⟨m, hm, hpm⟩ := p.asIdeal.exists_le_maximal p.isPrime.ne_top
    have hmnon := (Module.mem_support_iff_nontrivial_residueField_tensorProduct ⟨m, hm.isPrime⟩).mp
      (Module.mem_support_mono hpm hsupp)
    let κ := (⟨m, hm.isPrime⟩ : PrimeSpectrum R).asIdeal.ResidueField
    let πm := Spec.map (CommRingCat.ofHom (algebraMap R κ))
    let Xm := pullback (X_V ↘ Spec (.of R)) πm
    let _ : Xm.Over (Spec (.of κ)) := ⟨pullback.snd _ _⟩
    let zm : Spec (.of κ) ⟶ Xm := pullback.lift (πm ≫ zV) (𝟙 _) (by simp [hzV_sec])
    obtain ⟨em, e_zm, hcompat_m⟩ := hbc_compat κ Xm (pullback.fst _ _) (IsPullback.of_hasPullback _ _) zm
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    obtain ⟨_, ⟨iso_Mm⟩⟩ := hclosed_iso ⟨m, hm.isPrime⟩ hm
    let one_m : Γ(𝟙_ Xm.Modules, ⊤) := (1 : Γ(Xm, ⊤))
    let w := iso_Mm.inv.app ⊤ one_m
    have hw_nz : e_zm (zm.pullbackSections _ ⊤ w) ≠ 0 := by
      have hw1 := (zm.pullbackSectionsLE_naturality (M := 𝟙_ Xm.Modules)
        (N := (Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R)) πm)).obj M_V.obj)
        (U := ⊤) (V := ⊤) (hV := zm.preimage_top.ge) iso_Mm.inv one_m).symm
      intro hz
      have hzero : zm.pullbackSectionsLE (𝟙_ Xm.Modules) ⊤ ⊤ zm.preimage_top.ge one_m = 0 := by
        have hz' : zm.pullbackSectionsLE ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R)) πm)).obj M_V.obj)
            ⊤ ⊤ zm.preimage_top.ge w = 0 := by
          rw [Scheme.Hom.pullbackSectionsLE_top]; exact e_zm.injective (by simpa using hz)
        have h1 := congrArg (fun x ↦ (((Scheme.Modules.pullback zm).map iso_Mm.hom).app ⊤).hom x) hz'
        rw [hw1] at h1
        have h2 : (((Scheme.Modules.pullback zm).map iso_Mm.hom).app ⊤).hom
            ((((Scheme.Modules.pullback zm).map iso_Mm.inv).app ⊤).hom
              (zm.pullbackSectionsLE (𝟙_ Xm.Modules) ⊤ ⊤ zm.preimage_top.ge one_m)) =
            zm.pullbackSectionsLE (𝟙_ Xm.Modules) ⊤ ⊤ zm.preimage_top.ge one_m := by
          change (((Scheme.Modules.pullback zm).map iso_Mm.inv).app ⊤ ≫
            ((Scheme.Modules.pullback zm).map iso_Mm.hom).app ⊤).hom _ = _
          rw [← Scheme.Modules.Hom.comp_app, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
            CategoryTheory.Functor.map_id]; rfl
        rw [h2, map_zero] at h1; exact h1
      have h10 : (1 : Γ(Spec (.of κ), ⊤)) = 0 := by
        have h2 := congrArg ((pullbackObjUnitIso zm).hom.app ⊤).hom hzero
        rw [map_zero] at h2
        change ((pullbackObjUnitIso zm).hom.app ⊤).hom
          (zm.pullbackSectionsLE (𝟙_ Xm.Modules) ⊤ ⊤ zm.preimage_top.ge ((1 : Γ(Xm, ⊤)) : Γ(𝟙_ Xm.Modules, ⊤))) = 0 at h2
        rw [pullbackObjUnitIso_hom_app_pullbackSectionsLE, map_one] at h2; exact h2
      exact (one_ne_zero : (1 : κ) ≠ 0) (by simpa using congrArg (Scheme.ΓSpecIso (.of κ)).hom.hom h10)
    obtain ⟨x₀, hx₀⟩ : ∃ x, algebraMap R κ (φ x) ≠ 0 := by
      by_contra h0; push Not at h0
      have hbc0 : LinearMap.baseChange κ φ = 0 := LinearMap.ext fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp [h₁, h₂]
        | tmul c x =>
          rw [LinearMap.baseChange_tmul, ← mul_one (φ x), ← smul_eq_mul, ← TensorProduct.smul_tmul,
            Algebra.smul_def, h0 x, zero_mul, TensorProduct.zero_tmul]; rfl
      have := hcompat_m (em.symm w)
      rw [hbc0, LinearMap.zero_apply, map_zero, em.apply_symm_apply] at this; exact hw_nz this
    exact (not_subsingleton_iff_nontrivial.mpr hmnon) ⟨fun a b ↦ by
      suffices ∀ z : κ ⊗[R] (R ⧸ LinearMap.range φ), z = 0 from (this a).trans (this b).symm
      intro z; induction z using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp [h₁, h₂]
      | tmul c q =>
        induction q using Submodule.Quotient.induction_on with | H r =>
        rw [show c = (c * (algebraMap R κ (φ x₀))⁻¹) * algebraMap R κ (φ x₀) by
          rw [mul_assoc, inv_mul_cancel₀ hx₀, mul_one], mul_comm _ (algebraMap R κ (φ x₀)),
          ← Algebra.smul_def, TensorProduct.smul_tmul]
        have hq0 : φ x₀ • Submodule.Quotient.mk (p := LinearMap.range φ) r = 0 := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← _root_.map_smul,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨r • x₀, rfl⟩
        rw [hq0, TensorProduct.tmul_zero]⟩
  have hinj_φ : Function.Injective φ := by
    obtain ⟨σ, hσ⟩ := φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj_φ)
    have hσ' : ∀ r, φ (σ r) = r := LinearMap.congr_fun hσ
    have _ : Module.Finite R (LinearMap.ker φ) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    let eSplit : H_d ≃ₗ[R] LinearMap.ker φ × R :=
      { toFun x := (⟨x - σ (φ x), by simp [hσ']⟩, φ x)
        invFun p := p.1.1 + σ p.2
        left_inv x := by simp
        right_inv p := by ext <;> simp [hσ']
        map_add' _ _ := by ext <;> simp [sub_add_sub_comm]
        map_smul' r x := by ext <;> simp [smul_sub, -smul_eq_mul] }
    rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
      Module.subsingleton_iff_forall_subsingleton_residueField_tensorProduct (R := R)]
    intro p
    let κ := p.asIdeal.ResidueField
    let πp := Spec.map (CommRingCat.ofHom (algebraMap R κ))
    let Xp := pullback (X_V ↘ Spec (.of R)) πp
    let _ : Xp.Over (Spec (.of κ)) := ⟨pullback.snd _ _⟩
    let zp : Spec (.of κ) ⟶ Xp := pullback.lift (πp ≫ zV) (𝟙 _) (by simp [hzV_sec])
    obtain ⟨ep, -, -⟩ := hbc_compat κ Xp (pullback.fst _ _) (IsPullback.of_hasPullback _ _) zp
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    have hfin_Hd_p : Module.finrank κ (κ ⊗[R] H_d) = 1 := by
      let eCoh : Γ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R)) πp)).obj M_V.obj, ⊤) ≃ₗ[κ]
          Cohomology ((Scheme.Modules.pullback (pullback.fst (X_V ↘ Spec (.of R)) πp)).obj M_V.obj) 0 :=
        { (cohomologyZeroLinearEquiv _).symm with
          map_smul' r x := (cohomologyZeroLinearEquiv _).symm.map_smul (baseRingToGlobalSections κ Xp r) x }
      rw [(ep.trans eCoh).finrank_eq]
      exact finrank_fiber_eq_one_of_algClosed (L := L) M_V hfinM hclosed p
    have hfin_prod : Module.finrank κ (κ ⊗[R] H_d) =
        Module.finrank κ (κ ⊗[R] LinearMap.ker φ) + Module.finrank κ (κ ⊗[R] R) := by
      rw [(eSplit.baseChange R κ _ _).finrank_eq, (TensorProduct.prodRight R κ κ (LinearMap.ker φ) R).finrank_eq,
        Module.finrank_prod]
    have hfin_R_p : Module.finrank κ (κ ⊗[R] R) = 1 := by
      rw [(TensorProduct.AlgebraTensorModule.rid R κ κ).finrank_eq, Module.finrank_self]
    exact Module.finrank_zero_iff.mp (by omega : Module.finrank κ (κ ⊗[R] LinearMap.ker φ) = 0)
  let φ_eq : H_d ≃ₗ[R] R := LinearEquiv.ofBijective φ ⟨hinj_φ, hsurj_φ⟩
  let π_id := Spec.map (CommRingCat.ofHom (algebraMap R R))
  have hπ_id : π_id = 𝟙 (Spec (.of R)) := by
    have h1 : algebraMap R R = RingHom.id R := @Algebra.algebraMap_self R _
    simp only [π_id, h1, CommRingCat.ofHom_id, Spec.map_id]
  have _ : IsIso π_id := by rw [hπ_id]; infer_instance
  obtain ⟨eV, e_zV', hcompat_V⟩ := hbc_compat R X_V (𝟙 X_V)
    (IsPullback.of_horiz_isIso ⟨by rw [show Spec.map (CommRingCat.ofHom (algebraMap R R)) = π_id from rfl, hπ_id]; simp⟩)
    zV hzV_sec (by simp)
  have h1 : Function.Bijective (fun t : R ⊗[R] H_d ↦
      e_zV' (zV.pullbackSections ((Scheme.Modules.pullback (𝟙 X_V)).obj M_V.obj) ⊤ (eV t))) := by
    simp_rw [hcompat_V]
    exact (TensorProduct.AlgebraTensorModule.rid R R R).bijective.comp (φ_eq.baseChange R R _ _).bijective
  have h2 : Function.Bijective (zV.pullbackSections ((Scheme.Modules.pullback (𝟙 X_V)).obj M_V.obj) ⊤) :=
    ⟨fun x y h ↦ by
       obtain ⟨tx, rfl⟩ := eV.surjective x; obtain ⟨ty, rfl⟩ := eV.surjective y
       exact congrArg eV (h1.1 (congrArg e_zV' h)),
     fun y ↦ by obtain ⟨t, ht⟩ := h1.2 (e_zV' y); exact ⟨eV t, e_zV'.injective ht⟩⟩
  have hnat : (fun y ↦ (((Scheme.Modules.pullback zV).map ((Scheme.Modules.pullbackId X_V).hom.app M_V.obj)).app ⊤).hom
      (zV.pullbackSections ((Scheme.Modules.pullback (𝟙 X_V)).obj M_V.obj) ⊤ y)) =
      fun y ↦ zV.pullbackSections M_V.obj ⊤ ((((Scheme.Modules.pullbackId X_V).hom.app M_V.obj).app ⊤).hom y) :=
    funext fun y ↦ zV.pullbackSections_naturality _ ⊤ ((Scheme.Modules.pullbackId X_V).hom.app M_V.obj) y
  have hL : Function.Bijective (fun y ↦ zV.pullbackSections M_V.obj ⊤
      ((((Scheme.Modules.pullbackId X_V).hom.app M_V.obj).app ⊤).hom y)) :=
    hnat ▸ (ConcreteCategory.bijective_of_isIso _).comp h2
  have hId := ConcreteCategory.bijective_of_isIso (((Scheme.Modules.pullbackId X_V).hom.app M_V.obj).app ⊤)
  refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x', rfl⟩ := hId.2 x; obtain ⟨y', rfl⟩ := hId.2 y
    exact congrArg _ (hL.1 h)
  · obtain ⟨x, hx⟩ := hL.2 y; exact ⟨_, hx⟩

private lemma bijective_open_pb {A B : Scheme.{u}} (u : A ⟶ B) [IsOpenImmersion u] (P : B.Modules)
    (W : B.Opens) (hW : u ''ᵁ ⊤ = W) (hle : ⊤ ≤ u ⁻¹ᵁ W) :
    Function.Bijective (u.pullbackSectionsLE P W ⊤ hle) := by
  have hle_top : ⊤ ≤ u ⁻¹ᵁ (u ''ᵁ ⊤) := by rw [u.image_top_eq_opensRange, u.preimage_opensRange]
  have h1 : (u.pullbackSectionsLE P W ⊤ hle : Γ(P, W) → _) =
      u.pullbackSectionsLE P (u ''ᵁ ⊤) ⊤ hle_top ∘ P.presheaf.map (eqToHom hW).op := by
    ext s; exact (u.pullbackSectionsLE_map P W ⊤ hle (eqToHom hW) hle_top s).symm
  have h2 : (u.pullbackSectionsLE P (u ''ᵁ ⊤) ⊤ hle_top : Γ(P, u ''ᵁ ⊤) → _) =
      ((Scheme.Modules.restrictFunctorIsoPullback u).hom.app P).app ⊤ ∘ (P.restrictAppIso u ⊤).inv :=
    funext fun s ↦ (P.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv u ⊤ s).symm
  rw [h1, h2]
  exact ((ConcreteCategory.bijective_of_isIso _).comp (ConcreteCategory.bijective_of_isIso _)).comp
    (ConcreteCategory.bijective_of_isIso _)

lemma seesaw_haff_unique {L : Type u} [Field L] [IsAlgClosed L]
    {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]
    [S.Over (Spec (.of L))] [LocallyOfFiniteType (S ↘ Spec (.of L))] (B : AbelianVariety L)
    (N : InvertibleSheaf (pullback (S ↘ Spec (.of L)) B.toOver.hom))
    (z₀ : S ⟶ pullback (S ↘ Spec (.of L)) B.toOver.hom)
    (hz₀_fst : z₀ ≫ pullback.fst (S ↘ Spec (.of L)) B.toOver.hom = 𝟙 S)
    (hz₀_snd : z₀ ≫ pullback.snd (S ↘ Spec (.of L)) B.toOver.hom = (S ↘ Spec (.of L)) ≫ B.zeroSection)
    (ez₀ : (Scheme.Modules.pullback z₀).obj N.obj ≅ 𝟙_ S.Modules)
    (V : S.affineOpens) :
    let R := Γ(S, V.val)
    let fromV := V.property.fromSpec
    let fV := fromV ≫ (S ↘ Spec (.of L))
    let X_V := pullback fV B.toOver.hom
    let gV : X_V ⟶ pullback (S ↘ Spec (.of L)) B.toOver.hom :=
      pullback.lift (pullback.fst fV B.toOver.hom ≫ fromV) (pullback.snd fV B.toOver.hom)
        (by rw [Category.assoc]; exact pullback.condition)
    let M_V : InvertibleSheaf X_V := (InvertibleSheaf.pullback gV).obj N
    let zV : Spec (.of R) ⟶ X_V := pullback.lift (𝟙 _) (fV ≫ B.zeroSection)
      (by simp [fV, Category.assoc, B.zeroSection_comp_toOver_hom])
    let πS := pullback.fst (S ↘ Spec (.of L)) B.toOver.hom
    Function.Bijective (zV.pullbackSections M_V.obj ⊤) →
    (∀ (p : PrimeSpectrum R), p.asIdeal.IsMaximal →
      let κ := p.asIdeal.ResidueField
      let πp := Spec.map (CommRingCat.ofHom (algebraMap R κ))
      let Xp := pullback (pullback.fst fV B.toOver.hom) πp
      Nonempty ((Scheme.Modules.pullback (pullback.fst (pullback.fst fV B.toOver.hom) πp)).obj M_V.obj ≅
        𝟙_ Xp.Modules) ∧ ∃ (gL : B.toScheme ⟶ Xp), IsIso gL) →
    ∃! s : Γ(N.obj, πS ⁻¹ᵁ V.val),
      ez₀.hom.app V.val (z₀.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) V.val
        (fun x hx ↦ by change (z₀ ≫ πS).base x ∈ V.val; rwa [hz₀_fst]) s) = (1 : Γ(S, V.val)) ∧
      πS ⁻¹ᵁ V.val ≤ N.obj.nonvanishingLocus s := by
  intro R fromV fV X_V gV M_V zV πS hbij_zV hclosed_iso
  have hV_aff : IsAffineOpen V.val := V.property
  have _ : IsOpenImmersion fromV := hV_aff.isOpenImmersion_fromSpec
  have hgV_sq : IsPullback gV (pullback.fst fV B.toOver.hom) πS fromV :=
    IsPullback.of_right (by rw [pullback.lift_snd]; exact (IsPullback.of_hasPullback fV B.toOver.hom).flip)
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback (S ↘ Spec (.of L)) B.toOver.hom).flip
  have _ : IsOpenImmersion gV := MorphismProperty.of_isPullback hgV_sq.flip inferInstance
  have hgV_range : gV ''ᵁ ⊤ = πS ⁻¹ᵁ V.val := by
    rw [gV.image_top_eq_opensRange, ← Scheme.preimage_opensRange_of_isPullback hgV_sq.flip,
      hV_aff.opensRange_fromSpec]
  have hzV_sec : zV ≫ pullback.fst fV B.toOver.hom = 𝟙 _ := pullback.lift_fst _ _ _
  have hzVgV : zV ≫ gV = fromV ≫ z₀ := by ext1 <;> simp [zV, gV, hz₀_fst, hz₀_snd, fV, Category.assoc]
  let hgV_le : ⊤ ≤ gV ⁻¹ᵁ (πS ⁻¹ᵁ V.val) := by
    rw [← hgV_range, gV.image_top_eq_opensRange]; exact gV.preimage_opensRange.ge
  have hbij_gV := bijective_open_pb gV N.obj (πS ⁻¹ᵁ V.val) hgV_range hgV_le
  let hz₀V : V.val ≤ z₀ ⁻¹ᵁ (πS ⁻¹ᵁ V.val) := fun x hx ↦ by change (z₀ ≫ πS).base x ∈ V.val; rwa [hz₀_fst]
  let hfrom_le : ⊤ ≤ fromV ⁻¹ᵁ V.val := fun x _ ↦ by
    have hmem : fromV.base x ∈ fromV.opensRange := ⟨x, rfl⟩
    rw [hV_aff.opensRange_fromSpec] at hmem; exact hmem
  have hbij_from := bijective_open_pb fromV ((Scheme.Modules.pullback z₀).obj N.obj) V.val
    (fromV.image_top_eq_opensRange.trans hV_aff.opensRange_fromSpec) hfrom_le
  let isoC := ((Scheme.Modules.pullbackComp zV gV).app N.obj ≪≫
    (Scheme.Modules.pullbackCongr hzVgV).app N.obj ≪≫
    (Scheme.Modules.pullbackComp fromV z₀).symm.app N.obj)
  have hcomm (s : Γ(N.obj, πS ⁻¹ᵁ V.val)) :
      fromV.pullbackSectionsLE ((Scheme.Modules.pullback z₀).obj N.obj) V.val ⊤ hfrom_le
        (z₀.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) V.val hz₀V s) =
      (isoC.hom.app ⊤).hom (zV.pullbackSectionsLE M_V.obj ⊤ ⊤ zV.preimage_top.ge
        (gV.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) ⊤ hgV_le s)) := by
    symm
    change ((Scheme.Modules.pullbackComp fromV z₀).inv.app N.obj).app ⊤
      (((Scheme.Modules.pullbackCongr hzVgV).hom.app N.obj).app ⊤
        (((Scheme.Modules.pullbackComp zV gV).hom.app N.obj).app ⊤
          (zV.pullbackSectionsLE ((Scheme.Modules.pullback gV).obj N.obj) ⊤ ⊤ zV.preimage_top.ge
            (gV.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) ⊤ hgV_le s)))) = _
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom (g := gV) (M := N.obj) (U := πS ⁻¹ᵁ V.val) (V := ⊤)
        (hV := hgV_le) (f := zV) (W := ⊤) zV.preimage_top.ge s,
      Scheme.Hom.pullbackSectionsLE_congr (g := zV ≫ gV) (M := N.obj) (U := πS ⁻¹ᵁ V.val) (V := ⊤)
        (hV := zV.preimage_top.ge.trans (Set.preimage_mono hgV_le)) (g' := fromV ≫ z₀) hzVgV s,
      Scheme.Hom.pullbackSectionsLE_comp (g := z₀) (M := N.obj) (U := πS ⁻¹ᵁ V.val) (V := V.val)
        (hV := hz₀V) (f := fromV) (W := ⊤) hfrom_le s]
  have hbij_z₀ : Function.Bijective (z₀.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) V.val hz₀V) := by
    have hbij_zV_le : Function.Bijective (zV.pullbackSectionsLE M_V.obj ⊤ ⊤ zV.preimage_top.ge) := by
      rw [show ⇑(zV.pullbackSectionsLE M_V.obj ⊤ ⊤ zV.preimage_top.ge) = ⇑(zV.pullbackSections M_V.obj ⊤) from
        funext fun s ↦ Scheme.Hom.pullbackSectionsLE_top zV M_V.obj s]
      exact hbij_zV
    have hR : Function.Bijective (⇑(fromV.pullbackSectionsLE ((Scheme.Modules.pullback z₀).obj N.obj) V.val ⊤ hfrom_le) ∘
        ⇑(z₀.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) V.val hz₀V)) := by
      rw [show (⇑(fromV.pullbackSectionsLE ((Scheme.Modules.pullback z₀).obj N.obj) V.val ⊤ hfrom_le) ∘
        ⇑(z₀.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) V.val hz₀V)) =
        (⇑(isoC.hom.app ⊤) ∘ ⇑(zV.pullbackSectionsLE M_V.obj ⊤ ⊤ zV.preimage_top.ge) ∘
        ⇑(gV.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) ⊤ hgV_le)) from funext hcomm]
      exact (ConcreteCategory.bijective_of_isIso (isoC.hom.app ⊤)).comp (hbij_zV_le.comp hbij_gV)
    exact ⟨fun _ _ h ↦ hR.1 (by dsimp; rw [h]),
      fun y ↦ by obtain ⟨s, hs'⟩ := hR.2 (fromV.pullbackSectionsLE _ V.val ⊤ hfrom_le y); exact ⟨s, hbij_from.1 hs'⟩⟩
  obtain ⟨s, hs, huniq⟩ := (Equiv.ofBijective _ ((ConcreteCategory.bijective_of_isIso
    (ez₀.hom.app V.val)).comp hbij_z₀)).bijective.existsUnique (1 : Γ(S, V.val))
  refine ⟨s, ⟨hs, ?_⟩, fun t ht ↦ huniq t ht.1⟩
  let s_V : Γ(M_V.obj, ⊤) := gV.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) ⊤ hgV_le s
  suffices htop : M_V.obj.nonvanishingLocus s_V = ⊤ by
    have hsV_eq : M_V.obj.nonvanishingLocus s_V = gV ⁻¹ᵁ N.obj.nonvanishingLocus s := by
      change ((Scheme.Modules.pullback gV).obj N.obj).nonvanishingLocus
        (gV.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) ⊤ hgV_le s) = _
      rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
    intro x hx
    obtain ⟨y, hy⟩ : x ∈ gV.opensRange := by rw [← gV.image_top_eq_opensRange, hgV_range]; exact hx
    have hy_loc : y ∈ M_V.obj.nonvanishingLocus s_V := (SetLike.ext_iff.mp htop y).mpr trivial
    rw [hsV_eq, Scheme.Hom.mem_preimage, hy] at hy_loc; exact hy_loc
  by_contra hnt
  have hZ_ne : ((M_V.obj.nonvanishingLocus s_V : Set X_V)ᶜ).Nonempty := by
    rw [Set.ne_empty_iff_nonempty.symm, ne_eq, Set.compl_empty_iff]; intro h; exact hnt (SetLike.coe_injective (by simp [h]))
  have _ : UniversallyClosed (pullback.fst fV B.toOver.hom) := inferInstance
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp ((Scheme.Hom.isClosedMap
    (pullback.fst fV B.toOver.hom)) _ (M_V.obj.nonvanishingLocus s_V).isOpen.isClosed_compl)
  have hI_ne : I ≠ ⊤ := by
    obtain ⟨y, hy⟩ := hZ_ne
    exact ne_top_of_le_ne_top ((pullback.fst fV B.toOver.hom).base y).isPrime.ne_top
      ((PrimeSpectrum.mem_zeroLocus _ _).mp (hI ▸ Set.mem_image_of_mem _ hy))
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI_ne
  obtain ⟨y, hyZ, hy_eq⟩ := show ⟨m, hm.isPrime⟩ ∈ (pullback.fst fV B.toOver.hom).base ''
      (M_V.obj.nonvanishingLocus s_V : Set X_V)ᶜ from hI ▸ (PrimeSpectrum.mem_zeroLocus _ _).mpr hIm
  let κ := (⟨m, hm.isPrime⟩ : PrimeSpectrum R).asIdeal.ResidueField; let πm := Spec.map (CommRingCat.ofHom (algebraMap R κ))
  let Xm := pullback (pullback.fst fV B.toOver.hom) πm; let _ : Xm.Over (Spec (.of κ)) := ⟨pullback.snd _ _⟩
  let π_m := pullback.fst (pullback.fst fV B.toOver.hom) πm
  obtain ⟨⟨iso_Xm⟩, gL, hIso_gL⟩ := hclosed_iso ⟨m, hm.isPrime⟩ hm
  have hm_range : ⟨m, hm.isPrime⟩ ∈ Set.range πm.base := by
    refine ⟨IsLocalRing.closedPoint κ, PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)⟩
    have hbot : (IsLocalRing.closedPoint κ).asIdeal = ⊥ := eq_bot_iff.mpr fun a ha ↦ by_contra fun h ↦
      (IsLocalRing.closedPoint κ).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_ne_zero.mpr h))
    change x ∈ Ideal.comap (algebraMap R κ) (IsLocalRing.closedPoint κ).asIdeal ↔ x ∈ m
    rw [Ideal.mem_comap, hbot, Ideal.mem_bot, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  obtain ⟨xm, hxm⟩ := show y ∈ Set.range π_m.base by
    rw [Scheme.Pullback.range_fst (pullback.fst fV B.toOver.hom) πm]
    exact Set.mem_preimage.mpr (by simpa [hy_eq] using hm_range)
  let s_m₀ := (iso_Xm.hom.app ⊤).hom (π_m.pullbackSectionsLE M_V.obj ⊤ ⊤ π_m.preimage_top.ge s_V)
  have hxm_not : xm ∉ (𝟙_ Xm.Modules).nonvanishingLocus s_m₀ := by
    have _ := ((InvertibleSheaf.pullback π_m).obj M_V).property
    dsimp only [s_m₀]; rw [Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE,
      top_inf_eq, Scheme.Hom.mem_preimage]; dsimp only [π_m]; rw [hxm]; exact hyZ
  let s_m' : Γ(Xm, ⊤) := s_m₀; have hnot_unit : ¬ IsUnit s_m' := fun hu ↦ hxm_not (by
    rw [show (𝟙_ Xm.Modules).nonvanishingLocus s_m₀ = Xm.basicOpen s_m' from Scheme.Modules.nonvanishingLocus_unit s_m',
      Xm.basicOpen_of_isUnit hu]; trivial)
  let _ : B.toScheme.Over (Spec (.of L)) := ⟨B.toOver.hom⟩
  have _ : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper; have _ : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
  have hfld_B := (RingEquiv.ofBijective _ (Scheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral L
    (X := B.toScheme))).symm.isField (Field.toIsField L)
  have hfld_Xm := (show Γ(Xm, ⊤) ≃+* Γ(B.toScheme, ⊤) from
    (Scheme.Γ.mapIso (asIso gL).op).commRingCatIsoToRingEquiv).isField hfld_B
  have hs_m_zero : s_m₀ = 0 := by by_contra hnz; let _ := hfld_Xm.toField; exact hnot_unit (isUnit_iff_ne_zero.mpr hnz)
  let zm : Spec (.of κ) ⟶ Xm := pullback.lift (πm ≫ zV) (𝟙 _) (by simp [hzV_sec])
  have hzm_zero : zm.pullbackSectionsLE _ ⊤ ⊤ zm.preimage_top.ge (π_m.pullbackSectionsLE M_V.obj ⊤ ⊤ π_m.preimage_top.ge s_V) = 0 := by
    rw [(ConcreteCategory.bijective_of_isIso (iso_Xm.hom.app ⊤)).1 (hs_m_zero.trans (map_zero _).symm), map_zero]
  let _ : Spec (.of R) |>.Over (Spec (.of R)) := ⟨𝟙 _⟩; let iso_zV : (Scheme.Modules.pullback zV).obj M_V.obj ≅ 𝟙_ (Spec (.of R)).Modules :=
    isoC ≪≫ (Scheme.Modules.pullback fromV).mapIso ez₀ ≪≫ pullbackObjUnitIso fromV
  have h_zV_one : (iso_zV.hom.app ⊤).hom (zV.pullbackSectionsLE M_V.obj ⊤ ⊤ zV.preimage_top.ge s_V) =
      ((1 : Γ(Spec (.of R), ⊤)) : Γ(𝟙_ (Spec (.of R)).Modules, ⊤)) := by
    change ((pullbackObjUnitIso fromV).hom.app ⊤).hom ((((Scheme.Modules.pullback fromV).map ez₀.hom).app ⊤).hom
      ((isoC.hom.app ⊤).hom (zV.pullbackSectionsLE M_V.obj ⊤ ⊤ zV.preimage_top.ge s_V))) = _
    rw [← hcomm s, fromV.pullbackSectionsLE_naturality (M := (Scheme.Modules.pullback z₀).obj N.obj)
      (N := 𝟙_ S.Modules) (U := V.val) (V := ⊤) (hV := hfrom_le) (φ := ez₀.hom) _]
    have hs' : ez₀.hom.app V.val (z₀.pullbackSectionsLE N.obj (πS ⁻¹ᵁ V.val) V.val hz₀V s) = (1 : Γ(S, V.val)) := hs
    change ((pullbackObjUnitIso fromV).hom.app ⊤).hom (fromV.pullbackSectionsLE (𝟙_ S.Modules) V.val ⊤ hfrom_le
      ((ez₀.hom.app V.val _ : Γ(S, V.val)) : Γ(𝟙_ S.Modules, V.val))) = _
    rw [hs', pullbackObjUnitIso_hom_app_pullbackSectionsLE, map_one]
  let isoM := (Scheme.Modules.pullbackComp zm π_m).app M_V.obj ≪≫
    (Scheme.Modules.pullbackCongr (pullback.lift_fst (πm ≫ zV) (𝟙 _) (by simp [hzV_sec]))).app M_V.obj ≪≫
    (Scheme.Modules.pullbackComp πm zV).symm.app M_V.obj ≪≫ (Scheme.Modules.pullback πm).mapIso iso_zV ≪≫ pullbackObjUnitIso πm
  have h_isoM : (isoM.hom.app ⊤).hom (zm.pullbackSectionsLE _ ⊤ ⊤ zm.preimage_top.ge
      (π_m.pullbackSectionsLE M_V.obj ⊤ ⊤ π_m.preimage_top.ge s_V)) =
      ((pullbackObjUnitIso πm).hom.app ⊤).hom ((((Scheme.Modules.pullback πm).map iso_zV.hom).app ⊤).hom
        (πm.pullbackSectionsLE ((Scheme.Modules.pullback zV).obj M_V.obj) ⊤ ⊤ πm.preimage_top.ge
          (zV.pullbackSectionsLE M_V.obj ⊤ ⊤ zV.preimage_top.ge s_V))) := by
    change ((pullbackObjUnitIso πm).hom.app ⊤).hom ((((Scheme.Modules.pullback πm).map iso_zV.hom).app ⊤).hom
      (((Scheme.Modules.pullbackComp πm zV).inv.app M_V.obj).app ⊤
        (((Scheme.Modules.pullbackCongr (pullback.lift_fst (πm ≫ zV) (𝟙 _) (by simp [hzV_sec]))).hom.app M_V.obj).app ⊤
          (((Scheme.Modules.pullbackComp zm π_m).hom.app M_V.obj).app ⊤
            (zm.pullbackSectionsLE ((Scheme.Modules.pullback π_m).obj M_V.obj) ⊤ ⊤ zm.preimage_top.ge
              (π_m.pullbackSectionsLE M_V.obj ⊤ ⊤ π_m.preimage_top.ge s_V)))))) = _
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom (g := π_m) (M := M_V.obj) (U := ⊤) (V := ⊤)
        (hV := π_m.preimage_top.ge) (f := zm) (W := ⊤) zm.preimage_top.ge s_V,
      Scheme.Hom.pullbackSectionsLE_congr (g := zm ≫ π_m) (M := M_V.obj) (U := ⊤) (V := ⊤)
        (hV := zm.preimage_top.ge.trans (Set.preimage_mono π_m.preimage_top.ge)) (g' := πm ≫ zV)
        (pullback.lift_fst (πm ≫ zV) (𝟙 _) (by simp [hzV_sec])) s_V,
      Scheme.Hom.pullbackSectionsLE_comp (g := zV) (M := M_V.obj) (U := ⊤) (V := ⊤)
        (hV := zV.preimage_top.ge) (f := πm) (W := ⊤) πm.preimage_top.ge s_V]
  have h1 := congrArg (isoM.hom.app ⊤).hom hzm_zero
  rw [map_zero, h_isoM, πm.pullbackSectionsLE_naturality (M := (Scheme.Modules.pullback zV).obj M_V.obj)
    (N := 𝟙_ (Spec (.of R)).Modules) (U := ⊤) (V := ⊤) (hV := πm.preimage_top.ge) (φ := iso_zV.hom) _,
    h_zV_one, pullbackObjUnitIso_hom_app_pullbackSectionsLE, map_one] at h1
  have h1' : (1 : Γ(Spec (.of κ), ⊤)) = 0 := h1
  have h01 := congrArg (Scheme.ΓSpecIso (.of κ)).hom.hom h1'
  rw [map_one, map_zero] at h01; exact one_ne_zero h01

end Lib.HilbertModularForms.Geometry.Crystalline