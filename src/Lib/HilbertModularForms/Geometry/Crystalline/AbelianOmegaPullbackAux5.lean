module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianHodgeOmega
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux3
public import Lib.HilbertModularForms.Geometry.Crystalline.CechColHelpers
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux1
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux4
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Auxiliary Lemmas for AbelianOmegaPullback (Part 5)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma extDerivGlobal_abelian_eq_zero (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R)))
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    (hIso : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      Nonempty (A.toScheme.relativeDifferentials R ≅
        (Scheme.Modules.pullback A.toOver.hom).obj (abelianHodgeSheaf R A)))
    (ω : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      Γ(TauCeti.AlgebraicGeometry.differentialForms R (A.toScheme ↘ Spec (.of R)) 1, ⊤)) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    extDerivGlobal R A.toScheme ω = 0 := by
  let X := A.toScheme; let π := A.toOver.hom
  let _ : X.Over (Spec (.of R)) := ⟨π⟩
  have : π.IsOver (Spec (.of R)) := ⟨by
    change π ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) = π; simp⟩
  have : IsIso π.appTop := isIso_appTop_abelian_of_h0 A h0
  have : IsIso (X ↘ Spec (.of R)).appTop := ‹IsIso π.appTop›
  let P := (A.prod A).toScheme; let πP := (A.prod A).toOver.hom
  let _ : P.Over (Spec (.of R)) := ⟨πP⟩
  have : πP.IsOver (Spec (.of R)) := ⟨by
    change πP ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) = πP; simp⟩
  let p₁ : P ⟶ X := pullback.fst π π
  let p₂ : P ⟶ X := pullback.snd π π
  let m : P ⟶ X := μ[A.toOver].left
  have hp₁ : p₁ ≫ π = πP := rfl
  have hp₂ : p₂ ≫ π = πP := pullback.condition.symm
  have hm : m ≫ π = πP := Over.w μ[A.toOver]
  have hp₁' : p₁ ≫ (X ↘ Spec (.of R)) = (P ↘ Spec (.of R)) := hp₁
  have hp₂' : p₂ ≫ (X ↘ Spec (.of R)) = (P ↘ Spec (.of R)) := hp₂
  have hm' : m ≫ (X ↘ Spec (.of R)) = (P ↘ Spec (.of R)) := hm
  have : p₁.IsOver (Spec (.of R)) := ⟨hp₁⟩
  have : p₂.IsOver (Spec (.of R)) := ⟨hp₂⟩
  have : m.IsOver (Spec (.of R)) := ⟨hm⟩
  have : IsProper π := A.isProper
  have : QuasiCompact π := inferInstance
  have : QuasiSeparated π := inferInstance
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated π
  have : Smooth π := A.smooth
  have : Flat π := inferInstance
  have : IsIso p₁.appTop :=
    TauCeti.AlgebraicGeometry.isIso_appTop_of_isPullback_of_flat (IsPullback.of_hasPullback π π).flip
  have : IsIso πP.appTop := by rw [← hp₁, Scheme.Hom.comp_appTop]; infer_instance
  have : IsIso (P ↘ Spec (.of R)).appTop := ‹IsIso πP.appTop›
  let i₁ : X ⟶ P := (lift (𝟙 A.toOver) (toUnit A.toOver ≫ η[A.toOver])).left
  let i₂ : X ⟶ P := (lift (toUnit A.toOver ≫ η[A.toOver]) (𝟙 A.toOver)).left
  have : i₁.IsOver (Spec (.of R)) := ⟨Over.w _⟩
  have : i₂.IsOver (Spec (.of R)) := ⟨Over.w _⟩
  have hi₁₁ : i₁ ≫ p₁ = 𝟙 X := by
    change ((lift (𝟙 A.toOver) (toUnit A.toOver ≫ η[A.toOver])) ≫ fst A.toOver A.toOver).left = _; simp; rfl
  have hi₁₂ : i₁ ≫ p₂ = π ≫ A.zeroSection := by
    change ((lift (𝟙 A.toOver) (toUnit A.toOver ≫ η[A.toOver])) ≫ snd A.toOver A.toOver).left = _
    simp [AbelianScheme.zeroSection]; rfl
  have hi₁m : i₁ ≫ m = 𝟙 X := by
    change ((lift (𝟙 A.toOver) (toUnit A.toOver ≫ η[A.toOver])) ≫ μ[A.toOver]).left = _; simp; rfl
  have hi₂₁ : i₂ ≫ p₁ = π ≫ A.zeroSection := by
    change ((lift (toUnit A.toOver ≫ η[A.toOver]) (𝟙 A.toOver)) ≫ fst A.toOver A.toOver).left = _
    simp [AbelianScheme.zeroSection]; rfl
  have hi₂₂ : i₂ ≫ p₂ = 𝟙 X := by
    change ((lift (toUnit A.toOver ≫ η[A.toOver]) (𝟙 A.toOver)) ≫ snd A.toOver A.toOver).left = _; simp; rfl
  have hi₂m : i₂ ≫ m = 𝟙 X := by
    change ((lift (toUnit A.toOver ≫ η[A.toOver]) (𝟙 A.toOver)) ≫ μ[A.toOver]).left = _; simp; rfl
  have : Smooth (X ↘ Spec (.of R)) := A.smooth
  let E : FiniteLocallyFreeSheaf (Spec (.of R)) :=
    (FiniteLocallyFreeSheaf.pullback A.zeroSection).obj (FiniteLocallyFreeSheaf.relativeDifferentials R X)
  let N₀ : ModuleCat.{u} R := moduleSpecΓFunctor.obj E.obj
  obtain ⟨_, _⟩ := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E
  have hE : E.obj = abelianHodgeSheaf R A :=
    (FiniteLocallyFreeSheaf.pullback_obj_obj _ _).trans
      (congrArg _ (FiniteLocallyFreeSheaf.relativeDifferentials_obj R X))
  have hQC : E.obj.IsQuasicoherent := inferInstanceAs E.obj.IsQuasicoherent
  have hIsoCounit : IsIso ((tilde.adjunction (R := .of R)).counit.app E.obj) :=
    @Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _ E.obj hQC
  let N₂ : ModuleCat.{u} R := N₀ ⊞ N₀
  let M₁ := tilde (R := .of R) N₀
  let M₂ := tilde (R := .of R) N₂
  let eN2 : (N₀ × N₀) ≃ₗ[R] N₂ :=
    { toFun p := (biprod.inl : N₀ ⟶ N₂) p.1 + (biprod.inr : N₀ ⟶ N₂) p.2
      invFun x := ((biprod.fst : N₂ ⟶ N₀) x, (biprod.snd : N₂ ⟶ N₀) x)
      left_inv p := by
        ext <;> simp only [← ConcreteCategory.comp_apply, _root_.map_add,
          biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
          ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
          add_zero, zero_add]
      right_inv x := by
        change ((biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr : N₂ ⟶ N₂) x) = x
        rw [biprod.total]; rfl
      map_add' p q := by simp [_root_.map_add, add_add_add_comm]
      map_smul' r p := by simp [_root_.map_smul, smul_add] }
  let _ : Module.Finite R N₂ := Module.Finite.equiv eN2
  let _ : Module.Projective R N₂ := Module.Projective.of_equiv' eN2
  let eA : (Scheme.Modules.pullback π).obj M₁ ≅ X.relativeDifferentials R :=
    (Scheme.Modules.pullback π).mapIso (@asIso _ _ _ _ _ hIsoCounit) ≪≫
      (Scheme.Modules.pullback π).mapIso (eqToIso hE) ≪≫
      hIso.some.symm
  let FπP := Scheme.Modules.pullback πP
  have := isIso_biprodDesc_cotangentMap_prod R A
  let leg (g : P ⟶ X) (hg : g ≫ π = πP) :
      FπP.obj M₁ ≅ (Scheme.Modules.pullback g).obj (X.relativeDifferentials R) :=
    (Scheme.Modules.pullbackCongr hg.symm).app M₁ ≪≫ ((Scheme.Modules.pullbackComp g π).app M₁).symm ≪≫
      (Scheme.Modules.pullback g).mapIso eA
  let eP : FπP.obj M₂ ≅ P.relativeDifferentials R :=
    FπP.mapIso (functorBiprodIso (tilde.functor (.of R)) N₀ N₀).symm ≪≫
      (functorBiprodIso FπP M₁ M₁).symm ≪≫
      biprod.mapIso (leg p₁ hp₁) (leg p₂ hp₂) ≪≫
      asIso (biprod.desc (cotangentMap R p₁) (cotangentMap R p₂))
  let Φ (g : P ⟶ X) [g.IsOver (Spec (.of R))] (hg : g ≫ π = πP) : FπP.obj M₁ ⟶ FπP.obj M₂ :=
    (leg g hg).hom ≫ cotangentMap R g ≫ eP.inv
  have heP : eP.hom = FπP.map (functorBiprodIso (tilde.functor (.of R)) N₀ N₀).inv ≫
      (functorBiprodIso FπP M₁ M₁).inv ≫
      biprod.map (leg p₁ hp₁).hom (leg p₂ hp₂).hom ≫
      biprod.desc (cotangentMap R p₁) (cotangentMap R p₂) := rfl
  have hΦ₁ : Φ p₁ hp₁ = FπP.map (tilde.map (biprod.inl : N₀ ⟶ N₂)) := by
    change (leg p₁ hp₁).hom ≫ cotangentMap R p₁ ≫ eP.inv =
      FπP.map ((tilde.functor (.of R)).map (biprod.inl : N₀ ⟶ N₂))
    erw [← Category.assoc, Iso.comp_inv_eq]
    erw [heP, ← FπP.map_comp_assoc, functorBiprodIso_inv_inl,
      ← Category.assoc _ (functorBiprodIso FπP M₁ M₁).inv,
      functorBiprodIso_inv_inl, biprod.inl_map_assoc, biprod.inl_desc]; rfl
  have hΦ₂ : Φ p₂ hp₂ = FπP.map (tilde.map (biprod.inr : N₀ ⟶ N₂)) := by
    change (leg p₂ hp₂).hom ≫ cotangentMap R p₂ ≫ eP.inv =
      FπP.map ((tilde.functor (.of R)).map (biprod.inr : N₀ ⟶ N₂))
    erw [← Category.assoc, Iso.comp_inv_eq]
    erw [heP, ← FπP.map_comp_assoc, functorBiprodIso_inv_inr,
      ← Category.assoc _ (functorBiprodIso FπP M₁ M₁).inv,
      functorBiprodIso_inv_inr, biprod.inr_map_assoc, biprod.inr_desc]; rfl
  let eOneA := (pullbackSectionsTildeEquiv π N₀).trans
    ((isoLinearEquivTop X eA).trans (isoLinearEquivTop X (TauCeti.AlgebraicGeometry.differentialFormsOneIso R X).symm))
  let eOneP := (pullbackSectionsTildeEquiv πP N₂).trans
    ((isoLinearEquivTop P eP).trans (isoLinearEquivTop P (TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).symm))
  have hΦ_top (g : P ⟶ X) [g.IsOver (Spec (.of R))] (hg : g ≫ π = πP) (s₁ : Γ(M₁, ⊤)) :
      ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).inv.app ⊤)
        (((Φ g hg ≫ eP.hom).app ⊤) (πP.pullbackSectionsLE M₁ ⊤ ⊤ πP.preimage_top.ge s₁)) =
      TauCeti.AlgebraicGeometry.differentialFormsPullback R g 1 (eOneA s₁) := by
    have hΦeP : Φ g hg ≫ eP.hom = (leg g hg).hom ≫ cotangentMap R g := by
      dsimp [Φ]; rw [Category.assoc, Category.assoc, eP.inv_hom_id, Category.comp_id]
    rw [hΦeP]
    dsimp [leg]
    have h1 := Scheme.Hom.pullbackSectionsLE_congr πP M₁ ⊤ ⊤ πP.preimage_top.ge hg.symm s₁
    have h2 := Scheme.Hom.pullbackSectionsLE_comp π M₁ ⊤ g ⊤ π.preimage_top.ge g.preimage_top.ge s₁
    erw [h1, h2,
      Scheme.Hom.pullbackSectionsLE_naturality g _ ⊤ ⊤ g.preimage_top.ge eA.hom]
    have h5 : (TauCeti.AlgebraicGeometry.differentialFormsOneIso R X).hom.app ⊤ (eOneA s₁) =
        eA.hom.app ⊤ (π.pullbackSectionsLE M₁ ⊤ ⊤ π.preimage_top.ge s₁) := by
      change ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R X).inv ≫
        (TauCeti.AlgebraicGeometry.differentialFormsOneIso R X).hom).app ⊤ _ = _
      rw [(TauCeti.AlgebraicGeometry.differentialFormsOneIso R X).inv_hom_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]; rfl
    rw [← h5, ← Scheme.Hom.pullbackSectionsLE_naturality g _ ⊤ ⊤ g.preimage_top.ge
      (TauCeti.AlgebraicGeometry.differentialFormsOneIso R X).hom (eOneA s₁)]
    have h6 : (cotangentMap R g).app ⊤ (((Scheme.Modules.pullback g).map
        (TauCeti.AlgebraicGeometry.differentialFormsOneIso R X).hom).app ⊤
          (g.pullbackSectionsLE _ ⊤ ⊤ g.preimage_top.ge (eOneA s₁))) =
        ((TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1 ≫
          (TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).hom).app ⊤)
          (g.pullbackSectionsLE _ ⊤ ⊤ g.preimage_top.ge (eOneA s₁)) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        ← TauCeti.AlgebraicGeometry.differentialFormsPullbackHom_one R g]
    rw [h6, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      (TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply,
      Scheme.Hom.pullbackSectionsLE_top]
    exact (TauCeti.AlgebraicGeometry.differentialFormsPullback_apply R g 1 (eOneA s₁)).symm
  have : A.zeroSection.IsOver (Spec (.of R)) := ⟨by
    erw [A.zeroSection_comp_toOver_hom]
    change 𝟙 _ = Spec.map (CommRingCat.ofHom (algebraMap R R)); simp⟩
  have : (π ≫ A.zeroSection).IsOver (Spec (.of R)) := ⟨by
    erw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id]; rfl⟩
  have hzero_pull (α : Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1, ⊤)) :
      TauCeti.AlgebraicGeometry.differentialFormsPullback R (π ≫ A.zeroSection) 1 α = 0 := by
    rw [TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply]
    have hz : TauCeti.AlgebraicGeometry.differentialFormsPullback R A.zeroSection 1 α = 0 := by
      have hid := ConcreteCategory.congr_hom (congrArg (fun φ :
          (Spec (.of R)).relativeDifferentials R ⟶ (Spec (.of R)).relativeDifferentials R ↦ φ.app ⊤)
        ((isZero_relativeDifferentials_spec R).eq_of_src (𝟙 _) 0))
        ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R (Spec (.of R))).hom.app ⊤
          (TauCeti.AlgebraicGeometry.differentialFormsPullback R A.zeroSection 1 α))
      simp only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply, Scheme.Modules.Hom.zero_app] at hid
      exact (ConcreteCategory.bijective_of_isIso
          ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R (Spec (.of R))).hom.app ⊤)).1
        (by erw [hid]; exact ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R (Spec (.of R))).hom.app ⊤).hom.map_zero.symm)
    rw [hz, _root_.map_zero]
  have hm_one (ω' : Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1, ⊤)) :
      TauCeti.AlgebraicGeometry.differentialFormsPullback R m 1 ω' =
        TauCeti.AlgebraicGeometry.differentialFormsPullback R p₁ 1 ω' +
        TauCeti.AlgebraicGeometry.differentialFormsPullback R p₂ 1 ω' := by
    let z := TauCeti.AlgebraicGeometry.differentialFormsPullback R m 1 ω' -
      TauCeti.AlgebraicGeometry.differentialFormsPullback R p₁ 1 ω' -
      TauCeti.AlgebraicGeometry.differentialFormsPullback R p₂ 1 ω'
    let c := eOneP.symm z
    let c₁ := (tilde.map (biprod.fst : N₀ ⊞ N₀ ⟶ N₀)).app ⊤ c
    let c₂ := (tilde.map (biprod.snd : N₀ ⊞ N₀ ⟶ N₀)).app ⊤ c
    have hc : c = (tilde.map (biprod.inl : N₀ ⟶ N₀ ⊞ N₀)).app ⊤ c₁ +
        (tilde.map (biprod.inr : N₀ ⟶ N₀ ⊞ N₀)).app ⊤ c₂ := by
      have hmap := congrArg (fun f : N₀ ⊞ N₀ ⟶ N₀ ⊞ N₀ ↦ (tilde.map (R := .of R) f).app ⊤ c) biprod.total
      change (((tilde.functor (.of R)).map _).app ⊤) c = (((tilde.functor (.of R)).map _).app ⊤) c at hmap
      rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at hmap
      erw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply,
        Scheme.Modules.Hom.add_app, AddMonoidHom.add_apply,
        Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hmap
      exact hmap.symm
    have hproj1 (g : P ⟶ X) [g.IsOver (Spec (.of R))] (hg : g ≫ π = πP) (f : N₀ ⟶ N₀ ⊞ N₀)
        (hf : Φ g hg = FπP.map (tilde.map f)) (s₁ : Γ(M₁, ⊤)) :
        eOneP ((tilde.map f).app ⊤ s₁) = TauCeti.AlgebraicGeometry.differentialFormsPullback R g 1 (eOneA s₁) := by
      rw [← hΦ_top g hg s₁, hf, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Hom.pullbackSectionsLE_naturality πP M₁ ⊤ ⊤ πP.preimage_top.ge (tilde.map f)]
      rfl
    have hz_eq : z = TauCeti.AlgebraicGeometry.differentialFormsPullback R p₁ 1 (eOneA c₁) +
        TauCeti.AlgebraicGeometry.differentialFormsPullback R p₂ 1 (eOneA c₂) := by
      calc z = eOneP c := (eOneP.apply_symm_apply z).symm
        _ = _ := by erw [hc, _root_.map_add, hproj1 p₁ hp₁ _ hΦ₁, hproj1 p₂ hp₂ _ hΦ₂]
    have hc1 : c₁ = 0 := eOneA.injective <| by
      have h1 : TauCeti.AlgebraicGeometry.differentialFormsPullback R i₁ 1 z = 0 := by
        dsimp [z]
        rw [_root_.map_sub, _root_.map_sub, ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₁m 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₁₁ 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₁₂ 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_id, LinearMap.id_apply, hzero_pull, sub_self, sub_zero]
      have h2 : TauCeti.AlgebraicGeometry.differentialFormsPullback R i₁ 1 z = eOneA c₁ := by
        rw [hz_eq, _root_.map_add, ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₁₁ 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₁₂ 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_id, LinearMap.id_apply, hzero_pull, add_zero]
      exact h2.symm.trans (h1.trans (_root_.map_zero eOneA).symm)
    have hc2 : c₂ = 0 := eOneA.injective <| by
      have h1 : TauCeti.AlgebraicGeometry.differentialFormsPullback R i₂ 1 z = 0 := by
        dsimp [z]
        rw [_root_.map_sub, _root_.map_sub, ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₂m 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₂₁ 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₂₂ 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_id, LinearMap.id_apply, hzero_pull, sub_zero, sub_self]
      have h2 : TauCeti.AlgebraicGeometry.differentialFormsPullback R i₂ 1 z = eOneA c₂ := by
        rw [hz_eq, _root_.map_add, ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          ← TauCeti.AlgebraicGeometry.differentialFormsPullback_comp_apply,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₂₁ 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_congr R hi₂₂ 1,
          TauCeti.AlgebraicGeometry.differentialFormsPullback_id, LinearMap.id_apply, hzero_pull, zero_add]
      exact h2.symm.trans (h1.trans (_root_.map_zero eOneA).symm)
    have hz0 : z = 0 := by simp [hz_eq, hc1, hc2]
    exact sub_eq_zero.mp (by simpa [z, sub_sub] using hz0)
  have hΦm : Φ m hm = FπP.map (tilde.map (biprod.inl + biprod.inr : N₀ ⟶ N₀ ⊞ N₀)) := by
    have heq : Φ m hm = Φ p₁ hp₁ + Φ p₂ hp₂ := by
      refine hom_ext_pullback_tilde πP N₀ ?_
      ext s
      obtain ⟨s₁, rfl⟩ := (pullbackSectionsTildeEquiv πP N₀).surjective s
      refine (ConcreteCategory.bijective_of_isIso (eP.hom.app ⊤)).1
        ((ConcreteCategory.bijective_of_isIso
          ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).inv.app ⊤)).1 ?_)
      change ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).inv.app ⊤)
          ((eP.hom.app ⊤) (((Φ m hm).app ⊤) (pullbackSectionsTildeEquiv πP N₀ s₁))) =
        ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).inv.app ⊤)
          ((eP.hom.app ⊤) (((Φ p₁ hp₁ + Φ p₂ hp₂).app ⊤) (pullbackSectionsTildeEquiv πP N₀ s₁)))
      rw [Scheme.Modules.Hom.add_app]
      erw [AddMonoidHom.add_apply]
      rw [_root_.map_add, _root_.map_add]
      have hl : ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).inv.app ⊤)
          ((eP.hom.app ⊤) (((Φ m hm).app ⊤) (pullbackSectionsTildeEquiv πP N₀ s₁))) =
          TauCeti.AlgebraicGeometry.differentialFormsPullback R m 1 (eOneA s₁) := hΦ_top m hm s₁
      have h1 : ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).inv.app ⊤)
          ((eP.hom.app ⊤) (((Φ p₁ hp₁).app ⊤) (pullbackSectionsTildeEquiv πP N₀ s₁))) =
          TauCeti.AlgebraicGeometry.differentialFormsPullback R p₁ 1 (eOneA s₁) := hΦ_top p₁ hp₁ s₁
      have h2 : ((TauCeti.AlgebraicGeometry.differentialFormsOneIso R P).inv.app ⊤)
          ((eP.hom.app ⊤) (((Φ p₂ hp₂).app ⊤) (pullbackSectionsTildeEquiv πP N₀ s₁))) =
          TauCeti.AlgebraicGeometry.differentialFormsPullback R p₂ 1 (eOneA s₁) := hΦ_top p₂ hp₂ s₁
      exact hl.trans ((hm_one (eOneA s₁)).trans (congrArg₂ (· + ·) h1.symm h2.symm))
    rw [heq, hΦ₁, hΦ₂, ← FπP.map_add]; congr 1
    exact ((tilde.functor (.of R)).map_add).symm
  have hΦ_eq (g : P ⟶ X) [g.IsOver (Spec (.of R))] (hg : g ≫ π = πP) (f : N₀ ⟶ N₀ ⊞ N₀)
      (hf : Φ g hg = FπP.map (tilde.map f)) :
      (Scheme.Modules.pullbackCongr hg.symm).hom.app M₁ ≫
        ((Scheme.Modules.pullbackComp g π).app M₁).inv ≫
        (Scheme.Modules.pullback g).map eA.hom ≫ cotangentMap R g =
      FπP.map (tilde.map f) ≫ eP.hom := by
    rw [← hf]; dsimp [Φ]
    simp only [Category.assoc, eP.inv_hom_id, Category.comp_id]; rfl
  let eTwoA := eTwoY X N₀ eA
  let eTwoP := eTwoY P (N₀ ⊞ N₀) eP
  let θ := eTwoA.symm (extDerivGlobal R X ω)
  have hθ2 : TauCeti.AlgebraicGeometry.differentialFormsPullback R m 2 (eTwoA θ) =
      TauCeti.AlgebraicGeometry.differentialFormsPullback R p₁ 2 (eTwoA θ) +
      TauCeti.AlgebraicGeometry.differentialFormsPullback R p₂ 2 (eTwoA θ) := by
    have hθw : eTwoA θ = extDerivGlobal R X ω := eTwoA.apply_symm_apply _
    rw [hθw, extDerivGlobal_pullback R m ω, hm_one ω, _root_.map_add,
      ← extDerivGlobal_pullback R p₁ ω, ← extDerivGlobal_pullback R p₂ ω]
  rw [eTwoY_pullback m hm' eA eP (biprod.inl + biprod.inr) (hΦ_eq m hm _ hΦm) θ,
    eTwoY_pullback p₁ hp₁' eA eP biprod.inl (hΦ_eq p₁ hp₁ _ hΦ₁) θ,
    eTwoY_pullback p₂ hp₂' eA eP biprod.inr (hΦ_eq p₂ hp₂ _ hΦ₂) θ, ← _root_.map_add] at hθ2
  have hθ_zero : θ = 0 := exteriorPower_sq_add_eq_zero N₀ θ (eTwoP.injective hθ2)
  calc extDerivGlobal R X ω = eTwoA θ := (eTwoA.apply_symm_apply _).symm
    _ = 0 := by rw [hθ_zero, _root_.map_zero]


def moduleToSpan {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (x : M) :
    ModuleCat.of R R ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)

lemma moduleToSpan_one {R : Type u} [CommRing R] (M : ModuleCat.{u} R) (x : M) :
    (moduleToSpan M x).hom (1 : R) = x :=
  one_smul R x

lemma cechDeRhamDelta_zero_proj {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) (τ : OrderedTuple N 1) :
    (cechDeRhamDelta R X U 0).f 1 ≫ colProj (U := U) 1 1 τ =
      colProj (U := U) 0 1 (tupleFace τ 0) ≫
        (affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)).f 1 -
      colProj (U := U) 0 1 (tupleFace τ 1) ≫
        (affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)).f 1 := by
  have h : cechDeRhamDelta R X U 0 ≫
      Pi.π (fun σ : OrderedTuple N (0 + 1) ↦ affineDeRhamComplex R X (tupleOpen U σ)) τ =
      (Pi.π (fun σ : OrderedTuple N 0 ↦ affineDeRhamComplex R X (tupleOpen U σ))
        (tupleFace τ 0) ≫ affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)) -
      (Pi.π (fun σ : OrderedTuple N 0 ↦ affineDeRhamComplex R X (tupleOpen U σ))
        (tupleFace τ 1) ≫ affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)) := by
    refine Eq.trans (Pi.lift_comp_π _ τ) ?_
    erw [Fin.sum_univ_two]
    simp [sub_eq_add_neg]; rfl
  change (cechDeRhamDelta R X U 0 ≫
      Pi.π (fun σ : OrderedTuple N (0 + 1) ↦ affineDeRhamComplex R X (tupleOpen U σ)) τ).f 1 =
    ((Pi.π (fun σ : OrderedTuple N 0 ↦ affineDeRhamComplex R X (tupleOpen U σ))
        (tupleFace τ 0) ≫ affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)) -
      (Pi.π (fun σ : OrderedTuple N 0 ↦ affineDeRhamComplex R X (tupleOpen U σ))
        (tupleFace τ 1) ≫ affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1))).f 1
  exact HomologicalComplex.congr_hom h 1
end Lib.HilbertModularForms.Geometry.Crystalline
