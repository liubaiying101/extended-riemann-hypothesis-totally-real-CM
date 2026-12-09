module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeAnalytic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

/-!
# Analyticity of Complex Hodge-Trivialization Ratios (`GlobalEval/HodgeScalarAnalytic`)

Given two `HodgePullbackFamily F`s sharing the same base `(Y, U, sY, D)` and two weight-1 Hodge
identifications `e₁, e₂` of the SAME invertible sheaf `ℒ` on `Y`:
1. `SameBaseHodgeFamily fam₁`: second Hodge family sharing `(Y, U, sY, D)` definitionally.
2. `trivOfIso` & `trivRatioScalar`: fiberwise trivializations `(D.η τ ≫ U.ι)^* ℒ ≅ 𝒪_{Spec ℂ}` and
   their pointwise scalar ratio `λ(τ) : ℂ`.
3. `analyticOnNhd_trivRatioScalar`: `z ↦ λ(UpperHalfPlane.ofComplex ∘ z)` is `AnalyticOnNhd ℂ` on
   `halfSpaceSet F` (via `hodgeEvalOpen` on a local trivialization generator of `ℒ`).
4. `trivRatioScalar_eq_of_eventuallyEq`: analytic continuation on connected `halfSpaceSet F` from
   any open neighborhood of `z₁ ∈ halfSpaceSet F` to ALL `τ : HilbertHalfSpace F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section HodgeScalarAnalytic

variable {F : Type} [Field F] [NumberField F]

/-- Second `HodgePullbackFamily F` sharing `(Y, U, sY, D)` definitionally with `fam₁`. -/
structure SameBaseHodgeFamily (fam₁ : HodgePullbackFamily F) : Type 2 where
  S : Scheme.{0}
  A : AbelianScheme S
  g : ℕ
  instSmoothA : SmoothOfRelativeDimension g A.toOver.hom
  hg : Fintype.card (InfinitePlace F) = g
  p_U : fam₁.U.toScheme ⟶ S
  h_add : ∀ τ : HilbertHalfSpace F, New.AddObj (A.baseChange (fam₁.D.η τ ≫ p_U)).toOver
  u : ∀ τ : HilbertHalfSpace F,
    letI := h_add τ
    New.Uniformisation (A.baseChange (fam₁.D.η τ ≫ p_U)).toOver (RMComplexSpace F)
  h0 : ∀ τ : HilbertHalfSpace F,
    letI := h_add τ
    (A.baseChange (fam₁.D.η τ ≫ p_U)).zeroSection = ((u τ).expMap 0).left
  h_u_hol : ∀ z₀ ∈ halfSpaceSet F,
    New.HolomorphicAt
      (fun q : (InfinitePlace F → ℂ) × RMComplexSpace F ↦
        let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (q.1 w)
        letI := h_add τ
        ((u τ).expMap q.2).left ≫ Limits.pullback.fst A.toOver.hom (fam₁.D.η τ ≫ p_U))
      (z₀, 0)

attribute [instance] SameBaseHodgeFamily.instSmoothA

/-- View `F2 : SameBaseHodgeFamily fam₁` as a `HodgePullbackFamily F` with the same `(Y, U, sY, D)`. -/
abbrev SameBaseHodgeFamily.toHodgePullbackFamily {fam₁ : HodgePullbackFamily F}
    (F2 : SameBaseHodgeFamily fam₁) : HodgePullbackFamily F where
  S := F2.S; A := F2.A; g := F2.g; instSmoothA := F2.instSmoothA; hg := F2.hg
  Y := fam₁.Y; instIntY := fam₁.instIntY; U := fam₁.U; instNonemptyU := fam₁.instNonemptyU
  sY := fam₁.sY; D := fam₁.D; p_U := F2.p_U; h_add := F2.h_add; u := F2.u; h0 := F2.h0
  h_u_hol := F2.h_u_hol

/-- Weight-1 complex fiber trivialization `(D.η τ ≫ U.ι)^* ℒ ≅ 𝒪_{Spec ℂ}` from `e : U.ι^* ℒ ≅ p_U^* ω`. -/
def trivOfIso (fam : HodgePullbackFamily F) (ℒ : InvertibleSheaf fam.Y)
    (e : (InvertibleSheaf.pullback fam.U.ι).obj ℒ ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    (τ : HilbertHalfSpace F) :
    (InvertibleSheaf.pullback (fam.D.η τ ≫ fam.U.ι)).obj ℒ ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
  letI := fam.h_add τ
  letI := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
  (InvertibleSheaf.pullbackComp (fam.D.η τ) fam.U.ι).symm.app ℒ ≪≫
    (InvertibleSheaf.pullback (fam.D.η τ)).mapIso e ≪≫
    (InvertibleSheaf.pullbackComp (fam.D.η τ) fam.p_U).app (globalHodgeLine fam.S fam.A fam.g) ≪≫
    globalHodgeLinePullbackIso fam.S fam.A fam.g ℂ (fam.D.η τ ≫ fam.p_U) ≪≫
    (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm

/-- Scalar ratio `λ(τ) : ℂ` between two weight-1 fiber trivializations of the same `ℒ`. -/
def trivRatioScalar (fam₁ : HodgePullbackFamily F) (F2 : SameBaseHodgeFamily fam₁)
    (ℒ : InvertibleSheaf fam₁.Y)
    (e₁ : (InvertibleSheaf.pullback fam₁.U.ι).obj ℒ ≅
      (InvertibleSheaf.pullback fam₁.p_U).obj (globalHodgeLine fam₁.S fam₁.A fam₁.g))
    (e₂ : (InvertibleSheaf.pullback fam₁.U.ι).obj ℒ ≅
      (InvertibleSheaf.pullback F2.p_U).obj (globalHodgeLine F2.S F2.A F2.g))
    (τ : HilbertHalfSpace F) : ℂ :=
  fromUnitSpecℂ (((trivOfIso F2.toHodgePullbackFamily ℒ e₂ τ).inv.hom ≫
    (trivOfIso fam₁ ℒ e₁ τ).hom.hom).app ⊤ (1 : Γ(Spec (.of ℂ), ⊤)))

lemma unitEnd_eq_globalSectionsSmul (α : 𝟙_ (Spec (.of ℂ)).Modules ⟶ 𝟙_ (Spec (.of ℂ)).Modules) :
    α = (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
      (toSpecℂ ⊤ (fromUnitSpecℂ (α.app ⊤ (1 : Γ(Spec (.of ℂ), ⊤))))) := by
  let M : (Spec (.of ℂ)).Modules := 𝟙_ (Spec (.of ℂ)).Modules
  have h_ext : ∀ (f₁ f₂ : SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf ⟶ M),
      f₁.val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) = f₂.val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) →
      f₁ = f₂ := fun f₁ f₂ h ↦
    M.unitHomEquivTop.injective (by
      rw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]; exact h)
  refine h_ext α _ ?_
  let r : Γ(Spec (.of ℂ), ⊤) := α.app ⊤ (1 : Γ(Spec (.of ℂ), ⊤))
  have h1 : toSpecℂ ⊤ (fromUnitSpecℂ (r : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤))) = r := by
    erw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
    change ((Spec (.of ℂ)).presheaf.map (homOfLE le_top).op).hom
        ((Scheme.ΓSpecIso (.of ℂ)).inv.hom (fromSpecℂTop r)) = r
    have hs : (Scheme.ΓSpecIso (.of ℂ)).inv.hom (fromSpecℂTop r) = r :=
      (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id_apply r
    rw [hs, Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id, (Spec (.of ℂ)).presheaf.map_id]; rfl
  let oneU : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤) := (1 : Γ(Spec (.of ℂ), ⊤))
  change r = ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _).app ⊤ oneU
  rw [Scheme.Modules.globalSectionsSmul_app, h1]
  have hmap : ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom r = r := by
    rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id, (Spec (.of ℂ)).presheaf.map_id]; rfl
  change r = ((((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom r) : Γ(Spec (.of ℂ), ⊤)) * 1
  rw [hmap, mul_one]

/-- `trivOfIso fam₁` equals `trivOfIso fam₂` composed with `globalSectionsSmul (trivRatioScalar)`. -/
theorem trivOfIso_eq_comp_trivRatioScalar (fam₁ : HodgePullbackFamily F)
    (F2 : SameBaseHodgeFamily fam₁) (ℒ : InvertibleSheaf fam₁.Y)
    (e₁ : (InvertibleSheaf.pullback fam₁.U.ι).obj ℒ ≅
      (InvertibleSheaf.pullback fam₁.p_U).obj (globalHodgeLine fam₁.S fam₁.A fam₁.g))
    (e₂ : (InvertibleSheaf.pullback fam₁.U.ι).obj ℒ ≅
      (InvertibleSheaf.pullback F2.p_U).obj (globalHodgeLine F2.S F2.A F2.g))
    (τ : HilbertHalfSpace F) :
    (trivOfIso fam₁ ℒ e₁ τ).hom =
      (trivOfIso F2.toHodgePullbackFamily ℒ e₂ τ).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (trivRatioScalar fam₁ F2 ℒ e₁ e₂ τ))) := by
  let t₁ := trivOfIso fam₁ ℒ e₁ τ; let t₂ := trivOfIso F2.toHodgePullbackFamily ℒ e₂ τ
  apply ObjectProperty.hom_ext; dsimp only [trivRatioScalar]
  change t₁.hom.hom = t₂.hom.hom ≫ (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
    (toSpecℂ ⊤ (fromUnitSpecℂ ((t₂.inv.hom ≫ t₁.hom.hom).app ⊤ (1 : Γ(Spec (.of ℂ), ⊤)))))
  rw [← unitEnd_eq_globalSectionsSmul (t₂.inv.hom ≫ t₁.hom.hom)]
  exact congrArg (·.hom) (Iso.hom_inv_id_assoc t₂ t₁.hom).symm

/-- Weight-1 `HodgeSectionFamily F` attached to `e : U.ι^* ℒ ≅ p_U^* ω`. -/
abbrev sectionFamilyOne (fam : HodgePullbackFamily F) (ℒ : InvertibleSheaf fam.Y)
    (e : (InvertibleSheaf.pullback fam.U.ι).obj ℒ ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g)) :
    HodgeSectionFamily F where
  fam := fam
  k := 1
  ℒ := ℒ
  eU :=
    let e₁ := e ≪≫ (InvertibleSheaf.pullback fam.p_U).mapIso
      (ρ_ (globalHodgeLine fam.S fam.A fam.g)).symm
    eqToIso (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ).symm ≪≫
      (SheafOfModules.isInvertible fam.U.toScheme).ι.mapIso e₁ ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj fam.p_U _)

private lemma rightUnitor_inv_tensorPowOne {C : Type*} [Category C] [MonoidalCategory C]
    {L : C} (ψ : L ≅ 𝟙_ C) :
    (ρ_ L).inv ≫ (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom = ψ.hom := by
  simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ,
    TauCeti.tensorPowMap_zero, TauCeti.tensorPowUnitIso_succ_hom, TauCeti.tensorPowUnitIso_zero,
    Iso.refl_hom, Category.comp_id]
  rw [unitors_equal, tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma monoidalTensorPowIso_one_comp_rightUnitor {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] (L : C) :
    F.map (ρ_ L).inv ≫ (monoidalTensorPowIso F L 1).hom = (ρ_ (F.obj L)).inv := by
  dsimp only [monoidalTensorPowIso]
  change F.map (ρ_ L).inv ≫ Functor.OplaxMonoidal.δ F L (𝟙_ C) ≫
      (𝟙 (F.obj L) ⊗ₘ Functor.OplaxMonoidal.η F) = (ρ_ (F.obj L)).inv
  rw [id_tensorHom, ← Functor.OplaxMonoidal.right_unitality F L]

private lemma hodgePointEval_sectionFamilyOne (fam : HodgePullbackFamily F)
    (ℒ : InvertibleSheaf fam.Y)
    (e : (InvertibleSheaf.pullback fam.U.ι).obj ℒ ≅
      (InvertibleSheaf.pullback fam.p_U).obj (globalHodgeLine fam.S fam.A fam.g))
    {W : fam.Y.Opens} (s : Γ(ℒ.obj, W)) {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen fam.D W) :
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    let hle : ⊤ ≤ (fam.D.η τ ≫ fam.U.ι) ⁻¹ᵁ W := ((landsIn_iff_preimage_eq_top _ _).mp hz.2).ge
    hodgePointEval (sectionFamilyOne fam ℒ e) s hz =
      fromUnitSpecℂ (((eqToHom (InvertibleSheaf.pullback_obj_obj (fam.D.η τ ≫ fam.U.ι) ℒ).symm ≫
        (trivOfIso fam ℒ e τ).hom.hom).app ⊤)
          ((fam.D.η τ ≫ fam.U.ι).pullbackSectionsLE ℒ.obj W ⊤ hle s)) := by
  intro τ hle
  let _ := fam.h_add τ
  let _ := smooth_baseChange fam.A fam.g (fam.D.η τ ≫ fam.p_U)
  let η := fam.D.η τ
  let L_S := globalHodgeLine fam.S fam.A fam.g
  let ψ := (hodgeLineComplexIso (fam.u τ) (fam.h0 τ) fam.g fam.hg).symm
  let hU : ⊤ ≤ η ⁻¹ᵁ (fam.U.ι ⁻¹ᵁ W) := ((landsIn_iff_preimage_eq_top _ _).mp
    (chartOpen_landsIn fam.D hz)).ge
  have hmor :
      (InvertibleSheaf.pullback η).map (e.hom ≫ (InvertibleSheaf.pullback fam.p_U).map (ρ_ L_S).inv) ≫
        (InvertibleSheaf.pullbackComp η fam.p_U).hom.app (TauCeti.tensorPow L_S 1) ≫
        (globalHodgeLinePowPullbackIso fam.S fam.A fam.g 1 ℂ (η ≫ fam.p_U)).hom ≫
        (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom =
      (InvertibleSheaf.pullbackComp η fam.U.ι).hom.app ℒ ≫ (trivOfIso fam ℒ e τ).hom := by
    rw [Functor.map_comp, Category.assoc]
    have hnat := (InvertibleSheaf.pullbackComp η fam.p_U).hom.naturality (ρ_ L_S).inv
    dsimp only [Functor.comp_map] at hnat
    rw [← Category.assoc ((InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullback fam.p_U).map _)),
      hnat, Category.assoc]
    dsimp only [globalHodgeLinePowPullbackIso, globalHodgeLinePow, Iso.trans_hom]
    rw [← Category.assoc ((InvertibleSheaf.pullback (η ≫ fam.p_U)).map (ρ_ L_S).inv),
      ← Category.assoc ((InvertibleSheaf.pullback (η ≫ fam.p_U)).map (ρ_ L_S).inv),
      monoidalTensorPowIso_one_comp_rightUnitor (InvertibleSheaf.pullback (η ≫ fam.p_U)) L_S]
    have hnat_ρ : (ρ_ ((InvertibleSheaf.pullback (η ≫ fam.p_U)).obj L_S)).inv ≫
        (TauCeti.tensorPowMapIso (globalHodgeLinePullbackIso fam.S fam.A fam.g ℂ (η ≫ fam.p_U)) 1).hom =
        (globalHodgeLinePullbackIso fam.S fam.A fam.g ℂ (η ≫ fam.p_U)).hom ≫
          (ρ_ (hodgeLine ℂ (fam.A.baseChange (η ≫ fam.p_U)) fam.g)).inv := by
      simp only [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ, TauCeti.tensorPowMap_zero,
        tensorHom_id]
      exact (rightUnitor_inv_naturality (globalHodgeLinePullbackIso fam.S fam.A fam.g ℂ (η ≫ fam.p_U)).hom).symm
    rw [hnat_ρ, Category.assoc,
      show (ρ_ (hodgeLine ℂ (fam.A.baseChange (η ≫ fam.p_U)) fam.g)).inv ≫
          (TauCeti.tensorPowMapIso ψ 1).hom ≫ (TauCeti.tensorPowUnitIso 1).hom = ψ.hom from
        rightUnitor_inv_tensorPowOne ψ]
    dsimp only [η, L_S, ψ, trivOfIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom]
    simp only [Iso.hom_inv_id_app_assoc]
  have hmor_mod :
      ((Scheme.Modules.pullback η).map (sectionFamilyOne fam ℒ e).eU.hom ≫
        (Scheme.Modules.pullbackComp η fam.p_U).hom.app (globalHodgeLinePow fam.S fam.A fam.g 1).obj ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (η ≫ fam.p_U) (globalHodgeLinePow fam.S fam.A fam.g 1)).symm ≫
        (globalHodgeLinePowPullbackIso fam.S fam.A fam.g 1 ℂ (η ≫ fam.p_U)).hom.hom ≫
        (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom.hom) =
      (Scheme.Modules.pullbackComp η fam.U.ι).hom.app ℒ.obj ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (η ≫ fam.U.ι) ℒ).symm ≫
        (trivOfIso fam ℒ e τ).hom.hom := by
    have hm := congrArg (·.hom) hmor
    simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_hom_app_hom,
      InvertibleSheaf.pullback_map, Category.assoc] at hm
    change (Scheme.Modules.pullback η).map
        (eqToHom (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ).symm ≫
          (e.hom ≫ (InvertibleSheaf.pullback fam.p_U).map (ρ_ L_S).inv).hom ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj fam.p_U (TauCeti.tensorPow L_S 1))) ≫
        (Scheme.Modules.pullbackComp η fam.p_U).hom.app (TauCeti.tensorPow L_S 1).obj ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (η ≫ fam.p_U) (TauCeti.tensorPow L_S 1)).symm ≫
        (globalHodgeLinePowPullbackIso fam.S fam.A fam.g 1 ℂ (η ≫ fam.p_U)).hom.hom ≫
        (TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom.hom = _
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullback_map, Category.assoc]
    have h1 := congrArg
      (eqToHom (congrArg (Scheme.Modules.pullback η).obj
          (InvertibleSheaf.pullback_obj_obj fam.U.ι ℒ).symm) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj η
          ((InvertibleSheaf.pullback fam.U.ι).obj ℒ)).symm ≫ ·) hm
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h1 ⊢
    exact h1
  dsimp only [hodgePointEval, hodgePullbackFiberEval, hodgeLinePowComplexEval, sectionFamilyOne]
  have hps : η.pullbackSectionsLE ((Scheme.Modules.pullback fam.p_U).obj
          (globalHodgeLinePow fam.S fam.A fam.g 1).obj) (fam.U.ι ⁻¹ᵁ W) ⊤ hU
        ((sectionFamilyOne fam ℒ e).eU.hom.app (fam.U.ι ⁻¹ᵁ W)
          (fam.U.ι.pullbackSections ℒ.obj W s)) =
      ((Scheme.Modules.pullback η).map (sectionFamilyOne fam ℒ e).eU.hom).app ⊤
        (η.pullbackSectionsLE ((Scheme.Modules.pullback fam.U.ι).obj ℒ.obj) (fam.U.ι ⁻¹ᵁ W) ⊤ hU
          (fam.U.ι.pullbackSections ℒ.obj W s)) :=
    (Scheme.Hom.pullbackSectionsLE_naturality η ((Scheme.Modules.pullback fam.U.ι).obj ℒ.obj)
      (fam.U.ι ⁻¹ᵁ W) ⊤ hU (sectionFamilyOne fam ℒ e).eU.hom _).symm
  have hcomp_app : ∀ {M₁ M₂ M₃ : (Spec (.of ℂ)).Modules} (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) (x : Γ(M₁, ⊤)),
      g.app ⊤ (f.app ⊤ x) = (f ≫ g).app ⊤ x := fun f g x ↦ by rw [Scheme.Modules.Hom.comp_app]; rfl
  change fromUnitSpecℂ (((TauCeti.tensorPowMapIso ψ 1 ≪≫ TauCeti.tensorPowUnitIso 1).hom.hom).app ⊤
    (((eqToHom (InvertibleSheaf.pullback_obj_obj (η ≫ fam.p_U) (globalHodgeLinePow fam.S fam.A fam.g 1)).symm ≫
        (globalHodgeLinePowPullbackIso fam.S fam.A fam.g 1 ℂ (η ≫ fam.p_U)).hom.hom).app ⊤)
      (((Scheme.Modules.pullbackComp η fam.p_U).hom.app (globalHodgeLinePow fam.S fam.A fam.g 1).obj).app ⊤
        (η.pullbackSectionsLE ((Scheme.Modules.pullback fam.p_U).obj
            (globalHodgeLinePow fam.S fam.A fam.g 1).obj) (fam.U.ι ⁻¹ᵁ W) ⊤ hU
          ((sectionFamilyOne fam ℒ e).eU.hom.app (fam.U.ι ⁻¹ᵁ W) (fam.U.ι.pullbackSections ℒ.obj W s)))))) = _
  rw [hps, hcomp_app, hcomp_app, hcomp_app, Category.assoc (eqToHom _), hmor_mod,
    ← Category.assoc ((Scheme.Modules.pullbackComp η fam.U.ι).hom.app ℒ.obj), ← hcomp_app]
  congr 2
  rw [← Scheme.Hom.pullbackSectionsLE_self fam.U.ι ℒ.obj W s]
  exact Scheme.Hom.pullbackSectionsLE_comp_hom fam.U.ι ℒ.obj W η (fam.U.ι ⁻¹ᵁ W) le_rfl hU s

section RatioResults

variable (fam₁ : HodgePullbackFamily F) (F2 : SameBaseHodgeFamily fam₁) (ℒ : InvertibleSheaf fam₁.Y)
  (e₁ : (InvertibleSheaf.pullback fam₁.U.ι).obj ℒ ≅
    (InvertibleSheaf.pullback fam₁.p_U).obj (globalHodgeLine fam₁.S fam₁.A fam₁.g))
  (e₂ : (InvertibleSheaf.pullback fam₁.U.ι).obj ℒ ≅
    (InvertibleSheaf.pullback F2.p_U).obj (globalHodgeLine F2.S F2.A F2.g))

/-- Pointwise identity `hodgePointEval H₁ s hz = trivRatioScalar τ * hodgePointEval H₂ s hz`. -/
lemma hodgePointEval_sectionFamilyOne_ratio {W : fam₁.Y.Opens} (s : Γ(ℒ.obj, W))
    {z : InfinitePlace F → ℂ} (hz : z ∈ chartOpen fam₁.D W) :
    hodgePointEval (sectionFamilyOne fam₁ ℒ e₁) s hz =
      trivRatioScalar fam₁ F2 ℒ e₁ e₂ (fun w ↦ UpperHalfPlane.ofComplex (z w)) *
        hodgePointEval (sectionFamilyOne F2.toHodgePullbackFamily ℒ e₂) s hz := by
  let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  rw [hodgePointEval_sectionFamilyOne fam₁ ℒ e₁ s hz,
    hodgePointEval_sectionFamilyOne F2.toHodgePullbackFamily ℒ e₂ s hz,
    trivOfIso_eq_comp_trivRatioScalar fam₁ F2 ℒ e₁ e₂ τ]
  simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
  rw [← Category.assoc (eqToHom _), Scheme.Modules.Hom.comp_app]
  change fromUnitSpecℂ (((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
    (toSpecℂ ⊤ (trivRatioScalar fam₁ F2 ℒ e₁ e₂ τ))).app ⊤ _) = _
  rw [Scheme.Modules.globalSectionsSmul_app]
  have hmap : ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
      (toSpecℂ ⊤ (trivRatioScalar fam₁ F2 ℒ e₁ e₂ τ)) = toSpecℂ ⊤ (trivRatioScalar fam₁ F2 ℒ e₁ e₂ τ) := by
    rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id, (Spec (.of ℂ)).presheaf.map_id]; rfl
  change fromUnitSpecℂ ((((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom _) • _) = _
  rw [hmap, fromUnitSpecℂ_toSpecℂ_smul]; rfl

/-- **`trivRatioScalar` is holomorphic (`DifferentiableOn ℂ`) on `halfSpaceSet F`.** -/
theorem differentiableOn_trivRatioScalar :
    DifferentiableOn ℂ
      (fun z : InfinitePlace F → ℂ ↦
        trivRatioScalar fam₁ F2 ℒ e₁ e₂ (fun w ↦ UpperHalfPlane.ofComplex (z w)))
      (halfSpaceSet F) := by
  intro z₀ hz₀
  obtain ⟨V, tV, hx₀V⟩ := Scheme.Modules.exists_mem_trivialization ℒ.obj
    (fam₁.D.family z₀ (IsLocalRing.closedPoint ℂ))
  let s : Γ(ℒ.obj, V) := Scheme.Modules.trivializationGenerator ℒ.obj tV
  have hnv : V ≤ ℒ.obj.nonvanishingLocus s :=
    (Scheme.Modules.nonvanishingLocus_trivializationGenerator tV).ge
  have hz₀V : z₀ ∈ chartOpen fam₁.D V :=
    ⟨hz₀, fun x _ ↦ by rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]; exact hx₀V⟩
  let H₁ := sectionFamilyOne fam₁ ℒ e₁; let H₂ := sectionFamilyOne F2.toHodgePullbackFamily ℒ e₂
  let f₁ : HolomorphicOnOpen F (chartOpen fam₁.D V) := hodgeEvalOpen H₁ V s
  let f₂ : HolomorphicOnOpen F (chartOpen fam₁.D V) := hodgeEvalOpen H₂ V s
  have hf₂_ne : ∀ (z : InfinitePlace F → ℂ) (hz : z ∈ chartOpen fam₁.D V), f₂.eval hz ≠ 0 :=
    fun _ hz ↦ hodgeEvalOpen_ne_zero_of_le_nonvanishingLocus H₂ s hnv hz
  have hV_open : IsOpen (chartOpen fam₁.D V) := isOpen_chartOpen fam₁.D V
  let q := f₁ * f₂.inv hV_open hf₂_ne
  have hq_at : DifferentiableAt ℂ q.toFun z₀ := (q.2 z₀ hz₀V).differentiableAt (hV_open.mem_nhds hz₀V)
  have hev : (fun z : InfinitePlace F → ℂ ↦
      trivRatioScalar fam₁ F2 ℒ e₁ e₂ (fun w ↦ UpperHalfPlane.ofComplex (z w))) =ᶠ[𝓝 z₀] q.toFun := by
    filter_upwards [hV_open.mem_nhds hz₀V] with z hz
    rw [HolomorphicOnOpen.toFun_of_mem hz]
    change _ = (f₁ * f₂.inv hV_open hf₂_ne).eval hz
    rw [HolomorphicOnOpen.eval_mul, HolomorphicOnOpen.inv_eval]
    have hne : hodgePointEval (sectionFamilyOne F2.toHodgePullbackFamily ℒ e₂) s hz ≠ 0 := by
      have h := hf₂_ne z hz; dsimp only [f₂, H₂] at h; rwa [hodgeEvalOpen_eval] at h
    dsimp only [f₁, f₂, H₁, H₂]
    rw [hodgeEvalOpen_eval, hodgeEvalOpen_eval,
      hodgePointEval_sectionFamilyOne_ratio fam₁ F2 ℒ e₁ e₂ s hz,
      mul_inv_cancel_right₀ hne]
  exact (hq_at.congr_of_eventuallyEq hev).differentiableWithinAt

/-- **Analytic continuation on `halfSpaceSet F`:** if `trivRatioScalar` agrees with a holomorphic
function `Φ` (`DifferentiableOn ℂ Φ (halfSpaceSet F)`) on a neighborhood of `z₁ ∈ halfSpaceSet F`,
it agrees at ALL `τ : HilbertHalfSpace F`. -/
theorem trivRatioScalar_eq_of_eventuallyEq
    (Φ : (InfinitePlace F → ℂ) → ℂ) (hΦ : DifferentiableOn ℂ Φ (halfSpaceSet F))
    {z₁ : InfinitePlace F → ℂ} (hz₁ : z₁ ∈ halfSpaceSet F)
    (hev : (fun z ↦ trivRatioScalar fam₁ F2 ℒ e₁ e₂ (fun w ↦ UpperHalfPlane.ofComplex (z w)))
        =ᶠ[𝓝 z₁] Φ)
    (τ : HilbertHalfSpace F) :
    trivRatioScalar fam₁ F2 ℒ e₁ e₂ τ = Φ (fun w ↦ (τ w : ℂ)) := by
  let f : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    trivRatioScalar fam₁ F2 ℒ e₁ e₂ (fun w ↦ UpperHalfPlane.ofComplex (z w))
  let z : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hz : z ∈ halfSpaceSet F := fun w ↦ (τ w).im_pos
  let ℓ : ℂ → (InfinitePlace F → ℂ) := fun t ↦ (1 - t) • z₁ + t • z
  have hℓ_diff : Differentiable ℂ ℓ :=
    ((differentiable_const (1 : ℂ)).sub differentiable_id).smul_const z₁ |>.add
      (differentiable_id.smul_const z)
  let Ω : Set ℂ := ℓ ⁻¹' halfSpaceSet F
  have hΩ_open : IsOpen Ω := isOpen_halfSpaceSet.preimage hℓ_diff.continuous
  have h0Ω : (0 : ℂ) ∈ Ω := by show ℓ 0 ∈ halfSpaceSet F; simp [ℓ, hz₁]
  have h1Ω : (1 : ℂ) ∈ Ω := by show ℓ 1 ∈ halfSpaceSet F; simp [ℓ, hz]
  have hconv_hs : Convex ℝ (halfSpaceSet F) := fun x hx y hy a b ha hb hab w ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases lt_or_eq_of_le ha with ha' | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx w)) (mul_nonneg hb (le_of_lt (hy w)))
    · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy w
  have hΩ_conv : Convex ℝ Ω := fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    show ℓ (a • t₁ + b • t₂) ∈ halfSpaceSet F
    have haff : ℓ (a • t₁ + b • t₂) = a • ℓ t₁ + b • ℓ t₂ := by
      ext w; simp only [ℓ, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination -(z₁ w * habC)
    rw [haff]; exact hconv_hs ht₁ ht₂ ha hb hab
  have hdiff_sub : DifferentiableOn ℂ (fun t ↦ f (ℓ t) - Φ (ℓ t)) Ω :=
    ((differentiableOn_trivRatioScalar fam₁ F2 ℒ e₁ e₂).comp hℓ_diff.differentiableOn fun _ h ↦ h).sub
      (hΦ.comp hℓ_diff.differentiableOn fun _ h ↦ h)
  have hev0 : (fun t ↦ f (ℓ t) - Φ (ℓ t)) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hℓ0 : ℓ 0 = z₁ := by simp [ℓ]
    filter_upwards [hℓ_diff.continuous.continuousAt.eventually (hℓ0 ▸ hev)] with t ht
    exact sub_eq_zero.mpr ht
  have heq1 : f (ℓ 1) - Φ (ℓ 1) = 0 :=
    (hdiff_sub.analyticOnNhd hΩ_open).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hΩ_conv.isPreconnected h0Ω hev0 h1Ω
  have hℓ1 : ℓ 1 = z := by simp [ℓ]
  rw [hℓ1, sub_eq_zero] at heq1
  simpa only [f, show (fun w ↦ UpperHalfPlane.ofComplex (z w)) = τ from
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos] using heq1

end RatioResults

end HodgeScalarAnalytic

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
