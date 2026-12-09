module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleSpecCoherence
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.AffineRestriction

/-!
# Étale Cotangent Isomorphism and Local Hodge-Line Isomorphism

Auxiliary constructions for `EtaleCover/EtaleHodgeIso.lean`:
- `isIso_cotangentMap_of_etale`: for an étale morphism `f : X ⟶ Y` over `Spec R`,
  `cotangentMap R f : f^* Ω¹_{Y/R} ⟶ Ω¹_{X/R}` is an isomorphism.
- `fixedRankCotangentIso`, `abelianTopDiffEtaleIso`, `hodgeLineEtaleIso`, `hodgeLineEtaleIso_id`:
  canonical Hodge-line isomorphism `hodgeLine R B g ≅ hodgeLine R A g` over affine `Spec R`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

universe u

section EtaleCotangent

/-- For an étale morphism `f : X ⟶ Y` of schemes over `Spec R`, the cotangent map
`cotangentMap R f : f^* Ω¹_{Y/R} ⟶ Ω¹_{X/R}` is an isomorphism. -/
theorem isIso_cotangentMap_of_etale (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    [Etale f] : IsIso (cotangentMap R f) := by
  let I := { p : X.affineOpens × Y.affineOpens // p.1.val ≤ f ⁻¹ᵁ p.2.val }
  let U : I → X.Opens := fun p ↦ p.1.1.val
  have hU : ∀ p : I, IsAffineOpen (U p) := fun p ↦ p.1.1.property
  have hcover : ⨆ p : I, U p = ⊤ := by
    refine le_antisymm le_top fun x _ ↦ ?_
    have hfx : f x ∈ ⨆ V : Y.affineOpens, V.val := by rw [iSup_affineOpens_eq_top]; trivial
    obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp hfx
    obtain ⟨W, hW_aff, hxW, hWV⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd).mp X.isBasis_affineOpens
        (show x ∈ f ⁻¹ᵁ V.val from hV)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨W, hW_aff⟩, V), hWV⟩, hxW⟩
  refine Scheme.Modules.Hom.isIso_of_bijective_app (cotangentMap R f) hU hcover fun p ↦ ?_
  let U₀ := p.1.1
  let V₀ := p.1.2
  have hUV : U₀.val ≤ f ⁻¹ᵁ V₀.val := p.2
  let : Algebra R Γ(Y, V₀) := ((Y.baseRingToStructurePresheaf R).app (op V₀.val)).hom.toAlgebra
  let : Algebra R Γ(X, U₀) := ((X.baseRingToStructurePresheaf R).app (op U₀.val)).hom.toAlgebra
  let : Algebra Γ(Y, V₀) Γ(X, U₀) := (f.appLE V₀.val U₀.val hUV).hom.toAlgebra
  have : IsScalarTower R Γ(Y, V₀) Γ(X, U₀) :=
    Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R f V₀.val U₀.val hUV
  have : Algebra.Etale Γ(Y, V₀) Γ(X, U₀) := (f.etale_appLE V₀.property U₀.property hUV).toAlgebra
  have : Algebra.FormallyEtale Γ(Y, V₀) Γ(X, U₀) := inferInstance
  let eSrc := pullbackRelativeDifferentialsSectionsEquiv R f V₀ U₀ hUV
  let eTgt := relativeDifferentialsSectionsEquiv R X U₀
  let eK := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R Γ(Y, V₀) Γ(X, U₀)
  have hfun : ((cotangentMap R f).app (U p) : _ → _) = eTgt ∘ eK ∘ eSrc.symm := by
    ext t
    have h1 := cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R f V₀ U₀ hUV
      (eSrc.symm t)
    dsimp [U, U₀] at h1 ⊢
    rw [eSrc.apply_symm_apply] at h1
    exact h1
  rw [hfun]
  exact eTgt.bijective.comp (eK.bijective.comp eSrc.symm.bijective)

end EtaleCotangent

section LocalHodgeIso

/-- Rank-`g` locally free sheaf `Ω¹_{A/R}` on an abelian scheme over `Spec R`. -/
def abelianFixedRankRelDiff (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] : FiniteLocallyFreeSheaf.FixedRank A.toScheme g :=
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  haveI : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) := ‹_›
  FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R A.toScheme g

lemma abelianFixedRankRelDiff_obj_obj (R : Type u) [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    (abelianFixedRankRelDiff R A g).obj.obj =
      @Scheme.relativeDifferentials R _ A.toScheme ⟨A.toOver.hom⟩ := by
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have : SmoothOfRelativeDimension g (A.toScheme ↘ Spec (.of R)) :=
    ‹SmoothOfRelativeDimension g A.toOver.hom›
  exact FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A.toScheme g

lemma fixedRankPullback_obj_obj {X Y : Scheme.{u}} (f : X ⟶ Y) (r : ℕ)
    (E : FiniteLocallyFreeSheaf.FixedRank Y r) :
    ((FiniteLocallyFreeSheaf.FixedRank.pullback f).obj E).obj.obj =
      (Scheme.Modules.pullback f).obj E.obj.obj :=
  (congrArg ObjectProperty.FullSubcategory.obj
    (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj f E)).trans
    (FiniteLocallyFreeSheaf.pullback_obj_obj f E.obj)

/-- On `Spec R`, an étale morphism `φ : A ⟶ B` of abelian schemes induces an isomorphism
`φ^* Ω¹_{B/R} ≅ Ω¹_{A/R}` as rank-`g` locally free sheaves. -/
def fixedRankCotangentIso (R : Type u) [CommRing R] {A B : AbelianScheme (Spec (.of R))}
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    [SmoothOfRelativeDimension g B.toOver.hom] (φ : A ⟶ B)
    [Etale (AbelianScheme.toOverHom φ).left] :
    (FiniteLocallyFreeSheaf.FixedRank.pullback (AbelianScheme.toOverHom φ).left).obj
        (abelianFixedRankRelDiff R B g) ≅
      abelianFixedRankRelDiff R A g :=
  let f := (AbelianScheme.toOverHom φ).left
  letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  letI : B.toScheme.Over (Spec (.of R)) := ⟨B.toOver.hom⟩
  have : f.IsOver (Spec (.of R)) := ⟨Over.w (AbelianScheme.toOverHom φ)⟩
  have : IsIso (cotangentMap R f) := isIso_cotangentMap_of_etale R f
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _
    (eqToIso (fixedRankPullback_obj_obj f g (abelianFixedRankRelDiff R B g)) ≪≫
      eqToIso (congrArg (Scheme.Modules.pullback f).obj
        (abelianFixedRankRelDiff_obj_obj R B g)) ≪≫
      asIso (cotangentMap R f) ≪≫
      eqToIso (abelianFixedRankRelDiff_obj_obj R A g).symm))

/-- Top exterior power isomorphism `φ^* (⋀^g Ω¹_{B/R}) ≅ ⋀^g Ω¹_{A/R}` for an étale isogeny
`φ : A ⟶ B` over `Spec R`. -/
def abelianTopDiffEtaleIso (R : Type u) [CommRing R] {A B : AbelianScheme (Spec (.of R))}
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    [SmoothOfRelativeDimension g B.toOver.hom] (φ : A ⟶ B)
    [Etale (AbelianScheme.toOverHom φ).left] :
    (InvertibleSheaf.pullback (AbelianScheme.toOverHom φ).left).obj (abelianTopDiff R B g) ≅
      abelianTopDiff R A g :=
  (FiniteLocallyFreeSheaf.pullbackDeterminantIso (AbelianScheme.toOverHom φ).left g).app
      (abelianFixedRankRelDiff R B g) ≪≫
    (FiniteLocallyFreeSheaf.determinant A.toScheme g).mapIso (fixedRankCotangentIso R g φ)

/-- Canonical Hodge-line isomorphism `hodgeLine R B g ≅ hodgeLine R A g` induced by an étale
isogeny `φ : A ⟶ B` over `Spec R`. -/
def hodgeLineEtaleIso (R : Type u) [CommRing R] {A B : AbelianScheme (Spec (.of R))}
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    [SmoothOfRelativeDimension g B.toOver.hom] (φ : A ⟶ B)
    [Etale (AbelianScheme.toOverHom φ).left] :
    hodgeLine R B g ≅ hodgeLine R A g :=
  let f := (AbelianScheme.toOverHom φ).left
  have hz : A.zeroSection ≫ f = B.zeroSection :=
    congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom φ))
  let eMod : (Scheme.Modules.pullback f).obj (abelianTopDiff R B g).obj ≅
      (abelianTopDiff R A g).obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff R B g)).symm ≪≫
      { hom := (abelianTopDiffEtaleIso R g φ).hom.hom
        inv := (abelianTopDiffEtaleIso R g φ).inv.hom
        hom_inv_id := by
          rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id]
          rfl
        inv_hom_id := by
          rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id]
          rfl }
  ObjectProperty.isoMk _
    (eqToIso (hodgeLine_obj R B g) ≪≫
      ((Scheme.Modules.pullbackCongr hz).app (abelianTopDiff R B g).obj).symm ≪≫
      ((Scheme.Modules.pullbackComp A.zeroSection f).app (abelianTopDiff R B g).obj).symm ≪≫
      (Scheme.Modules.pullback A.zeroSection).mapIso eMod ≪≫
      eqToIso (hodgeLine_obj R A g).symm)

lemma hodgeLineEtaleIso_hom_hom (R : Type u) [CommRing R] {A B : AbelianScheme (Spec (.of R))}
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    [SmoothOfRelativeDimension g B.toOver.hom] (φ : A ⟶ B)
    [Etale (AbelianScheme.toOverHom φ).left] :
    let f := (AbelianScheme.toOverHom φ).left
    have hz : A.zeroSection ≫ f = B.zeroSection :=
      congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom φ))
    (hodgeLineEtaleIso R g φ).hom.hom =
      eqToHom (hodgeLine_obj R B g) ≫
        (Scheme.Modules.pullbackCongr hz.symm).hom.app (abelianTopDiff R B g).obj ≫
        (Scheme.Modules.pullbackComp A.zeroSection f).inv.app (abelianTopDiff R B g).obj ≫
        (Scheme.Modules.pullback A.zeroSection).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj f (abelianTopDiff R B g)).symm ≫
            (abelianTopDiffEtaleIso R g φ).hom.hom) ≫
        eqToHom (hodgeLine_obj R A g).symm := by
  simp only [hodgeLineEtaleIso, ObjectProperty.isoMk_hom, Iso.trans_hom, Iso.symm_hom,
    eqToIso.hom, Iso.app_inv, Functor.mapIso_hom]
  rfl

lemma hodgeLineEtaleIso_id (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    have : Etale (AbelianScheme.toOverHom (𝟙 A)).left := by
      rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
    hodgeLineEtaleIso R g (𝟙 A) = Iso.refl _ := by
  have : Etale (AbelianScheme.toOverHom (𝟙 A)).left := by
    rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
  apply Iso.ext; apply ObjectProperty.hom_ext
  let : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have hid : (AbelianScheme.toOverHom (𝟙 A)).left = 𝟙 A.toScheme := by
    rw [AbelianScheme.toOverHom_id, Over.id_left]
  let E := abelianFixedRankRelDiff R A g
  have hab_id : (abelianTopDiffEtaleIso R g (𝟙 A)).hom =
      eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj (abelianTopDiff R A g)) hid) ≫
        (InvertibleSheaf.pullbackId A.toScheme).hom.app (abelianTopDiff R A g) := by
    have hdet_eq : ∀ {u : A.toScheme ⟶ A.toScheme} (wu : u = 𝟙 A.toScheme)
        (m₁ : (FiniteLocallyFreeSheaf.FixedRank.pullback u).obj E ⟶ E)
        (hm₁ : m₁ = eqToHom (by rw [wu]) ≫ (FiniteLocallyFreeSheaf.FixedRank.pullbackId A.toScheme g).hom.app E),
        (FiniteLocallyFreeSheaf.pullbackDeterminantIso u g).hom.app E ≫
          (FiniteLocallyFreeSheaf.determinant A.toScheme g).map m₁ =
        eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj (abelianTopDiff R A g)) wu) ≫
          (InvertibleSheaf.pullbackId A.toScheme).hom.app (abelianTopDiff R A g) := by
      intro u wu m₁ hm₁; subst wu; rw [hm₁]
      change (FiniteLocallyFreeSheaf.pullbackDeterminantIso (𝟙 A.toScheme) g).hom.app E ≫
          (FiniteLocallyFreeSheaf.determinant A.toScheme g).map
            ((FiniteLocallyFreeSheaf.FixedRank.pullbackId A.toScheme g).hom.app E) =
        (InvertibleSheaf.pullbackId A.toScheme).hom.app
          ((FiniteLocallyFreeSheaf.determinant A.toScheme g).obj E)
      exact FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_id E
    refine hdet_eq hid (fixedRankCotangentIso R g (𝟙 A)).hom ?_
    apply ObjectProperty.hom_ext; apply ObjectProperty.hom_ext
    simp only [fixedRankCotangentIso, ObjectProperty.isoMk_hom, asIso_hom, Iso.trans_hom,
      eqToIso.hom, ObjectProperty.FullSubcategory.comp_hom]
    have hcot_eq : ∀ {u : A.toScheme ⟶ A.toScheme} [u.IsOver (Spec (.of R))] (wu : u = 𝟙 A.toScheme),
        cotangentMap R u =
          eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj
            (A.toScheme.relativeDifferentials R)) wu) ≫ cotangentMap R (𝟙 A.toScheme) := by
      intro u _ wu; subst wu; simp
    rw [hcot_eq hid]
    have hpull_id : ∀ {M₁ M₂ : A.toScheme.Modules} (e : M₁ = M₂),
        eqToHom (congrArg (Scheme.Modules.pullback (𝟙 A.toScheme)).obj e) ≫
          (Scheme.Modules.pullbackId A.toScheme).hom.app M₂ ≫ eqToHom e.symm =
        (Scheme.Modules.pullbackId A.toScheme).hom.app M₁ := by
      intro M₁ M₂ e; subst e; simp
    have hSubst : ∀ {u : A.toScheme ⟶ A.toScheme} (wu : u = 𝟙 A.toScheme),
        eqToHom (fixedRankPullback_obj_obj u g E) ≫
          eqToHom (congrArg (Scheme.Modules.pullback u).obj (abelianFixedRankRelDiff_obj_obj R A g)) ≫
          eqToHom (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj
            (A.toScheme.relativeDifferentials R)) wu) ≫
          cotangentMap R (𝟙 A.toScheme) ≫
          eqToHom (abelianFixedRankRelDiff_obj_obj R A g).symm =
        ((eqToHom (congrArg (fun h ↦ (FiniteLocallyFreeSheaf.FixedRank.pullback h).obj E) wu) ≫
          (FiniteLocallyFreeSheaf.FixedRank.pullbackId A.toScheme g).hom.app E).hom).hom := by
      intro u wu; subst wu
      simp only [eqToHom_refl, Category.id_comp, cotangentMap_id,
        ObjectProperty.FullSubcategory.comp_hom,
        FiniteLocallyFreeSheaf.FixedRank.pullbackId_hom_app_hom,
        FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
      rw [← Category.assoc _ ((Scheme.Modules.pullbackId A.toScheme).hom.app _),
        Category.assoc (eqToHom _), hpull_id (abelianFixedRankRelDiff_obj_obj R A g)]
      dsimp only [E]; simp
    exact hSubst hid
  have hab_hom := congrArg (fun (m : (InvertibleSheaf.pullback _).obj (abelianTopDiff R A g) ⟶
      abelianTopDiff R A g) ↦ m.hom) hab_id
  rw [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackId_hom_app_hom] at hab_hom
  rw [hodgeLineEtaleIso_hom_hom]
  have hStep : ∀ {u : A.toScheme ⟶ A.toScheme} (wu : u = 𝟙 A.toScheme)
      (hzu : A.zeroSection ≫ u = A.zeroSection)
      (m₀ : ((InvertibleSheaf.pullback u).obj (abelianTopDiff R A g)).obj ⟶
        (abelianTopDiff R A g).obj)
      (hm₀ : m₀ =
        (eqToHom (congrArg (fun h ↦ (InvertibleSheaf.pullback h).obj (abelianTopDiff R A g)) wu)).hom ≫
          eqToHom (InvertibleSheaf.pullback_obj_obj (𝟙 A.toScheme) (abelianTopDiff R A g)) ≫
          (Scheme.Modules.pullbackId A.toScheme).hom.app (abelianTopDiff R A g).obj),
      eqToHom (hodgeLine_obj R A g) ≫
        (Scheme.Modules.pullbackCongr hzu.symm).hom.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullbackComp A.zeroSection u).inv.app (abelianTopDiff R A g).obj ≫
        (Scheme.Modules.pullback A.zeroSection).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj u (abelianTopDiff R A g)).symm ≫ m₀) ≫
        eqToHom (hodgeLine_obj R A g).symm = 𝟙 _ := by
    intro u wu hzu m₀ hm₀; subst wu; rw [hm₀]
    have hc : (Scheme.Modules.pullbackCongr hzu.symm).hom.app (abelianTopDiff R A g).obj =
        (Scheme.Modules.pullbackCongr (Category.comp_id A.zeroSection).symm).hom.app _ := by
      rfl
    have hid_top : eqToHom (InvertibleSheaf.pullback_obj_obj (𝟙 A.toScheme) (abelianTopDiff R A g)).symm ≫
        (eqToHom (rfl : (InvertibleSheaf.pullback (𝟙 A.toScheme)).obj (abelianTopDiff R A g) =
          (InvertibleSheaf.pullback (𝟙 A.toScheme)).obj (abelianTopDiff R A g))).hom ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj (𝟙 A.toScheme) (abelianTopDiff R A g)) ≫
        (Scheme.Modules.pullbackId A.toScheme).hom.app (abelianTopDiff R A g).obj =
        (Scheme.Modules.pullbackId A.toScheme).hom.app (abelianTopDiff R A g).obj := by
      simp
    rw [hid_top]
    have hpc := congrArg ((Scheme.Modules.pullbackComp A.zeroSection (𝟙 A.toScheme)).inv.app _ ≫ ·)
      (Scheme.Modules.pullbackComp_id_hom A.zeroSection (abelianTopDiff R A g).obj)
    simp only [Iso.inv_hom_id_app_assoc] at hpc
    rw [hc]
    slice_lhs 3 4 => rw [← hpc]
    simp [Scheme.Modules.pullbackCongr]
  exact hStep hid (congrArg Over.Hom.left (IsMonHom.one_hom (AbelianScheme.toOverHom (𝟙 A))))
    (abelianTopDiffEtaleIso R g (𝟙 A)).hom.hom hab_hom

end LocalHodgeIso

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
