module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDerivation
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieDualNumberSections
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Deformation.InfinitesimalAut.Local
import TauCeti.Topology.Sheaves.Presheaf

/-!
# Infinitesimal Automorphisms, Cotangent Lifts, and `PolDer`

Over a field `K` and a scheme `X` over `Spec K`:
1. `dualNumberLiftCotangentHom`: for any `g : X[ε] ⟶ Z` over `Spec K` reducing along
   `dualNumberIncl K X` to `g₀ : X ⟶ Z`, extracts `g₀^* Ω¹_{Z/K} ⟶ 𝒪_X` together with its
   evaluation on `d b` and chain rule `dualNumberLiftCotangentHom_comp`.
2. `polDerOfInfinitesimalAut`: extracts a global `K`-derivation `PolDer K X` from an
   infinitesimal automorphism `e : infinitesimalAut (X ↘ Spec (.of K))`, characterized by
   `polDerOfInfinitesimalAut_d_eq`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite DualNumber TrivSqZeroExt
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section DualNumberLift

variable {K : Type} [Field K] {X : Scheme.{0}} [X.Over (Spec (.of K))]

lemma dualNumberIncl_base_dualNumberDeformationProj (z : dualNumberDeformationScheme K X) :
    (dualNumberIncl K X).base ((dualNumberDeformationProj K X).base z) = z := by
  obtain ⟨x, rfl⟩ := (dualNumberDeformationι (X ↘ Spec (.of K))).surjective z
  have h1 : (dualNumberDeformationProj K X).base ((dualNumberIncl K X).base x) = x := by
    rw [← Scheme.Hom.comp_apply, dualNumberIncl_comp_proj]; rfl
  rw [h1]

lemma preimage_dualNumber_lift_eq {Z : Scheme.{0}} (g : dualNumberDeformationScheme K X ⟶ Z)
    (g₀ : X ⟶ Z) (hg₀ : dualNumberIncl K X ≫ g = g₀) (V : Z.Opens) :
    g ⁻¹ᵁ V = dualNumberDeformationProj K X ⁻¹ᵁ (g₀ ⁻¹ᵁ V) := by
  ext z
  change g.base z ∈ V ↔ g₀.base ((dualNumberDeformationProj K X).base z) ∈ V
  have hz : g.base z = g₀.base ((dualNumberDeformationProj K X).base z) := by
    rw [← hg₀, Scheme.Hom.comp_apply, dualNumberIncl_base_dualNumberDeformationProj]
  rw [hz]

lemma dualNumber_appLE_fst {Z : Scheme.{0}} (g : dualNumberDeformationScheme K X ⟶ Z)
    (g₀ : X ⟶ Z) (hg₀ : dualNumberIncl K X ≫ g = g₀) (V : Z.Opens) (a : Γ(Z, V)) :
    ((dualNumberSectionsEquiv K X (g₀ ⁻¹ᵁ V)).symm
        ((g.appLE V (dualNumberDeformationProj K X ⁻¹ᵁ (g₀ ⁻¹ᵁ V))
          (preimage_dualNumber_lift_eq g g₀ hg₀ V).ge).hom a)).fst =
      (g₀.app V).hom a := by
  let π := dualNumberDeformationProj K X
  let x := (dualNumberSectionsEquiv K X (g₀ ⁻¹ᵁ V)).symm
    ((g.appLE V (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V)) (preimage_dualNumber_lift_eq g g₀ hg₀ V).ge).hom a)
  have hle : g₀ ⁻¹ᵁ V ≤ dualNumberIncl K X ⁻¹ᵁ (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V)) := by
    rw [← Scheme.Hom.comp_preimage, dualNumberIncl_comp_proj]; rfl
  have h1 := RingHom.congr_fun
    (appLE_incl_comp_dualNumberToSections K X (g₀ ⁻¹ᵁ V) hle) x
  simp only [RingHom.comp_apply, RingHom.coe_coe, fstHom_apply] at h1
  rw [← h1]
  have hx : dualNumberToSections K X (g₀ ⁻¹ᵁ V) x =
      (g.appLE V (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V)) (preimage_dualNumber_lift_eq g g₀ hg₀ V).ge).hom a :=
    (dualNumberSectionsEquiv K X (g₀ ⁻¹ᵁ V)).apply_symm_apply _
  rw [hx, ← RingHom.comp_apply, ← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  exact (ConcreteCategory.congr_hom (Scheme.Hom.congr_appLE _ hg₀ V (g₀ ⁻¹ᵁ V) _ le_rfl) a).trans
    (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app g₀) a)

/-- The `K`-derivation `𝒪_Z → (g₀)_* 𝒪_X` extracted from a lift `g : X[ε] ⟶ Z` of `g₀ : X ⟶ Z`. -/
def dualNumberLiftDerivation {Z : Scheme.{0}} [Z.Over (Spec (.of K))]
    (g : dualNumberDeformationScheme K X ⟶ Z) (g₀ : X ⟶ Z)
    (hg_over : g ≫ (Z ↘ Spec (.of K)) = dualNumberDeformationProj K X ≫ (X ↘ Spec (.of K)))
    (hg₀ : dualNumberIncl K X ≫ g = g₀) :
    ((Scheme.Modules.pushforward g₀).obj (𝟙_ X.Modules)).Derivation K where
  d {V} :=
    { toFun := fun a ↦
        ((dualNumberSectionsEquiv K X (g₀ ⁻¹ᵁ V.unop)).symm
          ((g.appLE V.unop (dualNumberDeformationProj K X ⁻¹ᵁ (g₀ ⁻¹ᵁ V.unop))
            (preimage_dualNumber_lift_eq g g₀ hg₀ V.unop).ge).hom a)).snd
      map_zero' := by simp only [map_zero, snd_zero]; rfl
      map_add' := fun a b ↦ by simp only [map_add, snd_add]; rfl }
  d_mul {V} a b := by
    let π := dualNumberDeformationProj K X
    let e := dualNumberSectionsEquiv K X (g₀ ⁻¹ᵁ V.unop)
    let hle := (preimage_dualNumber_lift_eq g g₀ hg₀ V.unop).ge
    have hmul := congrArg TrivSqZeroExt.snd
      (map_mul (e.symm.toRingHom.comp (g.appLE V.unop (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V.unop)) hle).hom) a b)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul] at hmul
    rw [dualNumber_appLE_fst g g₀ hg₀ V.unop a, dualNumber_appLE_fst g g₀ hg₀ V.unop b] at hmul
    change (e.symm ((g.appLE V.unop (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V.unop)) hle).hom (a * b))).snd = _
    rw [hmul, mul_comm (snd _) ((CommRingCat.Hom.hom (Scheme.Hom.app g₀ V.unop)) b)]
    rfl
  d_map {V₁ V₂} i a := by
    let π := dualNumberDeformationProj K X
    let Xε := dualNumberDeformationScheme K X
    have hnat_g : g.appLE V₁.unop (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V₁.unop))
          (preimage_dualNumber_lift_eq g g₀ hg₀ V₁.unop).ge ≫
          Xε.presheaf.map ((Opens.map π.base).map ((Opens.map g₀.base).map i.unop)).op =
        Z.presheaf.map i ≫
          g.appLE V₂.unop (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V₂.unop))
            (preimage_dualNumber_lift_eq g g₀ hg₀ V₂.unop).ge := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have h2 := ConcreteCategory.congr_hom hnat_g a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    have h3 := congrArg (dualNumberSectionsEquiv K X (g₀ ⁻¹ᵁ V₂.unop)).symm h2
    rw [dualNumberSectionsEquiv_symm_natural] at h3
    have h4 := (congrArg TrivSqZeroExt.snd h3).symm
    simp only [snd_add, snd_inl, snd_inr, zero_add] at h4
    exact h4
  d_app {V} c := by
    let π := dualNumberDeformationProj K X
    have h1 : (g.appLE V.unop (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V.unop))
          (preimage_dualNumber_lift_eq g g₀ hg₀ V.unop).ge).hom
          (((Z.baseRingToStructurePresheaf K).app V).hom c) =
        (π.app (g₀ ⁻¹ᵁ V.unop)).hom
          (((X.baseRingToStructurePresheaf K).app (op (g₀ ⁻¹ᵁ V.unop))).hom c) := by
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE,
        ← RingHom.comp_apply, ← CommRingCat.hom_comp,
        ← RingHom.comp_apply, ← CommRingCat.hom_comp,
        Category.assoc, Category.assoc]
      have hL : (Z ↘ Spec (.of K)).appLE ⊤ V.unop (by simp) ≫
            g.appLE V.unop (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V.unop))
              (preimage_dualNumber_lift_eq g g₀ hg₀ V.unop).ge =
          (g ≫ (Z ↘ Spec (.of K))).appLE ⊤ (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V.unop)) (by simp) :=
        Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
      have hR : (X ↘ Spec (.of K)).appLE ⊤ (g₀ ⁻¹ᵁ V.unop) (by simp) ≫ π.app (g₀ ⁻¹ᵁ V.unop) =
          (π ≫ (X ↘ Spec (.of K))).appLE ⊤ (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V.unop)) (by simp) := by
        rw [← Scheme.Hom.appLE_eq_app π]
        exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
      rw [hL, Scheme.Hom.congr_appLE _ hg_over ⊤ (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V.unop)) (by simp) (by simp),
        ← hR]
    change ((dualNumberSectionsEquiv K X (g₀ ⁻¹ᵁ V.unop)).symm
      ((g.appLE V.unop (π ⁻¹ᵁ (g₀ ⁻¹ᵁ V.unop))
        (preimage_dualNumber_lift_eq g g₀ hg₀ V.unop).ge).hom
        (((Z.baseRingToStructurePresheaf K).app V).hom c))).snd = 0
    rw [h1, dualNumberSectionsEquiv_symm_inl]
    rfl

/-- The `𝒪_X`-linear map `g₀^* Ω¹_{Z/K} ⟶ 𝒪_X` extracted from `g : X[ε] ⟶ Z` lifting `g₀`. -/
def dualNumberLiftCotangentHom {Z : Scheme.{0}} [Z.Over (Spec (.of K))]
    (g : dualNumberDeformationScheme K X ⟶ Z) (g₀ : X ⟶ Z)
    (hg_over : g ≫ (Z ↘ Spec (.of K)) = dualNumberDeformationProj K X ≫ (X ↘ Spec (.of K)))
    (hg₀ : dualNumberIncl K X ≫ g = g₀) :
    (Scheme.Modules.pullback g₀).obj (Z.relativeDifferentials K) ⟶ 𝟙_ X.Modules :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g₀).homEquiv _ _).symm
    ((Z.relativeDifferentialsHomEquiv K _).symm (dualNumberLiftDerivation g g₀ hg_over hg₀))

lemma dualNumberLiftCotangentHom_app_pullbackSections_d {Z : Scheme.{0}} [Z.Over (Spec (.of K))]
    (g : dualNumberDeformationScheme K X ⟶ Z) (g₀ : X ⟶ Z)
    (hg_over : g ≫ (Z ↘ Spec (.of K)) = dualNumberDeformationProj K X ≫ (X ↘ Spec (.of K)))
    (hg₀ : dualNumberIncl K X ≫ g = g₀) (V : Z.Opens) (b : Γ(Z, V)) :
    (dualNumberLiftCotangentHom g g₀ hg_over hg₀).app (g₀ ⁻¹ᵁ V)
        (g₀.pullbackSections (Z.relativeDifferentials K) V
          ((Z.universalDerivation K).d (X := op V) b)) =
      ((dualNumberSectionsEquiv K X (g₀ ⁻¹ᵁ V)).symm
        ((g.appLE V (dualNumberDeformationProj K X ⁻¹ᵁ (g₀ ⁻¹ᵁ V))
          (preimage_dualNumber_lift_eq g g₀ hg₀ V).ge).hom b)).snd := by
  have h1 : (Scheme.Modules.pullbackPushforwardAdjunction g₀).homEquiv _ _
      (dualNumberLiftCotangentHom g g₀ hg_over hg₀) =
      (Z.relativeDifferentialsHomEquiv K _).symm (dualNumberLiftDerivation g g₀ hg_over hg₀) :=
    Equiv.apply_symm_apply _ _
  refine (Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply g₀
    (dualNumberLiftCotangentHom g g₀ hg_over hg₀) V _).symm.trans ?_
  erw [h1]
  exact congrArg (fun D ↦ D.d (X := op V) b)
    (Z.relativeDifferentialsHomEquiv_symm_fac K (dualNumberLiftDerivation g g₀ hg_over hg₀))

lemma dualNumberLiftCotangentHom_comp {Z Y : Scheme.{0}} [Z.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] (g : dualNumberDeformationScheme K X ⟶ Z) (g₀ : X ⟶ Z)
    (hg_over : g ≫ (Z ↘ Spec (.of K)) = dualNumberDeformationProj K X ≫ (X ↘ Spec (.of K)))
    (hg₀ : dualNumberIncl K X ≫ g = g₀) (m : Z ⟶ Y) [m.IsOver (Spec (.of K))] (g' : X ⟶ Y)
    (hg' : g₀ ≫ m = g') :
    dualNumberLiftCotangentHom (g ≫ m) g'
        (by rw [Category.assoc, HomIsOver.comp_over, hg_over])
        (by rw [← Category.assoc, hg₀, hg']) =
      (Scheme.Modules.pullbackCongr hg'.symm).hom.app (Y.relativeDifferentials K) ≫
        (Scheme.Modules.pullbackComp g₀ m).inv.app (Y.relativeDifferentials K) ≫
        (Scheme.Modules.pullback g₀).map (cotangentMap K m) ≫
        dualNumberLiftCotangentHom g g₀ hg_over hg₀ := by
  subst hg'
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp]
  apply pullback_relativeDifferentials_hom_ext
  intro V b
  erw [dualNumberLiftCotangentHom_app_pullbackSections_d,
    Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections,
    cotangentMap_app_pullbackSections_d, dualNumberLiftCotangentHom_app_pullbackSections_d]
  have happ : (g ≫ m).appLE V (dualNumberDeformationProj K X ⁻¹ᵁ ((g₀ ≫ m) ⁻¹ᵁ V))
        (preimage_dualNumber_lift_eq (g ≫ m) (g₀ ≫ m)
          (by rw [← Category.assoc, hg₀]) V).ge =
      m.app V ≫ g.appLE (m ⁻¹ᵁ V) (dualNumberDeformationProj K X ⁻¹ᵁ (g₀ ⁻¹ᵁ (m ⁻¹ᵁ V)))
        (preimage_dualNumber_lift_eq g g₀ hg₀ (m ⁻¹ᵁ V)).ge := by
    rw [← Scheme.Hom.appLE_eq_app m, Scheme.Hom.appLE_comp_appLE]
    rfl
  exact congrArg (fun z ↦ ((dualNumberSectionsEquiv K X ((g₀ ≫ m) ⁻¹ᵁ V)).symm z).snd)
    (ConcreteCategory.congr_hom happ b)

end DualNumberLift

section InfinitesimalAutPolDer

variable (K : Type) [Field K] (X : Scheme.{0}) [X.Over (Spec (.of K))]

lemma infinitesimalAut_proj_over_base (e : infinitesimalAut (X ↘ Spec (.of K))) :
    (e.val.asIso.hom.left ≫ dualNumberDeformationProj K X) ≫ (X ↘ Spec (.of K)) =
      dualNumberDeformationProj K X ≫ (X ↘ Spec (.of K)) := by
  have hc : dualNumberDeformationProj K X ≫ (X ↘ Spec (.of K)) =
      dualNumberDeformationOver K X ≫ Spec.map (CommRingCat.ofHom (algebraMap K K[ε])) :=
    pullback.condition
  rw [Category.assoc, hc, ← Category.assoc, Over.w e.val.asIso.hom]

lemma infinitesimalAut_proj_incl (e : infinitesimalAut (X ↘ Spec (.of K))) :
    dualNumberIncl K X ≫ (e.val.asIso.hom.left ≫ dualNumberDeformationProj K X) = 𝟙 X := by
  rw [← Category.assoc, (mem_infinitesimalAut_iff _ _).1 e.2, dualNumberIncl_comp_proj]

/-- The `𝒪_X`-linear map `Ω¹_{X/K} ⟶ 𝒪_X` associated to an infinitesimal automorphism `e`. -/
def cotangentHomOfInfinitesimalAut (e : infinitesimalAut (X ↘ Spec (.of K))) :
    X.relativeDifferentials K ⟶ 𝟙_ X.Modules :=
  (Scheme.Modules.pullbackId X).inv.app (X.relativeDifferentials K) ≫
    dualNumberLiftCotangentHom (e.val.asIso.hom.left ≫ dualNumberDeformationProj K X) (𝟙 X)
      (infinitesimalAut_proj_over_base K X e) (infinitesimalAut_proj_incl K X e)

/-- The global derivation `PolDer K X` associated to an infinitesimal automorphism `e`. -/
def polDerOfInfinitesimalAut (e : infinitesimalAut (X ↘ Spec (.of K))) : PolDer K X :=
  polDerOfDerivation (X.relativeDifferentialsHomEquiv K _ (cotangentHomOfInfinitesimalAut K X e))

lemma polDerOfInfinitesimalAut_d_eq (e : infinitesimalAut (X ↘ Spec (.of K)))
    (W : X.Opens) (a : Γ(X, W)) :
    let π := dualNumberDeformationProj K X
    let eHom := e.val.asIso.hom.left
    have hpre : π ⁻¹ᵁ W ≤ eHom ⁻¹ᵁ (π ⁻¹ᵁ W) := fun z hz ↦ by
      change π.base (eHom.base z) ∈ W
      rw [infinitesimalAut_base_apply (X ↘ Spec (.of K)) e z]
      exact hz
    (eHom.appLE (π ⁻¹ᵁ W) (π ⁻¹ᵁ W) hpre).hom (π.app W a) =
      dualNumberSectionsEquiv K X W (inl a + inr ((polDerOfInfinitesimalAut K X e).d W a)) := by
  intro π eHom hpre
  apply (dualNumberSectionsEquiv K X W).symm.injective
  rw [(dualNumberSectionsEquiv K X W).symm_apply_apply]
  let U₀ : X.Opens := (𝟙 X : X ⟶ X) ⁻¹ᵁ W
  have hid_w : U₀ = W := by ext; rfl
  let i : W ⟶ U₀ := eqToHom hid_w.symm
  let s : Γ(dualNumberDeformationScheme K X, π ⁻¹ᵁ U₀) :=
    ((eHom ≫ π).appLE W (π ⁻¹ᵁ U₀)
      (preimage_dualNumber_lift_eq (eHom ≫ π) (𝟙 X)
        (infinitesimalAut_proj_incl K X e) W).ge).hom a
  have happ : ((dualNumberDeformationScheme K X).presheaf.map
        ((Opens.map π.base).map i).op).hom s =
      (eHom.appLE (π ⁻¹ᵁ W) (π ⁻¹ᵁ W) hpre).hom (π.app W a) := by
    have hcomp : (eHom ≫ π).appLE W (π ⁻¹ᵁ U₀)
          (preimage_dualNumber_lift_eq (eHom ≫ π) (𝟙 X)
            (infinitesimalAut_proj_incl K X e) W).ge ≫
        (dualNumberDeformationScheme K X).presheaf.map ((Opens.map π.base).map i).op =
        π.app W ≫ eHom.appLE (π ⁻¹ᵁ W) (π ⁻¹ᵁ W) hpre := by
      rw [Scheme.Hom.appLE_map, ← Scheme.Hom.appLE_eq_app π, Scheme.Hom.appLE_comp_appLE]
    exact (ConcreteCategory.congr_hom hcomp a).trans rfl
  have hres := dualNumberSectionsEquiv_symm_natural K X i s
  rw [happ] at hres
  rw [hres]
  have hfst : (X.presheaf.map i.op).hom ((dualNumberSectionsEquiv K X U₀).symm s).fst = a := by
    have h1 : ((dualNumberSectionsEquiv K X U₀).symm s).fst = a :=
      (dualNumber_appLE_fst (eHom ≫ π) (𝟙 X) (infinitesimalAut_proj_incl K X e) W a).trans
        (by rw [Scheme.Hom.id_app]; rfl)
    have h_i : (X.presheaf.map i.op).hom a = a := by
      dsimp only [i]
      change (X.presheaf.map (eqToHom (rfl : W = W)).op).hom a = a
      simp
    exact (congrArg (X.presheaf.map i.op).hom h1).trans h_i
  have hsnd : (X.presheaf.map i.op).hom ((dualNumberSectionsEquiv K X U₀).symm s).snd =
      (polDerOfInfinitesimalAut K X e).d W a := by
    have hder : (polDerOfInfinitesimalAut K X e).d W a =
        (cotangentHomOfInfinitesimalAut K X e).app W ((X.universalDerivation K).d (X := op W) a) := by
      dsimp only [polDerOfInfinitesimalAut, polDerOfDerivation_d]
      rw [Scheme.relativeDifferentialsHomEquiv_apply]
      rfl
    let φ := dualNumberLiftCotangentHom (eHom ≫ π) (𝟙 X)
      (infinitesimalAut_proj_over_base K X e) (infinitesimalAut_proj_incl K X e)
    have heval : ((dualNumberSectionsEquiv K X U₀).symm s).snd =
        φ.app U₀ ((𝟙 X : X ⟶ X).pullbackSections (X.relativeDifferentials K) W
          ((X.universalDerivation K).d (X := op W) a)) :=
      (dualNumberLiftCotangentHom_app_pullbackSections_d
        (eHom ≫ π) (𝟙 X) (infinitesimalAut_proj_over_base K X e)
        (infinitesimalAut_proj_incl K X e) W a).symm
    change (X.presheaf.map i.op).hom ((dualNumberSectionsEquiv K X U₀).symm s).snd = _
    rw [heval]
    have hnat : (X.presheaf.map i.op).hom
          (φ.app U₀ ((𝟙 X : X ⟶ X).pullbackSections (X.relativeDifferentials K) W
            ((X.universalDerivation K).d (X := op W) a))) =
        φ.app W (((Scheme.Modules.pullback (𝟙 X)).obj (X.relativeDifferentials K)).presheaf.map i.op
          ((𝟙 X : X ⟶ X).pullbackSections (X.relativeDifferentials K) W
            ((X.universalDerivation K).d (X := op W) a))) :=
      (PresheafOfModules.naturality_apply φ.val i.op _).symm
    rw [hnat, hder]
    change φ.app W _ =
      φ.app W (((Scheme.Modules.pullbackId X).inv.app (X.relativeDifferentials K)).app W
        ((X.universalDerivation K).d (X := op W) a))
    congr 1
    apply (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackId X).hom.app (X.relativeDifferentials K)).app W)).injective
    have hnat2 : (((Scheme.Modules.pullbackId X).hom.app (X.relativeDifferentials K)).app W)
          (((Scheme.Modules.pullback (𝟙 X)).obj (X.relativeDifferentials K)).presheaf.map i.op
            ((𝟙 X : X ⟶ X).pullbackSections (X.relativeDifferentials K) W
              ((X.universalDerivation K).d (X := op W) a))) =
        ((X.relativeDifferentials K).presheaf.map i.op)
          ((((Scheme.Modules.pullbackId X).hom.app (X.relativeDifferentials K)).app U₀)
            ((𝟙 X : X ⟶ X).pullbackSections (X.relativeDifferentials K) W
              ((X.universalDerivation K).d (X := op W) a))) :=
      PresheafOfModules.naturality_apply
        ((Scheme.Modules.pullbackId X).hom.app (X.relativeDifferentials K)).val i.op _
    have hpbid : (((Scheme.Modules.pullbackId X).hom.app (X.relativeDifferentials K)).app U₀)
          ((𝟙 X : X ⟶ X).pullbackSections (X.relativeDifferentials K) W
            ((X.universalDerivation K).d (X := op W) a)) =
        (X.relativeDifferentials K).presheaf.map (eqToHom hid_w).op
          ((X.universalDerivation K).d (X := op W) a) := by
      have hp := Scheme.Hom.pullbackSections_id (X.relativeDifferentials K) W
        ((X.universalDerivation K).d (X := op W) a)
      change (((Scheme.Modules.pullbackId X).hom.app (X.relativeDifferentials K)).app W) _ =
        (X.relativeDifferentials K).presheaf.map (eqToHom (rfl : W = W)).op
          ((X.universalDerivation K).d (X := op W) a)
      rw [eqToHom_refl, op_id, (X.relativeDifferentials K).presheaf.map_id]
      exact hp.trans rfl
    have h_inv_hom : (((Scheme.Modules.pullbackId X).hom.app (X.relativeDifferentials K)).app W)
          ((((Scheme.Modules.pullbackId X).inv.app (X.relativeDifferentials K)).app W)
            ((X.universalDerivation K).d (X := op W) a)) =
        (X.universalDerivation K).d (X := op W) a := by
      have hcomp := Iso.inv_hom_id_app (Scheme.Modules.pullbackId X) (X.relativeDifferentials K)
      have hcomp_app := congrArg (fun ψ ↦ Scheme.Modules.Hom.app ψ W) hcomp
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at hcomp_app
      exact (ConcreteCategory.congr_hom hcomp_app _).trans (ConcreteCategory.id_apply _)
    have hcomp_id : ((X.relativeDifferentials K).presheaf.map i.op)
          (((X.relativeDifferentials K).presheaf.map (eqToHom hid_w).op)
            ((X.universalDerivation K).d (X := op W) a)) =
        (X.universalDerivation K).d (X := op W) a := by
      dsimp only [i]
      change ((X.relativeDifferentials K).presheaf.map (eqToHom (rfl : W = W)).op)
          (((X.relativeDifferentials K).presheaf.map (eqToHom (rfl : W = W)).op) _) = _
      simp
      rfl
    exact (hnat2.trans (by rw [hpbid]; exact hcomp_id)).trans h_inv_hom.symm
  rw [hfst, hsnd]

end InfinitesimalAutPolDer

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
