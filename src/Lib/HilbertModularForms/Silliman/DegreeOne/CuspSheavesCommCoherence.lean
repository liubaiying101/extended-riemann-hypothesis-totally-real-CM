module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesOverlapHelpers
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistChart
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistPullback
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Pullback Coherence & Canonical Chart Trivialization (`g = 1`)

Proves:
1. `pullbackTwistIso_comp_compat`: functorial compatibility of `pullbackTwistIso` across a
   commutative diagram of schemes.
2. `trivializeChartGen`, `trivializeChartGen_hom_app_top`, `trivializeChartGen_comp_compat`:
   canonical affine trivialization `f^* 𝒪_{ℙ¹}(n) ≅ 𝟙_{Spec R₀}` along `s₁ = chartGenerator n (coord 1)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section PullbackTwistCoherence

attribute [local instance] MvPolynomial.gradedAlgebra trivMulActionFinTwo

private lemma pullbackComp_inv_map_hom {U X Y W : Scheme.{0}}
    (i : U ⟶ X) (π : X ⟶ Y) (g : Y ⟶ W) (M : W.Modules) :
    (Scheme.Modules.pullbackComp i π).inv.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullback i).map ((Scheme.Modules.pullbackComp π g).hom.app M) =
      (Scheme.Modules.pullbackComp (i ≫ π) g).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.assoc i π g)).hom.app M ≫
        (Scheme.Modules.pullbackComp i (π ≫ g)).inv.app M := by
  rw [← cancel_epi ((Scheme.Modules.pullbackComp i π).hom.app ((Scheme.Modules.pullback g).obj M)),
    Iso.hom_inv_id_app_assoc, ← cancel_mono ((Scheme.Modules.pullbackComp i (π ≫ g)).hom.app M)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]

private lemma pullbackComp_map_inv_hom {U X Z W : Scheme.{0}}
    (i : U ⟶ X) (ν : X ⟶ Z) (f : Z ⟶ W) (M : W.Modules) :
    (Scheme.Modules.pullback i).map ((Scheme.Modules.pullbackComp ν f).inv.app M) ≫
        (Scheme.Modules.pullbackComp i ν).hom.app ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullbackComp i (ν ≫ f)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.assoc i ν f).symm).hom.app M ≫
        (Scheme.Modules.pullbackComp (i ≫ ν) f).inv.app M := by
  rw [← cancel_epi ((Scheme.Modules.pullback i).map ((Scheme.Modules.pullbackComp ν f).hom.app M)),
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← cancel_mono ((Scheme.Modules.pullbackComp (i ≫ ν) f).hom.app M)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

private lemma pullbackComp_inv_comp_congr {U Z W : Scheme.{0}} {h₁ h₂ : U ⟶ Z} (hp : h₁ = h₂)
    (f : Z ⟶ W) (M : W.Modules) :
    (Scheme.Modules.pullbackComp h₁ f).inv.app M ≫
        (Scheme.Modules.pullbackCongr hp).hom.app ((Scheme.Modules.pullback f).obj M) =
      (Scheme.Modules.pullbackCongr (congrArg (· ≫ f) hp)).hom.app M ≫
        (Scheme.Modules.pullbackComp h₂ f).inv.app M := by
  rw [← cancel_epi ((Scheme.Modules.pullbackComp h₁ f).hom.app M),
    Iso.hom_inv_id_app_assoc, ← cancel_mono ((Scheme.Modules.pullbackComp h₂ f).hom.app M)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app hp f M]
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]

lemma pullbackTwistIso_comp_compat {U V X Y Z W : Scheme.{0}}
    (q : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y) (π : X ⟶ Y) (ν : X ⟶ Z) (pV : V ⟶ Z)
    (g : Y ⟶ W) (f : Z ⟶ W)
    (hsq : iU ≫ π = q ≫ iV) (hXY : π ≫ g = ν ≫ f) (hVZ : iV ≫ g = pV ≫ f)
    (hUZ : iU ≫ ν = q ≫ pV)
    (E_Y : FiniteLocallyFreeSheaf Y) (M : W.Modules) (N : Z.Modules)
    (e1 : E_Y.obj ≅ (Scheme.Modules.pullback g).obj M)
    (e2 : (Scheme.Modules.pullback f).obj M ≅ N) :
    (Scheme.Modules.pullbackCongr hsq.symm).hom.app E_Y.obj ≫
        (Scheme.Modules.pullbackComp iU π).inv.app E_Y.obj ≫
        (Scheme.Modules.pullback iU).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_Y).symm ≫
            (pullbackTwistIso π ν g f hXY E_Y M N e1 e2).hom) ≫
        (Scheme.Modules.pullbackComp iU ν).hom.app N =
      (Scheme.Modules.pullbackComp q iV).inv.app E_Y.obj ≫
        (Scheme.Modules.pullback q).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj iV E_Y).symm ≫
            (pullbackTwistIso iV pV g f hVZ E_Y M N e1 e2).hom) ≫
        (Scheme.Modules.pullbackComp q pV).hom.app N ≫
        (Scheme.Modules.pullbackCongr hUZ.symm).hom.app N := by
  have h1 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E_Y).symm ≫
        (pullbackTwistIso π ν g f hXY E_Y M N e1 e2).hom =
      (Scheme.Modules.pullback π).map e1.hom ≫ (Scheme.Modules.pullbackComp π g).hom.app M ≫
        (Scheme.Modules.pullbackCongr hXY).hom.app M ≫ (Scheme.Modules.pullbackComp ν f).inv.app M ≫
        (Scheme.Modules.pullback ν).map e2.hom := by
    dsimp only [pullbackTwistIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
      Functor.mapIso_hom, eqToIso.hom]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h2 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj iV E_Y).symm ≫
        (pullbackTwistIso iV pV g f hVZ E_Y M N e1 e2).hom =
      (Scheme.Modules.pullback iV).map e1.hom ≫ (Scheme.Modules.pullbackComp iV g).hom.app M ≫
        (Scheme.Modules.pullbackCongr hVZ).hom.app M ≫ (Scheme.Modules.pullbackComp pV f).inv.app M ≫
        (Scheme.Modules.pullback pV).map e2.hom := by
    dsimp only [pullbackTwistIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv,
      Functor.mapIso_hom, eqToIso.hom]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h1, h2]
  simp only [Functor.map_comp, Category.assoc]
  have hnat_e1_L := reassoc_of% ((Scheme.Modules.pullbackComp iU π).inv.naturality e1.hom).symm
  have hnat_e1_R := reassoc_of% ((Scheme.Modules.pullbackComp q iV).inv.naturality e1.hom).symm
  have hnat_e1_C := reassoc_of% ((Scheme.Modules.pullbackCongr hsq.symm).hom.naturality e1.hom).symm
  have hnat_e2_L := ((Scheme.Modules.pullbackComp iU ν).hom.naturality e2.hom)
  have hnat_e2_R := reassoc_of% ((Scheme.Modules.pullbackComp q pV).hom.naturality e2.hom)
  have hnat_e2_C := ((Scheme.Modules.pullbackCongr hUZ.symm).hom.naturality e2.hom)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_e1_L hnat_e1_R hnat_e1_C hnat_e2_L hnat_e2_R hnat_e2_C
  rw [hnat_e1_L, hnat_e1_C, hnat_e1_R, hnat_e2_L, hnat_e2_R, hnat_e2_C]
  refine congrArg ((Scheme.Modules.pullback (q ≫ iV)).map e1.hom ≫ ·) ?_
  rw [reassoc_of% (pullbackComp_inv_map_hom iU π g M),
    reassoc_of% (pullbackComp_inv_map_hom q iV g M),
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc iU hXY M,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc q hVZ M,
    reassoc_of% (pullbackComp_map_inv_hom iU ν f M),
    reassoc_of% (pullbackComp_map_inv_hom q pV f M)]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc hsq.symm g M,
    reassoc_of% (pullbackComp_inv_comp_congr hUZ.symm f M)]
  refine congrArg ((Scheme.Modules.pullbackComp (q ≫ iV) g).hom.app M ≫ ·) ?_
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]

def trivializeChartGenModEquiv (R_base R₀ : Type) [CommRing R_base] [CommRing R₀] (n : ℕ)
    (f : Spec (.of R₀) ⟶ projectiveLine R_base)
    (hpre : f ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base))
      (projectiveLine.coord R_base 1) = ⊤) :
    (moduleSpecΓFunctor (R := CommRingCat.of R₀)).obj
        ((Scheme.Modules.pullback f).obj (𝒪_proj1 R_base (n : ℤ)).obj) ≃ₗ[CommRingCat.of R₀]
      (moduleSpecΓFunctor (R := CommRingCat.of R₀)).obj (𝟙_ (Spec (.of R₀)).Modules) :=
  let L := (Scheme.Modules.pullback f).obj (𝒪_proj1 R_base (n : ℤ)).obj
  let eL : Γ(Spec (.of R₀), ⊤) ≃ₗ[Γ(Spec (.of R₀), ⊤)] Γ(L, ⊤) :=
    LinearEquiv.ofBijective _ (pullback_chartGenerator_bijective R_base n 1 f hpre)
  let eU : Γ(Spec (.of R₀), ⊤) ≃ₗ[Γ(Spec (.of R₀), ⊤)] Γ(𝟙_ (Spec (.of R₀)).Modules, ⊤) :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  AddEquiv.toLinearEquiv
    (L.moduleSpecΓAddEquiv.trans ((eL.symm.trans eU).toAddEquiv.trans
      (𝟙_ (Spec (.of R₀)).Modules).moduleSpecΓAddEquiv.symm))
    fun r x ↦ by
      dsimp only [AddEquiv.trans_apply]
      rw [L.moduleSpecΓAddEquiv_smul r x,
        ← (𝟙_ (Spec (.of R₀)).Modules).moduleSpecΓAddEquiv_symm_smul r]
      exact congrArg (𝟙_ (Spec (.of R₀)).Modules).moduleSpecΓAddEquiv.symm
        ((eL.symm.trans eU).map_smul ((Scheme.ΓSpecIso (.of R₀)).inv r) (L.moduleSpecΓAddEquiv x))

def trivializeChartGen (R_base R₀ : Type) [CommRing R_base] [CommRing R₀] (n : ℕ)
    (f : Spec (.of R₀) ⟶ projectiveLine R_base)
    (hpre : f ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base))
      (projectiveLine.coord R_base 1) = ⊤) :
    (Scheme.Modules.pullback f).obj (𝒪_proj1 R_base (n : ℤ)).obj ≅
      𝟙_ (Spec (.of R₀)).Modules := by
  let L := (Scheme.Modules.pullback f).obj (𝒪_proj1 R_base (n : ℤ)).obj
  let E₀ : FiniteLocallyFreeSheaf (projectiveLine R_base) :=
    (InvertibleSheaf.toFiniteLocallyFree (projectiveLine R_base)).obj (𝒪_proj1 R_base (n : ℤ))
  have _ : (𝒪_proj1 R_base (n : ℤ)).obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveLine R_base)).obj E₀).property
  have _ : L.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f _
  have _ : (𝟙_ (Spec (.of R₀)).Modules).IsQuasicoherent := inferInstance
  let eMod := trivializeChartGenModEquiv R_base R₀ n f hpre
  let mHom : (moduleSpecΓFunctor (R := CommRingCat.of R₀)).obj L ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of R₀)).obj (𝟙_ (Spec (.of R₀)).Modules) :=
    toModHom eMod.toLinearMap
  have hbij := Scheme.Modules.moduleSpecΓFunctor_map_bijective L (𝟙_ (Spec (.of R₀)).Modules)
  let φ : L ⟶ 𝟙_ (Spec (.of R₀)).Modules := (hbij.2 mHom).choose
  have hφ : (moduleSpecΓFunctor (R := CommRingCat.of R₀)).map φ = mHom := (hbij.2 mHom).choose_spec
  have _ : IsIso mHom := ⟨⟨toModHom eMod.symm.toLinearMap,
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ eMod.symm_apply_apply x),
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ eMod.apply_symm_apply x)⟩⟩
  have _ : IsIso ((moduleSpecΓFunctor (R := CommRingCat.of R₀)).map φ) := by rw [hφ]; infer_instance
  have _ : IsIso φ := Scheme.Modules.isIso_of_isIso_moduleSpecΓFunctor_map φ
  exact asIso φ

lemma trivializeChartGen_hom_app_top (R_base R₀ : Type) [CommRing R_base] [CommRing R₀] (n : ℕ)
    (f : Spec (.of R₀) ⟶ projectiveLine R_base)
    (hpre : f ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base))
      (projectiveLine.coord R_base 1) = ⊤) :
    (trivializeChartGen R_base R₀ n f hpre).hom.app ⊤
        (f.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj
          (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base))
            (projectiveLine.coord R_base 1)) ⊤ hpre.ge
          (Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R_base 1)
            (projectiveLine.coord_mem R_base 1) _ le_rfl)) =
      (1 : Γ(Spec (.of R₀), ⊤)) := by
  dsimp only [trivializeChartGen]
  let L := (Scheme.Modules.pullback f).obj (𝒪_proj1 R_base (n : ℤ)).obj
  let E₀ : FiniteLocallyFreeSheaf (projectiveLine R_base) :=
    (InvertibleSheaf.toFiniteLocallyFree (projectiveLine R_base)).obj (𝒪_proj1 R_base (n : ℤ))
  have _ : (𝒪_proj1 R_base (n : ℤ)).obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveLine R_base)).obj E₀).property
  have _ : L.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f _
  let b : Γ(L, ⊤) := f.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj _ ⊤ hpre.ge
    (Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R_base 1)
      (projectiveLine.coord_mem R_base 1) _ le_rfl)
  let eMod := trivializeChartGenModEquiv R_base R₀ n f hpre
  let mHom : (moduleSpecΓFunctor (R := CommRingCat.of R₀)).obj L ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of R₀)).obj (𝟙_ (Spec (.of R₀)).Modules) :=
    toModHom eMod.toLinearMap
  let φ := (Scheme.Modules.moduleSpecΓFunctor_map_bijective L (𝟙_ (Spec (.of R₀)).Modules)).2 mHom |>.choose
  have hφ : (moduleSpecΓFunctor (R := CommRingCat.of R₀)).map φ = mHom :=
    (Scheme.Modules.moduleSpecΓFunctor_map_bijective L (𝟙_ (Spec (.of R₀)).Modules)).2 mHom |>.choose_spec
  refine (𝟙_ (Spec (.of R₀)).Modules).moduleSpecΓAddEquiv.symm.injective ?_
  have hnat := Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality φ b
  rw [hφ] at hnat
  refine hnat.trans ?_
  let eL : Γ(Spec (.of R₀), ⊤) ≃ₗ[Γ(Spec (.of R₀), ⊤)] Γ(L, ⊤) :=
    LinearEquiv.ofBijective _ (pullback_chartGenerator_bijective R_base n 1 f hpre)
  change (𝟙_ (Spec (.of R₀)).Modules).moduleSpecΓAddEquiv.symm
    (eL.symm (L.moduleSpecΓAddEquiv (L.moduleSpecΓAddEquiv.symm b))) = _
  rw [L.moduleSpecΓAddEquiv.apply_symm_apply]
  exact congrArg (𝟙_ (Spec (.of R₀)).Modules).moduleSpecΓAddEquiv.symm
    (eL.symm_apply_eq.mpr (one_smul (Γ(Spec (.of R₀), ⊤)) b).symm)

lemma trivializeChartGen_comp_compat {R_base R₁ R₂ : Type} [CommRing R_base] [CommRing R₁]
    [CommRing R₂] (n : ℕ) (q : Spec (.of R₁) ⟶ Spec (.of R₂))
    (p : Spec (.of R₂) ⟶ projectiveLine R_base) (f : Spec (.of R₁) ⟶ projectiveLine R_base)
    (hf : q ≫ p = f)
    (hpre_p : p ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base))
      (projectiveLine.coord R_base 1) = ⊤)
    (hpre_f : f ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base))
      (projectiveLine.coord R_base 1) = ⊤) :
    (Scheme.Modules.pullbackComp q p).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ≫
        (Scheme.Modules.pullbackCongr hf).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ≫
        (trivializeChartGen R_base R₁ n f hpre_f).hom =
      (Scheme.Modules.pullback q).map (trivializeChartGen R_base R₂ n p hpre_p).hom ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom := by
  let L_p := (Scheme.Modules.pullback p).obj (𝒪_proj1 R_base (n : ℤ)).obj
  let L_f := (Scheme.Modules.pullback f).obj (𝒪_proj1 R_base (n : ℤ)).obj
  let E₀ : FiniteLocallyFreeSheaf (projectiveLine R_base) :=
    (InvertibleSheaf.toFiniteLocallyFree (projectiveLine R_base)).obj (𝒪_proj1 R_base (n : ℤ))
  have _ : (𝒪_proj1 R_base (n : ℤ)).obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent (projectiveLine R_base)).obj E₀).property
  have _ : L_f.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback f _
  have _ : (𝟙_ (Spec (.of R₁)).Modules).IsQuasicoherent := inferInstance
  let l_iso := (Scheme.Modules.pullbackComp q p).app (𝒪_proj1 R_base (n : ℤ)).obj ≪≫
    (Scheme.Modules.pullbackCongr hf).app (𝒪_proj1 R_base (n : ℤ)).obj
  rw [← Category.assoc ((Scheme.Modules.pullbackComp q p).hom.app _),
    show (Scheme.Modules.pullbackComp q p).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ≫
        (Scheme.Modules.pullbackCongr hf).hom.app (𝒪_proj1 R_base (n : ℤ)).obj = l_iso.hom from rfl,
    ← Iso.eq_inv_comp]
  let lhs : L_f ⟶ 𝟙_ (Spec (.of R₁)).Modules := (trivializeChartGen R_base R₁ n f hpre_f).hom
  let rhs : L_f ⟶ 𝟙_ (Spec (.of R₁)).Modules :=
    l_iso.inv ≫ (Scheme.Modules.pullback q).map (trivializeChartGen R_base R₂ n p hpre_p).hom ≫
      (Scheme.Modules.pullbackObjUnitIso q).hom
  change lhs = rhs
  apply (Scheme.Modules.moduleSpecΓFunctor_map_bijective L_f (𝟙_ (Spec (.of R₁)).Modules)).1
  apply ModuleCat.hom_ext; ext u
  let u₀ : Γ(L_f, ⊤) := L_f.moduleSpecΓAddEquiv u
  have hu : u = L_f.moduleSpecΓAddEquiv.symm u₀ := (L_f.moduleSpecΓAddEquiv.symm_apply_apply u).symm
  rw [hu]
  change (moduleSpecΓFunctor.map lhs).hom (L_f.moduleSpecΓAddEquiv.symm u₀) =
    (moduleSpecΓFunctor.map rhs).hom (L_f.moduleSpecΓAddEquiv.symm u₀)
  rw [← Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality lhs u₀,
      ← Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality rhs u₀]
  refine congrArg (𝟙_ (Spec (.of R₁)).Modules).moduleSpecΓAddEquiv.symm ?_
  let s₁ : Γ((𝒪_proj1 R_base (n : ℤ)).obj,
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1)) :=
    Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R_base 1)
      (projectiveLine.coord_mem R_base 1) _ le_rfl
  let b_p : Γ(L_p, ⊤) := p.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj _ ⊤ hpre_p.ge s₁
  let b_f : Γ(L_f, ⊤) := f.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj _ ⊤ hpre_f.ge s₁
  obtain ⟨r, hr⟩ := (pullback_chartGenerator_bijective R_base n 1 f hpre_f).2 u₀
  rw [← hr]
  change lhs.app ⊤ (r • b_f) = rhs.app ⊤ (r • b_f)
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  refine congrArg (r • ·) ?_
  have hb_eq : l_iso.hom.app ⊤ (q.pullbackSectionsLE L_p ⊤ ⊤ q.preimage_top.ge b_p) = b_f := by
    change ((Scheme.Modules.pullbackCongr hf).hom.app _).app ⊤
      (((Scheme.Modules.pullbackComp q p).hom.app _).app ⊤
        (q.pullbackSectionsLE ((Scheme.Modules.pullback p).obj (𝒪_proj1 R_base (n : ℤ)).obj) ⊤ ⊤
          q.preimage_top.ge (p.pullbackSectionsLE (𝒪_proj1 R_base (n : ℤ)).obj _ ⊤ hpre_p.ge s₁))) = b_f
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom]
    exact Scheme.Hom.pullbackSectionsLE_congr (q ≫ p) _ _ ⊤ _ hf s₁
  have hlinv : l_iso.inv.app ⊤ b_f = q.pullbackSectionsLE L_p ⊤ ⊤ q.preimage_top.ge b_p := by
    rw [← hb_eq, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      Iso.hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have hL : lhs.app ⊤ b_f = (1 : Γ(Spec (.of R₁), ⊤)) :=
    trivializeChartGen_hom_app_top R_base R₁ n f hpre_f
  have hR : rhs.app ⊤ b_f = (1 : Γ(Spec (.of R₁), ⊤)) := by
    dsimp only [rhs]
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hlinv]
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality q L_p ⊤ ⊤ q.preimage_top.ge
      (trivializeChartGen R_base R₂ n p hpre_p).hom b_p
    rw [hnat]
    have h1 : (trivializeChartGen R_base R₂ n p hpre_p).hom.app ⊤ b_p =
        (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (X := Spec (.of R₂)) ⊤)
          (1 : Γ(Spec (.of R₂), ⊤)) : Γ(𝟙_ (Spec (.of R₂)).Modules, ⊤)) :=
      (trivializeChartGen_hom_app_top R_base R₂ n p hpre_p).trans
        (by rw [Scheme.Modules.sectionsFunctor_ε]; rfl)
    rw [Scheme.Hom.pullbackSectionsLE_apply, h1]
    have hunit := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε (g := q) (U := ⊤)
      (1 : Γ(Spec (.of R₂), ⊤))
    have hnat_u := NatTrans.naturality_apply (Scheme.Modules.pullbackObjUnitIso q).hom.mapPresheaf
      (homOfLE q.preimage_top.ge).op
      (q.pullbackSections (𝟙_ (Spec (.of R₂)).Modules) ⊤
        (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (X := Spec (.of R₂)) ⊤)
          (1 : Γ(Spec (.of R₂), ⊤))))
    refine (hnat_u.trans (congrArg ((𝟙_ (Spec (.of R₁)).Modules).presheaf.map
      (homOfLE q.preimage_top.ge).op) hunit)).trans ?_
    rw [Scheme.Modules.sectionsFunctor_ε, map_one]
    exact map_one ((Spec (.of R₁)).presheaf.map (homOfLE q.preimage_top.ge).op).hom
  exact hL.trans hR.symm

end PullbackTwistCoherence

end Lib.HilbertModularForms.Silliman.DegreeOne
