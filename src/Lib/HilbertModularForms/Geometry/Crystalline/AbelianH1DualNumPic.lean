module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux6
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import Mathlib.Tactic.Lemma

/-!
# Infinitesimal Picard Kernel `ker(Pic(X[ε]) → Pic(X))` and `H¹(X, 𝒪_X)`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite DualNumber TrivSqZeroExt
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section MainMap

lemma tensorHom_app_tmulRight {Z : Scheme.{u}} {F₁ F₂ G₁ G₂ : Z.Modules}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) {U : Z.Opens} (e : Γ(G₁, U)) (t : Γ(F₁, U)) :
    (f ⊗ₘ g).app U (Scheme.Modules.tmulRight F₁ e t) =
      Scheme.Modules.tmulRight F₂ (g.app U e) (f.app U t) := by
  have hL := congrArg (fun φ ↦ φ.hom (t ⊗ₜ e))
    (Functor.LaxMonoidal.μ_natural_left (Scheme.Modules.sectionsFunctor U) f G₁)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hL
  have hwL : (f ▷ G₁).app U (Scheme.Modules.tmulRight F₁ e t) =
      Scheme.Modules.tmulRight F₂ e (f.app U t) := by
    rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply]
    exact hL.symm
  rw [MonoidalCategory.tensorHom_def, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    hwL, Scheme.Modules.whiskerLeft_app_tmulRight]

lemma dualNumberPicKerToH1Fun_mul {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSeparated]
    (x y : (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker) :
    dualNumberPicKerToH1Fun K X (x * y) =
      dualNumberPicKerToH1Fun K X x + dualNumberPicKerToH1Fun K X y := by
  let ι := dualNumberIncl K X
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective x.1
  obtain ⟨M, hM⟩ := LineBundleClass.mk_surjective y.1
  have hpullL : LineBundleClass.pullback ι (LineBundleClass.mk L) = 1 := by
    have hx2 := x.2
    rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply] at hx2
    rwa [hL]
  have hpullM : LineBundleClass.pullback ι (LineBundleClass.mk M) = 1 := by
    have hy2 := y.2
    rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply] at hy2
    rwa [hM]
  obtain ⟨eαL⟩ := LineBundleClass.mk_eq_one_iff.mp (by rw [← LineBundleClass.pullback_mk]; exact hpullL)
  obtain ⟨eαM⟩ := LineBundleClass.mk_eq_one_iff.mp (by rw [← LineBundleClass.pullback_mk]; exact hpullM)
  let αL : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback ι).obj L.obj := eαL.symm
  let αM : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback ι).obj M.obj := eαM.symm
  obtain ⟨FL⟩ := exists_normalizedFrame K X L hpullL αL
  obtain ⟨FM⟩ := exists_normalizedFrame K X M hpullM αM
  let LM : InvertibleSheaf (dualNumberDeformationScheme K X) := InvertibleSheaf.tensorProduct L M
  have hLM : LineBundleClass.mk LM = (x * y).1 := by
    change LineBundleClass.mk (InvertibleSheaf.tensorProduct L M) = x.1 * y.1
    rw [LineBundleClass.mk_tensorProduct, hL, hM]
  let ψ : L.obj ⊗ M.obj ≅ LM.obj := (InvertibleSheaf.tensorProductObjIso L M).symm
  let δLM := Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) L.obj M.obj
  let αLM : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback ι).obj LM.obj :=
    (λ_ (𝟙_ X.Modules)).symm ≪≫ (αL ⊗ᵢ αM) ≪≫ (asIso δLM).symm ≪≫
      (Scheme.Modules.pullback ι).mapIso ψ
  have h_unitor_inv {Z : Scheme.{u}} (U : Z.Opens) :
      (λ_ (𝟙_ Z.Modules)).inv.app U (unitOne Z U) =
        Scheme.Modules.tmulRight (𝟙_ Z.Modules) (unitOne Z U) (unitOne Z U) := by
    have h1 : (λ_ (𝟙_ Z.Modules)).hom.app U
        (Scheme.Modules.tmulRight (𝟙_ Z.Modules) (unitOne Z U) (unitOne Z U)) = unitOne Z U := by
      rw [Scheme.Modules.leftUnitor_hom_app_tmulRight]
      exact one_smul Γ(Z, U) _
    conv_lhs => rw [← h1]
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    simp
  let trivLM (i : X.affineOpens) :
      SheafOfModules.unit (preU K X i.1).toScheme.ringCatSheaf ≅
        LM.obj.restrict (preU K X i.1).ι :=
    let W := preU K X i.1
    (λ_ (𝟙_ W.toScheme.Modules)).symm ≪≫ (FL.triv i ⊗ᵢ FM.triv i) ≪≫
      @asIso _ _ _ _ (Functor.LaxMonoidal.μ (Scheme.Modules.restrictFunctor W.ι) L.obj M.obj)
        (Scheme.Modules.isIso_restrictFunctor_μ W.ι L.obj M.obj) ≪≫
      (Scheme.Modules.restrictFunctor W.ι).mapIso ψ
  have h_frameSection (i : X.affineOpens) :
      frameSection LM.obj (trivLM i) =
        ψ.hom.app (preU K X i.1)
          (Scheme.Modules.tmulRight L.obj (frameSection M.obj (FM.triv i))
            (frameSection L.obj (FL.triv i))) := by
    let W := preU K X i.1
    have : IsIso (homOfLE (W.ι_image_le ⊤)) := isIso_homOfLE_of_eq (by simp : W.ι ''ᵁ ⊤ = W)
    apply (ConcreteCategory.bijective_of_isIso (LM.obj.presheaf.map (homOfLE (W.ι_image_le ⊤)).op)).injective
    apply (ConcreteCategory.bijective_of_isIso (LM.obj.restrictAppIso W.ι ⊤).inv).injective
    rw [restrictAppIso_inv_frameSection]
    have hL1 : Scheme.Modules.Hom.app (X := W.toScheme) (FL.triv i).hom ⊤ (1 : Γ(W.toScheme, ⊤)) =
        L.obj.presheaf.map (homOfLE (W.ι_image_le ⊤)).op (frameSection L.obj (FL.triv i)) := by
      erw [← restrictAppIso_inv_frameSection]; rfl
    have hM1 : Scheme.Modules.Hom.app (X := W.toScheme) (FM.triv i).hom ⊤ (1 : Γ(W.toScheme, ⊤)) =
        M.obj.presheaf.map (homOfLE (W.ι_image_le ⊤)).op (frameSection M.obj (FM.triv i)) := by
      erw [← restrictAppIso_inv_frameSection]; rfl
    have hnat : LM.obj.presheaf.map (homOfLE (W.ι_image_le ⊤)).op
          (ψ.hom.app W (Scheme.Modules.tmulRight L.obj (frameSection M.obj (FM.triv i))
            (frameSection L.obj (FL.triv i)))) =
        ψ.hom.app (W.ι ''ᵁ ⊤)
          (Scheme.Modules.tmulRight L.obj
            (M.obj.presheaf.map (homOfLE (W.ι_image_le ⊤)).op (frameSection M.obj (FM.triv i)))
            (L.obj.presheaf.map (homOfLE (W.ι_image_le ⊤)).op (frameSection L.obj (FL.triv i)))) := by
      have hn := (ψ.hom.mapPresheaf.naturality_apply (homOfLE (W.ι_image_le ⊤)).op
        (Scheme.Modules.tmulRight L.obj (frameSection M.obj (FM.triv i))
          (frameSection L.obj (FL.triv i)))).symm
      change LM.obj.presheaf.map (homOfLE (W.ι_image_le ⊤)).op (ψ.hom.app W _) =
        ψ.hom.app (W.ι ''ᵁ ⊤) ((L.obj ⊗ M.obj).presheaf.map (homOfLE (W.ι_image_le ⊤)).op _) at hn
      rw [hn, Scheme.Modules.map_tmulRight]
    rw [hnat]
    have hlhs : Scheme.Modules.Hom.app (X := W.toScheme) (trivLM i).hom ⊤ (1 : Γ(W.toScheme, ⊤)) =
        ((Scheme.Modules.restrictFunctor W.ι).map ψ.hom).app ⊤
          ((Functor.LaxMonoidal.μ (Scheme.Modules.restrictFunctor W.ι) L.obj M.obj).app ⊤
            (Scheme.Modules.tmulRight (L.obj.restrict W.ι)
              (Scheme.Modules.Hom.app (X := W.toScheme) (FM.triv i).hom ⊤ (1 : Γ(W.toScheme, ⊤)))
              (Scheme.Modules.Hom.app (X := W.toScheme) (FL.triv i).hom ⊤ (1 : Γ(W.toScheme, ⊤))))) := by
      erw [← tensorHom_app_tmulRight (FL.triv i).hom (FM.triv i).hom,
        ← h_unitor_inv (Z := W.toScheme) ⊤]
      rfl
    change Scheme.Modules.Hom.app (X := W.toScheme) (trivLM i).hom ⊤ (1 : Γ(W.toScheme, ⊤)) = _
    rw [hlhs, Scheme.Modules.restrictFunctor_μ_app_tmulRight, ← hL1, ← hM1]
    rfl
  let FLM : NormalizedFrame K X LM αLM :=
    { triv := trivLM
      hnorm := fun i ↦ by
        rw [h_frameSection i, ← Scheme.Hom.pullbackSectionsLE_naturality]
        have h_δ : δLM.app i.1
            (ι.pullbackSectionsLE (L.obj ⊗ M.obj) (preU K X i.1) i.1 (le_preimage_preU K X i.1)
              (Scheme.Modules.tmulRight L.obj (frameSection M.obj (FM.triv i))
                (frameSection L.obj (FL.triv i)))) =
            Scheme.Modules.tmulRight ((Scheme.Modules.pullback ι).obj L.obj)
              (αM.hom.app i.1 (unitOne X i.1)) (αL.hom.app i.1 (unitOne X i.1)) := by
          rw [← FM.hnorm i, ← FL.hnorm i]
          rw [Scheme.Hom.pullbackSectionsLE_apply]
          have hnat_δ := (δLM.mapPresheaf.naturality_apply (homOfLE (le_preimage_preU K X i.1)).op
            (ι.pullbackSections (L.obj ⊗ M.obj) (preU K X i.1)
              (Scheme.Modules.tmulRight L.obj (frameSection M.obj (FM.triv i))
                (frameSection L.obj (FL.triv i))))).symm
          change ((Scheme.Modules.pullback ι).obj L.obj ⊗ (Scheme.Modules.pullback ι).obj M.obj).presheaf.map
              (homOfLE (le_preimage_preU K X i.1)).op (δLM.app (ι ⁻¹ᵁ preU K X i.1) _) =
            δLM.app i.1 (((Scheme.Modules.pullback ι).obj (L.obj ⊗ M.obj)).presheaf.map
              (homOfLE (le_preimage_preU K X i.1)).op _) at hnat_δ
          rw [← hnat_δ, Scheme.Modules.tmulRight_apply,
            Scheme.Hom.δ_app_pullbackSections_μ, ← Scheme.Modules.tmulRight_apply,
            Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
          rw [Scheme.Modules.map_tmulRight]
        have h_δ' : ι.pullbackSectionsLE (L.obj ⊗ M.obj) (preU K X i.1) i.1 (le_preimage_preU K X i.1)
            (Scheme.Modules.tmulRight L.obj (frameSection M.obj (FM.triv i))
              (frameSection L.obj (FL.triv i))) =
            (asIso δLM).inv.app i.1
              (Scheme.Modules.tmulRight ((Scheme.Modules.pullback ι).obj L.obj)
                (αM.hom.app i.1 (unitOne X i.1)) (αL.hom.app i.1 (unitOne X i.1))) := by
          have h := congrArg ((asIso δLM).inv.app i.1) h_δ
          rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app] at h
          erw [(asIso δLM).hom_inv_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h
          exact h
        have h_tens : (αL ⊗ᵢ αM).hom.app i.1 ((λ_ (𝟙_ X.Modules)).inv.app i.1 (unitOne X i.1)) =
            Scheme.Modules.tmulRight ((Scheme.Modules.pullback ι).obj L.obj)
              (αM.hom.app i.1 (unitOne X i.1)) (αL.hom.app i.1 (unitOne X i.1)) := by
          rw [h_unitor_inv i.1, show (αL ⊗ᵢ αM).hom = αL.hom ⊗ₘ αM.hom from rfl,
            tensorHom_app_tmulRight]
        rw [h_δ', ← h_tens]
        dsimp only [αLM]
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Scheme.Modules.Hom.comp_app,
          ConcreteCategory.comp_apply]
        rfl }
  rw [dualNumberPicKerToH1Fun_eq_of_frame hLM FLM, dualNumberPicKerToH1Fun_eq_of_frame hL FL,
    dualNumberPicKerToH1Fun_eq_of_frame hM FM, ← map_add, ← map_add]
  congr 2
  let C := (cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)
  refine (ModuleCat.mono_iff_injective (C.iCycles 1)).mp inferInstance (cech_ext K X fun k ↦ ?_)
  have hi_add : ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 1).hom ≫
      Limits.Pi.π _ k) (C.iCycles 1 (cech1Cocycle FL + cech1Cocycle FM)) =
      cechCocycleEntry FL k + cechCocycleEntry FM k := by
    rw [_root_.map_add, _root_.map_add]
    conv_lhs =>
      lhs; dsimp only [cech1Cocycle]; rw [HomologicalComplex.iCycles_moduleCatCyclesMk, pi_mkCech]
    conv_lhs =>
      rhs; dsimp only [cech1Cocycle]; rw [HomologicalComplex.iCycles_moduleCatCyclesMk, pi_mkCech]
    rfl
  conv_lhs =>
    dsimp only [cech1Cocycle]
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk, pi_mkCech]
  rw [hi_add]
  let W := cechOpen X k
  let p0 : W ⟶ (k 0).1 := Pi.π (fun j ↦ coverU X (k j)) 0
  let p1 : W ⟶ (k 1).1 := Pi.π (fun j ↦ coverU X (k j)) 1
  let uL := cechTransitionUnit FL p0 p1
  let uM := cechTransitionUnit FM p0 p1
  have huLM : uL * uM = cechTransitionUnit FLM p0 p1 := by
    refine cechTransitionUnit_unique FLM p0 p1 (uL * uM) ?_
    have hmap_frame {a : X.affineOpens} (pa : W ⟶ a.1) :
        LM.obj.presheaf.map (preMap K X pa).op (frameSection LM.obj (FLM.triv a)) =
          ψ.hom.app (preU K X W)
            (Scheme.Modules.tmulRight L.obj
              (M.obj.presheaf.map (preMap K X pa).op (frameSection M.obj (FM.triv a)))
              (L.obj.presheaf.map (preMap K X pa).op (frameSection L.obj (FL.triv a)))) := by
      rw [h_frameSection a]
      have hn := (ψ.hom.mapPresheaf.naturality_apply (preMap K X pa).op
        (Scheme.Modules.tmulRight L.obj (frameSection M.obj (FM.triv a))
          (frameSection L.obj (FL.triv a)))).symm
      change LM.obj.presheaf.map (preMap K X pa).op (ψ.hom.app (preU K X a.1) _) =
        ψ.hom.app (preU K X W) ((L.obj ⊗ M.obj).presheaf.map (preMap K X pa).op _) at hn
      rw [hn, Scheme.Modules.map_tmulRight]
    rw [hmap_frame p0, hmap_frame p1, Units.val_mul, mul_smul, ← ψ.hom.app_smul, ← ψ.hom.app_smul]
    congr 1
    rw [← Scheme.Modules.tmulRight_smul]
    have hsl : (uL : Γ(dualNumberDeformationScheme K X, preU K X W)) •
        Scheme.Modules.tmulRight L.obj
          ((uM : Γ(dualNumberDeformationScheme K X, preU K X W)) •
            M.obj.presheaf.map (preMap K X p0).op (frameSection M.obj (FM.triv (k 0))))
          (L.obj.presheaf.map (preMap K X p0).op (frameSection L.obj (FL.triv (k 0)))) =
        Scheme.Modules.tmulRight L.obj
          ((uM : Γ(dualNumberDeformationScheme K X, preU K X W)) •
            M.obj.presheaf.map (preMap K X p0).op (frameSection M.obj (FM.triv (k 0))))
          ((uL : Γ(dualNumberDeformationScheme K X, preU K X W)) •
            L.obj.presheaf.map (preMap K X p0).op (frameSection L.obj (FL.triv (k 0)))) :=
      (Scheme.Modules.tmulRight L.obj _).map_smul _ _ |>.symm
    rw [hsl, cechTransitionUnit_spec FL p0 p1, cechTransitionUnit_spec FM p0 p1]
  dsimp only [cechCocycleEntry]
  rw [← huLM]
  exact dualNumberSectionCoord_mul K X (isAffineOpen_cechOpen X k) uL uM
    (appLE_incl_cechTransitionUnit FL p0 p1) (appLE_incl_cechTransitionUnit FM p0 p1)

end MainMap

section PublicAPI

/-- The canonical additive homomorphism from `ker(Pic(X[ε]) → Pic(X))` to `H¹(X, 𝒪_X)` for a
separated scheme `X` over a field `K` (in all characteristics, including `char K = 2`). -/
def dualNumberPicKerToH1 (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsSeparated] :
    Additive (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker →+
      Cohomology (SheafOfModules.unit X.ringCatSheaf) 1 where
  toFun x := dualNumberPicKerToH1Fun K X (Additive.toMul x)
  map_zero' := by
    have h0 : dualNumberPicKerToH1Fun K X (1 : (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker) =
        dualNumberPicKerToH1Fun K X 1 + dualNumberPicKerToH1Fun K X 1 := by
      simpa using dualNumberPicKerToH1Fun_mul (K := K) (X := X) 1 1
    simpa using add_right_cancel (h0.symm.trans (zero_add _).symm)
  map_add' x y := dualNumberPicKerToH1Fun_mul (Additive.toMul x) (Additive.toMul y)

/-- `dualNumberPicKerToH1` is injective. -/
theorem dualNumberPicKerToH1_injective (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsSeparated] :
    Function.Injective (dualNumberPicKerToH1 K X) :=
  (injective_iff_map_eq_zero (dualNumberPicKerToH1 K X)).2 fun x hx ↦
    Additive.toMul.injective (dualNumberPicKerToH1Fun_eq_one_of_eq_zero
      (show dualNumberPicKerToH1Fun K X (Additive.toMul x) = 0 from hx))

/-- `dualNumberPicKerToH1` is `K`-equivariant under `dualNumberPicKerScale` (scaling by `ε ↦ c ε`). -/
theorem dualNumberPicKerToH1_scale (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsSeparated] (c : K)
    (x : (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker) :
    letI : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      Scheme.Modules.cohomologyBaseModule K X (SheafOfModules.unit X.ringCatSheaf) 1
    dualNumberPicKerToH1 K X (Additive.ofMul (dualNumberPicKerScale K X c x)) =
      c • dualNumberPicKerToH1 K X (Additive.ofMul x) :=
  dualNumberPicKerToH1Fun_scale c x

/-- `K`-module structure on `Additive ker(Pic(X[ε]) → Pic(X))` induced by `ε ↦ c ε`
(`dualNumberPicKerScale`). -/
@[instance_reducible]
def dualNumberPicKerModule (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsSeparated] :
    Module K (Additive (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker) :=
  letI : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    Scheme.Modules.cohomologyBaseModule K X (SheafOfModules.unit X.ringCatSheaf) 1
  { smul := fun c x ↦ Additive.ofMul (dualNumberPicKerScale K X c (Additive.toMul x))
    one_smul := fun x ↦ dualNumberPicKerToH1_injective K X (by
      change dualNumberPicKerToH1 K X (Additive.ofMul (dualNumberPicKerScale K X 1 (Additive.toMul x))) =
        dualNumberPicKerToH1 K X x
      rw [dualNumberPicKerToH1_scale, one_smul]
      rfl)
    mul_smul := fun a b x ↦ dualNumberPicKerToH1_injective K X (by
      change dualNumberPicKerToH1 K X (Additive.ofMul (dualNumberPicKerScale K X (a * b) (Additive.toMul x))) =
        dualNumberPicKerToH1 K X (Additive.ofMul (dualNumberPicKerScale K X a (dualNumberPicKerScale K X b (Additive.toMul x))))
      rw [dualNumberPicKerToH1_scale, dualNumberPicKerToH1_scale, dualNumberPicKerToH1_scale, mul_smul])
    smul_zero := fun a ↦ dualNumberPicKerToH1_injective K X (by
      change dualNumberPicKerToH1 K X (Additive.ofMul (dualNumberPicKerScale K X a (Additive.toMul 0))) =
        dualNumberPicKerToH1 K X 0
      rw [dualNumberPicKerToH1_scale, toMul_zero, ofMul_one, map_zero, smul_zero])
    smul_add := fun a x y ↦ dualNumberPicKerToH1_injective K X (by
      change dualNumberPicKerToH1 K X (Additive.ofMul (dualNumberPicKerScale K X a (Additive.toMul (x + y)))) =
        dualNumberPicKerToH1 K X
          (Additive.ofMul (dualNumberPicKerScale K X a (Additive.toMul x)) +
           Additive.ofMul (dualNumberPicKerScale K X a (Additive.toMul y)))
      simp only [toMul_add, map_mul, ofMul_mul, map_add, dualNumberPicKerToH1_scale])
    add_smul := fun a b x ↦ dualNumberPicKerToH1_injective K X (by
      change dualNumberPicKerToH1 K X (Additive.ofMul (dualNumberPicKerScale K X (a + b) (Additive.toMul x))) =
        dualNumberPicKerToH1 K X
          (Additive.ofMul (dualNumberPicKerScale K X a (Additive.toMul x)) +
           Additive.ofMul (dualNumberPicKerScale K X b (Additive.toMul x)))
      rw [dualNumberPicKerToH1_scale, map_add, dualNumberPicKerToH1_scale,
        dualNumberPicKerToH1_scale, add_smul])
    zero_smul := fun x ↦ dualNumberPicKerToH1_injective K X (by
      change dualNumberPicKerToH1 K X (Additive.ofMul (dualNumberPicKerScale K X 0 (Additive.toMul x))) =
        dualNumberPicKerToH1 K X 0
      rw [dualNumberPicKerToH1_scale, map_zero, zero_smul]) }

@[simp]
theorem dualNumberPicKerModule_smul (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsSeparated] (c : K)
    (x : Additive (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker) :
    letI := dualNumberPicKerModule K X
    c • x = Additive.ofMul (dualNumberPicKerScale K X c (Additive.toMul x)) := by
  unfold dualNumberPicKerModule
  rfl

/-- The canonical injective `K`-linear map from `Additive ker(Pic(X[ε]) → Pic(X))` to `H¹(X, 𝒪_X)`. -/
def dualNumberPicKerToH1Linear (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsSeparated] :
    letI := dualNumberPicKerModule K X
    letI := Scheme.Modules.cohomologyBaseModule K X (SheafOfModules.unit X.ringCatSheaf) 1
    Additive (LineBundleClass.pullbackHom (dualNumberIncl K X)).ker →ₗ[K]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) 1 :=
  letI := dualNumberPicKerModule K X
  letI := Scheme.Modules.cohomologyBaseModule K X (SheafOfModules.unit X.ringCatSheaf) 1
  { __ := dualNumberPicKerToH1 K X
    map_smul' := fun c x ↦ dualNumberPicKerToH1_scale K X c (Additive.toMul x) }

/-- `dualNumberPicKerToH1Linear` is injective. -/
theorem dualNumberPicKerToH1Linear_injective (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsSeparated] :
    Function.Injective (dualNumberPicKerToH1Linear K X) :=
  dualNumberPicKerToH1_injective K X

end PublicAPI

end Lib.HilbertModularForms.Geometry.Crystalline
