module

public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.TensorCofree
import Mathlib.Tactic.Lemma

/-!
# Tensor identity morphism and cofree case
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

noncomputable def tensorIdHom (V : GL2Mod R) (M : BMod R) :
    tensorGL2 R V ((indBToGL2 R).obj M) ⟶ (indBToGL2 R).obj (tensorB R ((resB R).obj V) M) :=
  (frobeniusReciprocity R).homEquiv
    (tensorGL2 R V ((indBToGL2 R).obj M)) (tensorB R ((resB R).obj V) M)
    ((resBTensorIso R V ((indBToGL2 R).obj M)).hom ≫
      tensorMapB R (𝟙 ((resB R).obj V)) ((frobeniusReciprocity R).counit.app M))

private lemma frob_map_homEquiv_counit_comp {A : GL2Mod R} {B C : BMod R}
    (u : (resB R).obj A ⟶ B) (c : B ⟶ C) :
    (resB R).map ((frobeniusReciprocity R).homEquiv A B u) ≫
      (frobeniusReciprocity R).counit.app B ≫ c = u ≫ c := by
  have h := ((frobeniusReciprocity R).homEquiv_symm_apply A B
    ((frobeniusReciprocity R).homEquiv A B u)).symm
  rw [Equiv.symm_apply_apply] at h
  rw [← Category.assoc, h]

private lemma tensorMapG_comp {A₁ A₂ A₃ B₁ B₂ B₃ : GL2Mod R}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (g₁ : B₁ ⟶ B₂) (g₂ : B₂ ⟶ B₃) :
    tensorMapG R f₁ g₁ ≫ tensorMapG R f₂ g₂ = tensorMapG R (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.map_comp _ _ _ _).symm

private lemma tensorMapG_id (V W : GL2Mod R) :
    tensorMapG R (𝟙 V) (𝟙 W) = 𝟙 (tensorGL2 R V W) :=
  TauCeti.Comodule.Hom.toLinearMap_injective TensorProduct.map_id

private lemma tensorMapB_comp {A₁ A₂ A₃ B₁ B₂ B₃ : BMod R}
    (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃) (g₁ : B₁ ⟶ B₂) (g₂ : B₂ ⟶ B₃) :
    tensorMapB R f₁ g₁ ≫ tensorMapB R f₂ g₂ = tensorMapB R (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  TauCeti.Comodule.Hom.toLinearMap_injective (TensorProduct.map_comp _ _ _ _).symm

lemma tensorIdHom_natural_left {V W : GL2Mod R} (f : V ⟶ W) (M : BMod R) :
    tensorMapG R f (𝟙 ((indBToGL2 R).obj M)) ≫ tensorIdHom R W M =
      tensorIdHom R V M ≫ (indBToGL2 R).map (tensorMapB R ((resB R).map f) (𝟙 M)) := by
  apply ((frobeniusReciprocity R).homEquiv
    (tensorGL2 R V ((indBToGL2 R).obj M)) (tensorB R ((resB R).obj W) M)).symm.injective
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  dsimp only [tensorIdHom]
  have hnat := (frobeniusReciprocity R).counit.naturality (tensorMapB R ((resB R).map f) (𝟙 M))
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  have h0 := ((frobeniusReciprocity R).homEquiv_symm_apply
    (tensorGL2 R W ((indBToGL2 R).obj M)) (tensorB R ((resB R).obj W) M)
    ((frobeniusReciprocity R).homEquiv (tensorGL2 R W ((indBToGL2 R).obj M))
      (tensorB R ((resB R).obj W) M)
      ((resBTensorIso R W ((indBToGL2 R).obj M)).hom ≫
        tensorMapB R (𝟙 ((resB R).obj W)) ((frobeniusReciprocity R).counit.app M)))).symm
  rw [Equiv.symm_apply_apply] at h0
  rw [h0, hnat, frob_map_homEquiv_counit_comp, ← Category.assoc, resBTensorIso_natural,
    Category.assoc, Category.assoc, cancel_epi]
  rw [tensorMapB_comp, tensorMapB_comp, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp, Category.id_comp, Category.comp_id]

lemma tensorIdHom_natural_right (V : GL2Mod R) {M₁ M₂ : BMod R} (g : M₁ ⟶ M₂) :
    tensorMapG R (𝟙 V) ((indBToGL2 R).map g) ≫ tensorIdHom R V M₂ =
      tensorIdHom R V M₁ ≫ (indBToGL2 R).map (tensorMapB R (𝟙 ((resB R).obj V)) g) := by
  apply ((frobeniusReciprocity R).homEquiv
    (tensorGL2 R V ((indBToGL2 R).obj M₁)) (tensorB R ((resB R).obj V) M₂)).symm.injective
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  dsimp only [tensorIdHom]
  have hnat := (frobeniusReciprocity R).counit.naturality (tensorMapB R (𝟙 ((resB R).obj V)) g)
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  have h0 := ((frobeniusReciprocity R).homEquiv_symm_apply
    (tensorGL2 R V ((indBToGL2 R).obj M₂)) (tensorB R ((resB R).obj V) M₂)
    ((frobeniusReciprocity R).homEquiv (tensorGL2 R V ((indBToGL2 R).obj M₂))
      (tensorB R ((resB R).obj V) M₂)
      ((resBTensorIso R V ((indBToGL2 R).obj M₂)).hom ≫
        tensorMapB R (𝟙 ((resB R).obj V)) ((frobeniusReciprocity R).counit.app M₂)))).symm
  rw [Equiv.symm_apply_apply] at h0
  rw [h0, hnat, frob_map_homEquiv_counit_comp, ← Category.assoc, resBTensorIso_natural,
    Category.assoc, Category.assoc, cancel_epi]
  have hg := (frobeniusReciprocity R).counit.naturality g
  dsimp only [Functor.comp_map, Functor.id_map] at hg
  rw [tensorMapB_comp, tensorMapB_comp, CategoryTheory.Functor.map_id, Category.comp_id, hg]


private lemma forget_resB_map {V W : GL2Mod R} (f : V ⟶ W) :
    (forget₂ (BMod R) (ModuleCat.{u} R)).map ((resB R).map f) =
      (forget₂ (GL2Mod R) (ModuleCat.{u} R)).map f := rfl

private lemma frob_symm_comp_map_inv {A : GL2Mod R} {B C : BMod R}
    (f : A ⟶ (indBToGL2 R).obj C) (e : B ≅ C) :
    ((frobeniusReciprocity R).homEquiv A B).symm (f ≫ (indBToGL2 R).map e.inv) ≫ e.hom =
      ((frobeniusReciprocity R).homEquiv A C).symm f := by
  rw [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc, Category.assoc]
  have hnat := (frobeniusReciprocity R).counit.naturality e.inv
  dsimp only [Functor.comp_map, Functor.id_map] at hnat
  rw [reassoc_of% hnat, Iso.inv_hom_id, Category.comp_id, ← Adjunction.homEquiv_symm_apply]

private lemma forget_map_hom {H : Type u} [CommRing H] [HopfAlgebra R H]
    {M N : TauCeti.ComoduleCat.{u, u, u} R H} (f : M ⟶ N) :
    ((forget₂ (TauCeti.ComoduleCat R H) (ModuleCat.{u} R)).map f).hom = f.toLinearMap := rfl

private lemma cofree_frob_comp_indCofree_inv {A : GL2Mod R} {X : ModuleCat.{u} R}
    (g : A ⟶ (TauCeti.ComoduleCat.cofreeFunctor R (OGL2 R)).obj X) :
    ((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).homEquiv _ _).symm
        (((frobeniusReciprocity R).homEquiv A
          ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj X)).symm
          (g ≫ ((indCofreeNatIso R).app X).inv)) =
      (forget₂ (GL2Mod R) (ModuleCat.{u} R)).map g ≫
        (TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R)).counit.app X := by
  rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply, CategoryTheory.Functor.map_comp,
    Category.assoc]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun a ↦ ?_
  have hc : (forget₂ (BMod R) (ModuleCat.{u} R)).map
        ((frobeniusReciprocity R).counit.app ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj X)) ≫
      (TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app X =
      (indCofreeAdj₁ R).counit.app X := by
    dsimp only [indCofreeAdj₁, Adjunction.ofNatIsoLeft, Adjunction.comp, NatIso.ofComponents]
    exact (Category.id_comp _).symm
  have h1 := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hc)
    (((indCofreeNatIso R).app X).inv (g a))
  have h2 := LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom (indCofree_counit_inv R X)) (g a)
  exact h1.trans h2

lemma isIso_tensorIdHom_cofree (V : GL2Mod R) (N : ModuleCat.{u} R) :
    IsIso (tensorIdHom R V ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)) := by
  let eInd := (indCofreeNatIso R).app N
  let eG : tensorGL2 R V ((TauCeti.ComoduleCat.cofreeFunctor R (OGL2 R)).obj N) ≅
      (TauCeti.ComoduleCat.cofreeFunctor R (OGL2 R)).obj (ModuleCat.of R (V ⊗[R] N)) :=
    tensorCofreeIso R V N
  let eB0 : tensorB R ((resB R).obj V) ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N) ≅
      (TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj
        (ModuleCat.of R (((resB R).obj V) ⊗[R] N)) :=
    tensorCofreeIso R ((resB R).obj V) N
  let eRes : ModuleCat.of R (((resB R).obj V) ⊗[R] N) ≅ ModuleCat.of R (V ⊗[R] N) :=
    LinearEquiv.toModuleIso
      ({ toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        (((resB R).obj V) ⊗[R] N) ≃ₗ[R] (V ⊗[R] N))
  let eB : tensorB R ((resB R).obj V) ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N) ≅
      (TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj (ModuleCat.of R (V ⊗[R] N)) :=
    eB0 ≪≫ (TauCeti.ComoduleCat.cofreeFunctor R (OB R)).mapIso eRes
  let φ : tensorGL2 R V
        ((indBToGL2 R).obj ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)) ⟶
      (indBToGL2 R).obj
        (tensorB R ((resB R).obj V) ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)) :=
    (tensorMapG R (𝟙 V) eInd.hom ≫ eG.hom ≫
      ((indCofreeNatIso R).app (ModuleCat.of R (V ⊗[R] N))).inv) ≫
      (indBToGL2 R).map eB.inv
  have hφ : IsIso φ := by
    have h1 : IsIso (tensorMapG R (𝟙 V) eInd.hom) :=
      ⟨⟨tensorMapG R (𝟙 V) eInd.inv,
        by rw [tensorMapG_comp, Category.comp_id, eInd.hom_inv_id, tensorMapG_id],
        by rw [tensorMapG_comp, Category.comp_id, eInd.inv_hom_id, tensorMapG_id]⟩⟩
    dsimp only [φ]; infer_instance
  suffices h : tensorIdHom R V ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N) = φ by
    rwa [h]
  apply ((frobeniusReciprocity R).homEquiv _ _).symm.injective
  apply (cancel_mono eB.hom).mp
  apply ((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).homEquiv _ _).symm.injective
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ ?_
  have hLHS : (((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).homEquiv _ _).symm
        (((frobeniusReciprocity R).homEquiv _ _).symm
          (tensorIdHom R V ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)) ≫ eB.hom)).hom x =
      TensorProduct.map LinearMap.id
        (((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app N).hom ∘ₗ
          ((forget₂ (BMod R) (ModuleCat.{u} R)).map
            ((frobeniusReciprocity R).counit.app
              ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N))).hom) x := by
    dsimp only [tensorIdHom, eB]
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_symm_apply, Iso.trans_hom,
      CategoryTheory.Functor.mapIso_hom]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    have hnat := (TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.naturality eRes.hom
    dsimp only [Functor.comp_map, Functor.id_map] at hnat
    rw [hnat, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    let y0 := ((forget₂ (BMod R) (ModuleCat.{u} R)).map
        ((resBTensorIso R V
          ((indBToGL2 R).obj ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N))).hom ≫
          tensorMapB R (𝟙 ((resB R).obj V))
            ((frobeniusReciprocity R).counit.app
              ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)))) x
    have hc2 := LinearMap.congr_fun
      (cofreeAdj_counit_hom R (ModuleCat.of R (((resB R).obj V) ⊗[R] N)))
      (((forget₂ (BMod R) (ModuleCat.{u} R)).map eB0.hom) y0)
    have htf := LinearMap.congr_fun (counit_tensorCofreeFwd R ((resB R).obj V) N) y0
    have htf2 : TensorProduct.map (LinearMap.id : ((resB R).obj V : Type u) →ₗ[R] _)
          (TauCeti.Comodule.cofreeCounit R (OB R) N) y0 =
        TensorProduct.map (LinearMap.id : ((resB R).obj V : Type u) →ₗ[R] _)
          ((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app N).hom y0 :=
      LinearMap.congr_fun (congr_arg (fun f ↦ (TensorProduct.map (LinearMap.id : _ →ₗ[R] _) f : _))
        (cofreeAdj_counit_hom (H := OB R) R N).symm) y0
    have hid : y0 = TensorProduct.map LinearMap.id
        ((forget₂ (BMod R) (ModuleCat.{u} R)).map
          ((frobeniusReciprocity R).counit.app
            ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N))).hom x := by
      exact rfl
    have heRes : eRes.hom.hom
        (((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app
          (ModuleCat.of R (((resB R).obj V) ⊗[R] N))).hom
          (((forget₂ (BMod R) (ModuleCat.{u} R)).map eB0.hom) y0)) =
        ((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app
          (ModuleCat.of R (((resB R).obj V) ⊗[R] N))).hom
          (((forget₂ (BMod R) (ModuleCat.{u} R)).map eB0.hom) y0) := rfl
    change eRes.hom.hom (((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app
        (ModuleCat.of R (((resB R).obj V) ⊗[R] N))).hom
        (((forget₂ (BMod R) (ModuleCat.{u} R)).map eB0.hom) y0)) = _
    have hm := LinearMap.congr_fun (TensorProduct.map_comp
      (LinearMap.id : ((resB R).obj V : Type u) →ₗ[R] _)
      ((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).counit.app N).hom
      (LinearMap.id : ((resB R).obj V : Type u) →ₗ[R] _)
      ((forget₂ (BMod R) (ModuleCat.{u} R)).map
        ((frobeniusReciprocity R).counit.app
          ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N))).hom) x
    rw [LinearMap.comp_id] at hm
    exact heRes.trans (hc2.trans (htf.trans (htf2.trans (by
      rw [hid]; exact (LinearMap.comp_apply _ _ x).symm.trans hm.symm))))
  have hRHS : (((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).homEquiv _ _).symm
        (((frobeniusReciprocity R).homEquiv _ _).symm φ ≫ eB.hom)).hom x =
      TensorProduct.map LinearMap.id
        (((TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R)).counit.app N).hom ∘ₗ
          ((forget₂ (GL2Mod R) (ModuleCat.{u} R)).map eInd.hom).hom) x := by
    have hR1 : ((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).homEquiv _ _).symm
          (((frobeniusReciprocity R).homEquiv _ _).symm φ ≫ eB.hom) =
        (forget₂ (GL2Mod R) (ModuleCat.{u} R)).map (tensorMapG R (𝟙 V) eInd.hom) ≫
          (forget₂ (GL2Mod R) (ModuleCat.{u} R)).map eG.hom ≫
            (TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R)).counit.app
              (ModuleCat.of R (V ⊗[R] N)) := by
      dsimp only [φ]
      have hfrob := frob_symm_comp_map_inv R
        (tensorMapG R (𝟙 V) eInd.hom ≫ eG.hom ≫ ((indCofreeNatIso R).app (ModuleCat.of R (V ⊗[R] N))).inv)
        eB
      dsimp only [Functor.comp_obj] at hfrob
      rw [hfrob, ← Category.assoc, cofree_frob_comp_indCofree_inv,
        CategoryTheory.Functor.map_comp, Category.assoc]
    let z0 := ((forget₂ (GL2Mod R) (ModuleCat.{u} R)).map (tensorMapG R (𝟙 V) eInd.hom)) x
    have hR2 : (((TauCeti.ComoduleCat.cofreeAdjunction R (OB R)).homEquiv _ _).symm
          (((frobeniusReciprocity R).homEquiv _ _).symm φ ≫ eB.hom)).hom x =
        ((TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R)).counit.app
          (ModuleCat.of R (V ⊗[R] N))).hom
          (((forget₂ (GL2Mod R) (ModuleCat.{u} R)).map eG.hom) z0) :=
      LinearMap.congr_fun (congr_arg ModuleCat.Hom.hom hR1) x
    have hc2 := LinearMap.congr_fun (cofreeAdj_counit_hom R (ModuleCat.of R (V ⊗[R] N)))
      (((forget₂ (GL2Mod R) (ModuleCat.{u} R)).map eG.hom) z0)
    have htf := LinearMap.congr_fun (counit_tensorCofreeFwd R V N) z0
    have htf2 : TensorProduct.map (LinearMap.id : V →ₗ[R] V)
          (TauCeti.Comodule.cofreeCounit R (OGL2 R) N) z0 =
        TensorProduct.map (LinearMap.id : V →ₗ[R] V)
          ((TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R)).counit.app N).hom z0 :=
      LinearMap.congr_fun (congr_arg (fun f ↦ (TensorProduct.map (LinearMap.id : V →ₗ[R] V) f : _))
        (cofreeAdj_counit_hom (H := OGL2 R) R N).symm) z0
    have hid : z0 = TensorProduct.map LinearMap.id
        ((forget₂ (GL2Mod R) (ModuleCat.{u} R)).map eInd.hom).hom x := by
      exact rfl
    have hm := LinearMap.congr_fun (TensorProduct.map_comp
      (LinearMap.id : V →ₗ[R] V)
      ((TauCeti.ComoduleCat.cofreeAdjunction R (OGL2 R)).counit.app N).hom
      (LinearMap.id : V →ₗ[R] V)
      ((forget₂ (GL2Mod R) (ModuleCat.{u} R)).map eInd.hom).hom) x
    rw [LinearMap.comp_id] at hm
    exact hR2.trans (hc2.trans (htf.trans (htf2.trans (by
      rw [hid]; exact (LinearMap.comp_apply _ _ x).symm.trans hm.symm))))
  have hHom := congr_arg ModuleCat.Hom.hom (indCofree_counit_hom R N)
  rw [ModuleCat.hom_comp, indCofreeAdj₁_counit_hom, ← forget_map_hom] at hHom
  exact hLHS.trans ((LinearMap.congr_fun (congr_arg (TensorProduct.map LinearMap.id)
    hHom.symm) x).trans hRHS.symm)


end RationalGL2
