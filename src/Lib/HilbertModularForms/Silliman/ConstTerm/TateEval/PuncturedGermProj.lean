module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedGermAux
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Formal Punctured-Cusp Pullback and Restriction Equivalences

`affineProjToWEquiv`, `affineProjToWEquiv_germ`, and `affineVToProjPack`:
intermediate scheme-pullback and open-restriction linear equivalences over `T` used by
`PuncturedGermEval`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Opposite Order
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section AffineGermProj

def affineProjToWEquiv
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (T : Type) [CommRing T] (f_z : Spec (.of T) ⟶ Y) :
    let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
    let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
    let f_U : W_T.toScheme ⟶ U.toScheme := f_z.resLE U W_T le_rfl
    letI : Module T Γ((Scheme.Modules.pullback f_z).obj ℳ, W_T) :=
      Scheme.Modules.sectionsBaseModule T ((Scheme.Modules.pullback f_z).obj ℳ) W_T
    letI : W_T.toScheme.Over (Spec (.of T)) := ⟨W_T.ι⟩
    letI : Module T Γ(((InvertibleSheaf.pullback f_U).obj ℱ).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule T _ ⊤
    Γ((Scheme.Modules.pullback f_z).obj ℳ, W_T) ≃ₗ[T]
      Γ(((InvertibleSheaf.pullback f_U).obj ℱ).obj, ⊤) :=
  let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
  have ⟨_, _⟩ := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
    U hU_dense hcodim ℱ
  let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
  let f_U : W_T.toScheme ⟶ U.toScheme := f_z.resLE U W_T le_rfl
  let : W_T.toScheme.Over (Spec (.of T)) := ⟨W_T.ι⟩
  let e_W1 : (Scheme.Modules.pullback W_T.ι).obj ((Scheme.Modules.pullback f_z).obj ℳ) ≅
      (Scheme.Modules.pullback f_U).obj ((Scheme.Modules.pullback U.ι).obj ℳ) :=
    (Scheme.Modules.pullbackComp W_T.ι f_z).app ℳ ≪≫
      (Scheme.Modules.pullbackCongr (f_z.resLE_comp_ι (U := U) (V := W_T) le_rfl).symm).app ℳ ≪≫
      ((Scheme.Modules.pullbackComp f_U U.ι).app ℳ).symm
  let e_W2 : (Scheme.Modules.pullback f_U).obj ((Scheme.Modules.pullback U.ι).obj ℳ) ≅
      ((InvertibleSheaf.pullback f_U).obj ℱ).obj :=
    (Scheme.Modules.pullback f_U).mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app ℳ) ≪≫
        asIso ((Scheme.Modules.restrictAdjunction U.ι).counit.app ℱ.obj))
  let e_W_res_pack := restrictOpenSectionsEquiv' T W_T.ι
    (by change W_T.ι ≫ Spec.map (CommRingCat.ofHom (RingHom.id T)) = W_T.ι
        rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])
    (by rw [Scheme.Hom.image_top_eq_opensRange, W_T.opensRange_ι])
    (by rw [W_T.ι_preimage_self]) (M := (Scheme.Modules.pullback f_z).obj ℳ)
    (W_U := (⊤ : W_T.toScheme.Opens)) (W_X := W_T)
  (e_W_res_pack.1.trans (pullbackSectionsEquivOfIso T e_W1 ⊤)).trans
    (pullbackSectionsEquivOfIso T e_W2 ⊤)

theorem affineProjToWEquiv_germ
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (T : Type) [CommRing T] (f_z : Spec (.of T) ⟶ Y)
    (s : Γ((Scheme.Modules.pushforward U.ι).obj ℱ.obj, V))
    (hV_pre : f_z ⁻¹ᵁ U ≤ f_z ⁻¹ᵁ V) :
    let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
    let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
    let f_U : W_T.toScheme ⟶ U.toScheme := f_z.resLE U W_T le_rfl
    have hUV_top : (⊤ : W_T.toScheme.Opens) ≤ f_U ⁻¹ᵁ (U.ι ⁻¹ᵁ V) := fun w _ ↦ by
      change U.ι (f_U w) ∈ V
      have hcomp := congrArg (fun φ : W_T.toScheme ⟶ Y ↦ φ w)
        (f_z.resLE_comp_ι (U := U) (V := W_T) le_rfl)
      change U.ι (f_U w) = f_z (W_T.ι w) at hcomp
      rw [hcomp]; exact hV_pre w.2
    affineProjToWEquiv U hU_dense hcodim ℱ T f_z
        (f_z.pullbackSectionsLE ℳ V W_T hV_pre s) =
      f_U.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ hUV_top s := by
  let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
  have ⟨_, _⟩ := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
    U hU_dense hcodim ℱ
  let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
  let f_U : W_T.toScheme ⟶ U.toScheme := f_z.resLE U W_T le_rfl
  let : W_T.toScheme.Over (Spec (.of T)) := ⟨W_T.ι⟩
  let e_W1 : (Scheme.Modules.pullback W_T.ι).obj ((Scheme.Modules.pullback f_z).obj ℳ) ≅
      (Scheme.Modules.pullback f_U).obj ((Scheme.Modules.pullback U.ι).obj ℳ) :=
    (Scheme.Modules.pullbackComp W_T.ι f_z).app ℳ ≪≫
      (Scheme.Modules.pullbackCongr (f_z.resLE_comp_ι (U := U) (V := W_T) le_rfl).symm).app ℳ ≪≫
      ((Scheme.Modules.pullbackComp f_U U.ι).app ℳ).symm
  let e_W2 : (Scheme.Modules.pullback f_U).obj ((Scheme.Modules.pullback U.ι).obj ℳ) ≅
      ((InvertibleSheaf.pullback f_U).obj ℱ).obj :=
    (Scheme.Modules.pullback f_U).mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app ℳ) ≪≫
        asIso ((Scheme.Modules.restrictAdjunction U.ι).counit.app ℱ.obj))
  let e_W_res_pack := restrictOpenSectionsEquiv' T W_T.ι
    (by change W_T.ι ≫ Spec.map (CommRingCat.ofHom (RingHom.id T)) = W_T.ι
        rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])
    (by rw [Scheme.Hom.image_top_eq_opensRange, W_T.opensRange_ι])
    (by rw [W_T.ι_preimage_self]) (M := (Scheme.Modules.pullback f_z).obj ℳ)
    (W_U := (⊤ : W_T.toScheme.Opens)) (W_X := W_T)
  change (e_W2.hom.app ⊤) ((e_W1.hom.app ⊤) (e_W_res_pack.1 _)) = _
  rw [e_W_res_pack.2]
  dsimp only [e_W1, Iso.trans_hom, Iso.symm_hom]
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  dsimp only [ℳ, W_T]
  simp only [Iso.app_hom, Iso.app_inv]
  rw [Scheme.Hom.pullbackSectionsLE_comp_hom,
    Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _
      (f_z.resLE_comp_ι (U := U) (V := W_T) le_rfl).symm,
    Scheme.Hom.pullbackSectionsLE_comp]
  dsimp only [e_W2, Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom]
  erw [Scheme.Hom.pullbackSectionsLE_naturality]
  · congr 1
    exact counit_restrict_pullbackSectionsLE U ℱ s
  · intro w _
    change U.ι (f_U w) ∈ V
    have hcomp := congrArg (fun φ : W_T.toScheme ⟶ Y ↦ φ w)
      (f_z.resLE_comp_ι (U := U) (V := W_T) le_rfl)
    change U.ι (f_U w) = f_z (W_T.ι w) at hcomp
    rw [hcomp]; exact hV_pre w.2

def affineVToProjPack
    {Y : Scheme.{0}} (V : Y.Opens) (hV : IsAffineOpen V) (U : Y.Opens)
    (ℱ : InvertibleSheaf U.toScheme) (z : Y) (hzV : z ∈ V)
    (T : Type) [CommRing T] [Algebra (Y.presheaf.stalk z) T]
    [Algebra Γ(Y, V) T]
    (hf_compat : algebraMap Γ(Y, V) T =
      (algebraMap (Y.presheaf.stalk z) T).comp (Y.presheaf.germ V z hzV).hom)
    (f_z : Spec (.of T) ⟶ Y)
    (hf_z : f_z = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk z) T)) ≫ Y.fromSpecStalk z)
    (f_V : Spec (.of T) ⟶ V.toScheme)
    (hf_V_eq : f_V = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) T)) ≫ hV.isoSpec.inv) :
    letI : Module T Γ((Scheme.Modules.pullback f_V).obj
        ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj)),
        f_V ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) := Scheme.Modules.sectionsBaseModule T _ _
    letI : Module T Γ((Scheme.Modules.pullback f_z).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj),
        f_z ⁻¹ᵁ U) := Scheme.Modules.sectionsBaseModule T _ _
    { eqv : Γ((Scheme.Modules.pullback f_V).obj
          ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj)),
          f_V ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) ≃ₗ[T]
        Γ((Scheme.Modules.pullback f_z).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj),
          f_z ⁻¹ᵁ U) //
      ∀ (s : Γ((Scheme.Modules.pushforward U.ι).obj ℱ.obj, V))
        (hV_pre_UV : V.ι ⁻¹ᵁ U ≤ V.ι ⁻¹ᵁ V) (hV_pre : f_z ⁻¹ᵁ U ≤ f_z ⁻¹ᵁ V),
        eqv (f_V.pullbackSections
            ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj))
            (V.ι ⁻¹ᵁ U)
            (V.ι.pullbackSectionsLE ((Scheme.Modules.pushforward U.ι).obj ℱ.obj)
              V (V.ι ⁻¹ᵁ U) hV_pre_UV s)) =
          f_z.pullbackSectionsLE ((Scheme.Modules.pushforward U.ι).obj ℱ.obj) V
            (f_z ⁻¹ᵁ U) hV_pre s } := by
  let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
  have hf_V : f_V ≫ V.ι = f_z := by
    rw [hf_V_eq, hf_z, Category.assoc, hV.isoSpec_inv_ι,
      ← hV.fromSpecStalk_eq_fromSpecStalk hzV, IsAffineOpen.fromSpecStalk, ← Category.assoc,
      ← Spec.map_comp]
    congr 2; exact CommRingCat.hom_ext hf_compat
  let ℳ_V : V.toScheme.Modules := (Scheme.Modules.pullback V.ι).obj ℳ
  let U_V : V.toScheme.Opens := V.ι ⁻¹ᵁ U
  let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
  have hW_eq : f_V ⁻¹ᵁ U_V = W_T := by rw [← Scheme.Hom.comp_preimage, hf_V]
  let e_pb : (Scheme.Modules.pullback f_V).obj ℳ_V ≅ (Scheme.Modules.pullback f_z).obj ℳ :=
    (Scheme.Modules.pullbackComp f_V V.ι).app ℳ ≪≫ (Scheme.Modules.pullbackCongr hf_V).app ℳ
  letI : Module T Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) :=
    Scheme.Modules.sectionsBaseModule T _ _
  letI : Module T Γ((Scheme.Modules.pullback f_z).obj ℳ, W_T) :=
    Scheme.Modules.sectionsBaseModule T _ W_T
  letI : Module T Γ((Scheme.Modules.pullback f_V).obj ℳ_V, W_T) :=
    Scheme.Modules.sectionsBaseModule T _ W_T
  let e_WT_eq : Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) ≃ₗ[T]
      Γ((Scheme.Modules.pullback f_V).obj ℳ_V, W_T) :=
    { toFun := ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map (eqToHom hW_eq.symm).op
      invFun := ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map (eqToHom hW_eq).op
      left_inv := fun m ↦ by
        rw [← ConcreteCategory.comp_apply, ← ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map_comp,
          ← op_comp, eqToHom_trans, eqToHom_refl, op_id]
        exact ConcreteCategory.congr_hom (((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map_id _) m
      right_inv := fun m ↦ by
        rw [← ConcreteCategory.comp_apply, ← ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map_comp,
          ← op_comp, eqToHom_trans, eqToHom_refl, op_id]
        exact ConcreteCategory.congr_hom (((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map_id _) m
      map_add' := map_add _
      map_smul' := fun t m ↦ by
        erw [PresheafOfModules.map_smul (((Scheme.Modules.pullback f_V).obj ℳ_V).val)]
        congr 1
        have hnat := ConcreteCategory.congr_hom
          ((Spec (.of T)).baseRingToStructurePresheaf T |>.naturality (eqToHom hW_eq.symm).op) t
        dsimp only [Functor.const_obj_map, Category.id_comp, CommRingCat.comp_apply] at hnat
        exact hnat.symm }
  let e_WT := e_WT_eq.trans (pullbackSectionsEquivOfIso T e_pb W_T)
  refine ⟨e_WT, fun s hV_pre_UV hV_pre ↦ ?_⟩
  have h1 : e_WT_eq (f_V.pullbackSections ℳ_V U_V (V.ι.pullbackSectionsLE ℳ V U_V hV_pre_UV s)) =
      f_V.pullbackSectionsLE ℳ_V U_V W_T hW_eq.ge (V.ι.pullbackSectionsLE ℳ V U_V hV_pre_UV s) := by
    change ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map (eqToHom hW_eq.symm).op _ = _
    exact (Scheme.Hom.pullbackSectionsLE_apply f_V ℳ_V U_V W_T hW_eq.ge _).symm
  change (e_pb.hom.app W_T) (e_WT_eq (f_V.pullbackSections ℳ_V U_V
    (V.ι.pullbackSectionsLE ℳ V U_V hV_pre_UV s))) = _
  rw [h1]
  dsimp only [e_pb, Iso.trans_hom]
  rw [Scheme.Modules.Hom.comp_app]
  erw [ConcreteCategory.comp_apply]
  simp only [Iso.app_hom]
  rw [Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ hf_V]

def affineVToWPack
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (hV : IsAffineOpen V) (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (z : Y) (hzV : z ∈ V) (T : Type) [CommRing T] [Algebra (Y.presheaf.stalk z) T]
    [Algebra Γ(Y, V) T]
    (hf_compat : algebraMap Γ(Y, V) T =
      (algebraMap (Y.presheaf.stalk z) T).comp (Y.presheaf.germ V z hzV).hom)
    (f_z : Spec (.of T) ⟶ Y)
    (hf_z : f_z = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk z) T)) ≫ Y.fromSpecStalk z)
    (f_V : Spec (.of T) ⟶ V.toScheme)
    (hf_V_eq : f_V = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) T)) ≫ hV.isoSpec.inv) :
    let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
    let f_U : W_T.toScheme ⟶ U.toScheme := f_z.resLE U W_T le_rfl
    letI : Module T Γ((Scheme.Modules.pullback f_V).obj
        ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj)),
        f_V ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) := Scheme.Modules.sectionsBaseModule T _ _
    letI : W_T.toScheme.Over (Spec (.of T)) := ⟨W_T.ι⟩
    letI : Module T Γ(((InvertibleSheaf.pullback f_U).obj ℱ).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule T _ ⊤
    { eqv : Γ((Scheme.Modules.pullback f_V).obj
          ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj)),
          f_V ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) ≃ₗ[T]
        Γ(((InvertibleSheaf.pullback f_U).obj ℱ).obj, ⊤) //
      ∀ (s : Γ((Scheme.Modules.pushforward U.ι).obj ℱ.obj, V))
        (hV_pre_UV : V.ι ⁻¹ᵁ U ≤ V.ι ⁻¹ᵁ V)
        (hUV_top : (⊤ : W_T.toScheme.Opens) ≤ f_U ⁻¹ᵁ (U.ι ⁻¹ᵁ V)),
        eqv (f_V.pullbackSections
            ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj))
            (V.ι ⁻¹ᵁ U)
            (V.ι.pullbackSectionsLE ((Scheme.Modules.pushforward U.ι).obj ℱ.obj)
              V (V.ι ⁻¹ᵁ U) hV_pre_UV s)) =
          f_U.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ hUV_top s } := by
  let p1b := affineVToProjPack V hV U ℱ z hzV T hf_compat f_z hf_z f_V hf_V_eq
  refine ⟨p1b.1.trans (affineProjToWEquiv U hU_dense hcodim ℱ T f_z), fun s hV_pre_UV _ ↦ ?_⟩
  have hV_pre : f_z ⁻¹ᵁ U ≤ f_z ⁻¹ᵁ V := fun u _ ↦ by
    have hf_V : f_V ≫ V.ι = f_z := by
      rw [hf_V_eq, hf_z, Category.assoc, hV.isoSpec_inv_ι, ← hV.fromSpecStalk_eq_fromSpecStalk hzV,
        IsAffineOpen.fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
      congr 2; exact CommRingCat.hom_ext hf_compat
    have hpt := congrArg (fun φ : Spec (.of T) ⟶ Y ↦ φ u) hf_V
    change V.ι (f_V u) = f_z u at hpt
    change f_z u ∈ V; rw [← hpt]; exact (f_V u).2
  rw [LinearEquiv.trans_apply]
  exact (congrArg (affineProjToWEquiv U hU_dense hcodim ℱ T f_z) (p1b.2 s hV_pre_UV hV_pre)).trans
    (affineProjToWEquiv_germ V U hU_dense hcodim ℱ T f_z s hV_pre)

end AffineGermProj

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
