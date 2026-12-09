module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.CompletedStalkHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHartogs
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormalCodimTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.AdicStalkTensor
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.HodgePull
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Restriction and Tensor Auxiliary Lemmas for `PuncturedGermEval`

Provides `restrictOpenSectionsEquiv'` (with `pullbackSectionsLE` reduction),
`counit_restrict_pullbackSectionsLE`, and `adicTensorEquivLeft_tmul`.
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

section AffineGermAux

lemma adicTensorEquivLeft_tmul {R_z R_hat T M : Type*} [CommRing R_z] [CommRing R_hat]
    [CommRing T] [AddCommMonoid M] [Module R_z M] [Algebra R_z R_hat] [Algebra R_z T]
    (e : R_hat ≃+* T) (he : ∀ r : R_z, e (algebraMap R_z R_hat r) = algebraMap R_z T r)
    (t : T) (m : M) :
    letI : Module T (R_hat ⊗[R_z] M) := Module.compHom _ e.symm.toRingHom
    adicTensorEquivLeft e he (t ⊗ₜ[R_z] m) = (e.symm t) ⊗ₜ[R_z] m := by
  let _ : Module T (R_hat ⊗[R_z] M) := Module.compHom _ e.symm.toRingHom
  rfl

/-- `R`-linear equivalence `Γ(M, W_X) ≃ₗ[R] Γ(j^* M, W_U)` along an open immersion `j` with
`j ''ᵁ W_U = W_X`, with `pullbackSectionsLE` reduction. -/
def restrictOpenSectionsEquiv' {X U' : Scheme.{0}} (R : Type) [CommRing R]
    [X.Over (Spec (.of R))] [U'.Over (Spec (.of R))]
    (j : U' ⟶ X) [IsOpenImmersion j] (hj : j ≫ (X ↘ Spec (.of R)) = (U' ↘ Spec (.of R)))
    {M : X.Modules} {W_U : U'.Opens} {W_X : X.Opens} (himg : j ''ᵁ W_U = W_X)
    (hpre : W_U ≤ j ⁻¹ᵁ W_X) :
    letI : Module R Γ(M, W_X) := Scheme.Modules.sectionsBaseModule R M W_X
    letI : Module R Γ((Scheme.Modules.pullback j).obj M, W_U) :=
      Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback j).obj M) W_U
    { e : Γ(M, W_X) ≃ₗ[R] Γ((Scheme.Modules.pullback j).obj M, W_U) //
      ∀ s : Γ(M, W_X), e s = j.pullbackSectionsLE M W_X W_U hpre s } := by
  letI : Module R Γ(M, W_X) := Scheme.Modules.sectionsBaseModule R M W_X
  letI : Module R Γ(M.restrict j, W_U) := Scheme.Modules.sectionsBaseModule R (M.restrict j) W_U
  letI : Module R Γ((Scheme.Modules.pullback j).obj M, W_U) :=
    Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback j).obj M) W_U
  let e_iso : Γ(M, W_X) ≅ Γ(M.restrict j, W_U) :=
    M.presheaf.mapIso (eqToIso himg).op ≪≫ (M.restrictAppIso j W_U).symm
  let e_img : Γ(M, W_X) ≃ₗ[R] Γ(M.restrict j, W_U) :=
    { toFun := e_iso.hom
      invFun := e_iso.inv
      left_inv := fun m ↦ e_iso.hom_inv_id_apply m
      right_inv := fun m ↦ e_iso.inv_hom_id_apply m
      map_add' := map_add _
      map_smul' := fun r m ↦ by
        dsimp only [e_iso, Iso.trans_hom, Functor.mapIso_hom, ConcreteCategory.comp_apply,
          Iso.symm_hom]
        change (M.restrictAppIso j W_U).inv (M.presheaf.map (eqToHom himg).op
            (((X.baseRingToStructurePresheaf R).app (op W_X)) r • m)) =
          ((U'.baseRingToStructurePresheaf R).app (op W_U)) r •
            (M.restrictAppIso j W_U).inv (M.presheaf.map (eqToHom himg).op m)
        rw [Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul R M (eqToHom himg) r m]
        have hsmul2 := ConcreteCategory.congr_hom
          (Scheme.Modules.smul_restrictAppIso_inv (f := j) M W_U
            (((X.baseRingToStructurePresheaf R).app (op (j ''ᵁ W_U))) r))
          (M.presheaf.map (eqToHom himg).op m)
        have happ : (j.appIso W_U).hom (((X.baseRingToStructurePresheaf R).app (op (j ''ᵁ W_U))) r) =
            ((U'.baseRingToStructurePresheaf R).app (op W_U)) r := by
          rw [Scheme.Hom.appIso_hom, Scheme.baseRingToStructurePresheaf_app_eq_appLE,
            Scheme.baseRingToStructurePresheaf_app_eq_appLE]
          have happ_hom : (X ↘ Spec (.of R)).appLE ⊤ (j ''ᵁ W_U) le_top ≫
                j.appLE (j ''ᵁ W_U) W_U (j.preimage_image_eq W_U).ge =
              (U' ↘ Spec (.of R)).appLE ⊤ W_U le_top := by
            rw [← hj]
            simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app, Category.assoc]
            rw [← Category.assoc (X.presheaf.map _), j.naturality, Category.assoc,
              ← U'.presheaf.map_comp, ← op_comp]
            rfl
          exact ConcreteCategory.congr_hom happ_hom ((Scheme.ΓSpecIso (.of R)).inv r)
        exact hsmul2.trans (by rw [happ]; rfl) }
  let e0 := e_img.trans (pullbackSectionsEquivOfIso R ((Scheme.Modules.restrictFunctorIsoPullback j).app M) W_U)
  refine ⟨e0, fun s ↦ ?_⟩
  change ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app M).app W_U
      ((M.restrictAppIso j W_U).inv (M.presheaf.map (eqToHom himg).op s)) = _
  rw [Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv,
    Scheme.Hom.pullbackSectionsLE_map]

lemma counit_restrict_pullbackSectionsLE
    {Y : Scheme.{0}} (U : Y.Opens) (ℱ : InvertibleSheaf U.toScheme) {V : Y.Opens}
    (s : Γ(((Scheme.Modules.pushforward U.ι).obj ℱ.obj), V)) :
    let ℳ := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app ℳ ≫
        (Scheme.Modules.restrictAdjunction U.ι).counit.app ℱ.obj).app (U.ι ⁻¹ᵁ V)
      (U.ι.pullbackSectionsLE ℳ V (U.ι ⁻¹ᵁ V) le_rfl s) = s := by
  let ℳ := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
  dsimp only
  have hcounit : (Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app ℳ ≫
      (Scheme.Modules.restrictAdjunction U.ι).counit.app ℱ.obj =
      (Scheme.Modules.pullbackPushforwardAdjunction U.ι).counit.app ℱ.obj := by
    change (Adjunction.leftAdjointUniq (Scheme.Modules.restrictAdjunction U.ι)
        (Scheme.Modules.pullbackPushforwardAdjunction U.ι)).inv.app
        ((Scheme.Modules.pushforward U.ι).obj ℱ.obj) ≫
        (Scheme.Modules.restrictAdjunction U.ι).counit.app ℱ.obj = _
    rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.leftAdjointUniq_hom_app_counit]
  rw [hcounit, Scheme.Hom.pullbackSectionsLE_apply]
  have hmap_id : ((Scheme.Modules.pullback U.ι).obj ℳ).presheaf.map
      (homOfLE (le_rfl : U.ι ⁻¹ᵁ V ≤ U.ι ⁻¹ᵁ V)).op (U.ι.pullbackSections ℳ V s) =
      U.ι.pullbackSections ℳ V s := by
    rw [Subsingleton.elim (homOfLE (le_rfl : U.ι ⁻¹ᵁ V ≤ U.ι ⁻¹ᵁ V)) (𝟙 _), op_id,
      ((Scheme.Modules.pullback U.ι).obj ℳ).presheaf.map_id, ConcreteCategory.id_apply]
  rw [hmap_id, Scheme.Hom.pullbackSections_apply]
  have htri := ConcreteCategory.congr_hom (congrArg (fun φ : ℳ ⟶ ℳ ↦ φ.app V)
    ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).right_triangle_components ℱ.obj)) s
  dsimp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at htri
  exact htri

/-- `Γ(Y, V)`-linear equivalence between sections of `U_* ℱ` on `V` and sections of `V.ι^* (U_* ℱ)`
on `V.ι ⁻¹ᵁ U`, computing `V.ι.pullbackSectionsLE` on `V`. -/
def pushVRestrictEquiv {Y : Scheme.{0}} (V : Y.Opens) (hV : IsAffineOpen V)
    (U : Y.Opens) (ℱ : InvertibleSheaf U.toScheme) :
    let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
    let ℳ_V : V.toScheme.Modules := (Scheme.Modules.pullback V.ι).obj ℳ
    let U_V : V.toScheme.Opens := V.ι ⁻¹ᵁ U
    letI : V.toScheme.Over (Spec (.of Γ(Y, V))) := ⟨hV.isoSpec.hom⟩
    letI : Module Γ(Y, V) Γ(ℳ_V, U_V) := Scheme.Modules.sectionsBaseModule Γ(Y, V) ℳ_V U_V
    { eqv : Γ(ℳ, V) ≃ₗ[Γ(Y, V)] Γ(ℳ_V, U_V) //
      ∀ (s : Γ(ℳ, V)) (hpre : U_V ≤ V.ι ⁻¹ᵁ V),
        eqv s = V.ι.pullbackSectionsLE ℳ V U_V hpre s } := by
  let A_V := Γ(Y, V)
  let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
  let ℳ_V : V.toScheme.Modules := (Scheme.Modules.pullback V.ι).obj ℳ
  let U_V : V.toScheme.Opens := V.ι ⁻¹ᵁ U
  letI : V.toScheme.Over (Spec (.of A_V)) := ⟨hV.isoSpec.hom⟩
  have hUV_img : V.ι ''ᵁ U_V = U ⊓ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, V.opensRange_ι, inf_comm]
  have hpre_UV_eq : U.ι ⁻¹ᵁ (U ⊓ V) = U.ι ⁻¹ᵁ V := by
    rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]
  letI : Module A_V Γ(ℳ, U ⊓ V) :=
    Module.compHom _ (Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom
  let e_push_V : Γ(ℳ, V) ≃ₗ[A_V] Γ(ℳ, U ⊓ V) :=
    { toFun := ℳ.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
      invFun := ℱ.obj.presheaf.map (eqToHom hpre_UV_eq.symm).op
      left_inv := fun m ↦ by
        erw [← ConcreteCategory.comp_apply, ← ℱ.obj.presheaf.map_comp, ← op_comp,
          Subsingleton.elim ((eqToHom hpre_UV_eq.symm) ≫ homOfLE _) (𝟙 _), op_id,
          ℱ.obj.presheaf.map_id, ConcreteCategory.id_apply]
      right_inv := fun m ↦ by
        erw [← ConcreteCategory.comp_apply, ← ℱ.obj.presheaf.map_comp, ← op_comp,
          Subsingleton.elim (homOfLE _ ≫ eqToHom hpre_UV_eq.symm) (𝟙 _), op_id,
          ℱ.obj.presheaf.map_id, ConcreteCategory.id_apply]
      map_add' := map_add _
      map_smul' := fun r m ↦
        PresheafOfModules.map_smul ℳ.val (homOfLE (inf_le_right : U ⊓ V ≤ V)).op r m }
  letI : Algebra A_V Γ(V.toScheme, U_V) :=
    ((V.toScheme.baseRingToStructurePresheaf A_V).app (op U_V)).hom.toAlgebra
  letI : Module A_V Γ(ℳ_V, U_V) := Scheme.Modules.sectionsBaseModule A_V ℳ_V U_V
  letI : IsScalarTower A_V Γ(V.toScheme, U_V) Γ(ℳ_V, U_V) := .of_algebraMap_smul fun _ _ ↦ rfl
  letI : Module A_V Γ(ℳ.restrict V.ι, U_V) :=
    Scheme.Modules.sectionsBaseModule A_V (ℳ.restrict V.ι) U_V
  have hUV_app : ∀ r : A_V,
      (V.ι.appIso U_V).hom (Y.presheaf.map (eqToHom hUV_img).op
          (Y.presheaf.map (homOfLE inf_le_right).op r)) =
        ((V.toScheme.baseRingToStructurePresheaf A_V).app (op U_V)) r := fun r ↦ by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.comp_apply]
    change (V.ι.appIso U_V).hom (Y.presheaf.map (eqToHom hUV_img).op
          (Y.presheaf.map (homOfLE inf_le_right).op r)) =
      (Scheme.Hom.appTop hV.isoSpec.hom ≫ V.toScheme.presheaf.map U_V.leTop.op)
        ((Scheme.ΓSpecIso (.of A_V)).inv r)
    rw [CommRingCat.comp_apply, IsAffineOpen.isoSpec_hom_appTop, CommRingCat.comp_apply]
    erw [Iso.inv_hom_id_apply]; rw [Scheme.Opens.ι_appIso, Iso.refl_hom]
    change Y.presheaf.map (eqToHom hUV_img).op (Y.presheaf.map (homOfLE inf_le_right).op r) =
      Y.presheaf.map (V.ι.opensFunctor.map U_V.leTop).op
        (Y.presheaf.map (eqToHom V.ι_image_top).op r)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Y.presheaf.map_comp, ← Y.presheaf.map_comp]; congr 2
  let e_img_iso : Γ(ℳ, U ⊓ V) ≅ Γ(ℳ.restrict V.ι, U_V) :=
    ℳ.presheaf.mapIso (eqToIso hUV_img).op ≪≫ (ℳ.restrictAppIso V.ι U_V).symm
  let e_img_UV : Γ(ℳ, U ⊓ V) ≃ₗ[A_V] Γ(ℳ_V, U_V) :=
    ({ toFun := e_img_iso.hom, invFun := e_img_iso.inv
       left_inv := fun m ↦ ConcreteCategory.congr_hom e_img_iso.hom_inv_id m
       right_inv := fun m ↦ ConcreteCategory.congr_hom e_img_iso.inv_hom_id m
       map_add' := map_add _
       map_smul' := fun r m ↦ by
         dsimp only [e_img_iso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
           ConcreteCategory.comp_apply]
         erw [PresheafOfModules.map_smul ℳ.val]
         have hsmul2 := ConcreteCategory.congr_hom
           (Scheme.Modules.smul_restrictAppIso_inv (f := V.ι) ℳ U_V
             (Y.presheaf.map (eqToHom hUV_img).op
               (Y.presheaf.map (homOfLE inf_le_right).op r)))
           (ℳ.presheaf.map (eqToHom hUV_img).op m)
         exact hsmul2.trans (by rw [hUV_app r]; rfl) } :
        Γ(ℳ, U ⊓ V) ≃ₗ[A_V] Γ(ℳ.restrict V.ι, U_V)).trans
      (pullbackSectionsEquivOfIso A_V ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app ℳ) U_V)
  refine ⟨e_push_V.trans e_img_UV, fun s hpre ↦ ?_⟩
  dsimp only [LinearEquiv.trans_apply, e_img_UV, pullbackSectionsEquivOfIso,
    LinearEquiv.coe_mk, Equiv.coe_fn_mk]
  change ((Scheme.Modules.restrictFunctorIsoPullback V.ι).hom.app ℳ).app U_V
    ((ℳ.restrictAppIso V.ι U_V).inv (ℳ.presheaf.map (eqToHom hUV_img).op (e_push_V s))) = _
  have h_ep : e_push_V s = ℳ.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op s := rfl
  rw [Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv, h_ep,
    Scheme.Hom.pullbackSectionsLE_map, Scheme.Hom.pullbackSectionsLE_map]
  · rw [Scheme.Hom.preimage_inf, V.ι_preimage_self]; exact le_inf le_rfl le_top

def affineStalkAlgPack
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (hV : IsAffineOpen V) (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (z : Y) (hzV : z ∈ V) [IsGRing (Y.presheaf.stalk z)]
    (T : Type) [CommRing T] [Algebra Γ(Y, V) T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T)
    (he_A : ∀ r : Γ(Y, V),
      letI : Algebra Γ(Y, V) (Y.presheaf.stalk z) := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
      e (algebraMap Γ(Y, V) (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (Y.presheaf.stalk z)) r) = algebraMap Γ(Y, V) T r) :
    letI : Module T (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z)) :=
      Module.compHom _ e.symm.toRingHom
    { eqv : AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
          (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z) ≃ₗ[T]
        T ⊗[Γ(Y, V)] Γ((Scheme.Modules.pushforward U.ι).obj ℱ.obj, V) //
      ∀ s : Γ((Scheme.Modules.pushforward U.ι).obj ℱ.obj, V),
        eqv (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk z))
            (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z)
            (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.germ V z hzV s)) =
          (1 : T) ⊗ₜ[Γ(Y, V)] s } := by
  let R_z := Y.presheaf.stalk z
  let R_hat := AdicCompletion (maximalIdeal R_z) R_z
  let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
  have ⟨_, _⟩ := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
    U hU_dense hcodim ℱ
  let A_V := Γ(Y, V)
  have hNoeth_AV : IsNoetherianRing A_V := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  letI : Algebra A_V R_z := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
  have : IsLocalization (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl R_z := hV.isLocalization_stalk ⟨z, hzV⟩
  have : IsNoetherianRing R_z :=
    IsLocalization.isNoetherianRing (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl R_z hNoeth_AV
  letI : Algebra R_z T := (e.toRingHom.comp (algebraMap R_z R_hat)).toAlgebra
  letI : Algebra R_hat T := e.toRingHom.toAlgebra
  have : IsScalarTower R_z R_hat T := .of_algebraMap_eq fun _ ↦ rfl
  letI : Module T (AdicCompletion (maximalIdeal R_z) (ℳ.presheaf.stalk z)) :=
    Module.compHom _ e.symm.toRingHom
  letI : Module T (R_hat ⊗[A_V] Γ(ℳ, V)) := Module.compHom _ e.symm.toRingHom
  let e_tens0 := adicStalkEquivTensor ℳ hV ⟨z, hzV⟩
  let e_tens : AdicCompletion (maximalIdeal R_z) (ℳ.presheaf.stalk z) ≃ₗ[T] R_hat ⊗[A_V] Γ(ℳ, V) :=
    { toFun := e_tens0, invFun := e_tens0.symm, left_inv := e_tens0.left_inv,
      right_inv := e_tens0.right_inv, map_add' := e_tens0.map_add,
      map_smul' := fun t x ↦ by
        change e_tens0 (e.symm t • x) = (e.symm t) • e_tens0 x
        exact e_tens0.map_smul (e.symm t) x }
  let e_left : T ⊗[A_V] Γ(ℳ, V) ≃ₗ[T] R_hat ⊗[A_V] Γ(ℳ, V) :=
    adicTensorEquivLeft e he_A
  refine ⟨e_tens.trans e_left.symm, fun s ↦ ?_⟩
  have h1 : e_tens (AdicCompletion.of (maximalIdeal R_z) (ℳ.presheaf.stalk z)
      (ℳ.presheaf.germ V z hzV s)) = (1 : R_hat) ⊗ₜ[A_V] s := by
    have hsm := adicStalkEquivTensor_symm_tmul ℳ hV ⟨z, hzV⟩ 1 s
    rw [one_smul, Scheme.Modules.germₗ_apply] at hsm
    change e_tens0 _ = _; exact (e_tens0.symm_apply_eq.mp hsm).symm
  have h2 := adicTensorEquivLeft_tmul e he_A 1 s
  rw [map_one] at h2
  change e_left.symm (e_tens _) = _
  rw [h1, LinearEquiv.symm_apply_eq]; exact h2.symm

def affineAlgToVPack
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (hV : IsAffineOpen V) (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (z : Y) (hzV : z ∈ V) [IsGRing (Y.presheaf.stalk z)]
    (T : Type) [CommRing T] [Algebra Γ(Y, V) T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T)
    (he_A : ∀ r : Γ(Y, V),
      letI : Algebra Γ(Y, V) (Y.presheaf.stalk z) := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
      e (algebraMap Γ(Y, V) (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (Y.presheaf.stalk z)) r) = algebraMap Γ(Y, V) T r)
    (f_V : Spec (.of T) ⟶ V.toScheme)
    (hf_V : f_V = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) T)) ≫ hV.isoSpec.inv) :
    letI : Module T Γ((Scheme.Modules.pullback f_V).obj
        ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj)),
        f_V ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) :=
      Scheme.Modules.sectionsBaseModule T _ _
    { eqv : T ⊗[Γ(Y, V)] Γ((Scheme.Modules.pushforward U.ι).obj ℱ.obj, V) ≃ₗ[T]
        Γ((Scheme.Modules.pullback f_V).obj
          ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj)),
          f_V ⁻¹ᵁ (V.ι ⁻¹ᵁ U)) //
      ∀ (s : Γ((Scheme.Modules.pushforward U.ι).obj ℱ.obj, V))
        (hV_pre_UV : V.ι ⁻¹ᵁ U ≤ V.ι ⁻¹ᵁ V),
        eqv ((1 : T) ⊗ₜ[Γ(Y, V)] s) =
          f_V.pullbackSections
            ((Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pushforward U.ι).obj ℱ.obj))
            (V.ι ⁻¹ᵁ U)
            (V.ι.pullbackSectionsLE ((Scheme.Modules.pushforward U.ι).obj ℱ.obj)
              V (V.ι ⁻¹ᵁ U) hV_pre_UV s) } := by
  classical
  let R_z := Y.presheaf.stalk z
  let R_hat := AdicCompletion (maximalIdeal R_z) R_z
  let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
  have ⟨_, _⟩ := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
    U hU_dense hcodim ℱ
  let A_V := Γ(Y, V)
  have hNoeth_AV : IsNoetherianRing A_V := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  letI : Algebra A_V R_z := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
  have : IsLocalization (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl R_z := hV.isLocalization_stalk ⟨z, hzV⟩
  have : IsNoetherianRing R_z :=
    IsLocalization.isNoetherianRing (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl R_z hNoeth_AV
  have hnorm_z := isNormalScheme_iff_forall_stalk.mp ‹_› z
  have : IsDomain R_z := hnorm_z.1
  have : IsIntegrallyClosed R_z := hnorm_z.2
  have ⟨_, _⟩ := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R_z)
  have : IsNoetherianRing R_hat := inferInstance
  letI : Algebra R_z T := (e.toRingHom.comp (algebraMap R_z R_hat)).toAlgebra
  letI : Algebra R_hat T := e.toRingHom.toAlgebra
  have : IsScalarTower R_z R_hat T := .of_algebraMap_eq fun _ ↦ rfl
  letI : V.toScheme.Over (Spec (.of A_V)) := ⟨hV.isoSpec.hom⟩
  have hOverT_id : ((Spec (.of T)) ↘ Spec (.of T)) = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (RingHom.id T)) = 𝟙 _; rw [CommRingCat.ofHom_id, Spec.map_id]
  haveI : IsIso ((Spec (.of T)) ↘ Spec (.of T)) := by rw [hOverT_id]; infer_instance
  have H_pb : IsPullback f_V ((Spec (.of T)) ↘ Spec (.of T)) (V.toScheme ↘ Spec (.of A_V))
      (Spec.map (CommRingCat.ofHom (algebraMap A_V T))) :=
    isPullback_of_vert_iso f_V ((Spec (.of T)) ↘ Spec (.of T)) hV.isoSpec.hom _ (by
      rw [hf_V, hOverT_id, Category.id_comp]
      change (Spec.map _ ≫ hV.isoSpec.inv) ≫ hV.isoSpec.hom = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  let ℳ_V : V.toScheme.Modules := (Scheme.Modules.pullback V.ι).obj ℳ
  let U_V : V.toScheme.Opens := V.ι ⁻¹ᵁ U
  have : IsAffine V.toScheme := hV
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have : IsNoetherian V.toScheme := ⟨⟩
  have : TopologicalSpace.NoetherianSpace V.toScheme := IsNoetherian.noetherianSpace
  have hU_V_compact : IsCompact (U_V : Set V.toScheme) :=
    isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (U_V : Set V.toScheme))
  have hU_V_qs : IsQuasiSeparated (U_V : Set V.toScheme) :=
    isQuasiSeparated_univ.of_subset (Set.subset_univ _)
  letI : Module A_V Γ(ℳ_V, U_V) := Scheme.Modules.sectionsBaseModule A_V ℳ_V U_V
  let e_V_pack := pushVRestrictEquiv V hV U ℱ
  letI : Algebra T Γ(Spec (.of T), f_V ⁻¹ᵁ U_V) :=
    (((Spec (.of T)).baseRingToStructurePresheaf T).app (op (f_V ⁻¹ᵁ U_V))).hom.toAlgebra
  letI : Module T Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) :=
    Scheme.Modules.sectionsBaseModule T _ _
  letI : Module A_V Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) :=
    Module.compHom _ (algebraMap A_V T)
  have : IsScalarTower T Γ(Spec (.of T), f_V ⁻¹ᵁ U_V)
      Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A_V T Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat A_V R_z := IsLocalization.flat R_z (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl
  have : Module.Flat R_z R_hat := AdicCompletion.flat_of_isNoetherian (maximalIdeal R_z)
  have : Module.Flat A_V R_hat := Module.Flat.trans A_V R_z R_hat
  let e_flat : R_hat ≃ₗ[A_V] T :=
    { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
      map_add' := e.map_add,
      map_smul' := fun a r ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, he_A a] }
  have : Module.Flat A_V T := Module.Flat.of_linearEquiv (R := A_V) e_flat.symm
  letI : Algebra A_V Γ(V.toScheme, U_V) :=
    ((V.toScheme.baseRingToStructurePresheaf A_V).app (op U_V)).hom.toAlgebra
  have : IsScalarTower A_V Γ(V.toScheme, U_V) Γ(ℳ_V, U_V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have hbc_UV : IsBaseChange T (f_V.pullbackSectionsBaseLinear ℳ_V U_V H_pb.toCommSq) :=
    f_V.isBaseChange_pullbackSections_of_isQuasiSeparated ℳ_V H_pb hU_V_compact hU_V_qs
  refine ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e_V_pack.1).trans
    hbc_UV.equiv, fun s hV_pre_UV ↦ ?_⟩
  change hbc_UV.equiv ((1 : T) ⊗ₜ[A_V] e_V_pack.1 s) = _
  rw [e_V_pack.2 s hV_pre_UV, IsBaseChange.equiv_tmul, one_smul,
    Scheme.Hom.pullbackSectionsBaseLinear_apply]

end AffineGermAux
end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
