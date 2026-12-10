module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CodimTwoReflexiveCoherence
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.CompletedStalkHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspDim
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHartogs
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import TauCeti.RingTheory.RegularLocalRing.GRing
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
public import TauCeti.RingTheory.AdicCompletion.Noetherian
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelQExpK

/-!
# Completed-Stalk Reflexive Equivalence on Formal Punctured Cusps

Constructs `adicCompletion_codimTwoPushforward_equiv_formalPunctured_general` and its
`FormalRingQ0Lat` specialization `adicCompletion_codimTwoPushforward_equiv_formalPunctured`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Opposite Order
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp

section CompletedStalkEquiv

/-- **Completed-stalk reflexive equivalence (`WP1(E)` general form)**:
identifies the `𝔪_z`-adic completion of `(U.ι_* ℱ)_z` linearly over `T` with sections of
`ι_z^* ℱ` on `formalPuncturedCusp T I_aug`. -/
def adicCompletion_codimTwoPushforward_equiv_formalPunctured_general
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y]
    (U : Y.Opens) (hU_ne : (U : Set Y).Nonempty)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (ℱ : InvertibleSheaf U.toScheme) (z : Y) (_hz : z ∉ U) [IsGRing (Y.presheaf.stalk z)]
    (T : Type) [CommRing T] (I_aug : Ideal T)
    (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ U.toScheme)
    (hι_z : ι_z ≫ U.ι =
      (formalPuncturedCusp T I_aug).ι ≫
        Spec.map (CommRingCat.ofHom
          (e.toRingHom.comp (algebraMap (Y.presheaf.stalk z)
            (AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z))))) ≫
        Y.fromSpecStalk z) :
    letI : Module T (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z)) :=
      Module.compHom _ e.symm.toRingHom
    letI : (formalPuncturedCusp T I_aug).toScheme.Over (Spec (.of T)) :=
      ⟨(formalPuncturedCusp T I_aug).ι⟩
    AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z) ≃ₗ[T]
      Γ(((InvertibleSheaf.pullback ι_z).obj ℱ).obj, ⊤) := by
  classical
  let R_z := Y.presheaf.stalk z
  let R_hat := AdicCompletion (maximalIdeal R_z) R_z
  let ℳ : Y.Modules := (Scheme.Modules.pushforward U.ι).obj ℱ.obj
  have ⟨hqcoh, hft⟩ := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible
    U hU_ne hcodim ℱ
  let hV_ex : ∃ V : Y.Opens, IsAffineOpen V ∧ z ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    exact ⟨V, hV, hzV⟩
  let V : Y.Opens := hV_ex.choose
  have hV : IsAffineOpen V := hV_ex.choose_spec.1
  have hzV : z ∈ V := hV_ex.choose_spec.2
  let A_V := Γ(Y, V)
  have hNoeth_AV : IsNoetherianRing A_V := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  letI : Algebra A_V R_z := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
  have : IsLocalization (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl R_z :=
    hV.isLocalization_stalk ⟨z, hzV⟩
  have : IsNoetherianRing R_z :=
    IsLocalization.isNoetherianRing (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl R_z hNoeth_AV
  have hnorm_z := isNormalScheme_iff_forall_stalk.mp ‹_› z
  have : IsDomain R_z := hnorm_z.1
  have : IsIntegrallyClosed R_z := hnorm_z.2
  have ⟨hdom_hat, hic_hat⟩ := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R_z)
  have : IsNoetherianRing R_hat := inferInstance
  have : IsDomain T := e.symm.injective.isDomain e.symm.toRingHom
  have : IsNoetherianRing T := isNoetherianRing_of_ringEquiv R_hat e
  have : IsIntegrallyClosed T := hic_hat.of_equiv e
  have : IsNormalScheme (Spec (.of T)) := isNormalScheme_Spec (.of T)
  have : IsLocallyNoetherian (Spec (.of T)) := inferInstance
  letI : Module A_V (ℳ.presheaf.stalk z) := Scheme.Modules.moduleSectionStalk ℳ ⟨z, hzV⟩
  have : IsScalarTower A_V R_z (ℳ.presheaf.stalk z) :=
    Scheme.Modules.isScalarTower_sectionStalk ℳ ⟨z, hzV⟩
  have : Module.Finite A_V Γ(ℳ, V) := ℳ.finite_sections_of_isAffineOpen V hV
  have hbc_germ : IsBaseChange R_z (ℳ.germₗ ⟨z, hzV⟩) :=
    Scheme.Modules.isBaseChange_germₗ ℳ ⟨z, hzV⟩ hV
  let e_stalk : R_z ⊗[A_V] Γ(ℳ, V) ≃ₗ[R_z] ℳ.presheaf.stalk z := hbc_germ.equiv
  have : Module.Finite R_z (ℳ.presheaf.stalk z) := Module.Finite.equiv e_stalk
  let e_hat : R_hat ⊗[R_z] ℳ.presheaf.stalk z ≃ₗ[R_hat]
      AdicCompletion (maximalIdeal R_z) (ℳ.presheaf.stalk z) :=
    AdicCompletion.ofTensorProductEquivOfFiniteNoetherian (maximalIdeal R_z) (ℳ.presheaf.stalk z)
  letI : Algebra R_z T := (e.toRingHom.comp (algebraMap R_z R_hat)).toAlgebra
  letI : Algebra R_hat T := e.toRingHom.toAlgebra
  have : IsScalarTower R_z R_hat T := .of_algebraMap_eq fun _ ↦ rfl
  letI : Algebra A_V T := ((algebraMap R_z T).comp (Y.presheaf.germ V z hzV).hom).toAlgebra
  have : IsScalarTower A_V R_z T := .of_algebraMap_eq fun _ ↦ rfl
  have hfl1 : (algebraMap A_V R_z).Flat :=
    RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat R_z (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl)
  have hfl2 : (algebraMap R_z R_hat).Flat :=
    RingHom.flat_algebraMap_iff.mpr (AdicCompletion.flat_of_isNoetherian (maximalIdeal R_z))
  have hfl3 : (algebraMap R_hat T).Flat := by
    let : Module R_hat T := (algebraMap R_hat T).toAlgebra.toModule
    have e_free : R_hat ≃ₗ[R_hat] T :=
      { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
        map_add' := e.map_add,
        map_smul' := fun r t ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
    have : Module.Free R_hat T := Module.Free.of_equiv e_free
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hcomp_fl : ((algebraMap R_hat T).comp (algebraMap R_z R_hat)).comp (algebraMap A_V R_z) =
      algebraMap A_V T := rfl
  have : Module.Flat A_V T :=
    RingHom.flat_algebraMap_iff.mp (hcomp_fl ▸ (hfl1.comp hfl2).comp hfl3)
  letI : Module T (AdicCompletion (maximalIdeal R_z) (ℳ.presheaf.stalk z)) :=
    Module.compHom _ e.symm.toRingHom
  letI : Module T (R_hat ⊗[R_z] ℳ.presheaf.stalk z) := Module.compHom _ e.symm.toRingHom
  let e_hat_T : R_hat ⊗[R_z] ℳ.presheaf.stalk z ≃ₗ[T]
      AdicCompletion (maximalIdeal R_z) (ℳ.presheaf.stalk z) :=
    { toFun := e_hat, invFun := e_hat.symm, left_inv := e_hat.left_inv,
      right_inv := e_hat.right_inv, map_add' := e_hat.map_add,
      map_smul' := fun t x ↦ by
        change e_hat (e.symm t • x) = e.symm t • e_hat x
        exact e_hat.map_smul (e.symm t) x }
  let e_left : T ⊗[R_z] ℳ.presheaf.stalk z ≃ₗ[T] R_hat ⊗[R_z] ℳ.presheaf.stalk z :=
    adicTensorEquivLeft (R_hat := R_hat) e (fun _ ↦ rfl)
  let e_stalk_T : T ⊗[R_z] (R_z ⊗[A_V] Γ(ℳ, V)) ≃ₗ[T] T ⊗[R_z] ℳ.presheaf.stalk z :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T) e_stalk
  let e_cancel : T ⊗[R_z] (R_z ⊗[A_V] Γ(ℳ, V)) ≃ₗ[T] T ⊗[A_V] Γ(ℳ, V) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A_V R_z T T Γ(ℳ, V)
  let e_alg : AdicCompletion (maximalIdeal R_z) (ℳ.presheaf.stalk z) ≃ₗ[T] T ⊗[A_V] Γ(ℳ, V) :=
    e_hat_T.symm.trans (e_left.symm.trans (e_stalk_T.symm.trans e_cancel))
  let f_z : Spec (.of T) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (algebraMap R_z T)) ≫ Y.fromSpecStalk z
  let f_V : Spec (.of T) ⟶ V.toScheme :=
    Spec.map (CommRingCat.ofHom (algebraMap A_V T)) ≫ hV.isoSpec.inv
  have hf_V : f_V ≫ V.ι = f_z := by
    dsimp only [f_V, f_z]
    rw [Category.assoc, hV.isoSpec_inv_ι, ← hV.fromSpecStalk_eq_fromSpecStalk hzV,
      IsAffineOpen.fromSpecStalk, ← Category.assoc, ← Spec.map_comp]
    rfl
  letI : V.toScheme.Over (Spec (.of A_V)) := ⟨hV.isoSpec.hom⟩
  letI : (Spec (.of T)).Over (Spec (.of T)) := ⟨𝟙 _⟩
  have H_pb : IsPullback f_V ((Spec (.of T)) ↘ Spec (.of T)) (V.toScheme ↘ Spec (.of A_V))
      (Spec.map (CommRingCat.ofHom (algebraMap A_V T))) :=
    isPullback_of_vert_iso f_V (𝟙 _) hV.isoSpec.hom _ (by
      dsimp only [f_V]; change (Spec.map _ ≫ hV.isoSpec.inv) ≫ hV.isoSpec.hom = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl)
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
  let iso_resV : ℳ.restrict V.ι ≅ ℳ_V := (Scheme.Modules.restrictFunctorIsoPullback V.ι).app ℳ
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
  have hUV_le : U_V ≤ V.ι ⁻¹ᵁ (U ⊓ V) := fun x hx ↦ by
    rw [Scheme.Hom.mem_preimage, ← hUV_img]; exact ⟨x, hx, rfl⟩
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
    erw [Iso.inv_hom_id_apply]
    rw [Scheme.Opens.ι_appIso, Iso.refl_hom]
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
      (pullbackSectionsEquivOfIso A_V iso_resV U_V)
  letI : Algebra T Γ(Spec (.of T), f_V ⁻¹ᵁ U_V) :=
    (((Spec (.of T)).baseRingToStructurePresheaf T).app (op (f_V ⁻¹ᵁ U_V))).hom.toAlgebra
  letI : Module T Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) :=
    Scheme.Modules.sectionsBaseModule T ((Scheme.Modules.pullback f_V).obj ℳ_V) (f_V ⁻¹ᵁ U_V)
  letI : Module A_V Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) :=
    Module.compHom _ (algebraMap A_V T)
  letI : IsScalarTower T Γ(Spec (.of T), f_V ⁻¹ᵁ U_V)
      Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) := .of_algebraMap_smul fun _ _ ↦ rfl
  letI : IsScalarTower A_V T Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hbc_UV : IsBaseChange T (f_V.pullbackSectionsBaseLinear ℳ_V U_V H_pb.toCommSq) :=
    f_V.isBaseChange_pullbackSections_of_isQuasiSeparated ℳ_V H_pb hU_V_compact hU_V_qs
  let e_bc_UV : T ⊗[A_V] Γ(ℳ_V, U_V) ≃ₗ[T]
      Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) := hbc_UV.equiv
  let e_tens_V : T ⊗[A_V] Γ(ℳ, V) ≃ₗ[T]
      Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T T)
      (e_push_V.trans e_img_UV)).trans e_bc_UV
  let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
  have hW_eq : f_V ⁻¹ᵁ U_V = W_T := by rw [← Scheme.Hom.comp_preimage, hf_V]
  let e_pb : (Scheme.Modules.pullback f_V).obj ℳ_V ≅ (Scheme.Modules.pullback f_z).obj ℳ :=
    (Scheme.Modules.pullbackComp f_V V.ι).app ℳ ≪≫ (Scheme.Modules.pullbackCongr hf_V).app ℳ
  letI : Module T Γ((Scheme.Modules.pullback f_z).obj ℳ, W_T) :=
    Scheme.Modules.sectionsBaseModule T ((Scheme.Modules.pullback f_z).obj ℳ) W_T
  letI : Module T Γ((Scheme.Modules.pullback f_V).obj ℳ_V, W_T) :=
    Scheme.Modules.sectionsBaseModule T ((Scheme.Modules.pullback f_V).obj ℳ_V) W_T
  let e_WT_eq : Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) ≃ₗ[T]
      Γ((Scheme.Modules.pullback f_V).obj ℳ_V, W_T) :=
    { toFun := ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map (eqToHom hW_eq.symm).op
      invFun := ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map (eqToHom hW_eq).op
      left_inv := fun m ↦ by
        rw [← ConcreteCategory.comp_apply, ← ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map_comp,
          ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map_id, ConcreteCategory.id_apply]
      right_inv := fun m ↦ by
        rw [← ConcreteCategory.comp_apply, ← ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map_comp,
          ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          ((Scheme.Modules.pullback f_V).obj ℳ_V).presheaf.map_id, ConcreteCategory.id_apply]
      map_add' := map_add _
      map_smul' := fun t m ↦ by
        erw [PresheafOfModules.map_smul (((Scheme.Modules.pullback f_V).obj ℳ_V).val)]
        congr 1
        have hnat := ConcreteCategory.congr_hom
          ((Spec (.of T)).baseRingToStructurePresheaf T |>.naturality (eqToHom hW_eq.symm).op) t
        dsimp only [Functor.const_obj_map, Category.id_comp, CommRingCat.comp_apply] at hnat
        exact hnat.symm }
  let e_WT : Γ((Scheme.Modules.pullback f_V).obj ℳ_V, f_V ⁻¹ᵁ U_V) ≃ₗ[T]
      Γ((Scheme.Modules.pullback f_z).obj ℳ, W_T) :=
    e_WT_eq.trans (pullbackSectionsEquivOfIso T e_pb W_T)
  let f_U : W_T.toScheme ⟶ U.toScheme := f_z.resLE U W_T le_rfl
  let ℒ_W : InvertibleSheaf W_T.toScheme := (InvertibleSheaf.pullback f_U).obj ℱ
  letI : W_T.toScheme.Over (Spec (.of T)) := ⟨W_T.ι⟩
  letI : Module T Γ(ℒ_W.obj, ⊤) := Scheme.Modules.sectionsBaseModule T ℒ_W.obj ⊤
  let e_W_res : (Scheme.Modules.pullback W_T.ι).obj ((Scheme.Modules.pullback f_z).obj ℳ) ≅
      ℒ_W.obj :=
    (Scheme.Modules.pullbackComp W_T.ι f_z).app ℳ ≪≫
      (Scheme.Modules.pullbackCongr (f_z.resLE_comp_ι (U := U) (V := W_T) le_rfl).symm).app ℳ ≪≫
      ((Scheme.Modules.pullbackComp f_U U.ι).app ℳ).symm ≪≫
      (Scheme.Modules.pullback f_U).mapIso
        (((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app ℳ) ≪≫
          asIso ((Scheme.Modules.restrictAdjunction U.ι).counit.app ℱ.obj))
  let e_W_top : Γ((Scheme.Modules.pullback f_z).obj ℳ, W_T) ≃ₗ[T] Γ(ℒ_W.obj, ⊤) :=
    (restrictOpenSectionsEquiv T W_T.ι rfl
        (by rw [Scheme.Hom.image_top_eq_opensRange, W_T.opensRange_ι])).trans
      (pullbackSectionsEquivOfIso T e_W_res ⊤)
  let U_T := formalPuncturedCusp T I_aug
  have hUW : U_T ≤ W_T := fun x hx ↦ by
    have hcomp : U_T.ι ≫ f_z = ι_z ≫ U.ι := hι_z.symm
    have hpt : f_z x = U.ι (ι_z ⟨x, hx⟩) := congrArg (fun f : U_T.toScheme ⟶ Y ↦ f ⟨x, hx⟩) hcomp
    change f_z x ∈ U; rw [hpt]; exact (ι_z ⟨x, hx⟩).2
  let U_W : W_T.toScheme.Opens := W_T.ι ⁻¹ᵁ U_T
  letI : Module T Γ(ℒ_W.obj, U_W) := Scheme.Modules.sectionsBaseModule T ℒ_W.obj U_W
  have : IsNormalScheme W_T.toScheme := IsNormalScheme.of_isOpenImmersion W_T.ι
  have : IsLocallyNoetherian W_T.toScheme := isLocallyNoetherian_of_isOpenImmersion W_T.ι
  have hcodim_W : ∀ w ∉ U_W, 2 ≤ Order.coheight w := fun w hw ↦ by
    rw [← order_coheight_of_isOpenImmersion W_T.ι w]
    exact hcodim_T (W_T.ι w) (not_not.mp (mem_formalPuncturedCusp_iff.not.mp hw))
  let e_W_hartogs : Γ(ℒ_W.obj, ⊤) ≃ₗ[T] Γ(ℒ_W.obj, U_W) :=
    LinearEquiv.ofBijective
      { toFun := ℒ_W.obj.presheaf.map U_W.leTop.op
        map_add' := map_add _
        map_smul' := fun t s ↦ by
          erw [PresheafOfModules.map_smul ℒ_W.obj.val]; congr 1
          have hnat := ConcreteCategory.congr_hom
            ((W_T.toScheme.baseRingToStructurePresheaf T).naturality U_W.leTop.op) t
          dsimp only [Functor.const_obj_map, Category.id_comp, CommRingCat.comp_apply] at hnat
          exact hnat.symm }
      (hartogs_sections_bijective_of_isInvertible ℒ_W U_W hcodim_W)
  let j_UW : U_T.toScheme ⟶ W_T.toScheme := (Spec (.of T)).homOfLE hUW
  have hj_comp : j_UW ≫ f_U = ι_z := by
    rw [← cancel_mono U.ι, Category.assoc, f_z.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
    exact hι_z.symm
  have hj_pt : ∀ u : U_T.toScheme, W_T.ι (j_UW u) = U_T.ι u := fun u ↦
    congrArg (fun f : U_T.toScheme ⟶ Spec (.of T) ↦ f u) (Scheme.homOfLE_ι _ hUW)
  have hj_img : j_UW ''ᵁ ⊤ = U_W := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    ext w
    change (∃ u, j_UW u = w) ↔ W_T.ι w ∈ U_T
    exact ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, hj_pt]; exact u.2,
      fun hw ↦ ⟨⟨W_T.ι w, hw⟩, W_T.ι.isOpenEmbedding.injective (hj_pt ⟨W_T.ι w, hw⟩)⟩⟩
  let e_U_iso : (Scheme.Modules.pullback j_UW).obj ℒ_W.obj ≅
      ((InvertibleSheaf.pullback ι_z).obj ℱ).obj :=
    (Scheme.Modules.pullbackComp j_UW f_U).app ℱ.obj ≪≫
      (Scheme.Modules.pullbackCongr hj_comp).app ℱ.obj
  let e0 := (restrictOpenSectionsEquiv T j_UW (Scheme.homOfLE_ι _ hUW) hj_img).trans
    (pullbackSectionsEquivOfIso T e_U_iso ⊤)
  let f_UW : Γ(ℒ_W.obj, U_W) → Γ(((InvertibleSheaf.pullback ι_z).obj ℱ).obj, ⊤) := e0
  let g_UW : Γ(((InvertibleSheaf.pullback ι_z).obj ℱ).obj, ⊤) → Γ(ℒ_W.obj, U_W) := e0.symm
  have hadd_e0 : ∀ m n, f_UW (m + n) = f_UW m + f_UW n := fun m n ↦ map_add e0 m n
  have hsmul_e0 : ∀ (t : T) (s : Γ(ℒ_W.obj, U_W)),
      f_UW (t • s) = ((U_T.toScheme.baseRingToStructurePresheaf T).app (op ⊤)) t • f_UW s :=
    fun t s ↦ e0.map_smul t s
  let e_UW_top : Γ(ℒ_W.obj, U_W) ≃ₗ[T] Γ(((InvertibleSheaf.pullback ι_z).obj ℱ).obj, ⊤) :=
    { toFun := f_UW, invFun := g_UW
      left_inv := e0.toEquiv.left_inv, right_inv := e0.toEquiv.right_inv, map_add' := hadd_e0
      map_smul' := fun t s ↦ (hsmul_e0 t s).trans (congrArg (fun r : Γ(U_T.toScheme, ⊤) ↦ r • f_UW s)
        (ConcreteCategory.congr_hom (Scheme.baseRingToStructurePresheaf_app_top T U_T.toScheme) t)) }
  exact e_alg.trans (e_tens_V.trans (e_WT.trans (e_W_top.trans (e_W_hartogs.trans e_UW_top))))

/-- **Completed-stalk reflexive equivalence (`WP1(E)` for `FormalRingQ0Lat`)**. -/
def adicCompletion_codimTwoPushforward_equiv_formalPunctured
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU_sub : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U_sub.FiniteIndex]
    (hL_ne : L ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y]
    (U : Y.Opens) (hU_ne : (U : Set Y).Nonempty)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (ℱ : InvertibleSheaf U.toScheme) (z : Y) (hz : z ∉ U) [IsGRing (Y.presheaf.stalk z)]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+*
      FormalRingQ0Lat L M_hi hL U_sub hU_sub hUL A)
    (ι_z : (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U_sub hU_sub hUL A)
        (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
          (U := U_sub) (hU := hU_sub) (hUL := hUL) A)).toScheme ⟶ U.toScheme)
    (hι_z : ι_z ≫ U.ι =
      (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U_sub hU_sub hUL A)
          (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
            (U := U_sub) (hU := hU_sub) (hUL := hUL) A)).ι ≫
        Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (Y.presheaf.stalk z)
          (AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z))))) ≫
        Y.fromSpecStalk z) :
    letI : Module (FormalRingQ0Lat L M_hi hL U_sub hU_sub hUL A) (AdicCompletion
        (maximalIdeal (Y.presheaf.stalk z)) (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z)) :=
      Module.compHom _ e.symm.toRingHom
    letI : (formalPuncturedCusp (FormalRingQ0Lat L M_hi hL U_sub hU_sub hUL A)
        (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U_sub)
          (hU := hU_sub) (hUL := hUL) A)).toScheme.Over (Spec (.of (FormalRingQ0Lat L M_hi hL U_sub hU_sub hUL A))) :=
      ⟨(formalPuncturedCusp _ _).ι⟩
    AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z) ≃ₗ[
          FormalRingQ0Lat L M_hi hL U_sub hU_sub hUL A]
      Γ(((InvertibleSheaf.pullback ι_z).obj ℱ).obj, ⊤) :=
  adicCompletion_codimTwoPushforward_equiv_formalPunctured_general U hU_ne hcodim ℱ z hz
    (FormalRingQ0Lat L M_hi hL U_sub hU_sub hUL A)
    (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U_sub) (hU := hU_sub) (hUL := hUL) A)
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) e ι_z hι_z

end CompletedStalkEquiv

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
