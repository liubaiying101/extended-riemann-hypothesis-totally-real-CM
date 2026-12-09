module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHilbert
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedGermProj
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.RingTheory.AdicCompletion.Noetherian

/-!
# Formal Punctured-Cusp Completed-Stalk Equivalence and Germ Evaluation

`affineCompletedStalkEquiv` constructs the `T`-linear completed-stalk equivalence on an explicit
affine open `V ∋ z` of a locally Noetherian normal scheme `Y` and evaluates it on
`AdicCompletion.of _ _ (germ V z s)` (via `affineCompletedStalkEquiv_germ_aux`).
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

section AffineGermEval

def affineWToPuncturedPack
    {Y : Scheme.{0}} (U : Y.Opens) (ℱ : InvertibleSheaf U.toScheme)
    (T : Type) [CommRing T] [IsDomain T] [IsNoetherianRing T] [IsIntegrallyClosed T]
    (I_aug : Ideal T) (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    (f_z : Spec (.of T) ⟶ Y)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ U.toScheme)
    (hι_z : ι_z ≫ U.ι = (formalPuncturedCusp T I_aug).ι ≫ f_z) :
    let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
    let f_U : W_T.toScheme ⟶ U.toScheme := f_z.resLE U W_T le_rfl
    letI : W_T.toScheme.Over (Spec (.of T)) := ⟨W_T.ι⟩
    letI : Module T Γ(((InvertibleSheaf.pullback f_U).obj ℱ).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule T _ ⊤
    letI : (formalPuncturedCusp T I_aug).toScheme.Over (Spec (.of T)) :=
      ⟨(formalPuncturedCusp T I_aug).ι⟩
    { eqv : Γ(((InvertibleSheaf.pullback f_U).obj ℱ).obj, ⊤) ≃ₗ[T]
        Γ(((InvertibleSheaf.pullback ι_z).obj ℱ).obj, ⊤) //
      ∀ (V : Y.Opens) (s : Γ((Scheme.Modules.pushforward U.ι).obj ℱ.obj, V))
        (hUV_top : (⊤ : W_T.toScheme.Opens) ≤ f_U ⁻¹ᵁ (U.ι ⁻¹ᵁ V))
        (hpre : (⊤ : (formalPuncturedCusp T I_aug).toScheme.Opens) ≤ ι_z ⁻¹ᵁ (U.ι ⁻¹ᵁ V)),
        eqv (f_U.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ hUV_top s) =
          ι_z.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ hpre s } := by
  let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
  let f_U : W_T.toScheme ⟶ U.toScheme := f_z.resLE U W_T le_rfl
  let ℒ_W : InvertibleSheaf W_T.toScheme := (InvertibleSheaf.pullback f_U).obj ℱ
  letI : W_T.toScheme.Over (Spec (.of T)) := ⟨W_T.ι⟩
  letI : Module T Γ(ℒ_W.obj, ⊤) := Scheme.Modules.sectionsBaseModule T ℒ_W.obj ⊤
  let U_T := formalPuncturedCusp T I_aug
  letI : U_T.toScheme.Over (Spec (.of T)) := ⟨U_T.ι⟩
  have hUW : U_T ≤ W_T := fun x hx ↦ by
    have hcomp : U_T.ι ≫ f_z = ι_z ≫ U.ι := hι_z.symm
    have hpt : f_z x = U.ι (ι_z ⟨x, hx⟩) := congrArg (fun f : U_T.toScheme ⟶ Y ↦ f ⟨x, hx⟩) hcomp
    change f_z x ∈ U; rw [hpt]; exact (ι_z ⟨x, hx⟩).2
  let U_W : W_T.toScheme.Opens := W_T.ι ⁻¹ᵁ U_T
  letI : Module T Γ(ℒ_W.obj, U_W) := Scheme.Modules.sectionsBaseModule T ℒ_W.obj U_W
  have : IsNormalScheme (Spec (.of T)) := isNormalScheme_Spec (.of T)
  have : IsLocallyNoetherian (Spec (.of T)) := inferInstance
  have : IsNormalScheme W_T.toScheme := IsNormalScheme.of_isOpenImmersion W_T.ι
  have : IsLocallyNoetherian W_T.toScheme := isLocallyNoetherian_of_isOpenImmersion W_T.ι
  have hcodim_W : ∀ w ∉ U_W, 2 ≤ Order.coheight w := fun w hw ↦ by
    rw [← order_coheight_of_isOpenImmersion W_T.ι w]
    exact hcodim_T (W_T.ι w) (not_not.mp (mem_formalPuncturedCusp_iff.not.mp hw))
  let e_W_hartogs : Γ(ℒ_W.obj, ⊤) ≃ₗ[T] Γ(ℒ_W.obj, U_W) :=
    LinearEquiv.ofBijective
      ({ toFun := ℒ_W.obj.presheaf.map U_W.leTop.op, map_add' := map_add _
         map_smul' := fun t s ↦ Scheme.Modules.presheaf_map_baseRingToStructurePresheaf_smul (R := T)
           ℒ_W.obj U_W.leTop t s } : Γ(ℒ_W.obj, ⊤) →ₗ[T] Γ(ℒ_W.obj, U_W))
      (hartogs_sections_bijective_of_isInvertible ℒ_W U_W hcodim_W)
  let j_UW : U_T.toScheme ⟶ W_T.toScheme := (Spec (.of T)).homOfLE hUW
  have hj_comp : j_UW ≫ f_U = ι_z := by
    rw [← cancel_mono U.ι, Category.assoc, f_z.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
    exact hι_z.symm
  have hj_pt : ∀ u : U_T.toScheme, W_T.ι (j_UW u) = U_T.ι u := fun u ↦
    congrArg (fun f : U_T.toScheme ⟶ Spec (.of T) ↦ f u) (Scheme.homOfLE_ι _ hUW)
  have hj_img : j_UW ''ᵁ ⊤ = U_W := by
    rw [Scheme.Hom.image_top_eq_opensRange]; ext w
    change (∃ u, j_UW u = w) ↔ W_T.ι w ∈ U_T
    exact ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, hj_pt]; exact u.2,
      fun hw ↦ ⟨⟨W_T.ι w, hw⟩, W_T.ι.isOpenEmbedding.injective (hj_pt ⟨W_T.ι w, hw⟩)⟩⟩
  let e_U_iso : (Scheme.Modules.pullback j_UW).obj ℒ_W.obj ≅
      ((InvertibleSheaf.pullback ι_z).obj ℱ).obj :=
    (Scheme.Modules.pullbackComp j_UW f_U).app ℱ.obj ≪≫ (Scheme.Modules.pullbackCongr hj_comp).app ℱ.obj
  let e0_pack := restrictOpenSectionsEquiv' T j_UW (Scheme.homOfLE_ι _ hUW) hj_img
    (fun u _ ↦ show W_T.ι (j_UW u) ∈ U_T from by rw [hj_pt]; exact u.2)
    (M := ℒ_W.obj) (W_U := (⊤ : U_T.toScheme.Opens)) (W_X := U_W)
  let e0 := e0_pack.1.trans (pullbackSectionsEquivOfIso T e_U_iso ⊤)
  let e_UW_top : Γ(ℒ_W.obj, U_W) ≃ₗ[T] Γ(((InvertibleSheaf.pullback ι_z).obj ℱ).obj, ⊤) :=
    { toFun := e0, invFun := e0.symm, left_inv := e0.toEquiv.left_inv,
      right_inv := e0.toEquiv.right_inv, map_add' := map_add e0
      map_smul' := fun t s ↦ (e0.map_smul t s).trans (congrArg (fun r : Γ(U_T.toScheme, ⊤) ↦
        r • e0 s) (ConcreteCategory.congr_hom (Scheme.baseRingToStructurePresheaf_app_top T U_T.toScheme) t)) }
  refine ⟨e_W_hartogs.trans e_UW_top, fun V s hUV_top hpre ↦ ?_⟩
  have he_hart : e_W_hartogs (f_U.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ hUV_top s) =
      f_U.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) U_W (U_W.leTop.le.trans hUV_top) s :=
    Scheme.Hom.presheaf_map_pullbackSectionsLE f_U ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ hUV_top U_W.leTop s
  have he_UW : e_UW_top (f_U.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) U_W (U_W.leTop.le.trans hUV_top) s) =
      ι_z.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ hpre s := by
    let s_W : Γ(ℒ_W.obj, U_W) :=
      f_U.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) U_W (U_W.leTop.le.trans hUV_top) s
    let f1 : (Scheme.Modules.pullback j_UW).obj ℒ_W.obj ⟶
        (Scheme.Modules.pullback (j_UW ≫ f_U)).obj ℱ.obj :=
      (Scheme.Modules.pullbackComp j_UW f_U).hom.app ℱ.obj
    let f2 : (Scheme.Modules.pullback (j_UW ≫ f_U)).obj ℱ.obj ⟶
        (Scheme.Modules.pullback ι_z).obj ℱ.obj :=
      (Scheme.Modules.pullbackCongr hj_comp).hom.app ℱ.obj
    change f2.app ⊤ (f1.app ⊤ (e0_pack.1 s_W)) = _
    rw [e0_pack.2 s_W]
    exact (congrArg (f2.app ⊤) (Scheme.Hom.pullbackSectionsLE_comp_hom f_U ℱ.obj (U.ι ⁻¹ᵁ V)
      j_UW U_W (U_W.leTop.le.trans hUV_top)
      (fun u _ ↦ show W_T.ι (j_UW u) ∈ U_T from by rw [hj_pt]; exact u.2) s)).trans
      (Scheme.Hom.pullbackSectionsLE_congr (j_UW ≫ f_U) ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ _ hj_comp s)
  exact (congrArg e_UW_top he_hart).trans he_UW

def affineStalkToWEquiv_aux
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (hV : IsAffineOpen V) (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (z : Y) (hzV : z ∈ V) [IsGRing (Y.presheaf.stalk z)]
    (T : Type) [CommRing T]
    [Algebra (Y.presheaf.stalk z) T] [Algebra Γ(Y, V) T]
    (hf_compat : algebraMap Γ(Y, V) T =
      (algebraMap (Y.presheaf.stalk z) T).comp (Y.presheaf.germ V z hzV).hom)
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T)
    (he_A : ∀ r : Γ(Y, V),
      letI : Algebra Γ(Y, V) (Y.presheaf.stalk z) := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
      e (algebraMap Γ(Y, V) (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (Y.presheaf.stalk z)) r) = algebraMap Γ(Y, V) T r)
    (f_z : Spec (.of T) ⟶ Y)
    (hf_z : f_z = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk z) T)) ≫
      Y.fromSpecStalk z)
    (f_V : Spec (.of T) ⟶ V.toScheme)
    (hf_V_spec : f_V = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) T)) ≫ hV.isoSpec.inv) :
    let R_z := Y.presheaf.stalk z
    let W_T : (Spec (.of T)).Opens := f_z ⁻¹ᵁ U
    let f_U : W_T.toScheme ⟶ U.toScheme := f_z.resLE U W_T le_rfl
    letI : Module T (AdicCompletion (maximalIdeal R_z)
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z)) :=
      Module.compHom _ e.symm.toRingHom
    letI : W_T.toScheme.Over (Spec (.of T)) := ⟨W_T.ι⟩
    letI : Module T Γ(((InvertibleSheaf.pullback f_U).obj ℱ).obj, ⊤) :=
      Scheme.Modules.sectionsBaseModule T _ ⊤
    AdicCompletion (maximalIdeal R_z)
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z) ≃ₗ[T]
      Γ(((InvertibleSheaf.pullback f_U).obj ℱ).obj, ⊤) :=
  (affineStalkAlgPack V hV U hU_dense hcodim ℱ z hzV T e he_A).1.trans
    ((affineAlgToVPack V hV U hU_dense hcodim ℱ z hzV T e he_A f_V hf_V_spec).1.trans
      (affineVToWPack V hV U hU_dense hcodim ℱ z hzV T hf_compat f_z hf_z f_V hf_V_spec).1)

theorem affineStalkToWEquiv_germ_aux
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (hV : IsAffineOpen V) (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (z : Y) (hzV : z ∈ V) [IsGRing (Y.presheaf.stalk z)]
    (T : Type) [CommRing T]
    [Algebra (Y.presheaf.stalk z) T] [Algebra Γ(Y, V) T]
    (hf_compat : algebraMap Γ(Y, V) T =
      (algebraMap (Y.presheaf.stalk z) T).comp (Y.presheaf.germ V z hzV).hom)
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T)
    (he_A : ∀ r : Γ(Y, V),
      letI : Algebra Γ(Y, V) (Y.presheaf.stalk z) := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
      e (algebraMap Γ(Y, V) (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (Y.presheaf.stalk z)) r) = algebraMap Γ(Y, V) T r)
    (f_z : Spec (.of T) ⟶ Y)
    (hf_z : f_z = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk z) T)) ≫
      Y.fromSpecStalk z)
    (f_V : Spec (.of T) ⟶ V.toScheme)
    (hf_V_spec : f_V = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) T)) ≫ hV.isoSpec.inv)
    (s : Γ(((Scheme.Modules.pushforward U.ι).obj ℱ.obj), V))
    (hUV_top : (⊤ : (f_z ⁻¹ᵁ U).toScheme.Opens) ≤ (f_z.resLE U (f_z ⁻¹ᵁ U) le_rfl) ⁻¹ᵁ (U.ι ⁻¹ᵁ V)) :
    affineStalkToWEquiv_aux V hV U hU_dense hcodim ℱ z hzV T hf_compat e he_A
        f_z hf_z f_V hf_V_spec
        (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk z))
          (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z)
          (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.germ V z hzV s)) =
      (f_z.resLE U (f_z ⁻¹ᵁ U) le_rfl).pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ hUV_top s := by
  dsimp only [affineStalkToWEquiv_aux]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  rw [(affineStalkAlgPack V hV U hU_dense hcodim ℱ z hzV T e he_A).2 s]
  rw [(affineAlgToVPack V hV U hU_dense hcodim ℱ z hzV T e he_A f_V hf_V_spec).2 s (fun u _ ↦ u.2)]
  exact (affineVToWPack V hV U hU_dense hcodim ℱ z hzV T hf_compat f_z hf_z f_V hf_V_spec).2
    s (fun u _ ↦ u.2) hUV_top

@[instance_reducible]
def stalkToTAlgebra (Y : Scheme.{0}) (z : Y) (T : Type) [CommRing T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T) :
    Algebra (Y.presheaf.stalk z) T :=
  (e.toRingHom.comp (algebraMap (Y.presheaf.stalk z) _)).toAlgebra

@[instance_reducible]
def openToTAlgebra {Y : Scheme.{0}} (V : Y.Opens) (z : Y) (hzV : z ∈ V) (T : Type) [CommRing T]
    [Algebra (Y.presheaf.stalk z) T] : Algebra Γ(Y, V) T :=
  ((algebraMap (Y.presheaf.stalk z) T).comp (Y.presheaf.germ V z hzV).hom).toAlgebra

def stalkToSpecMap (Y : Scheme.{0}) (z : Y) (T : Type) [CommRing T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T) :
    Spec (.of T) ⟶ Y :=
  letI := stalkToTAlgebra Y z T e
  Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk z) T)) ≫ Y.fromSpecStalk z

def openToSpecMap {Y : Scheme.{0}} (V : Y.Opens) (hV : IsAffineOpen V) (z : Y) (hzV : z ∈ V)
    (T : Type) [CommRing T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T) :
    Spec (.of T) ⟶ V.toScheme :=
  letI := stalkToTAlgebra Y z T e
  letI := openToTAlgebra V z hzV T
  Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) T)) ≫ hV.isoSpec.inv

lemma adicStalkEquiv_ringProps {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (hV : IsAffineOpen V) (z : Y) (hzV : z ∈ V) [IsGRing (Y.presheaf.stalk z)]
    (T : Type) [CommRing T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T) :
    IsDomain T ∧ IsNoetherianRing T ∧ IsIntegrallyClosed T := by
  let R_z := Y.presheaf.stalk z
  have hNoeth_AV : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let _ : Algebra Γ(Y, V) R_z := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
  have : IsLocalization (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl R_z :=
    hV.isLocalization_stalk ⟨z, hzV⟩
  have : IsNoetherianRing R_z :=
    IsLocalization.isNoetherianRing (hV.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl R_z hNoeth_AV
  have hnorm_z := isNormalScheme_iff_forall_stalk.mp ‹_› z
  have : IsDomain R_z := hnorm_z.1
  have : IsIntegrallyClosed R_z := hnorm_z.2
  have ⟨hdom_hat, hic_hat⟩ := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R_z)
  have : IsNoetherianRing (AdicCompletion (maximalIdeal R_z) R_z) := inferInstance
  exact ⟨e.symm.injective.isDomain e.symm.toRingHom,
    isNoetherianRing_of_ringEquiv (AdicCompletion (maximalIdeal R_z) R_z) e,
    hic_hat.of_equiv e⟩

def affineCompletedStalkEquiv_aux
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (hV : IsAffineOpen V) (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (z : Y) (hzV : z ∈ V) [IsGRing (Y.presheaf.stalk z)]
    (T : Type) [CommRing T]
    [Algebra (Y.presheaf.stalk z) T] [Algebra Γ(Y, V) T]
    (hf_compat : algebraMap Γ(Y, V) T =
      (algebraMap (Y.presheaf.stalk z) T).comp (Y.presheaf.germ V z hzV).hom)
    (I_aug : Ideal T)
    (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T)
    (he_A : ∀ r : Γ(Y, V),
      letI : Algebra Γ(Y, V) (Y.presheaf.stalk z) := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
      e (algebraMap Γ(Y, V) (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (Y.presheaf.stalk z)) r) = algebraMap Γ(Y, V) T r)
    (f_z : Spec (.of T) ⟶ Y)
    (hf_z : f_z = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk z) T)) ≫
      Y.fromSpecStalk z)
    (f_V : Spec (.of T) ⟶ V.toScheme)
    (hf_V_spec : f_V = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) T)) ≫ hV.isoSpec.inv)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ U.toScheme)
    (hι_z : ι_z ≫ U.ι = (formalPuncturedCusp T I_aug).ι ≫ f_z) :
    letI : Module T (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z)) :=
      Module.compHom _ e.symm.toRingHom
    letI : (formalPuncturedCusp T I_aug).toScheme.Over (Spec (.of T)) :=
      ⟨(formalPuncturedCusp T I_aug).ι⟩
    AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z) ≃ₗ[T]
      Γ(((InvertibleSheaf.pullback ι_z).obj ℱ).obj, ⊤) :=
  have hprops := adicStalkEquiv_ringProps V hV z hzV T e
  have : IsDomain T := hprops.1
  have : IsNoetherianRing T := hprops.2.1
  have : IsIntegrallyClosed T := hprops.2.2
  (affineStalkToWEquiv_aux V hV U hU_dense hcodim ℱ z hzV T hf_compat e he_A
      f_z hf_z f_V hf_V_spec).trans
    (affineWToPuncturedPack U ℱ T I_aug hcodim_T f_z ι_z hι_z).1

theorem affineCompletedStalkEquiv_germ_aux
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (hV : IsAffineOpen V) (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (z : Y) (hzV : z ∈ V) [IsGRing (Y.presheaf.stalk z)]
    (T : Type) [CommRing T]
    [Algebra (Y.presheaf.stalk z) T] [Algebra Γ(Y, V) T]
    (hf_compat : algebraMap Γ(Y, V) T =
      (algebraMap (Y.presheaf.stalk z) T).comp (Y.presheaf.germ V z hzV).hom)
    (I_aug : Ideal T)
    (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T)
    (he_A : ∀ r : Γ(Y, V),
      letI : Algebra Γ(Y, V) (Y.presheaf.stalk z) := Y.presheaf.algebra_section_stalk ⟨z, hzV⟩
      e (algebraMap Γ(Y, V) (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (Y.presheaf.stalk z)) r) = algebraMap Γ(Y, V) T r)
    (f_z : Spec (.of T) ⟶ Y)
    (hf_z : f_z = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk z) T)) ≫
      Y.fromSpecStalk z)
    (f_V : Spec (.of T) ⟶ V.toScheme)
    (hf_V_spec : f_V = Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, V) T)) ≫ hV.isoSpec.inv)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ U.toScheme)
    (hι_z : ι_z ≫ U.ι = (formalPuncturedCusp T I_aug).ι ≫ f_z)
    (s : Γ(((Scheme.Modules.pushforward U.ι).obj ℱ.obj), V))
    (hUV_top : (⊤ : (f_z ⁻¹ᵁ U).toScheme.Opens) ≤
      (f_z.resLE U (f_z ⁻¹ᵁ U) le_rfl) ⁻¹ᵁ (U.ι ⁻¹ᵁ V))
    (hpre : (⊤ : (formalPuncturedCusp T I_aug).toScheme.Opens) ≤ ι_z ⁻¹ᵁ (U.ι ⁻¹ᵁ V)) :
    affineCompletedStalkEquiv_aux V hV U hU_dense hcodim ℱ z hzV T hf_compat I_aug hcodim_T
        e he_A f_z hf_z f_V hf_V_spec ι_z hι_z
        (AdicCompletion.of (maximalIdeal (Y.presheaf.stalk z))
          (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z)
          (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.germ V z hzV s)) =
      ι_z.pullbackSectionsLE ℱ.obj (U.ι ⁻¹ᵁ V) ⊤ hpre s := by
  have hprops := adicStalkEquiv_ringProps V hV z hzV T e
  have : IsDomain T := hprops.1
  have : IsNoetherianRing T := hprops.2.1
  have : IsIntegrallyClosed T := hprops.2.2
  dsimp only [affineCompletedStalkEquiv_aux]
  rw [LinearEquiv.trans_apply,
    affineStalkToWEquiv_germ_aux V hV U hU_dense hcodim ℱ z hzV T hf_compat e he_A
      f_z hf_z f_V hf_V_spec s hUV_top]
  exact (affineWToPuncturedPack U ℱ T I_aug hcodim_T f_z ι_z hι_z).2 V s hUV_top hpre

/-- Completed-stalk `T`-linear equivalence over an explicit affine open `V ∋ z` of a locally
Noetherian normal scheme `Y`. -/
def affineCompletedStalkEquiv
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (V : Y.Opens) (hV : IsAffineOpen V) (U : Y.Opens) (hU_dense : Dense (U : Set Y))
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x) (ℱ : InvertibleSheaf U.toScheme)
    (z : Y) (hzV : z ∈ V) (_hzU : z ∉ U) [IsGRing (Y.presheaf.stalk z)]
    (T : Type) [CommRing T] (I_aug : Ideal T)
    (hcodim_T : ∀ x : Spec (.of T), I_aug ≤ x.asIdeal → 2 ≤ Order.coheight x)
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk z)) (Y.presheaf.stalk z) ≃+* T)
    (ι_z : (formalPuncturedCusp T I_aug).toScheme ⟶ U.toScheme)
    (hι_z : ι_z ≫ U.ι = (formalPuncturedCusp T I_aug).ι ≫ Spec.map (CommRingCat.ofHom
      (e.toRingHom.comp (algebraMap (Y.presheaf.stalk z) _))) ≫ Y.fromSpecStalk z) :
    letI : Module T (AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z)) :=
      Module.compHom _ e.symm.toRingHom
    letI : (formalPuncturedCusp T I_aug).toScheme.Over (Spec (.of T)) :=
      ⟨(formalPuncturedCusp T I_aug).ι⟩
    AdicCompletion (maximalIdeal (Y.presheaf.stalk z))
        (((Scheme.Modules.pushforward U.ι).obj ℱ.obj).presheaf.stalk z) ≃ₗ[T]
      Γ(((InvertibleSheaf.pullback ι_z).obj ℱ).obj, ⊤) :=
  let instZ := stalkToTAlgebra Y z T e
  let instV := @openToTAlgebra Y V z hzV T _ instZ
  @affineCompletedStalkEquiv_aux Y _ _ V hV U hU_dense hcodim ℱ z hzV _ T _ instZ instV
    rfl I_aug hcodim_T e (fun _ ↦ rfl) (stalkToSpecMap Y z T e) rfl
    (openToSpecMap V hV z hzV T e) rfl ι_z hι_z

end AffineGermEval

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
