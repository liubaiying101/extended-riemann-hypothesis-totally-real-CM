module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-!
# Finite Locally Free Kernels and Dual Short Exact Sequences

1. `kernel_isFiniteLocallyFree_of_epi`: on a locally Noetherian scheme `Y`, the kernel of an
   epimorphism `F ⟶ E` of finite locally free sheaves is finite locally free.
2. `shortExact_dual`: dualizing a short exact sequence `0 → K → F → E → 0` of finite locally free
   sheaves on a scheme `Y` gives a short exact sequence `0 → E^∨ → F^∨ → K^∨ → 0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed BraidedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

private lemma split_shortExact_moduleCat {R : Type*} [CommRing R]
    {S : ShortComplex (ModuleCat R)} (hS : S.ShortExact) [Module.Projective R S.X₃] :
    ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  have hinj : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hsurj : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
  obtain ⟨s, hs⟩ := Module.projective_lifting_property S.g.hom LinearMap.id hsurj
  have hker (x : S.X₂) : S.g.hom (x - s (S.g.hom x)) = 0 := by
    rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
  choose t ht using fun x ↦ (hex (x - s (S.g.hom x))).mp (hker x)
  have ht_add (x y : S.X₂) : t (x + y) = t x + t y := hinj (by
    rw [map_add, ht, ht, ht, map_add, map_add]; abel)
  have ht_smul (c : R) (x : S.X₂) : t (c • x) = c • t x := hinj (by
    rw [_root_.map_smul, ht, ht, _root_.map_smul, _root_.map_smul, smul_sub])
  refine ⟨ModuleCat.ofHom { toFun := t, map_add' := ht_add, map_smul' := ht_smul }, ?_⟩
  ext x; apply hinj
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.coe_mk,
    AddHom.coe_mk, ModuleCat.hom_id, LinearMap.id_apply, ht]
  have hz : S.g.hom (S.f.hom x) = 0 := LinearMap.congr_fun (congrArg (·.hom) S.zero) x
  rw [hz, map_zero, sub_zero]

/-- On a locally Noetherian scheme `Y`, the kernel of an epimorphism between finite locally free
sheaves is finite locally free. -/
theorem kernel_isFiniteLocallyFree_of_epi {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    {F E : FiniteLocallyFreeSheaf Y} (π : F.obj ⟶ E.obj) [Epi π] :
    Scheme.Modules.isFiniteLocallyFree Y (kernel π) := by
  have : (kernel π).IsFinitePresentation := Scheme.Modules.isFinitePresentation_kernel π
  have : (kernel π).IsQuasicoherent := inferInstance
  refine (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback Y.affineCover (kernel π)).mpr
    fun i ↦ ?_
  let U := Y.affineCover.X i
  let fU : U ⟶ Y := Y.affineCover.f i
  have : IsAffine U := inferInstance
  have : IsOpenImmersion fU := inferInstance
  have : Flat fU := inferInstance
  let P := Scheme.Modules.pullback fU
  have hS : ((ShortComplex.kernelSequence π).map P).ShortExact :=
    (TauCeti.kernelSequence_shortExact π).map_of_exact P
  have : Mono ((ShortComplex.kernelSequence π).map P).f := hS.mono_f
  have : Epi ((ShortComplex.kernelSequence π).map P).g := hS.epi_g
  let eU : U ≅ Spec Γ(U, ⊤) := U.isoSpec
  let Pe := Scheme.Modules.pullback eU.inv
  have : Flat eU.inv := inferInstance
  have hSe : (((ShortComplex.kernelSequence π).map P).map Pe).ShortExact :=
    hS.map_of_exact Pe
  let R := Γ(U, ⊤)
  let Q := moduleSpecΓFunctor (R := R)
  have : ((((ShortComplex.kernelSequence π).map P).map Pe).X₂).IsQuasicoherent :=
    inferInstanceAs (Pe.obj (P.obj F.obj)).IsQuasicoherent
  have : ((((ShortComplex.kernelSequence π).map P).map Pe).X₃).IsQuasicoherent :=
    inferInstanceAs (Pe.obj (P.obj E.obj)).IsQuasicoherent
  let SQ := (((ShortComplex.kernelSequence π).map P).map Pe).map Q
  have hSQ : SQ.ShortExact := shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hSe
  let F_flf := (FiniteLocallyFreeSheaf.pullback (eU.inv ≫ fU)).obj F
  let E_flf := (FiniteLocallyFreeSheaf.pullback (eU.inv ≫ fU)).obj E
  have hFF := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ F_flf
  have hEF := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E_flf
  let eF_iso : (Pe.obj (P.obj F.obj)) ≅ F_flf.obj :=
    (Scheme.Modules.pullbackComp eU.inv fU).app F.obj ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (eU.inv ≫ fU) F).symm
  let eE_iso : (Pe.obj (P.obj E.obj)) ≅ E_flf.obj :=
    (Scheme.Modules.pullbackComp eU.inv fU).app E.obj ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (eU.inv ≫ fU) E).symm
  have : _root_.Module.Projective R SQ.X₃ :=
    let : _root_.Module.Projective R (Q.obj E_flf.obj) := hEF.2
    _root_.Module.Projective.of_equiv (Q.mapIso eE_iso).toLinearEquiv.symm
  obtain ⟨r, hr⟩ := split_shortExact_moduleCat hSQ
  have hsurj : Function.Surjective r.hom := fun m ↦ ⟨SQ.f.hom m, by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using LinearMap.congr_fun (congrArg (·.hom) hr) m⟩
  have : _root_.Module.Finite R SQ.X₂ :=
    let : _root_.Module.Finite R (Q.obj F_flf.obj) := hFF.1
    _root_.Module.Finite.equiv (Q.mapIso eF_iso).toLinearEquiv.symm
  have hfinK : _root_.Module.Finite R (Q.obj (Pe.obj (P.obj (kernel π)))) :=
    _root_.Module.Finite.of_surjective r.hom hsurj
  have : _root_.Module.Projective R SQ.X₂ :=
    let : _root_.Module.Projective R (Q.obj F_flf.obj) := hFF.2
    _root_.Module.Projective.of_equiv (Q.mapIso eF_iso).toLinearEquiv.symm
  have hprojK : _root_.Module.Projective R (Q.obj (Pe.obj (P.obj (kernel π)))) :=
    _root_.Module.Projective.of_split SQ.f.hom r.hom (congrArg (·.hom) hr)
  let KSpec := Pe.obj (P.obj (kernel π))
  have hcounit : IsIso (Scheme.Modules.fromTildeΓ KSpec) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent KSpec
  have hflfSpec : Scheme.Modules.isFiniteLocallyFree (Spec R) KSpec :=
    (Scheme.Modules.isFiniteLocallyFree (Spec R)).prop_of_iso
      (@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ KSpec) hcounit)
      (TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde (Q.obj KSpec))
  let eBack : (Scheme.Modules.pullback eU.hom).obj KSpec ≅ P.obj (kernel π) :=
    (Scheme.Modules.pullbackComp eU.hom eU.inv).app (P.obj (kernel π)) ≪≫
      eqToIso (congrArg (fun g ↦ (Scheme.Modules.pullback g).obj _) eU.hom_inv_id) ≪≫
      (Scheme.Modules.pullbackId U).app (P.obj (kernel π))
  exact (Scheme.Modules.isFiniteLocallyFree U).prop_of_iso
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj eU.hom ⟨KSpec, hflfSpec⟩) ≪≫ eBack)
    ((FiniteLocallyFreeSheaf.pullback eU.hom).obj ⟨KSpec, hflfSpec⟩).property

private def kernelFork_isLimit_dual_of_cokernel {Y : Scheme.{0}}
    {K F E : Y.Modules} (f : K ⟶ F) (g : F ⟶ E) (w : f ≫ g = 0)
    (hc : IsColimit (CokernelCofork.ofπ g w)) :
    let dg : (ihom E).obj (𝟙_ Y.Modules) ⟶ (ihom F).obj (𝟙_ Y.Modules) := (pre g).app _
    let df : (ihom F).obj (𝟙_ Y.Modules) ⟶ (ihom K).obj (𝟙_ Y.Modules) := (pre f).app _
    have dw : dg ≫ df = 0 := by
      rw [← NatTrans.comp_app, ← pre_map, w]
      exact MonoidalClosed.uncurry_injective (by simp [MonoidalClosed.uncurry_eq])
    IsLimit (KernelFork.ofι dg dw) := by
  intro dg df dw
  let cT (T : Y.Modules) (u : T ⟶ (ihom F).obj (𝟙_ Y.Modules)) (hu : u ≫ df = 0) :
      Cocone (parallelPair f 0 ⋙ tensorRight T) :=
    Cocone.mk (𝟙_ Y.Modules)
      { app := fun j ↦ WalkingParallelPair.casesOn j 0 (MonoidalClosed.uncurry u)
        naturality := by
          intro i j φ
          cases φ with
          | id => simp
          | left =>
            dsimp
            rw [Category.comp_id, ← MonoidalClosed.uncurry_pre_app]
            change MonoidalClosed.uncurry (u ≫ df) = 0
            rw [hu]; simp [MonoidalClosed.uncurry_eq]
          | right => simp }
  refine KernelFork.IsLimit.ofι dg dw
    (fun {T} u hu ↦ MonoidalClosed.curry <|
      (isColimitOfPreserves (tensorRight T) hc).desc (cT T u hu))
    (fun {T} u hu ↦ by
      let hcT := isColimitOfPreserves (tensorRight T) hc
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
      exact hcT.fac (cT T u hu) WalkingParallelPair.one)
    (fun {T} u hu v hv ↦ by
      let hcT := isColimitOfPreserves (tensorRight T) hc
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_curry]
      refine hcT.hom_ext fun j ↦ ?_
      rcases j with _ | _
      · dsimp only [Functor.mapCocone_ι_app]
        change (tensorRight T).map (f ≫ g) ≫ MonoidalClosed.uncurry v =
          (tensorRight T).map (f ≫ g) ≫ hcT.desc (cT T u hu)
        rw [w]; simp
      · dsimp only [Functor.mapCocone_ι_app]
        change g ▷ T ≫ MonoidalClosed.uncurry v = g ▷ T ≫ hcT.desc (cT T u hu)
        rw [← MonoidalClosed.uncurry_pre_app]
        exact (congrArg MonoidalClosed.uncurry hv).trans (hcT.fac (cT T u hu) WalkingParallelPair.one).symm)

/-- Dualizing a short exact sequence of finite locally free sheaves gives a short exact sequence. -/
theorem shortExact_dual {Y : Scheme.{0}} {K F E : FiniteLocallyFreeSheaf Y}
    (f : K ⟶ F) (g : F ⟶ E) (w : f ≫ g = 0)
    (hS : (ShortComplex.mk f.hom g.hom (congrArg (·.hom) w)).ShortExact) :
    let dg : FiniteLocallyFreeSheaf.dual E ⟶ FiniteLocallyFreeSheaf.dual F :=
      FiniteLocallyFreeSheaf.dualFunctor.map g.op
    let df : FiniteLocallyFreeSheaf.dual F ⟶ FiniteLocallyFreeSheaf.dual K :=
      FiniteLocallyFreeSheaf.dualFunctor.map f.op
    have dw : dg.hom ≫ df.hom = 0 := by
      change (pre g.hom).app _ ≫ (pre f.hom).app _ = 0
      rw [← NatTrans.comp_app, ← pre_map, ← ObjectProperty.FullSubcategory.comp_hom, w]
      exact MonoidalClosed.uncurry_injective (by simp [MonoidalClosed.uncurry_eq])
    (ShortComplex.mk dg.hom df.hom dw).ShortExact := by
  intro dg df dw
  have hlim : IsLimit (KernelFork.ofι dg.hom dw) :=
    kernelFork_isLimit_dual_of_cokernel f.hom g.hom (congrArg (·.hom) w) hS.gIsCokernel
  refine { mono_f := mono_of_isLimit_fork hlim,
           exact := ShortComplex.exact_of_f_is_kernel _ hlim, epi_g := ?_ }
  refine Scheme.Modules.Hom.epi_of_surjective_on_affineOpens df.hom fun U hU ↦ ?_
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have : Flat hU.fromSpec := inferInstance
  let P := Scheme.Modules.pullback hU.fromSpec
  have hSP : ((ShortComplex.mk f.hom g.hom (congrArg (·.hom) w)).map P).ShortExact :=
    hS.map_of_exact P
  have : (((ShortComplex.mk f.hom g.hom (congrArg (·.hom) w)).map P).X₁).IsQuasicoherent :=
    inferInstanceAs (P.obj K.obj).IsQuasicoherent
  have : (((ShortComplex.mk f.hom g.hom (congrArg (·.hom) w)).map P).X₂).IsQuasicoherent :=
    inferInstanceAs (P.obj F.obj).IsQuasicoherent
  have : (((ShortComplex.mk f.hom g.hom (congrArg (·.hom) w)).map P).X₃).IsQuasicoherent :=
    inferInstanceAs (P.obj E.obj).IsQuasicoherent
  have hSQ := shortExact_map_moduleSpecΓFunctor_of_isQuasicoherent hSP
  let E_pull := (FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj E
  have hEF := FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E_pull
  have : _root_.Module.Projective Γ(Y, U)
      ((((ShortComplex.mk f.hom g.hom (congrArg (·.hom) w)).map P).map moduleSpecΓFunctor).X₃) :=
    let : _root_.Module.Projective Γ(Y, U) (moduleSpecΓFunctor.obj E_pull.obj) := hEF.2
    _root_.Module.Projective.of_equiv (moduleSpecΓFunctor.mapIso
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec E))).toLinearEquiv
  obtain ⟨rM0, hrM0⟩ := split_shortExact_moduleCat hSQ
  let rM : moduleSpecΓFunctor.obj (P.obj F.obj) ⟶ moduleSpecΓFunctor.obj (P.obj K.obj) := rM0
  have hrM : moduleSpecΓFunctor.map (P.map f.hom) ≫ rM =
      𝟙 (moduleSpecΓFunctor.obj (P.obj K.obj)) := hrM0
  have : (P.obj F.obj).IsQuasicoherent := inferInstance
  have : (P.obj K.obj).IsQuasicoherent := inferInstance
  have : IsIso (Scheme.Modules.fromTildeΓ (P.obj F.obj)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (P.obj F.obj)
  have : IsIso (Scheme.Modules.fromTildeΓ (P.obj K.obj)) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (P.obj K.obj)
  let rF_obj : P.obj F.obj ⟶ P.obj K.obj :=
    inv (Scheme.Modules.fromTildeΓ (P.obj F.obj)) ≫
      (tilde.functor (CommRingCat.of Γ(Y, U))).map rM ≫
      Scheme.Modules.fromTildeΓ (P.obj K.obj)
  have hrF_obj : P.map f.hom ≫ rF_obj = 𝟙 (P.obj K.obj) := by
    have hnat := (Scheme.Modules.fromTildeΓNatTrans (R := CommRingCat.of Γ(Y, U))).naturality
      (P.map f.hom)
    have hinv : Scheme.Modules.fromTildeΓ (P.obj K.obj) ≫ P.map f.hom ≫
        inv (Scheme.Modules.fromTildeΓ (P.obj F.obj)) =
        (tilde.functor (CommRingCat.of Γ(Y, U))).map
          (moduleSpecΓFunctor.map (P.map f.hom)) := by
      rw [← Category.assoc]; exact (IsIso.comp_inv_eq _).mpr hnat.symm
    have hcomp1 : (tilde.functor (CommRingCat.of Γ(Y, U))).map
        (moduleSpecΓFunctor.map (P.map f.hom)) ≫
        (tilde.functor (CommRingCat.of Γ(Y, U))).map rM =
        𝟙 ((tilde.functor (CommRingCat.of Γ(Y, U))).obj
          (moduleSpecΓFunctor.obj (P.obj K.obj))) := by
      rw [← Functor.map_comp, hrM]
      exact CategoryTheory.Functor.map_id (tilde.functor (CommRingCat.of Γ(Y, U))) _
    have hcomp2 : inv (Scheme.Modules.fromTildeΓ (P.obj K.obj)) ≫
        (Scheme.Modules.fromTildeΓ (P.obj K.obj) ≫ P.map f.hom ≫
          inv (Scheme.Modules.fromTildeΓ (P.obj F.obj))) ≫
          (tilde.functor (CommRingCat.of Γ(Y, U))).map rM ≫
          Scheme.Modules.fromTildeΓ (P.obj K.obj) =
        inv (Scheme.Modules.fromTildeΓ (P.obj K.obj)) ≫
          Scheme.Modules.fromTildeΓ (P.obj K.obj) := by
      have hmid : (Scheme.Modules.fromTildeΓ (P.obj K.obj) ≫ P.map f.hom ≫
            inv (Scheme.Modules.fromTildeΓ (P.obj F.obj))) ≫
          (tilde.functor (CommRingCat.of Γ(Y, U))).map rM ≫
            Scheme.Modules.fromTildeΓ (P.obj K.obj) =
          Scheme.Modules.fromTildeΓ (P.obj K.obj) :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ Scheme.Modules.fromTildeΓ (P.obj K.obj))
            ((congrArg (· ≫ (tilde.functor (CommRingCat.of Γ(Y, U))).map rM) hinv).trans
              hcomp1)).trans (Category.id_comp _))
      exact congrArg (inv (Scheme.Modules.fromTildeΓ (P.obj K.obj)) ≫ ·) hmid
    have hfront : P.map f.hom ≫ rF_obj =
        inv (Scheme.Modules.fromTildeΓ (P.obj K.obj)) ≫
          (Scheme.Modules.fromTildeΓ (P.obj K.obj) ≫ P.map f.hom ≫
            inv (Scheme.Modules.fromTildeΓ (P.obj F.obj))) ≫
          (tilde.functor (CommRingCat.of Γ(Y, U))).map rM ≫
          Scheme.Modules.fromTildeΓ (P.obj K.obj) :=
      (IsIso.inv_hom_id_assoc (Scheme.Modules.fromTildeΓ (P.obj K.obj))
        (P.map f.hom ≫ rF_obj)).symm.trans
        (congrArg (inv (Scheme.Modules.fromTildeΓ (P.obj K.obj)) ≫
          Scheme.Modules.fromTildeΓ (P.obj K.obj) ≫ ·)
          ((Category.assoc _ _ _).symm))
    exact hfront.trans (hcomp2.trans (IsIso.inv_hom_id _))
  have hsplitPre : SplitEpi ((pre (P.map f.hom)).app (P.obj (𝟙_ Y.Modules))) := by
    refine ⟨(pre rF_obj).app (P.obj (𝟙_ Y.Modules)), ?_⟩
    rw [← NatTrans.comp_app, ← pre_map, hrF_obj]
    exact congrArg (·.app (P.obj (𝟙_ Y.Modules))) (pre_id (P.obj K.obj))
  have hepiPre : Epi ((pre (P.map f.hom)).app (P.obj (𝟙_ Y.Modules))) := hsplitPre.epi
  have : IsIso (P.ihomComparison K.obj) :=
    FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison K hU.fromSpec
  have : IsIso (P.ihomComparison F.obj) :=
    FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison F hU.fromSpec
  have hnatIhom : P.map df.hom ≫ (P.ihomComparison K.obj).app (𝟙_ Y.Modules) =
      (P.ihomComparison F.obj).app (𝟙_ Y.Modules) ≫
        (pre (P.map f.hom)).app (P.obj (𝟙_ Y.Modules)) :=
    P.map_pre_app_comp_ihomComparison_app f.hom (𝟙_ Y.Modules)
  have hepiPull : Epi (P.map df.hom) := by
    have hcomp : Epi (P.map df.hom ≫ (P.ihomComparison K.obj).app (𝟙_ Y.Modules)) := by
      rw [hnatIhom]; infer_instance
    have heq : (P.map df.hom ≫ (P.ihomComparison K.obj).app (𝟙_ Y.Modules)) ≫
        inv ((P.ihomComparison K.obj).app (𝟙_ Y.Modules)) = P.map df.hom := by
      simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [← heq]
    infer_instance
  let eIso := Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec
  have hepiRes : Epi ((Scheme.Modules.restrictFunctor hU.fromSpec).map df.hom) :=
    ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk (eIso.app _) (eIso.app _) (eIso.hom.naturality df.hom).symm)).mpr hepiPull
  have : F.dual.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent Y).obj F.dual).property
  have : K.dual.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent Y).obj K.dual).property
  have : ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F.dual.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec F.dual.obj
  have : ((Scheme.Modules.restrictFunctor hU.fromSpec).obj K.dual.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec K.dual.obj
  have hs : Function.Surjective (((Scheme.Modules.restrictFunctor hU.fromSpec).map df.hom).app ⊤) :=
    moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent
      ((Scheme.Modules.restrictFunctor hU.fromSpec).map df.hom)
  intro y
  obtain ⟨x, hx⟩ := hs ((FiniteLocallyFreeSheaf.dual K).obj.fromSpecSectionsEquiv hU y)
  refine ⟨((FiniteLocallyFreeSheaf.dual F).obj.fromSpecSectionsEquiv hU).symm x,
    ((FiniteLocallyFreeSheaf.dual K).obj.fromSpecSectionsEquiv hU).injective ?_⟩
  rw [← Scheme.Modules.Hom.fromSpecSectionsEquiv_naturality,
    LinearEquiv.apply_symm_apply, hx]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField