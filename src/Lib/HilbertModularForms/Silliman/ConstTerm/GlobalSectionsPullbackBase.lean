module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspUnitPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSectionsPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectionFormulaCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectionFormulaTriv
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.Tactic.HaveI

/-!
# Boundary Base-Change Compatibility `cuspBdryEquiv_comp_φ_compat`

Proves exact base-change compatibility of `B.φ r` and `cuspBdryEquiv` with `bdryEvalO` and
`bdryTrivUnit` via `cuspBdryEquivExplicit_symm_apply`, `tensorPowPushforwardIso_baseChange`,
`tensorPowPushforwardIso_comp_trivAut`, and `moduleSpecΓFunctor_map_comp_tilde_map`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits MonoidalCategory NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

section BoundaryCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma tilde_isoTop_inv_smul_ΓSpecIso {A : Type} [CommRing A]
    (M_cat : ModuleCat (CommRingCat.of A)) (u : Γ(Spec (.of A), ⊤))
    (z : Γ(tilde (R := .of A) M_cat, ⊤)) :
    (tilde.isoTop (R := .of A) M_cat).inv.hom (u • z) =
      ((Scheme.ΓSpecIso (.of A)).hom.hom u) • (tilde.isoTop (R := .of A) M_cat).inv.hom z := by
  have hu : u = (Scheme.ΓSpecIso (.of A)).inv (((Scheme.ΓSpecIso (.of A)).hom.hom) u) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).hom_inv_id u).symm
  conv_lhs => rw [hu]
  exact ((tilde.isoTop (R := .of A) M_cat).inv.hom).map_smul
    ((Scheme.ΓSpecIso (.of A)).hom.hom u) z

private lemma tilde_isoTop_inv_pushforward_trivAut {A : Type} [CommRing A]
    (M_cat : ModuleCat (CommRingCat.of A)) {Y : Scheme.{0}} (i : Spec (.of A) ⟶ Y)
    (ℒ : InvertibleSheaf Y)
    (e0 e0' : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial (Spec (.of A)))
    (q : ℕ)
    (y : Γ((TauCeti.tensorPow ℒ q).obj ⊗ (Scheme.Modules.pushforward i).obj (tilde (R := .of A) M_cat), ⊤)) :
    (tilde.isoTop (R := .of A) M_cat).inv.hom (((sectionsFunctor ⊤).map
      ((tensorPowPushforwardIso i ℒ e0' q).hom.app (tilde (R := .of A) M_cat))).hom y) =
      (((Scheme.ΓSpecIso (.of A)).hom.hom (trivAutUnit (e0.symm ≪≫ e0')).val) ^ q) •
        ((tilde.isoTop (R := .of A) M_cat).inv.hom (((sectionsFunctor ⊤).map
          ((tensorPowPushforwardIso i ℒ e0 q).hom.app (tilde (R := .of A) M_cat))).hom y)) := by
  obtain ⟨φ_triv, hφ_sc, hφ_eq⟩ :=
    tensorPowPushforwardIso_comp_trivAut i ℒ e0 e0' q (tilde (R := .of A) M_cat)
  rw [hφ_eq, Functor.map_comp]
  let z : Γ(tilde (R := .of A) M_cat, ⊤) :=
    ((sectionsFunctor ⊤).map
      ((tensorPowPushforwardIso i ℒ e0 q).hom.app (tilde (R := .of A) M_cat))).hom y
  change (tilde.isoTop (R := .of A) M_cat).inv.hom
      ((((λ_ (tilde (R := .of A) M_cat)).inv ≫ (φ_triv ▷ tilde (R := .of A) M_cat) ≫
        (λ_ (tilde (R := .of A) M_cat)).hom).app ⊤) z) = _
  rw [leftUnitor_whiskerRight_app_top, hφ_sc, tilde_isoTop_inv_smul_ΓSpecIso, map_pow]

omit [NumberField.IsTotallyReal F] in
lemma tilde_isoTop_inv_pushforward_trivAut_cpk {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (k : ℤ)
    {R' A : Type} [CommRing R'] [CommRing A] [Algebra R' A]
    (σ_cusp : A →ₐ[R'] (CuspPUnramFin p 𝔫 → R'))
    [Module A (C_pkSpace p k 𝔫 R')]
    (h_smul : ∀ (a : A) (z : C_pkSpace p k 𝔫 R'), (a • z).1 = (cuspPointwiseAct k (σ_cusp a) z).1)
    {Y : Scheme.{0}} (i : Spec (.of A) ⟶ Y) (ℒ : InvertibleSheaf Y)
    (e0 e0' : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial (Spec (.of A)))
    (q : ℕ) (u : Aˣ)
    (hu : u.1 = (Scheme.ΓSpecIso (.of A)).hom.hom (trivAutUnit (e0.symm ≪≫ e0')).val)
    (y : Γ((TauCeti.tensorPow ℒ q).obj ⊗
      (Scheme.Modules.pushforward i).obj
        (tilde (R := .of A) (ModuleCat.of A (C_pkSpace p k 𝔫 R'))), ⊤)) :
    ((tilde.isoTop (R := .of A) (ModuleCat.of A (C_pkSpace p k 𝔫 R'))).inv.hom
      (((sectionsFunctor ⊤).map ((tensorPowPushforwardIso i ℒ e0' q).hom.app
        (tilde (R := .of A) (ModuleCat.of A (C_pkSpace p k 𝔫 R'))))).hom y)).1 =
      (cuspPointwiseAct k (σ_cusp (u.1 ^ q))
        ((tilde.isoTop (R := .of A) (ModuleCat.of A (C_pkSpace p k 𝔫 R'))).inv.hom
          (((sectionsFunctor ⊤).map ((tensorPowPushforwardIso i ℒ e0 q).hom.app
            (tilde (R := .of A) (ModuleCat.of A (C_pkSpace p k 𝔫 R'))))).hom y))).1 := by
  let M_cat := ModuleCat.of A (C_pkSpace p k 𝔫 R')
  have h := tilde_isoTop_inv_pushforward_trivAut M_cat i ℒ e0 e0' q y
  refine (congrArg Subtype.val h).trans ?_
  rw [← hu]
  exact h_smul (u.1 ^ q) _

lemma bc_cpx_eq_gen {Y_O Y' : Scheme.{0}} {p_bc : Y' ⟶ Y_O} {A_O A_R : CommRingCat}
    {g_Z : Spec A_R ⟶ Spec A_O} {i_O : Spec A_O ⟶ Y_O} {i' : Spec A_R ⟶ Y'}
    (w : CommSq g_Z i' i_O p_bc) (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules)
    (M_O : ModuleCat A_O) (M_R : ModuleCat A_R)
    (htrivO : (InvertibleSheaf.pullback i_O).obj ℒ_O ≅ InvertibleSheaf.trivial (Spec A_O))
    (φ_O : ℰ_O ⟶ (Scheme.Modules.pushforward i_O).obj (tilde M_O))
    (ψ_bc : (Scheme.Modules.pullback g_Z).obj (tilde M_O) ⟶ tilde M_R) (q : ℕ) :
    let ℒ' := (InvertibleSheaf.pullback p_bc).obj ℒ_O
    let hodgeIso := (Functor.Monoidal.μIso (Scheme.Modules.pullback p_bc)
        (TauCeti.tensorPow ℒ_O q).obj ℰ_O).symm ≪≫
      tensorIso ((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc (TauCeti.tensorPow ℒ_O q))).symm ≪≫
        pullbackTensorPowIso p_bc ℒ_O q) (Iso.refl _)
    let φ' : (Scheme.Modules.pullback p_bc).obj ℰ_O ⟶
        (Scheme.Modules.pushforward i').obj (tilde M_R) :=
      (Scheme.Modules.pullback p_bc).map φ_O ≫
        (Scheme.Modules.pushforwardBaseChange w).app (tilde M_O) ≫ (Scheme.Modules.pushforward i').map ψ_bc
    let e0_pull := pullbackTrivializationOfCommSq w ℒ_O htrivO
    let iso_topO : (TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O ⟶ (Scheme.Modules.pushforward i_O).obj (tilde M_O) :=
      (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O ≫
        (tensorPowPushforwardIso i_O ℒ_O htrivO q).hom.app (tilde M_O)
    hodgeIso.hom ≫ (tensorLeft (TauCeti.tensorPow ℒ' q).obj).map φ' ≫
        (tensorPowPushforwardIso i' ℒ' e0_pull q).hom.app (tilde M_R) =
      (Scheme.Modules.pullback p_bc).map iso_topO ≫
        (Scheme.Modules.pushforwardBaseChange w).app (tilde M_O) ≫ (Scheme.Modules.pushforward i').map ψ_bc := by
  intro ℒ' hodgeIso φ' e0_pull iso_topO
  dsimp only [iso_topO, φ']
  rw [(Scheme.Modules.pullback p_bc).map_comp, Category.assoc,
    (tensorLeft (TauCeti.tensorPow ℒ' q).obj).map_comp, (tensorLeft (TauCeti.tensorPow ℒ' q).obj).map_comp]
  simp only [Category.assoc]
  have hpb_nat := (tensorPowPushforwardIso i' ℒ' e0_pull q).hom.naturality ψ_bc
  dsimp only [Functor.comp_obj, Functor.comp_map] at hpb_nat
  erw [hpb_nat]
  have hpb_bc := tensorPowPushforwardIso_baseChange w ℒ_O htrivO (tilde M_O) q
  dsimp only at hpb_bc
  simp only [← Category.assoc]; congr 1
  have h_l_δ : hodgeIso.hom ≫ (𝟙 _ ⊗ₘ (Scheme.Modules.pullback p_bc).map φ_O) ≫
      (𝟙 _ ⊗ₘ (Scheme.Modules.pushforwardBaseChange w).app (tilde M_O)) =
      (Scheme.Modules.pullback p_bc).map ((tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O) ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback p_bc) (TauCeti.tensorPow ℒ_O q).obj
        ((Scheme.Modules.pushforward i_O).obj (tilde M_O)) ≫
      (((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc (TauCeti.tensorPow ℒ_O q))).symm ≪≫
        pullbackTensorPowIso p_bc ℒ_O q).hom ⊗ₘ (Scheme.Modules.pushforwardBaseChange w).app (tilde M_O)) := by
    dsimp only [hodgeIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, Functor.Monoidal.μIso_inv]
    simp only [Category.assoc]
    change Functor.OplaxMonoidal.δ _ _ _ ≫ (_ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ (Scheme.Modules.pullback p_bc).map φ_O) ≫
        (𝟙 _ ⊗ₘ (Scheme.Modules.pushforwardBaseChange w).app (tilde M_O)) = _
    rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom]
    simp only [Category.comp_id, Category.id_comp]
    rw [← Category.id_comp ((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc (TauCeti.tensorPow ℒ_O q))).inv ≫
        (pullbackTensorPowIso p_bc ℒ_O q).hom), ← tensorHom_comp_tensorHom]
    have hd := Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback p_bc) (𝟙 (TauCeti.tensorPow ℒ_O q).obj) φ_O
    rw [(Scheme.Modules.pullback p_bc).map_id] at hd
    rw [← Category.assoc, hd, Category.assoc]
    rw [show (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O = 𝟙 _ ⊗ₘ φ_O from
      (MonoidalCategory.id_tensorHom _ _).symm, Category.id_comp]
  rw [show (tensorLeft (TauCeti.tensorPow ℒ' q).obj).map ((Scheme.Modules.pullback p_bc).map φ_O) =
      𝟙 _ ⊗ₘ (Scheme.Modules.pullback p_bc).map φ_O from (MonoidalCategory.id_tensorHom _ _).symm,
    show (tensorLeft (TauCeti.tensorPow ℒ' q).obj).map ((Scheme.Modules.pushforwardBaseChange w).app (tilde M_O)) =
      𝟙 _ ⊗ₘ (Scheme.Modules.pushforwardBaseChange w).app (tilde M_O) from (MonoidalCategory.id_tensorHom _ _).symm,
    Category.assoc hodgeIso.hom, h_l_δ, Category.assoc, Category.assoc]
  erw [← hpb_bc]; simp only [Category.assoc]

private lemma presheaf_map_eqToHom_heq {X : Scheme.{0}} (M : X.Modules) (U V : X.Opens)
    (hUV : V = U) (y : Γ(M, U)) (z : Γ(M, V)) (hyz : HEq y z) :
    M.presheaf.map (eqToHom hUV).op y = z := by
  subst hUV; cases hyz; rw [eqToHom_refl, op_id]
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (op _)) z

private lemma pullback_spec_unit_top {A_O A_R : Type} [CommRing A_O] [CommRing A_R]
    (φ_inc : CommRingCat.of A_O ⟶ CommRingCat.of A_R) (M_O : ModuleCat (CommRingCat.of A_O))
    (s : Γ(tilde (R := .of A_O) M_O, ⊤)) :
    ((Scheme.Modules.pullback (Spec.map φ_inc)).obj (tilde (R := .of A_O) M_O)).presheaf.map
        (eqToHom (Scheme.Hom.preimage_top (Spec.map φ_inc)).symm).op
        ((Spec.map φ_inc).pullbackSections (tilde (R := .of A_O) M_O) ⊤ s) =
      (moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ_inc)).unit.app
          (tilde (R := .of A_O) M_O))) s := by
  erw [Scheme.Hom.pullbackSections_apply]
  exact presheaf_map_eqToHom_heq _ _ _ _ _ _ HEq.rfl

lemma hodge_pullback_bdry_eval_gen {O R' A_O A_R : Type} [CommRing O] [CommRing R']
    [CommRing A_O] [CommRing A_R] [Algebra O R'] [Module.Flat O R'] {Y_O : Scheme.{0}}
    (s_O : Y_O ⟶ Spec (.of O)) (hprop : IsProper s_O) (i_O : Spec (.of A_O) ⟶ Y_O)
    (i' : Spec (.of A_R) ⟶ pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (φ_inc : CommRingCat.of A_O ⟶ CommRingCat.of A_R)
    (w : CommSq (Spec.map φ_inc) i' i_O (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))))
    {ℳ_O : Y_O.Modules} [ℳ_O.IsQuasicoherent]
    (M_O : ModuleCat (CommRingCat.of A_O)) (M_R : ModuleCat (CommRingCat.of A_R))
    [((Scheme.Modules.pushforward i_O).obj (tilde (R := .of A_O) M_O)).IsQuasicoherent]
    (iso_topO : ℳ_O ⟶ (Scheme.Modules.pushforward i_O).obj (tilde (R := .of A_O) M_O))
    (ψ_bc : (Scheme.Modules.pullback (Spec.map φ_inc)).obj (tilde (R := .of A_O) M_O) ⟶
      tilde (R := .of A_R) M_R) (c : R') (s₀ : Γ(ℳ_O, ⊤)) (r' : A_R)
    (hcomp_R' : i'.appTop.hom ((pullback.snd s_O (Spec.map (CommRingCat.ofHom
      (algebraMap O R')))).appTop.hom ((Scheme.ΓSpecIso (.of R')).inv c)) = (Scheme.ΓSpecIso (.of A_R)).inv r') :
    let p_bc := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
    letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
    letI : (pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))).Over (Spec (.of R')) :=
      ⟨pullback.snd s_O _⟩
    letI : Module O Γ(ℳ_O, ⊤) := Scheme.Modules.sectionsBaseModule O _ ⊤
    (tilde.isoTop (R := .of A_R) M_R).inv.hom (((sectionsFunctor ⊤).map
      ((Scheme.Modules.pullback p_bc).map iso_topO ≫
        (Scheme.Modules.pushforwardBaseChange w).app (tilde (R := .of A_O) M_O) ≫
        (Scheme.Modules.pushforward i').map ψ_bc)).hom
      (globalSectionsPullbackEquiv s_O hprop ℳ_O (c ⊗ₜ[O] s₀))) =
      r' • (tilde.isoTop (R := .of A_R) M_R).inv.hom (moduleSpecΓFunctor.map ψ_bc
        (moduleSpecΓFunctor.map ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ_inc)).unit.app
          (tilde (R := .of A_O) M_O)) (((sectionsFunctor ⊤).map iso_topO).hom s₀))) := by
  intro p_bc
  let Y' := pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
  let _ : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
  let _ : Y'.Over (Spec (.of R')) := ⟨pullback.snd s_O _⟩
  let _ : Module O Γ(ℳ_O, ⊤) := Scheme.Modules.sectionsBaseModule O _ ⊤
  let _ : Algebra R' Γ(Y', ⊤) := ((Y'.baseRingToStructurePresheaf R').app (op ⊤)).hom.toAlgebra
  let _ : Module R' Γ((Scheme.Modules.pullback p_bc).obj
      ((Scheme.Modules.pushforward i_O).obj (tilde (R := .of A_O) M_O)), ⊤) :=
    Scheme.Modules.sectionsBaseModule R' _ ⊤
  let _ : Module R' Γ((Scheme.Modules.pushforward i').obj (tilde (R := .of A_R) M_R), ⊤) :=
    Scheme.Modules.sectionsBaseModule R' _ ⊤
  have hcomp1 : ((sectionsFunctor ⊤).map ((Scheme.Modules.pullback p_bc).map iso_topO ≫
        (Scheme.Modules.pushforwardBaseChange w).app (tilde (R := .of A_O) M_O) ≫
        (Scheme.Modules.pushforward i').map ψ_bc)).hom =
      ((sectionsFunctor ⊤).map ((Scheme.Modules.pushforward i').map ψ_bc)).hom ∘ₗ
        ((sectionsFunctor ⊤).map ((Scheme.Modules.pushforwardBaseChange w).app
          (tilde (R := .of A_O) M_O))).hom ∘ₗ
        ((sectionsFunctor ⊤).map ((Scheme.Modules.pullback p_bc).map iso_topO)).hom := by
    simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_assoc]
  dsimp only [p_bc] at hcomp1 ⊢
  have hglob := globalSectionsPullbackEquiv_naturality s_O hprop iso_topO c s₀
  let s_top : Γ((Scheme.Modules.pushforward i_O).obj (tilde (R := .of A_O) M_O), ⊤) :=
    ((sectionsFunctor ⊤).map iso_topO).hom s₀
  refine (congrArg (tilde.isoTop (R := .of A_R) M_R).inv.hom
    ((congrArg (fun f ↦ f (globalSectionsPullbackEquiv s_O hprop _ (c ⊗ₜ[O] s₀))) hcomp1).trans
      ((congrArg (fun z ↦ ((sectionsFunctor ⊤).map ((Scheme.Modules.pushforward i').map ψ_bc)).hom
        (((sectionsFunctor ⊤).map ((Scheme.Modules.pushforwardBaseChange w).app
          (tilde (R := .of A_O) M_O))).hom z)) hglob).trans
      (congrArg (fun z ↦ ((sectionsFunctor ⊤).map ((Scheme.Modules.pushforward i').map ψ_bc)).hom
        (((sectionsFunctor ⊤).map ((Scheme.Modules.pushforwardBaseChange w).app
          (tilde (R := .of A_O) M_O))).hom z))
        (globalSectionsPullbackEquiv_tmul s_O hprop _ c s_top))))).trans ?_
  let cY : Γ(Y', ⊤) := ((Y'.baseRingToStructurePresheaf R').app (op ⊤)).hom c
  let z₀ : Γ((Scheme.Modules.pullback p_bc).obj
      ((Scheme.Modules.pushforward i_O).obj (tilde (R := .of A_O) M_O)), ⊤) :=
    ((Scheme.Modules.pullback p_bc).obj
      ((Scheme.Modules.pushforward i_O).obj (tilde (R := .of A_O) M_O))).presheaf.map
      (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op
      (p_bc.pullbackSections _ ⊤ s_top)
  have hsm1 : ((sectionsFunctor ⊤).map ((Scheme.Modules.pushforwardBaseChange w).app
      (tilde (R := .of A_O) M_O))).hom (c • z₀) =
      cY • ((sectionsFunctor ⊤).map ((Scheme.Modules.pushforwardBaseChange w).app
        (tilde (R := .of A_O) M_O))).hom z₀ :=
    _root_.map_smul (((sectionsFunctor ⊤).map ((Scheme.Modules.pushforwardBaseChange w).app
      (tilde (R := .of A_O) M_O))).hom) cY z₀
  have hsm2 := _root_.map_smul
    (((sectionsFunctor ⊤).map ((Scheme.Modules.pushforward i').map ψ_bc)).hom) cY
    (((sectionsFunctor ⊤).map ((Scheme.Modules.pushforwardBaseChange w).app
      (tilde (R := .of A_O) M_O))).hom z₀)
  refine (congrArg (tilde.isoTop (R := .of A_R) M_R).inv.hom
    ((congrArg (((sectionsFunctor ⊤).map ((Scheme.Modules.pushforward i').map ψ_bc)).hom) hsm1).trans
      hsm2)).trans ?_
  have hcomp' : i'.appTop.hom cY = (Scheme.ΓSpecIso (.of A_R)).inv r' := by
    dsimp only [cY]
    rw [Scheme.baseRingToStructurePresheaf_app_top]
    change i'.appTop.hom (Scheme.Modules.baseRingToGlobalSections R' Y' c) = _
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    exact hcomp_R'
  refine (tilde_isoTop_inv_pushforward_smul i' cY _).trans ?_
  rw [hcomp']
  have hid : (Scheme.ΓSpecIso (.of A_R)).hom.hom ((Scheme.ΓSpecIso (.of A_R)).inv r') = r' :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A_R)).inv_hom_id r'
  rw [hid]
  congr 1
  have hpbc := pushforwardBaseChange_app_app_pullbackSections w (tilde (R := .of A_O) M_O) ⊤ s_top
  have hnat_bc := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pushforwardBaseChange w).app (tilde (R := .of A_O) M_O)).val
    (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op
    (p_bc.pullbackSections ((Scheme.Modules.pushforward i_O).obj (tilde (R := .of A_O) M_O))
      ⊤ s_top)
  have h_mid : ((sectionsFunctor ⊤).map
      ((Scheme.Modules.pushforwardBaseChange w).app (tilde (R := .of A_O) M_O))).hom
      (((Scheme.Modules.pullback p_bc).obj
        ((Scheme.Modules.pushforward i_O).obj (tilde (R := .of A_O) M_O))).presheaf.map
        (eqToHom (Scheme.Hom.preimage_top p_bc).symm).op
        (p_bc.pullbackSections _ ⊤ s_top)) =
      ((Scheme.Modules.pullback (Spec.map φ_inc)).obj (tilde (R := .of A_O) M_O)).presheaf.map
        (eqToHom (Scheme.Hom.preimage_top (Spec.map φ_inc)).symm).op
        ((Spec.map φ_inc).pullbackSections (tilde (R := .of A_O) M_O) ⊤ s_top) := by
    change (((Scheme.Modules.pushforwardBaseChange w).app (tilde (R := .of A_O) M_O)).val.app
      (op ⊤)) _ = _
    refine hnat_bc.trans ?_
    erw [hpbc]
    change (((Scheme.Modules.pullback (Spec.map φ_inc)).obj (tilde (R := .of A_O) M_O)).presheaf.map
      (eqToHom (Scheme.Hom.preimage_top (Spec.map φ_inc))).op) _ = _
    erw [← PresheafOfModules.map_comp_apply]
    rfl
  change (tilde.isoTop (R := .of A_R) M_R).inv.hom (ψ_bc.val.app (op ⊤) _) = _
  rw [h_mid]
  refine (congrArg (tilde.isoTop (R := .of A_R) M_R).inv.hom
    (congrArg (ψ_bc.val.app (op ⊤)) (pullback_spec_unit_top φ_inc M_O s_top))).trans ?_
  rfl

lemma sectionsFunctor_top_map_comp3 {Y : Scheme.{0}} {A B C D : Y.Modules}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (s : Γ(A, ⊤)) :
    ((sectionsFunctor ⊤).map h).hom (((sectionsFunctor ⊤).map g).hom
        (((sectionsFunctor ⊤).map f).hom s)) =
      ((sectionsFunctor ⊤).map (f ≫ g ≫ h)).hom s := by
  simp only [Functor.map_comp, ModuleCat.hom_comp]; rfl


end BoundaryCompat

end Lib.HilbertModularForms.Silliman.ConstTerm
