module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalSectionsPullbackBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSectionsPullback
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Generic Boundary Base-Change Compatibility

Proves `cuspBdryEquiv_comp_φ_compat_gen` over arbitrary schemes and algebras for use in
`GlobalSectionsPullback.lean`.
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

def pullbackHodgeSectionGen {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    [Module.Flat O R'] {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O)) (hprop : IsProper s_O)
    (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules) [ℰ_O.IsQuasicoherent]
    (q : ℕ) (c : R') (s₀ : Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤)) :
    let p_bc := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
    Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback p_bc).obj ℒ_O) q).obj ⊗
      (Scheme.Modules.pullback p_bc).obj ℰ_O, ⊤) :=
  letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
  letI : (pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))).Over (Spec (.of R')) :=
    ⟨pullback.snd s_O _⟩
  letI : Module O Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) :=
    Scheme.Modules.sectionsBaseModule O _ ⊤
  ((globalSectionsPullbackEquiv (R' := R') s_O hprop _).trans
    (sectionsTopIsoLinearEquiv (R' := R') (hodgePullbackIsoGen (R' := R') s_O ℒ_O ℰ_O q)))
    (c ⊗ₜ[O] s₀)

section BoundaryCompatGen

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def baseChangeBdryMapGen {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} (r : Fin m)
    {O R' A_O A_R : Type} [CommRing O] [CommRing R'] [CommRing A_O] [CommRing A_R]
    [Algebra O R'] [Algebra O A_O] [Algebra R' A_R]
    (φ_inc : CommRingCat.of A_O ⟶ CommRingCat.of A_R)
    {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O)) (ℰ_O : Y_O.Modules)
    (i_O : Spec (.of A_O) ⟶ Y_O)
    (i' : Spec (.of A_R) ⟶ pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (w : CommSq (Spec.map φ_inc) i' i_O (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))))
    (σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O)) (σ_cusp : A_R →ₐ[R'] (CuspPUnramFin p 𝔫 → R'))
    (φ_O : ℰ_O ⟶ (letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_O;
      cuspSkyscraperSheaf i_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O)))
    (f_mod : (letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_O;
      letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_cusp;
      (ModuleCat.extendScalars φ_inc.hom).obj
          (ModuleCat.of A_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O)) ⟶
        ModuleCat.of A_R (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R'))) :
    (Scheme.Modules.pullback (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))).obj ℰ_O ⟶
      (letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_cusp;
        cuspSkyscraperSheaf i' (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')) :=
  letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_O
  letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_cusp
  let M_O := ModuleCat.of A_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O)
  let ψ_bc := (tildeFunctorCompPullbackIso φ_inc).hom.app M_O ≫ tilde.map f_mod
  (Scheme.Modules.pullback _).map φ_O ≫
    (Scheme.Modules.pushforwardBaseChange w).app (tilde (R := .of A_O) M_O) ≫
    (Scheme.Modules.pushforward i').map ψ_bc

def pullbackBdryEvalGen {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {m : ℕ} (r : Fin m)
    {O R' A_O A_R : Type} [CommRing O] [CommRing R'] [CommRing A_O] [CommRing A_R]
    [Algebra O R'] [Module.Flat O R'] [Algebra O A_O] [Algebra R' A_R]
    (φ_inc : CommRingCat.of A_O ⟶ CommRingCat.of A_R)
    {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O)) (hprop : IsProper s_O)
    (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules) [ℰ_O.IsQuasicoherent]
    (i_O : Spec (.of A_O) ⟶ Y_O)
    (i' : Spec (.of A_R) ⟶ pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (w : CommSq (Spec.map φ_inc) i' i_O (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))))
    (htriv' : Nonempty ((InvertibleSheaf.pullback i').obj
      ((InvertibleSheaf.pullback (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))).obj ℒ_O) ≅
        InvertibleSheaf.trivial _))
    (σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O)) (σ_cusp : A_R →ₐ[R'] (CuspPUnramFin p 𝔫 → R'))
    (φ_O : ℰ_O ⟶ (letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_O;
      cuspSkyscraperSheaf i_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O)))
    (f_mod : (letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_O;
      letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_cusp;
      (ModuleCat.extendScalars φ_inc.hom).obj
          (ModuleCat.of A_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O)) ⟶
        ModuleCat.of A_R (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')))
    (q : ℕ) (c : R') (s₀ : Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤)) :
    C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R' :=
  let p_bc := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
  let ℒ' := (InvertibleSheaf.pullback p_bc).obj ℒ_O
  letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_cusp
  let M_R := ModuleCat.of A_R (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')
  (tilde.isoTop (R := .of A_R) M_R).inv.hom (((sectionsFunctor ⊤).map
    ((tensorPowPushforwardIso i' ℒ' htriv'.some q).hom.app (tilde (R := .of A_R) M_R))).hom
      (((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ' q).obj).map
        (baseChangeBdryMapGen r φ_inc s_O ℰ_O i_O i' w σ_O σ_cusp φ_O f_mod))).hom
        (pullbackHodgeSectionGen s_O hprop ℒ_O ℰ_O q c s₀)))

omit [NumberField.IsTotallyReal F] in
theorem cuspBdryEquiv_comp_φ_compat_gen {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {m : ℕ} (r : Fin m) {O R' A_O A_R : Type} [CommRing O] [CommRing R'] [CommRing A_O] [CommRing A_R]
    [Algebra O R'] [Module.Flat O R'] [Algebra O A_O] [Algebra R' A_R]
    (φ_inc : CommRingCat.of A_O ⟶ CommRingCat.of A_R)
    {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O)) (hprop : IsProper s_O)
    (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules) [ℰ_O.IsQuasicoherent]
    (i_O : Spec (.of A_O) ⟶ Y_O) [IsClosedImmersion i_O]
    (hi_O : i_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O)))
    (i' : Spec (.of A_R) ⟶ pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (w : CommSq (Spec.map φ_inc) i' i_O (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))))
    (htrivO : (InvertibleSheaf.pullback i_O).obj ℒ_O ≅ InvertibleSheaf.trivial _)
    (htriv' : Nonempty ((InvertibleSheaf.pullback i').obj
      ((InvertibleSheaf.pullback (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))).obj ℒ_O) ≅
        InvertibleSheaf.trivial _))
    (σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O)) (σ_cusp : A_R →ₐ[R'] (CuspPUnramFin p 𝔫 → R'))
    (φ_O : ℰ_O ⟶ (letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_O;
      cuspSkyscraperSheaf i_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O)))
    (hcomp_R' : ∀ x : R', i'.appTop.hom ((pullback.snd s_O (Spec.map (CommRingCat.ofHom
        (algebraMap O R')))).appTop.hom ((Scheme.ΓSpecIso (.of R')).inv x)) =
      (Scheme.ΓSpecIso (.of A_R)).inv (algebraMap R' A_R x))
    (f_mod : (letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_O;
      letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_cusp;
      (ModuleCat.extendScalars φ_inc.hom).obj
          (ModuleCat.of A_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O)) ⟶
        ModuleCat.of A_R (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')))
    (hf_mod : ∀ m₀ : C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O,
      (letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_O;
      letI := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_cusp;
      f_mod.hom ((ModuleCat.extendRestrictScalarsAdj φ_inc.hom).unit.app _ m₀)) =
        C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap O R') m₀)
    (u_triv : A_Rˣ)
    (hu_triv : u_triv.1 = (Scheme.ΓSpecIso (.of A_R)).hom.hom
      (trivAutUnit ((pullbackTrivializationOfCommSq w ℒ_O htrivO).symm ≪≫ htriv'.some)).val)
    (q : ℕ) (c : R') (s₀ : Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤)) :
    letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
    letI : Module O Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) :=
      Scheme.Modules.sectionsBaseModule O _ ⊤
    (pullbackBdryEvalGen r φ_inc s_O hprop ℒ_O ℰ_O i_O i' w htriv' σ_O σ_cusp φ_O f_mod q c s₀).1 =
      (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp (u_triv.1 ^ q))
        (c • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap O R')
          (bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O (2 * r.1 + 1 : ℤ) φ_O htrivO q s₀))).1 := by
  let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_O
  let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) σ_cusp
  let _ : IsScalarTower R' A_R (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R') :=
    cuspBdryModule_isScalarTower (2 * r.1 + 1 : ℤ) σ_cusp
  let p_bc := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
  let ℒ' := (InvertibleSheaf.pullback p_bc).obj ℒ_O
  let _ : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
  let _ : (pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))).Over (Spec (.of R')) :=
    ⟨pullback.snd s_O _⟩
  let _ : Module O Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) :=
    Scheme.Modules.sectionsBaseModule O _ ⊤
  let M_O := ModuleCat.of A_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O)
  let M_R := ModuleCat.of A_R (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')
  let ψ_bc := (tildeFunctorCompPullbackIso φ_inc).hom.app M_O ≫ tilde.map f_mod
  let φ' := baseChangeBdryMapGen r φ_inc s_O ℰ_O i_O i' w σ_O σ_cusp φ_O f_mod
  let e0_pull := pullbackTrivializationOfCommSq w ℒ_O htrivO
  dsimp only [pullbackBdryEvalGen, pullbackHodgeSectionGen]
  let y0 := ((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ' q).obj).map φ')).hom
    (((globalSectionsPullbackEquiv (R' := R') s_O hprop _).trans
      (sectionsTopIsoLinearEquiv (R' := R') (hodgePullbackIsoGen (R' := R') s_O ℒ_O ℰ_O q)))
      (c ⊗ₜ[O] s₀))
  have h1 := tilde_isoTop_inv_pushforward_trivAut_cpk (2 * r.1 + 1 : ℤ) σ_cusp (fun _ _ ↦ rfl)
    i' ℒ' e0_pull htriv'.some q u_triv hu_triv y0
  refine h1.trans ?_
  refine congrArg (fun x ↦ (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (σ_cusp (u_triv.1 ^ q)) x).1) ?_
  let iso_topO : (TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O ⟶
      (Scheme.Modules.pushforward i_O).obj (tilde (R := .of A_O) M_O) :=
    (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O ≫
      (tensorPowPushforwardIso i_O ℒ_O htrivO q).hom.app (tilde (R := .of A_O) M_O)
  dsimp only [y0, LinearEquiv.trans_apply, LinearEquiv.coe_mk, sectionsTopIsoLinearEquiv, Functor.mapIso]
  have hbc := bc_cpx_eq_gen w ℒ_O ℰ_O M_O M_R htrivO φ_O ψ_bc q
  have hcomp_lhs : ((sectionsFunctor ⊤).map ((tensorPowPushforwardIso i' ℒ' e0_pull q).hom.app
        (tilde (R := .of A_R) M_R))).hom
      (((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ' q).obj).map φ')).hom
        (((sectionsFunctor ⊤).map (hodgePullbackIsoGen (R' := R') s_O ℒ_O ℰ_O q).hom).hom
          (globalSectionsPullbackEquiv (R' := R') s_O hprop _ (c ⊗ₜ[O] s₀)))) =
      ((sectionsFunctor ⊤).map ((Scheme.Modules.pullback p_bc).map iso_topO ≫
        (Scheme.Modules.pushforwardBaseChange w).app (tilde (R := .of A_O) M_O) ≫
        (Scheme.Modules.pushforward i').map ψ_bc)).hom
        (globalSectionsPullbackEquiv (R' := R') s_O hprop _ (c ⊗ₜ[O] s₀)) := by
    dsimp only [φ', baseChangeBdryMapGen, hodgePullbackIsoGen]
    exact (sectionsFunctor_top_map_comp3 _ _ _ _).trans
      (congrArg (fun k ↦ ((sectionsFunctor ⊤).map k).hom _) hbc)
  refine (congrArg (tilde.isoTop (R := .of A_R) M_R).inv.hom hcomp_lhs).trans ?_
  refine (hodge_pullback_bdry_eval_gen s_O hprop i_O i' φ_inc w M_O M_R iso_topO ψ_bc c s₀
    (algebraMap R' A_R c) (hcomp_R' c)).trans ?_
  rw [IsScalarTower.algebraMap_smul A_R c _]
  refine congrArg (c • ·) ?_
  let m₀ : C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 O :=
    bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O (2 * r.1 + 1 : ℤ) φ_O htrivO q s₀
  have hs_top_eq : ((sectionsFunctor ⊤).map iso_topO).hom s₀ =
      (tilde.toTildeΓNatIso (R := CommRingCat.of A_O)).hom.app M_O m₀ := by
    dsimp only [m₀, bdryEvalO_gen, LinearMap.coe_mk, AddHom.coe_mk]
    change ((sectionsFunctor ⊤).map iso_topO).hom s₀ = (tilde.isoTop (R := .of A_O) M_O).hom.hom _
    exact (ConcreteCategory.congr_hom (tilde.isoTop (R := .of A_O) M_O).inv_hom_id _).symm
  conv_lhs => rw [hs_top_eq]
  dsimp only [ψ_bc]
  erw [moduleSpecΓFunctor_map_comp_tilde_map φ_inc]
  refine (ConcreteCategory.congr_hom
    (tilde.isoTop (R := .of A_R) M_R).hom_inv_id _).trans ?_
  exact hf_mod m₀

end BoundaryCompatGen

end Lib.HilbertModularForms.Silliman.ConstTerm
