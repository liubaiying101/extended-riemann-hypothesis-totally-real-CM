module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalSectionsPullbackFacts
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSectionsPullback
import Mathlib.Tactic.HaveI

/-!
# Boundary Base-Change Compatibility `cuspBdryEquiv_comp_φ_compat`

Proves exact base-change compatibility of `B.φ r` and `cuspBdryEquiv` with `bdryEvalO` and
`bdryTrivUnit` via `cuspBdryEquivExplicit_symm_apply`, `GlobalSectionsPullbackFacts`, and
`cuspBdryEquiv_comp_φ_compat_gen`.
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

omit [NumberField.IsTotallyReal F] in
private lemma subst_scheme_lhs_to_eval {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (m₁ m₂ : ℕ) (hm : m₁ = m₂) (r₁ : Fin m₁) (r₂ : Fin m₂) (hr : HEq r₁ r₂)
    {O R' A_O : Type} [CommRing O] [CommRing R'] [CommRing A_O]
    [Algebra O R'] [Module.Flat O R'] [Algebra O A_O]
    (A_R₁ A_R₂ : Type) [c₁ : CommRing A_R₁] [c₂ : CommRing A_R₂] (hA : A_R₁ = A_R₂) (hcA : HEq c₁ c₂)
    [alg₁ : Algebra R' A_R₁] [alg₂ : Algebra R' A_R₂] (halg : HEq alg₁ alg₂)
    [instAlgAO : Algebra A_O A_R₂]
    (φ_inc : CommRingCat.of A_O ⟶ CommRingCat.of A_R₂)
    {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O)) (hprop : IsProper s_O)
    (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules) [ℰ_O.IsQuasicoherent]
    (i_O : Spec (.of A_O) ⟶ Y_O) [IsClosedImmersion i_O]
    (hi_O : i_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O)))
    (Y₁ : Scheme.{0})
    (hY : Y₁ = pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (ℒ₁ : InvertibleSheaf Y₁)
    (hℒ : HEq ℒ₁ ((InvertibleSheaf.pullback (pullback.fst s_O
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))))).obj ℒ_O))
    (ℰ₁ : Y₁.Modules)
    (hℰ : HEq ℰ₁ ((Scheme.Modules.pullback (pullback.fst s_O
      (Spec.map (CommRingCat.ofHom (algebraMap O R'))))).obj ℰ_O))
    (i₁ : Spec (.of A_R₁) ⟶ Y₁)
    (i₂ : Spec (.of A_R₂) ⟶ pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
    (hi : HEq i₁ i₂)
    [hc₁ : IsClosedImmersion i₁] [hc₂ : IsClosedImmersion i₂]
    (w : CommSq (Spec.map φ_inc) i₂ i_O
      (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))))
    (htrivO : (InvertibleSheaf.pullback i_O).obj ℒ_O ≅ InvertibleSheaf.trivial _)
    (htriv₁ : Nonempty ((InvertibleSheaf.pullback i₁).obj ℒ₁ ≅ InvertibleSheaf.trivial _))
    (htriv₂ : Nonempty ((InvertibleSheaf.pullback i₂).obj
      ((InvertibleSheaf.pullback (pullback.fst s_O
        (Spec.map (CommRingCat.ofHom (algebraMap O R'))))).obj ℒ_O) ≅ InvertibleSheaf.trivial _))
    (hht : HEq htriv₁ htriv₂)
    (σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O))
    (σ₁ : A_R₁ →ₐ[R'] (CuspPUnramFin p 𝔫 → R'))
    (σ₂ : A_R₂ →ₐ[R'] (CuspPUnramFin p 𝔫 → R')) (hσ : HEq σ₁ σ₂)
    (M₁ : Type) [add₁ : AddCommGroup M₁] (hM : M₁ = C_pkSpace p (2 * r₂.1 + 1 : ℤ) 𝔫 R')
    (hadd : HEq add₁ (inferInstance : AddCommGroup (C_pkSpace p (2 * r₂.1 + 1 : ℤ) 𝔫 R')))
    [instModA₁ : Module A_R₁ M₁]
    (hModA : HEq instModA₁ (cuspBdryModule (p := p) (2 * r₂.1 + 1 : ℤ) σ₂))
    [instModR₁ : Module R' M₁]
    (hModR : HEq instModR₁ (inferInstance : Module R' (C_pkSpace p (2 * r₂.1 + 1 : ℤ) 𝔫 R')))
    [instTw₁ : IsScalarTower R' A_R₁ M₁]
    (eM₁ : M₁ ≃ₗ[R'] C_pkSpace p (2 * r₁.1 + 1 : ℤ) 𝔫 R')
    (heM : HEq eM₁ (LinearEquiv.refl R' (C_pkSpace p (2 * r₂.1 + 1 : ℤ) 𝔫 R')))
    (heM_A₁ : ∀ (a : A_R₁) (x : M₁),
      eM₁ (a • x) = cuspPointwiseAct (2 * r₁.1 + 1 : ℤ) (σ₁ a) (eM₁ x))
    (φ_O : ℰ_O ⟶ (letI := cuspBdryModule (2 * r₂.1 + 1 : ℤ) σ_O;
      cuspSkyscraperSheaf i_O (C_pkSpace p (2 * r₂.1 + 1 : ℤ) 𝔫 O)))
    (hcomp_R' : ∀ x : R', i₂.appTop.hom ((pullback.snd s_O (Spec.map (CommRingCat.ofHom
        (algebraMap O R')))).appTop.hom ((Scheme.ΓSpecIso (.of R')).inv x)) =
      (Scheme.ΓSpecIso (.of A_R₂)).inv (algebraMap R' A_R₂ x))
    (f_mod : (letI := cuspBdryModule (2 * r₂.1 + 1 : ℤ) σ_O;
      letI := cuspBdryModule (2 * r₂.1 + 1 : ℤ) σ₂;
      (ModuleCat.extendScalars φ_inc.hom).obj
          (ModuleCat.of A_O (C_pkSpace p (2 * r₂.1 + 1 : ℤ) 𝔫 O)) ⟶
        ModuleCat.of A_R₂ (C_pkSpace p (2 * r₂.1 + 1 : ℤ) 𝔫 R')))
    (hf_mod : ∀ m₀ : C_pkSpace p (2 * r₂.1 + 1 : ℤ) 𝔫 O,
      (letI := cuspBdryModule (2 * r₂.1 + 1 : ℤ) σ_O;
      letI := cuspBdryModule (2 * r₂.1 + 1 : ℤ) σ₂;
      f_mod.hom ((ModuleCat.extendRestrictScalarsAdj φ_inc.hom).unit.app _ m₀)) =
        C_pkSpace_mapRingHom (2 * r₂.1 + 1 : ℤ) (algebraMap O R') m₀)
    (φ₁ : ℰ₁ ⟶ cuspSkyscraperSheaf i₁ M₁)
    (hφ : HEq φ₁ (baseChangeBdryMapGen r₂ φ_inc s_O ℰ_O i_O i₂ w σ_O σ₂ φ_O f_mod))
    (q : ℕ)
    (x₁ : Γ((TauCeti.tensorPow ℒ₁ q).obj ⊗ ℰ₁, ⊤))
    (c : R') (s₀ : Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤))
    (hx : letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩;
      letI : Module O Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) :=
        Scheme.Modules.sectionsBaseModule O _ ⊤;
      HEq x₁ (pullbackHodgeSectionGen s_O hprop ℒ_O ℰ_O q c s₀))
    (u_triv : A_R₂ˣ)
    (hu_triv : u_triv.1 = (Scheme.ΓSpecIso (.of A_R₂)).hom.hom
      (trivAutUnit ((pullbackTrivializationOfCommSq w ℒ_O htrivO).symm ≪≫ htriv₂.some)).val) :
    letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
    letI : Module O Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) :=
      Scheme.Modules.sectionsBaseModule O _ ⊤
    ((cuspBdryEquivExplicit r₁ i₁ ℒ₁ htriv₁ eM₁ σ₁ heM_A₁
        (fun _ ↦ LinearEquiv.refl R' _) (fun _ _ _ ↦ rfl) q).symm
      (((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow ℒ₁ q).obj).map φ₁)).hom x₁)).1 =
      (cuspPointwiseAct (2 * r₂.1 + 1 : ℤ) (σ₂ (u_triv.1 ^ q))
        (c • C_pkSpace_mapRingHom (2 * r₂.1 + 1 : ℤ) (algebraMap O R')
          (bdryEvalO_gen s_O ℒ_O ℰ_O i_O hi_O σ_O (2 * r₂.1 + 1 : ℤ) φ_O htrivO q s₀))).1 := by
  subst hm hA hY
  rw [heq_iff_eq] at hr
  subst hr
  subst hM
  rw [heq_iff_eq] at hcA hadd hℒ hℰ
  subst hcA hadd hℒ hℰ
  rw [heq_iff_eq] at halg hi hModR
  subst halg hi hModR
  rw [heq_iff_eq] at hModA
  subst hModA
  have htw : instTw₁ = cuspBdryModule_isScalarTower (2 * r₁.1 + 1 : ℤ) σ₂ := Subsingleton.elim _ _
  subst htw
  rw [heq_iff_eq] at hht heM hσ hφ hx
  subst hht heM hσ hφ hx
  have hinst : hc₁ = hc₂ := Subsingleton.elim _ _
  subst hinst
  refine (@cuspBdryEquivExplicit_symm_apply F _ _ p 𝔫 m₁ r₁ R' A_R₁
    (C_pkSpace p (2 * r₁.1 + 1 : ℤ) 𝔫 R')
    _ _ _ _ (cuspBdryModule (2 * r₁.1 + 1 : ℤ) σ₁) _
    (cuspBdryModule_isScalarTower (2 * r₁.1 + 1 : ℤ) σ₁)
    _ _ _ _ _ (LinearEquiv.refl R' _) σ₁ heM_A₁
    (fun _ ↦ LinearEquiv.refl R' _) (fun _ _ _ ↦ rfl) q _).trans ?_
  dsimp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  have h_gen := @cuspBdryEquiv_comp_φ_compat_gen F _ _ p _ 𝔫 m₁ r₁ O R' A_O A_R₁
    _ _ _ _ _ _ _ _ φ_inc Y_O s_O hprop ℒ_O ℰ_O _ i_O _ hi_O _ w htrivO _
    σ_O σ₁ φ_O hcomp_R' f_mod hf_mod u_triv hu_triv q c s₀
  dsimp only [pullbackBdryEvalGen] at h_gen
  exact h_gen

private lemma b_commRing_heq_local {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    HEq (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).instCommRingA
      (inferInstance : CommRing (bdryExtRing L.E.O' D.closedBoundary.A_O (extRing L.E R))) :=
  HEq.rfl

private lemma b_alg_heq_local {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    HEq (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).instAlgA
      (inferInstance : Algebra (extRing L.E R)
        (bdryExtRing L.E.O' D.closedBoundary.A_O (extRing L.E R))) :=
  HEq.rfl

private lemma b_instMod_heq_local {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) :
    HEq ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).instModA_MB r)
      (cuspBdryModule (p := p) (2 * r.1 + 1 : ℤ) (D.closedBoundary.σ_cusp (extRing L.E R))) :=
  HEq.rfl

private lemma b_eM_heq_local {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) :
    HEq ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).eM_bdry r)
      (LinearEquiv.refl (extRing L.E R) (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 (extRing L.E R))) :=
  HEq.rfl

private lemma b_σ_heq_local {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    HEq (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).σ_cusp
      (D.closedBoundary.σ_cusp (extRing L.E R)) :=
  HEq.rfl

private lemma compat_rhs_u {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (htrivO : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _) (q : ℕ) :
    let R' := extRing L.E R
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    let u_triv := bdryTrivUnit D R hpos htrivO
    let u_triv' : (bdryExtRing L.E.O' D.closedBoundary.A_O R')ˣ := bdryTrivUnit D R hpos htrivO
    D.closedBoundary.σ_cusp R' (u_triv'.1 ^ q) = B.σ_cusp (u_triv.1 ^ q) := rfl

theorem cuspBdryEquiv_comp_φ_compat {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (htrivO : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    (q : ℕ) (r : Fin D.hodge.m) (c : extRing L.E R)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    let R' := extRing L.E R
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    let u_triv := bdryTrivUnit D R hpos htrivO
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    ((cuspBdryEquiv B r (fun _ ↦ LinearEquiv.refl R' _) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) q).symm
      (((sectionsFunctor ⊤).map ((tensorLeft (TauCeti.tensorPow B.ℒ q).obj).map (B.φ r))).hom
        (hodgeSectionsPullbackEquiv D R hpos q r (c ⊗ₜ[L.E.O'] s₀)))).1 =
      (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (B.σ_cusp (u_triv.1 ^ q))
        (c • C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R')
          (bdryEvalO D hpos htrivO q r s₀))).1 := by
  intro R' B u_triv
  let _ : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let _ : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  dsimp only [cuspBdryEquiv]
  let A_R := bdryExtRing L.E.O' D.closedBoundary.A_O (extRing L.E R)
  let φ_inc : CommRingCat.of D.closedBoundary.A_O ⟶ CommRingCat.of A_R :=
    CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := L.E.O') (A := D.closedBoundary.A_O)
        (B := extRing L.E R))
  let i' : Spec (.of A_R) ⟶
      pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R)))) :=
    baseChangeBoundaryImmersion (R' := extRing L.E R) D.closedBoundary.iBdry_O
      D.closedBoundary.hiBdry_O
  let w : CommSq (Spec.map φ_inc) i' D.closedBoundary.iBdry_O
      (pullback.fst Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R))))) :=
    (isPullback_baseChangeBoundary (R' := extRing L.E R) D.closedBoundary).toCommSq
  let instClosedI' : IsClosedImmersion i' :=
    isClosedImmersion_baseChangeBoundaryImmersion D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O
  let htriv' := nonempty_pullback_baseChangeBoundary_iso_trivial (R' := extRing L.E R) Q.ℒ_even
    D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O
  let f_mod := baseChangeC_pkHom (R' := extRing L.E R) (2 * r.1 + 1 : ℤ) D.closedBoundary
  let u_triv' : A_Rˣ := bdryTrivUnit D R hpos htrivO
  have h1 := @subst_scheme_lhs_to_eval F _ _ p _ 𝔫 B.m D.hodge.m rfl r r HEq.rfl L.E.O' (extRing L.E R)
    D.closedBoundary.A_O _ _ _ _ _ _ B.A_bdry A_R B.instCommRingA inferInstance rfl
    (b_commRing_heq_local D R hpos) B.instAlgA inferInstance (b_alg_heq_local D R hpos)
    inferInstance φ_inc (quotient L.σY') Q.sBase Q.instProperBase Q.ℒ_even (D.hodge.ℰ_O r) _
    D.closedBoundary.iBdry_O _ D.closedBoundary.hiBdry_O B.Y (b_Y_eq D R hpos) B.ℒ (b_ℒ_heq D R hpos)
    (B.ℰ r) (b_ℰ_heq D R hpos r) B.iBdry i' (b_iBdry_heq D R hpos) B.instClosedZ instClosedI'
    w htrivO B.htrivBdry htriv' (b_htriv_heq D R hpos)
    D.closedBoundary.σ_O B.σ_cusp (D.closedBoundary.σ_cusp (extRing L.E R)) (b_σ_heq_local D R hpos)
    (B.M_bdry r) (B.instAddMB r) rfl HEq.rfl (B.instModA_MB r) (b_instMod_heq_local D R hpos r)
    (B.instModR_MB r) HEq.rfl (B.instTowerMB r) (B.eM_bdry r) (b_eM_heq_local D R hpos r)
    (B.heM_bdry_A r) (D.cuspMap.φ_O hpos r) (fun x₀ ↦ b_hcomp_R' D R x₀) f_mod
    (fun m₀ ↦ baseChangeC_pkHom_unit (R' := extRing L.E R) (2 * r.1 + 1 : ℤ) D.closedBoundary m₀)
    (B.φ r) (b_φ_heq_rhs D R hpos r) q (hodgeSectionsPullbackEquiv D R hpos q r (c ⊗ₜ[L.E.O'] s₀))
    c s₀ (by
      change HEq (hodgeSectionsPullbackEquiv D R hpos q r (c ⊗ₜ[L.E.O'] s₀)) (compatHodgeRHS D R q r c s₀)
      exact b_hodge_heq D R hpos q r c s₀)
    u_triv' (b_hu_triv D R hpos htrivO)
  refine h1.trans ?_
  have h_u : D.closedBoundary.σ_cusp (extRing L.E R) (u_triv'.1 ^ q) = B.σ_cusp (u_triv.1 ^ q) :=
    compat_rhs_u D R hpos htrivO q
  dsimp only [R', bdryEvalO]
  rw [h_u]

end BoundaryCompat

end Lib.HilbertModularForms.Silliman.ConstTerm
