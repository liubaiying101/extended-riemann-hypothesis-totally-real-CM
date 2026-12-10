module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalSectionsPullbackCompat
import Mathlib.Tactic.HaveI

/-!
# Split Definitional Projection and Base-Change Lemmas

Pre-evaluates `D.toQuotientBoundarySheafData.toBaseChangeInput` projections, Hodge pullback
identifications, boundary `tilde` unit comparison, and `bdryTrivUnit` comparison so
`cuspBdryEquiv_comp_φ_compat` avoids nested unfolding.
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

theorem subst_sections_iso {R' : Type} [CommRing R']
    (Y₁ Y₂ : Scheme.{0}) (hY : Y₁ = Y₂)
    (instOver₁ : Y₁.Over (Spec (.of R'))) (instOver₂ : Y₂.Over (Spec (.of R')))
    (hOver : HEq instOver₁ instOver₂)
    {ℳ₁ 𝒩₁ : Y₁.Modules} {ℳ₂ 𝒩₂ : Y₂.Modules} (hℳ : HEq ℳ₁ ℳ₂) (h𝒩 : HEq 𝒩₁ 𝒩₂)
    (iso₁ : ℳ₁ ≅ 𝒩₁) (iso₂ : ℳ₂ ≅ 𝒩₂) (hiso : HEq iso₁ iso₂)
    (x₁ : Γ(ℳ₁, ⊤)) (x₂ : Γ(ℳ₂, ⊤)) (hx : HEq x₁ x₂) :
    letI : Y₁.Over (Spec (.of R')) := instOver₁
    letI : Y₂.Over (Spec (.of R')) := instOver₂
    HEq ((sectionsTopIsoLinearEquiv (R' := R') iso₁) x₁)
      ((sectionsTopIsoLinearEquiv (R' := R') iso₂) x₂) := by
  subst hY
  rw [heq_iff_eq] at hOver hℳ h𝒩
  subst hOver hℳ h𝒩
  rw [heq_iff_eq] at hiso hx
  subst hiso hx
  exact HEq.rfl

theorem subst_trivAutUnit {A_R : Type} [CommRing A_R]
    (Y₁ Y₂ : Scheme.{0}) (hY : Y₁ = Y₂)
    (ℒ₁ : InvertibleSheaf Y₁) (ℒ₂ : InvertibleSheaf Y₂) (hℒ : HEq ℒ₁ ℒ₂)
    (i₁ : Spec (.of A_R) ⟶ Y₁) (i₂ : Spec (.of A_R) ⟶ Y₂) (hi : HEq i₁ i₂)
    (htriv₁ : Nonempty ((InvertibleSheaf.pullback i₁).obj ℒ₁ ≅ InvertibleSheaf.trivial _))
    (htriv₂ : Nonempty ((InvertibleSheaf.pullback i₂).obj ℒ₂ ≅ InvertibleSheaf.trivial _))
    (hht : HEq htriv₁ htriv₂)
    (e0₁ : (InvertibleSheaf.pullback i₁).obj ℒ₁ ≅ InvertibleSheaf.trivial _)
    (e0₂ : (InvertibleSheaf.pullback i₂).obj ℒ₂ ≅ InvertibleSheaf.trivial _)
    (he0 : HEq e0₁ e0₂) :
    (Scheme.ΓSpecIso (.of A_R)).hom.hom (trivAutUnit (e0₁.symm ≪≫ htriv₁.some)).val =
      (Scheme.ΓSpecIso (.of A_R)).hom.hom (trivAutUnit (e0₂.symm ≪≫ htriv₂.some)).val := by
  subst hY; rw [heq_iff_eq] at hℒ hi; subst hℒ hi; rw [heq_iff_eq] at hht he0; subst hht he0; rfl

section PullbackFacts

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem b_Y_eq {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).Y =
      pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R)))) := rfl

theorem b_ℒ_heq {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    HEq (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℒ
      ((InvertibleSheaf.pullback (pullback.fst Q.sBase
        (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R)))))).obj Q.ℒ_even) :=
  HEq.rfl

theorem b_ℰ_heq {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) :
    HEq ((D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℰ r)
      ((Scheme.Modules.pullback (pullback.fst Q.sBase
        (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R)))))).obj (D.hodge.ℰ_O r)) :=
  HEq.rfl

theorem b_iBdry_heq {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    HEq (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).iBdry
      (baseChangeBoundaryImmersion (R' := extRing L.E R) D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O) :=
  HEq.rfl

theorem b_htriv_heq {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    HEq (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).htrivBdry
      (nonempty_pullback_baseChangeBoundary_iso_trivial (R' := extRing L.E R) Q.ℒ_even
        D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O) :=
  HEq.rfl

theorem b_φ_heq {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
    let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) B.σ_cusp
    let φ_inc : CommRingCat.of D.closedBoundary.A_O ⟶ CommRingCat.of B.A_bdry :=
      CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := L.E.O') (A := D.closedBoundary.A_O) (B := R'))
    let i' : Spec (.of B.A_bdry) ⟶
        pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R'))) :=
      baseChangeBoundaryImmersion (R' := R') D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O
    let w := (isPullback_baseChangeBoundary (R' := R') D.closedBoundary).toCommSq
    let M_O := ModuleCat.of D.closedBoundary.A_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 L.E.O')
    let ψ_bc := (tildeFunctorCompPullbackIso φ_inc).hom.app M_O ≫
      tilde.map (baseChangeC_pkHom (R' := R') (2 * r.1 + 1 : ℤ) D.closedBoundary)
    HEq (B.φ r)
      ((Scheme.Modules.pullback (pullback.fst Q.sBase
        (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R'))))).map (D.cuspMap.φ_O hpos r) ≫
        (Scheme.Modules.pushforwardBaseChange w).app (tilde (R := .of D.closedBoundary.A_O) M_O) ≫
        (Scheme.Modules.pushforward i').map ψ_bc) :=
  HEq.rfl

theorem b_φ_heq_rhs {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    let φ_inc : CommRingCat.of D.closedBoundary.A_O ⟶ CommRingCat.of B.A_bdry :=
      CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := L.E.O') (A := D.closedBoundary.A_O) (B := R'))
    let i' : Spec (.of B.A_bdry) ⟶
        pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R'))) :=
      baseChangeBoundaryImmersion (R' := R') D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O
    let w := (isPullback_baseChangeBoundary (R' := R') D.closedBoundary).toCommSq
    HEq (B.φ r) (baseChangeBdryMapGen r φ_inc Q.sBase (D.hodge.ℰ_O r) D.closedBoundary.iBdry_O i' w
      D.closedBoundary.σ_O (D.closedBoundary.σ_cusp R') (D.cuspMap.φ_O hpos r)
      (baseChangeC_pkHom (R' := R') (2 * r.1 + 1 : ℤ) D.closedBoundary)) :=
  HEq.rfl

theorem b_h_tilde {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) D.closedBoundary.σ_O
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) (D.closedBoundary.σ_cusp R')
    let φ_inc : CommRingCat.of D.closedBoundary.A_O ⟶
        CommRingCat.of (bdryExtRing L.E.O' D.closedBoundary.A_O R') :=
      CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := L.E.O') (A := D.closedBoundary.A_O) (B := R'))
    let M_O := ModuleCat.of D.closedBoundary.A_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 L.E.O')
    let M_R := ModuleCat.of (bdryExtRing L.E.O' D.closedBoundary.A_O R')
      (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 R')
    let ψ_bc := (tildeFunctorCompPullbackIso φ_inc).hom.app M_O ≫
      tilde.map (baseChangeC_pkHom (R' := R') (2 * r.1 + 1 : ℤ) D.closedBoundary)
    ∀ m₀ : C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 L.E.O',
      (tilde.isoTop (R := .of (bdryExtRing L.E.O' D.closedBoundary.A_O R')) M_R).inv.hom
        (moduleSpecΓFunctor.map ψ_bc
          (moduleSpecΓFunctor.map ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ_inc)).unit.app
            (tilde (R := .of D.closedBoundary.A_O) M_O))
            ((tilde.toTildeΓNatIso (R := CommRingCat.of D.closedBoundary.A_O)).hom.app M_O m₀))) =
      C_pkSpace_mapRingHom (2 * r.1 + 1 : ℤ) (algebraMap L.E.O' R') m₀ := by
  intro R' φ_inc M_O M_R ψ_bc m₀
  dsimp only [ψ_bc]
  erw [moduleSpecΓFunctor_map_comp_tilde_map φ_inc]
  refine (ConcreteCategory.congr_hom
    (tilde.isoTop (R := .of (bdryExtRing L.E.O' D.closedBoundary.A_O R')) M_R).hom_inv_id _).trans ?_
  exact baseChangeC_pkHom_unit (R' := R') (2 * r.1 + 1 : ℤ) D.closedBoundary m₀

theorem b_hodge_iso_heq {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) :
    HEq (hodgePullbackIso D R hpos q r)
      (hodgePullbackIsoGen (R' := extRing L.E R) Q.sBase Q.ℒ_even (D.hodge.ℰ_O r) q) :=
  HEq.rfl

def compatHodgeRHS {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R] (q : ℕ) (r : Fin D.hodge.m) (c : extRing L.E R)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    let R' := extRing L.E R
    let p_bc := pullback.fst Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R')))
    Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback p_bc).obj Q.ℒ_even) q).obj ⊗
      (Scheme.Modules.pullback p_bc).obj (D.hodge.ℰ_O r), ⊤) :=
  pullbackHodgeSectionGen Q.sBase Q.instProperBase Q.ℒ_even (D.hodge.ℰ_O r) q c s₀

theorem b_hodge_heq {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) (c : extRing L.E R)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    HEq (hodgeSectionsPullbackEquiv D R hpos q r (c ⊗ₜ[L.E.O'] s₀))
      (compatHodgeRHS D R q r c s₀) := by
  let R' := extRing L.E R
  let Y' := pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R')))
  let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
  let _ : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  let _ : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  let inst₁ : B.Y.Over (Spec (.of R')) := ⟨pullback.snd Q.sBase _⟩
  let inst₂ : Y'.Over (Spec (.of R')) := ⟨pullback.snd Q.sBase _⟩
  let _ := inst₂
  have hx := hodgeSectionsPullbackEquiv_apply D R hpos q r (c ⊗ₜ[L.E.O'] s₀)
  change HEq (hodgeSectionsPullbackEquiv D R hpos q r (c ⊗ₜ[L.E.O'] s₀) :
      Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)) _
  rw [hx]
  dsimp only [compatHodgeRHS, pullbackHodgeSectionGen, LinearEquiv.trans_apply]
  exact subst_sections_iso B.Y Y' (b_Y_eq D R hpos) inst₁ inst₂ HEq.rfl HEq.rfl HEq.rfl
    (hodgePullbackIso D R hpos q r) (hodgePullbackIsoGen (R' := R') Q.sBase Q.ℒ_even (D.hodge.ℰ_O r) q)
    (b_hodge_iso_heq D R hpos q r) _ _ HEq.rfl

theorem b_hu_triv {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R]
    [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (htrivO : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _) :
    let R' := extRing L.E R
    let A_R := bdryExtRing L.E.O' D.closedBoundary.A_O R'
    let i' : Spec (.of A_R) ⟶
        pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R'))) :=
      baseChangeBoundaryImmersion (R' := R') D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O
    let φ_inc : CommRingCat.of D.closedBoundary.A_O ⟶ CommRingCat.of A_R :=
      CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := L.E.O') (A := D.closedBoundary.A_O) (B := R'))
    let w : CommSq (Spec.map φ_inc) i' D.closedBoundary.iBdry_O
        (pullback.fst Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R')))) :=
      (isPullback_baseChangeBoundary (R' := R') D.closedBoundary).toCommSq
    let htriv' := nonempty_pullback_baseChangeBoundary_iso_trivial (R' := R') Q.ℒ_even
      D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O
    (bdryTrivUnit D R hpos htrivO).1 = (Scheme.ΓSpecIso (.of A_R)).hom.hom
      (trivAutUnit ((pullbackTrivializationOfCommSq w Q.ℒ_even htrivO).symm ≪≫ htriv'.some)).val := by
  intro R' A_R i' φ_inc w htriv'
  let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
  change (Units.map (Scheme.ΓSpecIso (.of B.A_bdry)).hom.hom.toMonoidHom
      (trivAutUnit ((pullbackTrivializationOfCommSq
        ((isPullback_baseChangeBoundary (R' := R') D.closedBoundary).toCommSq)
        Q.ℒ_even htrivO).symm ≪≫ B.htrivBdry.some))).1 = _
  dsimp only [Units.coe_map, MonoidHom.coe_ofClass]
  let ℒ' := (InvertibleSheaf.pullback (pullback.fst Q.sBase
      (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R'))))).obj Q.ℒ_even
  exact subst_trivAutUnit B.Y _ (b_Y_eq D R hpos) B.ℒ ℒ' (b_ℒ_heq D R hpos)
    B.iBdry i' (b_iBdry_heq D R hpos) B.htrivBdry htriv' (b_htriv_heq D R hpos) _ _ HEq.rfl

theorem b_hcomp_R' {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [Algebra ℤ_[p] R] (x₀ : extRing L.E R) :
    let R' := extRing L.E R
    let A_R := bdryExtRing L.E.O' D.closedBoundary.A_O R'
    let i' : Spec (.of A_R) ⟶
        pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R'))) :=
      baseChangeBoundaryImmersion (R' := R') D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O
    i'.appTop.hom ((pullback.snd Q.sBase (Spec.map (CommRingCat.ofHom
        (algebraMap L.E.O' R')))).appTop.hom ((Scheme.ΓSpecIso (.of R')).inv x₀)) =
      (Scheme.ΓSpecIso (.of A_R)).inv (algebraMap R' A_R x₀) := by
  intro R' A_R i'
  have hcomp := baseChangeBoundaryImmersion_comp_snd (R' := R')
    D.closedBoundary.iBdry_O D.closedBoundary.hiBdry_O
  have h1 : (i' ≫ pullback.snd Q.sBase _).appTop ((Scheme.ΓSpecIso (.of R')).inv x₀) =
      i'.appTop ((pullback.snd Q.sBase _).appTop ((Scheme.ΓSpecIso (.of R')).inv x₀)) := by
    rw [Scheme.Hom.comp_appTop]; rfl
  change i'.appTop ((pullback.snd Q.sBase _).appTop ((Scheme.ΓSpecIso (.of R')).inv x₀)) = _
  rw [← h1, hcomp]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (algebraMap R' A_R))).symm x₀

end PullbackFacts

end Lib.HilbertModularForms.Silliman.ConstTerm
