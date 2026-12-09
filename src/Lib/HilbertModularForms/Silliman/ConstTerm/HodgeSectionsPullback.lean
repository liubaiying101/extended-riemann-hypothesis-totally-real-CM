module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspUnitPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.OLevelBoundary
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectionFormulaCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectionFormulaTriv
import Mathlib.Tactic.HaveI

/-!
# Hodge-Tensor Global Sections Pullback and `O'`-Level Boundary Evaluation

Specializes `CuspUnitPullback.globalSectionsPullbackEquiv` to
`R' ⊗[O'] Γ(Q.ℒ_even^{⊗ q} ⊗ D.hodge.ℰ_O r, ⊤) ≃ₗ[R'] Γ(B.ℒ^{⊗ q} ⊗ B.ℰ r, ⊤)`, proves
`NarrowRayClassGroup 𝔫`-equivariance (`hodgeSectionsPullbackEquiv_diamond`), and defines
`bdryEvalO` and `bdryTrivUnit`.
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

section HodgeSectionsPullback

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `O'`-level trivialization of `Q.ℒ_even` pulled back along `D.closedBoundary.iBdry_O`. -/
theorem nonempty_pullback_iBdry_O_trivial {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) :
    Nonempty ((InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _) := by
  let _ : IsLocalRing L.E.O' := inferInstance
  let gA : Spec (.of D.closedBoundary.A_O) ⟶ Spec (.of L.E.O') :=
    Spec.map (CommRingCat.ofHom (algebraMap L.E.O' D.closedBoundary.A_O))
  have _ : IsFinite gA :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  exact nonempty_invertibleSheaf_iso_trivial_of_isFinite_over_localRing gA _

/-- Generic sheaf isomorphism `p_bc^* (ℒ_O^{⊗ q} ⊗ ℰ_O) ≅ (p_bc^* ℒ_O)^{⊗ q} ⊗ p_bc^* ℰ_O`. -/
def hodgePullbackIsoGen {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O)) (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules)
    (q : ℕ) :
    let p_bc := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
    (Scheme.Modules.pullback p_bc).obj ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O) ≅
      (TauCeti.tensorPow ((InvertibleSheaf.pullback p_bc).obj ℒ_O) q).obj ⊗
        (Scheme.Modules.pullback p_bc).obj ℰ_O :=
  let p_bc := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
  (Functor.Monoidal.μIso (Scheme.Modules.pullback p_bc) (TauCeti.tensorPow ℒ_O q).obj ℰ_O).symm ≪≫
    tensorIso ((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc (TauCeti.tensorPow ℒ_O q))).symm ≪≫
      pullbackTensorPowIso p_bc ℒ_O q) (Iso.refl _)

/-- Sheaf isomorphism `p_bc^* (Q.ℒ_even^{⊗ q} ⊗ ℰ_O r) ≅ B.ℒ^{⊗ q} ⊗ B.ℰ r`. -/
def hodgePullbackIso {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    let p_bc := pullback.fst Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R')))
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    (Scheme.Modules.pullback p_bc).obj ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r) ≅
      (TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r :=
  hodgePullbackIsoGen (R' := extRing L.E R) Q.sBase Q.ℒ_even (D.hodge.ℰ_O r) q

/-- `R'`-linear equivalence on global sections induced by a sheaf isomorphism `ℳ ≅ 𝒩`. -/
def sectionsTopIsoLinearEquiv {R' : Type} [CommRing R'] {Y : Scheme.{0}} [Y.Over (Spec (.of R'))]
    {ℳ 𝒩 : Y.Modules} (e : ℳ ≅ 𝒩) :
    letI : Module R' Γ(ℳ, ⊤) := Scheme.Modules.sectionsBaseModule R' ℳ ⊤
    letI : Module R' Γ(𝒩, ⊤) := Scheme.Modules.sectionsBaseModule R' 𝒩 ⊤
    Γ(ℳ, ⊤) ≃ₗ[R'] Γ(𝒩, ⊤) :=
  letI : Algebra R' Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf R').app (op ⊤)).hom.toAlgebra
  letI : Module R' Γ(ℳ, ⊤) := Scheme.Modules.sectionsBaseModule R' ℳ ⊤
  letI : Module R' Γ(𝒩, ⊤) := Scheme.Modules.sectionsBaseModule R' 𝒩 ⊤
  let eTop := (sectionsFunctor ⊤).mapIso e
  { toFun := eTop.hom.hom
    invFun := eTop.inv.hom
    left_inv := fun x ↦ ConcreteCategory.congr_hom eTop.hom_inv_id x
    right_inv := fun x ↦ ConcreteCategory.congr_hom eTop.inv_hom_id x
    map_add' := map_add eTop.hom.hom
    map_smul' := fun c x ↦ map_smul eTop.hom.hom (algebraMap R' Γ(Y, ⊤) c) x }

/-- `R'`-linear base-change equivalence
`R' ⊗[O'] Γ(Q.ℒ_even^{⊗ q} ⊗ ℰ_O r, ⊤) ≃ₗ[R'] Γ(B.ℒ^{⊗ q} ⊗ B.ℰ r, ⊤)`. -/
def hodgeSectionsPullbackEquiv {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) :
    let R' := extRing L.E R
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : B.Y.Over (Spec (.of R')) := ⟨pullback.snd Q.sBase _⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    letI : Module R' Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤) :=
      Scheme.Modules.sectionsBaseModule R' _ ⊤
    R' ⊗[L.E.O'] Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) ≃ₗ[R']
      Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤) :=
  let R' := extRing L.E R
  let Y' := pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R')))
  letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
  letI : Y'.Over (Spec (.of R')) := ⟨pullback.snd Q.sBase _⟩
  letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
    Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
  letI : Module R' Γ((Scheme.Modules.pullback (pullback.fst Q.sBase
      (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R'))))).obj
        ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r), ⊤) :=
    Scheme.Modules.sectionsBaseModule R' _ ⊤
  (globalSectionsPullbackEquiv (R' := R') Q.sBase Q.instProperBase
    ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r)).trans
    (sectionsTopIsoLinearEquiv (R' := R') (hodgePullbackIso D R hpos q r))

theorem hodgeSectionsPullbackEquiv_apply {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) (x) :
    let R' := extRing L.E R
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    let Y' := pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R')))
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : B.Y.Over (Spec (.of R')) := ⟨pullback.snd Q.sBase _⟩
    letI : Y'.Over (Spec (.of R')) := ⟨pullback.snd Q.sBase _⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    letI : Module R' Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤) :=
      Scheme.Modules.sectionsBaseModule R' _ ⊤
    letI : Module R' Γ((Scheme.Modules.pullback (pullback.fst Q.sBase
        (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R'))))).obj
          ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r), ⊤) :=
      Scheme.Modules.sectionsBaseModule R' _ ⊤
    (hodgeSectionsPullbackEquiv D R hpos q r x :
      Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤)) =
      (sectionsTopIsoLinearEquiv (R' := R') (hodgePullbackIso D R hpos q r))
        (globalSectionsPullbackEquiv (R' := R') Q.sBase Q.instProperBase _ x) := rfl

theorem hodgeSectionsPullbackEquiv_smul_eR' {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) (c : extRing L.E R)
    (s : Γ((TauCeti.tensorPow (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℒ q).obj ⊗
      (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).ℰ r, ⊤)) :
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    letI : B.Y.Over (Spec (.of (extRing L.E R))) := ⟨pullback.snd Q.sBase _⟩
    letI : Module (extRing L.E R) Γ((TauCeti.tensorPow B.ℒ q).obj ⊗ B.ℰ r, ⊤) :=
      Scheme.Modules.sectionsBaseModule (extRing L.E R) _ ⊤
    c • s = B.eR' c • s := by
  let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
  let _ : B.Y.Over (Spec (.of (extRing L.E R))) := ⟨pullback.snd Q.sBase _⟩
  have h1 : (((B.Y.baseRingToStructurePresheaf (extRing L.E R)).app (op ⊤)).hom c) = B.eR' c := by
    rw [Scheme.baseRingToStructurePresheaf_app_top]
    change Scheme.Modules.baseRingToGlobalSections (extRing L.E R) B.Y c = B.eR' c
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    rfl
  exact congrArg (· • s) h1

theorem hodgeSectionsPullbackEquiv_diamond_gen {O R' : Type} [CommRing O] [CommRing R']
    [Algebra O R'] [Module.Flat O R'] {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O))
    (hprop : IsProper s_O) (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules) [ℰ_O.IsQuasicoherent]
    {G : Type*} [Monoid G] (ρ_O : G →* CategoryTheory.End ℰ_O) (q : ℕ) (g : G) (c : R')
    (s₀ : Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤)) :
    let p_bc := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
    let ℒ' := (InvertibleSheaf.pullback p_bc).obj ℒ_O
    let ℰ' := (Scheme.Modules.pullback p_bc).obj ℰ_O
    letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
    letI : (pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))).Over (Spec (.of R')) :=
      ⟨pullback.snd s_O _⟩
    letI : Module O Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) :=
      Scheme.Modules.sectionsBaseModule O _ ⊤
    letI : Module R' Γ((TauCeti.tensorPow ℒ' q).obj ⊗ ℰ', ⊤) :=
      Scheme.Modules.sectionsBaseModule R' _ ⊤
    let e : R' ⊗[O] Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) ≃ₗ[R']
        Γ((TauCeti.tensorPow ℒ' q).obj ⊗ ℰ', ⊤) :=
      (globalSectionsPullbackEquiv (R' := R') s_O hprop _).trans
        (sectionsTopIsoLinearEquiv (R' := R') (hodgePullbackIsoGen (R' := R') s_O ℒ_O ℰ_O q))
    sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow ℒ' q).obj (pullbackAction p_bc ρ_O)) g
        (e (c ⊗ₜ[O] s₀)) =
      e (c ⊗ₜ[O] sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow ℒ_O q).obj ρ_O) g s₀) := by
  let p_bc := pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))
  let ℒ' := (InvertibleSheaf.pullback p_bc).obj ℒ_O
  let ℰ' := (Scheme.Modules.pullback p_bc).obj ℰ_O
  let _ : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
  let _ : (pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))).Over (Spec (.of R')) :=
    ⟨pullback.snd s_O _⟩
  let _ : Module O Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) :=
    Scheme.Modules.sectionsBaseModule O _ ⊤
  let ρO := tensorLeftAction (TauCeti.tensorPow ℒ_O q).obj ρ_O
  let ρR := tensorLeftAction (TauCeti.tensorPow ℒ' q).obj (pullbackAction p_bc ρ_O)
  have hnat := globalSectionsPullbackEquiv_naturality s_O hprop (ρO g).asHom c s₀
  have hinter : (hodgePullbackIsoGen (R' := R') s_O ℒ_O ℰ_O q).hom ≫ (ρR g).asHom =
      (Scheme.Modules.pullback p_bc).map (ρO g).asHom ≫
        (hodgePullbackIsoGen (R' := R') s_O ℒ_O ℰ_O q).hom := by
    dsimp only [hodgePullbackIsoGen, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      Functor.Monoidal.μIso_inv]
    rw [Category.assoc]
    have hl : (((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc (TauCeti.tensorPow ℒ_O q))).inv ≫
          (pullbackTensorPowIso p_bc ℒ_O q).hom) ⊗ₘ 𝟙 ℰ') ≫ (ρR g).asHom =
        (𝟙 ((Scheme.Modules.pullback p_bc).obj (TauCeti.tensorPow ℒ_O q).obj) ⊗ₘ
          (Scheme.Modules.pullback p_bc).map (ρ_O g).asHom) ≫
        (((eqToIso (InvertibleSheaf.pullback_obj_obj p_bc (TauCeti.tensorPow ℒ_O q))).inv ≫
          (pullbackTensorPowIso p_bc ℒ_O q).hom) ⊗ₘ 𝟙 ℰ') := by
      have hρR : (ρR g).asHom =
          𝟙 (TauCeti.tensorPow ℒ' q).obj ⊗ₘ (Scheme.Modules.pullback p_bc).map (ρ_O g).asHom :=
        (MonoidalCategory.id_tensorHom _ _).symm
      rw [hρR, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp, Category.id_comp, Category.comp_id]
    have hd := Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback p_bc)
      (𝟙 (TauCeti.tensorPow ℒ_O q).obj) (ρ_O g).asHom
    rw [(Scheme.Modules.pullback p_bc).map_id] at hd
    have hρO : (ρO g).asHom = 𝟙 (TauCeti.tensorPow ℒ_O q).obj ⊗ₘ (ρ_O g).asHom :=
      (MonoidalCategory.id_tensorHom _ _).symm
    dsimp only [p_bc, ℰ'] at hl hd ⊢
    rw [hρO, hl, ← Category.assoc (Functor.OplaxMonoidal.δ _ _ _), hd, Category.assoc]
  have hsec := congrArg (fun f ↦ ((sectionsFunctor ⊤).map f).hom
      (globalSectionsPullbackEquiv s_O hprop _ (c ⊗ₜ[O] s₀))) hinter
  have hsec' : ((sectionsFunctor ⊤).map (ρR g).asHom).hom
        (((sectionsFunctor ⊤).map (hodgePullbackIsoGen (R' := R') s_O ℒ_O ℰ_O q).hom).hom
          (globalSectionsPullbackEquiv s_O hprop _ (c ⊗ₜ[O] s₀))) =
      ((sectionsFunctor ⊤).map (hodgePullbackIsoGen (R' := R') s_O ℒ_O ℰ_O q).hom).hom
        (((sectionsFunctor ⊤).map ((Scheme.Modules.pullback p_bc).map (ρO g).asHom)).hom
          (globalSectionsPullbackEquiv s_O hprop _ (c ⊗ₜ[O] s₀))) := by
    rw [Functor.map_comp, Functor.map_comp] at hsec
    exact hsec
  exact hsec'.trans (congrArg ((sectionsFunctor ⊤).map
    (hodgePullbackIsoGen (R' := R') s_O ℒ_O ℰ_O q).hom).hom hnat)

theorem hodgeSectionsPullbackEquiv_diamond {p : ℕ} [Fact p.Prime] {P : PolarizationData F}
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (D : S7OLevelBoundaryData P L Q) (R : Type) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (q : ℕ) (r : Fin D.hodge.m) (g : NarrowRayClassGroup 𝔫) (c : extRing L.E R)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)) :
    let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow B.ℒ q).obj (B.ρℰ r)) g
        (hodgeSectionsPullbackEquiv D R hpos q r (c ⊗ₜ[L.E.O'] s₀)) =
      hodgeSectionsPullbackEquiv D R hpos q r
        (c ⊗ₜ[L.E.O']
          sectionsAction ⊤ (tensorLeftAction (TauCeti.tensorPow Q.ℒ_even q).obj (D.hodge.ρℰ_O r))
            g s₀) :=
  hodgeSectionsPullbackEquiv_diamond_gen Q.sBase Q.instProperBase Q.ℒ_even (D.hodge.ℰ_O r)
    (D.hodge.ρℰ_O r) q g c s₀

lemma tilde_isoTop_inv_pushforward_smul {A M : Type} [CommRing A] [AddCommGroup M]
    [Module A M] {Y : Scheme.{0}} (i : Spec (.of A) ⟶ Y) (r : Γ(Y, ⊤))
    (z : Γ((Scheme.Modules.pushforward i).obj (tilde (R := .of A) (ModuleCat.of A M)), ⊤)) :
    (tilde.isoTop (R := .of A) (ModuleCat.of A M)).inv.hom (r • z) =
      ((Scheme.ΓSpecIso (.of A)).hom.hom (i.appTop.hom r)) •
        (tilde.isoTop (R := .of A) (ModuleCat.of A M)).inv.hom z := by
  let z' : Γ(tilde (R := .of A) (ModuleCat.of A M), ⊤) := z
  have hu : i.appTop.hom r =
      (Scheme.ΓSpecIso (.of A)).inv ((Scheme.ΓSpecIso (.of A)).hom.hom (i.appTop.hom r)) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A)).hom_inv_id (i.appTop.hom r)).symm
  change (tilde.isoTop (R := .of A) (ModuleCat.of A M)).inv.hom (i.appTop.hom r • z') = _
  conv_lhs => rw [hu]
  exact ((tilde.isoTop (R := .of A) (ModuleCat.of A M)).inv.hom).map_smul _ z'

/-- Generic `O`-level boundary evaluation linear map `Γ(ℒ_O^{⊗ q} ⊗ ℰ_O, ⊤) →ₗ[O] C_pkSpace p k 𝔫 O`. -/
def bdryEvalO_gen {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {O A_O : Type} [CommRing O] [CommRing A_O]
    [Algebra O A_O] {Y_O : Scheme.{0}} (s_O : Y_O ⟶ Spec (.of O))
    (ℒ_O : InvertibleSheaf Y_O) (ℰ_O : Y_O.Modules)
    (i_O : Spec (.of A_O) ⟶ Y_O)
    (hi_O : i_O ≫ s_O = Spec.map (CommRingCat.ofHom (algebraMap O A_O)))
    (σ_O : A_O →ₐ[O] (CuspPUnramFin p 𝔫 → O)) (k : ℤ)
    (φ_O : ℰ_O ⟶ (letI := cuspBdryModule k σ_O; cuspSkyscraperSheaf i_O (C_pkSpace p k 𝔫 O)))
    (htrivO : (InvertibleSheaf.pullback i_O).obj ℒ_O ≅ InvertibleSheaf.trivial _) (q : ℕ) :
    letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
    letI : Module O Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) :=
      Scheme.Modules.sectionsBaseModule O _ ⊤
    Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) →ₗ[O] C_pkSpace p k 𝔫 O :=
  letI := cuspBdryModule k σ_O
  letI : Y_O.Over (Spec (.of O)) := ⟨s_O⟩
  letI : Algebra O Γ(Y_O, ⊤) := ((Y_O.baseRingToStructurePresheaf O).app (op ⊤)).hom.toAlgebra
  letI : Module O Γ((TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O, ⊤) :=
    Scheme.Modules.sectionsBaseModule O _ ⊤
  letI : IsScalarTower O A_O (C_pkSpace p k 𝔫 O) := cuspBdryModule_isScalarTower k σ_O
  let M_O := ModuleCat.of A_O (C_pkSpace p k 𝔫 O)
  let iso_top : (TauCeti.tensorPow ℒ_O q).obj ⊗ ℰ_O ⟶
      (Scheme.Modules.pushforward i_O).obj (tilde M_O) :=
    (tensorLeft (TauCeti.tensorPow ℒ_O q).obj).map φ_O ≫
      (tensorPowPushforwardIso i_O ℒ_O htrivO q).hom.app (tilde M_O)
  { toFun := fun s₀ ↦
      (tilde.isoTop (R := CommRingCat.of A_O) M_O).inv.hom (((sectionsFunctor ⊤).map iso_top).hom s₀)
    map_add' := fun x y ↦
      (congrArg (tilde.isoTop (R := CommRingCat.of A_O) M_O).inv.hom
        (LinearMap.map_add (((sectionsFunctor ⊤).map iso_top).hom) x y)).trans
        (LinearMap.map_add ((tilde.isoTop (R := CommRingCat.of A_O) M_O).inv.hom) _ _)
    map_smul' := fun c x ↦ by
      refine (congrArg (tilde.isoTop (R := CommRingCat.of A_O) M_O).inv.hom
        (LinearMap.map_smul (((sectionsFunctor ⊤).map iso_top).hom)
          (((Y_O.baseRingToStructurePresheaf O).app (op ⊤)).hom c) x)).trans ?_
      have hcomm : i_O.appTop.hom (((Y_O.baseRingToStructurePresheaf O).app (op ⊤)).hom c) =
          (Scheme.ΓSpecIso (.of A_O)).inv (algebraMap O A_O c) := by
        rw [Scheme.baseRingToStructurePresheaf_app_top]
        change i_O.appTop.hom (Scheme.Modules.baseRingToGlobalSections O Y_O c) = _
        rw [Scheme.Modules.baseRingToGlobalSections_apply]
        have h1 := congrArg (fun f : Spec (.of A_O) ⟶ Spec (.of O) ↦
            f.appTop ((Scheme.ΓSpecIso (.of O)).inv c)) hi_O
        rw [Scheme.Hom.comp_appTop] at h1
        exact h1.trans (ConcreteCategory.congr_hom
          (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap O A_O))).symm c)
      refine (tilde_isoTop_inv_pushforward_smul i_O
          (((Y_O.baseRingToStructurePresheaf O).app (op ⊤)).hom c)
          (((sectionsFunctor ⊤).map iso_top).hom x)).trans ?_
      rw [hcomm]
      have hid : (Scheme.ΓSpecIso (.of A_O)).hom.hom
          ((Scheme.ΓSpecIso (.of A_O)).inv (algebraMap O A_O c)) = algebraMap O A_O c :=
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of A_O)).inv_hom_id (algebraMap O A_O c)
      exact (congrArg (· • (tilde.isoTop (R := CommRingCat.of A_O) M_O).inv.hom
          (((sectionsFunctor ⊤).map iso_top).hom x)) hid).trans
        (IsScalarTower.algebraMap_smul A_O c _) }

/-- `O'`-level boundary evaluation
`Γ(Q.ℒ_even^{⊗ q} ⊗ ℰ_O r, ⊤) →ₗ[L.E.O'] C_pkSpace p (2*r+1) 𝔫 L.E.O'`. -/
def bdryEvalO {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (htrivO : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _)
    (q : ℕ) (r : Fin D.hodge.m) :
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) →ₗ[L.E.O']
      C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 L.E.O' :=
  bdryEvalO_gen Q.sBase Q.ℒ_even (D.hodge.ℰ_O r) D.closedBoundary.iBdry_O
    D.closedBoundary.hiBdry_O D.closedBoundary.σ_O (2 * r.1 + 1 : ℤ)
    (D.cuspMap.φ_O hpos r) htrivO q

/-- Trivialization-change unit in `B.A_bdryˣ` comparing `pullbackTrivializationOfCommSq` and
`B.htrivBdry.some`. -/
def bdryTrivUnit {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (htrivO : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
      InvertibleSheaf.trivial _) :
    (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).A_bdryˣ :=
  let B := D.toQuotientBoundarySheafData.toBaseChangeInput R hpos
  let w := (isPullback_baseChangeBoundary (R' := extRing L.E R) D.closedBoundary).toCommSq
  let e0_pull := pullbackTrivializationOfCommSq w Q.ℒ_even htrivO
  Units.map (Scheme.ΓSpecIso (.of B.A_bdry)).hom.hom.toMonoidHom
    (trivAutUnit (e0_pull.symm ≪≫ B.htrivBdry.some))

end HodgeSectionsPullback

end Lib.HilbertModularForms.Silliman.ConstTerm
