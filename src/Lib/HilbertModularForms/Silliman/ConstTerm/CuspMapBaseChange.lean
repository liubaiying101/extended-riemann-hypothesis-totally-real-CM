module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonFrontier
public import Lib.HilbertModularForms.Silliman.ConstTerm.CpkBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Tactic.HaveI

/-!
# Flat Base Change of `O_unr`-Level Cusp Maps `φ_O` to `S7QuotientBoundarySheafData`

Assembles:
1. `isPullback_baseChangeBoundary`: cartesian square `Spec A_{R'} ⟶ Spec A_O` over `Y_{R'} ⟶ Y_O`.
2. `cuspSkyscraperBaseChangeHom` & `isIso_cuspSkyscraperBaseChangeHom`: `NarrowRayClassGroup 𝔫`-
   equivariant base-change isomorphism `p_O^* (cuspSkyscraperSheaf CB.iBdry_O M_O) ≅
   cuspSkyscraperSheaf iBdry_{R'} M_{R'}` for any flat `O`-algebra `R'`.
3. `S7CuspMapOInput.toQuotientBoundarySheafData`: upgrades `O_unr`-level cusp maps `φ_O` to
   `S7QuotientBoundarySheafData P L Q`.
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

section CommAux

/-- Commutation with two successive intertwiners composes. -/
theorem comm_comp_of_comm {C : Type*} [Category C] {X Y Z : C} {a : X ⟶ X} {b : Y ⟶ Y}
    {c : Z ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z} (h1 : a ≫ f = f ≫ b) (h2 : b ≫ g = g ≫ c) :
    a ≫ f ≫ g = (f ≫ g) ≫ c := by
  rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]

/-- Variant of `comm_comp_of_comm` where the second intertwiner lives under a functor. -/
theorem comm_comp_map_of_comm {C D : Type*} [Category C] [Category D] (G : C ⥤ D) {P : D}
    {X Y : C} {a : P ⟶ P} {β : P ⟶ G.obj X} {x : X ⟶ X} {γ : X ⟶ Y} {y : Y ⟶ Y}
    (h1 : a ≫ β = β ≫ G.map x) (h2 : x ≫ γ = γ ≫ y) :
    a ≫ β ≫ G.map γ = (β ≫ G.map γ) ≫ G.map y :=
  comm_comp_of_comm h1 (by rw [← G.map_comp, h2, G.map_comp])

end CommAux

section SkyscraperBaseChange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Pullback square `Spec A_{R'} ⟶ Spec A_O` over `Y_{R'} ⟶ Y_O`. -/
theorem isPullback_baseChangeBoundary {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R'))))
      (baseChangeBoundaryImmersion (R' := R') CB.iBdry_O CB.hiBdry_O)
      CB.iBdry_O
      (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))) := by
  let gA := Spec.map (CommRingCat.ofHom (algebraMap O CB.A_O))
  let gR := Spec.map (CommRingCat.ofHom (algebraMap O R'))
  let m := pullback.map gA gR s_O gR CB.iBdry_O (𝟙 _) (𝟙 _) (by simp [CB.hiBdry_O, gA]) (by simp)
  have hpb : IsPullback (pullback.fst gA gR) m CB.iBdry_O (pullback.fst s_O gR) := by
    have hcomm : pullback.fst gA gR ≫ CB.iBdry_O = m ≫ pullback.fst s_O gR := by
      dsimp [m]; rw [pullback.lift_fst]
    have houter : IsPullback (pullback.fst gA gR) (m ≫ pullback.snd s_O gR)
        (CB.iBdry_O ≫ s_O) gR := by
      have hm_snd : m ≫ pullback.snd s_O gR = pullback.snd gA gR := by
        dsimp [m]; rw [pullback.lift_snd, Category.comp_id]
      rw [hm_snd, CB.hiBdry_O]
      exact IsPullback.of_hasPullback gA gR
    exact IsPullback.of_bot houter hcomm (IsPullback.of_hasPullback s_O gR)
  have heq : (pullbackSpecIso O CB.A_O R').inv ≫ pullback.fst gA gR =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R'))) :=
    pullbackSpecIso_inv_fst O CB.A_O R'
  exact hpb.of_iso (pullbackSpecIso O CB.A_O R') (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (by rw [← heq, Iso.hom_inv_id_assoc]))
    ((Category.comp_id _).trans (Iso.hom_inv_id_assoc (pullbackSpecIso O CB.A_O R') m).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Canonical `G_dia`-equivariant base-change morphism from
`p_O^* (cuspSkyscraperSheaf CB.iBdry_O M_O)` to `cuspSkyscraperSheaf iBdry_{R'} M_{R'}`. -/
def cuspSkyscraperBaseChangeHom {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) :
    letI := cuspBdryModule k CB.σ_O
    letI := cuspBdryModule k (CB.σ_cusp R')
    (Scheme.Modules.pullback
        (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))).obj
      (cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p k 𝔫 O)) ⟶
      cuspSkyscraperSheaf (baseChangeBoundaryImmersion (R' := R') CB.iBdry_O CB.hiBdry_O)
        (C_pkSpace p k 𝔫 R') :=
  letI := cuspBdryModule k CB.σ_O
  letI := cuspBdryModule k (CB.σ_cusp R')
  let φ_inc : CommRingCat.of CB.A_O ⟶ CommRingCat.of (bdryExtRing O CB.A_O R') :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R'))
  (Scheme.Modules.pushforwardBaseChange (isPullback_baseChangeBoundary (R' := R') CB).toCommSq).app
      (tilde (R := .of CB.A_O) (ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O))) ≫
    (Scheme.Modules.pushforward (baseChangeBoundaryImmersion (R' := R') CB.iBdry_O CB.hiBdry_O)).map
      ((tildeFunctorCompPullbackIso φ_inc).hom.app
          (ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O)) ≫
        tilde.map (baseChangeC_pkHom (R' := R') k CB))

omit [NumberField.IsTotallyReal F] in
theorem cuspSkyscraperBaseChangeHom_equivariant {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) :
    letI := cuspBdryModule k CB.σ_O
    letI := cuspBdryModule k (CB.σ_cusp R')
    SheafEquivariant
      (pullbackAction (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
        (cuspSkyscraperAction CB.iBdry_O (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia)))
      (cuspSkyscraperAction (baseChangeBoundaryImmersion (R' := R') CB.iBdry_O CB.hiBdry_O)
        (cuspBdryDiamondAction k (CB.σ_cusp R') (CB.hσ_cusp_dia R')))
      (cuspSkyscraperBaseChangeHom (R' := R') k CB) := by
  let _ := cuspBdryModule k CB.σ_O
  let _ := cuspBdryModule k (CB.σ_cusp R')
  let φ_inc : CommRingCat.of CB.A_O ⟶ CommRingCat.of (bdryExtRing O CB.A_O R') :=
    CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R'))
  let iR := baseChangeBoundaryImmersion (R' := R') CB.iBdry_O CB.hiBdry_O
  let w := (isPullback_baseChangeBoundary (R' := R') CB).toCommSq
  intro g
  let dO : ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O) ⟶ ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O) :=
    ModuleCat.ofHom (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia g)
  have h2 := comm_comp_map_of_comm (tilde.functor (.of (bdryExtRing O CB.A_O R')))
    ((tildeFunctorCompPullbackIso φ_inc).hom.naturality dO)
    (baseChangeC_pkHom_diamond (R' := R') k CB g)
  exact comm_comp_map_of_comm (Scheme.Modules.pushforward iR)
    ((Scheme.Modules.pushforwardBaseChange w).naturality (tilde.map dO)) h2

/-- For any flat `O`-algebra `R'` and admissible odd weight, `cuspSkyscraperBaseChangeHom` is an
isomorphism of `Y_{R'}`-modules. -/
theorem isIso_cuspSkyscraperBaseChangeHom {p : ℕ} (P : PolarizationData F) {k : ℤ} (hk : ¬ Even k)
    {𝔫 : (Ideal (𝓞 F))⁰} {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    [Module.Flat O R'] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    letI := cuspBdryModule k CB.σ_O
    letI := cuspBdryModule k (CB.σ_cusp R')
    IsIso (cuspSkyscraperBaseChangeHom (R' := R') k CB) := by
  let _ := cuspBdryModule k CB.σ_O
  let _ := cuspBdryModule k (CB.σ_cusp R')
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap O R'))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Flat (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))) := inferInstance
  have hbc : IsIso (baseChangeC_pkHom (R' := R') k CB) := isIso_baseChangeC_pkHom P hk CB hpos
  have hβ : IsIso ((Scheme.Modules.pushforwardBaseChange
      (isPullback_baseChangeBoundary (R' := R') CB).toCommSq).app
      (tilde (R := .of CB.A_O) (ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O)))) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app (isPullback_baseChangeBoundary (R' := R') CB) _
  have htil : IsIso (tilde.map (baseChangeC_pkHom (R' := R') k CB)) :=
    (tilde.functor (.of (bdryExtRing O CB.A_O R'))).map_isIso _
  have hτ : IsIso ((tildeFunctorCompPullbackIso (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R')))).hom.app
      (ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O))) := inferInstance
  have hγ := IsIso.comp_isIso' hτ htil
  exact IsIso.comp_isIso' hβ (Iso.isIso_hom ((Scheme.Modules.pushforward
    (baseChangeBoundaryImmersion (R' := R') CB.iBdry_O CB.hiBdry_O)).mapIso
    (@asIso _ _ _ _ _ hγ)))

end SkyscraperBaseChange

section QuotientBoundaryAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `O_unr`-level `NarrowRayClassGroup 𝔫`-equivariant cusp restriction maps on `Y_base`. -/
structure S7CuspMapOInput {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of L.E.O') ⟶ quotient L.σY')}
    (CB : S7ClosedBoundaryO L.E.O' Q.sBase p 𝔫 sec) (H : S7HodgeSheafOData L Q) : Type 2 where
  φ_O : (∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) →
    ∀ r : Fin H.m,
      letI := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
      H.ℰ_O r ⟶ cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 L.E.O')
  hφ_O : ∀ hpos (r : Fin H.m),
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
    SheafEquivariant (H.ρℰ_O r)
      (cuspSkyscraperAction CB.iBdry_O
        (cuspBdryDiamondAction (2 * r.1 + 1 : ℤ) CB.σ_O CB.hσ_O_dia))
      (φ_O hpos r)

/-- Flat base change of `S7CuspMapOInput` to `S7QuotientBoundarySheafData P L Q`. -/
def S7CuspMapOInput.toQuotientBoundarySheafData {p : ℕ} [Fact p.Prime] (P : PolarizationData F)
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of L.E.O') ⟶ quotient L.σY')}
    {CB : S7ClosedBoundaryO L.E.O' Q.sBase p 𝔫 sec} {H : S7HodgeSheafOData L Q}
    (CM : S7CuspMapOInput CB H) : S7QuotientBoundarySheafData P L Q where
  A_O := CB.A_O
  iBdry_O := CB.iBdry_O
  hiBdry_O := CB.hiBdry_O
  m := H.m
  hm := H.hm
  ℰ := fun R _ _ _ _ _ _ _ r ↦ H.ℰ_R' (extRing L.E R) r
  ρℰ := fun R _ _ _ _ _ _ _ r ↦ H.ρℰ_R' (extRing L.E R) r
  σ_cusp := fun R _ _ _ _ _ _ _ ↦ CB.σ_cusp (extRing L.E R)
  hσ_cusp_dia := fun R _ _ _ _ _ _ _ ↦ CB.hσ_cusp_dia (extRing L.E R)
  φ := fun R _ _ _ _ _ _ hpos r ↦
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) (CB.σ_cusp (extRing L.E R))
    (Scheme.Modules.pullback
        (pullback.fst Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R)))))).map
        (CM.φ_O hpos r) ≫
      cuspSkyscraperBaseChangeHom (R' := extRing L.E R) (2 * r.1 + 1 : ℤ) CB
  hφ := fun R _ _ _ _ _ _ hpos r ↦ by
    let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
    let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) (CB.σ_cusp (extRing L.E R))
    intro g
    exact comm_comp_of_comm
      (sheafEquivariant_pullback_map
        (pullback.fst Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R)))))
        (CM.hφ_O hpos r) g)
      (cuspSkyscraperBaseChangeHom_equivariant (R' := extRing L.E R) (2 * r.1 + 1 : ℤ) CB g)

end QuotientBoundaryAssembly

end Lib.HilbertModularForms.Silliman.ConstTerm
