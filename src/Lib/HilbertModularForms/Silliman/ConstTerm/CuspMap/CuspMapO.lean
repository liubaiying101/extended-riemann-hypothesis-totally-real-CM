module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AutCTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspFactorBuilder
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspSkyscraperProd
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.MultiCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMapBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.OLevelBoundary
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# `O_unr`-Level Equivariant Cusp Restriction Maps `S7CuspMapOInput`

Constructs `S7CuspMapOInput CB H` from Tate-curve constant-term evaluations across all
`p`-unramified cusps `c : CuspPUnramFin p 𝔫`:
1. `S7TateConstTermEvalData CB H`: minimal per-orbit affine Tate constant-term evaluation datum
   (induced by `FormalRingQ0Lat.constCoeffHom` on `FormalRingQ0Lat` cusp charts, with a direct
   constructor `ofFormalQExp` from `FormalRingQ0Lat` `q`-expansions).
2. `S7TateConstTermEvalData.unitScale` & `.tateNormalized`: absorbs any `G_dia`-invariant cusp
   unit `u₀ : CuspPUnramFin p 𝔫 → L.E.O'ˣ` — in particular `TateConstTermNorm.tateU₀ pkg m L.E.O'`
   so the resulting constant-term map matches `constTermMap` under complex embeddings via
   `TateConstTermNorm.htate_norm`.
3. `S7TateConstTermEvalData.toS7CuspMapOInput`: assembles `φ_O` and proves `SheafEquivariant`
   for `NarrowRayClassGroup 𝔫` unconditionally via `isLimit_cuspSkyscraperFan` and
   `homToCuspFactor_of_affineEval`.
4. `mkOLevelBoundaryData_ofTateEval`: plugs directly into `S7OLevelBoundaryData P L Q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section CuspDiaHelpers

variable {F : Type} [Field F] [NumberField F]

theorem cuspDiaAct_mk (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰} (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    (c : CuspPUnramFin p 𝔫) :
    (⟦cuspDiaAct p 𝔞 c⟧ : Quotient (cuspDiaSetoid p 𝔫)) = ⟦c⟧ :=
  Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
    ⟨𝔞, c.1.out, (Quotient.out_eq c.1).symm, rfl⟩))

end CuspDiaHelpers

section TateConstTermEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Per-orbit affine Tate constant-term evaluation datum on `H.ℰ_O r` at all `p`-unramified
cusps `c : CuspPUnramFin p 𝔫`, conditioned on `hpos : HPosProp F p 𝔫`. -/
structure S7TateConstTermEvalData {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of L.E.O') ⟶ quotient L.σY')}
    (CB : S7ClosedBoundaryO L.E.O' Q.sBase p 𝔫 sec) (H : S7HodgeSheafOData L Q)
    (hpos : HPosProp F p 𝔫) : Type 2 where
  hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
    sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = sec ⟨mkAdelicCusp 𝔫 g, hg⟩
  V : Quotient (cuspDiaSetoid p 𝔫) → (quotient L.σY').Opens
  hV : ∀ q, IsAffineOpen (V q)
  hsecV : ∀ c : CuspPUnramFin p 𝔫, Set.range (sec c).base ⊆ (V ⟦c⟧ : Set (quotient L.σY'))
  ev : ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫),
    letI : Module Γ(quotient L.σY', V ⟦c⟧) L.E.O' :=
      Module.compHom L.E.O' (sectionAffineRingHom (sec c) (hV ⟦c⟧) (hsecV c))
    Γ(H.ℰ_O r, V ⟦c⟧) →ₗ[Γ(quotient L.σY', V ⟦c⟧)] L.E.O'
  hev_dia : ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
    (s : Γ(H.ℰ_O r, V ⟦c⟧)),
    ev r c (((H.ρℰ_O r (rayClassMk (narrowRayModulus 𝔫) 𝔞)).asHom.app (V ⟦c⟧)) s) =
      cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c *
        ev r (cuspDiaAct p 𝔞 c)
          ((H.ℰ_O r).presheaf.map (eqToHom (congrArg V (cuspDiaAct_mk p 𝔞 c))).op s)

namespace S7TateConstTermEvalData

variable {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
  {sec : CuspPUnramFin p 𝔫 → (Spec (.of L.E.O') ⟶ quotient L.σY')}
  {CB : S7ClosedBoundaryO L.E.O' Q.sBase p 𝔫 sec} {H : S7HodgeSheafOData L Q}

/-- Construct `S7TateConstTermEvalData` directly from Tate `q`-expansion maps
`qExp r c : Γ(H.ℰ_O r, V ⟦c⟧) →+ FormalRingQ0Lat ... L.E.O'` via `FormalRingQ0Lat.constCoeffHom`. -/
def ofFormalQExp {hpos : HPosProp F p 𝔫}
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = sec ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (V : Quotient (cuspDiaSetoid p 𝔫) → (quotient L.σY').Opens)
    (hV : ∀ q, IsAffineOpen (V q))
    (hsecV : ∀ c : CuspPUnramFin p 𝔫, Set.range (sec c).base ⊆ (V ⟦c⟧ : Set (quotient L.σY')))
    (Lat : CuspPUnramFin p 𝔫 → Submodule ℤ F)
    (M_hi : CuspPUnramFin p 𝔫 → (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hLat : ∀ c, Lat c ≤ ((M_hi c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (U : CuspPUnramFin p 𝔫 → Subgroup (𝓞 F)ˣ)
    (hU : ∀ c, U c ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ c, ∀ u ∈ U c, ∀ ν ∈ Lat c, ((u : (𝓞 F)ˣ) : F) * ν ∈ Lat c)
    (qExp : ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫),
      Γ(H.ℰ_O r, V ⟦c⟧) →+ FormalRingQ0Lat (Lat c) (M_hi c) (hLat c) (U c) (hU c) (hUL c) L.E.O')
    (hqExp_smul : ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫)
      (a : Γ(quotient L.σY', V ⟦c⟧)) (s : Γ(H.ℰ_O r, V ⟦c⟧)),
      FormalRingQ0Lat.constCoeffHom L.E.O' (qExp r c (a • s)) =
        sectionAffineRingHom (sec c) (hV ⟦c⟧) (hsecV c) a *
          FormalRingQ0Lat.constCoeffHom L.E.O' (qExp r c s))
    (hqExp_dia : ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
      (s : Γ(H.ℰ_O r, V ⟦c⟧)),
      FormalRingQ0Lat.constCoeffHom L.E.O'
          (qExp r c (((H.ρℰ_O r (rayClassMk (narrowRayModulus 𝔫) 𝔞)).asHom.app (V ⟦c⟧)) s)) =
        cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c *
          FormalRingQ0Lat.constCoeffHom L.E.O' (qExp r (cuspDiaAct p 𝔞 c)
            ((H.ℰ_O r).presheaf.map (eqToHom (congrArg V (cuspDiaAct_mk p 𝔞 c))).op s))) :
    S7TateConstTermEvalData CB H hpos where
  hsec_dia := hsec_dia
  V := V
  hV := hV
  hsecV := hsecV
  ev r c :=
    letI : Module Γ(quotient L.σY', V ⟦c⟧) L.E.O' :=
      Module.compHom L.E.O' (sectionAffineRingHom (sec c) (hV ⟦c⟧) (hsecV c))
    { toFun := fun s ↦ FormalRingQ0Lat.constCoeffHom L.E.O' (qExp r c s)
      map_add' := fun s₁ s₂ ↦ by rw [AddMonoidHom.map_add, RingHom.map_add]
      map_smul' := fun a s ↦ hqExp_smul r c a s }
  hev_dia := hqExp_dia

/-- Scale `S7TateConstTermEvalData` by any `G_dia`-invariant cusp unit family `u₀`. -/
def unitScale {hpos : HPosProp F p 𝔫} (E : S7TateConstTermEvalData CB H hpos)
    (u₀ : Fin H.m → CuspPUnramFin p 𝔫 → L.E.O'ˣ)
    (hu₀_dia : ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫),
      u₀ r (cuspDiaAct p 𝔞 c) = u₀ r c) :
    S7TateConstTermEvalData CB H hpos where
  hsec_dia := E.hsec_dia
  V := E.V
  hV := E.hV
  hsecV := E.hsecV
  ev r c :=
    letI : Module Γ(quotient L.σY', E.V ⟦c⟧) L.E.O' :=
      Module.compHom L.E.O' (sectionAffineRingHom (sec c) (E.hV ⟦c⟧) (E.hsecV c))
    { toFun := fun s ↦ (u₀ r c : L.E.O') * E.ev r c s
      map_add' := fun s₁ s₂ ↦ by rw [map_add, mul_add]
      map_smul' := fun a s ↦ by
        change (u₀ r c : L.E.O') * E.ev r c (a • s) =
          sectionAffineRingHom (sec c) (E.hV ⟦c⟧) (E.hsecV c) a * ((u₀ r c : L.E.O') * E.ev r c s)
        rw [(E.ev r c).map_smul]
        change (u₀ r c : L.E.O') * (sectionAffineRingHom (sec c) (E.hV ⟦c⟧) (E.hsecV c) a * E.ev r c s) = _
        ring }
  hev_dia r 𝔞 c s := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [E.hev_dia r 𝔞 c s, hu₀_dia r 𝔞 c]
    ring

/-- Normalization by `TateConstTermNorm.tateU₀ pkg m L.E.O'` (using `tateU₀_dia`). -/
def tateNormalized {hpos : HPosProp F p 𝔫} (E : S7TateConstTermEvalData CB H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m_step : ℕ) (exp : Fin H.m → ℕ) :
    S7TateConstTermEvalData CB H hpos :=
  E.unitScale (fun r c ↦ tateU₀ pkg m_step L.E.O' c ^ exp r) fun r 𝔞 c ↦ by
    have hrel : (cuspDiaSetoid p 𝔫).r (cuspDiaAct p 𝔞 c) c :=
      Quotient.exact (cuspDiaAct_mk p 𝔞 c)
    change (tateU₀Quot pkg m_step L.E.O' ⟦cuspDiaAct p 𝔞 c⟧) ^ exp r =
      (tateU₀Quot pkg m_step L.E.O' ⟦c⟧) ^ exp r
    rw [Quotient.sound hrel]

/-- Normalization by `tateBOnlyBaseU₀ pkg (2 * r.1 + 1) L.E.O' c` (`N(J)^{-(2r+1)} ∈ ℤ_[p]ˣ`,
valid for all `p` including `p = 2`). -/
def tateBOnlyNormalized {hpos : HPosProp F p 𝔫} (E : S7TateConstTermEvalData CB H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) :
    S7TateConstTermEvalData CB H hpos :=
  E.unitScale (fun r c ↦ tateBOnlyBaseU₀ pkg (2 * r.1 + 1) L.E.O' c) fun r 𝔞 c ↦ by
    have hrel : (cuspDiaSetoid p 𝔫).r (cuspDiaAct p 𝔞 c) c :=
      Quotient.exact (cuspDiaAct_mk p 𝔞 c)
    change tateBOnlyWeightU₀Quot pkg (2 * r.1 + 1) L.E.O' ⟦cuspDiaAct p 𝔞 c⟧ =
      tateBOnlyWeightU₀Quot pkg (2 * r.1 + 1) L.E.O' ⟦c⟧
    rw [Quotient.sound hrel]

/-- Per-cusp factor morphism `H.ℰ_O r ⟶ cuspFactorSheaf sec c`. -/
def factorHom {hpos : HPosProp F p 𝔫} (E : S7TateConstTermEvalData CB H hpos) (r : Fin H.m)
    (c : CuspPUnramFin p 𝔫) :
    H.ℰ_O r ⟶ cuspFactorSheaf sec c :=
  homToCuspFactor_of_affineEval (sec c) (E.hV ⟦c⟧) (E.hsecV c) (H.ℰ_O r) (E.ev r c)

private lemma factorHom_diamond {hpos : HPosProp F p 𝔫} (E : S7TateConstTermEvalData CB H hpos)
    (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    (H.ρℰ_O r (rayClassMk (narrowRayModulus 𝔫) 𝔞)).asHom ≫ E.factorHom r c =
      E.factorHom r (cuspDiaAct p 𝔞 c) ≫
        cuspFactorSmul sec (cuspDiaAct p 𝔞 c) (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c) ≫
        (pushforwardCongr (sec_cuspDiaAct E.hsec_dia 𝔞 c)).hom.app
          (tilde (R := .of L.E.O') (ModuleCat.of L.E.O' L.E.O')) := by
  have hq : (⟦cuspDiaAct p 𝔞 c⟧ : Quotient (cuspDiaSetoid p 𝔫)) = ⟦c⟧ := cuspDiaAct_mk p 𝔞 c
  have hsec_eq : sec (cuspDiaAct p 𝔞 c) = sec c := sec_cuspDiaAct E.hsec_dia 𝔞 c
  let c' := cuspDiaAct p 𝔞 c
  let ε : L.E.O' := cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c
  dsimp only [factorHom, cuspFactorSmul]
  rw [homToCuspFactor_of_affineEval_comp, ← Category.assoc, homToCuspFactor_of_affineEval_smul]
  have hcongr : ∀ {V₁ V₂ : (quotient L.σY').Opens} (hV_eq : V₁ = V₂)
      (hV₁ : IsAffineOpen V₁) (hV₂ : IsAffineOpen V₂)
      {sec₁ sec₂ : Spec (.of L.E.O') ⟶ quotient L.σY'} (hsec_eq' : sec₁ = sec₂)
      (hsecV₁ : Set.range sec₁.base ⊆ (V₁ : Set (quotient L.σY')))
      (hsecV₂ : Set.range sec₂.base ⊆ (V₂ : Set (quotient L.σY')))
      (ev₁ :
        letI : Module Γ(quotient L.σY', V₁) L.E.O' :=
          Module.compHom L.E.O' (sectionAffineRingHom sec₁ hV₁ hsecV₁)
        Γ(H.ℰ_O r, V₁) →ₗ[Γ(quotient L.σY', V₁)] L.E.O')
      (ev₂ :
        letI : Module Γ(quotient L.σY', V₂) L.E.O' :=
          Module.compHom L.E.O' (sectionAffineRingHom sec₂ hV₂ hsecV₂)
        Γ(H.ℰ_O r, V₂) →ₗ[Γ(quotient L.σY', V₂)] L.E.O'),
      (∀ s : Γ(H.ℰ_O r, V₂), ev₂ s = ev₁ ((H.ℰ_O r).presheaf.map (eqToHom hV_eq).op s)) →
      homToCuspFactor_of_affineEval sec₂ hV₂ hsecV₂ (H.ℰ_O r) ev₂ =
        homToCuspFactor_of_affineEval sec₁ hV₁ hsecV₁ (H.ℰ_O r) ev₁ ≫
          (pushforwardCongr hsec_eq').hom.app (tilde (R := .of L.E.O') (ModuleCat.of L.E.O' L.E.O')) := by
    intro V₁ V₂ hV_eq hV₁ hV₂ sec₁ sec₂ hsec_eq' hsecV₁ hsecV₂ ev₁ ev₂ hev
    subst hV_eq; subst hsec_eq'
    have hpc : (pushforwardCongr (rfl : sec₁ = sec₁)).hom.app
        (tilde (R := .of L.E.O') (ModuleCat.of L.E.O' L.E.O')) = 𝟙 _ := by
      apply Scheme.Modules.hom_ext; intro U
      simp only [Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.Hom.id_app]
      exact (tilde (R := .of L.E.O') (ModuleCat.of L.E.O' L.E.O')).presheaf.map_id _
    rw [hpc, Category.comp_id]
    let _ : Module Γ(quotient L.σY', V₁) L.E.O' :=
      Module.compHom L.E.O' (sectionAffineRingHom sec₁ hV₁ hsecV₁)
    have hev_eq : ev₂ = ev₁ := LinearMap.ext fun s ↦ by
      rw [hev s]
      have hid : (H.ℰ_O r).presheaf.map (eqToHom (rfl : V₁ = V₁)).op s = s :=
        ConcreteCategory.congr_hom ((H.ℰ_O r).presheaf.map_id (.op V₁)) s
      rw [hid]
    rw [hev_eq]
  exact hcongr (congrArg E.V hq) (E.hV ⟦c'⟧) (E.hV ⟦c⟧) hsec_eq (E.hsecV c') (E.hsecV c) _ _
    fun s ↦ E.hev_dia r 𝔞 c s

/-- **Gap 3 Main Constructor:** assembles `S7CuspMapOInput CB H` (both `φ_O` AND
`NarrowRayClassGroup 𝔫`-equivariance `hφ_O`) from `∀ hpos, S7TateConstTermEvalData CB H hpos`. -/
def toS7CuspMapOInput (P : PolarizationData F)
    (E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData CB H hpos) :
    S7CuspMapOInput CB H where
  φ_O hpos r :=
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
    have hk : ¬ Even (2 * (r.1 : ℤ) + 1) := Int.not_even_iff_odd.mpr ⟨r.1, rfl⟩
    (isLimit_cuspSkyscraperFan P hk CB hpos).lift (Fan.mk (H.ℰ_O r) ((E hpos).factorHom r))
  hφ_O hpos r := by
    let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
    have hk : ¬ Even (2 * (r.1 : ℤ) + 1) := Int.not_even_iff_odd.mpr ⟨r.1, rfl⟩
    let hlim := isLimit_cuspSkyscraperFan P hk CB hpos
    let φ_r : H.ℰ_O r ⟶
        cuspSkyscraperSheaf CB.iBdry_O (C_pkSpace p (2 * r.1 + 1 : ℤ) 𝔫 L.E.O') :=
      hlim.lift (Fan.mk (H.ℰ_O r) ((E hpos).factorHom r))
    have hfac (c : CuspPUnramFin p 𝔫) :
        φ_r ≫ cuspSkyscraperProj (2 * r.1 + 1 : ℤ) CB c = (E hpos).factorHom r c := by
      simpa only [φ_r, cuspSkyscraperFan, Fan.mk, Fan.proj, Discrete.natTrans_app] using
        hlim.fac (Fan.mk (H.ℰ_O r) ((E hpos).factorHom r)) ⟨c⟩
    intro g
    obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
    refine hlim.hom_ext fun ⟨c⟩ ↦ ?_
    change ((H.ρℰ_O r (rayClassMk (narrowRayModulus 𝔫) 𝔞)).asHom ≫ φ_r) ≫
        cuspSkyscraperProj (2 * r.1 + 1 : ℤ) CB c =
      (φ_r ≫
        (cuspSkyscraperAction CB.iBdry_O
          (cuspBdryDiamondAction (2 * r.1 + 1 : ℤ) CB.σ_O CB.hσ_O_dia)
          (rayClassMk (narrowRayModulus 𝔫) 𝔞)).asHom) ≫
        cuspSkyscraperProj (2 * r.1 + 1 : ℤ) CB c
    rw [Category.assoc, Category.assoc, hfac c,
      cuspSkyscraperProj_diamond (2 * r.1 + 1 : ℤ) CB (E hpos).hsec_dia 𝔞 c,
      ← Category.assoc, ← Category.assoc, hfac (cuspDiaAct p 𝔞 c), Category.assoc]
    exact (E hpos).factorHom_diamond r 𝔞 c

theorem toS7CuspMapOInput_comp_proj (P : PolarizationData F)
    (E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData CB H hpos)
    (hpos : HPosProp F p 𝔫) (r : Fin H.m) (c : CuspPUnramFin p 𝔫) :
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
    (toS7CuspMapOInput P E).φ_O hpos r ≫ cuspSkyscraperProj (2 * r.1 + 1 : ℤ) CB c =
      (E hpos).factorHom r c := by
  let _ := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
  have hk : ¬ Even (2 * (r.1 : ℤ) + 1) := Int.not_even_iff_odd.mpr ⟨r.1, rfl⟩
  simpa only [toS7CuspMapOInput, cuspSkyscraperFan, Fan.mk, Fan.proj, Discrete.natTrans_app] using
    (isLimit_cuspSkyscraperFan P hk CB hpos).fac (Fan.mk (H.ℰ_O r) ((E hpos).factorHom r)) ⟨c⟩

end S7TateConstTermEvalData

/-- Direct `S7OLevelBoundaryData` assembly from Gap 2's `S7OrbitCuspChartData` +
`S7HodgeSheafOData` + Gap 3's `S7TateConstTermEvalData`. -/
def mkOLevelBoundaryData_ofTateEval {p : ℕ} [Fact p.Prime] (P : PolarizationData F)
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    (OC : S7OrbitCuspChartData P L Q) (H : S7HodgeSheafOData L Q)
    (E : ∀ hpos : HPosProp F p 𝔫, S7TateConstTermEvalData
      (s7ClosedBoundaryOfSections P Q OC.toMultiCuspTateModel.sec
        OC.toMultiCuspTateModel.hsec_over OC.hsec_dia) H hpos) :
    S7OLevelBoundaryData P L Q where
  sec := OC.toMultiCuspTateModel.sec
  hsec_over := OC.toMultiCuspTateModel.hsec_over
  hsec_dia := OC.hsec_dia
  hodge := H
  cuspMap := S7TateConstTermEvalData.toS7CuspMapOInput P E

end TateConstTermEval

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
