module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.AugIdealTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.ChartTransferHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.ModPCuspSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.TateConstTermNorm
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.CodimTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormScheme
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.QuotientAdapter
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.TypeStar

/-!
# Multi-Cusp Tate Charts, `MultiCuspTateModel`, and Mod-`p` / Char-`0` Separation

1. `S7OrbitCuspChartData`: constructs `FormalCuspChartData` across all `c : CuspPUnramFin p 𝔫`
   from per-`G_dia`-orbit charts via `FormalCuspChartData.ofAut`, yielding a full
   `MultiCuspTateModel P p 𝔫 Lcov.E.O'` with automatic `hsec_dia` and `PrimeToPCuspPackage`
   `p`-unit normalization (`tateU₀`, `tateUNorm`, `htate_norm`).
2. `S7OrbitCuspChartData.ofNormComponentCharts`: direct construction from `NormScheme`
   (`formalCuspChartData_Y_norm` and `FormalCuspChartData.ofOpenImmersion`).
3. Mod-`𝔭` and generic-fiber cusp separation (`multiCusp_closedPoint_ne`,
   `multiCusp_closedPoint_eq_iff`, `multiCusp_genericPoint_eq_iff`,
   `multiCusp_mem_range_sec_iff`, `multiCusp_uniqueOrbitFiber`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsLocalRing Limits NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap

section OrbitMultiCuspModel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Per-`G_dia`-orbit formal cusp charts on `Lcov.Y'` together with the `Lcov.G` transport elements
sending each orbit chart to all `c : CuspPUnramFin p 𝔫` in that orbit. -/
structure S7OrbitCuspChartData (P : PolarizationData F) {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} (Lcov : S7LevelCoverInput p F 𝔫) (Q : S7QuotientProjModel Lcov)
    [IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O'] : Type 2 where
  hπ_over : projection Lcov.σY' Q.hσ ≫ Q.sBase = Lcov.sY'
  orbitChart : Quotient (cuspDiaSetoid p 𝔫) → FormalCuspChartData (F := F) Lcov.E.O' Lcov.sY'
  cuspStepG : CuspPUnramFin p 𝔫 → Lcov.G

namespace S7OrbitCuspChartData

variable {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {Lcov : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel Lcov}
  [IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O']

/-- `FormalCuspChartData` at EVERY `p`-unramified cusp `c : CuspPUnramFin p 𝔫`, transported from
its `G_dia`-orbit chart by `Lcov.σY' (cuspStepG c)`. -/
def chart (D : S7OrbitCuspChartData P Lcov Q) (c : CuspPUnramFin p 𝔫) :
    FormalCuspChartData (F := F) Lcov.E.O' Lcov.sY' :=
  chartOfAut (D.orbitChart ⟦c⟧) (Lcov.σY' (D.cuspStepG c)) (Lcov.hσY'_over (D.cuspStepG c))

theorem chart_section (D : S7OrbitCuspChartData P Lcov Q) (c : CuspPUnramFin p 𝔫) :
    (D.chart c).section_ =
      (D.orbitChart ⟦c⟧).section_ ≫ (Lcov.σY' (D.cuspStepG c)).asIso.hom :=
  chartOfAut_section (D.orbitChart ⟦c⟧) (Lcov.σY' (D.cuspStepG c)) (Lcov.hσY'_over (D.cuspStepG c))

theorem chart_section_comp_projection (D : S7OrbitCuspChartData P Lcov Q)
    (c : CuspPUnramFin p 𝔫) :
    (D.chart c).section_ ≫ projection Lcov.σY' Q.hσ =
      (D.orbitChart ⟦c⟧).section_ ≫ projection Lcov.σY' Q.hσ := by
  rw [D.chart_section, Category.assoc, asIso_hom_projection Q.hσ (D.cuspStepG c)]

/-- Automatic `G_dia`-invariance of the quotient cusp sections `sec c` across ALL
`c : CuspPUnramFin p 𝔫`. -/
theorem hsec_dia (D : S7OrbitCuspChartData P Lcov Q)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫) :
    (D.chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫
        projection Lcov.σY' Q.hσ =
      (D.chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫ projection Lcov.σY' Q.hσ := by
  rw [D.chart_section_comp_projection, D.chart_section_comp_projection]
  have hrel : (cuspDiaSetoid p 𝔫).r ⟨mkAdelicCusp 𝔫 g, hg⟩
      ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ :=
    Relation.EqvGen.rel _ _ ⟨𝔞, g, rfl, rfl⟩
  rw [Quotient.sound hrel]

/-- Full `MultiCuspTateModel P p 𝔫 Lcov.E.O'` across ALL `p`-unramified cusps. -/
def toMultiCuspTateModel (D : S7OrbitCuspChartData P Lcov Q) :
    MultiCuspTateModel P p 𝔫 Lcov.E.O' :=
  MultiCuspTateModel.ofLevelCover Q D.hπ_over D.chart D.hsec_dia

/-- Prime-to-`p` polarization + per-orbit `p`-unit normalized cusp representatives via
`PrimeToPCuspRep.exists_pUnitNormalized_cuspRep`. -/
def primeToPPkg (_D : S7OrbitCuspChartData P Lcov Q) : PrimeToPCuspPackage F p 𝔫 :=
  mkPrimeToPCuspPackage p 𝔫

/-- Orbit-invariant `p`-adic cusp unit `u₀ : CuspPUnramFin p 𝔫 → Lcov.E.O'ˣ`. -/
def tateUnit (D : S7OrbitCuspChartData P Lcov Q) (m : ℕ) : CuspPUnramFin p 𝔫 → Lcov.E.O'ˣ :=
  tateU₀ D.primeToPPkg m Lcov.E.O'

/-- `GL₂(𝔸ᶠ)` lift `uNorm` of `tateUnit` into any `Lcov.E.O'`-algebra `R'`. -/
def tateUnitNorm (D : S7OrbitCuspChartData P Lcov Q) (m : ℕ)
    (R' : Type*) [CommRing R'] [Algebra Lcov.E.O' R'] : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ :=
  tateUNorm D.primeToPPkg m Lcov.E.O' R'

def chartOfOpenImmersionUnr {p : ℕ} [Fact p.Prime] {E₁ E₂ : UnramifiedPadicExt p}
    (hE : E₁ = E₂) [IsAdicComplete (maximalIdeal E₁.O') E₁.O']
    [IsAdicComplete (maximalIdeal E₂.O') E₂.O']
    {Y₁ Y₂ : Scheme.{0}} {toBase₁ : Y₁ ⟶ Spec (.of E₁.O')} {toBase₂ : Y₂ ⟶ Spec (.of E₂.O')}
    (D : FormalCuspChartData (F := F) E₁.O' toBase₁) (ι : Y₁ ⟶ Y₂) [IsOpenImmersion ι]
    (hι_over : ι ≫ toBase₂ =
      toBase₁ ≫ eqToHom (congrArg (fun E : UnramifiedPadicExt p ↦ Spec (.of E.O')) hE)) :
    FormalCuspChartData (F := F) E₂.O' toBase₂ := by
  subst hE
  have h1 : ι ≫ toBase₂ = toBase₁ := by simpa using hι_over
  convert chartOfOpenImmersion D ι h1

/-- Direct `NormScheme` plug-in constructor: builds `S7OrbitCuspChartData` from normalized
component charts `formalCuspChartData_Y_norm` embedded via open immersions `ι_q` into `Lcov.Y'`. -/
def ofNormComponentCharts {m_aux : ℕ} [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (Lcov : S7LevelCoverInput p F 𝔫) (hE : U.E = Lcov.E)
    (Q : S7QuotientProjModel Lcov)
    (hπ_over : projection Lcov.σY' Q.hσ ≫ Q.sBase = Lcov.sY')
    (cl : Quotient (cuspDiaSetoid p 𝔫) → NarrowClassGroup F)
    (L_fld : Quotient (cuspDiaSetoid p 𝔫) → Type)
    [∀ q, Field (L_fld q)] [∀ q, Algebra (K_tame_unr U (cl q)) (L_fld q)]
    [∀ q, FiniteDimensional (K_tame_unr U (cl q)) (L_fld q)]
    (ι_comp : ∀ q, Y_norm U (cl q) (L_fld q) ⟶ Lcov.Y')
    [∀ q, IsOpenImmersion (ι_comp q)]
    (hι_over : ∀ q,
      ι_comp q ≫ Lcov.sY' =
        sY_norm U (cl q) (L_fld q) ≫
          eqToHom (congrArg (fun E : UnramifiedPadicExt p ↦ Spec (.of E.O')) hE))
    (D_norm : ∀ q,
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (sY_norm U (cl q) (L_fld q)))
    (cuspStepG : CuspPUnramFin p 𝔫 → Lcov.G) :
    letI : IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O' := hE ▸ U.S.isAdicComplete_oUnr
    S7OrbitCuspChartData P Lcov Q :=
  letI : IsAdicComplete (maximalIdeal U.E.O') U.E.O' := U.S.isAdicComplete_oUnr
  letI : IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O' := hE ▸ U.S.isAdicComplete_oUnr
  { hπ_over := hπ_over
    orbitChart := fun q ↦ chartOfOpenImmersionUnr hE (D_norm q) (ι_comp q) (hι_over q)
    cuspStepG := cuspStepG }

end S7OrbitCuspChartData

end OrbitMultiCuspModel

section CuspSeparation

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Mod-`𝔭` Cusp Separation on `Y_base = quotient Lcov.σY'`:**
combines `ModPCuspSep.quotient_closedPoint_ne_of_sections_orbit_disjoint` with
`augIdeal_le_prime_ofOpenImmersion` so only orbit-level `haug` and orbit-disjointness are needed. -/
theorem multiCusp_closedPoint_ne {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {Lcov : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel Lcov}
    [IsAdicComplete (maximalIdeal Lcov.E.O') Lcov.E.O']
    (D : S7OrbitCuspChartData P Lcov Q)
    (hnorm : IsNormalScheme Lcov.Y')
    (hgring : ∀ y : Lcov.Y', IsGRing (Lcov.Y'.presheaf.stalk y))
    (haug_orb : ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)) (g : Lcov.G)
      (hpt : ((D.orbitChart q₁).section_ ≫ (Lcov.σY' g).asIso.hom) (closedPoint Lcov.E.O') =
        (D.orbitChart q₂).c) (Q_id : Ideal (D.orbitChart q₂).T), Q_id.IsPrime →
      Q_id.comap (formalRingQ0LatAdicLiftHom (D.orbitChart q₂).ψ) =
        RingHom.ker (sectionCompletedEvalHom (D.orbitChart q₂)
          ((D.orbitChart q₁).section_ ≫ (Lcov.σY' g).asIso.hom) hpt) →
      FormalRingQ0Lat.augIdeal Lcov.E.O' ≤ Q_id)
    (hdisj_orb : ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)), q₁ ≠ q₂ →
      ∀ g : Lcov.G, (D.orbitChart q₁).section_ ≫ (Lcov.σY' g).asIso.hom ≠
        (D.orbitChart q₂).section_)
    {c₁ c₂ : CuspPUnramFin p 𝔫} (hne : ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂) :
    D.toMultiCuspTateModel.sec c₁ (closedPoint Lcov.E.O') ≠
      D.toMultiCuspTateModel.sec c₂ (closedPoint Lcov.E.O') := by
  have hq_ne : (⟦c₁⟧ : Quotient (cuspDiaSetoid p 𝔫)) ≠ ⟦c₂⟧ := fun h ↦ hne (Quotient.exact h)
  have _ : IsDomain (D.toMultiCuspTateModel.Y.presheaf.stalk (D.toMultiCuspTateModel.chart c₂).c) :=
    (isNormalScheme_iff_forall_stalk.mp hnorm (D.chart c₂).c).1
  have _ : IsIntegrallyClosed
      (D.toMultiCuspTateModel.Y.presheaf.stalk (D.toMultiCuspTateModel.chart c₂).c) :=
    (isNormalScheme_iff_forall_stalk.mp hnorm (D.chart c₂).c).2
  have _ : IsGRing (D.toMultiCuspTateModel.Y.presheaf.stalk (D.toMultiCuspTateModel.chart c₂).c) :=
    hgring (D.chart c₂).c
  have hmul_hom (a b : Lcov.G) :
      (Lcov.σY' a).asIso.hom ≫ (Lcov.σY' b).asIso.hom = (Lcov.σY' (b * a)).asIso.hom := by
    rw [map_mul, Aut.mul_asIso]; rfl
  refine quotient_closedPoint_ne_of_sections_orbit_disjoint D.toMultiCuspTateModel Lcov.σY'
    Lcov.hσY'_over Q.hσ (Iso.refl _) (Category.comp_id _) c₁ c₂ ?_ ?_
  · intro g hpt Q_id hQp hQ
    let g' : Lcov.G := (D.cuspStepG c₂)⁻¹ * g * D.cuspStepG c₁
    have hmul_sec : ((D.orbitChart ⟦c₁⟧).section_ ≫ (Lcov.σY' g').asIso.hom) ≫
        (Lcov.σY' (D.cuspStepG c₂)).asIso.hom =
        (D.chart c₁).section_ ≫ (Lcov.σY' g).asIso.hom := by
      rw [D.chart_section, Category.assoc, Category.assoc, hmul_hom, hmul_hom]
      congr 2; dsimp only [g']; group
    exact @augIdeal_le_prime_ofOpenImmersion F _ _ _ Lcov.E.O' _ _ _ _ _ _ _ _
      (D.orbitChart ⟦c₂⟧) (Lcov.σY' (D.cuspStepG c₂)).asIso.hom _ (Lcov.hσY'_over (D.cuspStepG c₂))
      ((D.chart c₁).section_ ≫ (Lcov.σY' g).asIso.hom) hpt
      ((D.orbitChart ⟦c₁⟧).section_ ≫ (Lcov.σY' g').asIso.hom) hmul_sec
      (fun hpt₁ Q' hQ'p hQ' ↦ haug_orb ⟦c₁⟧ ⟦c₂⟧ g' hpt₁ Q' hQ'p hQ') Q_id hQp hQ
  · intro g heq
    change (D.chart c₁).section_ ≫ (Lcov.σY' g).asIso.hom = (D.chart c₂).section_ at heq
    let g' : Lcov.G := (D.cuspStepG c₂)⁻¹ * g * D.cuspStepG c₁
    apply hdisj_orb ⟦c₁⟧ ⟦c₂⟧ hq_ne g'
    rw [D.chart_section, D.chart_section] at heq
    have hcancel := congrArg (· ≫ (Lcov.σY' (D.cuspStepG c₂)⁻¹).asIso.hom) heq
    have hR : (Lcov.σY' (D.cuspStepG c₂)).asIso.hom ≫ (Lcov.σY' (D.cuspStepG c₂)⁻¹).asIso.hom =
        𝟙 Lcov.Y' := by
      rw [hmul_hom, inv_mul_cancel, map_one, Aut.one_asIso]; rfl
    have hL : (Lcov.σY' (D.cuspStepG c₁)).asIso.hom ≫ (Lcov.σY' g).asIso.hom ≫
        (Lcov.σY' (D.cuspStepG c₂)⁻¹).asIso.hom = (Lcov.σY' g').asIso.hom := by
      rw [hmul_hom, hmul_hom]
    rw [Category.assoc, Category.assoc, hL, Category.assoc, hR, Category.comp_id] at hcancel
    exact hcancel

/-- Closed points of `M.sec` coincide iff the cusps lie in the same `G_dia`-orbit. -/
theorem multiCusp_closedPoint_eq_iff {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (M : MultiCuspTateModel P p 𝔫 O)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      M.sec c₁ (closedPoint O) ≠ M.sec c₂ (closedPoint O))
    (c₁ c₂ : CuspPUnramFin p 𝔫) :
    M.sec c₁ (closedPoint O) = M.sec c₂ (closedPoint O) ↔ (cuspDiaSetoid p 𝔫).r c₁ c₂ :=
  ⟨fun h ↦ by_contra fun hne ↦ hsep c₁ c₂ hne h,
   fun h ↦ congrArg (fun f : Spec (.of O) ⟶ M.Y_base ↦ f (closedPoint O))
     (cuspDiaSetoid_sec_eq M h)⟩

/-- Generic points of `M.sec` coincide iff the cusps lie in the same `G_dia`-orbit (deduced
directly from closed-point separation via `M.closedBoundary.hsec_factor`!). -/
theorem multiCusp_genericPoint_eq_iff {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (M : MultiCuspTateModel P p 𝔫 O)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      M.sec c₁ (closedPoint O) ≠ M.sec c₂ (closedPoint O))
    (c₁ c₂ : CuspPUnramFin p 𝔫) :
    M.sec c₁ (genericPoint (Spec (.of O))) = M.sec c₂ (genericPoint (Spec (.of O))) ↔
      (cuspDiaSetoid p 𝔫).r c₁ c₂ := by
  refine ⟨fun hgen ↦ ?_, fun h ↦ congrArg (fun f : Spec (.of O) ⟶ M.Y_base ↦
    f (genericPoint (Spec (.of O)))) (cuspDiaSetoid_sec_eq M h)⟩
  let CB := M.closedBoundary
  let ev (c : CuspPUnramFin p 𝔫) : CB.A_O →+* O :=
    (Pi.evalRingHom (fun _ : CuspPUnramFin p 𝔫 ↦ O) c).comp CB.σ_O.toRingHom
  have hpt_eq : PrimeSpectrum.comap (ev c₁) (genericPoint (Spec (.of O))) =
      PrimeSpectrum.comap (ev c₂) (genericPoint (Spec (.of O))) := by
    apply CB.iBdry_O.isClosedEmbedding.injective
    have h1 := congrArg (fun f : Spec (.of O) ⟶ M.Y_base ↦ f (genericPoint (Spec (.of O))))
      (CB.hsec_factor c₁)
    have h2 := congrArg (fun f : Spec (.of O) ⟶ M.Y_base ↦ f (genericPoint (Spec (.of O))))
      (CB.hsec_factor c₂)
    exact h1.trans (hgen.trans h2.symm)
  have hev_eq : ev c₁ = ev c₂ := by
    ext a
    have hiff : ∀ b : CB.A_O, ev c₁ b = 0 ↔ ev c₂ b = 0 := fun b ↦ by
      have hm := iff_of_eq (congrArg (fun q : PrimeSpectrum CB.A_O ↦ b ∈ q.asIdeal) hpt_eq)
      change ev c₁ b ∈ (genericPoint (Spec (.of O))).asIdeal ↔
        ev c₂ b ∈ (genericPoint (Spec (.of O))).asIdeal at hm
      rw [genericPoint_eq_bot_of_affine] at hm
      exact hm
    have h0 : ev c₁ (a - algebraMap O CB.A_O (ev c₁ a)) = 0 := by
      rw [map_sub, show ev c₁ (algebraMap O CB.A_O (ev c₁ a)) = ev c₁ a from
        congrFun (CB.σ_O.commutes (ev c₁ a)) c₁, sub_self]
    have h2 := (hiff _).mp h0
    rw [map_sub, show ev c₂ (algebraMap O CB.A_O (ev c₁ a)) = ev c₁ a from
      congrFun (CB.σ_O.commutes (ev c₁ a)) c₂, sub_eq_zero] at h2
    exact h2.symm
  have hsec_eq : M.sec c₁ = M.sec c₂ := by
    rw [← CB.hsec_factor c₁, ← CB.hsec_factor c₂]
    exact congrArg (fun f : CB.A_O →+* O ↦ Spec.map (CommRingCat.ofHom f) ≫ CB.iBdry_O) hev_eq
  exact (multiCusp_closedPoint_eq_iff M hsep c₁ c₂).mp
    (congrArg (fun f : Spec (.of O) ⟶ M.Y_base ↦ f (closedPoint O)) hsec_eq)

/-- Every point of `Spec O` for a DVR `O` is either `closedPoint O` or `genericPoint (Spec O)`. -/
theorem dvr_spec_eq_closed_or_generic {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (q : Spec (.of O)) :
    q = closedPoint O ∨ q = genericPoint (Spec (.of O)) := by
  by_cases hbot : q.asIdeal = ⊥
  · right
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext hbot
  · left
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (q.isPrime.isMaximal hbot))

/-- **Unified Closed & Generic Orbit-Fiber Characterization:** for any `y ∈ Set.range (M.sec c₀).base`
(either closed char `p` or generic char `0`), `y ∈ Set.range (M.sec c).base ↔ (cuspDiaSetoid p 𝔫).r c c₀`. -/
theorem multiCusp_mem_range_sec_iff {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (M : MultiCuspTateModel P p 𝔫 O)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      M.sec c₁ (closedPoint O) ≠ M.sec c₂ (closedPoint O))
    {c₀ : CuspPUnramFin p 𝔫} {y : M.Y_base} (hy : y ∈ Set.range (M.sec c₀).base)
    (c : CuspPUnramFin p 𝔫) :
    y ∈ Set.range (M.sec c).base ↔ (cuspDiaSetoid p 𝔫).r c c₀ := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨q₀, hq₀⟩ := hy
    have hq_eq : q = q₀ := by
      have h := congrArg M.sBase hq₀
      change (M.sec c₀ ≫ M.sBase) q₀ = (M.sec c ≫ M.sBase) q at h
      rw [M.hsec_over c₀, M.hsec_over c] at h
      exact h.symm
    subst hq_eq
    rcases dvr_spec_eq_closed_or_generic q with rfl | rfl
    · exact (multiCusp_closedPoint_eq_iff M hsep c c₀).mp hq₀.symm
    · exact (multiCusp_genericPoint_eq_iff M hsep c c₀).mp hq₀.symm
  · intro hrel
    rwa [cuspDiaSetoid_sec_eq M hrel]

/-- **Unique (`Nat.card = 1`) Cusp-Orbit Fiber** at every closed boundary point. -/
@[instance_reducible]
def multiCusp_uniqueOrbitFiber {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (M : MultiCuspTateModel P p 𝔫 O)
    (hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
      M.sec c₁ (closedPoint O) ≠ M.sec c₂ (closedPoint O))
    (c₀ : CuspPUnramFin p 𝔫) :
    Unique { q : Quotient (cuspDiaSetoid p 𝔫) //
      Quotient.lift (fun c ↦ M.sec c (closedPoint O))
        (fun _ _ h ↦ congrArg (fun f : Spec (.of O) ⟶ M.Y_base ↦ f (closedPoint O))
          (cuspDiaSetoid_sec_eq M h)) q = M.sec c₀ (closedPoint O) } :=
  uniqueCuspOrbitFiberOfSep M hsep c₀

end CuspSeparation

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
