module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrameInput
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AnalyticFrameEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.BdryTrivTwist
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.LevelBoundaryBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.TateConstTermNorm
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# `S7OLevelAnalyticFrameInput` Construction

Combines the analytic-frame components over any abstract `D : S7OLevelBoundaryData P L Q`:
- `BdryTrivTwist.exists_htrivO_absorbing_cuspUnit` (absorbs any `G_dia`-invariant cusp unit
  `uBdry : CuspPUnramFin p 𝔫 → L.E.O'ˣ` into `htrivO` under mod-`p` cusp separation),
- `HodgeWeightLiftO.liftSectionToHodgePowO` (equivariant weight-`(2(mq+r)+1)` section lift),
- `AnalyticFrameEval.anOOfLift` (holomorphic, `Gamma`-invariant, `diamond`-equivariant evaluation),
- `FormalQExpDKBridge.formalTupleToQExp` & `QExpNorm.twoPiIPow` (`(2πi)^{-kg}` cancellation),
- `TateConstTermNorm.htate_norm_constTermMap` (multi-cusp constant-term normalization).

Main exports:
1. `eq_of_C_pkSpace_of_cuspRep` & `constTermMap_eq_at_tateRep`: cusp-representative reduction for
   `C_pkSpace` and direct specialization of `TateConstTermNorm.htate_norm_constTermMap`.
2. `Design2AnalyticFrameContract D` & `mkS7OLevelAnalyticFrameInput`: constructs a complete
   `S7OLevelAnalyticFrameInput D` satisfying all ten fields.
3. `mkDesign2NormModelContract_of_analyticFrame`: direct constructor into
   `Design2NormModelContract` and `LevelIntegrationDischarge.routeCppConstTermLift_ge2_of_design2Contract`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section CuspSpaceHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Two elements of `C_pkSpace p k₁ 𝔫 ℂ` and `C_pkSpace p k₂ 𝔫 ℂ` with the same weight parity
(`Even k₁ ↔ Even k₂`) are equal on ALL of `GL₂(𝔸ᶠ)` once they agree on one matrix representative
for each cusp `c : CuspPUnramFin p 𝔫`. -/
theorem eq_of_C_pkSpace_of_cuspRep {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {k₁ k₂ : ℤ}
    (heven : Even k₁ ↔ Even k₂)
    {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ}
    (h₁ : φ₁ ∈ C_pkSpace p k₁ 𝔫 ℂ) (h₂ : φ₂ ∈ C_pkSpace p k₂ 𝔫 ℂ)
    (hrep : ∀ c : CuspPUnramFin p 𝔫,
      ∃ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], mkAdelicCusp 𝔫 g = c.1 ∧ φ₁ g = φ₂ g) :
    φ₁ = φ₂ := by
  funext g
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · obtain ⟨g₀, hg₀, heq⟩ := hrep ⟨mkAdelicCusp 𝔫 g, hg⟩
    obtain ⟨b, hb, u, hu, hmul⟩ := Quotient.exact hg₀
    have hsign : borelSign k₁ ℂ b = borelSign k₂ ℂ b := by
      unfold borelSign; simp only [heven]
    rw [hmul, h₁.2.1 _ u hu, h₂.2.1 _ u hu, h₁.2.2 _ b hb, h₂.2.2 _ b hb, hsign, heq]
  · rw [h₁.1 g hg, h₂.1 g hg]

/-- Direct specialization of `TateConstTermNorm.htate_norm_constTermMap` to odd weight
`k = 2 * (m * q + r) + 1`, factoring out `tateU₀ pkg m O c ^ q`. -/
theorem constTermMap_eq_at_tateRep {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Algebra ℤ_[p] O]
    (M : MultiCuspTateModel P p 𝔫 O) (pkg : PrimeToPCuspPackage F p 𝔫)
    (φ : O →+* ℂ) (m q r : ℕ) {f : AdelicFn F}
    (hf : f ∈ ModularForms (2 * (m * q + r) + 1 : ℤ) (K1 𝔫)) (c : CuspPUnramFin p 𝔫) :
    let 𝒜 := pkg.rep ⟦c⟧
    let g₀ := cuspRepToGL pkg.P' 𝒜
    constTermMap P p (2 * (m * q + r) + 1 : ℤ) 𝔫 f g₀ =
      φ ((tateU₀ pkg m O c ^ q : Oˣ) : O) *
        (normFactor pkg.P' (2 * r + 1 : ℤ) 𝒜.cl *
          ((((FractionalIdeal.absNorm (cuspB pkg.P' 𝒜 : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            (-((2 * r + 1 : ℤ) : ℝ)) : ℝ) : ℂ)) *
        rawConstTerm 𝔫 f g₀ := by
  have hk : (2 * (m * q + r) + 1 : ℤ) = 2 * (m : ℤ) * q + (2 * r + 1 : ℤ) := by ring
  rw [hk] at hf ⊢
  exact htate_norm_constTermMap M pkg φ m q (2 * r + 1 : ℤ) hf c

end CuspSpaceHelpers

section AnalyticFrameAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

/-- **Gap 5 Analytic-Frame Contract on ANY `D : S7OLevelBoundaryData P L Q`:**
packages the exact cover-agnostic geometric inputs (direct weight-`2m` equivariant comparison `eℒ`,
mod-`p` cusp separation `hsep`, complex uniformisation `ComplexHodgeEvalData`, integral formal
`q`-expansion `qFormalO` matching raw Hodge evaluation up to `(2πi)^{kg}`, and `G_dia`-invariant
cusp unit `uBdry` relating `constTermMap` to `bdryEvalO` under an initial trivialization `htrivO₀`)
from which `mkS7OLevelAnalyticFrameInput` unconditionally constructs `S7OLevelAnalyticFrameInput D`. -/
structure Design2AnalyticFrameContract (D : S7OLevelBoundaryData P L Q) : Type 2 where
  hπ_over : projection L.σY' Q.hσ ≫ Q.sBase = L.sY'
  hsep : ∀ c₁ c₂ : CuspPUnramFin p 𝔫, ¬ (cuspDiaSetoid p 𝔫).r c₁ c₂ →
    D.sec c₁ (closedPoint L.E.O') ≠ D.sec c₂ (closedPoint L.E.O')
  eℒ : (InvertibleSheaf.pullback (hodgeOpenProj D.hodge)).obj Q.ℒ_even ≅
    TauCeti.tensorPow D.hodge.ω (2 * D.hodge.m)
  heℒ : LinearizationEquiv
    (pureDeckLinearization (restrictAction L.σY' D.hodge.hU'_inv) (hodgeOpenProj D.hodge)
      (hodgeOpenProj_inv D.hodge) Q.ℒ_even.obj)
    (D.hodge.linω.tensorPow (2 * D.hodge.m)) eℒ.hom.hom
  IsCanon : (L.E.O' →+* ℂ) → Prop
  hcanon_aut : ComplexAutExtendProp →
    ∀ φO : L.E.O' →+* ℂ, ∃ τ : ℂ ≃+* ℂ, IsCanon (τ.symm.toRingHom.comp φO)
  evalData :
    (∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) →
    ∀ (φO : L.E.O' →+* ℂ), IsCanon φO → ComplexHodgeEvalData P L Q D.hodge φO
  qFormalO : ∀ (q : ℕ) (r : Fin D.hodge.m),
    letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
    letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
    Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) →ₗ[L.E.O']
      (∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) L.E.O')
  hqExp_raw : ∀ hpos (φO : L.E.O' →+* ℂ) (hφO : IsCanon φO) (q : ℕ) (r : Fin D.hodge.m)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)),
    qExp P (2 * (D.hodge.m * q + r.1) + 1 : ℤ)
        (ofComponents P (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫
          (evalHodgeRaw (evalData hpos φO hφO) (2 * (D.hodge.m * q + r.1) + 1)
            (liftSectionToHodgePowO D.hodge hπ_over eℒ q r s₀))) =
      twoPiIPow F (2 * (D.hodge.m * q + r.1) + 1 : ℤ) •
        QExpansion.map φO (formalTupleToQExp P L.E.O' (qFormalO q r s₀))
  htrivO₀ : (InvertibleSheaf.pullback D.closedBoundary.iBdry_O).obj Q.ℒ_even ≅
    InvertibleSheaf.trivial _
  uBdry : CuspPUnramFin p 𝔫 → L.E.O'ˣ
  huBdry : ∀ c₁ c₂, (cuspDiaSetoid p 𝔫).r c₁ c₂ → uBdry c₁ = uBdry c₂
  hconstTerm_cusp : ∀ hpos (φO : L.E.O' →+* ℂ) (hφO : IsCanon φO) (q : ℕ) (r : Fin D.hodge.m)
    (s₀ : Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤)),
    constTermMap P p (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫
        (ofComponents P (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫
          (anOOfLift D.hodge hπ_over eℒ (evalData hpos φO hφO) q r s₀)) =
      φO ∘ (cuspPointwiseAct (2 * r.1 + 1 : ℤ) (fun c ↦ (uBdry c : L.E.O') ^ q)
        (bdryEvalO D hpos htrivO₀ q r s₀)).1

/-- **Main Gap 5 Constructor:** builds a complete `S7OLevelAnalyticFrameInput D` from
`Design2AnalyticFrameContract D`, absorbing `A.uBdry` into `htrivO` via
`BdryTrivTwist.exists_htrivO_absorbing_cuspUnit` and cancelling `(2πi)^{kg}` via `QExpNorm`. -/
def mkS7OLevelAnalyticFrameInput {D : S7OLevelBoundaryData P L Q}
    (A : Design2AnalyticFrameContract D) : S7OLevelAnalyticFrameInput D :=
  let hEx := exists_htrivO_absorbing_cuspUnit D A.hsep A.htrivO₀ A.uBdry A.huBdry
  let htrivO := hEx.choose
  have htriv_spec := hEx.choose_spec
  { htrivO := htrivO
    qExpSecO := fun q r ↦
      letI : (quotient L.σY').Over (Spec (.of L.E.O')) := ⟨Q.sBase⟩
      letI : Module L.E.O' Γ((TauCeti.tensorPow Q.ℒ_even q).obj ⊗ D.hodge.ℰ_O r, ⊤) :=
        Scheme.Modules.sectionsBaseModule L.E.O' _ ⊤
      (formalTupleToQExp P L.E.O').comp (A.qFormalO q r)
    IsCanon := A.IsCanon
    hcanon_aut := A.hcanon_aut
    anO := fun hpos φO hφO q r s₀ ↦
      anOOfLift D.hodge A.hπ_over A.eℒ (A.evalData hpos φO hφO) q r s₀
    anO_add := fun hpos φO hφO q r s₁ s₂ ↦
      anOOfLift_add D.hodge A.hπ_over A.eℒ (A.evalData hpos φO hφO) q r s₁ s₂
    anO_smul := fun hpos φO hφO q r a s₀ ↦
      anOOfLift_smul D.hodge A.hπ_over A.eℒ (A.evalData hpos φO hφO) q r a s₀
    anO_holo := fun hpos φO hφO q r s₀ c ↦
      anOOfLift_holo D.hodge A.hπ_over A.eℒ (A.evalData hpos φO hφO) q r s₀ c
    anO_gamma := fun hpos φO hφO q r s₀ c γ hγ ↦
      anOOfLift_gamma D.hodge A.hπ_over A.eℒ A.heℒ (A.evalData hpos φO hφO) q r s₀ c γ hγ
    anO_dia := fun hpos φO hφO q r s₀ 𝔞 ↦
      anOOfLift_dia D.hodge A.hπ_over A.eℒ A.heℒ (A.evalData hpos φO hφO) q r s₀ 𝔞
    anO_qExp := fun hpos φO hφO q r s₀ ↦ by
      have hk : ((2 * (D.hodge.m * q + r.1) + 1 : ℕ) : ℤ) = (2 * (D.hodge.m * q + r.1) + 1 : ℤ) := by
        push_cast; rfl
      change qExp P (2 * (D.hodge.m * q + r.1) + 1 : ℤ)
          (ofComponents P (2 * (D.hodge.m * q + r.1) + 1 : ℤ) 𝔫
            (twoPiIPow F (-((2 * (D.hodge.m * q + r.1) + 1 : ℕ) : ℤ)) •
              evalHodgeRaw (A.evalData hpos φO hφO) (2 * (D.hodge.m * q + r.1) + 1)
                (liftSectionToHodgePowO D.hodge A.hπ_over A.eℒ q r s₀))) =
        QExpansion.map φO (formalTupleToQExp P L.E.O' (A.qFormalO q r s₀))
      rw [qExp_ofComponents_smul P (twoPiIPow F (-((2 * (D.hodge.m * q + r.1) + 1 : ℕ) : ℤ)))
        (evalHodgeRaw_holo (A.evalData hpos φO hφO) (2 * (D.hodge.m * q + r.1) + 1) _),
        A.hqExp_raw hpos φO hφO q r s₀, smul_smul, hk, twoPiIPow_inv_mul F _, one_smul]
    anO_constTerm := fun hpos φO hφO q r s₀ ↦ by
      rw [A.hconstTerm_cusp hpos φO hφO q r s₀, ← htriv_spec hpos q r s₀] }

/-- Plug-in constructor building `Design2NormModelContract P p 𝔫 hg` directly from the cover,
multi-cusp charts, cusp maps, and Gap 5 `Design2AnalyticFrameContract`. -/
def mkDesign2NormModelContract_of_analyticFrame {hg : 2 ≤ Module.finrank ℚ F}
    (U : Design2Setup P p 𝔫) (levelCover : S7LevelCoverInput p F 𝔫)
    [IsAdicComplete (maximalIdeal levelCover.E.O') levelCover.E.O']
    (Q : S7QuotientProjModel levelCover)
    (hπ_over : projection levelCover.σY' Q.hσ ≫ Q.sBase = levelCover.sY')
    (chart : CuspPUnramFin p 𝔫 → FormalCuspChartData (F := F) levelCover.E.O' levelCover.sY')
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      (chart ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩).section_ ≫
          projection levelCover.σY' Q.hσ =
        (chart ⟨mkAdelicCusp 𝔫 g, hg⟩).section_ ≫ projection levelCover.σY' Q.hσ)
    (hodge : S7HodgeSheafOData levelCover Q)
    (cuspMap : S7CuspMapOInput
      (s7ClosedBoundaryOfSections P Q
        (MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).sec
        (MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).hsec_over
        hsec_dia)
      hodge)
    (hCharts : ∀ hpos (r : Fin hodge.m) (y : ↥(quotient levelCover.σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫,
          Set.range ((MultiCuspTateModel.ofLevelCover (P := P) Q hπ_over chart hsec_dia).sec c).base →
        Nonempty (S7OLevelCuspChartInput
          (mkOLevelBoundaryData_ofMultiCusp (P := P) hπ_over chart hsec_dia hodge cuspMap)
          hpos r y))
    (A : Design2AnalyticFrameContract
      (mkOLevelBoundaryData_ofMultiCusp (P := P) hπ_over chart hsec_dia hodge cuspMap)) :
    Design2NormModelContract P p 𝔫 hg where
  U := U
  levelCover := levelCover
  Q := Q
  hπ_over := hπ_over
  chart := chart
  hsec_dia := hsec_dia
  hodge := hodge
  cuspMap := cuspMap
  hCharts := hCharts
  frame := mkS7OLevelAnalyticFrameInput A

end AnalyticFrameAssembly

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
