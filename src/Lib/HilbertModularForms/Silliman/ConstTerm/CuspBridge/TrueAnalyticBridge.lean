module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AnalyticFrameBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspStalks
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Analytic-Frame Input and `Design2NormModelContract` Assembly on `levelCoverTrue`

Assembles `Design2AnalyticFrameContract`, `Design2NormModelContract P p 𝔫 hg`, and
`S7GeomInput p F P 𝔫` on `levelCoverTrue U 𝔫` and `mkS7HodgeSheafODataTrue`:
1. `TrueAnalyticFrameInput`: over `Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key`,
   bundles `(eℒ, heℒ)`, canonical `evalDataGlob : HPosProp F p 𝔫 → GlobalComplexHodgeEvalData ... U.G.ιO`,
   `qFormalO`, canonical-`φO` `hqExp_raw`, `htrivO₀`, and canonical-`φO` `hconstTerm_cusp` with
   `uBdry := tateBOnlyU₀ OC.pkg m O'` (`N(J)^{-2m}`, valid for all `p`).
2. `TrueAnalyticFrameInput.toDesign2AnalyticFrameContract`: supplies `hπ_over := Q.hπ_over`,
   `hsep := OC.hsep`, `IsCanon` / `hcanon_aut` via `exists_complexAut_cycAway`, and `huBdry`.
3. `mkDesign2NormModelContractTrue : Design2NormModelContract P p 𝔫 hg` and
   `mkS7GeomInputTrue : S7GeomInput p F P 𝔫` (parameterized by `T : S7AutCTransportInput` and `hsqf`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

section TrueContractAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Complete Gap 5 analytic-frame input on `levelCoverTrue U 𝔫` + `mkS7HodgeSheafODataTrue`,
restricted to canonical embeddings `φO.comp (trueToUnr U 𝔫) = U.G.ιO`, with `hπ_over := Q.hπ_over`
and `uBdry := tateBOnlyU₀ OC.pkg m O'` (no `√N(I)` factor; valid for all `p` including `p = 2`). -/
structure TrueAnalyticFrameInput {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData)
        (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm) hpos) : Type 2 where
  eℒ : (InvertibleSheaf.pullback
      (hodgeOpenProj (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm))).obj
        Q.toPow.toQuot.ℒ_even ≅
    TauCeti.tensorPow (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm).ω (2 * m)
  heℒ : LinearizationEquiv
    (pureDeckLinearization
      (restrictAction (levelCoverTrue U 𝔫).σY' (isInvariant_levelCoverTrueAbelianOpen U 𝔫))
      (hodgeOpenProj (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm))
      (hodgeOpenProj_inv (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm))
      Q.toPow.toQuot.ℒ_even.obj)
    ((mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm).linω.tensorPow (2 * m))
    eℒ.hom.hom
  evalDataGlob : HPosProp F p 𝔫 → GlobalComplexHodgeEvalData U.G 𝔫 ω_glob lin_glob U.G.ιO
  qFormalO : ∀ (q : ℕ) (r : Fin m),
    letI : (quotient (levelCoverTrue U 𝔫).σY').Over (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
      ⟨Q.toPow.toQuot.sBase⟩
    letI : Module (levelCoverTrue U 𝔫).E.O'
      Γ((TauCeti.tensorPow Q.toPow.toQuot.ℒ_even q).obj ⊗
        (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm).ℰ_O r, ⊤) :=
      Scheme.Modules.sectionsBaseModule (levelCoverTrue U 𝔫).E.O' _ ⊤
    Γ((TauCeti.tensorPow Q.toPow.toQuot.ℒ_even q).obj ⊗
        (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm).ℰ_O r, ⊤) →ₗ[(levelCoverTrue U 𝔫).E.O']
      (∀ c : NarrowClassGroup F, FormalQSeries F (P.t c) (levelCoverTrue U 𝔫).E.O')
  hqExp_raw : ∀ (hpos : HPosProp F p 𝔫) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin m)
    (s₀ : Γ((TauCeti.tensorPow Q.toPow.toQuot.ℒ_even q).obj ⊗
      (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm).ℰ_O r, ⊤)),
    qExp P (2 * (m * q + r.1) + 1 : ℤ)
        (ofComponents P (2 * (m * q + r.1) + 1 : ℤ) 𝔫
          (evalHodgeRaw
            ((evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm φO hφO)
            (2 * (m * q + r.1) + 1)
            (liftSectionToHodgePowO
              (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm)
              Q.hπ_over eℒ q r s₀))) =
      twoPiIPow F (2 * (m * q + r.1) + 1 : ℤ) •
        QExpansion.map φO (formalTupleToQExp P (levelCoverTrue U 𝔫).E.O' (qFormalO q r s₀))
  htrivO₀ : (InvertibleSheaf.pullback
      (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData
        (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm) E).closedBoundary.iBdry_O).obj
      Q.toPow.toQuot.ℒ_even ≅
    InvertibleSheaf.trivial _
  hconstTerm_cusp : ∀ (hpos : HPosProp F p 𝔫) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr U 𝔫) = U.G.ιO) (q : ℕ) (r : Fin m)
    (s₀ : Γ((TauCeti.tensorPow Q.toPow.toQuot.ℒ_even q).obj ⊗
      (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm).ℰ_O r, ⊤)),
    constTermMap P p (2 * (m * q + r.1) + 1 : ℤ) 𝔫
        (ofComponents P (2 * (m * q + r.1) + 1 : ℤ) 𝔫
          (anOOfLift (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm)
            Q.hπ_over eℒ
            ((evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm φO hφO)
            q r s₀)) =
      φO ∘ (cuspPointwiseAct (2 * r.1 + 1 : ℤ)
        (fun c ↦ ((tateBOnlyU₀ OC.pkg m (levelCoverTrue U 𝔫).E.O' c : (levelCoverTrue U 𝔫).E.O'ˣ) :
          (levelCoverTrue U 𝔫).E.O') ^ q)
        (bdryEvalO (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData
          (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm) E)
          hpos htrivO₀ q r s₀)).1

/-- Assembles `Design2AnalyticFrameContract` on `levelCoverTrue U 𝔫` directly from
`TrueAnalyticFrameInput`, discharging `hπ_over := Q.hπ_over`, `hsep := OC.hsep`,
`hcanon_aut` via `exists_complexAut_cycAway`, and `huBdry` via `tateBOnlyWeightU₀Quot`. -/
def TrueAnalyticFrameInput.toDesign2AnalyticFrameContract {hg : 2 ≤ Module.finrank ℚ F}
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    {OC : TrueOrbitCuspChartInput U 𝔫 Q}
    {ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme}
    {lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj}
    {m : ℕ} {hm : 0 < m}
    {E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData)
        (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm) hpos}
    (A : TrueAnalyticFrameInput U 𝔫 Q OC ω_glob lin_glob m hm E) :
    Design2AnalyticFrameContract (mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData
      (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm) E) where
  hπ_over := Q.hπ_over
  hsep _ _ hne := OC.hsep hne
  IsCanon φO := φO.comp (trueToUnr U 𝔫) = U.G.ιO
  hcanon_aut hA1 φO := by
    obtain ⟨τ, hτ⟩ := exists_complexAut_cycAway hA1 (U.G.M_glob * m_aux) (U.G.M_glob * m_aux)
      U.G.ιO (φO.comp (trueToUnr U 𝔫)) U.G.hιO
    refine ⟨τ, ?_⟩
    ext a
    have ha := RingHom.congr_fun hτ a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe] at ha ⊢
    rw [← ha]
    exact τ.symm_apply_apply _
  eℒ := A.eℒ
  heℒ := A.heℒ
  evalData hpos φO hφO :=
    (A.evalDataGlob hpos).ofCanonicalEmbedding U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm φO hφO
  qFormalO := A.qFormalO
  hqExp_raw := A.hqExp_raw
  htrivO₀ := A.htrivO₀
  uBdry := tateBOnlyU₀ OC.pkg m (levelCoverTrue U 𝔫).E.O'
  huBdry c₁ c₂ hrel := by
    change tateBOnlyWeightU₀Quot OC.pkg (2 * m) (levelCoverTrue U 𝔫).E.O' ⟦c₁⟧ =
      tateBOnlyWeightU₀Quot OC.pkg (2 * m) (levelCoverTrue U 𝔫).E.O' ⟦c₂⟧
    rw [Quotient.sound hrel]
  hconstTerm_cusp := A.hconstTerm_cusp

/-- **End-to-End `Design2NormModelContract P p 𝔫 hg` Assembly on `levelCoverTrue U 𝔫`:**
plugs `levelCoverTrue U 𝔫`, `Q`, `OC`, `mkS7HodgeSheafODataTrue`, `E`, `hIdent`, and `A` directly
into `mkDesign2NormModelContract_of_analyticFrame`. -/
def mkDesign2NormModelContractTrue {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData)
        (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm) hpos)
    (hIdent : ∀ (hpos : HPosProp F p 𝔫) (r : Fin m) (y : ↥(quotient (levelCoverTrue U 𝔫).σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base →
        Nonempty (TrueCuspStalkIdentOfTateEval U 𝔫 OC.toS7OrbitCuspChartData
          (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm) hpos (E hpos) r y))
    (A : TrueAnalyticFrameInput U 𝔫 Q OC ω_glob lin_glob m hm E) :
    Design2NormModelContract P p 𝔫 hg :=
  mkDesign2NormModelContract_of_analyticFrame (mkDesign2Setup P p 𝔫) (levelCoverTrue U 𝔫)
    Q.toPow.toQuot Q.hπ_over OC.chart OC.hsec_dia
    (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm)
    (S7TateConstTermEvalData.toS7CuspMapOInput P E)
    (hCharts_of_trueCuspStalkIdent hIdent)
    A.toDesign2AnalyticFrameContract

/-- **Direct `S7GeomInput p F P 𝔫` Assembly on `levelCoverTrue U 𝔫`.** -/
def mkS7GeomInputTrue {hg : 2 ≤ Module.finrank ℚ F} (hLat : IntegralLatticeFullProp)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (T : S7AutCTransportInput p F P 𝔫) (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    {M_key : ℕ} (Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key)
    (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m)
    (E : ∀ hpos : HPosProp F p 𝔫,
      S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData)
        (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm) hpos)
    (hIdent : ∀ (hpos : HPosProp F p 𝔫) (r : Fin m) (y : ↥(quotient (levelCoverTrue U 𝔫).σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base →
        Nonempty (TrueCuspStalkIdentOfTateEval U 𝔫 OC.toS7OrbitCuspChartData
          (mkS7HodgeSheafODataTrue hg U 𝔫 Q.toPow.toQuot ω_glob lin_glob m hm) hpos (E hpos) r y))
    (A : TrueAnalyticFrameInput U 𝔫 Q OC ω_glob lin_glob m hm E) :
    S7GeomInput p F P 𝔫 :=
  (mkDesign2NormModelContractTrue U 𝔫 Q OC ω_glob lin_glob m hm E hIdent A).toS7GeomInput hLat T hsqf

end TrueContractAssembly

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
