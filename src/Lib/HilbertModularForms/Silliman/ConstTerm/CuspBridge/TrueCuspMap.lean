module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspMapO
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.OrbitCodim
import Mathlib.Tactic.HaveI

/-!
# Tate Constant-Term Evaluation and `S7CuspMapOInput` on `levelCoverTrue`

Adapts `CuspMap/CuspMapO.lean` to `levelCoverTrue U 𝔫` and `mkS7HodgeSheafODataTrue`:
1. `instIsAdicComplete_levelCoverTrue`: typeclass instance for adic completeness of
   `(levelCoverTrue U 𝔫).E.O'`.
2. `TrueTateQExpInput`: punctured-neighborhood Tate `q`-expansion datum on `H.ℰ_O r`
   over `quotient (levelCoverTrue U 𝔫).σY'`.
3. `toRawEvalData` & `toNormalizedEvalData`: constructs `S7TateConstTermEvalData` via
   `S7TateConstTermEvalData.ofFormalQExp` and absorbs `TateConstTermNorm.tateU₀` via
   `.tateNormalized`.
4. `toCuspMapOInput`, `toNormalizedCuspMapOInput`, `toBoundaryData`, and
   `toNormalizedBoundaryData`: assembles `S7CuspMapOInput` and `S7OLevelBoundaryData`
   for `levelCoverTrue U 𝔫` and `mkS7HodgeSheafODataTrue`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing IsLocalRing Limits NumberField Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

section TrueCuspMap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Adic completeness of `(levelCoverTrue U 𝔫).E.O'` (= `U.S.OUnr`). -/
instance instIsAdicComplete_levelCoverTrue (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    IsAdicComplete (maximalIdeal (levelCoverTrue U 𝔫).E.O') (levelCoverTrue U 𝔫).E.O' :=
  U.S.isAdicComplete_oUnr

/-- Closed boundary on `quotient (levelCoverTrue U 𝔫).σY'` associated to an orbit cusp-chart
package `OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q`. -/
def trueClosedBoundary (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {Q : S7QuotientProjModel (levelCoverTrue U 𝔫)}
    (OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q) :
    S7ClosedBoundaryO (levelCoverTrue U 𝔫).E.O' Q.sBase p 𝔫 OC.toMultiCuspTateModel.sec :=
  s7ClosedBoundaryOfSections P Q OC.toMultiCuspTateModel.sec OC.toMultiCuspTateModel.hsec_over
    OC.hsec_dia

/-- Minimal formal Tate `q`-expansion datum on `H.ℰ_O r` over affine cusp neighborhoods of
`quotient (levelCoverTrue U 𝔫).σY'`, conditioned on `hpos : HPosProp F p 𝔫`. -/
structure TrueTateQExpInput (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q)
    (H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q) (hpos : HPosProp F p 𝔫) : Type 2 where
  V : Quotient (cuspDiaSetoid p 𝔫) → (quotient (levelCoverTrue U 𝔫).σY').Opens
  hV : ∀ q, IsAffineOpen (V q)
  hsecV : ∀ c : CuspPUnramFin p 𝔫,
    Set.range (OC.toMultiCuspTateModel.sec c).base ⊆ (V ⟦c⟧ : Set (quotient (levelCoverTrue U 𝔫).σY'))
  Lat : CuspPUnramFin p 𝔫 → Submodule ℤ F
  M_hi : CuspPUnramFin p 𝔫 → (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hLat : ∀ c, Lat c ≤ ((M_hi c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  U_grp : CuspPUnramFin p 𝔫 → Subgroup (𝓞 F)ˣ
  hU : ∀ c, U_grp c ≤ NumberField.totallyPositiveIntegerUnits (K := F)
  hUL : ∀ c, ∀ u ∈ U_grp c, ∀ ν ∈ Lat c, ((u : (𝓞 F)ˣ) : F) * ν ∈ Lat c
  qExp : ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫),
    Γ(H.ℰ_O r, V ⟦c⟧) →+
      FormalRingQ0Lat (Lat c) (M_hi c) (hLat c) (U_grp c) (hU c) (hUL c) (levelCoverTrue U 𝔫).E.O'
  hqExp_smul : ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫)
    (a : Γ(quotient (levelCoverTrue U 𝔫).σY', V ⟦c⟧)) (s : Γ(H.ℰ_O r, V ⟦c⟧)),
    FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' (qExp r c (a • s)) =
      sectionAffineRingHom (OC.toMultiCuspTateModel.sec c) (hV ⟦c⟧) (hsecV c) a *
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' (qExp r c s)
  hqExp_dia : ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
    (s : Γ(H.ℰ_O r, V ⟦c⟧)),
    FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
        (qExp r c (((H.ρℰ_O r (rayClassMk (narrowRayModulus 𝔫) 𝔞)).asHom.app (V ⟦c⟧)) s)) =
      cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c *
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' (qExp r (cuspDiaAct p 𝔞 c)
          ((H.ℰ_O r).presheaf.map (eqToHom (congrArg V (cuspDiaAct_mk p 𝔞 c))).op s))

namespace TrueTateQExpInput

variable {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {Q : S7QuotientProjModel (levelCoverTrue U 𝔫)}
  {OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q}

/-- Raw (un-normalized) `S7TateConstTermEvalData` from `TrueTateQExpInput` via `ofFormalQExp`. -/
def toRawEvalData {hpos : HPosProp F p 𝔫} (I : TrueTateQExpInput U 𝔫 Q OC H hpos) :
    S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC) H hpos :=
  S7TateConstTermEvalData.ofFormalQExp OC.hsec_dia I.V I.hV I.hsecV I.Lat I.M_hi I.hLat I.U_grp
    I.hU I.hUL I.qExp I.hqExp_smul I.hqExp_dia

/-- `tateU₀`-normalized `S7TateConstTermEvalData` absorbing `tateU₀ pkg m_step O' c ^ exp r`. -/
def toNormalizedEvalData {hpos : HPosProp F p 𝔫} (I : TrueTateQExpInput U 𝔫 Q OC H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m_step : ℕ) (exp : Fin H.m → ℕ) :
    S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC) H hpos :=
  I.toRawEvalData.tateNormalized pkg m_step exp

/-- `cuspB`-only normalized `S7TateConstTermEvalData` absorbing `N(J)^{-(2r+1)}` (all `p`). -/
def toBOnlyNormalizedEvalData {hpos : HPosProp F p 𝔫} (I : TrueTateQExpInput U 𝔫 Q OC H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) :
    S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC) H hpos :=
  I.toRawEvalData.tateBOnlyNormalized pkg

/-- Default `OC.primeToPPkg`-normalized `S7TateConstTermEvalData` with unit exponent `exp`. -/
def toDefaultNormalizedEvalData {hpos : HPosProp F p 𝔫} (I : TrueTateQExpInput U 𝔫 Q OC H hpos)
    (m_step : ℕ) (exp : Fin H.m → ℕ) :
    S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC) H hpos :=
  I.toNormalizedEvalData OC.primeToPPkg m_step exp

/-- Un-normalized `S7CuspMapOInput` on `levelCoverTrue U 𝔫`. -/
def toCuspMapOInput (I : ∀ hpos : HPosProp F p 𝔫, TrueTateQExpInput U 𝔫 Q OC H hpos) :
    S7CuspMapOInput (trueClosedBoundary U 𝔫 OC) H :=
  S7TateConstTermEvalData.toS7CuspMapOInput P fun hpos ↦ (I hpos).toRawEvalData

/-- `tateU₀`-normalized `S7CuspMapOInput` on `levelCoverTrue U 𝔫`. -/
def toNormalizedCuspMapOInput (I : ∀ hpos : HPosProp F p 𝔫, TrueTateQExpInput U 𝔫 Q OC H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m_step : ℕ) (exp : Fin H.m → ℕ) :
    S7CuspMapOInput (trueClosedBoundary U 𝔫 OC) H :=
  S7TateConstTermEvalData.toS7CuspMapOInput P fun hpos ↦ (I hpos).toNormalizedEvalData pkg m_step exp

/-- `cuspB`-only normalized `S7CuspMapOInput` on `levelCoverTrue U 𝔫` (all `p`). -/
def toBOnlyNormalizedCuspMapOInput (I : ∀ hpos : HPosProp F p 𝔫, TrueTateQExpInput U 𝔫 Q OC H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) :
    S7CuspMapOInput (trueClosedBoundary U 𝔫 OC) H :=
  S7TateConstTermEvalData.toS7CuspMapOInput P fun hpos ↦ (I hpos).toBOnlyNormalizedEvalData pkg

/-- Un-normalized `S7OLevelBoundaryData P (levelCoverTrue U 𝔫) Q`. -/
def toBoundaryData (I : ∀ hpos : HPosProp F p 𝔫, TrueTateQExpInput U 𝔫 Q OC H hpos) :
    S7OLevelBoundaryData P (levelCoverTrue U 𝔫) Q :=
  mkOLevelBoundaryData_ofTateEval P OC H fun hpos ↦ (I hpos).toRawEvalData

/-- `tateU₀`-normalized `S7OLevelBoundaryData P (levelCoverTrue U 𝔫) Q`. -/
def toNormalizedBoundaryData (I : ∀ hpos : HPosProp F p 𝔫, TrueTateQExpInput U 𝔫 Q OC H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m_step : ℕ) (exp : Fin H.m → ℕ) :
    S7OLevelBoundaryData P (levelCoverTrue U 𝔫) Q :=
  mkOLevelBoundaryData_ofTateEval P OC H fun hpos ↦ (I hpos).toNormalizedEvalData pkg m_step exp

/-- `cuspB`-only normalized `S7OLevelBoundaryData P (levelCoverTrue U 𝔫) Q` (all `p`). -/
def toBOnlyNormalizedBoundaryData (I : ∀ hpos : HPosProp F p 𝔫, TrueTateQExpInput U 𝔫 Q OC H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) :
    S7OLevelBoundaryData P (levelCoverTrue U 𝔫) Q :=
  mkOLevelBoundaryData_ofTateEval P OC H fun hpos ↦ (I hpos).toBOnlyNormalizedEvalData pkg

theorem toNormalizedCuspMapOInput_comp_proj
    (I : ∀ hpos : HPosProp F p 𝔫, TrueTateQExpInput U 𝔫 Q OC H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) (m_step : ℕ) (exp : Fin H.m → ℕ)
    (hpos : HPosProp F p 𝔫) (r : Fin H.m) (c : CuspPUnramFin p 𝔫) :
    let CB := trueClosedBoundary U 𝔫 OC
    letI := CB.instCommRingAO
    letI := CB.instAlgAO
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
    (toNormalizedCuspMapOInput I pkg m_step exp).φ_O hpos r ≫
        cuspSkyscraperProj (2 * r.1 + 1 : ℤ) CB c =
      ((I hpos).toNormalizedEvalData pkg m_step exp).factorHom r c :=
  S7TateConstTermEvalData.toS7CuspMapOInput_comp_proj P
    (fun h ↦ (I h).toNormalizedEvalData pkg m_step exp) hpos r c

theorem toBOnlyNormalizedCuspMapOInput_comp_proj
    (I : ∀ hpos : HPosProp F p 𝔫, TrueTateQExpInput U 𝔫 Q OC H hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) (hpos : HPosProp F p 𝔫)
    (r : Fin H.m) (c : CuspPUnramFin p 𝔫) :
    let CB := trueClosedBoundary U 𝔫 OC
    letI := CB.instCommRingAO
    letI := CB.instAlgAO
    letI := cuspBdryModule (2 * r.1 + 1 : ℤ) CB.σ_O
    (toBOnlyNormalizedCuspMapOInput I pkg).φ_O hpos r ≫
        cuspSkyscraperProj (2 * r.1 + 1 : ℤ) CB c =
      ((I hpos).toBOnlyNormalizedEvalData pkg).factorHom r c :=
  S7TateConstTermEvalData.toS7CuspMapOInput_comp_proj P
    (fun h ↦ (I h).toBOnlyNormalizedEvalData pkg) hpos r c

end TrueTateQExpInput

/-- Direct `S7OLevelBoundaryData` assembly for `mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm`
with `cuspB`-only normalization (`tateBOnlyBaseU₀`, valid for all `p`). -/
def mkTrueBoundaryDataOfQExp (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (OC : S7OrbitCuspChartData P (levelCoverTrue U 𝔫) Q)
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m)
    (I : ∀ hpos : HPosProp F p 𝔫,
      TrueTateQExpInput U 𝔫 Q OC (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm) hpos)
    (pkg : PrimeToPCuspPackage F p 𝔫) :
    S7OLevelBoundaryData P (levelCoverTrue U 𝔫) Q :=
  TrueTateQExpInput.toBOnlyNormalizedBoundaryData I pkg

end TrueCuspMap

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
