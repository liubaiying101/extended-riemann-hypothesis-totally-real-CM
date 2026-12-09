module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.FormalPuncturedBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.FormalTrivEval
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Constant-Unit Rescaling of a Formal Tate–Hodge Trivialization

For `D : FormalTateHodgeTriv ω T (augIdeal O')` (`T = FormalRingQ0Lat …`) and a unit `a : O'ˣ`,
`constUnitScale D a` rescales `D.triv` by the constant unit `a` of the punctured formal cusp.
Its weight-`k` Tate `q`-expansion is `constHom (a ^ k) * D.tateQExp` (`tateQExp_constUnitScale`),
and convergence of complex `q`-expansions transfers accordingly
(`isConvergentQSeries_tateQExp_constUnitScale`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section SeamFormalScale

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {L_q : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L_q ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U_grp : Subgroup (𝓞 F)ˣ}
  {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L_q, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_q}
  {O' : Type} [CommRing O']
  {X : Scheme.{0}} {ω : InvertibleSheaf X}

/-- The constant unit `a : O'ˣ` as a global unit of the punctured formal cusp. -/
def puncturedConstUnit (a : O'ˣ) :
    Γ((formalPuncturedCusp (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O')).toScheme, ⊤)ˣ :=
  Units.map ((puncturedCuspGlobalRingHom (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O')).comp (FormalRingQ0Lat.constHom O')).toMonoidHom a

/-- Rescale the trivialization of `D` by the constant unit `a : O'ˣ`. -/
def constUnitScale
    (D : FormalTateHodgeTriv ω (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O')) (a : O'ˣ) :
    FormalTateHodgeTriv ω (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O') where
  ι := D.ι
  triv := D.triv ≪≫ trivialUnitSmulIso (puncturedConstUnit a)

@[simp] lemma constUnitScale_ι
    (D : FormalTateHodgeTriv ω (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O')) (a : O'ˣ) : (constUnitScale D a).ι = D.ι := rfl

/-- `tateQExp` of the rescaled trivialization: multiplication by the constant `a ^ k`. -/
theorem tateQExp_constUnitScale [U_grp.FiniteIndex] (hg : 2 ≤ Module.finrank ℚ F)
    (hL_ne : L_q ≠ ⊥) [IsDomain O'] [IsNoetherianRing O']
    [hIC : IsIntegrallyClosed (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')]
    (D : FormalTateHodgeTriv ω (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O')) (a : O'ˣ)
    (hcodim : ∀ x ∉ formalPuncturedSpec (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O'), 2 ≤ Order.coheight x)
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow ω k).obj, V)) :
    letI : IsDomain (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') :=
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
    (constUnitScale D a).tateQExp hcodim k V hV s =
      FormalRingQ0Lat.constHom O' ((a : O') ^ k) * D.tateQExp hcodim k V hV s := by
  let T := FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O'
  let _ : IsDomain T := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  rw [tateQExp_eq_hartogs_evalTrivPow hg hL_ne O' (constUnitScale D a) hcodim k V hV s,
    tateQExp_eq_hartogs_evalTrivPow hg hL_ne O' D hcodim k V hV s]
  have h1 := evalTrivPow_trans_trivialUnitSmulIso D.ι ω D.triv (puncturedConstUnit a) k V hV s
  have h2 := hartogs_comp_puncturedCuspGlobalRingHom T (FormalRingQ0Lat.augIdeal O')
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne)
    (FormalRingQ0Lat.constHom O' ((a : O') ^ k))
  refine (congrArg _ h1).trans ((RingEquiv.map_mul _ _ _).trans (congrArg (· * _) ?_))
  refine Eq.trans (congrArg _ ?_) h2
  rw [map_pow, map_pow]; rfl

/-- Replace the limit function of a convergent `q`-series by a pointwise-equal one. -/
theorem isConvergentQSeries_congr_fn {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ}
    {G G' : HilbertHalfSpace F → ℂ} (h : IsConvergentQSeries f G) (hG : ∀ τ, G τ = G' τ) :
    IsConvergentQSeries f G' :=
  (funext hG : G = G') ▸ h

/-- Convergence transfer along `constUnitScale`: the complex `q`-expansion is rescaled by
`φ a ^ k`. -/
theorem isConvergentQSeries_tateQExp_constUnitScale [U_grp.FiniteIndex]
    (hg : 2 ≤ Module.finrank ℚ F)
    (hL_ne : L_q ≠ ⊥) [IsDomain O'] [IsNoetherianRing O']
    [hIC : IsIntegrallyClosed (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')]
    (D : FormalTateHodgeTriv ω (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O')) (a : O'ˣ)
    (hcodim : ∀ x ∉ formalPuncturedSpec (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O')
      (FormalRingQ0Lat.augIdeal O'), 2 ≤ Order.coheight x)
    (k : ℕ) (V : X.Opens) (hV : ⊤ ≤ D.ι ⁻¹ᵁ V) (s : Γ((TauCeti.tensorPow ω k).obj, V))
    (φ : O' →+* ℂ) {G : HilbertHalfSpace F → ℂ} :
    letI : IsDomain (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') := isDomain_formalRingQ0Lat
    letI : IsNoetherianRing (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O') :=
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
    IsConvergentQSeries
        (TateCuspData.mapFormalQSeries φ (D.tateQExp hcodim k V hV s).1.1) G →
      IsConvergentQSeries
        (TateCuspData.mapFormalQSeries φ ((constUnitScale D a).tateQExp hcodim k V hV s).1.1)
        (fun τ ↦ φ (a : O') ^ k * G τ) := by
  intro h
  rw [tateQExp_constUnitScale hg hL_ne D a hcodim k V hV s]
  have hc : TateCuspData.mapFormalQSeries (M := M_hi) φ (FormalQSeries.constHom ((a : O') ^ k)) =
      FormalQSeries.constHom (φ (a : O') ^ k) := by
    classical
    ext ν
    change φ (if ν = PosSupport.zero M_hi then (a : O') ^ k else 0) =
      if ν = PosSupport.zero M_hi then φ (a : O') ^ k else 0
    split_ifs <;> simp
  have h1 := hasSum_formalQSeries_mul (isConvergentQSeries_constHom (M := M_hi) (φ (a : O') ^ k)) h
  rw [← hc, ← map_mul] at h1
  exact h1

end SeamFormalScale

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
