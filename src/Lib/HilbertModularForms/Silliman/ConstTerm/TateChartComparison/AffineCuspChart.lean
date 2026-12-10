module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat

/-!
# Affine Cusp Chart Data

Bundles the affine cusp chart `(Y, W_Y, U_Y, hW_Y, p_ab, ι_Y, qExp_Y, q_Y)` together with its
pullback and `atImInfty` `q`-expansion evaluation compatibilities for `ThetaMinorRel` and
`UnramifiedKoecherBypass`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Filter NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  New New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

/-- An affine cusp chart `(Y, W_Y, U_Y)` over `X.U_ab` compatible with a formal punctured
neighborhood morphism `ι_f`, its `qExp_Y` ring map, and `atImInfty` q-series evaluation along
`q_Y`. -/
structure AffineCuspChart
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
    {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMThetaChartCtx X ι_f) (compat : RMThetaQExpCompat X ctx) : Type 1 where
  Y : Scheme.{0}
  W_Y : Y.Opens
  U_Y : Y.Opens
  hW_Y : IsAffineOpen W_Y
  p_ab : U_Y.toScheme ⟶ X.U_ab.toScheme
  ι_Y : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
    (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ U_Y.toScheme
  hι_Y : ι_Y ≫ p_ab = ι_f
  hι_WY : New.LandsIn (ι_Y ≫ U_Y.ι) W_Y
  qExp_Y : Γ(Y, W_Y) →+* FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
  hq_pull_Y : ∀ f : Γ(Y, W_Y),
    ((ι_Y ≫ U_Y.ι).appLE W_Y ⊤ ((landsIn_iff_preimage_eq_top_gen _ _).mp hι_WY).ge).hom f =
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr) (qExp_Y f)
  q_Y : HilbertHalfSpace F → (Spec (.of ℂ) ⟶ U_Y.toScheme)
  hq_ab : ∀ τ, q_Y τ ≫ p_ab = X.ηU (compat.τ_cusp τ)
  hq_eval_Y : ∀ f : Γ(Y, W_Y), ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
    ∃ _hW : New.LandsIn (q_Y τ ≫ U_Y.ι) W_Y,
      QSeriesEvalP3 (TateCuspData.mapFormalQSeries compat.φ_unr (qExp_Y f).1.1) τ
        (ofSection f (.of ℂ) (q_Y τ ≫ U_Y.ι))

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
