module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ComplexCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdThetaLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinor
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CanonicalFactorFiber
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabMinorAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.TightenedThetaMinorAssembly
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdTensorHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat
import Mathlib.Tactic.HaveI

/-!
# Complex Fiber Evaluation of `gluedLocalMinor`

Evaluates `gluedLocalMinor X 0 m` in the complex Hodge fiber trivialization matching the
RHS of `canonicalFactorHodgeIso_comp_liftTriv₁`
(`New.pullbackAddObj (A := X.A_U) (X.ηU z)`, `rmAbelianScheme_zeroSection_eq_expMap_zero_stage4`,
`card_infinitePlace_eq_finrank`), unfolds `rmSlash1MinorFn`, combines both
into the `(automorphyFactor 1 γ' τ)⁻¹ * rmSlash1MinorFn` identity at `γ' • τ`, and exports the
`θ₀ ≠ 0 → LandsIn _ (rmThetaOpen _ 0)` helper.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField NumberField.InfinitePlace
  TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ComplexMinorEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Nonvanishing of `θ_{m₀}(z, 0)` implies `X.ηU z` lands in `rmThetaOpen X m₀`. -/
lemma landsIn_rmThetaOpen_of_thetaCoord_ne_zero
    {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
    {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n))
    (z : HilbertHalfSpace F)
    (hθ : rmLevelThetaCoord (P.t cl) e_pol n r z m₀ 0 ≠ 0) :
    New.LandsIn (X.ηU z) (rmThetaOpen X m₀) :=
  (rmThetaNull_isHomogeneousCoords X z m₀).1.mpr hθ.isUnit

/-- Nonvanishing of `θ₀(z, 0)` implies `(U.G.X c).ηU z` lands in `rmThetaOpen (U.G.X c) 0`. -/
lemma landsIn_rmThetaOpen_zero_of_ne_zero
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (z : HilbertHalfSpace F)
    (hθ : rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) z 0 0 ≠ 0) :
    New.LandsIn ((U.G.X c).ηU z) (rmThetaOpen (U.G.X c) 0) :=
  (rmThetaNull_isHomogeneousCoords (U.G.X c) z 0).1.mpr hθ.isUnit

/-- Complex Hodge fiber evaluation of `gluedLocalMinor X 0 m` using the exact instances on the RHS
of `canonicalFactorHodgeIso_comp_liftTriv₁`. -/
theorem fromUnitSpecℂ_gluedLocalMinor
    {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
    {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (z : HilbertHalfSpace F) (hz : New.LandsIn (X.ηU z) (rmThetaOpen X 0))
    (hV_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ (X.ηU z) ⁻¹ᵁ rmThetaOpen X 0 :=
      ((landsIn_iff_preimage_eq_top_gen _ _).mp hz).ge) :
    let g := Module.finrank ℚ F
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    haveI : SmoothOfRelativeDimension g
        ((rmAbelianScheme X).baseChange (X.ηU z)).toOver.hom :=
      smooth_baseChange _ g _
    letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU z)).toOver :=
      New.pullbackAddObj (A := X.A_U) (X.ηU z)
    fromUnitSpecℂ (((globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ (X.ηU z)).hom ≫
        (hodgeLineComplexIso (X.u z)
          (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X z) g
          Geometry.Compactification.card_infinitePlace_eq_finrank).symm.hom).hom.app ⊤
          ((X.ηU z).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤ hV_le
            (gluedLocalMinor X 0 m))) =
      (RMChartMinorCtx.rmCoordSign F : ℂ) *
        Matrix.det (Matrix.of fun (i l : Fin g) ↦
          fderiv ℂ (fun w ↦ rmLevelThetaCoord (P.t cl) e_pol n r z (m l) w /
            rmLevelThetaCoord (P.t cl) e_pol n r z 0 w) 0 (Pi.single (rmPlaceEquiv F i) 1)) := by
  intro g
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have : SmoothOfRelativeDimension g
      ((rmAbelianScheme X).baseChange (X.ηU z)).toOver.hom :=
    smooth_baseChange _ g _
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU z)).toOver :=
    New.pullbackAddObj (A := X.A_U) (X.ηU z)
  have hev1 := fromUnitSpecℂ_hodgeTriv_eq_eval1 X.U_ab.toScheme (rmAbelianScheme X) g
    Geometry.Compactification.card_infinitePlace_eq_finrank (X.ηU z) (X.u z)
    (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X z)
    ((X.ηU z).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤ hV_le
      (gluedLocalMinor X 0 m))
  have hgl := hodgeLinePowComplexEval_gluedLocalMinor X 0 m z hz
  dsimp only [liftAddObjRM] at hgl
  exact hev1.trans hgl

/-- Explicit unfolding of `rmSlash1MinorFn`. -/
lemma rmSlash1MinorFn_eq
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (γ' : GL (Fin 2) F)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
    (τ : HilbertHalfSpace F) :
    rmSlash1MinorFn M c γ' m τ =
      automorphyFactor 1 γ' τ * ((RMChartMinorCtx.rmCoordSign F : ℂ) *
        Matrix.det (Matrix.of fun (i l : Fin (Module.finrank ℚ F)) ↦
          fderiv ℂ (fun w ↦
            rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (γ' • τ) (m l) w /
            rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (γ' • τ) 0 w)
            0 (Pi.single (rmPlaceEquiv F i) 1))) :=
  rfl

/-- Combined evaluation of `gluedLocalMinor (U.G.X c) 0 m` at `γ' • τ` (with the exact instances of
`canonicalFactorHodgeIso_comp_liftTriv₁`) in terms of `rmSlash1MinorFn U.G c γ' m τ`. -/
theorem fromUnitSpecℂ_gluedLocalMinor_eq_inv_automorphy_mul_rmSlash1MinorFn
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (γ' : GL (Fin 2) F)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (τ : HilbertHalfSpace F)
    (hτ : New.LandsIn ((U.G.X c).ηU (γ' • τ)) (rmThetaOpen (U.G.X c) 0))
    (hV_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ ((U.G.X c).ηU (γ' • τ)) ⁻¹ᵁ rmThetaOpen (U.G.X c) 0 :=
      ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge) :
    let X := U.G.X c; let g := Module.finrank ℚ F
    haveI : Finite (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) :=
      Fintype.finite (U.G.instFin1 c)
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    haveI : SmoothOfRelativeDimension g
        ((rmAbelianScheme X).baseChange (X.ηU (γ' • τ))).toOver.hom :=
      smooth_baseChange _ g _
    letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU (γ' • τ))).toOver :=
      New.pullbackAddObj (A := X.A_U) (X.ηU (γ' • τ))
    fromUnitSpecℂ (((globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ
        (X.ηU (γ' • τ))).hom ≫
        (hodgeLineComplexIso (X.u (γ' • τ))
          (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X (γ' • τ)) g
          Geometry.Compactification.card_infinitePlace_eq_finrank).symm.hom).hom.app ⊤
          ((X.ηU (γ' • τ)).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤ hV_le
            (gluedLocalMinor X 0 m))) =
      (automorphyFactor 1 γ' τ)⁻¹ * rmSlash1MinorFn U.G c γ' m τ := by
  intro X g
  have : Finite (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) :=
    Fintype.finite (U.G.instFin1 c)
  rw [fromUnitSpecℂ_gluedLocalMinor X m (γ' • τ) hτ hV_le, rmSlash1MinorFn_eq,
    inv_mul_cancel_left₀ (automorphyFactor_one_ne_zero γ' τ)]

end ComplexMinorEval

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
