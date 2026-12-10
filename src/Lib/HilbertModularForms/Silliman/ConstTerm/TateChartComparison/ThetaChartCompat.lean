module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianQSeries
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinor
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.HodgeThetaIsoInst
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherDenseUniq
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.KoecherPowDescent
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorComplexEval
import Mathlib.Tactic.Ring

/-!
# Theta-Chart Compatibility and Complex `dlog` Normalization

1. `RMThetaQExpCompat X ctx`: chart ↔ Fourier compatibility over `rmThetaOpen X ctx.m₀`
   against `gluedLocalMinor X ctx.m₀ m` (no global affine `ctx.V` on `U_formal`).
2. `formalThetaNull_nonvanishing_thetaCtx` & `formalHodgePowTriv_of_unramified_thetaCtx`:
   global tensor-power trivialisation `(ι_f^* (rmHodgeLine (U.G.X c)))^{⊗ N} ≅ 𝟙_{U_f}`.
3. `RMThetaUnrQExpCompat U c ctx compat`: unramified-curve compatibility on
   `(unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀`.
4. `gluedLocalMinor_complex_eq_dlog`: complex `dlog` identity for `gluedLocalMinor X 0 m`
   matching `TateScheme.trivSections₁_complex_eq_dlog` without `RMChartMinorCtx.hι_V`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section ThetaCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {cl : NarrowClassGroup F} {p0 : ℕ} {e_pol : F}
  {he : IsOddPolChoice (P.t cl) p0 e_pol} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
  {i : ℕ} [Finite (RMLevelIndex (P.t cl) e_pol (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}

/-- Chart ↔ Fourier compatibility data on `ι_f : U_formal ⟶ X.U_ab` over `rmThetaOpen X ctx.m₀`. -/
structure RMThetaQExpCompat
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ X.U_ab.toScheme}
    (ctx : RMThetaChartCtx X ι_f) [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))] where
  φ_unr : O_unr →+* ℂ
  hφ_unr_inj : Function.Injective φ_unr
  τ_cusp : HilbertHalfSpace F → HilbertHalfSpace F
  qExp : Γ(X.U_ab.toScheme, rmThetaOpen X ctx.m₀) →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  hq_pull : ∀ a : Γ(X.U_ab.toScheme, rmThetaOpen X ctx.m₀),
    ι_f.appLE (rmThetaOpen X ctx.m₀) ⊤ ctx.htop_Dθ a =
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
        (FormalRingQ0Lat.augIdeal O_unr) (qExp a)
  hq_eval : ∀ a : Γ(X.U_ab.toScheme, rmThetaOpen X ctx.m₀),
    ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
      ∃ _hτ : New.LandsIn (X.ηU (τ_cusp τ)) (rmThetaOpen X ctx.m₀),
        QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr (qExp a).1.1) τ
          (ofSection a (.of ℂ) (X.ηU (τ_cusp τ)))
  h_T : (Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)) →
    FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  u_norm : (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)ˣ
  C_minor : ℂˣ
  h_minor_eval :
    ∀ (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n)),
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        ∃ (hτ : New.LandsIn (X.ηU (τ_cusp τ)) (rmThetaOpen X ctx.m₀)) (u_τ : ℂˣ),
          QSeriesEvalP3
              (TateCuspData.mapFormalQSeries φ_unr
                ((u_norm : FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr).1.1)) τ (u_τ : ℂ) ∧
          let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU (τ_cusp τ))).toOver :=
            liftAddObjRM X (X.ηU (τ_cusp τ))
          have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom :=
            X.relDim
          have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU (τ_cusp τ))
          let θ₀ : ℂ := rmLevelThetaCoord (P.t cl) e_pol n r (τ_cusp τ) ctx.m₀ 0
          let eval_m : ℂ :=
            hodgeLinePowComplexEval (X.u (τ_cusp τ)) (rmZeroSectionEq X (τ_cusp τ))
              (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
              (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU (τ_cusp τ)))
                  (Module.finrank ℚ F))).inv.hom.app ⊤)
                ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
                  (Module.finrank ℚ F) ℂ (X.ηU (τ_cusp τ))).hom.app ⊤
                  ((X.ηU (τ_cusp τ)).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X ctx.m₀) ⊤
                    ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge
                    (gluedLocalMinor X ctx.m₀ m))))
          QSeriesEvalP3 (TateCuspData.mapFormalQSeries φ_unr (h_T m).1.1) τ
            ((C_minor : ℂ)⁻¹ * (u_τ : ℂ) * θ₀⁻¹ ^ 2 * eval_m)

lemma formalThetaNull_nonvanishing_thetaCtx
    {X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C}
    {U_f : Scheme.{0}} {ι_f : U_f ⟶ X.U_ab.toScheme} (ctx : RMThetaChartCtx X ι_f) :
    let L_θ := (InvertibleSheaf.pullback ι_f).obj (rmThetaNullLine X)
    let s_θ := RMChartMinorCtx.pullbackSectionTop ι_f (rmThetaNullLine X) ⊤ (by simp)
      (thetaNullCoordSection (rmThetaNullProj X) ctx.m₀)
    L_θ.obj.nonvanishingLocus s_θ = ⊤ := by
  intro L_θ s_θ
  let eq_θ := eqToIso (AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj ι_f (rmThetaNullLine X))
  have hnv : L_θ.obj.nonvanishingLocus s_θ =
      ((Scheme.Modules.pullback ι_f).obj (rmThetaNullLine X).obj).nonvanishingLocus
        (ι_f.pullbackSectionsLE (rmThetaNullLine X).obj ⊤ ⊤ (by simp)
          (thetaNullCoordSection (rmThetaNullProj X) ctx.m₀)) :=
    (Scheme.Modules.nonvanishingLocus_hom_app eq_θ.symm
      (ι_f.pullbackSectionsLE (rmThetaNullLine X).obj ⊤ ⊤ (by simp)
        (thetaNullCoordSection (rmThetaNullProj X) ctx.m₀))).symm
  rw [hnv, ι_f.nonvanishingLocus_pullbackSectionsLE (by simp) _,
    nonvanishingLocus_thetaNullCoordSection, top_inf_eq]
  exact (landsIn_iff_preimage_eq_top_gen ι_f _).mp ctx.hι_m₀

lemma thetaCoord_ne_zero_of_landsIn_rmThetaOpen
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n))
    {τ : HilbertHalfSpace F} (hτ : New.LandsIn (X.ηU τ) (rmThetaOpen X m₀)) :
    rmLevelThetaCoord (P.t cl) e_pol n r τ m₀ 0 ≠ 0 := by
  obtain ⟨_, ⟨V_τ, hV_τ, rfl⟩, hτV, _⟩ :=
    X.U_ab.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (hτ (Set.mem_univ (IsLocalRing.closedPoint ℂ))) (rmThetaOpen X m₀).isOpen
  let ctx_τ : RMChartMinorCtx X (X.ηU τ) :=
    ⟨V_τ, hV_τ, m₀, fun x _ ↦ by rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim x _]; exact hτV, hτ⟩
  exact thetaCoord_ne_zero_of_landsIn_V' X ctx_τ ctx_τ.hι_V'

/-- **Complex evaluation of `gluedLocalMinor` at any `τ` landing in `rmThetaOpen X m₀`:**
picks ONE affine open `V_τ ⊆ X.U_ab` containing `X.ηU τ (IsLocalRing.closedPoint ℂ)` and invokes
`ctx_τ.hodgeLinePowComplexEval_localMinor`. -/
theorem hodgeLinePowComplexEval_gluedLocalMinor [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (m₀ : RMLevelIndex (P.t cl) e_pol (r * r * n))
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (τ : HilbertHalfSpace F) (hτ : New.LandsIn (X.ηU τ) (rmThetaOpen X m₀)) :
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
    hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F)
      (rmCardInfinitePlace F) 1
      (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
          (Module.finrank ℚ F))).inv.hom.app ⊤)
        ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
          (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
          ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X m₀) ⊤
            ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge (gluedLocalMinor X m₀ m)))) =
    (RMChartMinorCtx.rmCoordSign F : ℂ) *
      Matrix.det (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
        fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ (m k) z /
          rmLevelThetaCoord (P.t cl) e_pol n r τ m₀ z) 0 (Pi.single (rmPlaceEquiv F i) 1)) := by
  obtain ⟨_, ⟨V_τ, hV_τ, rfl⟩, hτV, _⟩ :=
    X.U_ab.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (hτ (Set.mem_univ (IsLocalRing.closedPoint ℂ))) (rmThetaOpen X m₀).isOpen
  have hτ_V : New.LandsIn (X.ηU τ) V_τ := fun x _ ↦ by
    rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim x _]; exact hτV
  let ctx_τ : RMChartMinorCtx X (X.ηU τ) := ⟨V_τ, hV_τ, m₀, hτ_V, hτ⟩
  have hres : (X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X m₀) ⊤
      ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge (gluedLocalMinor X m₀ m) =
      (X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj ctx_τ.V' ⊤ ctx_τ.htop_V' (ctx_τ.localMinor m) := by
    rw [← gluedLocalMinor_res_eq X ctx_τ m]
    exact (Scheme.Hom.pullbackSectionsLE_map (X.ηU τ) (rmHodgeLine X).obj (rmThetaOpen X m₀) ⊤
      ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge (homOfLE (ctx_V'_le_rmThetaOpen X ctx_τ))
      ctx_τ.htop_V' (gluedLocalMinor X m₀ m)).symm
  dsimp only
  rw [hres]
  exact ctx_τ.hodgeLinePowComplexEval_localMinor m τ ctx_τ.hι_V'

/-- Complex `dlog` normalization for `gluedLocalMinor X 0 m` (with NO `√N(I)` factor). -/
theorem gluedLocalMinor_complex_eq_dlog
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    [Finite (RMLevelIndex (P.t cl) e_pol (r * r * n))]
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) e_pol (r * r * n))
    (τ : HilbertHalfSpace F) (hτ : New.LandsIn (X.ηU τ) (rmThetaOpen X 0))
    (hθ₀ : rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0 ≠ 0) :
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
    (rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0) ^ (Module.finrank ℚ F) *
      hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F)
        (rmCardInfinitePlace F) 1
        (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
            (Module.finrank ℚ F))).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
            (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
            ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤
              ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge (gluedLocalMinor X 0 m)))) =
    (RMChartMinorCtx.rmCoordSign F : ℂ) * (2 * Real.pi * Complex.I) ^ (Module.finrank ℚ F) *
      (rmThetaDualBasisMatrix (P.t cl) he).det *
      ∑' ν, (rmThetaRawJacDet (P.t cl) he hn hr m
        (zetaLevelComplex (P.t cl) e_pol n r)).coeff ν * eF ν.1 τ := by
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
  dsimp only
  rw [hodgeLinePowComplexEval_gluedLocalMinor X 0 m τ hτ]
  have hdet := det_fderiv_thetaRatio_eq_twoPiI_detDualBasis (P.t cl) he hn hr τ m hθ₀
  calc (rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0) ^ (Module.finrank ℚ F) *
        ((RMChartMinorCtx.rmCoordSign F : ℂ) *
          Matrix.det (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
            fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ (m k) z /
              rmLevelThetaCoord (P.t cl) e_pol n r τ 0 z) 0 (Pi.single (rmPlaceEquiv F i) 1)))
      = (RMChartMinorCtx.rmCoordSign F : ℂ) *
          ((rmLevelThetaCoord (P.t cl) e_pol n r τ 0 0) ^ (Module.finrank ℚ F) *
            Matrix.det (Matrix.of fun (i k : Fin (Module.finrank ℚ F)) ↦
              fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t cl) e_pol n r τ (m k) z /
                rmLevelThetaCoord (P.t cl) e_pol n r τ 0 z) 0 (Pi.single (rmPlaceEquiv F i) 1))) := by
          ring
    _ = (RMChartMinorCtx.rmCoordSign F : ℂ) * ((2 * Real.pi * Complex.I) ^ (Module.finrank ℚ F) *
          (rmThetaDualBasisMatrix (P.t cl) he).det *
          ∑' ν, (rmThetaRawJacDet (P.t cl) he hn hr m
            (zetaLevelComplex (P.t cl) e_pol n r)).coeff ν * eF ν.1 τ) := by rw [hdet]
    _ = (RMChartMinorCtx.rmCoordSign F : ℂ) * (2 * Real.pi * Complex.I) ^ (Module.finrank ℚ F) *
          (rmThetaDualBasisMatrix (P.t cl) he).det *
          ∑' ν, (rmThetaRawJacDet (P.t cl) he hn hr m
            (zetaLevelComplex (P.t cl) e_pol n r)).coeff ν * eF ν.1 τ := by ring

end ThetaCompat

section UnramifiedThetaCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Global tensor-power trivialisation `(ι_f^* (rmHodgeLine (U.G.X c)))^{⊗ N} ≅ 𝟙_{U_f}`
from `unramifiedPullbackHodgeThetaIso` and `ctx : RMThetaChartCtx (U.G.X c) ι_f`. -/
def formalHodgePowTriv_of_unramified_thetaCtx (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    {U_f : Scheme.{0}} (ι_unr : U_f ⟶ unramifiedCurve U c)
    {ι_f : U_f ⟶ (U.G.X c).U_ab.toScheme} (hfac : ι_unr ≫ unramifiedToUab U c = ι_f)
    (ctx : RMThetaChartCtx (U.G.X c) ι_f) :
    TauCeti.tensorPow ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine (U.G.X c))).obj
        (unramifiedHodgeThetaExp hg U c) ≅
      (𝟙_ U_f.Modules : U_f.Modules) :=
  let N := unramifiedHodgeThetaExp hg U c
  let L_θf := (InvertibleSheaf.pullback ι_f).obj (rmThetaNullLine (U.G.X c))
  let s_θ := RMChartMinorCtx.pullbackSectionTop ι_f (rmThetaNullLine (U.G.X c)) ⊤ (by simp)
    (thetaNullCoordSection (rmThetaNullProj (U.G.X c)) ctx.m₀)
  let e_θ : L_θf ≅ 𝟙_ (AlgebraicGeometry.InvertibleSheaf U_f) :=
    ObjectProperty.isoMk _
      (isoUnitOfGenerator L_θf.obj s_θ (formalThetaNull_nonvanishing_thetaCtx ctx)).symm
  let iso_inv : TauCeti.tensorPow
        ((InvertibleSheaf.pullback ι_f).obj (rmHodgeLine (U.G.X c))) N ≅
      𝟙_ (AlgebraicGeometry.InvertibleSheaf U_f) :=
    formalHodgePowThetaIso hg U c ι_unr hfac ≪≫
      TauCeti.tensorPowMapIso e_θ (2 * N) ≪≫
      TauCeti.tensorPowUnitIso (2 * N)
  (eqToIso (AlgebraicGeometry.InvertibleSheaf.tensorPow_obj _ N)).symm ≪≫
    (ObjectProperty.ι _).mapIso iso_inv

/-- Unramified-curve compatibility extending `RMThetaQExpCompat (U.G.X c) ctx` with
`ι_unr ≫ unramifiedToUab U c = ι_f`, a birational locus `B`, and `qExp_unr` on `p_u ⁻¹ᵁ rmThetaOpen`. -/
structure RMThetaUnrQExpCompat
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr]
    {ι_f : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ (U.G.X c).U_ab.toScheme}
    (ctx : RMThetaChartCtx (U.G.X c) ι_f)
    (compat : RMThetaQExpCompat (U.G.X c) ctx) where
  B : BirationalFiniteToAbelianData U c
  φ_O : U.S.OUnr →+* ℂ
  hφ_O : φ_O.comp U.S.toUnr = U.G.ιO
  γ_cusp : GL (Fin 2) F
  hγ_cusp : γ_cusp ∈ GL2Plus F
  hτ_cusp : ∀ τ : HilbertHalfSpace F, compat.τ_cusp τ = γ_cusp • τ
  ι_unr : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
      (FormalRingQ0Lat.augIdeal O_unr)).toScheme ⟶ unramifiedCurve U c
  hfac : ι_unr ≫ unramifiedToUab U c = ι_f
  qExp_unr :
    Γ(unramifiedCurve U c, (unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀) →+*
      FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr
  hq_pull_unr :
    ∀ a : Γ(unramifiedCurve U c, (unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀),
      (ι_unr.appLE ((unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀) ⊤ (by
        have h1 : ι_unr ⁻¹ᵁ ((unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀) =
            ι_f ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀ := by
          rw [← Scheme.Hom.comp_preimage]; exact congrArg (· ⁻¹ᵁ _) hfac
        rw [h1]; exact ctx.htop_Dθ)).hom a =
        puncturedFun (FormalRingQ0Lat L M_hi hL_hi U_grp hU hUL O_unr)
          (FormalRingQ0Lat.augIdeal O_unr) (qExp_unr a)
  hq_eval_unr :
    ∀ a : Γ(unramifiedCurve U c, (unramifiedToUab U c) ⁻¹ᵁ rmThetaOpen (U.G.X c) ctx.m₀),
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        ∀ (hτ_bir : B.H_bir (fun w ↦ ((γ_cusp • τ) w : ℂ)) ≠ 0),
          ∃ _hτ : New.LandsIn ((U.G.X c).ηU (γ_cusp • τ)) (rmThetaOpen (U.G.X c) ctx.m₀),
            QSeriesEvalP3 (TateCuspData.mapFormalQSeries compat.φ_unr (qExp_unr a).1.1) τ
              (ofSection a (.of ℂ) (liftComplexPtBir U c B φ_O hφ_O (γ_cusp • τ) hτ_bir))

end UnramifiedThetaCompat

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
