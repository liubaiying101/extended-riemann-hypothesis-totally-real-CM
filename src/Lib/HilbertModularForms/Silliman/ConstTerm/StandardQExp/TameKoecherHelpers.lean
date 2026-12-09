module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.JacobianQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameChartEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameGoingDown
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinor
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherConst
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherLocalCoord
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherPull
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelSegreCoords
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs
import TauCeti.FieldTheory.IsAlgClosed.Embedding

/-!
# Helpers for the Standard-`∞` Koecher Unit (`TameKoecherHelpers`)

Provides:
- `exists_oUnr_complex_embedding`: lightweight existence of `φO : U.S.OUnr →+* ℂ` extending `U.G.ιO`.
- `rmThetaQLattice_le_rmLevelTorsionQLattice`, `mapFormalQSeries_ofLe`, `mapFormalQSeries_constHom_eq`.
- `isConvergentQSeries_rmLevelThetaNull_zero`, `isConvergentQSeries_rmThetaRawJacDet_tsum`.
- `isIntegral_unramifiedCurve_of_hg`, `landsIn_rmThetaOpen_of_ne_zero`, `exists_good_tau_tame`.
- `IsMinorCoordAnalytic`: analytic evaluation predicate for `exists_localPowCoord_unr` at `m₀ = 0`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped Cardinal nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section ComplexEmbeddingLight

private lemma cardinal_adicCompletion_le_cont (R : Type) [CommRing R] [Countable R] (I : Ideal R) :
    #(AdicCompletion I R) ≤ Cardinal.continuum := by
  have hinj : Function.Injective (fun (x : AdicCompletion I R) (n : ℕ) ↦ x.val n) :=
    fun _ _ hxy ↦ Subtype.ext (funext (congrFun hxy))
  refine (Cardinal.mk_le_of_injective hinj).trans ?_
  rw [Cardinal.mk_pi]
  refine (Cardinal.prod_le_prod _ (fun _ ↦ Cardinal.aleph0) fun n ↦ by
    have : Countable (R ⧸ (I ^ n • ⊤ : Submodule R R)) := Quotient.countable
    exact Cardinal.mk_le_aleph0).trans ?_
  rw [Cardinal.prod_const, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.aleph0_power_aleph0]

private lemma cardinal_fracRing_le_cont (R : Type) [CommRing R] (hR : #R ≤ Cardinal.continuum) :
    #(FractionRing R) ≤ Cardinal.continuum := by
  have hsurj : Function.Surjective (fun p : R × R⁰ ↦ IsLocalization.mk' (FractionRing R) p.1 p.2) :=
    IsLocalization.mk'_surjective R⁰
  refine (Cardinal.mk_le_of_surjective hsurj).trans ?_
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' hR (hR.trans' (Cardinal.mk_subtype_le _))).trans
    (Cardinal.mul_eq_self Cardinal.aleph0_le_continuum).le

private lemma countable_cycAway_light (N m : ℕ) : Countable (CycAway N m) := by
  let R := 𝓞 (CyclotomicField N ℚ)
  exact (IsLocalization.mk'_surjective (M := Submonoid.powers (m : R))
    (S := Localization.Away (m : R))).countable

private lemma countable_loc_atPrime {R : Type} [CommRing R] [Countable R]
    (𝔭 : Ideal R) [𝔭.IsPrime] : Countable (Localization.AtPrime 𝔭) :=
  (IsLocalization.mk'_surjective (M := 𝔭.primeCompl) (S := Localization.AtPrime 𝔭)).countable

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Existence of a complex embedding `φO : U.S.OUnr →+* ℂ` extending `U.G.ιO`. -/
theorem exists_oUnr_complex_embedding (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    ∃ φO : U.S.OUnr →+* ℂ, φO.comp U.S.toUnr = U.G.ιO := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let f : U.G.OGlob →+* FractionRing U.S.OUnr :=
    (algebraMap U.S.OUnr (FractionRing U.S.OUnr)).comp U.S.toUnr
  have hf : Function.Injective f :=
    (IsFractionRing.injective U.S.OUnr (FractionRing U.S.OUnr)).comp U.S.toUnr_injective
  have _ : Countable U.G.OGlob := countable_cycAway_light (U.G.M_glob * m_aux) (U.G.M_glob * m_aux)
  have _ : Countable U.S.RLoc := countable_loc_atPrime U.S.𝔭
  have hcard : #(FractionRing U.S.OUnr) ≤ Cardinal.continuum :=
    cardinal_fracRing_le_cont U.S.OUnr
      (cardinal_adicCompletion_le_cont U.S.RLoc (maximalIdeal U.S.RLoc))
  obtain ⟨φ, -, hcomp⟩ := TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le
    (Cardinal.mk_complex.symm ▸ Cardinal.aleph0_lt_continuum) hf U.G.hιO
    (by rw [Cardinal.mk_complex]; exact Cardinal.lift_le.2 hcard)
  exact ⟨φ.comp (algebraMap U.S.OUnr (FractionRing U.S.OUnr)), hcomp⟩

end ComplexEmbeddingLight

section KoecherHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma mapFormalQSeries_ofLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : FormalQSeries F M₁ R) :
    TateCuspData.mapFormalQSeries φ (formalQSeriesOfLe hM R f) =
      formalQSeriesOfLe hM S (TateCuspData.mapFormalQSeries φ f) := by
  classical
  ext ν
  change φ (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then φ (f.coeff ⟨ν.1, h, ν.2.2⟩) else 0
  split_ifs <;> [rfl; exact map_zero φ]

lemma mapFormalQSeries_constHom_eq {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) :
    TateCuspData.mapFormalQSeries (M := M) φ (FormalQSeries.constHom a) =
      FormalQSeries.constHom (φ a) := by
  classical
  ext ν
  change φ (if ν = PosSupport.zero M then a else 0) =
    if ν = PosSupport.zero M then φ a else 0
  split_ifs <;> [rfl; exact map_zero φ]

lemma rmThetaQLattice_le_rmLevelTorsionQLattice (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    (rmThetaQLattice (P.t c) (U.G.he c).2.1
      (mul_ne_zero (mul_ne_zero (U.G.hr c).pos.ne' (U.G.hr c).pos.ne') one_ne_zero) :
      FractionalIdeal (𝓞 F)⁰ F) ≤
      rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) :=
  (rmThetaQLattice_le_rmAugQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c)).trans
    (rmAugQLattice_le_rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c))

lemma isConvergentQSeries_rmLevelThetaNull_zero (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    IsConvergentQSeries
      (rmLevelThetaNullQSeries (P.t c) (U.G.he c) odd_one (U.G.hr c) 0
        (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c)))
      (fun τ ↦ rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ 0 0) :=
  fun τ ↦ qSeriesEvalP3_rmLevelThetaNull (P.t c) (U.G.he c) odd_one (U.G.hr c) τ 0

lemma isConvergentQSeries_rmThetaRawJacDet_tsum (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) :
    IsConvergentQSeries
      (rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m
        (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c)))
      (fun τ ↦ ∑' ν, (rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) m
        (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c))).coeff ν * eF ν.1 τ) := by
  intro τ
  have h := qSeriesEvalP3_rmThetaRawJacDet (P.t c) (U.G.he c) odd_one (U.G.hr c) τ m
  exact ⟨h.1, h.2.summable.hasSum⟩

lemma isIntegral_unramifiedCurve_of_hg (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (unramifiedCurve U c) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  have hmem := specialFiberImage_mem_U_tame_unr U hg c
  rw [← unramifiedToYTame_opensRange U c] at hmem
  obtain ⟨η, -⟩ := hmem
  have _ : Nonempty (unramifiedCurve U c) := ⟨η⟩
  exact isIntegral_of_isOpenImmersion (unramifiedToYTame U c)

lemma landsIn_rmThetaOpen_of_ne_zero (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F)
    (hθ : rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ 0 0 ≠ 0) :
    New.LandsIn ((U.G.X c).ηU τ) (rmThetaOpen (U.G.X c) 0) :=
  ((rmThetaNull_isHomogeneousCoords (U.G.X c) τ).landsIn_iff_isUnit 0).mpr hθ.isUnit

lemma exists_good_tau_tame (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F)
    (B : BirationalFiniteToAbelianData U c) :
    ∃ τ₀ : HilbertHalfSpace F,
      B.H_bir (fun w ↦ (τ₀ w : ℂ)) ≠ 0 ∧
      rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ₀ 0 0 ≠ 0 ∧
      New.LandsIn ((tameGlobalSetupOfSetup U c).C_aug.point τ₀).left
        (tameChartSegreOpen U hg c) := by
  let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : Fintype (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) := U.G.instFin1 c
  let _ : Fintype (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c ^ U.G.i c * (U.G.r c * U.G.r c * 1))) :=
    U.G.instFin2 c
  let Gc := tameGlobalSetupOfSetup U c
  let cd := canonYTamePkgCuspData U hg c
  let H : HilbertHalfSpace F → ℂ := fun τ ↦ B.H_bir (fun w ↦ (τ w : ℂ))
  have hH_hol : IsHolomorphic H := fun z hz ↦ by
    have hev : (fun x ↦ B.H_bir x) =ᶠ[𝓝 z] (fun x ↦ H (fun w ↦ UpperHalfPlane.ofComplex (x w))) :=
      Filter.eventually_of_mem (isOpen_halfSpaceSet.mem_nhds hz) fun x hx ↦ by
        change B.H_bir x = B.H_bir (fun w ↦ ((UpperHalfPlane.ofComplex (x w) : UpperHalfPlane) : ℂ))
        congr 1; funext w
        exact congrArg (fun u : UpperHalfPlane ↦ (u : ℂ))
          (UpperHalfPlane.ofComplex_apply_of_im_pos (hx w)).symm
    exact ((B.hH_an z hz).congr hev).differentiableAt.differentiableWithinAt
  let θ₀ : HilbertHalfSpace F → ℂ := fun τ ↦ rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ 0 0
  have hθ_conv := isConvergentQSeries_rmLevelThetaNull_zero U c
  have hθ_hol : IsHolomorphic θ₀ := differentiableOn_of_isConvergentQSeries hθ_conv
  have hθ_ne : ∃ τ, θ₀ τ ≠ 0 := by
    by_contra hall; push Not at hall
    have hθ_conv0 : IsConvergentQSeries
        (rmLevelThetaNullQSeries (P.t c) (U.G.he c) odd_one (U.G.hr c) 0
          (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c))) 0 := fun τ ↦ by
      have hτ := hθ_conv τ
      have h2 : HasSum _ (θ₀ τ) := hτ.2
      rw [hall τ] at h2
      exact ⟨hτ.1, h2⟩
    let M_th := rmThetaQLattice (P.t c) (U.G.he c).2.1
      (mul_ne_zero (mul_ne_zero (U.G.hr c).pos.ne' (U.G.hr c).pos.ne') one_ne_zero)
    let _ : IsDomain (FormalQSeries F M_th ℂ) := isDomain_formalQSeries
    exact (isUnit_rmLevelThetaNullQSeries_zero (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c))).ne_zero
      (formalQSeries_eq_zero_of_isConvergentQSeries_zero hθ_conv0)
  let S : HilbertHalfSpace F → ℂ :=
    segreFval (P.t c) (U.G.e c) 1 (U.G.r c) (U.G.i c) cd.dQ.b₀
  let ζ₁ := zetaLevelTorsionComplex (P.t c) (U.G.e c) 1 (U.G.r c) (U.G.i c)
  let ζ_T := zetaLevelComplex (P.t c) (U.G.e c) 1 (U.G.r c)
  have hζ₁_pow : ζ₁ ^ Nat.card (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c ^ U.G.i c * (U.G.r c * U.G.r c * 1))) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]; dsimp only [ζ₁, zetaLevelTorsionComplex]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.exp_two_pi_mul_I]
  have hζT_pow : ζ_T ^ Nat.card (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1)) = 1 := by
    apply Units.ext; rw [Units.val_pow_eq_pow_val, Units.val_one]; dsimp only [ζ_T, zetaLevelComplex]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.exp_two_pi_mul_I]
  have hS_hol : IsHolomorphic S :=
    differentiableOn_of_isConvergentQSeries
      (isConvergentQSeries_segreNum (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
        (ιO := RingHom.id ℂ) (ζ₁ := ζ₁) (ζ_T := ζ_T) rfl rfl hζ₁_pow hζT_pow cd.dQ.b₀)
  have hS_wit : S cd.dQ.τ_wit ≠ 0 :=
    (((isHomogeneousCoords_segreFval (U.G.he c) odd_one (U.G.hr c) (U.G.i c) Gc.C_aug
      cd.dQ.τ_wit).landsIn_iff_isUnit cd.dQ.b₀).mp cd.dQ.hτ_wit).ne_zero
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have h1 : (⟨H, hH_hol⟩ : HolomorphicHalfSpaceRing F) ≠ 0 := fun h0 ↦
    B.hH_τ₀ (congrArg (fun x : HolomorphicHalfSpaceRing F ↦ x.1 (U.G.X c).τ₀) h0)
  have h2 : (⟨θ₀, hθ_hol⟩ : HolomorphicHalfSpaceRing F) ≠ 0 := fun h0 ↦ by
    obtain ⟨τ, hτ⟩ := hθ_ne
    exact hτ (congrArg (fun x : HolomorphicHalfSpaceRing F ↦ x.1 τ) h0)
  have h3 : (⟨S, hS_hol⟩ : HolomorphicHalfSpaceRing F) ≠ 0 := fun h0 ↦
    hS_wit (congrArg (fun x : HolomorphicHalfSpaceRing F ↦ x.1 cd.dQ.τ_wit) h0)
  have hprod : (⟨H, hH_hol⟩ : HolomorphicHalfSpaceRing F) * ⟨θ₀, hθ_hol⟩ * ⟨S, hS_hol⟩ ≠ 0 :=
    mul_ne_zero (mul_ne_zero h1 h2) h3
  have hex : ∃ τ₀ : HilbertHalfSpace F, H τ₀ * θ₀ τ₀ * S τ₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hprod (Subtype.ext (funext hall))
  obtain ⟨τ₀, hτ₀⟩ := hex
  exact ⟨τ₀, left_ne_zero_of_mul (left_ne_zero_of_mul hτ₀),
    right_ne_zero_of_mul (left_ne_zero_of_mul hτ₀),
    ((isHomogeneousCoords_segreFval (U.G.he c) odd_one (U.G.hr c) (U.G.i c) Gc.C_aug
      τ₀).landsIn_iff_isUnit cd.dQ.b₀).mpr (right_ne_zero_of_mul hτ₀).isUnit⟩

/-- Analytic evaluation condition satisfied by the local coordinate `g_m` produced by
`exists_localPowCoord_unr` at `m₀ = 0`. -/
def IsMinorCoordAnalytic (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (g_m : Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0)) : Prop :=
  ∀ (τ : HilbertHalfSpace F) (hτ : New.LandsIn ((U.G.X c).ηU τ) (rmThetaOpen (U.G.X c) 0))
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ),
    let X := U.G.X c
    let N := unramifiedHodgeThetaExp hg U c
    let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
    have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
    let eval_m : ℂ :=
      hodgeLinePowComplexEval (X.u τ) (rmZeroSectionEq X τ)
        (Module.finrank ℚ F) (rmCardInfinitePlace F) 1
        (((ρ_ (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
            (Module.finrank ℚ F))).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso X.U_ab.toScheme (rmAbelianScheme X)
            (Module.finrank ℚ F) ℂ (X.ηU τ)).hom.app ⊤
            ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤
              ((landsIn_iff_preimage_eq_top_gen _ _).mp hτ).ge
              (gluedLocalMinor X 0 m))))
    PointFn.ofSection g_m (.of ℂ) q_unr *
        rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ 0 0 ^ (2 * N) =
      kConstRatioUnrAt hg U c q_unr τ hq_ab * eval_m ^ N

end KoecherHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
