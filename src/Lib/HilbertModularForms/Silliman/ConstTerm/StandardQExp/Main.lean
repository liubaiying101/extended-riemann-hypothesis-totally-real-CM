module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.OrbitStdEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdHodgeCompare
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdQExpDef
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ComplexDlogBridge
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameKoecherHelpers
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# Standard-`∞` Formal `q`-Expansion Compatibility on `mkTrueSetup`

Exports the three standard-`∞` formal `q`-expansion fields of `S7AnalyticGlueBridgeData` on
`mkTrueSetup P p 𝔫`:
1. `stdM P p 𝔫 : NarrowClassGroup F → (FractionalIdeal (𝓞 F)⁰ F)ˣ` (from `StdThetaGeom`),
2. `stdQExpLinear hg P p 𝔫 : StdQExpLinear (mkTrueSetup P p 𝔫) 𝔫 pkgHT (stdM P p 𝔫)`
   (from `StdQExpDef`),
3. `hconv_std_compat hg P p 𝔫`: convergence of `mapFormalQSeries φO (stdQExpLinear hg P p 𝔫 q r c s₀)`
   to `fun τ ↦ twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c * evalHodgeRaw C k (liftSectionToHodgePowO ...) c τ)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing MonoidalCategory NumberField
  NumberField.InfinitePlace Over TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section ConvergenceHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma mapFracFormalQSeriesRing_ofLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂)
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    {φ : R →+* S} (hφ : Function.Injective φ) :
    letI : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₁ S) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M₂ S) := isDomain_formalQSeries
    ∀ x : FractionRing (FormalQSeries F M₁ R),
      mapFracFormalQSeriesRing M₂ hφ (formalQSeriesFracOfLe hM R x) =
        formalQSeriesFracOfLe hM S (mapFracFormalQSeriesRing M₁ hφ x) := by
  let _ : IsDomain (FormalQSeries F M₁ R) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₂ R) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₁ S) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₂ S) := isDomain_formalQSeries
  have heq : (mapFracFormalQSeriesRing M₂ hφ).comp (formalQSeriesFracOfLe hM R) =
      (formalQSeriesFracOfLe hM S).comp (mapFracFormalQSeriesRing M₁ hφ) :=
    IsFractionRing.ringHom_ext (A := FormalQSeries F M₁ R) fun q ↦ by
      simp only [RingHom.comp_apply, formalQSeriesFracOfLe_algebraMap,
        mapFracFormalQSeriesRing_algebraMap, mapFormalQSeries_ofLe]
  exact fun x ↦ RingHom.congr_fun heq x

private lemma formalQSeriesOfLe_ne_zero {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {R : Type*} [CommRing R]
    {q : FormalQSeries F M₁ R} (hq : q ≠ 0) : formalQSeriesOfLe hM R q ≠ 0 := by
  intro h0; apply hq; ext ν
  have hc := congrArg (fun f : FormalQSeries F M₂ R ↦ f.coeff ⟨ν.1, hM ν.2.1, ν.2.2⟩) h0
  classical
  change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then q.coeff ⟨ν.1, h, ν.2.2⟩ else 0) = 0 at hc
  rwa [dite_eq_left ν.2.1] at hc

private lemma landsIn_orbitK1_mobius_nhd {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g : GL (Fin 2) F} (hg_pos : g ∈ GL2Plus F) (W : (orbitK1μ M 𝔫 c₀).Opens)
    (τ₀ : HilbertHalfSpace F) (hτ₀ : LandsIn (orbitK1Pt M 𝔫 c₀ (g • τ₀)) W) :
    ∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
      z ∈ halfSpaceSet F ∧
        LandsIn (orbitK1Pt M 𝔫 c₀ (g • fun w ↦ UpperHalfPlane.ofComplex (z w))) W := by
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((g • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
  have hz₀ : z₀ ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
  have hcont : ContinuousAt mob z₀ := (analyticAt_gl2Plus_mobius hg_pos hz₀).continuousAt
  have hmob_of (z : InfinitePlace F → ℂ) :
      (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = g • fun w ↦ UpperHalfPlane.ofComplex (z w) :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
      ((g • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
  have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ₀ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
  have hmem : mob z₀ ∈ orbitK1HalfSpaceDomain M 𝔫 c₀ W :=
    ⟨fun w ↦ ((g • fun v ↦ UpperHalfPlane.ofComplex (z₀ v)) w).im_pos, by
      rw [hmob_of z₀, hz₀_of]; exact hτ₀⟩
  filter_upwards [isOpen_halfSpaceSet.mem_nhds hz₀,
    hcont.preimage_mem_nhds ((isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ W).mem_nhds hmem)] with z hz hΩ
  exact ⟨hz, by simpa only [hmob_of z] using hΩ.2⟩

private lemma landsIn_orbitBase_of_preimage {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) {τ : HilbertHalfSpace F}
    (h : LandsIn (orbitK1Pt M 𝔫 c₀ τ) ((orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)) :
    LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z := by
  have hm := landsIn_iff_mem.mp h
  change (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left (orbitK1Pt M 𝔫 c₀ τ specCPt) ∈ U_Z at hm
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, orbitK1ToBase_point] at hm
  exact landsIn_iff_mem.mpr hm

private lemma exists_std_good_tau_in_WK1 (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫; let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c
    let td := yOrbUnrStdTwistedQExp U 𝔫 o (1, q_c) (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫 U)
    ∃ τ₀ : HilbertHalfSpace F,
      stdThetaZeroFn P p 𝔫 c τ₀ ≠ 0 ∧ stdJacFn P p 𝔫 c τ₀ ≠ 0 ∧
        LandsIn (orbitK1Pt U.G 𝔫 (orbitBaseClass 𝔫 o) (stdCuspMat P p 𝔫 c • τ₀)) td.qd.ch.W_K1 := by
  intro U o q_c td
  let c₀ := orbitBaseClass 𝔫 o; let c_q := stdClass 𝔫 c; let g_std := stdCuspMat P p 𝔫 c
  have hg_pos : g_std ∈ GL2Plus F := inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ 1 q_c)
  let τ₁ : HilbertHalfSpace F := g_std⁻¹ • td.qd.ch.τ₀
  have hτ₁W : LandsIn (orbitK1Pt U.G 𝔫 c₀ (g_std • τ₁)) td.qd.ch.W_K1 := by
    rw [show g_std • τ₁ = td.qd.ch.τ₀ by dsimp [τ₁]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]]
    exact td.qd.ch.hW_K1_pt
  have hnhd := landsIn_orbitK1_mobius_nhd U.G 𝔫 c₀ hg_pos td.qd.ch.W_K1 τ₁ hτ₁W
  by_contra hno; push Not at hno
  let M_th := rmThetaQLattice (P.t c_q) (U.G.he c_q).2.1
    (mul_ne_zero (mul_ne_zero (U.G.hr c_q).pos.ne' (U.G.hr c_q).pos.ne') one_ne_zero)
  let _ : IsDomain (FormalQSeries F M_th ℂ) := isDomain_formalQSeries
  let q_θ := rmLevelThetaNullQSeries (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) 0
    (zetaLevelComplex (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q))
  let q_j := rmThetaRawJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
    (stdVoronoiMinor U c_q) (zetaLevelComplex (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q))
  have hconv : IsConvergentQSeries (q_θ * q_j)
      (fun τ ↦ stdThetaZeroFn P p 𝔫 c τ * stdJacFn P p 𝔫 c τ) :=
    hasSum_formalQSeries_mul (isConvergentQSeries_rmLevelThetaNull_zero U c_q)
      (isConvergentQSeries_rmThetaRawJacDet_tsum U c_q (stdVoronoiMinor U c_q))
  have hev0 : ∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₁ w : ℂ)),
      stdThetaZeroFn P p 𝔫 c (fun w ↦ UpperHalfPlane.ofComplex (z w)) *
        stdJacFn P p 𝔫 c (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0 := by
    filter_upwards [hnhd] with z ⟨_, hzW⟩
    by_cases hθ : stdThetaZeroFn P p 𝔫 c (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0
    · simp [hθ]
    · by_cases hj : stdJacFn P p 𝔫 c (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0
      · simp [hj]
      · exact absurd hzW (hno _ hθ hj)
  have h0 : q_θ * q_j = 0 := formalQSeries_eq_zero_of_isConvergentQSeries_nhd
    (RingHom.id ℂ).injective (by simpa [TateCuspData.mapFormalQSeries] using hconv) hev0
  exact mul_ne_zero (isUnit_rmLevelThetaNullQSeries_zero _ _ _ _ _).ne_zero
    (stdRawJacDet_complex_ne_zero P p 𝔫 c) h0

private lemma formalQSeries_ne_zero_nhd {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {q : FormalQSeries F M ℂ} {fq : HilbertHalfSpace F → ℂ} (hc : IsConvergentQSeries q fq)
    {τ₀ : HilbertHalfSpace F} (hne : fq τ₀ ≠ 0) :
    ∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
      fq (fun w ↦ UpperHalfPlane.ofComplex (z w)) ≠ 0 := by
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
  have hcont : ContinuousAt (fun z ↦ fq (fun w ↦ UpperHalfPlane.ofComplex (z w))) z₀ :=
    ((differentiableOn_of_isConvergentQSeries hc).continuousOn.continuousAt
      (isOpen_halfSpaceSet.mem_nhds fun w ↦ (τ₀ w).im_pos))
  have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ₀ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
  exact hcont.eventually_ne (by rwa [hz₀_of])

end ConvergenceHelpers

section MainTheorem

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Unconditional `hconv_std_compat` on `mkTrueSetup P p 𝔫`** for `S7AnalyticGlueBridgeData`. -/
theorem hconv_std_compat (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (p : ℕ)
    [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hpos : HPosProp F p 𝔫)
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
    (q : ℕ)
    (r : Fin (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫)).m)
    (s₀ : Γ((TauCeti.tensorPow (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫
        (trueCoverHodgeLinInput_trueSetup P p 𝔫)).Q.toPow.toQuot.ℒ_even q).obj ⊗
      (hodgeOfPkg (mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫
        (trueCoverHodgeLinInput_trueSetup P p 𝔫))).ℰ_O r, ⊤))
    (c : NarrowClassGroup F) :
    let U := mkTrueSetup P p 𝔫
    let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let pkgHT := mkTrueCoverHodgeThetaPackage_trueSetup hg P p 𝔫 H_lin
    let k : ℕ := 2 * (pkgHT.m * q + r.1) + 1
    let C := (evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding U 𝔫 pkgHT.Q.toPow.toQuot
      H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries φO (stdQExpLinear hg P p 𝔫 q r c s₀))
      (fun τ ↦ twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
        evalHodgeRaw C k
          (liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q r s₀) c τ)) := by
  intro U H_lin pkgHT k C
  let o := orbitIdxOfClass 𝔫 c; let q_c := orbitQOfClass 𝔫 c; let c₀ := orbitBaseClass 𝔫 o
  let c_q := stdClass 𝔫 c; let g := Module.finrank ℚ F; let g_std := stdCuspMat P p 𝔫 c
  let j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫 := (1, q_c)
  let cp := yOrbUnrStdCuspParams U 𝔫 o j
  let ref := yOrbUnrChartRefine U 𝔫 o j
  let td := yOrbUnrStdTwistedQExp U 𝔫 o j (primeToPNorm_dvd_orbitDGlob_trueSetup P p 𝔫 U)
  have hg_pos : g_std ∈ GL2Plus F := inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ 1 q_c)
  let s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤) :=
    liftSectionToHodgePowO (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ q r s₀
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace (yOrbUnr U 𝔫 o) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_yOrbUnr U 𝔫 o)
  let _ : Nonempty (stdMinorNvOpenY P p 𝔫 c) := nonempty_stdMinorNvOpenY P p 𝔫 c
  let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (stdM P p 𝔫 c) U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (stdM P p 𝔫 c) ℂ) := isDomain_formalQSeries
  -- Step 1: pick good `τ₀` and affine chart `U_Z` containing `orbitBasePt (g_std • τ₀)`.
  obtain ⟨τ₀, hθ₀, hjac₀, hτ₀W⟩ := exists_std_good_tau_in_WK1 P p 𝔫 c
  obtain ⟨U_Z, hU_Z, hτ₀Z⟩ := New.exists_isAffineOpen_landsIn (orbitBasePt U.G 𝔫 c₀ (g_std • τ₀))
  have _ : Nonempty U_Z := ⟨⟨_, landsIn_iff_mem.mp hτ₀Z⟩⟩
  -- Step 2: cleared-denominator evaluation of `f_s' := stdMinorCoordY P p 𝔫 c k s`.
  let f_s' := stdMinorCoordY P p 𝔫 c k s
  obtain ⟨N_f, D_f, hDf_ne, hq_f, fNf, fDf, hcNf, hcDf, hev_f⟩ :=
    yOrbUnr_open_cleared_denom U 𝔫 o hg_pos td φO hφO U_Z hU_Z (stdMinorNvOpenY P p 𝔫 c) f_s'
  -- Step 3: assemble convergent numerator/denominator on `stdM P p 𝔫 c`.
  let φO' : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ := φO
  let θ_C := TateCuspData.mapFormalQSeries φO' (stdThetaZeroHi P p 𝔫 c)
  let jac_C := TateCuspData.mapFormalQSeries φO' (stdRawJacHi P p 𝔫 c)
  have hθ_conv : IsConvergentQSeries θ_C (stdThetaZeroFn P p 𝔫 c) := by
    have hmap : θ_C = formalQSeriesOfLe ref.hM₀_le ℂ
        (formalQSeriesOfLe (rmThetaQLattice_le_rmLevelTorsionQLattice U c_q) ℂ
          (rmLevelThetaNullQSeries (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) 0
            (zetaLevelComplex (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q)))) := by
      dsimp only [θ_C, stdThetaZeroHi]
      rw [mapFormalQSeries_ofLe, mapFormalQSeries_ofLe, rmLevelThetaNullQSeries_map,
        stdZetaO_map_eq U c_q φO hφO]
    rw [hmap]
    exact OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _ (isConvergentQSeries_rmLevelThetaNull_zero U c_q))
  have hjac_conv : IsConvergentQSeries jac_C (stdJacFn P p 𝔫 c) := by
    have hmap : jac_C = formalQSeriesOfLe ref.hM₀_le ℂ
        (formalQSeriesOfLe (rmThetaQLattice_le_rmLevelTorsionQLattice U c_q) ℂ
          (rmThetaRawJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
            (stdVoronoiMinor U c_q) (zetaLevelComplex (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q)))) := by
      dsimp only [jac_C, stdRawJacHi]
      rw [mapFormalQSeries_ofLe, mapFormalQSeries_ofLe, rmThetaRawJacDet_map,
        stdZetaO_map_eq U c_q φO hφO]
    rw [hmap]
    exact OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _
        (isConvergentQSeries_rmThetaRawJacDet_tsum U c_q (stdVoronoiMinor U c_q)))
  have hθ_unit : IsUnit θ_C :=
    (((isUnit_rmLevelThetaNullQSeries_zero (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
      (stdZetaO U c_q)).map _).map _).map _
  let D_hi : FormalQSeries F (stdM P p 𝔫 c) ℂ := formalQSeriesOfLe ref.hM₁_le ℂ D_f
  let N_hi : FormalQSeries F (stdM P p 𝔫 c) ℂ := formalQSeriesOfLe ref.hM₁_le ℂ N_f
  let D_s : FormalQSeries F (stdM P p 𝔫 c) ℂ := D_hi * θ_C ^ (g * k)
  let N_s : FormalQSeries F (stdM P p 𝔫 c) ℂ :=
    FormalQSeries.constHom ((stdJacSign U c_q : ℂ) ^ k) * N_hi * jac_C ^ k
  let fD : HilbertHalfSpace F → ℂ := fun τ ↦ fDf τ * stdThetaZeroFn P p 𝔫 c τ ^ (g * k)
  let fN : HilbertHalfSpace F → ℂ := fun τ ↦
    (stdJacSign U c_q : ℂ) ^ k * fNf τ * stdJacFn P p 𝔫 c τ ^ k
  have hD_hi_ne : D_hi ≠ 0 := formalQSeriesOfLe_ne_zero ref.hM₁_le hDf_ne
  have hD_ne : D_s ≠ 0 := mul_ne_zero hD_hi_ne (hθ_unit.pow (g * k)).ne_zero
  have hD_conv : IsConvergentQSeries D_s fD :=
    hasSum_formalQSeries_mul (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _ hcDf)
      (isConvergentQSeries_pow hθ_conv (g * k))
  have hN_conv : IsConvergentQSeries N_s fN :=
    hasSum_formalQSeries_mul
      (hasSum_formalQSeries_mul (isConvergentQSeries_constHom _)
        (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe _ hcNf))
      (isConvergentQSeries_pow hjac_conv k)
  -- Step 4: algebraic identity `D_s * map φO q_ser = N_s`.
  let q_ser := stdQExpLinear hg P p 𝔫 q r c s₀
  have hofLe_rfl : formalQSeriesOfLe (le_rfl : (stdM P p 𝔫 c : FractionalIdeal (𝓞 F)⁰ F) ≤ _) ℂ
      (TateCuspData.mapFormalQSeries φO q_ser) = TateCuspData.mapFormalQSeries φO q_ser := by
    classical
    ext ν
    change (if h : ν.1 ∈ (stdM P p 𝔫 c : FractionalIdeal (𝓞 F)⁰ F) then _ else 0) = _
    exact dite_eq_left ν.2.1
  have hmul : D_s * formalQSeriesOfLe le_rfl ℂ (TateCuspData.mapFormalQSeries φO q_ser) = N_s := by
    rw [hofLe_rfl]
    apply IsFractionRing.injective (FormalQSeries F (stdM P p 𝔫 c) ℂ)
      (FractionRing (FormalQSeries F (stdM P p 𝔫 c) ℂ))
    have hspec := congrArg (mapFracFormalQSeriesRing (stdM P p 𝔫 c) (oUnr_hom_injective U φO'))
      (stdQExpHodgeLinear_spec hg P p 𝔫 k c s)
    rw [mapFracFormalQSeriesRing_algebraMap, map_mul, mapFracFormalQSeriesRing_algebraMap] at hspec
    have hΦ_f : mapFracFormalQSeriesRing (stdM P p 𝔫 c) (oUnr_hom_injective U φO')
        (formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField (stdMinorNvOpenY P p 𝔫 c)).hom f_s'))) =
        algebraMap _ _ N_hi / algebraMap _ _ D_hi := by
      rw [mapFracFormalQSeriesRing_ofLe ref.hM₁_le (oUnr_hom_injective U φO'), hq_f, map_div₀,
        formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]
    have hθ_rat : θ_C ^ (g * k) *
        TateCuspData.mapFormalQSeries φO' (stdRatioJacHi P p 𝔫 c ^ k) = jac_C ^ k := by
      rw [pow_mul, map_pow, ← mul_pow, ← map_pow, ← map_mul, stdThetaZeroHi_pow_mul_ratio]
    have hsgn : TateCuspData.mapFormalQSeries φO'
        (FormalQSeries.constHom (F := F) (M := stdM P p 𝔫 c) (stdJacSign U c_q : U.S.OUnr) ^ k) =
        FormalQSeries.constHom (F := F) (M := stdM P p 𝔫 c) ((stdJacSign U c_q : ℂ) ^ k) := by
      rw [map_pow, mapFormalQSeries_constHom_eq, map_intCast, map_pow]
    have hD_K_ne : algebraMap (FormalQSeries F (stdM P p 𝔫 c) ℂ)
        (FractionRing (FormalQSeries F (stdM P p 𝔫 c) ℂ)) D_hi ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD_hi_ne
    change algebraMap _ _ (D_hi * θ_C ^ (g * k) *
      TateCuspData.mapFormalQSeries φO' (stdQExpHodgeLinear hg P p 𝔫 k c s)) = algebraMap _ _ N_s
    have halg : ∀ {K : Type} [Field K] {d t sg r n j : K},
        d ≠ 0 → t * r = j → d * t * (sg * r * (n / d)) = sg * n * j := by
      intro K _ d t sg r n j hd htr; rw [← htr]; field_simp
    rw [map_mul, map_mul, hspec, hΦ_f, map_mul, hsgn, map_mul]
    dsimp only [N_s]
    rw [map_mul, map_mul]
    exact halg hD_K_ne (by rw [← map_mul, hθ_rat])
  -- Step 5: analytic modular-form property of `F_mod := normFactor • ofComponents (evalHodgeRaw C k s)`.
  have hgam : ∀ cl, ∀ γ ∈ Gamma P 𝔫 cl,
      slash (k : ℤ) γ (evalHodgeRaw C k s cl) = evalHodgeRaw C k s cl := by
    intro cl γ hγ
    have h1 : slash (k : ℤ) γ (twoPiIPow F (-(k : ℤ)) • evalHodgeRaw C k s cl) =
        twoPiIPow F (-(k : ℤ)) • evalHodgeRaw C k s cl :=
      anOOfLift_gamma (hodgeOfPkg pkgHT) pkgHT.Q.hπ_over pkgHT.eℒ pkgHT.heℒ C q r s₀ cl γ hγ
    have h1' : twoPiIPow F (-(k : ℤ)) • slash (k : ℤ) γ (evalHodgeRaw C k s cl) =
        twoPiIPow F (-(k : ℤ)) • evalHodgeRaw C k s cl :=
      ((slashLinear (k : ℤ) γ).map_smul (twoPiIPow F (-(k : ℤ)))
        (evalHodgeRaw C k s cl)).symm.trans h1
    exact funext fun τ ↦ mul_left_cancel₀ (twoPiIPow_ne_zero F _) (congrFun h1' τ)
  have hhol : ∀ cl, IsHolomorphic (evalHodgeRaw C k s cl) := evalHodgeRaw_holo C k s
  let F_mod : AdelicFn F := normFactor P (k : ℤ) c • ofComponents P (k : ℤ) 𝔫 (evalHodgeRaw C k s)
  have hF_mod : F_mod ∈ ModularForms (k : ℤ) (K1 𝔫) :=
    (ModularForms (k : ℤ) (K1 𝔫)).smul_mem _
      (ofComponents_mem_ModularForms P hgam hhol
        fun cl ↦ koecher_isBigO_slash_of_Gamma hg P (hhol cl) (hgam cl))
  have hF_eq (τ : HilbertHalfSpace F) :
      F_mod τ (componentRep P c) = normFactor P (k : ℤ) c * evalHodgeRaw C k s c τ := by
    change normFactor P (k : ℤ) c *
      component P c (ofComponents P (k : ℤ) 𝔫 (evalHodgeRaw C k s)) τ = _
    rw [congrFun (component_ofComponents P hgam c) τ]
  -- Step 6: verify pointwise cleared-denominator identity on a neighborhood of `τ₀`.
  have hnhd_W := landsIn_orbitK1_mobius_nhd U.G 𝔫 c₀ hg_pos td.qd.ch.W_K1 τ₀ hτ₀W
  have hnhd_Z := landsIn_orbitK1_mobius_nhd U.G 𝔫 c₀ hg_pos
    ((orbitK1ToBase U.G 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z) τ₀
    (landsIn_orbitK1ToBase_preimage U.G 𝔫 c₀ U_Z hτ₀Z)
  have hnhd_θ := formalQSeries_ne_zero_nhd hθ_conv hθ₀
  have hnhd_j := formalQSeries_ne_zero_nhd hjac_conv hjac₀
  have hev : ∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
      let τ := fun w ↦ UpperHalfPlane.ofComplex (z w)
      fD τ * (twoPiIPow F (-(k : ℤ)) * F_mod τ (componentRep P c)) = fN τ := by
    filter_upwards [hnhd_W, hnhd_Z, hnhd_θ, hnhd_j] with z ⟨_, hzW⟩ ⟨_, hzZ_pre⟩ hzθ hzj
    let τ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    have hzZ : LandsIn (orbitBasePt U.G 𝔫 c₀ (g_std • τ)) U_Z :=
      landsIn_orbitBase_of_preimage U.G 𝔫 c₀ U_Z hzZ_pre
    have hz_nv : LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g_std • τ)) (stdMinorNvOpenY P p 𝔫 c) := by
      rw [← stdThetaLiftPt_comp_toY P p 𝔫 c φO hφO τ hzθ]
      intro w hw
      exact ⟨stdThetaLiftPt P p 𝔫 c φO hφO τ hzθ w,
        landsIn_stdMinorNvOpen_of_ne_zero P p 𝔫 c φO hφO τ hzθ hzj hw, rfl⟩
    have hdlog := std_evalHodgeRaw_dlog_formula hg P p 𝔫 hpos pkgHT.Q.toPow.toQuot
      pkgHT.m pkgHT.hm φO hφO k s c τ hzθ hzj
    have hfv := hev_f τ hzW hzZ hz_nv
    change fDf τ * stdThetaZeroFn P p 𝔫 c τ ^ (g * k) *
        (twoPiIPow F (-(k : ℤ)) * F_mod τ (componentRep P c)) =
      (stdJacSign U c_q : ℂ) ^ k * fNf τ * stdJacFn P p 𝔫 c τ ^ k
    rw [hF_eq τ]
    linear_combination fDf τ * hdlog + (stdJacSign U c_q : ℂ) ^ k * stdJacFn P p 𝔫 c τ ^ k * hfv
  have hconv0 := isConvergentQSeries_of_cleared_denom_modularForm le_rfl φO hF_mod
    (g₀ := componentRep P c) q_ser hD_ne hD_conv hN_conv hmul hev
  simpa only [hF_eq] using hconv0

end MainTheorem

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
