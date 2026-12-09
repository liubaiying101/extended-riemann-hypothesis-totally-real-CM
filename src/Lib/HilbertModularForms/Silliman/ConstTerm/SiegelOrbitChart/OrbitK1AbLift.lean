module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.CanonCuspChartComp
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.OrbitK1AbGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioFormsB
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGen
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.LevelSepPoint
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing NumberField
  TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New New.LineBundle New.PointFn New.ProjSpace
open scoped Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section AbLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma cleared_ratio_eval_eq {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M ℂ}
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (tb : ThetaRatioBData P M M_core c_star B_ℂ qExpB)
    {b_num b_den : B_ℂ} {N_m D_m : FormalQSeries F M ℂ} {fN_m fD_m : HilbertHalfSpace F → ℂ}
    (hcN : IsConvergentQSeries N_m fN_m) (hcD : IsConvergentQSeries D_m fD_m)
    (hcleared : qExpB b_num * D_m = qExpB b_den * N_m)
    {τ : HilbertHalfSpace F} (hτ : tb.Δ₀_Fn τ ≠ 0) :
    tb.η₀ τ hτ b_num * fD_m τ = tb.η₀ τ hτ b_den * fN_m τ := by
  obtain ⟨Q_n, hQn, hQn_ev⟩ := tb.hη₀_poly b_num
  obtain ⟨Q_d, hQd, hQd_ev⟩ := tb.hη₀_poly b_den
  have hcn := cleared_aeval_eq_homogEval hqExpB_alg tb.hqExp_gen Q_n
  have hcd := cleared_aeval_eq_homogEval hqExpB_alg tb.hqExp_gen Q_d
  rw [hQn] at hcn; rw [hQd] at hcd
  let H_n := homogEval (FormalQSeries.constHom : ℂ →+* FormalQSeries F M ℂ) Q_n.totalDegree
    tb.Δ₀_S tb.N'_S Q_n
  let H_d := homogEval (FormalQSeries.constHom : ℂ →+* FormalQSeries F M ℂ) Q_d.totalDegree
    tb.Δ₀_S tb.N'_S Q_d
  let fH_n (τ' : HilbertHalfSpace F) : ℂ :=
    homogEval (RingHom.id ℂ) Q_n.totalDegree (tb.Δ₀_Fn τ') (fun k ↦ tb.N'_Fn k τ') Q_n
  let fH_d (τ' : HilbertHalfSpace F) : ℂ :=
    homogEval (RingHom.id ℂ) Q_d.totalDegree (tb.Δ₀_Fn τ') (fun k ↦ tb.N'_Fn k τ') Q_d
  have hS_eq : (H_n * tb.Δ₀_S ^ Q_d.totalDegree) * D_m =
      (H_d * tb.Δ₀_S ^ Q_n.totalDegree) * N_m := by
    calc (H_n * tb.Δ₀_S ^ Q_d.totalDegree) * D_m
        = (tb.Δ₀_S ^ Q_n.totalDegree * tb.Δ₀_S ^ Q_d.totalDegree) * (qExpB b_num * D_m) := by
          dsimp only [H_n]; rw [← hcn]; ring
      _ = (tb.Δ₀_S ^ Q_n.totalDegree * tb.Δ₀_S ^ Q_d.totalDegree) * (qExpB b_den * N_m) := by
          rw [hcleared]
      _ = (H_d * tb.Δ₀_S ^ Q_n.totalDegree) * N_m := by
          dsimp only [H_d]; rw [← hcd]; ring
  have hcL := hasSum_formalQSeries_mul (hasSum_formalQSeries_mul
    (isConvergentQSeries_homogEval_constHom Q_n.totalDegree tb.hΔ₀_conv tb.hN'_conv Q_n)
    (isConvergentQSeries_pow tb.hΔ₀_conv Q_d.totalDegree)) hcD
  have hcR := hasSum_formalQSeries_mul (hasSum_formalQSeries_mul
    (isConvergentQSeries_homogEval_constHom Q_d.totalDegree tb.hΔ₀_conv tb.hN'_conv Q_d)
    (isConvergentQSeries_pow tb.hΔ₀_conv Q_n.totalDegree)) hcN
  rw [hS_eq] at hcL
  have hfn_eq := (hcL τ).2.unique (hcR τ).2
  have hHn : fH_n τ = tb.Δ₀_Fn τ ^ Q_n.totalDegree * tb.η₀ τ hτ b_num := by
    dsimp only [fH_n]; rw [hQn_ev τ hτ]
    exact homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hτ (fun k ↦ tb.N'_Fn k τ) (Q := Q_n) le_rfl
  have hHd : fH_d τ = tb.Δ₀_Fn τ ^ Q_d.totalDegree * tb.η₀ τ hτ b_den := by
    dsimp only [fH_d]; rw [hQd_ev τ hτ]
    exact homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hτ (fun k ↦ tb.N'_Fn k τ) (Q := Q_d) le_rfl
  change fH_n τ * tb.Δ₀_Fn τ ^ Q_d.totalDegree * fD_m τ =
      fH_d τ * tb.Δ₀_Fn τ ^ Q_n.totalDegree * fN_m τ at hfn_eq
  rw [hHn, hHd] at hfn_eq
  have hpow_ne : tb.Δ₀_Fn τ ^ Q_n.totalDegree * tb.Δ₀_Fn τ ^ Q_d.totalDegree ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hτ) (pow_ne_zero _ hτ)
  exact mul_left_cancel₀ hpow_ne (by linear_combination hfn_eq)

def chartQSeriesHomℂ {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ) :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    (ℂ ⊗[O'] Γ(Y, D.W)) →+* FormalQSeries F D.M_hi ℂ :=
  letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  { toFun := fun b ↦ (chartQExpℂ D φ b).1.1
    map_one' := by rw [(chartQExpℂ D φ).map_one]; rfl
    map_mul' := fun x y ↦ by rw [(chartQExpℂ D φ).map_mul]; rfl
    map_zero' := by rw [(chartQExpℂ D φ).map_zero]; rfl
    map_add' := fun x y ↦ by rw [(chartQExpℂ D φ).map_add]; rfl }

private abbrev abThetaFn (U : S7CommonUnramifiedSetup P p m_aux hpm) (c_star : NarrowClassGroup F)
    (τ : HilbertHalfSpace F) (ω : OrbitΩ U.G c_star) (s : OrbitT U.G c_star) : ℂ :=
  rmLevelScaleFactor (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) (U.G.i c_star) ω τ *
    rmLevelThetaCoord (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) τ s
      (rmLevelLift (P.t c_star) (U.G.e c_star) (U.G.r c_star ^ U.G.i c_star *
        (U.G.r c_star * U.G.r c_star * 1)) τ ω)

private lemma hmf_rel_ab_aux (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 c₀ g_q} (ch : OrbitK1ChartData U.G 𝔫 c₀)
    {M_core : (Ideal (𝓞 F))⁰}
    (j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫)
    (mf : OrbitK1ModFormData U 𝔫 c₀ ch cp M_core (orbitClass 𝔫 c₀ j.2))
    (fg : OrbitΩ U.G (orbitClass 𝔫 c₀ j.2) → OrbitT U.G (orbitClass 𝔫 c₀ j.2))
    (hg_eq : g_q = (orbitElem U.G 𝔫 c₀ j.1 j.2)⁻¹)
    (τ : HilbertHalfSpace F) :
    mf.numFn (.ab j fg) τ * (∏ ω, abThetaFn U (orbitClass 𝔫 c₀ j.2) τ ω ((ch.uab j).s₀ ω)) =
      mf.denFn (.ab j fg) τ * (∏ ω, abThetaFn U (orbitClass 𝔫 c₀ j.2) τ ω (fg ω)) := by
  let c_star := orbitClass 𝔫 c₀ j.2
  let θ := abThetaFn U c_star
  classical
  let s₀ := (ch.uab j).s₀
  have hθ_an (ω s) : AnalyticOnNhd ℂ (fun z ↦ θ (fun w ↦ UpperHalfPlane.ofComplex (z w)) ω s)
      (halfSpaceSet F) := fun z hz ↦
    rmLevelScaleFactor_mul_analyticAt_tau (P.t c_star) (U.G.he c_star) one_ne_zero
      (U.G.i c_star) ω s hz
  let Φ : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    let τ' := fun w ↦ UpperHalfPlane.ofComplex (z w)
    mf.numFn (.ab j fg) τ' * (∏ ω, θ τ' ω (s₀ ω)) -
      mf.denFn (.ab j fg) τ' * (∏ ω, θ τ' ω (fg ω))
  have hΦ_an : AnalyticOnNhd ℂ Φ (halfSpaceSet F) := fun z hz ↦ by
    have hna : AnalyticAt ℂ (fun w ↦ mf.numFn (.ab j fg) (fun v ↦ UpperHalfPlane.ofComplex (w v))) z :=
      (mf.hnum_mod (.ab j fg)).1.analyticAt_of_finiteDimensional (isOpen_halfSpaceSet.mem_nhds hz)
    have hda : AnalyticAt ℂ (fun w ↦ mf.denFn (.ab j fg) (fun v ↦ UpperHalfPlane.ofComplex (w v))) z :=
      (mf.hden_mod (.ab j fg)).1.analyticAt_of_finiteDimensional (isOpen_halfSpaceSet.mem_nhds hz)
    have hp1 : AnalyticAt ℂ (fun z ↦ ∏ ω, θ (fun w ↦ UpperHalfPlane.ofComplex (z w)) ω (s₀ ω)) z :=
      (Finset.analyticAt_prod Finset.univ fun ω _ ↦ hθ_an ω (s₀ ω) z hz).congr
        (Filter.Eventually.of_forall fun w ↦ by simp [Finset.prod_apply])
    have hp2 : AnalyticAt ℂ (fun z ↦ ∏ ω, θ (fun w ↦ UpperHalfPlane.ofComplex (z w)) ω (fg ω)) z :=
      (Finset.analyticAt_prod Finset.univ fun ω _ ↦ hθ_an ω (fg ω) z hz).congr
        (Filter.Eventually.of_forall fun w ↦ by simp [Finset.prod_apply])
    exact (hna.mul hp1).sub (hda.mul hp2)
  let τ_g : HilbertHalfSpace F := g_q⁻¹ • ch.τ₀
  have hgtg : g_q • τ_g = ch.τ₀ := by dsimp only [τ_g]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hmob_eq : mob (fun w ↦ (τ_g w : ℂ)) = fun w ↦ (ch.τ₀ w : ℂ) := by
    ext w; dsimp only [mob]
    rw [show (fun v ↦ UpperHalfPlane.ofComplex (τ_g v : ℂ)) = τ_g from
      funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ_g v).im_pos, hgtg]
  have hev : Φ =ᶠ[𝓝 (fun w ↦ (τ_g w : ℂ))] 0 := by
    filter_upwards [(analyticAt_gl2Plus_mobius hg_pos
      (fun w ↦ (τ_g w).im_pos)).continuousAt.eventually
      (hmob_eq.symm ▸ ch.hW_K1_nhd ch.τ₀ ch.hW_K1_pt)] with z hz
    have hz' : LandsIn ((orbitK1Closure U.G 𝔫 c₀ (muLine P 𝔫)).point
        (g_q • fun w ↦ UpperHalfPlane.ofComplex (z w))).left ch.W_K1 := by
      rwa [show (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = g_q • fun w ↦ UpperHalfPlane.ofComplex (z w) from
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
          ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos] at hz
    let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    obtain ⟨-, hnum_eq⟩ := mf.heval (.ab j fg) τ' hz'
    have horb : orbitElem U.G 𝔫 c₀ j.1 j.2 • (g_q • τ') = τ' := by
      rw [hg_eq, ← gl2_mul_smul, mul_inv_cancel, one_smul]
    have hlands_uab := ((ch.hW_K1_iff_scale 1 (g_q • τ')).mp (by
      have hone : (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
      rwa [hone, Category.comp_id])).1 j
    rw [horb] at hlands_uab
    have hprod_ne : (∏ ω, θ τ' ω (s₀ ω)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ω _ ↦
        mul_ne_zero (rmLevelScaleFactor_ne_zero _ _ _ _ _ ω τ')
          ((((ch.uab j).hW_Uab_iff _).mp hlands_uab).1 ω)
    have hrat : orbitK1GenVal U.G 𝔫 c₀ ch.uab ch.tors 1 (g_q • τ') (.ab j fg) =
        (∏ ω, θ τ' ω (fg ω)) / (∏ ω, θ τ' ω (s₀ ω)) := by
      change orbitAbRatio U.G c_star s₀ (orbitElem U.G 𝔫 c₀ j.1 j.2 • (g_q • τ')) fg = _
      rw [horb]; dsimp only [orbitAbRatio, θ]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← div_eq_mul_inv,
        mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun ω _ ↦
          rmLevelScaleFactor_ne_zero (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star)
            (U.G.i c_star) ω τ')]
    dsimp only [Φ, Pi.zero_apply]
    rw [hnum_eq, hrat, mul_assoc, div_mul_cancel₀ _ hprod_ne, sub_self]
  have hzero := hΦ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isConnected_halfSpaceSet.isPreconnected (fun w ↦ (τ_g w).im_pos) hev
    (fun w ↦ (τ w).im_pos)
  have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hz0 := hzero
  dsimp only [Φ, Pi.zero_apply] at hz0
  rw [hτ_eq] at hz0
  exact sub_eq_zero.mp hz0

private lemma exists_gammaPrincipal_of_ratios_aux
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c_star : NarrowClassGroup F)
    {M_big M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hM_le : (M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi)
    {M_core : (Ideal (𝓞 F))⁰}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    {qExpB : B_ℂ →+* FormalQSeries F M_hi ℂ}
    (hqExpB_alg : ∀ c : ℂ, qExpB (algebraMap ℂ B_ℂ c) = FormalQSeries.constHom c)
    (tb : ThetaRatioBData P M_hi M_core c_star B_ℂ qExpB)
    (s₀ : OrbitΩ U.G c_star → OrbitT U.G c_star)
    (b_num b_den : (OrbitΩ U.G c_star → OrbitT U.G c_star) → B_ℂ)
    (numS denS : (OrbitΩ U.G c_star → OrbitT U.G c_star) → FormalQSeries F M_big ℂ)
    (numFn denFn : (OrbitΩ U.G c_star → OrbitT U.G c_star) → HilbertHalfSpace F → ℂ)
    (hnum_conv : ∀ fg, IsConvergentQSeries (numS fg) (numFn fg))
    (hden_conv : ∀ fg, IsConvergentQSeries (denS fg) (denFn fg))
    (hcleared : ∀ fg,
      qExpB (b_num fg) * formalQSeriesOfLe hM_le ℂ (denS fg) =
        qExpB (b_den fg) * formalQSeriesOfLe hM_le ℂ (numS fg))
    (hmf_rel : ∀ fg τ,
      numFn fg τ * (∏ ω, abThetaFn U c_star τ ω (s₀ ω)) =
        denFn fg τ * (∏ ω, abThetaFn U c_star τ ω (fg ω)))
    {τ₁ τ₂ : HilbertHalfSpace F} (hτ₁ : tb.Δ₀_Fn τ₁ ≠ 0) (hτ₂ : tb.Δ₀_Fn τ₂ ≠ 0)
    (hb_den₁ : ∀ fg, tb.η₀ τ₁ hτ₁ (b_den fg) ≠ 0)
    (hden₁ : ∀ fg, denFn fg τ₁ ≠ 0)
    (hden₂ : ∀ fg, denFn fg τ₂ ≠ 0)
    (hη_eq : tb.η₀ τ₁ hτ₁ = tb.η₀ τ₂ hτ₂) :
    ∃ γ ∈ GammaPrincipal P 1 c_star, γ • τ₁ = τ₂ := by
  let θ := abThetaFn U c_star
  classical
  have hprod_s0_ne (τ : HilbertHalfSpace F) (hden : ∀ fg, denFn fg τ ≠ 0) :
      (∏ ω, θ τ ω (s₀ ω)) ≠ 0 := by
    have hgood_ex (ω : OrbitΩ U.G c_star) : ∃ s, θ τ ω s ≠ 0 := by
      obtain ⟨s, hs⟩ := ((ProjSpace.hyperplaneBundle _).pull Limits.prod.fst).exists_landsIn
        (Over.Hom.left (rmLevelCoordPoint (P.t c_star) (U.G.he c_star)
          odd_one (U.G.hr c_star) (by have := U.G.hr3 c_star; omega) (U.G.i c_star) U.G.ιO ω τ))
      have hunit := (rmLevelCoordPoint_isHomogeneousCoords (P.t c_star) (U.G.he c_star)
        odd_one (U.G.hr c_star) (by have := U.G.hr3 c_star; omega) (U.G.i c_star) U.G.ιO ω τ s).1.mp hs
      exact ⟨s, mul_ne_zero (rmLevelScaleFactor_ne_zero _ _ _ _ _ ω τ) hunit.ne_zero⟩
    choose fg_good hfg_good using hgood_ex
    have hrhs : denFn fg_good τ * (∏ ω, θ τ ω (fg_good ω)) ≠ 0 :=
      mul_ne_zero (hden fg_good) (Finset.prod_ne_zero_iff.mpr fun ω _ ↦ hfg_good ω)
    rw [← hmf_rel fg_good τ] at hrhs
    exact (mul_ne_zero_iff.mp hrhs).2
  have hs0₁ := hprod_s0_ne τ₁ hden₁
  have hs0₂ := hprod_s0_ne τ₂ hden₂
  have hrat_eq (fg : OrbitΩ U.G c_star → OrbitT U.G c_star) :
      (∏ ω, θ τ₁ ω (fg ω)) / (∏ ω, θ τ₁ ω (s₀ ω)) =
        (∏ ω, θ τ₂ ω (fg ω)) / (∏ ω, θ τ₂ ω (s₀ ω)) := by
    have he1 := cleared_ratio_eval_eq hqExpB_alg tb
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM_le (hnum_conv fg))
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM_le (hden_conv fg))
      (hcleared fg) (τ := τ₁) hτ₁
    have he2 := cleared_ratio_eval_eq hqExpB_alg tb
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM_le (hnum_conv fg))
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hM_le (hden_conv fg))
      (hcleared fg) (τ := τ₂) hτ₂
    have hb_den₂ : tb.η₀ τ₂ hτ₂ (b_den fg) ≠ 0 := by rw [← hη_eq]; exact hb_den₁ fg
    have hmf_eq : numFn fg τ₁ / denFn fg τ₁ = numFn fg τ₂ / denFn fg τ₂ := by
      have hq1 : numFn fg τ₁ / denFn fg τ₁ = tb.η₀ τ₁ hτ₁ (b_num fg) / tb.η₀ τ₁ hτ₁ (b_den fg) := by
        rw [div_eq_div_iff (hden₁ fg) (hb_den₁ fg)]; exact (mul_comm _ _).trans he1.symm
      have hq2 : numFn fg τ₂ / denFn fg τ₂ = tb.η₀ τ₂ hτ₂ (b_num fg) / tb.η₀ τ₂ hτ₂ (b_den fg) := by
        rw [div_eq_div_iff (hden₂ fg) hb_den₂]; exact (mul_comm _ _).trans he2.symm
      rw [hq1, hq2, hη_eq]
    have h1 : numFn fg τ₁ / denFn fg τ₁ = (∏ ω, θ τ₁ ω (fg ω)) / (∏ ω, θ τ₁ ω (s₀ ω)) := by
      rw [div_eq_div_iff (hden₁ fg) hs0₁]; exact (hmf_rel fg τ₁).trans (mul_comm _ _)
    have h2 : numFn fg τ₂ / denFn fg τ₂ = (∏ ω, θ τ₂ ω (fg ω)) / (∏ ω, θ τ₂ ω (s₀ ω)) := by
      rw [div_eq_div_iff (hden₂ fg) hs0₂]; exact (hmf_rel fg τ₂).trans (mul_comm _ _)
    exact h1.symm.trans (hmf_eq.trans h2)
  obtain ⟨γ, hγ, hγτ⟩ := exists_gammaPrincipal_one_smul_eq_of_levelCoord_proportional P c_star
    (U.G.X c_star) (τ₁ := τ₁) (τ₂ := τ₂) fun ω₀ ↦ by
    have hs0₁_ω : θ τ₁ ω₀ (s₀ ω₀) ≠ 0 := Finset.prod_ne_zero_iff.mp hs0₁ ω₀ (Finset.mem_univ ω₀)
    have hs0₂_ω : θ τ₂ ω₀ (s₀ ω₀) ≠ 0 := Finset.prod_ne_zero_iff.mp hs0₂ ω₀ (Finset.mem_univ ω₀)
    have hsc1 := rmLevelScaleFactor_ne_zero (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) (U.G.i c_star) ω₀ τ₁
    have hsc2 := rmLevelScaleFactor_ne_zero (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) (U.G.i c_star) ω₀ τ₂
    refine ⟨(θ τ₂ ω₀ (s₀ ω₀) / θ τ₁ ω₀ (s₀ ω₀)) *
        (rmLevelScaleFactor (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) (U.G.i c_star) ω₀ τ₁ /
         rmLevelScaleFactor (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) (U.G.i c_star) ω₀ τ₂),
      mul_ne_zero (div_ne_zero hs0₂_ω hs0₁_ω) (div_ne_zero hsc1 hsc2), fun s ↦ ?_⟩
    have hr := hrat_eq (Function.update s₀ ω₀ s)
    have hprod_upd (τ : HilbertHalfSpace F) (hs0 : (∏ ω, θ τ ω (s₀ ω)) ≠ 0) :
        (∏ ω, θ τ ω (Function.update s₀ ω₀ s ω)) / (∏ ω, θ τ ω (s₀ ω)) =
          θ τ ω₀ s / θ τ ω₀ (s₀ ω₀) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun ω ↦ θ τ ω (Function.update s₀ ω₀ s ω))
          (Finset.mem_univ ω₀),
        ← Finset.mul_prod_erase Finset.univ (fun ω ↦ θ τ ω (s₀ ω)) (Finset.mem_univ ω₀)]
      have her : ∏ ω ∈ Finset.univ.erase ω₀, θ τ ω (Function.update s₀ ω₀ s ω) =
          ∏ ω ∈ Finset.univ.erase ω₀, θ τ ω (s₀ ω) :=
        Finset.prod_congr rfl fun ω hω ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hω)]
      have hrest_ne : ∏ ω ∈ Finset.univ.erase ω₀, θ τ ω (s₀ ω) ≠ 0 := by
        intro h0; apply hs0
        rw [← Finset.mul_prod_erase Finset.univ (fun ω ↦ θ τ ω (s₀ ω)) (Finset.mem_univ ω₀), h0, mul_zero]
      rw [Function.update_self, her]
      exact mul_div_mul_right _ _ hrest_ne
    rw [hprod_upd τ₁ hs0₁, hprod_upd τ₂ hs0₂, div_eq_div_iff hs0₁_ω hs0₂_ω] at hr
    have hθ_eq : θ τ₂ ω₀ s = (θ τ₂ ω₀ (s₀ ω₀) / θ τ₁ ω₀ (s₀ ω₀)) * θ τ₁ ω₀ s := by
      rw [div_mul_eq_mul_div, eq_div_iff hs0₁_ω]; linear_combination -hr
    dsimp only [θ, abThetaFn] at hθ_eq hs0₁_ω
    have hth1 : rmLevelThetaCoord (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) τ₁ (s₀ ω₀)
        (rmLevelLift (P.t c_star) (U.G.e c_star) (U.G.r c_star ^ U.G.i c_star *
          (U.G.r c_star * U.G.r c_star * 1)) τ₁ ω₀) ≠ 0 := right_ne_zero_of_mul hs0₁_ω
    have h_mul : rmLevelScaleFactor (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) (U.G.i c_star) ω₀ τ₂ *
        rmLevelThetaCoord (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) τ₂ s
          (rmLevelLift (P.t c_star) (U.G.e c_star) (U.G.r c_star ^ U.G.i c_star *
            (U.G.r c_star * U.G.r c_star * 1)) τ₂ ω₀) =
        rmLevelScaleFactor (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) (U.G.i c_star) ω₀ τ₂ *
          ((θ τ₂ ω₀ (s₀ ω₀) / θ τ₁ ω₀ (s₀ ω₀)) *
            (rmLevelScaleFactor (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) (U.G.i c_star) ω₀ τ₁ /
             rmLevelScaleFactor (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) (U.G.i c_star) ω₀ τ₂) *
            rmLevelThetaCoord (P.t c_star) (U.G.e c_star) 1 (U.G.r c_star) τ₁ s
              (rmLevelLift (P.t c_star) (U.G.e c_star) (U.G.r c_star ^ U.G.i c_star *
                (U.G.r c_star * U.G.r c_star * 1)) τ₁ ω₀)) := by
      dsimp only [θ, abThetaFn]; rw [hθ_eq]; field_simp [hth1, hsc1, hsc2]
    exact mul_left_cancel₀ hsc2 h_mul
  exact ⟨γ⁻¹, inv_mem hγ, by rw [← hγτ, inv_smul_smul]⟩

theorem exists_gammaPrincipal_one_of_eta0_eq_ab (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    {M_core : (Ideal (𝓞 F))⁰}
    (mf : OrbitK1ModFormData U 𝔫 (orbitBaseClass 𝔫 o)
      (yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr).qd.ch (yOrbUnrStdCuspParams U 𝔫 o j)
      M_core (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
    (φ : FractionRing U.S.OUnr →+* ℂ) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
    let hM_le : ((yOrbUnrStdCuspParams U 𝔫 o j).M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ D.M_hi :=
      (yOrbUnrChartRefine U 𝔫 o j).hM₁_le
    letI : Algebra U.S.OUnr ℂ := (complexOUnrHom U φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    letI : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := (chartB_instances U hg 𝔫 o D φ).1
    ∀ (tb : ThetaRatioBData P D.M_hi M_core (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
        (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) (chartQSeriesHomℂ D φ))
      (b_num b_den : (OrbitΩ U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) →
          OrbitT U.G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) →
        ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)),
      (∀ fg,
        chartQSeriesHomℂ D φ (b_num fg) *
            formalQSeriesOfLe hM_le ℂ (mf.denS (.ab j fg)) =
          chartQSeriesHomℂ D φ (b_den fg) *
            formalQSeriesOfLe hM_le ℂ (mf.numS (.ab j fg))) →
      ∀ {τ₁ τ₂ : HilbertHalfSpace F} (hτ₁ : tb.Δ₀_Fn τ₁ ≠ 0) (hτ₂ : tb.Δ₀_Fn τ₂ ≠ 0),
      (∀ fg, tb.η₀ τ₁ hτ₁ (b_den fg) ≠ 0) →
      (∀ fg, mf.denFn (.ab j fg) τ₁ ≠ 0) →
      (∀ fg, mf.denFn (.ab j fg) τ₂ ≠ 0) →
      tb.η₀ τ₁ hτ₁ = tb.η₀ τ₂ hτ₂ →
      ∃ γ ∈ GammaPrincipal P 1 (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2), γ • τ₁ = τ₂ := by
  intro D hM_le tb b_num b_den hcleared τ₁ τ₂ hτ₁ hτ₂ hb_den₁ hden₁ hden₂ hη_eq
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra U.S.OUnr ℂ := (complexOUnrHom U φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := (chartB_instances U hg 𝔫 o D φ).1
  let c₀ := orbitBaseClass 𝔫 o; let td := yOrbUnrStdTwistedQExp_comp U 𝔫 o j hpr
  exact exists_gammaPrincipal_of_ratios_aux U (orbitClass 𝔫 c₀ j.2) hM_le
    (fun c ↦ by
      change (chartQExpℂ D φ (algebraMap ℂ (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) c)).1.1 = _
      exact congrArg (fun x ↦ x.1.1) (chartQExpℂ_algebraMap D φ c))
    tb (td.qd.ch.uab j).s₀ b_num b_den
    (fun fg ↦ mf.numS (.ab j fg)) (fun fg ↦ mf.denS (.ab j fg))
    (fun fg ↦ mf.numFn (.ab j fg)) (fun fg ↦ mf.denFn (.ab j fg))
    (fun fg ↦ mf.hnum_conv (.ab j fg)) (fun fg ↦ mf.hden_conv (.ab j fg)) hcleared
    (fun fg τ ↦ hmf_rel_ab_aux U 𝔫 c₀ (inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ j.1 j.2))
      td.qd.ch j mf fg rfl τ)
    hτ₁ hτ₂ hb_den₁ hden₁ hden₂ hη_eq

end AbLift

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
