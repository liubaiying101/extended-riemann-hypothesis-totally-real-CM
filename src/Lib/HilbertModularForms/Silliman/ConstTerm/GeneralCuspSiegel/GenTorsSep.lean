module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenAbSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioGen
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# General-`g_q` Torsion-Point Separation (`GenTorsSep`)

Proves `gen_mf_tors_rel` and `gen_tors_eq_of_tors_ratios_eq`: equal `.tors k t s` modular-form
ratios over equal moduli points `ηU` imply equal `muLine` torsion points in `(U.G.X c_k).A_U`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter NumberField TauCeti.HilbertModular
  Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.LineBundle
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section TorsSep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Global analytic relation for `.tors k t s` at ANY cusp `g_q ∈ GL2Plus F` and ALL `τ ∈ ℍ^F`. -/
theorem gen_mf_tors_rel (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 c₀ g_q} {ch : OrbitK1ChartData U.G 𝔫 c₀}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ ch cp M_core c_star)
    (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
    (s : OrbitT U.G (orbitClass 𝔫 c₀ k.2)) (τ : HilbertHalfSpace F) :
    let c_k := orbitClass 𝔫 c₀ k.2
    let h_k := orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q
    let x : Fin 2 → F := ![0, muTorsRep t]
    mf.numFn (.tors k t s) τ *
        rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • τ) (ch.tors k t).s₀
          (rmPeriodMap (h_k • τ) x) =
      mf.denFn (.tors k t s) τ *
        rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • τ) s
          (rmPeriodMap (h_k • τ) x) := by
  classical
  intro c_k h_k x
  have hh_pos : h_k ∈ GL2Plus F := mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ k.1 k.2) hg_pos
  let s₀ := (ch.tors k t).s₀
  let N_k := U.G.r c_k * U.G.r c_k * 1
  let sc (τ' : HilbertHalfSpace F) : ℂ :=
    (rmGaussFactor (U.G.e c_k) N_k τ' (rmPeriodMap τ' x))⁻¹
  have hsc_ne (τ' : HilbertHalfSpace F) : sc τ' ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
  let θ (τ' : HilbertHalfSpace F) (s' : OrbitT U.G c_k) : ℂ :=
    sc τ' * rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) τ' s' (rmPeriodMap τ' x)
  have hθ_an (s') : AnalyticOnNhd ℂ
      (fun z ↦ θ (h_k • fun w ↦ UpperHalfPlane.ofComplex (z w)) s') (halfSpaceSet F) :=
    fun _ hz ↦ analyticAt_comp_mobius (f := fun τ' ↦ θ τ' s') hh_pos
      (fun _ h ↦ rmLevelThetaCoord_scaled_analyticAt_tau (P.t c_k) (U.G.he c_k) one_ne_zero s' x h) hz
  let Φ (z : InfinitePlace F → ℂ) : ℂ :=
    let τ' := fun w ↦ UpperHalfPlane.ofComplex (z w)
    mf.numFn (.tors k t s) τ' * θ (h_k • τ') s₀ - mf.denFn (.tors k t s) τ' * θ (h_k • τ') s
  have hΦ_an : AnalyticOnNhd ℂ Φ (halfSpaceSet F) := fun z hz ↦
    (((mf.hnum_mod (.tors k t s)).1.analyticAt_of_finiteDimensional
        (isOpen_halfSpaceSet.mem_nhds hz)).mul (hθ_an s₀ z hz)).sub
      (((mf.hden_mod (.tors k t s)).1.analyticAt_of_finiteDimensional
        (isOpen_halfSpaceSet.mem_nhds hz)).mul (hθ_an s z hz))
  have hev : Φ =ᶠ[𝓝 (fun w ↦ ((g_q⁻¹ • ch.τ₀ : HilbertHalfSpace F) w : ℂ))] 0 := by
    filter_upwards [eventually_landsIn_W_K1 U 𝔫 c₀ hg_pos ch] with z hz'
    let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
    obtain ⟨-, hnum_eq⟩ := mf.heval (.tors k t s) τ' hz'
    have ht_ne := ((ch.hW_K1_iff_scale 1 (g_q • τ')).mp (by
      have hone : (orbitK1ScaleAct U.G 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
      rwa [hone, Category.comp_id])).2 k t
    rw [map_one, muTorsAct_eq_of_sub_mem (crtRep_one_sub_mem p 𝔫) t, muTorsAct_one,
      ← gl2_mul_smul] at ht_ne
    have hval : orbitK1GenVal U.G 𝔫 c₀ ch.uab ch.tors 1 (g_q • τ') (.tors k t s) =
        rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • τ') s
            (rmPeriodMap (h_k • τ') x) *
          (rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • τ') s₀
            (rmPeriodMap (h_k • τ') x))⁻¹ := by
      dsimp only [orbitK1GenVal]
      rw [map_one, muTorsAct_eq_of_sub_mem (crtRep_one_sub_mem p 𝔫) t, muTorsAct_one,
        ← gl2_mul_smul]
    dsimp only [Φ, θ, Pi.zero_apply]
    rw [hnum_eq, hval]
    have hinv := inv_mul_cancel₀ ht_ne
    linear_combination mf.denFn (.tors k t s) τ' * sc (h_k • τ') *
      rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • τ') s
        (rmPeriodMap (h_k • τ') x) * hinv
  have hzero := hΦ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isConnected_halfSpaceSet.isPreconnected (fun w ↦ ((g_q⁻¹ • ch.τ₀) w).im_pos) hev
    (fun w ↦ (τ w).im_pos)
  have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  refine mul_left_cancel₀ (hsc_ne (h_k • τ)) ?_
  simp only [Φ, θ, hτ_eq, Pi.zero_apply, sub_eq_zero] at hzero
  linear_combination hzero

/-- Equal `.tors k t s` ratios (over equal `ηU`, outside denominators) give equal `muLine` points
in `(U.G.X c_k).A_U`. -/
theorem gen_tors_eq_of_tors_ratios_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {g_q : GL (Fin 2) F} (hg_pos : g_q ∈ GL2Plus F)
    {cp : OrbitCuspParams U.G 𝔫 c₀ g_q} {ch : OrbitK1ChartData U.G 𝔫 c₀}
    {M_core : (Ideal (𝓞 F))⁰} {c_star : NarrowClassGroup F}
    (mf : OrbitK1ModFormData U 𝔫 c₀ ch cp M_core c_star)
    (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
    {τ₁ τ₂ : HilbertHalfSpace F}
    (hη : (U.G.X (orbitClass 𝔫 c₀ k.2)).ηU ((orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ₁) =
      (U.G.X (orbitClass 𝔫 c₀ k.2)).ηU ((orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ₂))
    (hden₁ : ∀ s, mf.denFn (.tors k t s) τ₁ ≠ 0)
    (hden₂ : ∀ s, mf.denFn (.tors k t s) τ₂ ≠ 0)
    (heq : ∀ s, mf.numFn (.tors k t s) τ₁ / mf.denFn (.tors k t s) τ₁ =
      mf.numFn (.tors k t s) τ₂ / mf.denFn (.tors k t s) τ₂) :
    let c_k := orbitClass 𝔫 c₀ k.2
    let X := U.G.X c_k
    let τ₁' := (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ₁
    let τ₂' := (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ₂
    ((X.u τ₁').expMap (rmPeriodMap τ₁' ![0, muTorsRep t])).left ≫ (X.toFamily (X.ηU τ₁')).left =
      ((X.u τ₂').expMap (rmPeriodMap τ₂' ![0, muTorsRep t])).left ≫ (X.toFamily (X.ηU τ₂')).left := by
  classical
  intro c_k X τ₁' τ₂'
  let s₀ := (ch.tors k t).s₀
  let x : Fin 2 → F := ![0, muTorsRep t]
  let θ (τ' : HilbertHalfSpace F) (s : OrbitT U.G c_k) : ℂ :=
    rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) τ' s (rmPeriodMap τ' x)
  have hs0_ne (τ : HilbertHalfSpace F) (hd : ∀ s, mf.denFn (.tors k t s) τ ≠ 0) :
      θ ((orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ) s₀ ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_rmLevelThetaCoord_apply_ne_zero (P.t c_k) (U.G.he c_k) odd_one
      (U.G.hr c_k) ((orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) • τ) (by have := U.G.hr3 c_k; omega) _
    have hrhs := mul_ne_zero (hd s) hs
    rw [← gen_mf_tors_rel U 𝔫 c₀ hg_pos mf k t s τ] at hrhs
    exact right_ne_zero_of_mul hrhs
  have hs1 : θ τ₁' s₀ ≠ 0 := hs0_ne τ₁ hden₁
  have hs2 : θ τ₂' s₀ ≠ 0 := hs0_ne τ₂ hden₂
  let lam : ℂ := θ τ₂' s₀ / θ τ₁' s₀
  have hlam : lam ≠ 0 := div_ne_zero hs2 hs1
  have hprop : lam • (fun s ↦ θ τ₁' s) = fun s ↦ θ τ₂' s := funext fun s ↦ by
    have h1 : mf.numFn (.tors k t s) τ₁ / mf.denFn (.tors k t s) τ₁ = θ τ₁' s / θ τ₁' s₀ :=
      (div_eq_div_iff (hden₁ s) hs1).mpr
        ((gen_mf_tors_rel U 𝔫 c₀ hg_pos mf k t s τ₁).trans (mul_comm _ _))
    have h2 : mf.numFn (.tors k t s) τ₂ / mf.denFn (.tors k t s) τ₂ = θ τ₂' s / θ τ₂' s₀ :=
      (div_eq_div_iff (hden₂ s) hs2).mpr
        ((gen_mf_tors_rel U 𝔫 c₀ hg_pos mf k t s τ₂).trans (mul_comm _ _))
    have hrat := (div_eq_div_iff hs1 hs2).mp (h1.symm.trans ((heq s).trans h2))
    simp only [Pi.smul_apply, smul_eq_mul, lam]
    field_simp [hs1, hs2]; linear_combination hrat
  have hhc (τ' : HilbertHalfSpace F) :
      X.N_U.IsHomogeneousCoords
        (((X.u τ').expMap (rmPeriodMap τ' x)).left ≫ (X.toFamily (X.ηU τ')).left)
        (fun s ↦ θ τ' s) := by
    have h := (X.u_theta τ').hasFieldCoords (rmPeriodMap τ' x)
    change X.N_U.IsHomogeneousCoords
      (atGeneric (X.u τ').expMap (rmPeriodMap τ' x) ≫ (X.toFamily (X.ηU τ')).left)
      (fun s ↦ θ τ' s) at h
    rwa [atGeneric_eq] at h
  have hc1 := (hhc τ₁').smul hlam.isUnit
  rw [hprop] at hc1
  have hbase (τ' : HilbertHalfSpace F) :
      (((X.u τ').expMap (rmPeriodMap τ' x)).left ≫ (X.toFamily (X.ηU τ')).left) ≫ X.A_U.hom =
        X.ηU τ' := by
    rw [Category.assoc, (X.toFamily (X.ηU τ')).w]
    dsimp only [Over.map_obj_hom]
    rw [← Category.assoc, ((X.u τ').expMap (rmPeriodMap τ' x)).w]
    exact Category.id_comp _
  exact X.embeds.eq_of_isHomogeneousCoords
    (by rw [hbase τ₁', hbase τ₂', hη]) hc1 (hhc τ₂') (LineBundle.exists_landsIn _ _)

end TorsSep

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
