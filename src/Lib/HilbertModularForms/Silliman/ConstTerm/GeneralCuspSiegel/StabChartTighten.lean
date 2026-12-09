module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.ChartTightenOrbit
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkgAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabArithmetic
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.StabChartTightenAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelChartComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabCusp
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TranscendentalPoint
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact Stabilizer Tightening and `ExactCuspStabilizer` (`StabChartTighten`)

Given `pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ` under `hg : 2 ≤ [F : ℚ]` and
`hsqf : PrimeToPSquarefreeProp F p 𝔫`:
1. `stabChartTightenSpec`: builds `ChartTightenSpec D` with `L₀ = stabLattice pkg.Γ_stab D.M_hi`
   and `U₀ = stabUnitGroup pkg.Γ_stab`.
2. `stabExactCuspStabilizer`: builds `ExactCuspStabilizer` on `pkg.Γ_stab` for the tightened chart.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Complex Filter FractionalIdeal IsLocalRing NumberField Topology
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section StabTighten

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma exists_transcendental_nonvanish_pair
    {Γ : Subgroup (GL (Fin 2) F)} {B_ℂ : Type*} [CommRing B_ℂ] [IsDomain B_ℂ] [Algebra ℂ B_ℂ]
    (S : SiegelChartComplexData (F := F) Γ B_ℂ)
    {γ₀ : GL (Fin 2) F} (hγ₀ : γ₀ ∈ GL2Plus F) (w₀ : InfinitePlace F) :
    ∃ τ₀ : HilbertHalfSpace F, ¬ IsAlgebraic ℚ (τ₀ w₀ : ℂ) ∧
      S.Δ τ₀ ≠ 0 ∧ S.Δ (γ₀ • τ₀) ≠ 0 ∧
      MvPolynomial.eval (fun i ↦ S.N i τ₀ / S.Δ τ₀) S.G₀ ≠ 0 := by
  obtain ⟨P_c⟩ := exists_primitiveConductorData S.ι_poly S.hι_inj S.hfin_poly
  obtain ⟨z₁, hz₁, -, -⟩ := S.exists_nonvanish_of_poly P_c (isHolomorphic_const 1)
    (fun h0 ↦ one_ne_zero (congrFun h0 default)) S.hG₀_ne
  have hΔγ_hol : IsHolomorphic (fun z ↦ S.Δ (γ₀ • z)) := isHolomorphic_comp_smul hγ₀ S.hΔ.1
  have hΔγ_ne : (fun z ↦ S.Δ (γ₀ • z)) ≠ 0 := fun h0 ↦ hz₁ <| by
    have := congrFun h0 (γ₀⁻¹ • z₁); simpa [smul_inv_smul] using this
  obtain ⟨z₀, hΔ0, hΔγ0, hG0⟩ := S.exists_nonvanish_of_poly P_c hΔγ_hol hΔγ_ne S.hG₀_ne
  let ofC : (InfinitePlace F → ℂ) → HilbertHalfSpace F := fun x v ↦ UpperHalfPlane.ofComplex (x v)
  let V : Set (InfinitePlace F → ℂ) :=
    { x ∈ halfSpaceSet F | S.Δ (ofC x) ≠ 0 ∧ S.Δ (γ₀ • ofC x) ≠ 0 ∧
      MvPolynomial.eval (fun i ↦ S.N i (ofC x) / S.Δ (ofC x)) S.G₀ ≠ 0 }
  have hV_open : IsOpen V := by
    rw [isOpen_iff_eventually]
    rintro x ⟨hxH, hxΔ, hxΔγ, hxG⟩
    have hcΔ : ContinuousAt (fun y ↦ S.Δ (ofC y)) x :=
      S.hΔ.1.continuousOn.continuousAt (isOpen_halfSpaceSet.mem_nhds hxH)
    have hcΔγ : ContinuousAt (fun y ↦ S.Δ (γ₀ • ofC y)) x :=
      hΔγ_hol.continuousOn.continuousAt (isOpen_halfSpaceSet.mem_nhds hxH)
    have hcG : ContinuousAt (fun y ↦ MvPolynomial.eval (fun i ↦ S.N i (ofC y) / S.Δ (ofC y)) S.G₀) x :=
      (MvPolynomial.continuous_eval S.G₀).continuousAt.comp <| continuousAt_pi.mpr fun i ↦
        ((S.hN i).1.continuousOn.continuousAt (isOpen_halfSpaceSet.mem_nhds hxH)).div hcΔ hxΔ
    exact Filter.Eventually.and (isOpen_halfSpaceSet.mem_nhds hxH)
      ((hcΔ.eventually_ne hxΔ).and ((hcΔγ.eventually_ne hxΔγ).and (hcG.eventually_ne hxG)))
  have hofC_coe (τ : HilbertHalfSpace F) : ofC (fun v ↦ (τ v : ℂ)) = τ :=
    funext fun v ↦ UpperHalfPlane.ext (by simp [ofC, UpperHalfPlane.ofComplex_apply_of_im_pos (τ v).im_pos])
  have hV_ne : V.Nonempty := ⟨fun v ↦ (z₀ v : ℂ), fun v ↦ (z₀ v).im_pos,
    by rwa [hofC_coe], by rwa [hofC_coe], by rwa [hofC_coe]⟩
  obtain ⟨τ₀, ⟨-, h1, h2, h3⟩, htr⟩ :=
    exists_transcendental_in_open w₀ hV_open (fun _ hx ↦ hx.1) hV_ne
  rw [hofC_coe] at h1 h2 h3
  exact ⟨τ₀, htr, h1, h2, h3⟩

private lemma eta_smul_eq_of_qExp_fixed
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    {γ₀ : GL (Fin 2) F} (σ : FormalQSeries F D.M_hi ℂ →+* FormalQSeries F D.M_hi ℂ)
    (hσ_conv : ∀ {f : FormalQSeries F D.M_hi ℂ} {Ffn : HilbertHalfSpace F → ℂ},
      IsConvergentQSeries f Ffn → IsConvergentQSeries (σ f) (fun z ↦ Ffn (γ₀ • z)))
    (hσ_fix : ∀ b, σ (chartQExpℂ D φ b).1.1 = (chartQExpℂ D φ b).1.1) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    letI : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hdom
    ∀ {z : HilbertHalfSpace F}, pkg.S.Δ z ≠ 0 → pkg.S.Δ (γ₀ • z) ≠ 0 →
      pkg.S.η (γ₀ • z) = pkg.S.η z := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hdom
  intro z hz hγz
  refine AlgHom.ext fun b ↦ ?_
  obtain ⟨N_b, D_b, fN, fD, -, hcN, hcD, hmul, hfD_ne, hfN_eq⟩ := pkg.hqExp_cleared b
  have hS0 : σ N_b * D_b - σ D_b * N_b = 0 := by
    rw [← hmul, map_mul, hσ_fix b]; ring
  have hconv : IsConvergentQSeries (σ N_b * D_b - σ D_b * N_b)
      (fun τ ↦ fN (γ₀ • τ) * fD τ - fD (γ₀ • τ) * fN τ) :=
    (hasSum_formalQSeries_mul (hσ_conv hcN) hcD).sub (hasSum_formalQSeries_mul (hσ_conv hcD) hcN)
  have hval0 : fN (γ₀ • z) * fD z - fD (γ₀ • z) * fN z = 0 := by
    rw [hS0] at hconv
    exact (hconv z).2.unique (isConvergentQSeries_zero z).2
  rw [hfN_eq (γ₀ • z) hγz, hfN_eq z hz] at hval0
  have hprod : (fD (γ₀ • z) * fD z) * (pkg.S.η (γ₀ • z) b - pkg.S.η z b) = 0 := by
    linear_combination hval0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (hfD_ne (γ₀ • z) hγz) (hfD_ne z hz)))

private lemma qExp_fixed_of_eta_smul_eq
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    {γ₀ : GL (Fin 2) F} (σ : FormalQSeries F D.M_hi ℂ →+* FormalQSeries F D.M_hi ℂ)
    (hσ_inj : Function.Injective σ)
    (hσ_conv : ∀ {f : FormalQSeries F D.M_hi ℂ} {Ffn : HilbertHalfSpace F → ℂ},
      IsConvergentQSeries f Ffn → IsConvergentQSeries (σ f) (fun z ↦ Ffn (γ₀ • z))) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    letI : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hdom
    (∀ z, pkg.S.Δ z ≠ 0 → pkg.S.Δ (γ₀ • z) ≠ 0 ∧ pkg.S.η (γ₀ • z) = pkg.S.η z) →
    ∀ b : ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W),
      σ (chartQExpℂ D φ b).1.1 = (chartQExpℂ D φ b).1.1 := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hdom
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  intro hinv b
  obtain ⟨P_c⟩ := exists_primitiveConductorData pkg.S.ι_poly pkg.S.hι_inj pkg.S.hfin_poly
  obtain ⟨z₀, hz₀, -, -⟩ := pkg.S.exists_nonvanish_of_poly P_c (isHolomorphic_const 1)
    (fun h0 ↦ one_ne_zero (congrFun h0 default)) pkg.S.hG₀_ne
  obtain ⟨N_b, D_b, fN, fD, hD_ne, hcN, hcD, hmul, -, hfN_eq⟩ := pkg.hqExp_cleared b
  let diffS := σ N_b * D_b - σ D_b * N_b
  let diffF : HilbertHalfSpace F → ℂ := fun τ ↦ fN (γ₀ • τ) * fD τ - fD (γ₀ • τ) * fN τ
  have hconv : IsConvergentQSeries diffS diffF :=
    (hasSum_formalQSeries_mul (hσ_conv hcN) hcD).sub (hasSum_formalQSeries_mul (hσ_conv hcD) hcN)
  have hofC_z₀ : (fun v ↦ UpperHalfPlane.ofComplex (z₀ v : ℂ)) = z₀ :=
    funext fun v ↦ UpperHalfPlane.ext (by simp [UpperHalfPlane.ofComplex_apply_of_im_pos (z₀ v).im_pos])
  have hcΔ : ContinuousAt (fun x : InfinitePlace F → ℂ ↦
      pkg.S.Δ (fun v ↦ UpperHalfPlane.ofComplex (x v))) (fun v ↦ (z₀ v : ℂ)) :=
    pkg.S.hΔ.1.continuousOn.continuousAt (isOpen_halfSpaceSet.mem_nhds (fun v ↦ (z₀ v).im_pos))
  have hev : ∀ᶠ x in 𝓝 (fun v ↦ (z₀ v : ℂ)),
      diffF (fun v ↦ UpperHalfPlane.ofComplex (x v)) = 0 := by
    refine (hcΔ.eventually_ne (by rwa [hofC_z₀])).mono fun x hx ↦ ?_
    obtain ⟨hγx, hηx⟩ := hinv _ hx
    dsimp only [diffF]
    rw [hfN_eq _ hγx, hfN_eq _ hx, hηx]; ring
  have hS0 : diffS = 0 :=
    formalQSeries_eq_zero_of_isConvergentQSeries_nhd (φ := RingHom.id ℂ) Function.injective_id
      (by rwa [show TateCuspData.mapFormalQSeries (RingHom.id ℂ) diffS = diffS from
        FormalQSeries.ext (funext fun _ ↦ rfl)]) hev
  dsimp only [diffS] at hS0
  rw [← hmul, map_mul] at hS0
  have hσD_ne : σ D_b ≠ 0 := fun h0 ↦ hD_ne (hσ_inj (h0.trans (map_zero σ).symm))
  have hfac : (σ D_b * D_b) * (σ (chartQExpℂ D φ b).1.1 - (chartQExpℂ D φ b).1.1) = 0 := by
    linear_combination hS0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hσD_ne hD_ne))

private lemma exists_scalar_mul_mem_stab_of_qExp_fixed
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    {γ₀ : GL (Fin 2) F} (hγ₀ : γ₀ ∈ GL2Plus F)
    (σ : FormalQSeries F D.M_hi ℂ →+* FormalQSeries F D.M_hi ℂ)
    (hσ_conv : ∀ {f : FormalQSeries F D.M_hi ℂ} {Ffn : HilbertHalfSpace F → ℂ},
      IsConvergentQSeries f Ffn → IsConvergentQSeries (σ f) (fun z ↦ Ffn (γ₀ • z)))
    (hσ_fix : ∀ b, σ (chartQExpℂ D φ b).1.1 = (chartQExpℂ D φ b).1.1) :
    ∃ c : Fˣ, scalarGLF c * γ₀ ∈ pkg.Γ_stab := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hdom
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨τ₀, htr, hΔ, hΔγ, hG⟩ := exists_transcendental_nonvanish_pair pkg.S hγ₀ w₀
  have hη : pkg.S.η τ₀ = pkg.S.η (γ₀ • τ₀) :=
    (eta_smul_eq_of_qExp_fixed pkg σ hσ_conv hσ_fix hΔ hΔγ).symm
  obtain ⟨γ, hγ, hsm⟩ := pkg.S.hsep τ₀ (γ₀ • τ₀) hΔ hΔγ hG hη
  have hfix : (γ₀⁻¹ * γ) • τ₀ = τ₀ := by rw [gl2_mul_smul, hsm, inv_smul_smul]
  obtain ⟨h01, h10, h00⟩ := eq_scalar_of_smul_eq_of_not_isAlgebraic w₀
    (mul_mem (Subgroup.inv_mem _ hγ₀) (pkg.S.hΓ_pos hγ)) htr hfix
  let c₀ : F := ((γ₀⁻¹ * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ (γ₀⁻¹ * γ).det.ne_zero <| by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10, mul_zero, sub_zero]
    change _ * c₀ = 0; rw [h0, mul_zero]
  let c : Fˣ := Units.mk0 c₀ hc₀_ne
  have heq : γ₀⁻¹ * γ = scalarGLF c := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [scalarGLF_coe, h01, h10, h00, c, c₀]
  refine ⟨c, ?_⟩
  have hγ_eq : scalarGLF c * γ₀ = γ := by
    rw [scalarGLF_mul_comm, ← heq, mul_inv_cancel_left]
  rwa [hγ_eq]

lemma upperRightHom_mem_stab_of_dual
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    {b : F} (hb : ∀ ν ∈ D.L, ∃ m : ℤ, Algebra.trace ℚ F (ν * b) = m) :
    Matrix.GeneralLinearGroup.upperRightHom b ∈ pkg.Γ_stab := by
  have hpos : Matrix.GeneralLinearGroup.upperRightHom b ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simp [Matrix.GeneralLinearGroup.upperRightHom]
  obtain ⟨c, hc_mem⟩ := exists_scalar_mul_mem_stab_of_qExp_fixed pkg hpos
    (transQSeriesHom D.M_hi b) (fun hf ↦ isConvergentQSeries_transQSeriesHom D.M_hi b hf)
    fun x ↦ (transQSeriesHom_eq_self_iff D.M_hi b _).mpr fun ν hν ↦ by
      refine hb ν.1 ?_
      by_contra hnot
      exact hν ((chartQExpℂ D φ x).2 ν hnot)
  have h10 : ((scalarGLF c * Matrix.GeneralLinearGroup.upperRightHom b : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    simp [Units.val_mul, scalarGLF_coe, Matrix.GeneralLinearGroup.upperRightHom]
  have hpu_0 := isPUnramCuspMat_of_cp C.hg_pos C.cp
  obtain ⟨-, d_u, -, h11⟩ := upper_tri_diag_units hpu_0 (pkg.hle_one hc_mem) h10
  have hc_eq : (c : F) = algebraMap (𝓞 F) F d_u := by
    simpa [Units.val_mul, scalarGLF_coe, Matrix.GeneralLinearGroup.upperRightHom] using h11
  have hsc_eq : scalarGLF c = scalarUnitGL d_u := by
    dsimp only [scalarUnitGL]; congr 1; exact Units.ext hc_eq
  rw [hsc_eq] at hc_mem
  have hm := mul_mem (pkg.hscalar_unit_mem d_u⁻¹) hc_mem
  rwa [← mul_assoc, show scalarUnitGL d_u⁻¹ * scalarUnitGL d_u = 1 by
    simp [scalarUnitGL, scalarGLF], one_mul] at hm

lemma chart_U_le_stabUnitGroup
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ) :
    D.U ≤ stabUnitGroup pkg.Γ_stab := by
  intro u hu
  let uF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  have hpos : diagGLF uF 1 ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; simpa [diagGLF, uF] using D.hU hu
  obtain ⟨c, hc_mem⟩ := exists_scalar_mul_mem_stab_of_qExp_fixed pkg hpos
    (unitQSeriesHom D.M_hi (D.hU hu))
    (fun hf ↦ isConvergentQSeries_unitQSeriesHom D.M_hi (D.hU hu) hf)
    fun x ↦ by rw [unitQSeriesHom_apply]; exact (chartQExpℂ D φ x).1.2 ⟨u, hu⟩
  refine ⟨scalarGLF c * diagGLF uF 1, hc_mem, ?_, ?_⟩
  · simp [Units.val_mul, scalarGLF_coe, diagGLF]
  · simp [Units.val_mul, scalarGLF_coe, diagGLF, uF, mul_div_cancel_left₀ _ c.ne_zero]

private lemma chartQExpℂ_toB_val
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (φ : FracHomℂ U.S.OUnr) (a : Γ(yOrbUnr U 𝔫 o, D.W)) :
    (chartQExpℂ D φ (chartToB D φ a)).1.1 =
      TateCuspData.mapFormalQSeries (complexBaseHom U.S.OUnr φ) (D.φ a).1.1 := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  dsimp only [FracHomℂ] at φ
  rw [chartQExpℂ_compat]; ext ν; rfl

/-- Exact-stabilizer `ChartTightenSpec D` with `L₀ = stabLattice pkg.Γ_stab D.M_hi` and
`U₀ = stabUnitGroup pkg.Γ_stab`. -/
def stabChartTightenSpec (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    (hL_ne : D.L ≠ ⊥) (hU_fin : D.U.FiniteIndex)
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ChartTightenSpec D := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : D.U.FiniteIndex := hU_fin
  have hpu_0 := isPUnramCuspMat_of_cp C.hg_pos C.cp
  have hIb_ex := conj_gammaPrincipal_one_entry_bounds hpu_0
  let I_b := hIb_ex.choose
  have hIb := hIb_ex.choose_spec
  have hbnd : ∀ γ ∈ pkg.Γ_stab, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 →
      (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈
        (I_b : FractionalIdeal (𝓞 F)⁰ F) := by
    intro γ hγ h10 _
    obtain ⟨-, -, h01, -⟩ := hIb γ (pkg.hle_one hγ)
    obtain ⟨-, d_u, -, h11⟩ := upper_tri_diag_units hpu_0 (pkg.hle_one hγ) h10
    have hdi : ((γ : Matrix (Fin 2) (Fin 2) F) 1 1)⁻¹ = algebraMap (𝓞 F) F (d_u⁻¹ : (𝓞 F)ˣ) := by
      rw [h11]; exact (eq_inv_of_mul_eq_one_right (by exact_mod_cast Units.mul_inv d_u)).symm
    rw [div_eq_mul_inv, hdi, mul_comm, ← Algebra.smul_def ((d_u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)]
    exact (I_b : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem _ h01
  have hd_ex := exists_pos_nat_mul_mem_stabLattice D.M_hi I_b hbnd
  let d_lat := hd_ex.choose
  have hd_pos : 0 < d_lat := hd_ex.choose_spec.1
  have hd_mem : ∀ ν ∈ D.L, (d_lat : ℤ) • ν ∈ stabLattice pkg.Γ_stab D.M_hi :=
    fun ν hν ↦ hd_ex.choose_spec.2 ν (D.hL hν)
  have hU₀ : stabUnitGroup pkg.Γ_stab ≤ NumberField.totallyPositiveIntegerUnits (K := F) := by
    rintro u ⟨γ, hγ, h10, hrat⟩
    obtain ⟨v, hv_rat, -⟩ := split_upper_tri_mem_stab hsqf pkg hγ h10
    have huv : u = v ^ 2 := Units.ext <| IsFractionRing.injective (𝓞 F) F <| by
      simpa [Units.val_pow_eq_pow_val, map_pow] using hrat.symm.trans hv_rat
    rw [huv]; exact unitSq_mem_totallyPositive v
  have hbase_inj : Function.Injective (complexBaseHom U.S.OUnr φ) :=
    φ.injective.comp (IsFractionRing.injective U.S.OUnr (FractionRing U.S.OUnr))
  refine
    { L₀ := stabLattice pkg.Γ_stab D.M_hi
      hL_le := fun ν ⟨_, hνt⟩ ↦ by
        obtain ⟨M_lo, hM_lo⟩ := exists_fracIdeal_le_of_ne_bot hg D.hUL hL_ne
        refine mem_of_forall_dual_trace_int hM_lo D.hL fun b hb ↦ ?_
        have hmem := upperRightHom_mem_stab_of_dual pkg hb
        simpa [Matrix.GeneralLinearGroup.upperRightHom] using
          hνt (Matrix.GeneralLinearGroup.upperRightHom b) hmem (by simp) (by simp)
      hL₀_ne := fun hbot ↦ by
        obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL_ne
        have h0 : (d_lat : ℤ) • x = 0 := (Submodule.mem_bot ℤ).mp (hbot ▸ hd_mem x hxL)
        rw [zsmul_eq_mul] at h0
        exact mul_ne_zero (by exact_mod_cast hd_pos.ne') hx0 h0
      d_lat := d_lat
      hd_pos := hd_pos
      hd_mem := hd_mem
      U₀ := stabUnitGroup pkg.Γ_stab
      hU_le := chart_U_le_stabUnitGroup pkg
      hU₀ := hU₀
      hUL₀ := stabLattice_unit_smul pkg.Γ_stab D.M_hi
      hφ_inv := fun a u ↦ by
        obtain ⟨γ, hγ, h10, hrat⟩ := u.2
        obtain ⟨v, hv_rat, hdiag⟩ := split_upper_tri_mem_stab hsqf pkg hγ h10
        have huv : u.1 = v ^ 2 := Units.ext <| IsFractionRing.injective (𝓞 F) F <| by
          simpa [Units.val_pow_eq_pow_val, map_pow] using hrat.symm.trans hv_rat
        let uF := Units.map (algebraMap (𝓞 F) F).toMonoidHom u.1
        let vF := Units.map (algebraMap (𝓞 F) F).toMonoidHom v
        let viF := Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹
        have hmat : diagGLF vF viF = scalarGLF viF * diagGLF uF 1 := by
          apply Units.ext; apply Matrix.ext; intro i j
          fin_cases i <;> fin_cases j <;> simp [diagGLF, scalarGLF_coe, uF, vF, viF, huv, sq, ← mul_assoc]
        have hsm (z : HilbertHalfSpace F) : diagGLF vF viF • z = diagGLF uF 1 • z := by
          rw [hmat, gl2_mul_smul, scalarGLF_smul]
        have hfix := qExp_fixed_of_eta_smul_eq pkg (unitQSeriesHom D.M_hi (hU₀ u.2))
          (unitQSeriesHom_injective D.M_hi (hU₀ u.2))
          (fun hf ↦ isConvergentQSeries_unitQSeriesHom D.M_hi (hU₀ u.2) hf)
          (fun z hz ↦ by
            have h := pkg.hη_inv (diagGLF vF viF) hdiag z hz
            rwa [hsm z] at h) (chartToB D φ a)
        rw [unitQSeriesHom_apply, chartQExpℂ_toB_val, ← mapFormalQSeries_smulUnit] at hfix
        exact mapFormalQSeries_injective hbase_inj hfix
      hφ_supp := fun a ν hnot ↦ by
        by_contra hne
        apply hnot
        refine ⟨ν.2.1, fun γ hγ h10 h00 ↦ ?_⟩
        let d : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
        let b : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / d
        have hd_ne : d ≠ 0 := fun h0 ↦ γ.det.ne_zero <| by
          rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h10, mul_zero, sub_zero]
          change _ * d = 0; rw [h0, mul_zero]
        have hmat : γ = scalarGLF (Units.mk0 d hd_ne) * Matrix.GeneralLinearGroup.upperRightHom b := by
          apply Units.ext; apply Matrix.ext; intro i j
          fin_cases i <;> fin_cases j <;>
            simp [scalarGLF_coe, Matrix.GeneralLinearGroup.upperRightHom, h10, h00, b, d, mul_div_cancel₀ _ hd_ne]
        have hsm (z : HilbertHalfSpace F) : γ • z = Matrix.GeneralLinearGroup.upperRightHom b • z := by
          rw [hmat, gl2_mul_smul, scalarGLF_smul]
        have hfix := qExp_fixed_of_eta_smul_eq pkg (transQSeriesHom D.M_hi b)
          (transQSeriesHom_injective D.M_hi b)
          (fun hf ↦ isConvergentQSeries_transQSeriesHom D.M_hi b hf)
          (fun z hz ↦ by simpa only [← hsm z] using pkg.hη_inv γ hγ z hz) (chartToB D φ a)
        rw [chartQExpℂ_toB_val] at hfix
        refine (transQSeriesHom_eq_self_iff D.M_hi b _).mp hfix ν ?_
        change complexBaseHom U.S.OUnr φ ((D.φ a).1.1.coeff ν) ≠ 0
        exact fun h0 ↦ hne (hbase_inj (h0.trans (map_zero _).symm)) }

end StabTighten

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
