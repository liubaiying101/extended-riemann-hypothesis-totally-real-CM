module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.MinorEval
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.Glue
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactCuspMinorQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonDeriv
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatThetaZDeriv
import Lib.Speed
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Exact Even-Cusp Minor Constant and Voronoi Nonvanishing

Proves `evenCusp_minor_det_exact` (with exact constant `evenCuspDlogConst`) and
`exists_evenCuspMinor_det_not_mem` (Voronoi mod-`p` nonvanishing).
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal NumberField NumberField.InfinitePlace TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ExactMinorVoronoi

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Exact weight-1 complex dlog normalization constant at cusp `γ` (for a sign `s : ℤˣ`):
`s · (2πi)^g · |N(det γ)|^{-1/2} · N(P.t cl) · N(cuspU1 P cl γ) · √|disc(F)|`. -/
def evenCuspDlogConst (P : PolarizationData F) (cl : NarrowClassGroup F) (γ : GL (Fin 2) F)
    (s : ℤˣ) : ℂ :=
  ((s : ℤ) : ℂ) * (2 * Real.pi * Complex.I) ^ (Module.finrank ℚ F) *
    ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
    ((FractionalIdeal.absNorm (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
    (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)

omit [IsTotallyReal F] in
lemma evenCuspDlogConst_ne_zero (P : PolarizationData F) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) (s : ℤˣ) : evenCuspDlogConst P cl γ s ≠ 0 := by
  dsimp only [evenCuspDlogConst]
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hnΔ : (Algebra.norm ℚ (γ.det : F) : ℝ) ≠ 0 := by
    exact_mod_cast Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
  · exact Int.cast_ne_zero.mpr s.ne_zero
  · exact pow_ne_zero _ h2pi
  · exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hnΔ) _).ne'
  · exact Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (P.t cl).ne_zero)
  · exact Rat.cast_ne_zero.mpr (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (cuspU1 P cl γ).ne_zero)
  · exact Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F)))).ne'

/-- Exact analytic identity for any even cusp `γ`:
`(ϑ₀ τ)^g * (automorphyFactor 1 γ τ * (rmCoordSign F * det(∂_z(θ_{m l}/θ₀)(γ•τ, 0)))) = evenCuspDlogConst * (B_J.det⁻¹ * det(D_m τ))`
and `automorphyFactor 1 γ τ * θ₀(γ•τ, 0)² = L₂ * (ϑ₀ τ)²`. -/
theorem evenCusp_minor_det_exact (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ) :
    ∃ (s_sign : ℤˣ) (L₂ : ℂˣ),
      (∀ τ : HilbertHalfSpace F,
        automorphyFactor 1 γ τ * (rmLevelThetaCoord (P.t cl) (M.e cl) 1 (M.r cl) (γ • τ) 0 0) ^ 2 =
          (L₂ : ℂ) * (evenCuspTheta0Fn M cl hγ τ) ^ 2) ∧
      (∀ (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
        (τ : HilbertHalfSpace F),
        evenCuspTheta0Fn M cl hγ τ ≠ 0 →
        (evenCuspTheta0Fn M cl hγ τ) ^ (Module.finrank ℚ F) *
          (automorphyFactor 1 γ τ * ((RMChartMinorCtx.rmCoordSign F : ℂ) *
            Matrix.det (Matrix.of fun (i l : Fin (Module.finrank ℚ F)) ↦
              fderiv ℂ (fun z ↦
                rmLevelThetaCoord (P.t cl) (M.e cl) 1 (M.r cl) (γ • τ) (m l) z /
                rmLevelThetaCoord (P.t cl) (M.e cl) 1 (M.r cl) (γ • τ) 0 z)
                0 (Pi.single (rmPlaceEquiv F i) 1)))) =
          evenCuspDlogConst P cl γ s_sign *
            ((fracIdealBasisEmbMatrix (evenCuspDerivIdeal P cl γ)).det⁻¹ *
              Matrix.det (Matrix.of fun i l ↦ evenCuspDerivFn M cl hγ (m l) (rmPlaceEquiv F i) τ))) := by
  let g := Module.finrank ℚ F
  let J := evenCuspDerivIdeal P cl γ
  let B := fracIdealBasisEmbMatrix J
  have hB_ne : B.det ≠ 0 := det_fracIdealBasisEmbMatrix_ne_zero J
  obtain ⟨s_B, hs_B⟩ := det_fracIdealBasisEmbMatrix_eq_sign_mul J
  obtain ⟨L₂, P_fn, hL₂_ne, hP_ne, hP_sq, hθ₀_eq, hderiv_eq⟩ :=
    exists_evenCusp_pref_and_poisson M cl hγ
  let s_coord : ℤˣ := Equiv.Perm.sign
    (((Fintype.equivFinOfCardEq (rmCardInfinitePlace F)).symm).symm.trans (rmPlaceEquiv F))
  let s_sign : ℤˣ := s_coord * (-1 : ℤˣ) ^ g * s_B
  refine ⟨s_sign, Units.mk0 L₂ hL₂_ne, fun τ ↦ ?_, fun m τ hϑ_ne ↦ ?_⟩
  · rw [hθ₀_eq τ, mul_pow, ← mul_assoc, hP_sq τ]; rfl
  · have hθ_ne : rmLevelThetaCoord (P.t cl) (M.e cl) 1 (M.r cl) (γ • τ) 0 0 ≠ 0 := by
      rw [hθ₀_eq τ]; exact mul_ne_zero (hP_ne τ) hϑ_ne
    let D_mat : Matrix (Fin g) (Fin g) ℂ :=
      Matrix.of fun i l ↦ evenCuspDerivFn M cl hγ (m l) (rmPlaceEquiv F i) τ
    let diag_v : Fin g → ℂ := fun i ↦
      -(2 * Real.pi * Complex.I) * (evenCuspTheta0Fn M cl hγ τ)⁻¹ *
        UpperHalfPlane.denom (toGLReal (rmPlaceEquiv F i) γ) (τ (rmPlaceEquiv F i))
    have hM_eq : (Matrix.of fun (i l : Fin g) ↦
        fderiv ℂ (fun z ↦
          rmLevelThetaCoord (P.t cl) (M.e cl) 1 (M.r cl) (γ • τ) (m l) z /
          rmLevelThetaCoord (P.t cl) (M.e cl) 1 (M.r cl) (γ • τ) 0 z)
          0 (Pi.single (rmPlaceEquiv F i) 1)) = Matrix.diagonal diag_v * D_mat := by
      apply Matrix.ext; intro i l
      simp only [Matrix.of_apply, Matrix.diagonal_mul, diag_v, D_mat]
      rw [fderiv_thetaRatio_eq_rmThetaAbDeriv (P.t cl) (M.he cl) odd_one (M.hr cl) (m l) (γ • τ) hθ_ne,
        hθ₀_eq τ, mul_inv]
      simp only [Nat.cast_one, Complex.ofReal_one, one_mul]
      have hd := hderiv_eq (m l) (rmPlaceEquiv F i) τ
      have hP := hP_ne τ
      calc (P_fn τ)⁻¹ * (evenCuspTheta0Fn M cl hγ τ)⁻¹ *
            rmShiftPhase (P.t cl) (M.e cl) 1 (M.r cl) 0 (m l) *
            (2 * Real.pi * Complex.I * (M.r cl : ℂ) * (realEmb (rmPlaceEquiv F i) (M.e cl) : ℂ)) *
            rmThetaAbDeriv (M.e cl) 1 _ _ (rmPlaceEquiv F i) (γ • τ)
          = (P_fn τ)⁻¹ * (evenCuspTheta0Fn M cl hγ τ)⁻¹ * (2 * Real.pi * Complex.I) *
              (rmShiftPhase (P.t cl) (M.e cl) 1 (M.r cl) 0 (m l) *
                ((M.r cl : ℂ) * (realEmb (rmPlaceEquiv F i) (M.e cl) : ℂ)) *
                rmThetaAbDeriv (M.e cl) 1 _ _ (rmPlaceEquiv F i) (γ • τ)) := by ring
        _ = (P_fn τ)⁻¹ * (evenCuspTheta0Fn M cl hγ τ)⁻¹ * (2 * Real.pi * Complex.I) *
              (P_fn τ * (-UpperHalfPlane.denom (toGLReal (rmPlaceEquiv F i) γ) (τ (rmPlaceEquiv F i)) *
                evenCuspDerivFn M cl hγ (m l) (rmPlaceEquiv F i) τ)) := by rw [hd]
        _ = _ := by field_simp [hP]
    have hprod_den : (∏ i : Fin g, UpperHalfPlane.denom (toGLReal (rmPlaceEquiv F i) γ)
        (τ (rmPlaceEquiv F i))) *
        (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ^ (-(1 : ℤ))) = 1 := by
      rw [Fintype.prod_equiv (rmPlaceEquiv F) _ (fun w ↦ UpperHalfPlane.denom (toGLReal w γ) (τ w)) (fun _ ↦ rfl),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun w _ ↦ by
        rw [zpow_neg_one]; exact mul_inv_cancel₀ (UpperHalfPlane.denom_ne_zero _ _)
    have hdet_diag : (Matrix.diagonal diag_v).det =
        (-1 : ℂ) ^ g * (2 * Real.pi * Complex.I) ^ g * (evenCuspTheta0Fn M cl hγ τ)⁻¹ ^ g *
          ∏ i : Fin g, UpperHalfPlane.denom (toGLReal (rmPlaceEquiv F i) γ) (τ (rmPlaceEquiv F i)) := by
      rw [Matrix.det_diagonal]; dsimp only [diag_v]
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      rw [show (-(2 * Real.pi * Complex.I) : ℂ) = (-1 : ℂ) * (2 * Real.pi * Complex.I) by ring, mul_pow]
    have hC_eq : ((s_coord : ℤ) : ℂ) * (-1 : ℂ) ^ g * (2 * Real.pi * Complex.I) ^ g *
        detNormFactor 1 γ * B.det = evenCuspDlogConst P cl γ s_sign := by
      have hNJ : ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) =
          ((|(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ : ℝ) : ℂ) *
            ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) *
            ((FractionalIdeal.absNorm (cuspU1 P cl γ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ) := by
        dsimp only [J, evenCuspDerivIdeal]
        rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, coe_toPrincipalIdeal,
          map_mul, map_mul, map_inv₀, absNorm_spanSingleton_eq,
          Rat.cast_mul, Rat.cast_mul, Rat.cast_inv, ← Complex.ofReal_ratCast, Rat.cast_abs,
          ← Complex.ofReal_inv]
      have hrpow : (|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((1 : ℝ) / 2) : ℝ) *
          |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ =
          |(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ (-(1 / 2 : ℝ)) := by
        have hpos : 0 < |(Algebra.norm ℚ (γ.det : F) : ℝ)| :=
          abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero)
        rw [← Real.rpow_neg_one, ← Real.rpow_add hpos]; congr 1; norm_num
      have hrpowC : detNormFactor 1 γ * ((|(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ : ℝ) : ℂ) =
          ((|(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
        dsimp only [detNormFactor]; rw [Int.cast_one, ← Complex.ofReal_mul, hrpow]
      rw [hs_B, hNJ, evenCuspDlogConst]
      have hsC : ((s_sign : ℤ) : ℂ) = ((s_coord : ℤ) : ℂ) * (-1 : ℂ) ^ g * ((s_B : ℤ) : ℂ) := by
        dsimp only [s_sign]; push_cast; rfl
      rw [hsC, ← hrpowC]; ring
    rw [hM_eq, Matrix.det_mul, hdet_diag, automorphyFactor, ← hC_eq,
      show (RMChartMinorCtx.rmCoordSign F : ℂ) = ((s_coord : ℤ) : ℂ) from rfl]
    have hϑg : (evenCuspTheta0Fn M cl hγ τ) ^ g * (evenCuspTheta0Fn M cl hγ τ)⁻¹ ^ g = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hϑ_ne, one_pow]
    calc _ = ((evenCuspTheta0Fn M cl hγ τ) ^ g * (evenCuspTheta0Fn M cl hγ τ)⁻¹ ^ g) *
            ((∏ i : Fin g, UpperHalfPlane.denom (toGLReal (rmPlaceEquiv F i) γ) (τ (rmPlaceEquiv F i))) *
              (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ^ (-(1 : ℤ)))) *
            (((s_coord : ℤ) : ℂ) * (-1 : ℂ) ^ g * (2 * Real.pi * Complex.I) ^ g * detNormFactor 1 γ) *
            D_mat.det := by ring
      _ = _ := by
          rw [hϑg, hprod_den, one_mul, one_mul]
          change _ = _ * B.det * (B.det⁻¹ * D_mat.det)
          field_simp [hB_ne]

/-- Voronoi nonvanishing of `(evenCuspMinorMat M cl hγ i₃).det` modulo any ideal `I` of `M.OGlob`
whose intersection with `ℤ` lies in `p ℤ`. -/
theorem exists_evenCuspMinor_det_not_mem (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    {I : Ideal M.OGlob} (hI : ∀ z : ℤ, (z : M.OGlob) ∈ I → (p : ℤ) ∣ z) :
    ∃ (i₃ : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
      (μ : PosSupport (evenCuspQLat M cl γ)),
      (evenCuspMinorMat M cl hγ i₃).det.coeff μ ∉ I := by
  classical
  let g := Module.finrank ℚ F
  let e := M.e cl; let r := M.r cl; let Δ : F := (γ.det : F)
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive (M.he cl).2.1
  have hΔ0 : Δ ≠ 0 := γ.det.ne_zero
  have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr (M.hr cl).pos.ne'
  let e_f : F := e / Δ
  have he_f : NumberField.IsTotallyPositive e_f :=
    isTotallyPositive_div (M.he cl).2.1 (mem_GL2Plus_iff.mp hγ.1)
  let Λ : Submodule ℤ F :=
    ((cuspDualU1 he0 γ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  let Λ' : Submodule ℤ F :=
    ((evenCuspVoronoiIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
  let J := evenCuspDerivIdeal P cl γ
  have hΛ : Λ ≤ Λ' := fun x hx ↦ cuspDualU1_le_invP_mul_cuspU1 P cl (M.he cl).1 he0 γ hx
  have hr2 : (2 : ℚ) < (r : ℚ) := by
    have h3 : 3 ≤ r := M.hr3 cl
    exact_mod_cast (show 2 < r by omega)
  have hspan : Submodule.span ℤ (voronoiSet Λ Λ' (traceForm e_f) (r : ℚ)) = Λ' :=
    span_voronoiSet_traceForm_of_le he_f (evenCuspVoronoiIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F)
      hΛ le_rfl hr2
  have hscale_eq : FractionalIdeal.spanSingleton (𝓞 F)⁰ e_f *
      (evenCuspVoronoiIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F) = (J : FractionalIdeal (𝓞 F)⁰ F) := by
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ (e / Δ) *
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * _ * _) =
      ((toPrincipalIdeal (𝓞 F) F γ.det)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ).val * _ * _
    rw [Units.val_inv_eq_inv_val, coe_toPrincipalIdeal, spanSingleton_inv,
      ← mul_assoc, ← mul_assoc, ← map_mul]; congr 3
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ he0, one_mul]
  let scEqv : ↥(Submodule.restrictScalars ℤ ((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) ≃ₗ[ℤ] ↥Λ' :=
    { toFun := fun z ↦ ⟨e_f⁻¹ * z.1, by
        have h : z.1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ e_f *
            (evenCuspVoronoiIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F) := hscale_eq.symm ▸ z.2
        obtain ⟨w, hw, hwz⟩ := mem_singleton_mul.mp h
        change e_f⁻¹ * z.1 ∈ (evenCuspVoronoiIdeal M cl γ : FractionalIdeal (𝓞 F)⁰ F)
        rwa [hwz, inv_mul_cancel_left₀ (div_ne_zero he0 hΔ0)]⟩
      invFun := fun w ↦ ⟨e_f * w.1, hscale_eq ▸ mem_singleton_mul.mpr ⟨w.1, w.2, rfl⟩⟩
      left_inv := fun z ↦ Subtype.ext (mul_inv_cancel_left₀ (div_ne_zero he0 hΔ0) z.1)
      right_inv := fun w ↦ Subtype.ext (inv_mul_cancel_left₀ (div_ne_zero he0 hΔ0) w.1)
      map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun k z ↦ Subtype.ext (by simp [zsmul_eq_mul, mul_left_comm]) }
  let bV : Module.Basis (Fin g) ℤ ↥Λ' := (fracIdealZBasis J).map scEqv
  obtain ⟨c_v, hc_vor, hdet⟩ :=
    exists_det_not_dvd_of_span_eq_submodule bV (Fact.out : p.Prime) hspan
  choose i₃ y₀ hy₀ using fun l : Fin g ↦ exists_levelIndex_of_mem_voronoiIdeal M cl γ (c_v l).2
  let ν : Fin g → PosSupport (evenCuspQLat M cl γ) := fun l ↦
    ⟨evenCuspQuad e γ ((y₀ l : F) - evenCuspShiftY M cl γ (i₃ l)),
      evenCuspQuad_mem_qLat M cl γ (i₃ l) (y₀ l).2,
      evenCuspQuad_posSupport (M.he cl).2.1 hγ.1 _⟩
  have hquad_eq (x : F) : evenCuspQuad e γ x = ((1 / 2 : ℚ) • e_f) * x ^ 2 := by
    dsimp only [evenCuspQuad, e_f, Δ] at hΔ0 ⊢
    rw [Algebra.smul_def, map_div₀, map_one, map_ofNat]; field_simp [hΔ0]
  have hr_smul (l : Fin g) : ((r : ℚ)⁻¹ • (c_v l : F)) = (r : F)⁻¹ * (c_v l : F) := by
    rw [Algebra.smul_def, map_inv₀, map_natCast]
  have hν (l : Fin g) : (ν l).1 = (1 / 2 : ℚ) • e_f * ((r : ℚ)⁻¹ • (c_v l : F)) ^ 2 := by
    change evenCuspQuad e γ _ = _; rw [hy₀ l, hquad_eq, hr_smul]
  have hsupp (l j : Fin g) (μ : PosSupport (evenCuspQLat M cl γ))
      (hμ : (evenCuspMinorMat M cl hγ i₃ l j).coeff μ ≠ 0) :
      ∃ x ∈ Λ, μ.1 = (1 / 2 : ℚ) • e_f * ((r : ℚ)⁻¹ • (c_v l : F) + x) ^ 2 := by
    by_contra hno; apply hμ
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    exfalso; apply hno
    have hq := (Set.Finite.mem_toFinset _).mp hy
    refine ⟨(y : F) - (y₀ l : F), (cuspDualU1 he0 γ : Submodule (𝓞 F) F).sub_mem y.2 (y₀ l).2, ?_⟩
    rw [← hq, hquad_eq, hr_smul, ← hy₀ l]; congr 2; ring
  let u : Fin g → M.OGlob := fun l ↦ (evenCuspPhaseUnit M cl hγ (i₃ l) (y₀ l) : M.OGlob)
  let C_int : Matrix (Fin g) (Fin g) ℤ := (bV.toMatrix c_v).transpose
  have hlead (l j : Fin g) :
      (evenCuspMinorMat M cl hγ i₃ l j).coeff (ν l) = u l * (C_int.map (Int.castRingHom M.OGlob)) l j := by
    have hfib : (finite_evenCuspQuad_fiber he0 γ (evenCuspShiftY M cl γ (i₃ l)) (ν l).1).toFinset =
        {y₀ l} := by
      ext y; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      refine ⟨fun hq ↦ ?_, fun h ↦ by subst h; rfl⟩
      by_contra hne
      have hx0 : (y : F) - (y₀ l : F) ≠ 0 := sub_ne_zero.mpr (mt Subtype.ext hne)
      have hxΛ : (y : F) - (y₀ l : F) ∈ Λ :=
        (cuspDualU1 he0 γ : Submodule (𝓞 F) F).sub_mem y.2 (y₀ l).2
      have hlt := unique_min_of_mem_voronoiSet (traceForm_symm e_f) (traceForm_pos he_f)
        (hc_vor l) ((y : F) - (y₀ l : F)) hxΛ hx0
      have htr_eq : Algebra.trace ℚ F (evenCuspQuad e γ ((y : F) - evenCuspShiftY M cl γ (i₃ l))) =
          Algebra.trace ℚ F (ν l).1 := congrArg (Algebra.trace ℚ F) hq
      have htr_f (z : F) : Algebra.trace ℚ F ((1 / 2 : ℚ) • e_f * z ^ 2) = (1 / 2 : ℚ) * traceForm e_f z z := by
        rw [sq, smul_mul_assoc, ← mul_assoc, map_smul, smul_eq_mul, traceForm_apply]
      rw [hquad_eq, hν l, htr_f, htr_f,
        show (y : F) - evenCuspShiftY M cl γ (i₃ l) = (r : ℚ)⁻¹ • (c_v l : F) + ((y : F) - (y₀ l : F)) by
          rw [hr_smul, ← hy₀ l]; ring] at htr_eq
      linarith
    change (∑ y ∈ _, _) = _
    rw [hfib, Finset.sum_singleton]
    have hsub_eq : (⟨((r : F) * e / Δ) * ((y₀ l : F) - evenCuspShiftY M cl γ (i₃ l)),
        mul_sub_evenCuspShiftY_mem_derivIdeal M cl γ (i₃ l) (y₀ l).2⟩ :
        ↥(Submodule.restrictScalars ℤ ((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F))) =
        scEqv.symm (c_v l) := by
      apply Subtype.ext; change ((r : F) * e / Δ) * _ = (e / Δ) * (c_v l : F)
      rw [hy₀ l]; dsimp only [r, e, Δ] at hrF hΔ0 ⊢; field_simp [hrF, hΔ0]
    rw [hsub_eq]
    simp [u, C_int, bV, J, Module.Basis.toMatrix_apply]
  have hdet' : ¬ (p : ℤ) ∣ C_int.det := by rw [Matrix.det_transpose]; exact hdet
  exact ⟨i₃, exists_coeff_det_not_mem_of_intMatrix he_f (by norm_num : (0 : ℚ) < 1 / 2)
    (evenCuspMinorMat M cl hγ i₃) (fun l ↦ (c_v l : F)) hc_vor ν hν hsupp
    u (fun l ↦ (evenCuspPhaseUnit M cl hγ (i₃ l) (y₀ l)).isUnit) C_int hlead hI hdet'⟩

end ExactMinorVoronoi

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
