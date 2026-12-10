module

public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.LatticeOrbitLevel
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.StabilizerRigidity
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Silliman.Rationality.RMLatticeOrbit
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.Ext
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Automorphy Factor vs Uniformisation Determinant (`LatticeOrbitDet`)

Combines `LatticeOrbitLevel` and `StabilizerRigidity` to prove
`automorphyFactor_mul_det_eq_one_of_ηU_eq`: whenever `γ ∈ augThetaLevelGroup P cl e n r hM`
satisfies `X.ηU (γ • τ) = X.ηU τ` and `Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F` matches
`X.u (γ • τ)` to `X.u τ`, we have `automorphyFactor (k : ℤ) γ τ * Φ.toLinearMap.det ^ k = 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex NumberField NumberField.InfinitePlace Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli New
  TauCeti TauCeti.HilbertModular
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Main automorphy-factor vs determinant identity:
whenever `γ ∈ augThetaLevelGroup P cl e n r hM` satisfies `X.ηU (γ • τ) = X.ηU τ` and
`Φ` is the `RMComplexSpace F`-equivariance matching `X.u (γ • τ)` to `X.u τ`, we have
`automorphyFactor (k : ℤ) γ τ * Φ.toLinearMap.det ^ k = 1` for all `k : ℕ`. -/
theorem automorphyFactor_mul_det_eq_one_of_ηU_eq (P : PolarizationData F)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {n r : ℕ}
    (hn : Odd n) (hr : Odd r) (hr1 : 1 < r) (i : ℕ)
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0)
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    {γ : GL (Fin 2) F} (hγ : γ ∈ augThetaLevelGroup P cl e n r hM)
    {τ : HilbertHalfSpace F} (hη : X.ηU (γ • τ) = X.ηU τ)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F)
    (hΦ_exp : ∀ z, (transportUniformisation hη (X.u (γ • τ))).expMap z = (X.u τ).expMap (Φ z))
    (k : ℕ) :
    automorphyFactor (k : ℤ) γ τ * Φ.toLinearMap.det ^ k = 1 := by
  have hK0 : r * r * n ≠ 0 :=
    (mul_pos (mul_pos (by omega) (by omega)) hn.pos).ne'
  have hK3 : 3 ≤ r * r * n := by
    have hn1 : 1 ≤ n := hn.pos
    nlinarith
  obtain ⟨Φ₀, hΦ₀_exp, hΦ₀_smul, hl, hl', htor⟩ :=
    exists_equiv_of_transported_uniformisation P cl X hη
  have hclm : Φ.toContinuousLinearMap = Φ₀.toContinuousLinearMap :=
    (X.u τ).linear_ext fun y ↦ (hΦ_exp y).symm.trans (hΦ₀_exp y)
  have hΦ_eq : Φ = Φ₀ := DFunLike.ext Φ Φ₀ fun z ↦
    congrArg (fun T : RMComplexSpace F →L[ℂ] RMComplexSpace F ↦ T z) hclm
  rw [hΦ_eq]
  obtain ⟨γ_Φ, hγ_Φ_mem, hγ_Φ_smul, hΦ_denom⟩ :=
    exists_gammaPrincipal_level_with_denom P cl he hn hr hr1 i hK0 Φ₀ hΦ₀_smul hl hl' htor
  have hγ_K : γ ∈ GammaPrincipal P (natIdeal F hK0) cl := by
    obtain ⟨hGL, ha, ha1, hb, hc, hd, hd1, hdet⟩ :=
      (mem_GammaPrincipal_iff P (natIdeal F hM) cl).mp hγ.2
    have hle : ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        ((natIdeal F hK0).1 : FractionalIdeal (𝓞 F)⁰ F) := by
      intro x hx
      rw [FractionalIdeal.mem_coeIdeal] at hx ⊢
      obtain ⟨t, ht, rfl⟩ := hx
      refine ⟨t, Ideal.span_le.mpr ?_ ht, rfl⟩
      rintro _ rfl
      refine Ideal.mem_span_singleton.mpr ⟨((8 * polDegree (P.t cl) e : ℕ) : 𝓞 F), ?_⟩
      push_cast; ring
    have hmul {J : FractionalIdeal (𝓞 F)⁰ F} {y : F}
        (hy : y ∈ J * ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F)) :
        y ∈ J * ((natIdeal F hK0).1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (by gcongr : J * ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        J * ((natIdeal F hK0).1 : FractionalIdeal (𝓞 F)⁰ F)) hy
    exact (mem_GammaPrincipal_iff P (natIdeal F hK0) cl).mpr
      ⟨hGL, ha, hle ha1, hmul hb, hmul hc, hd, hle hd1, hdet⟩
  let δ : GL (Fin 2) F := γ⁻¹ * γ_Φ
  have hδ_mem : δ ∈ GammaPrincipal P (natIdeal F hK0) cl :=
    mul_mem (inv_mem hγ_K) hγ_Φ_mem
  have hδ_fix : δ • τ = τ := by
    change (γ⁻¹ * γ_Φ) • τ = τ
    rw [mul_smul, hγ_Φ_smul, inv_smul_smul]
  obtain ⟨a, hnorm_a, hδ_mat⟩ :=
    stabilizer_congruence_scalar_norm_one P cl hK3 hK0 hδ_mem hδ_fix
  have hγ_Φ_eq : γ_Φ = γ * δ := by simp [δ]
  have hdet_Φ : Φ₀.toLinearMap.det = ∏ w : InfinitePlace F, Φ₀ (fun _ ↦ 1) w := by
    let b := Pi.basisFun ℂ (InfinitePlace F)
    rw [← LinearMap.det_toMatrix b]
    have hmat : LinearMap.toMatrix b b Φ₀.toLinearMap =
        Matrix.diagonal fun w ↦ Φ₀ (fun _ ↦ 1) w := by
      ext w v
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change (Φ₀ : RMComplexSpace F →L[ℂ] RMComplexSpace F) (b v) w = _
      rw [apply_eq_mul_of_comm_rmIntAction (Φ₀ : RMComplexSpace F →L[ℂ] RMComplexSpace F) hΦ₀_smul,
        ContinuousLinearEquiv.coe_coe]
      simp only [b, Pi.basisFun_apply]
      split_ifs with hwv
      · subst hwv; rw [Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne hwv, mul_zero]
    rw [hmat, Matrix.det_diagonal]
  have hdenom_eq (w : InfinitePlace F) :
      Φ₀ (fun _ ↦ 1) w = (realEmb w ((a : 𝓞 F) : F) : ℂ) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) := by
    rw [hΦ_denom w, hγ_Φ_eq]
    have h10 : ((γ * δ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 =
        (γ : Matrix (Fin 2) (Fin 2) F) 1 0 * ((a : 𝓞 F) : F) := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hδ_mat]; simp
    have h11 : ((γ * δ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 =
        (γ : Matrix (Fin 2) (Fin 2) F) 1 1 * ((a : 𝓞 F) : F) := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hδ_mat]; simp
    change (realEmb w (((γ * δ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (τ w : ℂ) +
        (realEmb w (((γ * δ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ) = _
    rw [h10, h11, map_mul, map_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    change _ = _ * ((realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (τ w : ℂ) +
      (realEmb w ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ))
    ring
  have hdet_prod : Φ₀.toLinearMap.det =
      ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w γ) (τ w) := by
    rw [hdet_Φ]
    simp_rw [hdenom_eq, Finset.prod_mul_distrib]
    have ha_prod : (∏ w : InfinitePlace F, (realEmb w ((a : 𝓞 F) : F) : ℂ)) = 1 := by
      rw [← Complex.ofReal_prod, prod_realEmb_eq_norm_rat, hnorm_a, Rat.cast_one, Complex.ofReal_one]
    rw [ha_prod, one_mul]
  obtain ⟨v, hdet_v, -⟩ := exists_unit_of_mem_augThetaLevelGroup P cl e n r hM hγ
  have hdet_norm : detNormFactor (k : ℤ) γ = 1 := by
    have hv_sq : Algebra.norm ℤ ((v : 𝓞 F) ^ 2) = 1 := by
      rw [map_pow]; exact Int.isUnit_sq (v.isUnit.map (Algebra.norm ℤ))
    have hq : Algebra.norm ℚ (γ.det : F) = 1 := by
      rw [hdet_v, ← map_pow (algebraMap (𝓞 F) F), ← Algebra.coe_norm_int]
      exact_mod_cast hv_sq
    rw [detNormFactor, hq, Rat.cast_one, abs_one, Real.one_rpow, Complex.ofReal_one]
  rw [automorphyFactor, hdet_norm, one_mul, hdet_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  have hden_ne : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero k hden_ne)]

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
