module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabArithmetic
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.StabChartTighten
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.StabChartTightenAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.PrincipalTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FiberInv
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinorTubeQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchLattice
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabRMHodgeBwd
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatThetaZDeriv
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspLatticeSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cusp-Stabilizer Invariance of Weight-1 Slash Theta Minors

Proves exact `+1` unit-norm and unipotent-sign elimination for `pkg.Γ_stab`, invariance of
`X.ηU (γ' • ·)` and `rmSlash1MinorFn` under `stabUnitGroup pkg.Γ_stab` and unipotent elements of
`pkg.Γ_stab` (as well as left `E12 m_shift`), and `qSeries_supp_le_stabLattice_of_unip_inv`.
-/

@[expose] public section

noncomputable section

open Complex Filter FractionalIdeal IsLocalRing NumberField NumberField.InfinitePlace TauCeti
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section StabSlash1

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Weight-1 slashed theta-ratio Jacobian determinant `automorphyFactor 1 γ τ * (rmCoordSign * det ∂_z(θ_{m l}/θ₀)(γ•τ, 0))`. -/
def rmSlash1MinorFn (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    (γ : GL (Fin 2) F)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
    (τ : HilbertHalfSpace F) : ℂ :=
  automorphyFactor 1 γ τ * ((RMChartMinorCtx.rmCoordSign F : ℂ) *
    Matrix.det (Matrix.of fun (i l : Fin (Module.finrank ℚ F)) ↦
      fderiv ℂ (fun z ↦
        rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (γ • τ) (m l) z /
        rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (γ • τ) 0 z)
        0 (Pi.single (rmPlaceEquiv F i) 1)))

lemma automorphyFactor_one_mul {g₁ g₂ : GL (Fin 2) F} (h₁ : g₁ ∈ GL2Plus F) (h₂ : g₂ ∈ GL2Plus F)
    (τ : HilbertHalfSpace F) :
    automorphyFactor 1 (g₁ * g₂) τ = automorphyFactor 1 g₁ (g₂ • τ) * automorphyFactor 1 g₂ τ := by
  have h := congrFun (slash_mul 1 h₁ h₂ (fun _ ↦ 1)) τ
  simp only [slash, mul_one] at h
  rw [h, mul_comm]

lemma automorphyFactor_one_E12 (b : F) (τ : HilbertHalfSpace F) :
    automorphyFactor 1 (E12 b) τ = 1 := by
  have hdet : ((E12 b).det : F) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, E12_coe]; simp
  simp [automorphyFactor, detNormFactor, hdet, UpperHalfPlane.denom, toGLReal, E12_coe]

lemma automorphyFactor_one_diag_unit_inv (u : (𝓞 F)ˣ) (hnorm : Algebra.norm ℤ (u : 𝓞 F) = 1)
    (τ : HilbertHalfSpace F) :
    automorphyFactor 1
      (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹)) τ = 1 := by
  let uF := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  have hdet : ((diagGLF uF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹)).det : F) = 1 := by
    simp [diagGLF, uF]
  have hden (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w (diagGLF uF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹))) (τ w) =
        (realEmb w (algebraMap (𝓞 F) F (u : 𝓞 F)) : ℂ)⁻¹ := by
    simp [UpperHalfPlane.denom, toGLReal, diagGLF, uF, Units.val_inv_eq_inv_val]
  rw [automorphyFactor, detNormFactor, hdet, map_one, Rat.cast_one, abs_one, Real.one_rpow,
    Complex.ofReal_one, one_mul]
  have hprod : (∏ w : InfinitePlace F, (realEmb w (algebraMap (𝓞 F) F (u : 𝓞 F)) : ℂ)) = 1 := by
    rw [← Complex.ofReal_prod, prod_realEmb_eq_norm, ← Algebra.coe_norm_int, hnorm,
      Int.cast_one, Rat.cast_one, Complex.ofReal_one]
  rw [Finset.prod_congr rfl fun w _ ↦ by rw [hden w, zpow_neg_one, inv_inv]]
  exact hprod

lemma diag_unit_inv_smul_eq_scaleUnitTau (u : (𝓞 F)ˣ)
    (hu2 : u ^ 2 ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (τ : HilbertHalfSpace F) :
    diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
      (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹) • τ = scaleUnitTau (u ^ 2) hu2 τ := by
  let uF := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
  let D := diagGLF uF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹)
  have hD : D ∈ GL2Plus F := det_one_mem_GL2Plus (by simp [D, diagGLF, uF])
  funext w; apply UpperHalfPlane.ext
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hD w)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, D, diagGLF, uF, scaleUnitTau,
    sq, map_mul, mul_assoc]; ring

lemma e12_rmLevelThetaCoord_zero_eq (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) {m_s : F}
    (hm : m_s ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) *
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (z : HilbertHalfSpace F) :
    rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (E12 m_s • z) 0 0 =
      rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) z 0 0 := by
  obtain ⟨β', hβ', rfl⟩ := (mem_spanSingleton_mul_iff two_ne_zero).mp hm
  have heβ : M.e c * β' ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [coe_periodIdeal_eq_inv_mul_dual] at hβ'
    have h := FractionalIdeal.mul_mem_mul (M.he c).1 hβ'
    rwa [← mul_assoc, mul_inv_cancel₀ (P.t c).ne_zero, one_mul] at h
  rw [rmLevelThetaCoord_zero_zero_eq_rmThetaAb (P.t c) (M.he c) odd_one (M.hr c) 0,
    rmLevelThetaCoord_zero_zero_eq_rmThetaAb (P.t c) (M.he c) odd_one (M.hr c) 0,
    rmShiftPhase_zero_zero, one_mul, one_mul, rmThetaAb, rmThetaAb, rmClassicalTheta, rmClassicalTheta]
  refine tsum_congr fun x ↦ ?_
  have hu0 : rmLevelU0 (P.t c) (M.e c) (M.r c * M.r c * 1) 0 = 0 := by simp [rmLevelU0]
  have hu1 : rmLevelU1 (P.t c) (M.e c) (M.r c * M.r c * 1) 0 = 0 := by simp [rmLevelU1]
  have hsm (w : InfinitePlace F) : ((E12 (2 * β') • z) w : ℂ) =
      (z w : ℂ) + 2 * (realEmb w β' : ℂ) := by
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos (E12_mem_GL2Plus _) w)]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, Matrix.GeneralLinearGroup.map_apply,
      E12_coe, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero,
      Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, zero_add, _root_.div_one,
      map_mul, map_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hd : M.e c * β' * ((x : F) ^ 2) ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_comm, show (x : F) ^ 2 = algebraMap (𝓞 F) F (x ^ 2) by push_cast; rfl, ← Algebra.smul_def]
    exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (x ^ 2) heβ
  rw [rmThetaTerm, rmThetaTerm]
  conv_rhs => rw [← one_mul (Complex.exp _), ← exp_two_pi_I_trace_eq_one_of_mem_dual hd]
  rw [← Complex.exp_add]; congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hsm w, hu0, hu1]
  simp only [Nat.cast_one, Complex.ofReal_one, one_mul, mul_zero, add_zero, map_zero,
    Complex.ofReal_zero, map_mul, map_pow, Complex.ofReal_mul, Complex.ofReal_pow]; ring

lemma hm_shift_mem_two_period (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F)
    {m_s : F} (hm : m_s ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * orbitMOdd M c : ℕ) : F) *
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) :
    m_s ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) *
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
  have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * orbitMOdd M c : ℕ) : F) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) := by
    intro x hx; rw [mem_spanSingleton] at hx ⊢
    obtain ⟨r, rfl⟩ := hx; refine ⟨r * (orbitMOdd M c : 𝓞 F), ?_⟩
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, Nat.cast_mul, Nat.cast_ofNat]; ring
  exact mul_le_mul_of_nonneg_right hle (FractionalIdeal.zero_le _) hm

lemma e12_stab_etaU_and_slash1Minor (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) {m_s : F}
    (hm : m_s ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * orbitMOdd M c : ℕ) : F) *
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    {h : GL (Fin 2) F} (hh : h ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    (M.X c).ηU ((E12 m_s * h) • τ) = (M.X c).ηU (h • τ) ∧
    (rmLevelThetaCoord (P.t c) (M.e c) 1 (M.r c) (h • τ) 0 0 ≠ 0 →
      ∀ m, rmSlash1MinorFn M c (E12 m_s * h) m τ = rmSlash1MinorFn M c h m τ) := by
  let _ : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let e := M.e c; let he := M.he c; let r := M.r c; let L := r ^ M.i c * (r * r * 1)
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hL : L ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne')
    (mul_ne_zero (mul_ne_zero (M.hr c).pos.ne' (M.hr c).pos.ne') one_ne_zero)
  let 𝔨 := rmLevelIdeal (P.t c) he.1 he0 hL
  have hm_𝔨 : m_s ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) * (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * orbitMOdd M c : ℕ) : F) ≤
        (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hd_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (polDegree (P.t c) e : F) ≤
          FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
        have hp := mul_le_mul_of_nonneg_right (polDegree_mul_inv_e_P_le (P.t c) he)
          (FractionalIdeal.zero_le (FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹))
        rw [one_mul, map_mul] at hp
        have hL_eq : FractionalIdeal.spanSingleton (𝓞 F)⁰ (polDegree (P.t c) e : F) *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * (P.t c : FractionalIdeal (𝓞 F)⁰ F) *
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) =
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (polDegree (P.t c) e : F) := by
          calc _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (polDegree (P.t c) e : F) *
                  (FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * FractionalIdeal.spanSingleton (𝓞 F)⁰ e) *
                  ((P.t c : FractionalIdeal (𝓞 F)⁰ F) * (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by ac_rfl
            _ = _ := by rw [← map_mul, inv_mul_cancel₀ he0, map_one, mul_one, mul_inv_cancel₀ (P.t c).ne_zero, mul_one]
        rwa [hL_eq] at hp
      rw [coe_rmLevelIdeal, show ((2 * orbitMOdd M c : ℕ) : F) = (2 : F) * ((L : F) * (polDegree (P.t c) e : F)) by
        dsimp only [orbitMOdd, L, e, r]; push_cast; ring, map_mul, map_mul, map_mul, mul_assoc]
      have h2_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) ≤ 1 :=
        spanSingleton_le_iff_mem.mpr ((mem_one_iff (𝓞 F)⁰).mpr ⟨(2 : 𝓞 F), map_ofNat _ 2⟩)
      calc _ ≤ 1 * (FractionalIdeal.spanSingleton (𝓞 F)⁰ (L : F) *
              (FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)) :=
            mul_le_mul' h2_le (mul_le_mul_of_nonneg_left hd_le (FractionalIdeal.zero_le _))
        _ = _ := one_mul _
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (FractionalIdeal.zero_le _) hm
  have hdet : ((E12 m_s).det : F) = 1 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, E12_coe]; simp
  have hgp : E12 m_s ∈ GammaPrincipal P 𝔨 c :=
    (mem_GammaPrincipal_iff P 𝔨 c).mpr
      ⟨E12_mem_GL2Plus _,
       by rw [E12_coe]; exact one_mem_one (𝓞 F)⁰,
       by rw [E12_coe]; simp,
       by rw [E12_coe]; exact hm_𝔨,
       by rw [E12_coe]; exact zero_mem _,
       by rw [E12_coe]; exact one_mem_one (𝓞 F)⁰,
       by rw [E12_coe]; simp,
       ⟨1, Units.ext (by rw [map_one, Units.val_one, hdet])⟩⟩
  have htr0 : ∀ u₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F),
      ∃ k : ℤ, Algebra.trace ℚ F
        (e * ((E12 m_s : Matrix (Fin 2) (Fin 2) F) 0 1 * (E12 m_s : Matrix (Fin 2) (Fin 2) F) 1 1) * u₀ ^ 2) = 2 * k := by
    intro u₀ hu₀
    obtain ⟨β', hβ', hms⟩ := (mem_spanSingleton_mul_iff two_ne_zero).mp (hm_shift_mem_two_period M c hm)
    obtain ⟨r₀, rfl⟩ := (mem_one_iff (𝓞 F)⁰).mp hu₀
    rw [coe_periodIdeal_eq_inv_mul_dual] at hβ'
    have heβ : e * β' ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have := FractionalIdeal.mul_mem_mul he.1 hβ'
      rwa [← mul_assoc, mul_inv_cancel₀ (P.t c).ne_zero, one_mul] at this
    have hd : e * β' * (algebraMap (𝓞 F) F r₀) ^ 2 ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_comm, ← map_pow, ← Algebra.smul_def]
      exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (r₀ ^ 2) heβ
    obtain ⟨k, hk⟩ := (mem_dual (A := ℤ) (K := ℚ) (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)).mp
      hd 1 (one_mem_one (𝓞 F)⁰)
    rw [Algebra.traceForm_apply, mul_one] at hk
    refine ⟨k, ?_⟩
    rw [E12_coe]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, hms]
    rw [show e * (2 * β') * (algebraMap (𝓞 F) F r₀) ^ 2 =
        (2 : ℚ) • (e * β' * (algebraMap (𝓞 F) F r₀) ^ 2) by rw [Algebra.smul_def, map_ofNat]; ring,
      map_smul, smul_eq_mul, ← hk]; rfl
  have htr1 : ∀ u₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F),
      ∃ k : ℤ, Algebra.trace ℚ F
        (e * ((E12 m_s : Matrix (Fin 2) (Fin 2) F) 0 0 * (E12 m_s : Matrix (Fin 2) (Fin 2) F) 1 0) * u₁ ^ 2) = 2 * k :=
    fun _ _ ↦ ⟨0, by rw [E12_coe]; simp⟩
  obtain ⟨hη, hexp⟩ := rm_stab_etaU_and_expMap_of_trace P c he odd_one (M.hr c) (M.hr3 c)
    (M.hpad c) (M.i c) (M.isUnit_card_base c) (M.X c) hdet hgp htr0 htr1 (h • τ)
  refine ⟨by rwa [gl2_mul_smul], fun hθ₀ m ↦ ?_⟩
  have hθ₀' : rmLevelThetaCoord (P.t c) e 1 r (E12 m_s • (h • τ)) 0 0 ≠ 0 := by
    rwa [e12_rmLevelThetaCoord_zero_eq M c (hm_shift_mem_two_period M c hm)]
  have hdet_eq := thetaRatio_det_fderiv_moebius_det_one P c he odd_one (M.hr c)
    (by have := M.hr3 c; omega) (M.i c) (M.X c) hdet (h • τ) hexp hθ₀ hθ₀' m
  rw [automorphyFactor_one_E12, one_mul] at hdet_eq
  dsimp only [rmSlash1MinorFn]
  rw [automorphyFactor_one_mul (E12_mem_GL2Plus _) hh τ, automorphyFactor_one_E12, one_mul,
    gl2_mul_smul, hdet_eq]

lemma unit_norm_eq_one_of_conj_mem_rmLevelIdeal (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) (h : GL (Fin 2) F) (u : (𝓞 F)ˣ)
    (hgp : h * diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹) * h⁻¹ ∈
      GammaPrincipal P (rmLevelIdeal (P.t c) (M.he c).1
        (ne_zero_of_isTotallyPositive (M.he c).2.1)
        (mul_ne_zero (pow_ne_zero (M.i c) (M.hr c).pos.ne')
          (mul_ne_zero (mul_ne_zero (M.hr c).pos.ne' (M.hr c).pos.ne') one_ne_zero))) c) :
    Algebra.norm ℤ (u : 𝓞 F) = 1 := by
  let r := M.r c; let L := r ^ M.i c * (r * r * 1)
  have he0 := ne_zero_of_isTotallyPositive (M.he c).2.1
  have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr (M.hr c).pos.ne'
  have hL : L ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne')
    (mul_ne_zero (mul_ne_zero (M.hr c).pos.ne' (M.hr c).pos.ne') one_ne_zero)
  let 𝔨 := rmLevelIdeal (P.t c) (M.he c).1 he0 hL
  let D := diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
    (Units.map (algebraMap (𝓞 F) F).toMonoidHom u⁻¹)
  let β' := h * D * h⁻¹
  obtain ⟨-, -, h00, -, -, -, h11, -⟩ := (mem_GammaPrincipal_iff P 𝔨 c).mp hgp
  have htr : (β' : Matrix (Fin 2) (Fin 2) F) 0 0 + (β' : Matrix (Fin 2) (Fin 2) F) 1 1 =
      algebraMap (𝓞 F) F (u : 𝓞 F) + algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by
    have ht : Matrix.trace (β' : Matrix (Fin 2) (Fin 2) F) = Matrix.trace (D : Matrix (Fin 2) (Fin 2) F) := by
      dsimp only [β']; rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hD00 : (D : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F (u : 𝓞 F) := by simp [D, diagGLF]
    have hD11 : (D : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := by simp [D, diagGLF]
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hD00, hD11] using ht
  have h𝔨_le : (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r : F) ^ 2) := by
    rw [coe_rmLevelIdeal, map_mul, mul_assoc]
    have heP : FractionalIdeal.spanSingleton (𝓞 F)⁰ (M.e c) * (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ 1 := by
      calc _ ≤ (P.t c : FractionalIdeal (𝓞 F)⁰ F) * (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
            mul_le_mul_of_nonneg_right (spanSingleton_le_iff_mem.mpr (M.he c).1) (FractionalIdeal.zero_le _)
        _ = 1 := mul_inv_cancel₀ (P.t c).ne_zero
    have hLr : FractionalIdeal.spanSingleton (𝓞 F)⁰ (L : F) ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r : F) ^ 2) := by
      intro x hx; rw [mem_spanSingleton] at hx ⊢
      obtain ⟨s, rfl⟩ := hx; refine ⟨s * ((r ^ M.i c : ℕ) : 𝓞 F), ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast,
        show (L : F) = (r : F) ^ M.i c * ((r : F) ^ 2) by dsimp only [L]; push_cast; ring]
      push_cast; ring
    calc _ ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ (L : F) * 1 :=
          mul_le_mul_of_nonneg_left heP (FractionalIdeal.zero_le _)
      _ ≤ _ := by rw [mul_one]; exact hLr
  have htr_mem : algebraMap (𝓞 F) F (u : 𝓞 F) + algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 2 ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r : F) ^ 2) := by
    refine h𝔨_le ?_
    rw [← htr, show (β' : Matrix (Fin 2) (Fin 2) F) 0 0 + (β' : Matrix (Fin 2) (Fin 2) F) 1 1 - 2 =
      ((β' : Matrix (Fin 2) (Fin 2) F) 0 0 - 1) + ((β' : Matrix (Fin 2) (Fin 2) F) 1 1 - 1) by ring]
    exact ((𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem h00 h11
  have hsq_mem : (algebraMap (𝓞 F) F (u : 𝓞 F) - 1) ^ 2 ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r : F) ^ 2) := by
    have huu : algebraMap (𝓞 F) F (u : 𝓞 F) * algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [show (algebraMap (𝓞 F) F (u : 𝓞 F) - 1) ^ 2 =
        algebraMap (𝓞 F) F (u : 𝓞 F) *
          (algebraMap (𝓞 F) F (u : 𝓞 F) + algebraMap (𝓞 F) F ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 2) by
      linear_combination -huu, ← Algebra.smul_def]
    exact (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r : F) ^ 2) : Submodule (𝓞 F) F).smul_mem (u : 𝓞 F) htr_mem
  rw [mem_spanSingleton] at hsq_mem
  obtain ⟨z, hz⟩ := hsq_mem
  let x : F := (algebraMap (𝓞 F) F (u : 𝓞 F) - 1) / (r : F)
  have hx_sq : x ^ 2 = algebraMap (𝓞 F) F z := by
    dsimp only [x]; rw [div_pow, ← hz, Algebra.smul_def, mul_div_cancel_right₀ _ (pow_ne_zero 2 hrF)]
  have hx_int : IsIntegral (𝓞 F) x := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C z, Polynomial.monic_X_pow_sub_C z two_ne_zero, ?_⟩
    simp [hx_sq]
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx_int
  have hv : (u : 𝓞 F) - 1 ∈ Ideal.span {(r : 𝓞 F)} := by
    refine Ideal.mem_span_singleton.mpr ⟨t, IsFractionRing.injective (𝓞 F) F ?_⟩
    rw [map_sub, map_one, map_mul, map_natCast, ht]; dsimp only [x]; field_simp [hrF]
  exact rmPrincipalUnitCong_unit_norm_eq_one (M.hr3 c) dvd_rfl u hv

/-- If `q : FormalQSeries F M_hi ℂ` evaluates at `atImInfty` to a function invariant under
`E12 (γ 0 1 / γ 1 1) • ·` for every unipotent `γ ∈ Γ`, then `q` is supported in `stabLattice Γ M_hi`. -/
theorem qSeries_supp_le_stabLattice_of_unip_inv {Γ : Subgroup (GL (Fin 2) F)}
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q : FormalQSeries F M_hi ℂ}
    {f : HilbertHalfSpace F → ℂ}
    (hq : ∀ᶠ τ : HilbertHalfSpace F in atImInfty, QSeriesEvalP3 q τ (f τ))
    (hinv : ∀ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 →
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 →
      ∀ᶠ τ : HilbertHalfSpace F in atImInfty,
        f (E12 ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1) • τ) = f τ)
    (ν : PosSupport M_hi) (hν : q.coeff ν ≠ 0) :
    ν.1 ∈ stabLattice Γ M_hi := by
  refine ⟨ν.2.1, fun γ hγ h10 h00 ↦ ?_⟩
  let b : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  obtain ⟨Y₀, hY₀, htube⟩ := exists_tube_of_eventually_atImInfty (hq.and (hinv γ hγ h10 h00))
  have htr_im (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
      ((E12 b • τ) w).im = (τ w).im := by
    rw [← UpperHalfPlane.coe_im, smul_apply,
      UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos (E12_mem_GL2Plus _) w)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, E12_coe]
  have hq_tr (τ : HilbertHalfSpace F) (hτ : ∀ w, Y₀ < (τ w).im) :
      QSeriesEvalP3 (transQSeriesHom M_hi b q) τ (f τ) := by
    have hτ' : ∀ w, Y₀ < ((E12 b • τ) w).im := fun w ↦ by rw [htr_im]; exact hτ w
    obtain ⟨hs, hh⟩ := (htube (E12 b • τ) hτ').1
    rw [(htube τ hτ).2] at hh
    have hterm (μ : PosSupport M_hi) :
        (transQSeriesHom M_hi b q).coeff μ * eF μ.1 τ = q.coeff μ * eF μ.1 (E12 b • τ) := by
      rw [transQSeriesHom_coeff, mul_assoc]; congr 1
      dsimp only [eF]; rw [← Complex.exp_add]; congr 1
      rw [← sum_realEmb_eq_trace (μ.1 * b), Complex.ofReal_sum,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos (E12_mem_GL2Plus _) w)]
      simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, Matrix.GeneralLinearGroup.map_apply,
        E12_coe, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero,
        Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, zero_add, _root_.div_one,
        map_mul, Complex.ofReal_mul]; ring
    exact ⟨hs.congr fun μ ↦ by rw [hterm μ], hh.congr_fun hterm⟩
  have heq : transQSeriesHom M_hi b q = q :=
    qSeries_eq_of_eval_on_tube hY₀ hq_tr (fun τ hτ ↦ (htube τ hτ).1)
  have hc := congrArg (fun r ↦ r.coeff ν) heq
  rw [transQSeriesHom_coeff, ← sum_realEmb_eq_trace (ν.1 * b), Complex.ofReal_sum] at hc
  have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (ν.1 * b) : ℂ)) = 1 :=
    mul_left_cancel₀ hν (hc.trans (mul_one _).symm)
  exact (exp_two_pi_I_trace_eq_one_iff (ν.1 * b)).mp hexp1

end StabSlash1

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
