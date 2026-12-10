module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.MinorTubeQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactCuspMinorBasis
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermitePoissonBase
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonAux
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.RingTheory.Coherent.Basic

/-!
# Exact `OGlob`-Valued Single-Poisson `q`-Series and Voronoi Nonvanishing (`ExactCuspMinorQSeries`)

Builds `evenCuspTheta0QSeries` (`coeff 0 = 1`) and `evenCuspMinorMat` over `M.OGlob`, proves global
`IsConvergentQSeries` on `ℍ^g`, proves the exact constant identity `evenCusp_minor_det_exact` with
`evenCuspDlogConst`, and proves Voronoi mod-`p` nonvanishing `exists_evenCuspMinor_det_not_mem`.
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

section ExactMinorQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma evenCuspQuad_posSupport {e : F} (he : NumberField.IsTotallyPositive e)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (x : F) :
    evenCuspQuad e γ x = 0 ∨ NumberField.IsTotallyPositive (evenCuspQuad e γ x) := by
  by_cases hx : x = 0
  · exact Or.inl (by simp [evenCuspQuad, hx])
  · refine Or.inr (NumberField.isTotallyPositive_iff.mpr fun w _ ↦ ?_)
    change 0 < realEmb w ((e / (2 * (γ.det : F))) * x ^ 2)
    simp only [map_mul, map_div₀, map_pow, map_ofNat]
    exact mul_pos
      (div_pos (NumberField.isTotallyPositive_iff.mp he w (IsTotallyReal.isReal w))
        (mul_pos two_pos (realEmb_det_pos_of_mem_GL2Plus hγ w)))
      (sq_pos_iff.mpr (mt (map_eq_zero (realEmb w)).mp hx))

/-- `M.OGlob`-valued `q`-series for the normalized single-Poisson theta-null `ϑ₀`. -/
def evenCuspTheta0QSeries (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ) :
    FormalQSeries F (evenCuspQLat M cl γ) M.OGlob where
  coeff ν :=
    ∑ y ∈ (finite_evenCuspQuad_fiber (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ 0 ν.1).toFinset,
      (evenCuspPhaseUnit M cl hγ 0 y : M.OGlob)

lemma evenCuspTheta0QSeries_coeff_zero (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ) :
    (evenCuspTheta0QSeries M cl hγ).coeff (PosSupport.zero (evenCuspQLat M cl γ)) = 1 := by
  classical
  have he0 : M.e cl ≠ 0 := ne_zero_of_isTotallyPositive (M.he cl).2.1
  have hc0 : M.e cl / (2 * (γ.det : F)) ≠ 0 := div_ne_zero he0 (mul_ne_zero two_ne_zero γ.det.ne_zero)
  have hfib : (finite_evenCuspQuad_fiber he0 γ 0 (PosSupport.zero (evenCuspQLat M cl γ)).1).toFinset = {0} := by
    ext y
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton, sub_zero,
      evenCuspQuad, show (PosSupport.zero (evenCuspQLat M cl γ)).1 = 0 from rfl,
      mul_eq_zero, hc0, false_or, sq_eq_zero_iff]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  change (∑ y ∈ _, _) = 1
  rw [hfib, Finset.sum_singleton, evenCuspPhaseUnit_zero_zero, Units.val_one]

/-- `evenCuspTheta0QSeries` converges everywhere on `ℍ^g` to `evenCuspTheta0Fn`. -/
theorem isConvergentQSeries_evenCuspTheta0QSeries (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ) :
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries M.ιO (evenCuspTheta0QSeries M cl hγ))
      (evenCuspTheta0Fn M cl hγ) := by
  classical
  let he0 := ne_zero_of_isTotallyPositive (M.he cl).2.1
  let U1' := cuspDualU1 he0 γ
  intro τ
  let f (y : ↥(U1' : Submodule (𝓞 F) F)) : ℂ :=
    M.ιO (evenCuspPhaseUnit M cl hγ 0 y : M.OGlob) * eF (evenCuspQuad (M.e cl) γ (y : F)) τ
  have hnorm : Summable (fun y ↦ ‖f y‖) := by
    have hδ (w : InfinitePlace F) : 0 < Real.pi * (realEmb w (M.e cl / (γ.det : F)) * (τ w).im) :=
      mul_pos Real.pi_pos (mul_pos (by
        rw [map_div₀]
        exact div_pos (NumberField.isTotallyPositive_iff.mp (M.he cl).2.1 w (IsTotallyReal.isReal w))
          (realEmb_det_pos_of_mem_GL2Plus hγ.1 w)) (τ w).im_pos)
    refine (summable_real_gaussian_lattice U1' hδ).congr fun y ↦ ?_
    symm; dsimp only [f]
    rw [norm_mul, norm_evenCuspPhaseUnit_eval, one_mul, ← exp_pi_I_quad_eq_eF, Complex.norm_exp,
      mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.im_sum, mul_neg, Finset.mul_sum]
    congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Complex.im_ofReal_mul, map_mul, map_pow, UpperHalfPlane.coe_im]; ring
  let proj : ↥(U1' : Submodule (𝓞 F) F) → PosSupport (evenCuspQLat M cl γ) := fun y ↦
    ⟨evenCuspQuad (M.e cl) γ (y : F),
      by simpa [evenCuspShiftY_zero] using evenCuspQuad_mem_qLat M cl γ 0 y.2,
      evenCuspQuad_posSupport (M.he cl).2.1 hγ.1 (y : F)⟩
  let ef (ν : PosSupport (evenCuspQLat M cl γ)) :
      {y // proj y = ν} ≃ (finite_evenCuspQuad_fiber he0 γ 0 ν.1).toFinset :=
    ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (by simpa [sub_zero] using congrArg Subtype.val y.2)⟩,
     fun y ↦ ⟨y.1, Subtype.ext (by simpa [sub_zero] using (Set.Finite.mem_toFinset _).mp y.2)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfib_sum (ν : PosSupport (evenCuspQLat M cl γ)) :
      HasSum (fun y : {y // proj y = ν} ↦ f y.1)
        ((TateCuspData.mapFormalQSeries M.ιO (evenCuspTheta0QSeries M cl hγ)).coeff ν * eF ν.1 τ) := by
    let : Fintype {y // proj y = ν} := Fintype.ofEquiv _ (ef ν).symm
    have hval : (∑ y ∈ (finite_evenCuspQuad_fiber he0 γ 0 ν.1).toFinset, f y) =
        (TateCuspData.mapFormalQSeries M.ιO (evenCuspTheta0QSeries M cl hγ)).coeff ν * eF ν.1 τ := by
      change _ = M.ιO (∑ y ∈ _, _) * eF ν.1 τ
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hq : evenCuspQuad (M.e cl) γ (y : F) = ν.1 := by
        simpa [sub_zero] using (Set.Finite.mem_toFinset _).mp hy
      dsimp only [f]; rw [hq]
    rw [← hval, ← Finset.sum_coe_sort, ← Fintype.sum_equiv (ef ν) _ _ fun _ ↦ rfl]
    exact hasSum_fintype _
  refine ⟨?_, ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hnorm.of_norm.hasSum).sigma hfib_sum⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
    ((Equiv.sigmaFiberEquiv proj).summable_iff.mpr hnorm).sigma
  let : Fintype {y // proj y = ν} := Fintype.ofEquiv _ (ef ν).symm
  rw [← (hfib_sum ν).tsum_eq, tsum_fintype, tsum_fintype]; exact norm_sum_le _ _

/-- `M.OGlob`-valued `j`-th `evenCuspDerivIdeal`-basis coordinate `q`-series for `evenCuspDerivFn s`. -/
def evenCuspDerivCoordQSeries (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    (j : Fin (Module.finrank ℚ F)) :
    FormalQSeries F (evenCuspQLat M cl γ) M.OGlob where
  coeff ν :=
    ∑ y ∈ (finite_evenCuspQuad_fiber (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ
        (evenCuspShiftY M cl γ s) ν.1).toFinset,
      (evenCuspPhaseUnit M cl hγ s y : M.OGlob) *
        (((fracIdealZBasis (evenCuspDerivIdeal P cl γ)).repr
          ⟨((M.r cl : F) * M.e cl / (γ.det : F)) * ((y : F) - evenCuspShiftY M cl γ s),
            mul_sub_evenCuspShiftY_mem_derivIdeal M cl γ s y.2⟩ j : ℤ) : M.OGlob)

/-- Coordinate-wise `IsConvergentQSeries` for `evenCuspDerivCoordQSeries`. -/
theorem isConvergentQSeries_evenCuspDerivCoordQSeries (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    (j : Fin (Module.finrank ℚ F)) :
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries M.ιO (evenCuspDerivCoordQSeries M cl hγ s j))
      (fun τ ↦ ∑ i : Fin (Module.finrank ℚ F),
        (fracIdealBasisEmbMatrix (evenCuspDerivIdeal P cl γ))⁻¹ j i *
          evenCuspDerivFn M cl hγ s (rmPlaceEquiv F i) τ) := by
  classical
  let g := Module.finrank ℚ F
  let he0 := ne_zero_of_isTotallyPositive (M.he cl).2.1
  let U1' := cuspDualU1 he0 γ
  let J := evenCuspDerivIdeal P cl γ
  let bJ := fracIdealZBasis J
  let B := fracIdealBasisEmbMatrix J
  let y_s := evenCuspShiftY M cl γ s
  let sc : F := (M.r cl : F) * M.e cl / (γ.det : F)
  have hB_unit : IsUnit B.det := (det_fracIdealBasisEmbMatrix_ne_zero J).isUnit
  have hrepr_eq (z : ↥(Submodule.restrictScalars ℤ ((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F))) :
      ((bJ.repr z j : ℤ) : ℂ) = ∑ i : Fin g, B⁻¹ j i * (realEmb (rmPlaceEquiv F i) z.1 : ℂ) := by
    let v : Fin g → ℂ := fun k ↦ ((bJ.repr z k : ℤ) : ℂ)
    have hBv : B *ᵥ v = fun i ↦ (realEmb (rmPlaceEquiv F i) z.1 : ℂ) := by
      funext i; simp only [Matrix.mulVec, dotProduct, B, fracIdealBasisEmbMatrix, Matrix.of_apply, v]
      have hz : z.1 = ∑ k : Fin g, (bJ.repr z k : ℤ) • (bJ k).1 := by
        have := congrArg (Submodule.subtype (Submodule.restrictScalars ℤ ((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)))
          (bJ.sum_repr z).symm
        simpa only [map_sum, map_zsmul, Submodule.coe_subtype] using this
      conv_rhs => rw [hz]
      simp only [map_sum, Complex.ofReal_sum, zsmul_eq_mul, map_mul, map_intCast,
        Complex.ofReal_mul, Complex.ofReal_intCast, mul_comm, bJ]; rfl
    have := congrFun (congrArg (B⁻¹ *ᵥ ·) hBv) j
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB_unit, Matrix.one_mulVec] at this
  intro τ
  let term_i (i : Fin g) (y : ↥(U1' : Submodule (𝓞 F) F)) : ℂ :=
    M.ιO (evenCuspPhaseUnit M cl hγ s y : M.OGlob) *
      (realEmb (rmPlaceEquiv F i) (sc * ((y : F) - y_s)) : ℂ) *
      eF (evenCuspQuad (M.e cl) γ ((y : F) - y_s)) τ
  have hterm_norm (i : Fin g) : Summable (fun y ↦ ‖term_i i y‖) := by
    have hα_im (w : InfinitePlace F) : 0 < ((realEmb w (M.e cl / (γ.det : F)) : ℂ) * (τ w : ℂ)).im := by
      rw [Complex.im_ofReal_mul, map_div₀]
      exact mul_pos (div_pos (NumberField.isTotallyPositive_iff.mp (M.he cl).2.1 w (IsTotallyReal.isReal w))
        (realEmb_det_pos_of_mem_GL2Plus hγ.1 w)) (τ w).im_pos
    refine ((summable_hermite1_shift_norm U1' hα_im (fun w ↦ -realEmb w y_s) (fun _ ↦ 0)
      (rmPlaceEquiv F i)).mul_left ‖(realEmb (rmPlaceEquiv F i) sc : ℂ)‖).congr fun y ↦ ?_
    symm; dsimp only [term_i]
    rw [norm_mul, norm_mul, norm_evenCuspPhaseUnit_eval, one_mul, ← exp_pi_I_quad_eq_eF,
      map_mul, Complex.ofReal_mul, norm_mul, mul_assoc]
    congr 1; rw [norm_mul]; congr 1
    · rw [map_sub, sub_eq_add_neg]
    · refine congrArg (fun x ↦ ‖Complex.exp (Real.pi * Complex.I * x)‖)
        (Finset.sum_congr rfl fun w _ ↦ ?_)
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, map_mul, map_pow,
        sub_eq_add_neg, map_add, map_neg, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_add, Complex.ofReal_neg]; ring
  let f (y : ↥(U1' : Submodule (𝓞 F) F)) : ℂ :=
    (M.ιO (evenCuspPhaseUnit M cl hγ s y : M.OGlob) *
      ((bJ.repr ⟨sc * ((y : F) - y_s), mul_sub_evenCuspShiftY_mem_derivIdeal M cl γ s y.2⟩ j : ℤ) : ℂ)) *
      eF (evenCuspQuad (M.e cl) γ ((y : F) - y_s)) τ
  have hf_eq (y : ↥(U1' : Submodule (𝓞 F) F)) : f y = ∑ i : Fin g, B⁻¹ j i * term_i i y := by
    dsimp only [f, term_i]; rw [hrepr_eq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm : Summable (fun y ↦ ‖f y‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun y ↦ by rw [hf_eq y]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ norm_mul _ _))
      (summable_sum (s := Finset.univ) fun i _ ↦ (hterm_norm i).mul_left ‖B⁻¹ j i‖)
  have hhas : HasSum f (∑ i : Fin g, B⁻¹ j i * evenCuspDerivFn M cl hγ s (rmPlaceEquiv F i) τ) :=
    (hasSum_sum (s := Finset.univ) fun i _ ↦ (hterm_norm i).of_norm.hasSum.mul_left (B⁻¹ j i)).congr_fun hf_eq
  let proj : ↥(U1' : Submodule (𝓞 F) F) → PosSupport (evenCuspQLat M cl γ) := fun y ↦
    ⟨evenCuspQuad (M.e cl) γ ((y : F) - y_s),
      evenCuspQuad_mem_qLat M cl γ s y.2,
      evenCuspQuad_posSupport (M.he cl).2.1 hγ.1 ((y : F) - y_s)⟩
  let ef (ν : PosSupport (evenCuspQLat M cl γ)) :
      {y // proj y = ν} ≃ (finite_evenCuspQuad_fiber he0 γ y_s ν.1).toFinset :=
    ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
     fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfib_sum (ν : PosSupport (evenCuspQLat M cl γ)) :
      HasSum (fun y : {y // proj y = ν} ↦ f y.1)
        ((TateCuspData.mapFormalQSeries M.ιO (evenCuspDerivCoordQSeries M cl hγ s j)).coeff ν * eF ν.1 τ) := by
    let : Fintype {y // proj y = ν} := Fintype.ofEquiv _ (ef ν).symm
    have hval : (∑ y ∈ (finite_evenCuspQuad_fiber he0 γ y_s ν.1).toFinset, f y) =
        (TateCuspData.mapFormalQSeries M.ιO (evenCuspDerivCoordQSeries M cl hγ s j)).coeff ν * eF ν.1 τ := by
      change _ = M.ιO (∑ y ∈ _, _) * eF ν.1 τ
      rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hq := (Set.Finite.mem_toFinset _).mp hy
      dsimp only [f]; rw [map_mul, map_intCast, hq]
    rw [← hval, ← Finset.sum_coe_sort, ← Fintype.sum_equiv (ef ν) _ _ fun _ ↦ rfl]
    exact hasSum_fintype _
  refine ⟨?_, ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hhas).sigma hfib_sum⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
    ((Equiv.sigmaFiberEquiv proj).summable_iff.mpr hnorm).sigma
  let : Fintype {y // proj y = ν} := Fintype.ofEquiv _ (ef ν).symm
  rw [← (hfib_sum ν).tsum_eq, tsum_fintype, tsum_fintype]; exact norm_sum_le _ _

/-- `g × g` matrix of `M.OGlob`-valued coordinate `q`-series for a minor tuple `m`. -/
def evenCuspMinorMat (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1)) :
    Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F))
      (FormalQSeries F (evenCuspQLat M cl γ) M.OGlob) :=
  Matrix.of fun l j ↦ evenCuspDerivCoordQSeries M cl hγ (m l) j

private lemma isConvergentQSeries_det {M_L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (FormalQSeries F M_L ℂ))
    (f : HilbertHalfSpace F → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, IsConvergentQSeries (A i j) (fun τ ↦ f τ i j)) :
    IsConvergentQSeries A.det (fun τ ↦ (f τ).det) := by
  classical
  have hprod : ∀ (s : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
      IsConvergentQSeries (∏ i ∈ s, A (σ i) i) (fun τ ↦ ∏ i ∈ s, f τ (σ i) i) := by
    intro s σ
    induction s using Finset.induction_on with
    | empty =>
      simpa [FormalQSeries.constHom] using isConvergentQSeries_constHom (M := M_L) (1 : ℂ)
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact hasSum_formalQSeries_mul (h (σ a) a) ih
  have hsum : ∀ (S : Finset (Equiv.Perm (Fin n))),
      IsConvergentQSeries (∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i, A (σ i) i)
        (fun τ ↦ ∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i, f τ (σ i) i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using isConvergentQSeries_constHom (M := M_L) (0 : ℂ)
    | @insert σ S hσ ih =>
      simp only [Finset.sum_insert hσ]
      have ht : IsConvergentQSeries (Equiv.Perm.sign σ • ∏ i, A (σ i) i)
          (fun τ ↦ Equiv.Perm.sign σ • ∏ i, f τ (σ i) i) := by
        have hm := hasSum_formalQSeries_mul
          (isConvergentQSeries_constHom (M := M_L) ((Equiv.Perm.sign σ : ℤ) : ℂ))
          (hprod Finset.univ σ)
        have hq : FormalQSeries.constHom (M := M_L) ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            (∏ i, A (σ i) i) = Equiv.Perm.sign σ • ∏ i, A (σ i) i := by
          ext ν; simp [Units.smul_def, zsmul_eq_mul]
        rw [hq] at hm; exact fun τ ↦ by simpa [Units.smul_def, zsmul_eq_mul] using hm τ
      intro τ
      refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by
        change ‖(_ + _) * eF ν.1 τ‖ ≤ _; rw [add_mul]; exact norm_add_le _ _)
        ((ht τ).1.add (ih τ).1),
        ((ht τ).2.add (ih τ).2).congr_fun fun ν ↦ by change (_ + _) * eF ν.1 τ = _; rw [add_mul]⟩
  simpa only [Matrix.det_apply] using hsum Finset.univ

/-- `IsConvergentQSeries` for `(evenCuspMinorMat M cl hγ m).det`. -/
theorem isConvergentQSeries_evenCuspMinorMat_det (M : S7CommonGlobalModels P p m_aux hpm)
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (m : Fin (Module.finrank ℚ F) → RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1)) :
    IsConvergentQSeries
      (TateCuspData.mapFormalQSeries M.ιO (evenCuspMinorMat M cl hγ m).det)
      (fun τ ↦ (fracIdealBasisEmbMatrix (evenCuspDerivIdeal P cl γ)).det⁻¹ *
        Matrix.det (Matrix.of fun i l ↦ evenCuspDerivFn M cl hγ (m l) (rmPlaceEquiv F i) τ)) := by
  let B := fracIdealBasisEmbMatrix (evenCuspDerivIdeal P cl γ)
  rw [RingHom.map_det]
  have h := isConvergentQSeries_det
    ((TateCuspData.mapFormalQSeries M.ιO).mapMatrix (evenCuspMinorMat M cl hγ m))
    (fun τ ↦ Matrix.of fun l j ↦ ∑ i, B⁻¹ j i * evenCuspDerivFn M cl hγ (m l) (rmPlaceEquiv F i) τ)
    (fun l j ↦ isConvergentQSeries_evenCuspDerivCoordQSeries M cl hγ (m l) j)
  refine fun τ ↦ by
    have hdet : Matrix.det (Matrix.of fun l j ↦
        ∑ i, B⁻¹ j i * evenCuspDerivFn M cl hγ (m l) (rmPlaceEquiv F i) τ) =
        B.det⁻¹ * Matrix.det (Matrix.of fun i l ↦ evenCuspDerivFn M cl hγ (m l) (rmPlaceEquiv F i) τ) := by
      rw [← Matrix.det_transpose]
      have hmul : (Matrix.of fun l j ↦
          ∑ i, B⁻¹ j i * evenCuspDerivFn M cl hγ (m l) (rmPlaceEquiv F i) τ).transpose =
          B⁻¹ * Matrix.of fun i l ↦ evenCuspDerivFn M cl hγ (m l) (rmPlaceEquiv F i) τ := by
        apply Matrix.ext; intro j l; simp [Matrix.mul_apply]
      rw [hmul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    simpa only [hdet] using h τ

end ExactMinorQSeries

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
