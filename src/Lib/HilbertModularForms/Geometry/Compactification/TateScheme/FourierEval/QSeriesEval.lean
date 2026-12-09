module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.ThetaZDeriv
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FourierEval.ThetaZDerivSpec
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Absolute Convergence (`QSeriesEval`) for RM Theta Null & `z`-Derivative `q`-Series

Exports `QSeriesEvalP3` (absolute convergence on `ℍ^F` closed under ring operations and `Matrix.det`),
together with `qSeriesEvalP3_rmLevelThetaNull` and `qSeriesEvalP3_rmLevelThetaZDeriv`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section QSeriesEvalHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Absolute convergence and sum value of a formal `q`-series at `τ : HilbertHalfSpace F`. -/
def QSeriesEvalP3 {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (f : FormalQSeries F M ℂ)
    (τ : HilbertHalfSpace F) (S : ℂ) : Prop :=
  Summable (fun ν : PosSupport M ↦ ‖f.coeff ν * eF ν.1 τ‖) ∧
    HasSum (fun ν : PosSupport M ↦ f.coeff ν * eF ν.1 τ) S

private lemma eF_add_p3 (a b : F) (τ : HilbertHalfSpace F) : eF (a + b) τ = eF a τ * eF b τ := by
  simp only [eF, ← Complex.exp_add, map_add, Complex.ofReal_add, add_mul,
    Finset.sum_add_distrib, mul_add]

lemma qSeriesEvalP3_zero {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (τ : HilbertHalfSpace F) :
    QSeriesEvalP3 (0 : FormalQSeries F M ℂ) τ 0 := by
  refine ⟨summable_zero.congr fun ν ↦ ?_, hasSum_zero.congr_fun fun ν ↦ ?_⟩ <;> simp

lemma qSeriesEvalP3_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : ℂ) (τ : HilbertHalfSpace F) :
    QSeriesEvalP3 (FormalQSeries.constHom c : FormalQSeries F M ℂ) τ c :=
  isConvergentQSeries_constHom (M := M) c τ

lemma qSeriesEvalP3_one {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (τ : HilbertHalfSpace F) :
    QSeriesEvalP3 (1 : FormalQSeries F M ℂ) τ 1 := by
  rw [← map_one (FormalQSeries.constHom (F := F) (M := M))]
  exact qSeriesEvalP3_constHom 1 τ

lemma qSeriesEvalP3_add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f g : FormalQSeries F M ℂ}
    {τ : HilbertHalfSpace F} {A B : ℂ}
    (hf : QSeriesEvalP3 f τ A) (hg : QSeriesEvalP3 g τ B) :
    QSeriesEvalP3 (f + g) τ (A + B) :=
  ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun ν ↦ by change ‖(f.coeff ν + g.coeff ν) * eF ν.1 τ‖ ≤ _; rw [add_mul]; exact norm_add_le _ _)
      (hf.1.add hg.1),
    by simp_rw [show ∀ ν : PosSupport M, (f + g).coeff ν * eF ν.1 τ =
      f.coeff ν * eF ν.1 τ + g.coeff ν * eF ν.1 τ from fun _ ↦ add_mul _ _ _]; exact hf.2.add hg.2⟩

lemma qSeriesEvalP3_mul {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f g : FormalQSeries F M ℂ}
    {τ : HilbertHalfSpace F} {A B : ℂ}
    (hf : QSeriesEvalP3 f τ A) (hg : QSeriesEvalP3 g τ B) :
    QSeriesEvalP3 (f * g) τ (A * B) := by
  let term : PosSupport M × PosSupport M → ℂ :=
    fun p ↦ (f.coeff p.1 * eF p.1.1 τ) * (g.coeff p.2 * eF p.2.1 τ)
  have hnorm : Summable (fun p ↦ ‖term p‖) :=
    (Summable.mul_of_nonneg hf.1 hg.1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun p ↦ (norm_mul _ _).symm
  let proj : PosSupport M × PosSupport M → PosSupport M := fun p ↦ PosSupport.add p.1 p.2
  have hs (ν : PosSupport M) (p : PosSupport M × PosSupport M) :
      p ∈ posPairs M ν ↔ proj p = ν :=
    ⟨fun h ↦ Subtype.ext (FormalQSeries.mem_posPairs.mp h),
     fun h ↦ FormalQSeries.mem_posPairs.mpr (by simpa [proj, PosSupport.add] using congrArg Subtype.val h)⟩
  have hfib_sum (ν : PosSupport M) {β : Type} [AddCommMonoid β] [TopologicalSpace β]
      (hfn : PosSupport M × PosSupport M → β) :
      HasSum (fun y : {x // proj x = ν} ↦ hfn y.1) (∑ x ∈ posPairs M ν, hfn x) := by
    have : Finite {x // proj x = ν} :=
      ((posPairs M ν).finite_toSet.subset (t := {x | proj x = ν}) fun x hx ↦ (hs ν x).mpr hx).to_subtype
    let : Fintype {x // proj x = ν} := Fintype.ofFinite _
    let e : {x // proj x = ν} ≃ posPairs M ν :=
      ⟨fun y ↦ ⟨y.1, (hs ν y.1).mpr y.2⟩, fun y ↦ ⟨y.1, (hs ν y.1).mp y.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← (Fintype.sum_equiv e (fun y ↦ hfn y.1) (fun x ↦ hfn x.1) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort (posPairs M ν) hfn)]
    exact hasSum_fintype _
  have hfib (ν : PosSupport M) :
      ∑ p ∈ posPairs M ν, term p = (f * g).coeff ν * eF ν.1 τ ∧
        ‖(f * g).coeff ν * eF ν.1 τ‖ ≤ ∑ p ∈ posPairs M ν, ‖term p‖ := by
    have hsum : ∑ p ∈ posPairs M ν, term p = (f * g).coeff ν * eF ν.1 τ := by
      change ∑ p ∈ posPairs M ν, (f.coeff p.1 * eF p.1.1 τ) * (g.coeff p.2 * eF p.2.1 τ) =
        (∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2) * eF ν.1 τ
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp ↦ by
        rw [mul_mul_mul_comm, ← eF_add_p3, FormalQSeries.mem_posPairs.mp hp]
    exact ⟨hsum, hsum ▸ norm_sum_le _ _⟩
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ (hfib ν).2)
      (((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hnorm.hasSum).sigma fun ν ↦
        hfib_sum ν fun x ↦ ‖term x‖).summable,
    ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr (hf.2.mul hg.2 hnorm.of_norm)).sigma fun ν ↦ by
      rw [← (hfib ν).1]; exact hfib_sum ν term⟩

lemma qSeriesEvalP3_pow {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ}
    {τ : HilbertHalfSpace F} {A : ℂ} (hf : QSeriesEvalP3 f τ A) :
    ∀ k : ℕ, QSeriesEvalP3 (f ^ k) τ (A ^ k)
  | 0 => by simpa using qSeriesEvalP3_one τ
  | k + 1 => by simpa [pow_succ] using qSeriesEvalP3_mul (qSeriesEvalP3_pow hf k) hf

lemma qSeriesEvalP3_sum {ι : Type*} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (s : Finset ι) (f : ι → FormalQSeries F M ℂ) (v : ι → ℂ) (τ : HilbertHalfSpace F)
    (hf : ∀ i ∈ s, QSeriesEvalP3 (f i) τ (v i)) :
    QSeriesEvalP3 (∑ i ∈ s, f i) τ (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [qSeriesEvalP3_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact qSeriesEvalP3_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma qSeriesEvalP3_prod {ι : Type*} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (s : Finset ι) (f : ι → FormalQSeries F M ℂ) (v : ι → ℂ) (τ : HilbertHalfSpace F)
    (hf : ∀ i ∈ s, QSeriesEvalP3 (f i) τ (v i)) :
    QSeriesEvalP3 (∏ i ∈ s, f i) τ (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [qSeriesEvalP3_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact qSeriesEvalP3_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma qSeriesEvalP3_det {g : ℕ} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (A : Matrix (Fin g) (Fin g) (FormalQSeries F M ℂ)) (V : Matrix (Fin g) (Fin g) ℂ)
    (τ : HilbertHalfSpace F) (hAV : ∀ i j, QSeriesEvalP3 (A i j) τ (V i j)) :
    QSeriesEvalP3 A.det τ V.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine qSeriesEvalP3_sum Finset.univ _ _ τ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, Units.smul_def, zsmul_eq_mul,
    ← map_intCast (FormalQSeries.constHom (F := F) (M := M) (R := ℂ))]
  exact qSeriesEvalP3_mul (qSeriesEvalP3_constHom _ τ)
    (qSeriesEvalP3_prod Finset.univ _ _ τ fun i _ ↦ hAV (σ i) i)

end QSeriesEvalHelpers

section RMThetaQSeriesEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma norm_zetaLevelComplex_zpow (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F)
    (n r : ℕ) (k : ℤ) :
    ‖((zetaLevelComplex P e n r ^ k : ℂˣ) : ℂ)‖ = 1 := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow]; dsimp [zetaLevelComplex]
  rw [show 2 * Real.pi * Complex.I / (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) =
      ((2 * Real.pi / (Nat.card (RMLevelIndex P e (r * r * n)) : ℝ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_zpow]

private lemma norm_eF_quadExp_eq (e : F) (n r : ℕ) (u₀ : F) (x : 𝓞 F) (τ : HilbertHalfSpace F) :
    ‖eF (((n : F) / 2) * e * ((x : F) + (r : F) * u₀) ^ 2) τ‖ =
      Real.exp (-∑ w : InfinitePlace F,
        Real.pi * (n : ℝ) * realEmb w e * realEmb w ((x : F) + (r : F) * u₀) ^ 2 * (τ w).im) := by
  rw [eF, Complex.norm_exp]; congr 1
  rw [Finset.mul_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [show 2 * Real.pi * Complex.I * (((realEmb w (((n : F) / 2) * e * ((x : F) + (r : F) * u₀) ^ 2) : ℝ) : ℂ) *
      (τ w : ℂ)) = ((2 * Real.pi * realEmb w (((n : F) / 2) * e * ((x : F) + (r : F) * u₀) ^ 2) : ℝ) : ℂ) *
      (Complex.I * (τ w : ℂ)) by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    UpperHalfPlane.coe_im, zero_mul, sub_zero, map_mul, map_div₀, map_natCast, map_pow, map_ofNat]
  ring

private lemma summable_exp_neg_quarter (e : F) (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (r : ℕ) (u₀ : F) (τ : HilbertHalfSpace F) :
    Summable (fun x : 𝓞 F ↦ Real.exp (-∑ w : InfinitePlace F,
      (Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 4) * realEmb w ((x : F) + (r : F) * u₀) ^ 2)) := by
  let τ_im : HilbertHalfSpace F := fun w ↦ ⟨Complex.I * ((τ w).im / 4),
    by simpa using div_pos (τ w).im_pos (by norm_num : (0 : ℝ) < 4)⟩
  refine (Complex.reCLM.summable (summable_rmThetaTerm he hn τ_im ((r : F) * u₀) 0)).congr fun x ↦ ?_
  have him : rmThetaTerm e n τ_im ((r : F) * u₀) 0 x = (Real.exp (-∑ w : InfinitePlace F,
      (Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 4) *
        realEmb w ((x : F) + (r : F) * u₀) ^ 2) : ℂ) := by
    rw [rmThetaTerm, Complex.ofReal_exp]; congr 1
    simp only [Complex.ofReal_neg, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have htw : (τ_im w : ℂ) = Complex.I * ((τ w).im / 4 : ℂ) := by push_cast [τ_im]; rfl
    rw [htw, show (0 : RMComplexSpace F) w = 0 from rfl, mul_zero, add_zero]
    push_cast; linear_combination
      (Real.pi * (n : ℝ) * realEmb w e * realEmb w ((x : F) + (r : F) * u₀) ^ 2 *
        ((τ w).im : ℂ) / 4) * Complex.I_sq
  rw [him, Complex.reCLM_apply, Complex.ofReal_re]

private lemma summable_norm_fib_of_bound (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (s : RMLevelIndex P e (r * r * n)) {coeff : 𝓞 F → ℂ} {bound : 𝓞 F → ℝ}
    (h_sub : Summable bound) (h_bd : ∀ x : 𝓞 F, ‖coeff x * eF (rmLevelQuadExp P e n r s x) τ‖ ≤ bound x) :
    let M := rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
    Summable fun ν : PosSupport M ↦
      ‖(∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s ν.1).toFinset, coeff x) * eF ν.1 τ‖ := by
  classical
  intro M
  have h_le (ν : PosSupport M) :
      ‖(∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s ν.1).toFinset, coeff x) * eF ν.1 τ‖ ≤
        ∑ x ∈ (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s ν.1).toFinset, bound x := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
    rw [← (Set.Finite.mem_toFinset _).mp hx]
    exact h_bd x
  let fib (ν : PosSupport M) : Finset (𝓞 F) :=
    (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s ν.1).toFinset
  have hfib_sum : Summable fun ν : PosSupport M ↦ ∑ x ∈ fib ν, bound x := by
    refine summable_of_sum_le (c := ∑' x, bound x)
      (fun ν ↦ Finset.sum_nonneg fun x _ ↦ (norm_nonneg _).trans (h_bd x)) fun S ↦ ?_
    have hdisj : Set.PairwiseDisjoint (S : Set (PosSupport M)) fib := fun ν₁ _ ν₂ _ hne ↦
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| Subtype.ext <| by
        rw [← (Set.Finite.mem_toFinset _).mp hx₁, ← (Set.Finite.mem_toFinset _).mp hx₂]
    rw [← Finset.sum_biUnion hdisj]
    exact h_sub.sum_le_tsum (S.biUnion fib) fun x _ ↦ (norm_nonneg _).trans (h_bd x)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_le hfib_sum

theorem qSeriesEvalP3_rmLevelThetaNull (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (s : RMLevelIndex P e (r * r * n)) :
    QSeriesEvalP3 (rmLevelThetaNullQSeries P he hn hr s (zetaLevelComplex P e n r)) τ
      (rmLevelThetaCoord P e n r τ s 0) := by
  refine ⟨?_, hasSum_rmLevelThetaCoord_zero_eq_qSeries P he hn hr τ s⟩
  let u₀ := rmLevelU0 P e (r * r * n) s
  have hY : Summable (fun x : 𝓞 F ↦ Real.exp (-∑ w : InfinitePlace F,
      Real.pi * (n : ℝ) * realEmb w e * realEmb w ((x : F) + (r : F) * u₀) ^ 2 * (τ w).im)) := by
    refine (summable_exp_neg_quarter e he.2.1 hn.pos.ne' r u₀ τ).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun x ↦ Real.exp_le_exp.mpr (neg_le_neg (Finset.sum_le_sum fun w _ ↦ by
        have hew := (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le
        have him := (τ w).im_pos.le
        have hq : 0 ≤ Real.pi * (n : ℝ) * realEmb w e * (τ w).im *
            realEmb w ((x : F) + (r : F) * u₀) ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le
            (Nat.cast_nonneg n)) hew) him) (sq_nonneg _)
        linarith))
  exact summable_norm_fib_of_bound P he hn hr τ s hY fun x ↦ by
    rw [norm_mul, norm_zetaLevelComplex_zpow, one_mul, rmLevelQuadExp, norm_eF_quadExp_eq]

theorem qSeriesEvalP3_rmLevelThetaZDeriv (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (s : RMLevelIndex P e (r * r * n)) {b'' : F}
    (hb'' : b'' ∈ FractionalIdeal.dual ℤ ℚ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F)) :
    QSeriesEvalP3 (rmLevelThetaZDerivQSeries P he hn hr s b'' (zetaLevelComplex P e n r)) τ
      ((2 * Real.pi * Complex.I)⁻¹ *
        fderiv ℂ (fun z : RMComplexSpace F ↦ rmLevelThetaCoord P e n r τ s z) 0
          (fun w ↦ (realEmb w (e⁻¹ * b'') : ℂ))) := by
  refine ⟨?_, hasSum_rmLevelThetaCoord_fderiv_zero_eq_qSeries P he hn hr τ s hb''⟩
  let u₀ := rmLevelU0 P e (r * r * n) s
  let m_w (w : InfinitePlace F) : ℝ := Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 2
  have hm_w (w : InfinitePlace F) : 0 < m_w w := by
    have hew := NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)
    have him := (τ w).im_pos; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.pos
    exact div_pos (mul_pos (mul_pos (mul_pos Real.pi_pos hn_pos) hew) him)
      (by norm_num : (0 : ℝ) < 2)
  let C_0 : ℝ := ∑ w : InfinitePlace F,
    (((r * n : ℕ) : ℝ) * |realEmb w b''|) ^ 2 / (2 * m_w w)
  let Y_sum (x : 𝓞 F) : ℝ := ∑ w : InfinitePlace F,
    (Real.pi * (n : ℝ) * realEmb w e * (τ w).im / 4) * realEmb w ((x : F) + (r : F) * u₀) ^ 2
  have hY_nn (x : 𝓞 F) : 0 ≤ Y_sum x := Finset.sum_nonneg fun w _ ↦ by
    have hew := (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le
    have him := (τ w).im_pos.le
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le
      (Nat.cast_nonneg n)) hew) him) (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)
  have htr_bd (x : 𝓞 F) :
      abs ((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) + (r : F) * u₀) * b'')).num : ℝ) ≤
        C_0 + Y_sum x := by
    have hrat := rat_num_of_trace_mem_dualInvMulP he hn.pos.ne' hr.pos.ne' s x hb''
    have hcast : (((Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) + (r : F) * u₀) *
        b'')).num : ℤ) : ℝ) =
        Algebra.trace ℚ F (((r * n : ℕ) : F) * ((x : F) + (r : F) * u₀) * b'') := by
      exact_mod_cast hrat
    rw [hcast, ← sum_realEmb_eq_trace]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show C_0 + Y_sum x = ∑ w : InfinitePlace F, ((((r * n : ℕ) : ℝ) * |realEmb w b''|) ^ 2 /
        (2 * m_w w) + (m_w w / 2) * realEmb w ((x : F) + (r : F) * u₀) ^ 2) by
      simp only [C_0, Y_sum, m_w, Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun w _ ↦ by ring]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    simp only [map_mul, map_natCast, abs_mul, Nat.abs_cast]
    have hmw := hm_w w
    have hsq : 0 ≤ (m_w w * |realEmb w ((x : F) + (r : F) * u₀)| -
        ((r * n : ℕ) : ℝ) * |realEmb w b''|) ^ 2 / (2 * m_w w) := by positivity
    have hid : (m_w w * |realEmb w ((x : F) + (r : F) * u₀)| -
          ((r * n : ℕ) : ℝ) * |realEmb w b''|) ^ 2 / (2 * m_w w) =
        (m_w w / 2) * realEmb w ((x : F) + (r : F) * u₀) ^ 2 +
        (((r * n : ℕ) : ℝ) * |realEmb w b''|) ^ 2 / (2 * m_w w) -
        ((r * n : ℕ) : ℝ) * |realEmb w ((x : F) + (r : F) * u₀)| * |realEmb w b''| := by
      rw [sub_sq, mul_pow, sq_abs]; field_simp [hmw.ne']; ring
    linarith
  have hY : Summable (fun x : 𝓞 F ↦ (C_0 + 1) * Real.exp (-Y_sum x)) :=
    (summable_exp_neg_quarter e he.2.1 hn.pos.ne' r u₀ τ).mul_left (C_0 + 1)
  refine summable_norm_fib_of_bound P he hn hr τ s hY fun x ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_intCast, norm_zetaLevelComplex_zpow, mul_one,
    rmLevelQuadExp, norm_eF_quadExp_eq]
  have h4 : ∑ w : InfinitePlace F, Real.pi * (n : ℝ) * realEmb w e *
      realEmb w ((x : F) + (r : F) * u₀) ^ 2 * (τ w).im = 4 * Y_sum x := by
    simp only [Y_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h4]
  have hY_le : Y_sum x ≤ Real.exp (Y_sum x) := by linarith [Real.add_one_le_exp (Y_sum x)]
  have hC0 : 0 ≤ C_0 := Finset.sum_nonneg fun w _ ↦ div_nonneg (sq_nonneg _) (by linarith [hm_w w])
  have h1 : (C_0 + Y_sum x) * Real.exp (-(4 * Y_sum x)) ≤
      C_0 * Real.exp (-Y_sum x) + Y_sum x * Real.exp (-2 * Y_sum x) := by
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hY_nn x])) hC0)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hY_nn x])) (hY_nn x))
  have h2 : Y_sum x * Real.exp (-2 * Y_sum x) ≤ Real.exp (-Y_sum x) := by
    calc Y_sum x * Real.exp (-2 * Y_sum x)
        = (Y_sum x * Real.exp (-Y_sum x)) * Real.exp (-Y_sum x) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (Real.exp (Y_sum x) * Real.exp (-Y_sum x)) * Real.exp (-Y_sum x) := by gcongr
      _ = Real.exp (-Y_sum x) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h3 : C_0 * Real.exp (-Y_sum x) + Y_sum x * Real.exp (-2 * Y_sum x) ≤
      (C_0 + 1) * Real.exp (-Y_sum x) := by
    calc C_0 * Real.exp (-Y_sum x) + Y_sum x * Real.exp (-2 * Y_sum x)
        ≤ C_0 * Real.exp (-Y_sum x) + Real.exp (-Y_sum x) := add_le_add le_rfl h2
      _ = (C_0 + 1) * Real.exp (-Y_sum x) := by ring
  exact (mul_le_mul_of_nonneg_right (htr_bd x) (Real.exp_pos _).le).trans (h1.trans h3)

end RMThetaQSeriesEval

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
