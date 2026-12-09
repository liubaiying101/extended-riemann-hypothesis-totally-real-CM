module

public import Lib.HilbertGalois.Carayol.CarayolFormBound
import Lib.HilbertGalois.Carayol.CarayolEvalBound
import Lib.HilbertGalois.Carayol.CarayolQuatDoubleCoset
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Finite-Dimensionality and Petersson Orthonormal Basis of `IndefQuatForms`

Proves `finiteDimensional_indefQuatForms` (`Module.Finite ℂ (IndefQuatForms D τ₀ hsplit w K)`)
via `exists_fundDomain_eval_bound` and `gramSchmidtNormed`, and exports the Petersson
orthonormal basis with trace formula `exists_petersson_orthonormalBasis`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

section FiniteDimAndBasis

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma card_orthonormal_le_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (v : Fin N → IndefQuatForms D τ₀ hsplit w K),
      (∀ i j, peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK (v i) (v j) =
        if i = j then 1 else 0) → (N : ℝ) ≤ M := by
  classical
  have := finite_quatCurveComponents hF hindef 𝒪 hKo hK
  let _ := Fintype.ofFinite (QuatCurveComponents D τ₀ K)
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let cd := peterssonCore D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  let _ : NormedAddCommGroup (IndefQuatForms D τ₀ hsplit w K) := cd.toNormedAddCommGroup
  let _ := peterssonInnerSpace D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  choose B hB_nn hB_bd using fun c ↦
    exists_fundDomain_eval_bound D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK c
  let vol (c : QuatCurveComponents D τ₀ K) : ℝ :=
    ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out, u.im ^ (w.k τ₀)
  have hvol_nn (c : QuatCurveComponents D τ₀ K) : 0 ≤ vol c :=
    setIntegral_nonneg (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
      fun u _ ↦ pow_nonneg u.im_pos.le _
  let M : ℝ := ∑ c : QuatCurveComponents D τ₀ K,
    (‖e.toContinuousLinearMap‖ ^ 2 *
      (Fintype.card (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) : ℝ) * B c) * vol c
  refine ⟨M, Finset.sum_nonneg fun c _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (hB_nn c)) (hvol_nn c),
    fun N v hv ↦ ?_⟩
  have hriesz (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane)
      (hz : z ∈ quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
      (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :
      ∑ n : Fin N, ‖(v n).1 z c.out j‖ ^ 2 ≤ B c := by
    let α : Fin N → ℂ := fun n ↦ starRingEnd ℂ ((v n).1 z c.out j)
    let f₀ : IndefQuatForms D τ₀ hsplit w K := ∑ n : Fin N, α n • v n
    let S : ℝ := ∑ n : Fin N, ‖(v n).1 z c.out j‖ ^ 2
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hS0 : S = 0
    · rw [show (∑ n : Fin N, ‖(v n).1 z c.out j‖ ^ 2) = S from rfl, hS0]; exact hB_nn c
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hf₀_val : f₀.1 z c.out j = (S : ℂ) := by
        simp only [f₀, S, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, α, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_sum]
      have hf₀_norm : ‖f₀‖ ^ 2 = S := by
        have hin : ⟪f₀, f₀⟫_ℂ = (S : ℂ) := by
          have hkr (m n : Fin N) : ⟪v m, v n⟫_ℂ = if m = n then 1 else 0 := hv m n
          simp only [f₀, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hkr,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            α, Complex.conj_conj, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
          rfl
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), hin]; simp
      have hcomp_le (c' : QuatCurveComponents D τ₀ K) :
          ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c'.out,
            ‖e (f₀.1 u c'.out)‖ ^ 2 * u.im ^ (w.k τ₀) =
            (peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK f₀ f₀).re -
              ∑ c'' ∈ Finset.univ.erase c',
                ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c''.out,
                  ‖e (f₀.1 u c''.out)‖ ^ 2 * u.im ^ (w.k τ₀) := by
        have hre : (peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK f₀ f₀).re =
            ∑ c'' : QuatCurveComponents D τ₀ K,
              ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c''.out,
                ‖e (f₀.1 u c''.out)‖ ^ 2 * u.im ^ (w.k τ₀) := by
          simp only [peterssonInner, finsum_eq_sum_of_fintype, Complex.re_sum]
          refine Finset.sum_congr rfl fun c'' _ ↦ ?_
          rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
            (integrableOn_petersson_comp D τ₀ hF hindef hsplit w 𝒪 hKo hK f₀ f₀ c'')]
          refine setIntegral_congr_fun
            (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c''.out) fun u _ ↦ ?_
          rw [Complex.reCLM_apply, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          exact congrArg (· * u.im ^ (w.k τ₀))
            (by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (e (f₀.1 u c''.out)))
        rw [hre, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c')]; ring
      have hfc_le : ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
            ‖e (f₀.1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀) ≤ S := by
        rw [hcomp_le c, ← hf₀_norm, show ‖f₀‖ ^ 2 = (cd.inner f₀ f₀).re from
          Real.sq_sqrt (cd.re_inner_nonneg f₀)]
        exact sub_le_self _ (Finset.sum_nonneg fun c'' _ ↦ setIntegral_nonneg
          (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c''.out) fun _ _ ↦ by positivity)
      have hev := hB_bd c f₀ z hz j
      rw [hf₀_val, Complex.norm_of_nonneg hS_nn] at hev
      exact (mul_le_mul_iff_left₀ hS_pos).mp (by
        calc S * S = S ^ 2 := (sq S).symm
          _ ≤ B c * ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
                ‖e (f₀.1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀) := hev
          _ ≤ B c * S := mul_le_mul_of_nonneg_left hfc_le (hB_nn c))
  have hsum_e (c : QuatCurveComponents D τ₀ K) (z : UpperHalfPlane)
      (hz : z ∈ quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) :
      ∑ n : Fin N, ‖e ((v n).1 z c.out)‖ ^ 2 ≤
        ‖e.toContinuousLinearMap‖ ^ 2 *
          (Fintype.card (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) : ℝ) * B c := by
    have hpt (n : Fin N) : ‖e ((v n).1 z c.out)‖ ^ 2 ≤
        ‖e.toContinuousLinearMap‖ ^ 2 *
          ∑ j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1),
            ‖(v n).1 z c.out j‖ ^ 2 := by
      have hn_pi : ‖(v n).1 z c.out‖ ^ 2 ≤
          ∑ j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1),
            ‖(v n).1 z c.out j‖ ^ 2 := by
        rw [Pi.norm_def]
        have hsq_sup : ((Finset.univ.sup fun j ↦ ‖(v n).1 z c.out j‖₊ : ℝ≥0) : ℝ) ^ 2 ≤
            ∑ j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1),
              ‖(v n).1 z c.out j‖ ^ 2 := by
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
            fun j ↦ ‖(v n).1 z c.out j‖₊
          rw [hj₀]
          simpa only [coe_nnNorm] using
            Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(v n).1 z c.out j‖) (Finset.mem_univ j₀)
        simpa [NNReal.coe_pow] using hsq_sup
      calc ‖e ((v n).1 z c.out)‖ ^ 2
          ≤ (‖e.toContinuousLinearMap‖ * ‖(v n).1 z c.out‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (e.toContinuousLinearMap.le_opNorm _) 2
        _ = ‖e.toContinuousLinearMap‖ ^ 2 * ‖(v n).1 z c.out‖ ^ 2 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hn_pi (sq_nonneg _)
    calc ∑ n : Fin N, ‖e ((v n).1 z c.out)‖ ^ 2
        ≤ ∑ n : Fin N, ‖e.toContinuousLinearMap‖ ^ 2 *
            ∑ j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1),
              ‖(v n).1 z c.out j‖ ^ 2 := Finset.sum_le_sum fun n _ ↦ hpt n
      _ = ‖e.toContinuousLinearMap‖ ^ 2 *
            ∑ j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1),
              ∑ n : Fin N, ‖(v n).1 z c.out j‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ‖e.toContinuousLinearMap‖ ^ 2 *
            ∑ _j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1), B c :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hriesz c z hz j) (sq_nonneg _)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  calc (N : ℝ)
      = ∑ n : Fin N, (peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK (v n) (v n)).re := by
          simp [hv]
    _ = ∑ n : Fin N, ∑ c : QuatCurveComponents D τ₀ K,
          ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
            ‖e ((v n).1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [peterssonInner, finsum_eq_sum_of_fintype, Complex.re_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
            (integrableOn_petersson_comp D τ₀ hF hindef hsplit w 𝒪 hKo hK (v n) (v n) c)]
          refine setIntegral_congr_fun
            (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) fun u _ ↦ ?_
          rw [Complex.reCLM_apply, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          exact congrArg (· * u.im ^ (w.k τ₀))
            (by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (e ((v n).1 u c.out)))
    _ = ∑ c : QuatCurveComponents D τ₀ K,
          ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
            (∑ n : Fin N, ‖e ((v n).1 u c.out)‖ ^ 2) * u.im ^ (w.k τ₀) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose_spec.1
          have hint_n (n : Fin N) : IntegrableOn (fun u : UpperHalfPlane ↦
                ‖e ((v n).1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀))
              (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) := by
            have hcont : Continuous fun u : UpperHalfPlane ↦ ‖e ((v n).1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀) :=
              ((e.continuous.comp (indefQuatForms_continuous (v n).2 c.out)).norm.pow 2).mul
                (UpperHalfPlane.continuous_im.pow (w.k τ₀))
            exact (hcont.continuousOn.integrableOn_compact hKc).mono_set
              (quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
          have hswap (s : Finset (Fin N)) :
              (∑ n ∈ s, ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
                  ‖e ((v n).1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀)) =
                ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
                  (∑ n ∈ s, ‖e ((v n).1 u c.out)‖ ^ 2) * u.im ^ (w.k τ₀) ∧
              IntegrableOn (fun u : UpperHalfPlane ↦ (∑ n ∈ s, ‖e ((v n).1 u c.out)‖ ^ 2) * u.im ^ (w.k τ₀))
                (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) := by
            induction s using Finset.induction_on with
            | empty => simp
            | @insert n s hns ih =>
                refine ⟨?_, ?_⟩
                · rw [Finset.sum_insert hns, ih.1, ← integral_add (hint_n n) ih.2]
                  refine setIntegral_congr_fun
                    (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) fun u _ ↦ ?_
                  simp only [Finset.sum_insert hns, add_mul]
                · refine ((hint_n n).add ih.2).congr_fun (fun u _ ↦ ?_)
                    (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
                  simp only [Pi.add_apply, Finset.sum_insert hns, add_mul]
          exact (hswap Finset.univ).1
    _ ≤ M := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          have hKc := (exists_isCompact_uhp_gammaStab hF hindef hsplit 𝒪 hKo hK c.out).choose_spec.1
          have hint_n (n : Fin N) : IntegrableOn (fun u : UpperHalfPlane ↦
                ‖e ((v n).1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀))
              (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) := by
            have hcont : Continuous fun u : UpperHalfPlane ↦ ‖e ((v n).1 u c.out)‖ ^ 2 * u.im ^ (w.k τ₀) :=
              ((e.continuous.comp (indefQuatForms_continuous (v n).2 c.out)).norm.pow 2).mul
                (UpperHalfPlane.continuous_im.pow (w.k τ₀))
            exact (hcont.continuousOn.integrableOn_compact hKc).mono_set
              (quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
          have hintL : IntegrableOn (fun u : UpperHalfPlane ↦
                (∑ n : Fin N, ‖e ((v n).1 u c.out)‖ ^ 2) * u.im ^ (w.k τ₀))
              (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) := by
            have hind (s : Finset (Fin N)) : IntegrableOn (fun u : UpperHalfPlane ↦
                (∑ n ∈ s, ‖e ((v n).1 u c.out)‖ ^ 2) * u.im ^ (w.k τ₀))
                (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) := by
              induction s using Finset.induction_on with
              | empty => simp
              | @insert n s hns ih =>
                  refine ((hint_n n).add ih).congr_fun (fun u _ ↦ ?_)
                    (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)
                  simp only [Pi.add_apply, Finset.sum_insert hns, add_mul]
            exact hind Finset.univ
          have hintR : IntegrableOn (fun u : UpperHalfPlane ↦
                (‖e.toContinuousLinearMap‖ ^ 2 *
                  (Fintype.card (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) : ℝ) * B c) *
                  u.im ^ (w.k τ₀))
              (quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out) :=
            (((UpperHalfPlane.continuous_im.pow (w.k τ₀)).continuousOn.integrableOn_compact hKc).mono_set
              (quatFundDomain_subset_compact D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)).const_mul _
          calc ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
                  (∑ n : Fin N, ‖e ((v n).1 u c.out)‖ ^ 2) * u.im ^ (w.k τ₀)
              ≤ ∫ u in quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out,
                  (‖e.toContinuousLinearMap‖ ^ 2 *
                    (Fintype.card (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) : ℝ) * B c) *
                    u.im ^ (w.k τ₀) :=
                setIntegral_mono_ae_restrict hintL hintR
                  ((ae_restrict_mem (measurableSet_quatFundDomain D τ₀ hF hindef hsplit 𝒪 hKo hK c.out)).mono
                    fun u hu ↦ mul_le_mul_of_nonneg_right (hsum_e c u hu) (by positivity))
            _ = _ := integral_const_mul _ _

private lemma exists_linearIndependent_fin_of_not_finite {V : Type*} [AddCommGroup V]
    [Module ℂ V] (hinf : ¬ Module.Finite ℂ V) :
    ∀ n : ℕ, ∃ v : Fin n → V, LinearIndependent ℂ v
  | 0 => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | n + 1 => by
      obtain ⟨v, hv⟩ := exists_linearIndependent_fin_of_not_finite hinf n
      have hfin : Module.Finite ℂ (Submodule.span ℂ (Set.range v)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
      have hne : Submodule.span ℂ (Set.range v) ≠ ⊤ := fun htop ↦ hinf (by
        have heq : (Submodule.span ℂ (Set.range v)) ≃ₗ[ℂ] V :=
          LinearEquiv.ofTop (Submodule.span ℂ (Set.range v)) htop
        exact Module.Finite.equiv heq)
      have hex : ∃ x : V, x ∉ Submodule.span ℂ (Set.range v) := by
        by_contra h; push Not at h; exact hne (eq_top_iff.mpr fun x _ ↦ h x)
      obtain ⟨x, hx⟩ := hex
      refine ⟨Fin.cons x v, Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero] at hc
      have hc0 : c 0 = 0 := by
        by_contra hne0
        have hmem : x ∈ Submodule.span ℂ (Set.range v) := by
          have h1 : c 0 • x = -(∑ j : Fin n, c j.succ • v j) := eq_neg_of_add_eq_zero_left hc
          have h2 : x = (-(c 0)⁻¹) • ∑ j : Fin n, c j.succ • v j := by
            have h3 := congrArg ((c 0)⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_neg] at h3
            rw [h3]; exact (neg_smul (c 0)⁻¹ _).symm
          rw [h2]
          exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
        exact hx hmem
      have hc_tail : ∀ j : Fin n, c j.succ = 0 := Fintype.linearIndependent_iff.mp hv _ (by
        simpa [hc0] using hc)
      exact Fin.cases hc0 hc_tail i

/-- **Finite-Dimensionality of `IndefQuatForms`** for `w.k τ ≥ 2` (`[F : ℚ] ≥ 2`). -/
theorem finiteDimensional_indefQuatForms (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) :
    Module.Finite ℂ (IndefQuatForms D τ₀ hsplit w K) := by
  by_contra hinf
  obtain ⟨M, _, hM⟩ := card_orthonormal_le_bound D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  obtain ⟨v, hv⟩ := exists_linearIndependent_fin_of_not_finite hinf (Nat.floor M + 1)
  let cd := peterssonCore D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  let _ : NormedAddCommGroup (IndefQuatForms D τ₀ hsplit w K) := cd.toNormedAddCommGroup
  let _ := peterssonInnerSpace D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  have hon := InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℂ) hv
  have hle := hM (Nat.floor M + 1) (InnerProductSpace.gramSchmidtNormed ℂ v) fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      have h1 : ⟪InnerProductSpace.gramSchmidtNormed ℂ v i,
          InnerProductSpace.gramSchmidtNormed ℂ v i⟫_ℂ =
          ((‖InnerProductSpace.gramSchmidtNormed ℂ v i‖ ^ 2 : ℝ) : ℂ) := by
        simp [inner_self_eq_norm_sq_to_K]
      rw [show peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK _ _ =
          ⟪InnerProductSpace.gramSchmidtNormed ℂ v i, InnerProductSpace.gramSchmidtNormed ℂ v i⟫_ℂ from rfl,
        h1, hon.1 i]; simp
    · simp only [hij, ite_false]; exact hon.2 hij
  have : M < (Nat.floor M + 1 : ℝ) := Nat.lt_floor_add_one M
  push_cast at hle; linarith

/-- **Petersson Orthonormal Basis & Trace Identity** on `IndefQuatForms D τ₀ hsplit w K`. -/
theorem exists_petersson_orthonormalBasis (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) {w : QuatWeight F} {c_w : ℤ}
    (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic} (hKo : IsOpen (K : Set D.QuatAdelic))
    (hK : K ≤ D.adelicOrderUnits 𝒪) :
    ∃ (n : ℕ) (b : Fin n → IndefQuatForms D τ₀ hsplit w K),
      (∀ i j, peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK (b i) (b j) =
        if i = j then 1 else 0) ∧
      (∀ f, ∑ i, peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK (b i) f • b i = f) ∧
      (∀ T : IndefQuatForms D τ₀ hsplit w K →ₗ[ℂ] IndefQuatForms D τ₀ hsplit w K,
        LinearMap.trace ℂ (IndefQuatForms D τ₀ hsplit w K) T =
          ∑ i, peterssonInner D τ₀ hF hindef hsplit w 𝒪 hKo hK (b i) (T (b i))) := by
  have : Module.Finite ℂ (IndefQuatForms D τ₀ hsplit w K) :=
    finiteDimensional_indefQuatForms D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  let cd := peterssonCore D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  let _ : NormedAddCommGroup (IndefQuatForms D τ₀ hsplit w K) := cd.toNormedAddCommGroup
  let _ := peterssonInnerSpace D τ₀ hF hindef hsplit hw_ge hw_par 𝒪 hKo hK
  let b := stdOrthonormalBasis ℂ (IndefQuatForms D τ₀ hsplit w K)
  refine ⟨Module.finrank ℂ (IndefQuatForms D τ₀ hsplit w K), b,
    fun i j ↦ ?_,
    fun f ↦ b.sum_repr' f,
    fun T ↦ T.trace_eq_sum_inner b⟩
  by_cases hij : i = j
  · subst hij; simp only [ite_true]
    have h1 : ⟪b i, b i⟫_ℂ = ((‖b i‖ ^ 2 : ℝ) : ℂ) := by simp [inner_self_eq_norm_sq_to_K]
    change ⟪b i, b i⟫_ℂ = 1
    rw [h1, b.orthonormal.1 i]; simp
  · simp only [hij, ite_false]; exact b.orthonormal.2 hij

end FiniteDimAndBasis

end Lib.HilbertGalois.Carayol
