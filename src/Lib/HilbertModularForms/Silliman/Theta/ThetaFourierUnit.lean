module

public import Lib.HilbertModularForms.Analytic.FourierTorus
public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Silliman.Theta.ThetaSeriesBasic
public import Lib.HilbertModularForms.Silliman.Theta.ThetaUnitProduct
import Lib.HilbertModularForms.Silliman.Theta.ThetaGaussian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Fourier Integral Helpers for Product Theta Series

Proves `norm_eF_eq`, `integral_unitCube_eF_eq`, finite product `prod_tsum_fin`,
`summable_norm_thetaTerm`, and `even_card_of_fpf_invol`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Theta

section FourierIntegrals

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma norm_eF_eq (a : F) (z : HilbertHalfSpace F) :
    ‖eF a z‖ = Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w a * (z w).im) := by
  simp only [eF, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.im_sum, Complex.mul_im]

private lemma pi_prod_integral_eq_zero {ι : Type*} [Fintype ι] (j₀ : ι) (f₀ : ι → ℝ → ℂ)
    (hf₀ : ∫ x in Set.Icc (0 : ℝ) 1, f₀ j₀ x = 0)
    (_hcont : ∀ j, Continuous (f₀ j)) :
    (∫ t in Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1, ∏ j, f₀ j (t j)) = 0 := by
  classical
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hpi : (volume.restrict (Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1)) =
      Measure.pi fun _ : ι ↦ μ₀ := by
    rw [volume_pi, Measure.restrict_pi_pi]
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (· = j₀)
  have heq : (fun t : ι → ℝ ↦ ∏ j, f₀ j (t j)) =
      fun t ↦ f₀ j₀ ((e t).1 ⟨j₀, rfl⟩) * ∏ j : {j // j ≠ j₀}, f₀ j.1 ((e t).2 j) :=
    funext fun t ↦ by
      rw [← Fintype.prod_subtype_mul_prod_subtype (· = j₀) fun j ↦ f₀ j (t j)]
      congr 1
      refine (Finset.prod_eq_single (⟨j₀, rfl⟩ : {x : ι // x = j₀})
        (fun x _ hx ↦ absurd (Subtype.ext x.2) hx) ?_).trans rfl
      exact fun h ↦ by simp [Subsingleton.elim (⟨j₀, rfl⟩ : {x : ι // x = j₀}) default] at h
  rw [hpi, heq,
    (measurePreserving_piEquivPiSubtypeProd (fun _ ↦ μ₀) (· = j₀)).integral_comp'
      (fun y : _ × _ ↦ f₀ j₀ (y.1 ⟨j₀, rfl⟩) * ∏ j, f₀ j.1 (y.2 j)),
    integral_prod_mul (fun a : {j // j = j₀} → ℝ ↦ f₀ j₀ (a ⟨j₀, rfl⟩))
      (fun b : {j // j ≠ j₀} → ℝ ↦ ∏ j, f₀ j.1 (b j))]
  let _ : Unique {j // j = j₀} := ⟨⟨⟨j₀, rfl⟩⟩, fun ⟨_, hj⟩ ↦ Subtype.ext hj⟩
  have h1 : (∫ a : {j // j = j₀} → ℝ, f₀ j₀ (a ⟨j₀, rfl⟩) ∂Measure.pi fun _ ↦ μ₀) = 0 :=
    ((measurePreserving_piUnique (fun _ : {j // j = j₀} ↦ μ₀)).integral_comp' (f₀ j₀)).trans hf₀
  exact mul_eq_zero_of_left (by convert h1) _

theorem integral_unitCube_eF_eq (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {d : F}
    (hd : d ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)) :
    (∫ t in unitCube I, eF d (realLinComb I t)) = if d = 0 then 1 else 0 := by
  split_ifs with hd0
  · subst hd0
    have he0 : ∀ t, eF (0 : F) (realLinComb I t) = 1 := fun t ↦ by simp [eF]
    simp_rw [he0, setIntegral_const, Complex.real_smul, mul_one, Measure.real_def, volume_unitCube,
      ENNReal.toReal_one, Complex.ofReal_one]
  · have hd' : d ∈ Submodule.traceDual ℤ ℚ (I : Submodule (𝓞 F) F) := by
      simp only [FractionalIdeal.dual, Units.ne_zero I, ↓reduceDIte] at hd; exact hd
    let b := NumberField.basisOfFractionalIdeal F I
    choose m hm using fun j ↦ Submodule.mem_traceDual.mp hd' (b j)
      ((NumberField.mem_span_basisOfFractionalIdeal F).mp (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, m j₀ ≠ 0 := by
      by_contra! hall
      exact hd0 ((_root_.traceForm_nondegenerate ℚ F).1 d fun x ↦ by
        rw [← b.sum_repr x, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h := hm j
        rw [hall j, map_zero] at h
        rw [map_smul, smul_eq_mul, ← h, mul_zero])
    let f₀ (j) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m j : ℂ) * (x : ℂ))
    have hfac (t : _) : eF d (realLinComb I t) =
        (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w d) : ℂ) * ∏ j, f₀ j (t j) := by
      rw [show (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w d) : ℂ) =
          Complex.exp (-2 * Real.pi * ∑ w : InfinitePlace F, (realEmb w d : ℂ)) by push_cast; rfl,
        eF, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      have htr (j) : ∑ w : InfinitePlace F, (realEmb w d : ℂ) * (realEmb w (b j) : ℂ) = (m j : ℂ) := by
        have htrC : ∑ w : InfinitePlace F, (realEmb w d : ℂ) * (realEmb w (b j) : ℂ) =
            ((Algebra.trace ℚ F (d * b j) : ℚ) : ℂ) := by
          simp_rw [← Complex.ofReal_mul, ← map_mul, ← Complex.ofReal_sum]
          simpa using congrArg Complex.ofReal (trace_eq_sum_realEmb (d * b j)).symm
        rw [htrC]
        simpa [Algebra.traceForm_apply] using congrArg (Rat.cast (K := ℂ)) (hm j).symm
      have hrearr : ∑ w : InfinitePlace F, (realEmb w d : ℂ) * (realLinComb I t w : ℂ) =
          (∑ j, (m j : ℂ) * (t j : ℂ)) + Complex.I * ∑ w : InfinitePlace F, (realEmb w d : ℂ) := by
        simp only [realLinComb, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I,
          Complex.ofReal_sum, Complex.ofReal_mul]
        calc ∑ w : InfinitePlace F, (realEmb w d : ℂ) * ((∑ j, (t j : ℂ) * (realEmb w (b j) : ℂ)) + Complex.I)
            = (∑ w, ∑ j, (t j : ℂ) * ((realEmb w d : ℂ) * (realEmb w (b j) : ℂ))) +
                Complex.I * ∑ w, (realEmb w d : ℂ) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              · exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
              · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = _ := by
              rw [Finset.sum_comm]; congr 1
              exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, htr, mul_comm]
      have hII : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * ∑ w : InfinitePlace F, (realEmb w d : ℂ)) =
          -2 * (Real.pi : ℂ) * ∑ w : InfinitePlace F, (realEmb w d : ℂ) := by
        linear_combination (2 * (Real.pi : ℂ) * ∑ w : InfinitePlace F, (realEmb w d : ℂ)) * Complex.I_mul_I
      rw [hrearr, mul_add, hII, Finset.mul_sum, add_comm]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hzero : ∫ x in Set.Icc (0 : ℝ) 1, f₀ j₀ x = 0 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      let c : ℂ := 2 * Real.pi * Complex.I * (m j₀ : ℂ)
      have hc0 : c ≠ 0 := by simp [c, Real.pi_ne_zero, hj₀]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp.div_const c).congr_deriv
          (by simp [f₀, c]; field_simp [Real.pi_ne_zero, hj₀]))
        (Continuous.intervalIntegrable (by unfold f₀; fun_prop) _ _)]
      have hexp : Complex.exp c = 1 := by
        simpa [c, mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I (m j₀)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
        Complex.exp_zero, hexp, sub_self]
    have hprod : (∫ t in unitCube I, ∏ j, f₀ j (t j)) = 0 :=
      pi_prod_integral_eq_zero j₀ f₀ hzero fun j ↦ by unfold f₀; fun_prop
    simp_rw [hfac, integral_const_mul, hprod, mul_zero]

end FourierIntegrals

section ProductHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def consEquiv (α : Type*) (n : ℕ) : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  right_inv _ := funext (Fin.cases rfl fun _ ↦ rfl)

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
lemma summable_norm_finProd {n : ℕ} {α : Type*} (f : Fin n → α → ℂ)
    (hf : ∀ i, Summable fun x ↦ ‖f i x‖) :
    Summable fun X : Fin n → α ↦ ‖∏ i : Fin n, f i (X i)‖ := by
  induction n with
  | zero =>
    let _ : Unique (Fin 0 → α) := ⟨⟨Fin.elim0⟩, fun _ ↦ funext fun i ↦ i.elim0⟩
    let _ : Fintype (Fin 0 → α) := Fintype.ofSubsingleton Fin.elim0
    exact (hasSum_fintype _).summable
  | succ n ih =>
    have h1 := (hf 0).mul_of_nonneg (ih (fun i ↦ f i.succ) fun i ↦ hf i.succ)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine (consEquiv α n).summable_iff.mp (h1.congr fun p ↦ ?_)
    change ‖f 0 p.1‖ * ‖∏ i : Fin n, f i.succ (p.2 i)‖ =
      ‖∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ ↦ α) p.1 p.2 i)‖
    rw [Fin.prod_univ_succ, norm_mul]; rfl

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
lemma prod_tsum_fin {n : ℕ} {α : Type*} (f : Fin n → α → ℂ)
    (hf : ∀ i, Summable fun x ↦ ‖f i x‖) :
    (∏ i : Fin n, ∑' x : α, f i x) = ∑' X : Fin n → α, ∏ i : Fin n, f i (X i) := by
  induction n with
  | zero =>
    simp_rw [Fin.prod_univ_zero]
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → α) fun X hX ↦ absurd (funext fun i ↦ i.elim0) hX]
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i ↦ f i.succ) fun i ↦ hf i.succ]
    have hs1 : Summable (fun x ↦ ‖f 0 x‖) := hf 0
    have hs2 : Summable (fun Y : Fin n → α ↦ ‖∏ i, f i.succ (Y i)‖) :=
      summable_norm_finProd (fun i ↦ f i.succ) fun i ↦ hf i.succ
    rw [tsum_mul_tsum_of_summable_norm hs1 hs2, ← (consEquiv α n).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    change f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) =
      ∏ i : Fin (n + 1), f i (Fin.cons (α := fun _ ↦ α) p.1 p.2 i)
    rw [Fin.prod_univ_succ]; rfl

lemma summable_norm_thetaTerm {Φ : (Fin 8 → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F 8)
    {u : F} (hu : NumberField.IsTotallyPositive u) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    Summable fun x : Fin 8 → F ↦
      Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w (u * Q_E8 x) * y w) * ‖Φ (diag8 x)‖ := by
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΦ
  let z : HilbertHalfSpace F := fun w ↦
    ⟨realEmb w u * y w * Complex.I, by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_mul]
      exact mul_pos (NumberField.isTotallyPositive_iff.mp hu w (IsTotallyReal.isReal w)) (hy w)⟩
  have hz_im (w : InfinitePlace F) : (z w).im = realEmb w u * y w := by
    simp [z, Complex.mul_re]
  have hbox (b : Fin 8 → F) :
      Summable fun x : Fin 8 → F ↦
        Real.exp (-2 * Real.pi * ∑ w, realEmb w (u * Q_E8 x) * y w) * ‖boxIndicator I b (diag8 x)‖ := by
    refine (summable_thetaAdelic_box I b z).norm.congr fun x ↦ ?_
    rw [norm_mul, norm_eF_eq]
    congr 2; congr 2
    ext w
    rw [map_mul, hz_im]; ring
  have hsum_bd : Summable fun x : Fin 8 → F ↦
      ∑ b ∈ s, ‖c b‖ * (Real.exp (-2 * Real.pi * ∑ w, realEmb w (u * Q_E8 x) * y w) *
        ‖boxIndicator I b (diag8 x)‖) :=
    summable_sum fun b _ ↦ (hbox b).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun x ↦ ?_) hsum_bd
  have hbd : ‖Φ (diag8 x)‖ ≤ ∑ b ∈ s, ‖c b‖ * ‖boxIndicator I b (diag8 x)‖ := by
    rw [hc (diag8 x)]
    exact (norm_sum_le s _).trans (Finset.sum_le_sum fun b _ ↦ (norm_mul _ _).le)
  calc _ ≤ Real.exp (-2 * Real.pi * ∑ w, realEmb w (u * Q_E8 x) * y w) *
          ∑ b ∈ s, ‖c b‖ * ‖boxIndicator I b (diag8 x)‖ :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = ∑ b ∈ s, ‖c b‖ * (Real.exp (-2 * Real.pi * ∑ w, realEmb w (u * Q_E8 x) * y w) *
          ‖boxIndicator I b (diag8 x)‖) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
lemma even_card_of_fpf_invol {α : Type*} (s : Finset α) (τ : α → α)
    (hmem : ∀ x ∈ s, τ x ∈ s) (hinvol : ∀ x ∈ s, τ (τ x) = x) (hne : ∀ x ∈ s, τ x ≠ x) :
    ∃ n : ℕ, s.card = 2 * n := by
  classical
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp at hcard; simp [← hcard]⟩
    · let s' := (s.erase x).erase (τ x)
      have hτx : τ x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
      have hs'_card : s'.card = m - 2 := by
        rw [Finset.card_erase_of_mem hτx, Finset.card_erase_of_mem hx, hcard]; omega
      have hm2 : 2 ≤ m := by
        have hlt1 : 0 < (s.erase x).card := Finset.card_pos.mpr ⟨τ x, hτx⟩
        have := Finset.card_erase_lt_of_mem hx
        omega
      have hs'_lt : s'.card < m := by rw [hs'_card]; omega
      have hs'_mem : ∀ y ∈ s', τ y ∈ s' := fun y hy ↦ by
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨fun h1 ↦ hy2.1 ?_, Finset.mem_erase.mpr ⟨fun h2 ↦ hy1.1 ?_, hmem y hy2.2⟩⟩
        · simpa [hinvol y hy2.2, hinvol x hx] using congrArg τ h1
        · simpa [hinvol y hy2.2] using congrArg τ h2
      have hs'_inv : ∀ y ∈ s', τ (τ y) = y :=
        fun y hy ↦ hinvol y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have hs'_ne : ∀ y ∈ s', τ y ≠ y :=
        fun y hy ↦ hne y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      obtain ⟨k, hk⟩ := ih s'.card hs'_lt s' hs'_mem hs'_inv hs'_ne rfl
      refine ⟨k + 1, ?_⟩
      omega

end ProductHelpers

end Lib.HilbertModularForms.Silliman.Theta
