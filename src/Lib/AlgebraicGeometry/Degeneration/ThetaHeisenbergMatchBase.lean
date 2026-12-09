module

public import Lib.AlgebraicGeometry.Degeneration.ThetaValuationBase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Heisenberg Representation Matching on Theta Spaces

Develops the evenness involution `invertLaurent`, exact multiplier norm forcing from periodic
`thetaTranslate` iteration, the support and quadratic valuation structure of a Lagrangian-invariant
section in `ThetaSpace a`, and properness of `Lg ⊔ H_tor` in a finite abelian group with a
shared `r`-torsion subgroup.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology Matrix

namespace Lib.AlgebraicGeometry.Degeneration

/-! ### Evenness involution `invertLaurent` -/

section InvertLaurent
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

private lemma polyannulusWeight_neg (r : PolyannulusRadii g) (k : Fin g → ℤ) :
    let r_inv : PolyannulusRadii g := ⟨fun i ↦ (r.R i)⁻¹, fun i ↦ (r.ρ i)⁻¹,
      fun i ↦ inv_pos.mpr ((r.pos i).trans_le (r.le i)), fun i ↦ inv_anti₀ (r.pos i) (r.le i)⟩
    polyannulusWeight r.ρ r.R (-k) = polyannulusWeight r_inv.ρ r_inv.R k := by
  intro r_inv; simp only [polyannulusWeight, Pi.neg_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [r_inv]; split_ifs with h1 h2
  · simp [show k i = 0 by omega]
  · simp [zpow_neg]
  · simp [zpow_neg]
  · omega

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Involution `(invertLaurent χ₀ f)(X) = X^{-χ₀} f(X⁻¹)`, i.e. coefficient `m ↦ f.coeff (-m - χ₀)`. -/
def invertLaurent (χ₀ : Fin g → ℤ) (f : EntireLaurent K g) : EntireLaurent K g where
  coeff m := f.coeff (-m - χ₀)
  tendsto_zero r := by
    let r_inv : PolyannulusRadii g := ⟨fun i ↦ (r.R i)⁻¹, fun i ↦ (r.ρ i)⁻¹,
      fun i ↦ inv_pos.mpr ((r.pos i).trans_le (r.le i)), fun i ↦ inv_anti₀ (r.pos i) (r.le i)⟩
    let e : (Fin g → ℤ) ≃ (Fin g → ℤ) :=
      ⟨fun m ↦ -m - χ₀, fun k ↦ -k - χ₀, fun m ↦ by ext i; simp, fun k ↦ by ext i; simp⟩
    have hbound : ∀ m, ‖f.coeff (-m - χ₀)‖ * polyannulusWeight r.ρ r.R m ≤
        (‖f.coeff (e m)‖ * polyannulusWeight r_inv.ρ r_inv.R (e m)) * polyannulusWeight r.ρ r.R (-χ₀) := fun m ↦ by
      have hm : m = -(e m) + (-χ₀) := by ext i; simp [e]
      calc ‖f.coeff (-m - χ₀)‖ * polyannulusWeight r.ρ r.R m
          = ‖f.coeff (e m)‖ * polyannulusWeight r.ρ r.R (-(e m) + (-χ₀)) := by
              rw [show -m - χ₀ = e m from rfl]; conv_lhs => arg 2; rw [hm]
        _ ≤ ‖f.coeff (e m)‖ * (polyannulusWeight r.ρ r.R (-(e m)) * polyannulusWeight r.ρ r.R (-χ₀)) :=
            mul_le_mul_of_nonneg_left (polyannulusWeight_add_le r.pos r.le _ _) (norm_nonneg _)
        _ = (‖f.coeff (e m)‖ * polyannulusWeight r_inv.ρ r_inv.R (e m)) * polyannulusWeight r.ρ r.R (-χ₀) := by
            rw [polyannulusWeight_neg]; ring
    have htend : Tendsto (fun m ↦ (‖f.coeff (e m)‖ * polyannulusWeight r_inv.ρ r_inv.R (e m)) *
        polyannulusWeight r.ρ r.R (-χ₀)) cofinite (𝓝 0) := by
      simpa using ((f.tendsto_zero r_inv).comp e.injective.tendsto_cofinite).mul_const (polyannulusWeight r.ρ r.R (-χ₀))
    exact tendsto_const_nhds.squeeze htend (fun m ↦ mul_nonneg (norm_nonneg _) (polyannulusWeight_pos r.pos r.le m).le) hbound

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp] theorem invertLaurent_coeff (χ₀ : Fin g → ℤ) (f : EntireLaurent K g) (m : Fin g → ℤ) :
    (invertLaurent χ₀ f).coeff m = f.coeff (-m - χ₀) := rfl

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma evalChar_inv_right (m : Fin g → ℤ) (x : Fin g → Kˣ) :
    evalChar m x⁻¹ = (evalChar m x)⁻¹ := by
  simp only [evalChar, Pi.inv_apply, inv_zpow, Finset.prod_inv_distrib]

theorem invertLaurent_mem_thetaSpace {Y : Subgroup (Fin g → Kˣ)} {a : EntireAutomorphyFactor K g Y}
    (χ₀ : Fin g → ℤ) (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1)
    {f : EntireLaurent K g} (hf : f ∈ ThetaSpace a) : invertLaurent χ₀ f ∈ ThetaSpace a := by
  rw [mem_thetaSpace_iff, a.isEquivariant_iff_coeff] at hf ⊢
  intro y χ
  have hidx : -(χ + a.φ y) - χ₀ = (-χ - χ₀) + a.φ y⁻¹ := by rw [a.φ_inv]; abel
  rw [invertLaurent_coeff, hidx, hf y⁻¹ (-χ - χ₀), invertLaurent_coeff]
  have hev1 : evalChar (-χ - χ₀) (y⁻¹).1 = evalChar χ y.1 * evalChar χ₀ y.1 := by
    rw [show -χ - χ₀ = -(χ + χ₀) by abel, evalChar_neg, Subgroup.coe_inv, evalChar_inv_right, inv_inv, evalChar_add]
  have hd := congrArg (Units.val : Kˣ → K) (hsym y)
  simp only [Units.val_mul] at hd
  rw [show (a.d y⁻¹ : K) * (evalChar (-χ - χ₀) (y⁻¹).1).val = (a.d y : K) * (evalChar χ y.1).val by
    rw [hev1, Units.val_mul, hd]; ring]

theorem invertLaurent_eval (χ₀ : Fin g → ℤ) (f : EntireLaurent K g) (x : Fin g → Kˣ) :
    EntireLaurent.eval (L := K) x (invertLaurent χ₀ f) = (evalChar (-χ₀) x).val * EntireLaurent.eval (L := K) x⁻¹ f := by
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) :=
    ⟨fun m ↦ -m - χ₀, fun k ↦ -k - χ₀, fun m ↦ by ext i; simp, fun k ↦ by ext i; simp⟩
  rw [EntireLaurent.eval_apply, EntireLaurent.eval_apply, ← tsum_mul_left, ← e.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  have hev : (evalChar (e k) x).val = (evalChar (-χ₀) x).val * (evalChar k x⁻¹).val := by
    have h1 : evalChar (-k - χ₀) x = evalChar (-χ₀) x * evalChar k x⁻¹ := by
      rw [show -k - χ₀ = (-χ₀) + (-k) by abel, evalChar_add]; congr 1; rw [evalChar_neg, evalChar_inv_right]
    exact congrArg Units.val h1
  have hcoeff : f.coeff (-(e k) - χ₀) = f.coeff k := by congr 1; ext i; dsimp [e]; ring
  simp only [invertLaurent_coeff, Algebra.algebraMap_self_apply]
  rw [hcoeff, hev]; ring

theorem two_smul_add_mem_of_invertLaurent_eq_smul {L₀ : AddSubgroup (Fin g → ℤ)} {χ₀ χ_star : Fin g → ℤ}
    {f : EntireLaurent K g} (hf0 : f ≠ 0) (hsupp : ∀ m, m - χ_star ∉ L₀ → f.coeff m = 0)
    (hinv : ∃ ε : Kˣ, invertLaurent χ₀ f = (ε : K) • f) : 2 • χ_star + χ₀ ∈ L₀ := by
  obtain ⟨ε, hε⟩ := hinv
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin g → ℤ, f.coeff m₀ ≠ 0 := by by_contra! h; exact hf0 (EntireLaurent.ext h)
  have hm₀_mem : m₀ - χ_star ∈ L₀ := by by_contra hnot; exact hm₀ (hsupp m₀ hnot)
  have hinv_coeff : f.coeff (-m₀ - χ₀) ≠ 0 := by
    have h := congrArg (fun p : EntireLaurent K g ↦ p.coeff m₀) hε
    rw [invertLaurent_coeff, EntireLaurent.smul_coeff] at h
    rw [h]; exact mul_ne_zero ε.ne_zero hm₀
  have hm₀'_mem : (-m₀ - χ₀) - χ_star ∈ L₀ := by by_contra hnot; exact hinv_coeff (hsupp _ hnot)
  have hneg : -(2 • χ_star + χ₀) = (m₀ - χ_star) + ((-m₀ - χ₀) - χ_star) := by ext i; simp; ring
  exact L₀.neg_mem_iff.mp (hneg ▸ L₀.add_mem hm₀_mem hm₀'_mem)

end InvertLaurent

/-! ### Exact multiplier norm forced by periodic `thetaTranslate` iteration -/

section IterateNorm
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  {a : EntireAutomorphyFactor K g Y}

theorem thetaTranslate_iterate_eq_d {N : ℕ} {x_s : Fin g → Kˣ} {χ_s : Fin g → ℤ} {c_s : Kˣ} {y_s : Y}
    (hxN : x_s ^ N = y_s.1) (hφ_ys : a.φ y_s = (N : ℤ) • χ_s) {f : EntireLaurent K g} (hf0 : f ≠ 0)
    (hf_eq : a.IsEquivariant f) (hiter : (thetaTranslate x_s χ_s c_s)^[N] f = f) :
    c_s ^ N * evalChar χ_s x_s ^ ((N : ℤ) * ((N : ℤ) - 1) / 2) = a.d y_s := by
  let C : Kˣ := c_s ^ N * evalChar χ_s x_s ^ ((N : ℤ) * ((N : ℤ) - 1) / 2)
  have h1 : thetaTranslate y_s.1 (a.φ y_s) C f = f := by
    simpa [C, hxN, hφ_ys, thetaTranslate_iterate] using hiter
  have h2 : ((C : K) * (a.d y_s : K)⁻¹) • f = f := by
    calc ((C : K) * (a.d y_s : K)⁻¹) • f
        = EntireLaurent.monomial (a.φ y_s) (C : K) * EntireLaurent.monomial (-(a.φ y_s)) ((a.d y_s : K)⁻¹) * f := by
            ext m; simp [EntireLaurent.monomial_mul, Algebra.smul_def]
      _ = EntireLaurent.monomial (a.φ y_s) (C : K) * ((a.factor y_s : EntireLaurent K g) * f) := by
            rw [← a.factor_eq_monomial, mul_assoc]
      _ = thetaTranslate y_s.1 (a.φ y_s) C f := by rw [← hf_eq y_s, thetaTranslate]
      _ = f := h1
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin g → ℤ, f.coeff m₀ ≠ 0 := by by_contra! h; exact hf0 (EntireLaurent.ext h)
  have hc := congrArg (fun p : EntireLaurent K g ↦ p.coeff m₀) h2
  rw [EntireLaurent.smul_coeff] at hc
  have hmul : (C : K) * (a.d y_s : K)⁻¹ = 1 := mul_right_cancel₀ hm₀ (by simpa using hc)
  exact Units.ext (eq_of_mul_inv_eq_one hmul)

theorem norm_c_of_thetaTranslate_iterate_eq (χ₀ : Fin g → ℤ) (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1)
    {N : ℕ} (hN_pos : 0 < N) {x_s : Fin g → Kˣ} {χ_s : Fin g → ℤ} {c_s : Kˣ} {y_s : Y}
    (hxN : x_s ^ N = y_s.1) (hφ_ys : a.φ y_s = (N : ℤ) • χ_s) {f : EntireLaurent K g} (hf0 : f ≠ 0)
    (hf_eq : a.IsEquivariant f) (hiter : (thetaTranslate x_s χ_s c_s)^[N] f = f) :
    ‖(c_s : K)‖ = Real.exp (-((1 / 2 : ℝ) * (∑ i : Fin g, (χ₀ i : ℝ) * logNorm x_s i) +
      (1 / 2 : ℝ) * (∑ i : Fin g, (χ_s i : ℝ) * logNorm x_s i))) := by
  have hd := thetaTranslate_iterate_eq_d hxN hφ_ys hf0 hf_eq hiter
  let e : ℤ := (N : ℤ) * ((N : ℤ) - 1) / 2
  have hlog_eq : -Real.log ‖(c_s ^ N : Kˣ).val‖ + -Real.log ‖(evalChar χ_s x_s ^ e).val‖ = a.valQuad y_s := by
    have := congrArg (fun z : Kˣ ↦ -Real.log ‖(z : K)‖) hd
    rw [Units.val_mul, norm_mul, Real.log_mul (norm_pos_iff.mpr (c_s ^ N).ne_zero).ne'
      (norm_pos_iff.mpr (evalChar χ_s x_s ^ e).ne_zero).ne'] at this
    simpa [e, EntireAutomorphyFactor.valQuad, neg_add, add_comm] using this
  have hc_log : -Real.log ‖(c_s ^ N : Kˣ).val‖ = (N : ℝ) * (-Real.log ‖(c_s : K)‖) := by
    simp [Units.val_pow_eq_pow_val]
  have hev_log : -Real.log ‖(evalChar χ_s x_s ^ e).val‖ =
      ((N : ℝ) * ((N : ℝ) - 1) / 2) * ∑ i : Fin g, (χ_s i : ℝ) * logNorm x_s i := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, Real.log_zpow, neg_mul_eq_mul_neg, neg_log_norm_evalChar]
    congr 1
    have hmul := congrArg (Int.cast (R := ℝ)) (Int.ediv_mul_cancel (Int.even_mul_pred_self N).two_dvd)
    push_cast at hmul
    exact eq_div_of_mul_eq two_ne_zero hmul
  have hquad_eq : a.valQuad y_s = (1 / 2 : ℝ) * (N : ℝ) * (∑ i : Fin g, (χ₀ i : ℝ) * logNorm x_s i) +
      (1 / 2 : ℝ) * (N : ℝ) ^ 2 * (∑ i : Fin g, (χ_s i : ℝ) * logNorm x_s i) := by
    rw [a.valQuad_eq_valLin_add_half_valBilin]
    have hlog_ys : logNorm y_s.1 = (N : ℝ) • logNorm x_s := by
      rw [← hxN]; simpa using logNorm_zpow x_s N
    have hlin : a.valLin y_s = (1 / 2 : ℝ) * (N : ℝ) * ∑ i : Fin g, (χ₀ i : ℝ) * logNorm x_s i := by
      have h2 := a.two_mul_valLin_eq χ₀ hsym y_s
      rw [hlog_ys] at h2; simp only [Pi.smul_apply, smul_eq_mul] at h2
      have : ∑ i : Fin g, (χ₀ i : ℝ) * ((N : ℝ) * logNorm x_s i) = (N : ℝ) * ∑ i : Fin g, (χ₀ i : ℝ) * logNorm x_s i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hbil : a.valBilin y_s y_s = (N : ℝ) ^ 2 * ∑ i : Fin g, (χ_s i : ℝ) * logNorm x_s i := by
      rw [a.valBilin_eq_sum, hφ_ys, hlog_ys]
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin, hbil]; ring
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have hlogc : -Real.log ‖(c_s : K)‖ = (1 / 2 : ℝ) * (∑ i : Fin g, (χ₀ i : ℝ) * logNorm x_s i) +
      (1 / 2 : ℝ) * (∑ i : Fin g, (χ_s i : ℝ) * logNorm x_s i) := by
    apply mul_left_cancel₀ hN0
    calc (N : ℝ) * (-Real.log ‖(c_s : K)‖)
        = a.valQuad y_s - -Real.log ‖(evalChar χ_s x_s ^ e).val‖ := by linarith
      _ = (N : ℝ) * ((1 / 2 : ℝ) * (∑ i : Fin g, (χ₀ i : ℝ) * logNorm x_s i) +
            (1 / 2 : ℝ) * (∑ i : Fin g, (χ_s i : ℝ) * logNorm x_s i)) := by rw [hquad_eq, hev_log]; ring
  have hexp := congrArg (fun t : ℝ ↦ Real.exp (-t)) hlogc
  simpa [Real.exp_log (norm_pos_iff.mpr c_s.ne_zero)] using hexp

theorem pow_eq_one_of_thetaTranslate_iterate_eq {N : ℕ} (hN_pos : 0 < N) {x_s : Fin g → Kˣ} {c_s : Kˣ}
    (hxN : x_s ^ N = 1) {f : EntireLaurent K g} (hf0 : f ≠ 0)
    (hiter : (thetaTranslate x_s 0 c_s)^[N] f = f) : c_s ^ N = 1 ∧ ‖(c_s : K)‖ = 1 := by
  have h1 : (c_s ^ N : Kˣ).val • f = f := by
    have hit := thetaTranslate_iterate x_s 0 c_s f N
    rw [hiter, hxN, smul_zero, evalChar_zero, one_zpow, mul_one] at hit
    ext m; simpa [thetaTranslate_coeff] using congrArg (fun p : EntireLaurent K g ↦ p.coeff m) hit.symm
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Fin g → ℤ, f.coeff m₀ ≠ 0 := by by_contra! h; exact hf0 (EntireLaurent.ext h)
  have hc := congrArg (fun p : EntireLaurent K g ↦ p.coeff m₀) h1
  rw [EntireLaurent.smul_coeff] at hc
  have hcN : c_s ^ N = 1 := Units.ext (mul_right_cancel₀ hm₀ (by simpa using hc))
  refine ⟨hcN, ?_⟩
  have hnN : ‖(c_s : K)‖ ^ N = 1 := by rw [← norm_pow, ← Units.val_pow_eq_pow_val, hcN, Units.val_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN_pos.ne').mp hnN

end IterateNorm

/-! ### Lagrangian-invariant section structure and `Lg ⊔ H_tor ≠ ⊤` -/

section LagrangianMatching
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {Y : Subgroup (Fin g → Kˣ)}
  {a : EntireAutomorphyFactor K g Y} (ha : a.IsAmple) (χ₀ : Fin g → ℤ)

private lemma amplePhiMatrix_det_ne_zero'' : (a.amplePhiMatrix ha).det ≠ 0 := by
  let b := a.ampleBasis ha; let ΦZ : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i k ↦ a.φ (b i) k
  change ((Int.castRingHom ℝ).mapMatrix ΦZ).det ≠ 0; rw [← RingHom.map_det, Int.coe_castRingHom, Int.cast_ne_zero]
  intro hdet; obtain ⟨n, hn0, hn⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet; apply hn0
  have hφ0 : a.φ (∏ i : Fin g, b i ^ n i) = a.φ 1 := by rw [a.φ_prod, a.φ_one]; ext k; simpa [a.φ_zpow, ΦZ, Matrix.vecMul, dotProduct] using congrFun hn k
  have hlog : ∑ i : Fin g, (n i : ℝ) • logNorm (b i : Fin g → Kˣ) = 0 := by simpa [logNorm_prod, logNorm_zpow] using congrArg (logNorm (K := K)) (congrArg Subtype.val (ha.2.1 hφ0))
  ext i; exact Int.cast_injective (α := ℝ) (by simpa using Fintype.linearIndependent_iff.mp ha.2.2.choose_spec.choose_spec.2.1 _ hlog i)

private lemma valBilinExt_sum_left' {ι : Type*} (s : Finset ι) (c : ι → ℝ) (v : ι → Fin g → ℝ) (w : Fin g → ℝ) :
    a.valBilinExt ha (∑ j ∈ s, c j • v j) w = ∑ j ∈ s, c j * a.valBilinExt ha (v j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih => rw [Finset.sum_insert hjt, Finset.sum_insert hjt, a.valBilinExt_add_left, a.valBilinExt_smul_left, ih]

private lemma sum_mul_logNorm_eq_valBilinExt' {x_s : Fin g → Kˣ} {χ_s : Fin g → ℤ}
    (hcompat : ∀ y : Y, evalChar χ_s y.1 = evalChar (a.φ y) x_s) (v : Fin g → ℝ) :
    ∑ i : Fin g, v i * logNorm x_s i = a.valBilinExt ha v (fun i ↦ (χ_s i : ℝ)) := by
  let b := a.ampleBasis ha; let u := v ᵥ* (a.amplePhiMatrix ha)⁻¹
  have hv : v = ∑ j : Fin g, u j • fun i ↦ (a.φ (b j) i : ℝ) := by
    have hmul : v = u ᵥ* a.amplePhiMatrix ha := by dsimp [u]; rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (amplePhiMatrix_det_ne_zero'' ha).isUnit, Matrix.vecMul_one]
    ext i; rw [congrFun hmul i]; simp [EntireAutomorphyFactor.amplePhiMatrix, Matrix.vecMul, dotProduct]; rfl
  have hb : ∀ j : Fin g, ∑ i : Fin g, (a.φ (b j) i : ℝ) * logNorm x_s i = a.valBilinExt ha (fun i ↦ (a.φ (b j) i : ℝ)) (fun i ↦ (χ_s i : ℝ)) := fun j ↦ by
    have hlog := congrArg (fun z : Kˣ ↦ -Real.log ‖(z : K)‖) (hcompat (b j))
    rw [neg_log_norm_evalChar, neg_log_norm_evalChar] at hlog; rw [← hlog, a.valBilinExt_symm, a.valBilinExt_dot_logNorm]
  conv_lhs => rw [hv]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, hb, ← valBilinExt_sum_left', ← hv]

include ha in
theorem exists_coset_and_val_of_lagrangian_invariant
    (hsym : ∀ y : Y, a.d y = a.d y⁻¹ * evalChar χ₀ y.1)
    (hpol_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ a.polRange)))
    {T : Type*} [AddCommGroup T] (Lg : AddSubgroup T)
    (x_l : Lg → Fin g → Kˣ) (χ_l : Lg → Fin g → ℤ) (c_l : Lg → Kˣ)
    (hcompat_l : ∀ l : Lg, ∀ y : Y, evalChar (χ_l l) y.1 = evalChar (a.φ y) (x_l l))
    (hnorm_l : ∀ l : Lg, ‖(c_l l : K)‖ = Real.exp (-((1 / 2 : ℝ) * (∑ i, (χ₀ i : ℝ) * logNorm (x_l l) i) +
      (1 / 2 : ℝ) * (∑ i, (χ_l l i : ℝ) * logNorm (x_l l) i))))
    {θ₀ : EntireLaurent K g} (hθ₀_mem : θ₀ ∈ ThetaSpace a) (hθ₀_ne : θ₀ ≠ 0)
    (hθ₀_U : ∀ l : Lg, thetaTranslate (x_l l) (χ_l l) (c_l l) θ₀ = θ₀)
    (hθ₀_inv : ∃ ε : Kˣ, invertLaurent χ₀ θ₀ = (ε : K) • θ₀)
    (h_orth : ∀ χ : Fin g → ℤ, (∀ (l : Lg) (y : Y), χ_l l = a.φ y → evalChar χ (x_l l) = evalChar χ y.1) →
      χ ∈ (AddSubgroup.closure (Set.range fun l : Lg ↦ χ_l l)) ⊔ a.polRange) :
    let L₀ := (AddSubgroup.closure (Set.range fun l : Lg ↦ χ_l l)) ⊔ a.polRange
    a.polRange ≤ L₀ ∧ Odd (Nat.card ((Fin g → ℤ) ⧸ L₀)) ∧
      ∃ (χ_star : Fin g → ℤ) (C₀ : ℝ), 2 • χ_star + χ₀ ∈ L₀ ∧
        (∀ m : Fin g → ℤ, m - χ_star ∉ L₀ → θ₀.coeff m = 0) ∧
        (∀ m : Fin g → ℤ, m - χ_star ∈ L₀ →
          ‖θ₀.coeff m‖ = Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ))))) := by
  intro L₀
  have hpol_le : a.polRange ≤ L₀ := le_sup_right
  have hL₀_odd : Odd (Nat.card ((Fin g → ℤ) ⧸ L₀)) := Odd.of_dvd_nat hpol_odd (AddSubgroup.index_dvd_of_le hpol_le)
  obtain ⟨χ_star, hχ_star_ne⟩ : ∃ χ_star : Fin g → ℤ, θ₀.coeff χ_star ≠ 0 := by
    by_contra! h; exact hθ₀_ne (EntireLaurent.ext h)
  let C₀ : ℝ := -Real.log ‖θ₀.coeff χ_star‖ - (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (χ_star i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ))
  have hsupp : ∀ m : Fin g → ℤ, m - χ_star ∉ L₀ → θ₀.coeff m = 0 := fun m hm ↦ by
    by_contra hm_ne
    refine hm (h_orth (m - χ_star) fun l y hly ↦ ?_)
    have heq_m := congrArg (fun p : EntireLaurent K g ↦ p.coeff (m + χ_l l)) (hθ₀_U l)
    have heq_s := congrArg (fun p : EntireLaurent K g ↦ p.coeff (χ_star + χ_l l)) (hθ₀_U l)
    rw [thetaTranslate_coeff_add, hly, (a.isEquivariant_iff_coeff θ₀).mp hθ₀_mem y m] at heq_m
    rw [thetaTranslate_coeff_add, hly, (a.isEquivariant_iff_coeff θ₀).mp hθ₀_mem y χ_star] at heq_s
    have h1 := mul_right_cancel₀ hm_ne heq_m
    have h2 := mul_right_cancel₀ hχ_star_ne heq_s
    apply Units.ext
    have hc0 : (c_l l : K) ≠ 0 := (c_l l).ne_zero
    have hd0 : (a.d y : K) ≠ 0 := (a.d y).ne_zero
    simp only [sub_eq_add_neg, evalChar_add, evalChar_neg, Units.val_mul, Units.val_inv_eq_inv_val]
    calc ((evalChar m (x_l l)).val) * ((evalChar χ_star (x_l l)).val)⁻¹
        = ((c_l l : K) * (evalChar m (x_l l)).val) * ((c_l l : K) * (evalChar χ_star (x_l l)).val)⁻¹ := by field_simp
      _ = ((a.d y : K) * (evalChar m y.1).val) * ((a.d y : K) * (evalChar χ_star y.1).val)⁻¹ := by rw [h1, h2]
      _ = ((evalChar m y.1).val) * ((evalChar χ_star y.1).val)⁻¹ := by field_simp
  have htwo := two_smul_add_mem_of_invertLaurent_eq_smul hθ₀_ne hsupp hθ₀_inv
  let R : (Fin g → ℤ) → ℝ := fun m ↦
    Real.exp (-(C₀ + (1 / 2 : ℝ) * a.valQuadExt ha (fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ))))
  let P : (Fin g → ℤ) → Prop := fun m ↦ ‖θ₀.coeff m‖ = R m
  have hP_phi : ∀ (y : Y) (m : Fin g → ℤ), P m ↔ P (m + a.φ y) := by
    have hstep : ∀ (y : Y) (m : Fin g → ℤ), P m → P (m + a.φ y) := fun y m hm ↦ by
      dsimp only [P, R] at hm ⊢
      rw [(a.isEquivariant_iff_coeff θ₀).mp hθ₀_mem y m, norm_mul, norm_mul, hm]
      have hdy : ‖(a.d y : K)‖ = Real.exp (-a.valQuad y) := by
        rw [EntireAutomorphyFactor.valQuad, neg_neg, Real.exp_log (norm_pos_iff.mpr (a.d y).ne_zero)]
      have hev : ‖(evalChar m y.1).val‖ = Real.exp (-(∑ i : Fin g, (m i : ℝ) * logNorm y.1 i)) := by
        rw [← neg_log_norm_evalChar, neg_neg, Real.exp_log (norm_pos_iff.mpr (evalChar m y.1).ne_zero)]
      rw [hdy, hev, ← Real.exp_add, ← Real.exp_add]; congr 1
      let u : Fin g → ℝ := fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)
      let w : Fin g → ℝ := fun i ↦ (a.φ y i : ℝ)
      have huw : u + w = fun i ↦ ((m + a.φ y) i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) := by ext i; simp [u, w]; ring
      have hq : a.valQuad y = (1 / 2 : ℝ) * a.valBilinExt ha (fun i ↦ (χ₀ i : ℝ)) w + (1 / 2 : ℝ) * a.valQuadExt ha w := by
        rw [a.valQuad_eq_valLin_add_half_valBilin, show a.valLin y = (1 / 2 : ℝ) * ∑ i, (χ₀ i : ℝ) * logNorm y.1 i by linarith [a.two_mul_valLin_eq χ₀ hsym y],
          ← a.valBilinExt_dot_logNorm ha _ y, ← a.valQuadExt_φ ha y]
      have hm_dot : ∑ i, (m i : ℝ) * logNorm y.1 i = a.valBilinExt ha (fun i ↦ (m i : ℝ)) w := (a.valBilinExt_dot_logNorm ha _ y).symm
      have hbil : a.valBilinExt ha u w = a.valBilinExt ha (fun i ↦ (m i : ℝ)) w + (1 / 2 : ℝ) * a.valBilinExt ha (fun i ↦ (χ₀ i : ℝ)) w := by
        rw [show u = (fun i ↦ (m i : ℝ)) + (1 / 2 : ℝ) • (fun i ↦ (χ₀ i : ℝ)) by ext i; simp [u], a.valBilinExt_add_left, a.valBilinExt_smul_left]
      rw [← huw, ← a.half_valQuadExt_add ha u w, hq, hm_dot, hbil]; ring
    exact fun y m ↦ ⟨hstep y m, fun h ↦ by simpa [a.φ_inv] using hstep y⁻¹ (m + a.φ y) h⟩
  have hP_shift : ∀ (l : Lg) (m : Fin g → ℤ), P m ↔ P (m + χ_l l) := fun l m ↦ by
    let u : Fin g → ℝ := fun i ↦ (m i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ)
    let w : Fin g → ℝ := fun i ↦ (χ_l l i : ℝ)
    let E : ℝ := Real.exp (-((1 / 2 : ℝ) * a.valBilinExt ha (fun i ↦ (χ₀ i : ℝ)) w + (1 / 2 : ℝ) * a.valQuadExt ha w +
      a.valBilinExt ha (fun i ↦ (m i : ℝ)) w))
    have huw : u + w = fun i ↦ ((m + χ_l l) i : ℝ) + (1 / 2 : ℝ) * (χ₀ i : ℝ) := by ext i; simp [u, w]; ring
    have hbil : a.valBilinExt ha u w = a.valBilinExt ha (fun i ↦ (m i : ℝ)) w + (1 / 2 : ℝ) * a.valBilinExt ha (fun i ↦ (χ₀ i : ℝ)) w := by
      rw [show u = (fun i ↦ (m i : ℝ)) + (1 / 2 : ℝ) • (fun i ↦ (χ₀ i : ℝ)) by ext i; simp [u], a.valBilinExt_add_left, a.valBilinExt_smul_left]
    have hR : R (m + χ_l l) = E * R m := by
      dsimp only [R, E]; rw [← huw, ← a.half_valQuadExt_add ha u w, hbil, ← Real.exp_add]; congr 1; ring
    have hC : ‖θ₀.coeff (m + χ_l l)‖ = E * ‖θ₀.coeff m‖ := by
      have heq := congrArg (fun p : EntireLaurent K g ↦ p.coeff (m + χ_l l)) (hθ₀_U l)
      rw [thetaTranslate_coeff_add] at heq
      rw [← heq, norm_mul, norm_mul, hnorm_l l]
      have hev : ‖(evalChar m (x_l l)).val‖ = Real.exp (-(∑ i : Fin g, (m i : ℝ) * logNorm (x_l l) i)) := by
        rw [← neg_log_norm_evalChar, neg_neg, Real.exp_log (norm_pos_iff.mpr (evalChar m (x_l l)).ne_zero)]
      rw [hev, ← Real.exp_add]; congr 1; dsimp only [E]; congr 1
      rw [sum_mul_logNorm_eq_valBilinExt' ha (hcompat_l l), sum_mul_logNorm_eq_valBilinExt' ha (hcompat_l l),
        sum_mul_logNorm_eq_valBilinExt' ha (hcompat_l l), show a.valQuadExt ha w = a.valBilinExt ha w w from rfl]; ring
    dsimp only [P]; rw [hC, hR]; exact (mul_right_inj' (Real.exp_pos _).ne').symm
  have hQ_clos : ∀ k ∈ AddSubgroup.closure (Set.range fun l : Lg ↦ χ_l l), ∀ m : Fin g → ℤ, P m ↔ P (m + k) := by
    intro k hk
    induction hk using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hP_shift l
    | zero => intro m; simp
    | add x y _ _ hx hy => intro m; exact (hx m).trans (by rw [← add_assoc]; exact hy (m + x))
    | neg x _ hx => intro m; have h := (hx (m + -x)).symm; rwa [neg_add_cancel_right] at h
  have hP0 : P χ_star := by
    dsimp only [P, R, C₀]
    rw [show -( -Real.log ‖θ₀.coeff χ_star‖ - (1 / 2 : ℝ) * a.valQuadExt ha _ + (1 / 2 : ℝ) * a.valQuadExt ha _) =
      Real.log ‖θ₀.coeff χ_star‖ by ring, Real.exp_log (norm_pos_iff.mpr hχ_star_ne)]
  refine ⟨hpol_le, hL₀_odd, χ_star, C₀, htwo, hsupp, fun m hm ↦ ?_⟩
  obtain ⟨k₁, hk₁, k₂, hk₂, hsum⟩ := AddSubgroup.mem_sup.mp hm
  obtain ⟨y, rfl⟩ := a.mem_polRange.mp hk₂
  rw [show m = χ_star + k₁ + a.φ y by rw [eq_add_of_sub_eq hsum.symm]; abel]
  exact (hP_phi y (χ_star + k₁)).mp ((hQ_clos k₁ hk₁ χ_star).mp hP0)

end LagrangianMatching

section TorsionSubgroupProper
theorem sup_ne_top_of_torsion_le {T : Type*} [AddCommGroup T] [Fintype T]
    (Lg H_tor : AddSubgroup T) {d r : ℕ} (hLg : Nat.card Lg = d) (hH : Nat.card H_tor = d)
    (hT : Nat.card T = d * d) (hr1 : 1 < r) (hrd : r ∣ d) (htor : ∀ t : T, r • t = 0 → t ∈ Lg) :
    Lg ⊔ H_tor ≠ ⊤ := by
  let _ : Fintype ↥H_tor := Fintype.ofFinite _
  let q := r.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime hr1.ne'
  have hq_dvd_r : q ∣ r := Nat.minFac_dvd r
  have hq_dvd_H : q ∣ Fintype.card H_tor := by
    rw [← Nat.card_eq_fintype_card, hH]; exact hq_dvd_r.trans hrd
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨h, hh_ord⟩ := exists_prime_addOrderOf_dvd_card q (G := ↥H_tor) hq_dvd_H
  have hh_q : q • (h : T) = 0 := by
    have := addOrderOf_nsmul_eq_zero h
    rw [hh_ord] at this
    exact congrArg Subtype.val this
  have hh_r : r • (h : T) = 0 := by
    obtain ⟨k, hk⟩ := hq_dvd_r; rw [hk, mul_nsmul, hh_q, nsmul_zero]
  have hh_inf : (h : T) ∈ Lg ⊓ H_tor := ⟨htor h.1 hh_r, h.2⟩
  have hh_ne0 : (h : T) ≠ 0 := fun h0 ↦ hq_prime.ne_one <| by
    have : h = 0 := Subtype.ext h0
    exact (by simpa [this] using hh_ord : 1 = q).symm
  let _ : Fintype ↥(Lg ⊓ H_tor) := Fintype.ofFinite _
  have hinf_gt1 : 1 < Nat.card ↥(Lg ⊓ H_tor) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff.mpr ⟨0, ⟨h.1, hh_inf⟩, fun h0 ↦ hh_ne0 (congrArg Subtype.val h0).symm⟩
  have hcard_prod : Nat.card ↥(Lg ⊔ H_tor) * Nat.card ↥(Lg ⊓ H_tor) = d * d := by
    have h1 : Lg.relIndex (Lg ⊔ H_tor) * Nat.card ↥(Lg ⊓ (Lg ⊔ H_tor)) = Nat.card ↥(Lg ⊔ H_tor) :=
      AddSubgroup.relIndex_mul_card Lg (Lg ⊔ H_tor)
    rw [inf_of_le_left le_sup_left, AddSubgroup.relIndex_sup_left] at h1
    calc Nat.card ↥(Lg ⊔ H_tor) * Nat.card ↥(Lg ⊓ H_tor)
        = (Lg.relIndex H_tor * Nat.card Lg) * Nat.card ↥(Lg ⊓ H_tor) := by rw [← h1]
      _ = (Lg.relIndex H_tor * Nat.card ↥(Lg ⊓ H_tor)) * Nat.card Lg := by ring
      _ = Nat.card H_tor * Nat.card Lg := by rw [AddSubgroup.relIndex_mul_card Lg H_tor]
      _ = d * d := by rw [hH, hLg]
  intro htop
  rw [htop, AddSubgroup.card_top, hT] at hcard_prod
  have hd_pos : 0 < d := hH ▸ Nat.card_pos
  have h1 : Nat.card ↥(Lg ⊓ H_tor) = 1 := mul_left_cancel₀ (mul_pos hd_pos hd_pos).ne' (by simpa using hcard_prod)
  omega

end TorsionSubgroupProper

end Lib.AlgebraicGeometry.Degeneration
