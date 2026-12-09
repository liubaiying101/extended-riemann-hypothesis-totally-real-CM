module

public import Lib.AlgebraicGeometry.Degeneration.FormalGroupLogBase
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.ImplicitFunction
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.AnalyticSubst
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius

/-!
# Analytic Convergence of Formal Group Logarithm and Exponential

Proves `CommFormalGroupLaw.exists_isRestricted_formalLog_and_formalExp`: over a complete
ultrametric normed field `K` of characteristic `0`, `formalLog`, `formalExp`, and `F.toFun`
converge on a positive polydisc `B(0, ε)` and induce mutually inverse bijections intertwining `F`
with addition `+` on every complete ultrametric `K`-algebra (and field extension `L / K`).
-/

@[expose] public section

namespace Lib.AlgebraicGeometry.Degeneration

open MvPowerSeries TauCeti.MvPowerSeries

namespace CommFormalGroupLaw

section Analytic

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
  {g : ℕ} (F : CommFormalGroupLaw K g)

private theorem prod_pow_const {σ : Type*} [Fintype σ] (r : ℝ) (α : σ →₀ ℕ) :
    α.prod (fun _ n ↦ r ^ n) = r ^ α.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]; rfl

private instance instFactConst {σ : Type*} {ε : ℝ} [h : Fact (0 < ε)] (i : σ) :
    Fact (0 < (fun _ : σ ↦ ε) i) := h

omit [IsUltrametricDist K] [CompleteSpace K] [CharZero K] in
private theorem isRestricted_of_norm_coeff_le_pow {f : MvPowerSeries (Fin g) K} {s ε : ℝ}
    (hs : 0 ≤ s) (hε : 0 ≤ ε) (hsε : s * ε < 1) (hf : ∀ α, ‖coeff α f‖ ≤ s ^ α.degree) :
    IsRestricted (fun _ ↦ ε) f := by
  rw [IsRestricted, Metric.tendsto_nhds]; intro δ hδ; obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ hsε
  let S : Finset (Fin g →₀ ℕ) :=
    Finset.univ.image fun v : Fin g → Fin N ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ (v i : ℕ))
  refine Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun α hα ↦ ?_)
  simp only [Set.mem_ofPred_eq, not_lt, dist_zero_right] at hα
  by_contra hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem; push Not at hmem
  have hdeg : N ≤ α.degree := by
    obtain ⟨i, hi⟩ : ∃ i, N ≤ α i := by
      by_contra hlt; push Not at hlt
      exact hmem (fun i ↦ ⟨α i, hlt i⟩) (Finset.mem_univ _) (Finsupp.ext fun i ↦ by simp)
    exact hi.trans ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm)
  have hle : ‖‖coeff α f‖ * α.prod (fun _ n ↦ ε ^ n)‖ ≤ (s * ε) ^ N := by
    rw [prod_pow_const, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hε _))]
    exact ((mul_le_mul_of_nonneg_right (hf α) (pow_nonneg hε _)).trans_eq (mul_pow _ _ _).symm).trans
      (pow_le_pow_of_le_one (mul_nonneg hs hε) hsε.le hdeg)
  exact absurd (hα.trans_lt (hle.trans_lt hN)) (lt_irrefl _)

omit [CompleteSpace K] [CharZero K] in
private theorem norm_coeff_det_le {s : ℝ} (hs : 0 ≤ s)
    (A : Matrix (Fin g) (Fin g) (MvPowerSeries (Fin g) K))
    (hA : ∀ i j β, ‖coeff β (A i j)‖ ≤ β.prod (fun _ n ↦ s ^ n)) (β : Fin g →₀ ℕ) :
    ‖coeff β A.det‖ ≤ β.prod (fun _ n ↦ s ^ n) := by
  rw [Matrix.det_apply, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨Equiv.refl _, Finset.mem_univ _⟩ fun σ _ ↦ ?_
  have hsig : ‖coeff β (Equiv.Perm.sign σ • ∏ i, A (σ i) i)‖ = ‖coeff β (∏ i, A (σ i) i)‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [Units.smul_def, h]
  exact hsig.le.trans (norm_coeff_prod_le_prod_pow (fun _ ↦ hs) Finset.univ (fun j _ ↦ hA (σ j) j) β)

/-- On a positive polydisc around `0`, `formalLog`, `formalExp`, and `F.toFun` are restricted
with Gauss norm `≤ ε`, and induce mutually inverse bijections intertwining `F` with `+`. -/
theorem exists_isRestricted_formalLog_and_formalExp
    (hF : ∃ r₀ > 0, ∀ i, IsRestricted (fun _ ↦ r₀) (F.toFun i)) :
    ∃ (ε : ℝ) (_hε : 0 < ε) (hlog : ∀ i, IsRestricted (fun _ ↦ ε) (F.formalLog i))
      (hexp : ∀ i, IsRestricted (fun _ ↦ ε) (F.formalExp i)) (hFε : ∀ i, IsRestricted (fun _ ↦ ε) (F.toFun i)),
      (∀ [Fact (0 < ε)],
        ∃ (hlog_norm : ∀ i, ‖(⟨F.formalLog i, hlog i⟩ : IsRestricted.subring (fun _ : Fin g ↦ ε))‖ ≤ ε)
          (hexp_norm : ∀ i, ‖(⟨F.formalExp i, hexp i⟩ : IsRestricted.subring (fun _ : Fin g ↦ ε))‖ ≤ ε)
          (hF_norm : ∀ i, ‖(⟨F.toFun i, hFε i⟩ : IsRestricted.subring (fun _ : Fin g ⊕ Fin g ↦ ε))‖ ≤ ε),
        ∀ {A : Type*} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra K A],
          let φ := algebraMap K A
          have hφ : ∀ r, ‖φ r‖ ≤ ‖r‖ := fun r ↦ by
            rw [Algebra.algebraMap_eq_smul_one]; exact (norm_smul_le r (1 : A)).trans_eq (by simp)
          let B := {x : Fin g → A // ∀ i, ‖x i‖ ≤ ε}
          let evalLog : B → B := fun x ↦ ⟨fun i ↦ restrictedEval₂ φ x.1 hφ x.2 ⟨F.formalLog i, hlog i⟩,
            fun i ↦ (norm_restrictedEval₂_le φ x.1 hφ x.2 _).trans (hlog_norm i)⟩
          let evalExp : B → B := fun x ↦ ⟨fun i ↦ restrictedEval₂ φ x.1 hφ x.2 ⟨F.formalExp i, hexp i⟩,
            fun i ↦ (norm_restrictedEval₂_le φ x.1 hφ x.2 _).trans (hexp_norm i)⟩
          let evalF : B → B → B := fun x y ↦
            ⟨fun i ↦ restrictedEval₂ φ (fun k ↦ Sum.elim x.1 y.1 (finSumFinEquiv.symm k)) hφ
                (fun k ↦ by rcases finSumFinEquiv.symm k with r | r <;> simp [x.2, y.2])
                (IsRestricted.renameAlgEquiv finSumFinEquiv (fun _ ↦ ε) ⟨F.toFun i, hFε i⟩),
              fun i ↦ (norm_restrictedEval₂_le _ _ _ _ _).trans
                ((IsRestricted.norm_renameAlgEquiv finSumFinEquiv (fun _ ↦ ε) _).trans_le (hF_norm i))⟩
          Function.Bijective evalLog ∧ Function.Bijective evalExp ∧
          (∀ x, evalLog (evalExp x) = x) ∧ (∀ x, evalExp (evalLog x) = x) ∧
          (∀ x y, (evalLog (evalF x y)).1 = evalLog x + evalLog y) ∧
          (∀ x y : B, (evalF (evalExp x) (evalExp y)).1 = (evalExp ⟨x.1 + y.1, fun i ↦
            (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (y.2 i))⟩).1)) := by
  rcases hF with ⟨r₀, hr₀, hFr₀⟩
  have hr₀_fact : Fact (0 < r₀) := ⟨hr₀⟩
  let M : ℝ := 1 + ∑ i : Fin g, ‖(⟨F.toFun i, hFr₀ i⟩ : IsRestricted.subring (fun _ : Fin g ⊕ Fin g ↦ r₀))‖
  have hM₁ : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hF_coeff (i : Fin g) (α : Fin g ⊕ Fin g →₀ ℕ) : ‖coeff α (F.toFun i)‖ ≤ M * (r₀⁻¹) ^ α.degree := by
    have hi : ‖(⟨F.toFun i, hFr₀ i⟩ : IsRestricted.subring (fun _ : Fin g ⊕ Fin g ↦ r₀))‖ ≤ M :=
      (Finset.single_le_sum (fun j _ ↦ norm_nonneg (⟨F.toFun j, hFr₀ j⟩ : IsRestricted.subring (fun _ : Fin g ⊕ Fin g ↦ r₀)))
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    calc ‖coeff α (F.toFun i)‖ = (‖coeff α (F.toFun i)‖ * α.prod (fun _ n ↦ r₀ ^ n)) * (r₀⁻¹) ^ α.degree := by
          rw [prod_pow_const, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr₀.ne', one_pow, mul_one]
      _ ≤ M * (r₀⁻¹) ^ α.degree := mul_le_mul_of_nonneg_right ((norm_coeff_mul_prod_le ⟨F.toFun i, hFr₀ i⟩ α).trans hi) (by positivity)
  let s₀ : ℝ := max 1 (M * r₀⁻¹) * max 1 r₀⁻¹
  have hs₀ : 1 ≤ s₀ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hJ_coeff (i j : Fin g) (β : Fin g →₀ ℕ) : ‖coeff β (F.jacobian i j)‖ ≤ β.prod (fun _ n ↦ s₀ ^ n) := by
    rw [prod_pow_const]; by_cases hβ : β = 0
    · subst hβ; rw [coeff_zero_eq_constantCoeff_apply, F.constantCoeff_jacobian]; split_ifs <;> simp
    · obtain ⟨m, hm⟩ := Finsupp.ne_iff.mp hβ
      have hdeg1 : 1 ≤ β.degree := (Nat.pos_of_ne_zero hm).trans_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)).trans_eq (Finsupp.sum_fintype β (fun _ n ↦ n) (fun _ ↦ rfl)).symm)
      have hcJ : coeff β (F.jacobian i j) = coeff (Finsupp.mapDomain Sum.inl β + Finsupp.single (Sum.inr j) 1) (F.toFun i) := by
        rw [jacobian, coeff_subst_X0, coeff_pderiv, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, hx⟩; cases hx)]; simp
      have hdeg_add : (Finsupp.mapDomain Sum.inl β + Finsupp.single (Sum.inr j) 1).degree = β.degree + 1 := by
        change (Finsupp.mapDomain Sum.inl β + Finsupp.single (Sum.inr j) 1).sum (fun _ n ↦ n) = β.sum (fun _ n ↦ n) + 1
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      calc ‖coeff β (F.jacobian i j)‖ ≤ M * (r₀⁻¹) ^ (β.degree + 1) := hcJ ▸ hdeg_add ▸ hF_coeff i _
        _ = (M * r₀⁻¹) * (r₀⁻¹) ^ β.degree := by rw [pow_succ', mul_assoc]
        _ ≤ (max 1 (M * r₀⁻¹)) ^ β.degree * (max 1 r₀⁻¹) ^ β.degree := mul_le_mul
            ((le_max_right 1 _).trans (le_self_pow₀ (le_max_left _ _) (by omega))) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (by positivity) (by positivity)
        _ = s₀ ^ β.degree := (mul_pow _ _ _).symm
  have hdet_coeff := norm_coeff_det_le (zero_le_one.trans hs₀) F.jacobian hJ_coeff
  have hadj_coeff (i j : Fin g) (β : Fin g →₀ ℕ) : ‖coeff β (F.jacobian.adjugate i j)‖ ≤ β.prod (fun _ n ↦ s₀ ^ n) := by
    rw [Matrix.adjugate_apply]; refine norm_coeff_det_le (zero_le_one.trans hs₀) _ (fun a b γ ↦ ?_) β
    rw [Matrix.updateRow_apply]; split_ifs with ha
    · rw [Pi.single_apply]; split_ifs
      · by_cases hγ : γ = 0 <;> [simp [hγ]; simp [coeff_one, hγ, Finset.prod_nonneg fun _ _ ↦ pow_nonneg (zero_le_one.trans hs₀) _]]
      · simp [Finset.prod_nonneg fun _ _ ↦ pow_nonneg (zero_le_one.trans hs₀) _]
    · exact hJ_coeff a b γ
  have hdet1 : constantCoeff F.jacobian.det = 1 := by
    have hm : (constantCoeff : MvPowerSeries (Fin g) K →+* K).mapMatrix F.jacobian = 1 := Matrix.ext fun i j ↦ by simp [F.constantCoeff_jacobian, Matrix.one_apply]
    rw [← Matrix.det_one (n := Fin g) (R := K), ← hm, RingHom.map_det]
  have hinv_det_eq : Ring.inverse F.jacobian.det = F.jacobian.det.invOfUnit 1 := by
    calc Ring.inverse F.jacobian.det = Ring.inverse F.jacobian.det * (F.jacobian.det * F.jacobian.det.invOfUnit 1) := by rw [MvPowerSeries.mul_invOfUnit _ _ hdet1, mul_one]
      _ = (Ring.inverse F.jacobian.det * F.jacobian.det) * F.jacobian.det.invOfUnit 1 := (mul_assoc _ _ _).symm
      _ = F.jacobian.det.invOfUnit 1 := by rw [Ring.inverse_mul_cancel _ F.isUnit_det_jacobian, one_mul]
  have hinv_det_coeff (β : Fin g →₀ ℕ) : ‖coeff β (Ring.inverse F.jacobian.det)‖ ≤ β.prod (fun _ n ↦ s₀ ^ n) := by
    rw [hinv_det_eq]; exact norm_coeff_invOfUnit_le_prod_pow (fun _ ↦ zero_le_one.trans hs₀) (by simp) (fun t _ ↦ hdet_coeff t) β
  have hΩ_coeff (i j : Fin g) (β : Fin g →₀ ℕ) : ‖coeff β (F.invariantForm i j)‖ ≤ β.prod (fun _ n ↦ s₀ ^ n) := by
    rw [invariantForm, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]; exact norm_coeff_mul_le_prod_pow hinv_det_coeff (hadj_coeff i j) β
  obtain ⟨c, hc₀, hc₁, hcnat⟩ := exists_pos_pow_le_norm_natCast (K := K)
  let s₁ := s₀ * c⁻¹
  have hs₁ : 1 ≤ s₁ := one_le_mul_of_one_le_of_one_le hs₀ ((one_le_inv₀ hc₀).mpr hc₁)
  have hlog_coeff (i : Fin g) (α : Fin g →₀ ℕ) : ‖coeff α (F.formalLog i)‖ ≤ s₁ ^ α.degree := by
    by_cases hα : α = 0
    · subst hα; simp [formalLog_constantCoeff]
    · obtain ⟨m, _⟩ := Finsupp.ne_iff.mp hα
      have hdeg : 0 < α.degree := (Nat.pos_of_ne_zero ‹_›).trans_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)).trans_eq (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm)
      have hX (j : Fin g) (β : Fin g →₀ ℕ) : ‖coeff β (X j : MvPowerSeries (Fin g) K)‖ ≤ β.prod (fun _ n ↦ s₀ ^ n) := by
        rw [prod_pow_const, coeff_X]; split_ifs with hβ
        · subst hβ; simp [hs₀]
        · simp [pow_nonneg (zero_le_one.trans hs₀)]
      have hsum_le : ‖coeff α (∑ j, F.invariantForm i j * X j)‖ ≤ s₀ ^ α.degree := by
        rw [map_sum]; refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty ⟨m, Finset.mem_univ m⟩ fun j _ ↦ ?_).trans_eq (prod_pow_const _ _)
        exact norm_coeff_mul_le_prod_pow (hΩ_coeff i j) (hX j) α
      have hnat_inv : ‖((α.degree : K)⁻¹)‖ ≤ (c⁻¹) ^ α.degree := by
        rw [norm_inv, inv_pow]; exact inv_anti₀ (pow_pos hc₀ _) (hcnat α.degree hdeg)
      change ‖if α = 0 then 0 else ((α.degree : K)⁻¹) * coeff α (∑ j, F.invariantForm i j * X j)‖ ≤ s₁ ^ α.degree
      simp only [hα, ↓reduceIte]
      calc ‖((α.degree : K)⁻¹) * coeff α (∑ j, F.invariantForm i j * X j)‖
          ≤ ‖((α.degree : K)⁻¹)‖ * ‖coeff α (∑ j, F.invariantForm i j * X j)‖ := norm_mul_le _ _
        _ ≤ (c⁻¹) ^ α.degree * s₀ ^ α.degree := mul_le_mul hnat_inv hsum_le (norm_nonneg _) (by positivity)
        _ = s₁ ^ α.degree := by rw [← mul_pow, mul_comm c⁻¹ s₀]
  let ε : ℝ := min ((2 * s₁ ^ 2)⁻¹) (min (r₀ / 2) (r₀ ^ 2 / (2 * M)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs₁ε : s₁ * ε ≤ 1 / 2 := calc
    s₁ * ε ≤ s₁ * (2 * s₁ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    _ = (2 * s₁)⁻¹ := by field_simp
    _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by linarith)
    _ = 1 / 2 := (one_div (2 : ℝ)).symm
  have hlog (i : Fin g) : IsRestricted (fun _ ↦ ε) (F.formalLog i) :=
    isRestricted_of_norm_coeff_le_pow (by positivity) hε.le (hs₁ε.trans_lt (by norm_num)) (hlog_coeff i)
  have hΔ (i : Fin g) : IsRestricted (fun _ ↦ ε) (F.formalLog i - X i) := (hlog i).sub (isRestricted_X _ i)
  have hε_fact : Fact (0 < ε) := ⟨hε⟩
  have hΔ_norm (i : Fin g) : ‖(⟨F.formalLog i - X i, hΔ i⟩ : IsRestricted.subring (fun _ : Fin g ↦ ε))‖ ≤ ε / 2 := by
    rw [norm_le_iff]; intro α; rw [prod_pow_const]
    by_cases hdeg : α.degree < 2
    · have hc0 : coeff α (F.formalLog i - X i) = 0 := coeff_eq_zero_of_lt_weightedOrder 1 <| by
        change (Finsupp.weight (fun _ ↦ (1 : ℕ)) α : ℕ∞) < _
        rw [← Finsupp.degree_eq_weight_one]; exact (Nat.cast_lt.mpr hdeg).trans_le (F.two_le_order_formalLog_sub_X i)
      rw [hc0]; simp; exact div_nonneg hε.le (by norm_num)
    · push Not at hdeg
      have hcX : coeff α (X i : MvPowerSeries (Fin g) K) = 0 := by
        simp [coeff_X, show α ≠ Finsupp.single i 1 from fun hα ↦ by simp [hα] at hdeg]
      have hsε2 : s₁ ^ 2 * ε ≤ 1 / 2 := calc
        s₁ ^ 2 * ε ≤ s₁ ^ 2 * (2 * s₁ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = 1 / 2 := by field_simp
      rw [map_sub, hcX, sub_zero]
      calc ‖coeff α (F.formalLog i)‖ * ε ^ α.degree ≤ s₁ ^ α.degree * ε ^ α.degree := mul_le_mul_of_nonneg_right (hlog_coeff i α) (pow_nonneg hε.le _)
        _ = (s₁ * ε) ^ α.degree := (mul_pow _ _ _).symm
        _ ≤ (s₁ * ε) ^ 2 := pow_le_pow_of_le_one (mul_nonneg (by positivity) hε.le) (hs₁ε.trans (by norm_num)) hdeg
        _ = (s₁ ^ 2 * ε) * ε := by ring
        _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right hsε2 hε.le
        _ = ε / 2 := by ring
  have hlog_norm (i : Fin g) : ‖(⟨F.formalLog i, hlog i⟩ : IsRestricted.subring (fun _ : Fin g ↦ ε))‖ ≤ ε := by
    have heq : (⟨F.formalLog i, hlog i⟩ : IsRestricted.subring (fun _ : Fin g ↦ ε)) =
        ⟨X i, isRestricted_X _ i⟩ + ⟨F.formalLog i - X i, hΔ i⟩ := Subtype.ext (by simp)
    rw [heq]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_X i).le ((hΔ_norm i).trans (half_le_self hε.le)))
  have hFε (i : Fin g) : IsRestricted (fun _ ↦ ε) (F.toFun i) :=
    isRestricted_of_le (hFr₀ i) (fun _ ↦ hε.le) (fun _ ↦ (min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hr₀.le)))
  have hF_order (i : Fin g) : 2 ≤ (F.toFun i - X (Sum.inl i) - X (Sum.inr i)).order := by
    rw [show (2 : ℕ∞) = 1 + 1 from rfl, succ_le_order_iff]
    refine ⟨by simp [F.constantCoeff_toFun], fun s ↦ one_le_order_iff_constCoeff_eq_zero.mpr ?_⟩
    rcases s with k | k
    · simp only [map_sub, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add,
        F.coeff_single_inl, coeff_X, Finsupp.single_eq_single_iff]
      by_cases h : i = k <;> simp [h, eq_comm]
    · simp only [map_sub, ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add,
        F.coeff_single_inr, coeff_X, Finsupp.single_eq_single_iff]
      by_cases h : i = k <;> simp [h, eq_comm]
  have hF_norm (i : Fin g) : ‖(⟨F.toFun i, hFε i⟩ : IsRestricted.subring (fun _ : Fin g ⊕ Fin g ↦ ε))‖ ≤ ε := by
    let G : MvPowerSeries (Fin g ⊕ Fin g) K := F.toFun i - X (Sum.inl i) - X (Sum.inr i)
    have hGε : IsRestricted (fun _ ↦ ε) G := ((hFε i).sub (isRestricted_X _ _)).sub (isRestricted_X _ _)
    have hG_norm : ‖(⟨G, hGε⟩ : IsRestricted.subring (fun _ : Fin g ⊕ Fin g ↦ ε))‖ ≤ ε := by
      rw [norm_le_iff]; intro α; rw [prod_pow_const]
      by_cases hdeg : α.degree < 2
      · have hc0 : coeff α G = 0 := coeff_eq_zero_of_lt_weightedOrder 1 <| by
          change (Finsupp.weight (fun _ ↦ (1 : ℕ)) α : ℕ∞) < _
          rw [← Finsupp.degree_eq_weight_one]; exact (Nat.cast_lt.mpr hdeg).trans_le (hF_order i)
        rw [hc0]; simp; positivity
      · push Not at hdeg
        have hcX (s : Fin g ⊕ Fin g) : coeff α (X s : MvPowerSeries (Fin g ⊕ Fin g) K) = 0 := by
          simp [coeff_X, show α ≠ Finsupp.single s 1 from fun hα ↦ by simp [hα] at hdeg]
        have hGα : coeff α G = coeff α (F.toFun i) := by simp [G, hcX]
        have hr₀ε : r₀⁻¹ * ε ≤ 1 := by
          have : ε ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          rw [inv_mul_eq_div, div_le_one hr₀]; linarith
        have hMε : M * r₀⁻¹ ^ 2 * ε ≤ 1 / 2 := by
          have h1 : ε ≤ r₀ ^ 2 / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
          calc M * r₀⁻¹ ^ 2 * ε ≤ M * r₀⁻¹ ^ 2 * (r₀ ^ 2 / (2 * M)) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 1 / 2 := by field_simp [hr₀.ne', (lt_of_lt_of_le zero_lt_one hM₁).ne']
        rw [hGα]
        calc ‖coeff α (F.toFun i)‖ * ε ^ α.degree ≤ M * (r₀⁻¹) ^ α.degree * ε ^ α.degree :=
              mul_le_mul_of_nonneg_right (hF_coeff i α) (pow_nonneg hε.le _)
          _ = M * (r₀⁻¹ * ε) ^ α.degree := by rw [mul_assoc, ← mul_pow]
          _ ≤ M * (r₀⁻¹ * ε) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hr₀ε hdeg) (by positivity)
          _ = (M * r₀⁻¹ ^ 2 * ε) * ε := by ring
          _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_right hMε hε.le
          _ ≤ ε := by linarith
    have heq : (⟨F.toFun i, hFε i⟩ : IsRestricted.subring (fun _ : Fin g ⊕ Fin g ↦ ε)) =
        ⟨X (Sum.inl i), isRestricted_X _ _⟩ + ⟨X (Sum.inr i), isRestricted_X _ _⟩ + ⟨G, hGε⟩ :=
      Subtype.ext (by simp [G])
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (norm_X (Sum.inl i)).le (norm_X (Sum.inr i)).le)) hG_norm)
  let Rε := IsRestricted.subring (R := K) (fun _ : Fin g ↦ ε)
  let S : Set (Fin g → Rε) := {a | (∀ i, ‖a i‖ ≤ ε) ∧ (∀ i, constantCoeff (a i : MvPowerSeries (Fin g) K) = 0)}
  have hSeq : S = (⋂ i, (fun a : Fin g → Rε ↦ ‖a i‖) ⁻¹' Set.Iic ε) ∩
      (⋂ i, (fun a : Fin g → Rε ↦ coeff 0 (a i : MvPowerSeries (Fin g) K)) ⁻¹' {0}) := by
    ext a; simp [S, coeff_zero_eq_constantCoeff_apply]
  have hS_closed : IsClosed S := by
    rw [hSeq]
    exact (isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_norm.comp (continuous_apply i))).inter
      (isClosed_iInter fun i ↦ isClosed_singleton.preimage ((continuous_coeff_isRestrictedSubring 0).comp (continuous_apply i)))
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have : Nonempty S := ⟨⟨fun i ↦ ⟨X i, isRestricted_X _ i⟩, fun i ↦ (norm_X i).le, fun i ↦ constantCoeff_X i⟩⟩
  let T : S → S := fun a ↦
    ⟨fun i ↦ ⟨X i, isRestricted_X _ i⟩ - restrictedAnalyticSubst a.1 a.2.1 ⟨F.formalLog i - X i, hΔ i⟩,
      ⟨fun i ↦ by
        dsimp only; rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_X i).le ?_)
        rw [norm_neg]; exact (norm_restrictedAnalyticSubst_le _ _ _).trans ((hΔ_norm i).trans (half_le_self hε.le)),
      fun i ↦ by
        have ha : HasSubst (fun j ↦ (a.1 j : MvPowerSeries (Fin g) K)) := hasSubst_of_constantCoeff_zero a.2.2
        change constantCoeff ((⟨X i, isRestricted_X _ i⟩ : Rε).1 - (restrictedAnalyticSubst a.1 a.2.1 ⟨F.formalLog i - X i, hΔ i⟩).1) = 0
        rw [coe_restrictedAnalyticSubst_eq_subst _ _ ha, map_sub, constantCoeff_X,
          constantCoeff_subst_of_constantCoeff_zero ha a.2.2]
        simp [F.formalLog_constantCoeff]⟩⟩
  let half : NNReal := ⟨1 / 2, by norm_num⟩
  have hT : ContractingWith half T := by
    refine ⟨NNReal.coe_lt_coe.mp (by change (1 / 2 : ℝ) < 1; norm_num), LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
    rw [Subtype.dist_eq, dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg half) dist_nonneg)]
    intro i; rw [dist_eq_norm]; dsimp only [T]
    have heq : (⟨X i, isRestricted_X _ i⟩ - restrictedAnalyticSubst a.1 a.2.1 ⟨F.formalLog i - X i, hΔ i⟩) -
        (⟨X i, isRestricted_X _ i⟩ - restrictedAnalyticSubst b.1 b.2.1 ⟨F.formalLog i - X i, hΔ i⟩) =
        restrictedAnalyticSubst b.1 b.2.1 ⟨F.formalLog i - X i, hΔ i⟩ -
        restrictedAnalyticSubst a.1 a.2.1 ⟨F.formalLog i - X i, hΔ i⟩ := by abel
    rw [heq, restrictedAnalyticSubst_apply, restrictedAnalyticSubst_apply]
    have hδ : 0 ≤ dist a b / ε := div_nonneg dist_nonneg hε.le
    have hab : ∀ j, ‖b.1 j - a.1 j‖ ≤ (dist a b / ε) * ε := fun j ↦ by
      rw [div_mul_cancel₀ _ hε.ne', ← dist_eq_norm, dist_comm]; exact (dist_le_pi_dist a.1 b.1 j).trans_eq (Subtype.dist_eq _ _).symm
    calc ‖restrictedEval₂ (algebraMap K _) b.1 _ b.2.1 ⟨F.formalLog i - X i, hΔ i⟩ -
            restrictedEval₂ (algebraMap K _) a.1 _ a.2.1 ⟨F.formalLog i - X i, hΔ i⟩‖
        ≤ (dist a b / ε) * ‖(⟨F.formalLog i - X i, hΔ i⟩ : Rε)‖ :=
          norm_restrictedEval₂_sub_le (algebraMap K _) (fun r ↦ (norm_algebraMap_isRestrictedSubring r).le) b.2.1 a.2.1 hδ hab _
      _ ≤ (dist a b / ε) * (ε / 2) := mul_le_mul_of_nonneg_left (hΔ_norm i) hδ
      _ = (half : ℝ) * dist a b := by change _ = (1 / 2 : ℝ) * dist a b; field_simp [hε.ne']
  let aStar := hT.fixedPoint T
  have haStar_sub : HasSubst (fun j ↦ (aStar.1 j : MvPowerSeries (Fin g) K)) := hasSubst_of_constantCoeff_zero aStar.2.2
  have haStar_eq : (fun j ↦ (aStar.1 j : MvPowerSeries (Fin g) K)) = F.formalExp := by
    have hfix : T aStar = aStar := hT.fixedPoint_isFixedPt
    have h1 (i : Fin g) : (F.formalLog i).subst (fun j ↦ (aStar.1 j : MvPowerSeries (Fin g) K)) = X i := by
      have hi := congrArg (fun x : S ↦ (x.1 i : MvPowerSeries (Fin g) K)) hfix
      change (⟨X i, isRestricted_X _ i⟩ : Rε).1 - (restrictedAnalyticSubst aStar.1 aStar.2.1 ⟨F.formalLog i - X i, hΔ i⟩).1 = _ at hi
      rw [coe_restrictedAnalyticSubst_eq_subst _ _ haStar_sub, subst_sub haStar_sub, subst_X haStar_sub] at hi
      linear_combination -hi
    exact congrArg Subtype.val ((existsUnique_subst_eq_of_two_le_order_sub_X F.formalLog F.two_le_order_formalLog_sub_X X constantCoeff_X).choose_spec.2
      ⟨fun j ↦ (aStar.1 j : MvPowerSeries (Fin g) K), aStar.2.2⟩
      (fun i ↦ by simpa [substAlgHom_apply] using h1 i))
  have hexp (i : Fin g) : IsRestricted (fun _ ↦ ε) (F.formalExp i) := haStar_eq ▸ (aStar.1 i).2
  have hexp_norm (i : Fin g) : ‖(⟨F.formalExp i, hexp i⟩ : Rε)‖ ≤ ε := by
    have h : (⟨F.formalExp i, hexp i⟩ : Rε) = aStar.1 i := Subtype.ext (congrFun haStar_eq.symm i)
    exact h ▸ aStar.2.1 i
  refine ⟨ε, hε, hlog, hexp, hFε, fun {_} ↦ ⟨hlog_norm, hexp_norm, hF_norm, ?_⟩⟩
  intro A _ _ _ _ _ φ hφ B evalLog evalExp evalF
  let logε : Fin g → Rε := fun i ↦ ⟨F.formalLog i, hlog i⟩
  let expε : Fin g → Rε := fun i ↦ ⟨F.formalExp i, hexp i⟩
  have hle_sub (i : Fin g) : restrictedAnalyticSubst expε hexp_norm (logε i) = ⟨X i, isRestricted_X _ i⟩ :=
    Subtype.ext ((coe_restrictedAnalyticSubst_eq_subst _ _ F.hasSubst_formalExp _).trans (F.formalLog_subst_formalExp i))
  have hel_sub (i : Fin g) : restrictedAnalyticSubst logε hlog_norm (expε i) = ⟨X i, isRestricted_X _ i⟩ :=
    Subtype.ext ((coe_restrictedAnalyticSubst_eq_subst _ _ (hasSubst_of_constantCoeff_zero F.formalLog_constantCoeff) _).trans
      (F.formalExp_subst_formalLog i))
  have hLE (x : B) : evalLog (evalExp x) = x := Subtype.ext (funext fun i ↦ by
    dsimp only [evalLog, evalExp]
    rw [← restrictedEval₂_restrictedAnalyticSubst φ hφ x.1 x.2 expε hexp_norm (logε i), hle_sub i, restrictedEval₂_X])
  have hEL (x : B) : evalExp (evalLog x) = x := Subtype.ext (funext fun i ↦ by
    dsimp only [evalLog, evalExp]
    rw [← restrictedEval₂_restrictedAnalyticSubst φ hφ x.1 x.2 logε hlog_norm (expε i), hel_sub i, restrictedEval₂_X])
  have hadd (x y : B) : (evalLog (evalF x y)).1 = evalLog x + evalLog y := funext fun i ↦ by
    let e := finSumFinEquiv (m := g) (n := g)
    let R₂ := IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ ε)
    let Fε : Fin g → R₂ := fun j ↦ IsRestricted.renameAlgEquiv e (fun _ ↦ ε) ⟨F.toFun j, hFε j⟩
    have hFε_norm (j : Fin g) : ‖Fε j‖ ≤ ε := (IsRestricted.norm_renameAlgEquiv e (fun _ ↦ ε) _).trans_le (hF_norm j)
    let inlε : Fin g → R₂ := fun j ↦ ⟨X (e (Sum.inl j)), isRestricted_X _ _⟩
    let inrε : Fin g → R₂ := fun j ↦ ⟨X (e (Sum.inr j)), isRestricted_X _ _⟩
    have hinl_norm (j : Fin g) : ‖inlε j‖ ≤ ε := (norm_X _).le
    have hinr_norm (j : Fin g) : ‖inrε j‖ ≤ ε := (norm_X _).le
    have hF_sub : HasSubst (fun j ↦ (Fε j : MvPowerSeries (Fin (g + g)) K)) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by simp [Fε, constantCoeff_rename, F.constantCoeff_toFun]
    have hinl_sub : HasSubst (fun j ↦ (inlε j : MvPowerSeries (Fin (g + g)) K)) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
    have hinr_sub : HasSubst (fun j ↦ (inrε j : MvPowerSeries (Fin (g + g)) K)) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
    have hcomp : restrictedAnalyticSubst Fε hFε_norm (logε i) =
        restrictedAnalyticSubst inlε hinl_norm (logε i) + restrictedAnalyticSubst inrε hinr_norm (logε i) := by
      refine Subtype.ext ?_
      rw [coe_restrictedAnalyticSubst_eq_subst _ _ hF_sub, Subring.coe_add,
        coe_restrictedAnalyticSubst_eq_subst _ _ hinl_sub, coe_restrictedAnalyticSubst_eq_subst _ _ hinr_sub]
      simp only [Fε, IsRestricted.coe_renameAlgEquiv, renameEquiv_apply]
      change (F.formalLog i).subst (fun j ↦ rename e (F.toFun j)) =
        (F.formalLog i).subst (fun j ↦ X (e (Sum.inl j))) + (F.formalLog i).subst (fun j ↦ X (e (Sum.inr j)))
      rw [← rename_subst e (F.formalLog i) F.hasSubst_toFun, F.formalLog_add i, map_add,
        rename_subst e _ (hasSubst_inl (K := K)), rename_subst e _ (hasSubst_inr (K := K))]
      simp [rename_X]
    let b : Fin (g + g) → A := fun k ↦ Sum.elim x.1 y.1 (e.symm k)
    have hb : ∀ k, ‖b k‖ ≤ ε := fun k ↦ by rcases h : e.symm k with r | r <;> simp [b, h, x.2, y.2]
    dsimp only [evalLog, evalF]
    rw [← restrictedEval₂_restrictedAnalyticSubst φ hφ b hb Fε hFε_norm (logε i), hcomp, map_add,
      restrictedEval₂_restrictedAnalyticSubst φ hφ b hb inlε hinl_norm (logε i),
      restrictedEval₂_restrictedAnalyticSubst φ hφ b hb inrε hinr_norm (logε i)]
    simp [b, inlε, inrε, restrictedEval₂_X]; rfl
  refine ⟨⟨fun a b h ↦ by simpa [hEL] using congrArg evalExp h, fun y ↦ ⟨evalExp y, hLE y⟩⟩,
    ⟨fun a b h ↦ by simpa [hLE] using congrArg evalLog h, fun y ↦ ⟨evalLog y, hEL y⟩⟩, hLE, hEL, hadd, fun x y ↦ ?_⟩
  let xy : B := ⟨x.1 + y.1, fun i ↦ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (x.2 i) (y.2 i))⟩
  have h1 : evalLog (evalF (evalExp x) (evalExp y)) = evalLog (evalExp xy) := by
    ext i; exact (congrFun (hadd (evalExp x) (evalExp y)) i).trans (by simp [hLE, xy])
  exact congrArg Subtype.val (by simpa [hEL] using congrArg evalExp h1)

end Analytic

end CommFormalGroupLaw

end Lib.AlgebraicGeometry.Degeneration
