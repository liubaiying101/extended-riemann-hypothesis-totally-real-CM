module

public import Lib.AlgebraicGeometry.Degeneration.PolyannulusGluing
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusRatPower
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusWienerHopf
public import Lib.AlgebraicGeometry.Degeneration.UnitsLaurentTate
public import TauCeti.RingTheory.Affinoid.SupSeminorm
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Box Gluing and Exhaustion to `EntireLaurent K g`
BL84 g-dimensional box gluing (`glue_projective_tuples_adjacent`, `ideal_span_glueUnion_eq_top`)
and Mittag-Leffler exhaustion (`exists_entireLaurent_of_box_grid`).
-/

@[expose] public section
noncomputable section
open Filter TauCeti
open scoped Topology
namespace Lib.AlgebraicGeometry.Degeneration

section AlgebraicGluing

private lemma ideal_span_unit_mul {R ι : Type*} [CommRing R] (w : Rˣ) (G : ι → R)
    (hG : Ideal.span (Set.range G) = ⊤) : Ideal.span (Set.range fun j ↦ (w : R) * G j) = ⊤ := by
  refine eq_top_iff.mpr (hG.symm.le.trans (Ideal.span_le.mpr ?_))
  rintro _ ⟨j, rfl⟩
  simpa [← mul_assoc] using Ideal.mul_mem_left (Ideal.span (Set.range fun j ↦ (w : R) * G j))
    ((w⁻¹ : Rˣ) : R) (Ideal.subset_span ⟨j, rfl⟩)

private lemma ideal_span_restrict_eq_top {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} {r₁ r₂ : PolyannulusRadii g} (hle : r₁ ≤ r₂)
    {ι : Type*} (F : ι → Polyannulus K g r₂) (hF : Ideal.span (Set.range F) = ⊤) :
    Ideal.span (Set.range fun j ↦ Polyannulus.restrict hle (F j)) = ⊤ := by
  change Ideal.span (Set.range (⇑(Polyannulus.restrict hle) ∘ F)) = ⊤
  rw [Set.range_comp, ← Ideal.map_span, hF, Ideal.map_top]

/-- If two finite families `F₁, F₂ : ι → R` each generate the unit ideal and satisfy
`F₁ j₁ * F₂ j₂ = F₁ j₂ * F₂ j₁` for all `j₁, j₂`, they differ by a global unit of `R`. -/
theorem exists_unit_of_cross_mul_eq {R ι : Type*} [CommRing R] [Fintype ι] {F₁ F₂ : ι → R}
    (h₁ : Ideal.span (Set.range F₁) = ⊤) (h₂ : Ideal.span (Set.range F₂) = ⊤)
    (hcross : ∀ j₁ j₂ : ι, F₁ j₁ * F₂ j₂ = F₁ j₂ * F₂ j₁) :
    ∃ u : Rˣ, ∀ j : ι, F₁ j = (u : R) * F₂ j := by
  obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_range_iff_exists_fun.mp (h₁ ▸ Submodule.mem_top)
  obtain ⟨c₂, hc₂⟩ := Ideal.mem_span_range_iff_exists_fun.mp (h₂ ▸ Submodule.mem_top)
  let u_val : R := ∑ k : ι, c₂ k * F₁ k; let v_val : R := ∑ k : ι, c₁ k * F₂ k
  have huv : u_val * v_val = 1 := by
    have hmul (f g : ι → R) : (∑ k : ι, f k) * (∑ l : ι, g l) = ∑ k : ι, ∑ l : ι, f k * g l := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    calc u_val * v_val = ∑ k : ι, ∑ l : ι, (c₂ k * F₁ k) * (c₁ l * F₂ l) := hmul _ _
      _ = ∑ k : ι, ∑ l : ι, (c₂ k * F₂ k) * (c₁ l * F₁ l) := Finset.sum_congr rfl fun k _ ↦
          Finset.sum_congr rfl fun l _ ↦ by linear_combination congrArg (fun x ↦ c₂ k * c₁ l * x) (hcross k l)
      _ = 1 := by rw [← hmul, hc₂, hc₁, mul_one]
  refine ⟨⟨u_val, v_val, huv, (mul_comm _ _).trans huv⟩, fun j ↦ ?_⟩
  calc F₁ j = F₁ j * ∑ k : ι, c₂ k * F₂ k := by rw [hc₂, mul_one]
    _ = u_val * F₂ j := by
        rw [Finset.mul_sum]; simp only [u_val, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by linear_combination congrArg (c₂ k * ·) (hcross j k)

private lemma exists_finset_monomial_norm_sub_lt {K : Type*} [NormedField K] {g : ℕ}
    {r : PolyannulusRadii g} (f : Polyannulus K g r) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (Fin g → ℤ), ‖f - ∑ m ∈ s, Polyannulus.monomial r m (f.coeff m)‖ < ε := by
  classical
  have hfin := f.finite_norm_coeff_mul_weight_ge (half_pos hε)
  refine ⟨hfin.toFinset, (Polyannulus.norm_le_iff.mpr fun k ↦ ?_).trans_lt (half_lt_self hε)⟩
  have hsum (s : Finset (Fin g → ℤ)) : (∑ m ∈ s, Polyannulus.monomial r m (f.coeff m)).coeff k = if k ∈ s then f.coeff k else 0 := by
    induction s using Finset.induction_on with
    | empty => simp | insert a t ha ih => rw [Finset.sum_insert ha, Polyannulus.add_coeff, ih, Polyannulus.monomial_coeff]; split_ifs <;> simp_all
  rw [Polyannulus.sub_coeff, hsum hfin.toFinset]; split_ifs with hk
  · simp [(half_pos hε).le]
  · rw [sub_zero]; exact (not_le.mp fun hge ↦ hk (hfin.mem_toFinset.mpr hge)).le

private lemma monomial_eq_prod_single {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} (r : PolyannulusRadii g) (m : Fin g → ℤ) (c : K) :
    Polyannulus.monomial r m c = algebraMap K (Polyannulus K g r) c *
      ∏ j : Fin g, (if 0 ≤ m j then Polyannulus.monomial r (Pi.single j 1) (1 : K) ^ (m j).toNat
        else Polyannulus.monomial r (Pi.single j (-1)) (1 : K) ^ (-m j).toNat) := by
  have hmpow (j : Fin g) (z : ℤ) (n : ℕ) : Polyannulus.monomial r (Pi.single j z) (1 : K) ^ n = Polyannulus.monomial r (n • Pi.single j z) (1 : K) := by
    induction n with | zero => simp [Polyannulus.monomial_zero_one] | succ n ih => rw [pow_succ, ih, Polyannulus.monomial_mul, succ_nsmul, one_mul]
  have hpow (j : Fin g) : (if 0 ≤ m j then Polyannulus.monomial r (Pi.single j 1) (1 : K) ^ (m j).toNat
      else Polyannulus.monomial r (Pi.single j (-1)) (1 : K) ^ (-m j).toNat) = Polyannulus.monomial r (Pi.single j (m j)) (1 : K) := by
    split_ifs with hmj
    · rw [hmpow]; congr 1; funext i; by_cases hi : i = j <;> simp [hi, Int.toNat_of_nonneg hmj]
    · rw [hmpow]; congr 1; funext i; by_cases hi : i = j <;> simp [hi]; omega
  have hprod : ∏ j ∈ (Finset.univ : Finset (Fin g)), Polyannulus.monomial r (Pi.single j (m j)) (1 : K) =
      Polyannulus.monomial r (∑ j ∈ Finset.univ, Pi.single j (m j)) (1 : K) := by
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp [Polyannulus.monomial_zero_one] | insert a s ha ih => rw [Finset.prod_insert ha, ih, Polyannulus.monomial_mul, Finset.sum_insert ha, one_mul]
  simp_rw [hpow]; rw [hprod, Polyannulus.algebraMap_eq_monomial, Polyannulus.monomial_mul, zero_add, mul_one]; congr 1; funext j; simp

private lemma ideal_span_glueUnion_aux {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j) {ι : Type*}
    (F : ι → Polyannulus K g (PolyannulusRadii.glueUnion h hneq))
    (h₁ : Ideal.span (Set.range fun j ↦ Polyannulus.restrict (PolyannulusRadii.left_le_glueUnion h hneq) (F j)) = ⊤)
    (h₂ : Ideal.span (Set.range fun j ↦ Polyannulus.restrict (PolyannulusRadii.right_le_glueUnion h hneq) (F j)) = ⊤)
    {L : Type*} [instNF : NormedField L] [instNA : NormedAlgebra K L] [instUlt : IsUltrametricDist L]
    [Module.Finite K L] (q : Polyannulus K g (PolyannulusRadii.glueUnion h hneq) →ₐ[K] L)
    (hq_zero : ∀ j, q (F j) = 0) (hq_le : ∀ a, ‖q a‖ ≤ ‖a‖) : False := by
  have : CompleteSpace L := FiniteDimensional.completeSpace K L
  let rU := PolyannulusRadii.glueUnion h hneq
  let X (j : Fin g) := Polyannulus.monomial rU (Pi.single j 1) (1 : K); let Xinv (j : Fin g) := Polyannulus.monomial rU (Pi.single j (-1)) (1 : K)
  have hXXinv (j : Fin g) : q (X j) * q (Xinv j) = 1 := by
    rw [← map_mul]; refine (congrArg q ?_).trans (map_one q); rw [Polyannulus.monomial_mul, one_mul]
    exact congrArg₂ (Polyannulus.monomial rU) (funext fun k ↦ by by_cases hk : k = j <;> simp [hk]) rfl
  let u : Fin g → Lˣ := fun j ↦ Units.mk0 (q (X j)) (left_ne_zero_of_mul_eq_one (hXXinv j))
  have hu_inv (j : Fin g) : ((u j)⁻¹ : Lˣ).val = q (Xinv j) := inv_eq_of_mul_eq_one_right (hXXinv j)
  have hw_single (j : Fin g) (z : ℤ) : polyannulusWeight rU.ρ rU.R (Pi.single j z) = (if 0 ≤ z then rU.R j else rU.ρ j) ^ z :=
    (Finset.prod_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (fun hj ↦ (hj (Finset.mem_univ j)).elim)).trans (by simp)
  have hu_bounds (j : Fin g) : rU.ρ j ≤ ‖(u j).val‖ ∧ ‖(u j).val‖ ≤ rU.R j := by
    have hρ_inv : (‖(u j).val‖)⁻¹ ≤ (rU.ρ j)⁻¹ := by
      rw [← norm_inv, ← Units.val_inv_eq_inv_val, hu_inv j]; exact (hq_le (Xinv j)).trans_eq (by simp [Xinv, Polyannulus.norm_monomial, hw_single])
    exact ⟨(inv_le_inv₀ (norm_pos_iff.mpr (u j).ne_zero) (rU.pos j)).mp hρ_inv, (hq_le (X j)).trans_eq (by simp [X, Polyannulus.norm_monomial, hw_single])⟩
  have hq_eval (f : Polyannulus K g rU) : Polyannulus.eval rU u hu_bounds f = q f := by
    have hmon (m : Fin g → ℤ) (c : K) : Polyannulus.eval rU u hu_bounds (Polyannulus.monomial rU m c) = q (Polyannulus.monomial rU m c) := by
      rw [Polyannulus.eval_monomial, monomial_eq_prod_single rU m c, map_mul, AlgHom.commutes, map_prod, evalChar]
      change (algebraMap K L) c * (Units.coeHom L) (∏ i, u i ^ m i) = _; rw [map_prod (Units.coeHom L)]; congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_; split_ifs with hmj
      · rw [map_pow, Units.coeHom_apply, Units.val_zpow_eq_zpow_val, ← Int.toNat_of_nonneg hmj, zpow_natCast]; rfl
      · rw [map_pow, ← hu_inv j, ← Units.val_pow_eq_pow_val, Units.coeHom_apply]
        congr 1; rw [show m j = -((-m j).toNat : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow, Int.neg_neg, Int.toNat_natCast]
    refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)))
    obtain ⟨s, hs⟩ := exists_finset_monomial_norm_sub_lt f hε; let fs := ∑ m ∈ s, Polyannulus.monomial rU m (f.coeff m)
    rw [show Polyannulus.eval rU u hu_bounds f - q f = Polyannulus.eval rU u hu_bounds (f - fs) - q (f - fs) by
      simp [fs, map_sub, map_sum, hmon], zero_add, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((Polyannulus.norm_eval_le rU u hu_bounds (f - fs)).trans hs.le)
      ((norm_neg _).trans_le ((hq_le (f - fs)).trans hs.le)))
  have hcontrad {r : PolyannulusRadii g} (hle : r ≤ rU) (hr : ∀ j, r.ρ j ≤ ‖(u j).val‖ ∧ ‖(u j).val‖ ≤ r.R j)
      (hspan_r : Ideal.span (Set.range fun j ↦ Polyannulus.restrict hle (F j)) = ⊤) : False := by
    let ψ : Polyannulus K g r →ₐ[K] L := Polyannulus.eval r u hr
    have hker : Ideal.span (Set.range fun j ↦ Polyannulus.restrict hle (F j)) ≤ RingHom.ker ψ := by
      refine Ideal.span_le.mpr ?_; rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]; change ψ (Polyannulus.restrict hle (F j)) = 0; rw [Polyannulus.eval_restrict, hq_eval, hq_zero j]
    have h1 : (1 : Polyannulus K g r) ∈ RingHom.ker ψ := hker (hspan_r ▸ Submodule.mem_top); rw [RingHom.mem_ker, map_one] at h1; exact one_ne_zero h1
  rcases le_total ‖(u i).val‖ (r₁.R i) with hi | hi
  · exact hcontrad (PolyannulusRadii.left_le_glueUnion h hneq) (fun j ↦ by
      rcases eq_or_ne j i with rfl | hj; exacts [⟨(hu_bounds j).1, hi⟩, by simpa [rU, PolyannulusRadii.glueUnion, (hneq j hj).2] using hu_bounds j]) h₁
  · exact hcontrad (PolyannulusRadii.right_le_glueUnion h hneq) (fun j ↦ by
      rcases eq_or_ne j i with rfl | hj; exacts [⟨h ▸ hi, (hu_bounds j).2⟩, by simpa [rU, PolyannulusRadii.glueUnion, (hneq j hj).1] using hu_bounds j]) h₂

/-- **Unit-ideal criterion on adjacent union**: if `F` on `glueUnion h hneq` restricts to
unit-ideal generating families on both `r₁` and `r₂`, then `F` generates the unit ideal. -/
theorem ideal_span_glueUnion_eq_top {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g} (h : r₁.R i = r₂.ρ i)
    (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j)
    (hArU : IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.glueUnion h hneq)))
    {ι : Type*} (F : ι → Polyannulus K g (PolyannulusRadii.glueUnion h hneq))
    (h₁ : Ideal.span (Set.range fun j ↦ Polyannulus.restrict (PolyannulusRadii.left_le_glueUnion h hneq) (F j)) = ⊤)
    (h₂ : Ideal.span (Set.range fun j ↦ Polyannulus.restrict (PolyannulusRadii.right_le_glueUnion h hneq) (F j)) = ⊤) :
    Ideal.span (Set.range F) = ⊤ := by
  by_contra hne; obtain ⟨M, hM, hFle⟩ := Ideal.exists_le_maximal _ hne
  let xM : MaximalSpectrum (Polyannulus K g (PolyannulusRadii.glueUnion h hneq)) := ⟨M, hM⟩
  let := Ideal.Quotient.field M; have := hArU.finite_quotient_of_isMaximal M
  exact ideal_span_glueUnion_aux h hneq F h₁ h₂
    (instNF := spectralNormedField K _) (instNA := spectralNormedAlgebra K _) (instUlt := isUltrametricDist_spectralNormedField K _)
    (Ideal.Quotient.mkₐ K M) (fun j ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (hFle (Ideal.subset_span ⟨j, rfl⟩)))
    (fun a ↦ by rw [norm_spectralNormedField, ← pointNorm_eq_spectralNorm (x := xM) (Ideal.Quotient.mkₐ_ker K M).ge a]; exact hArU.pointNorm_le_norm xM a)

/-- Glues two unit-ideal generating families on adjacent polyannuli `r₁, r₂` whose restrictions
to the overlap `glueOverlap h hneq` satisfy `cross_mul_eq`. -/
theorem glue_projective_tuples_adjacent {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r₁ r₂ : PolyannulusRadii g} {i : Fin g}
    (h : r₁.R i = r₂.ρ i) (hneq : ∀ j ≠ i, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j)
    (hArU : IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.glueUnion h hneq)))
    {ι : Type*} [Fintype ι] (F₁ : ι → Polyannulus K g r₁) (F₂ : ι → Polyannulus K g r₂)
    (h₁ : Ideal.span (Set.range F₁) = ⊤) (h₂ : Ideal.span (Set.range F₂) = ⊤)
    (hcross : ∀ j₁ j₂ : ι,
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h hneq) (F₁ j₁) *
        Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right h hneq) (F₂ j₂) =
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h hneq) (F₁ j₂) *
        Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right h hneq) (F₂ j₁)) :
    ∃ (F : ι → Polyannulus K g (PolyannulusRadii.glueUnion h hneq))
      (u₁ : (Polyannulus K g r₁)ˣ) (u₂ : (Polyannulus K g r₂)ˣ),
      Ideal.span (Set.range F) = ⊤ ∧
        (∀ j, Polyannulus.restrict (PolyannulusRadii.left_le_glueUnion h hneq) (F j) = (u₁ : Polyannulus K g r₁) * F₁ j) ∧
        (∀ j, Polyannulus.restrict (PolyannulusRadii.right_le_glueUnion h hneq) (F j) = (u₂ : Polyannulus K g r₂) * F₂ j) := by
  obtain ⟨u, hu⟩ := exists_unit_of_cross_mul_eq
    (ideal_span_restrict_eq_top (PolyannulusRadii.glueOverlap_le_left h hneq) F₁ h₁)
    (ideal_span_restrict_eq_top (PolyannulusRadii.glueOverlap_le_right h hneq) F₂ h₂) hcross
  obtain ⟨u₁, u₂, hu_eq⟩ := exists_unit_factorization_polyannulus h hneq u
  have heq (j : ι) : Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h hneq) (((u₁⁻¹ : (Polyannulus K g r₁)ˣ) : Polyannulus K g r₁) * F₁ j) =
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right h hneq) ((u₂ : Polyannulus K g r₂) * F₂ j) := by
    rw [map_mul, map_mul, hu j, hu_eq, ← mul_assoc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  choose F hF _ using fun j ↦ glue_polyannulus_of_restrict_eq h hneq (heq j)
  refine ⟨F, u₁⁻¹, u₂, ideal_span_glueUnion_eq_top h hneq hArU F ?_ ?_, fun j ↦ (hF j).1, fun j ↦ (hF j).2⟩
  · simpa only [fun j ↦ (hF j).1] using ideal_span_unit_mul u₁⁻¹ F₁ h₁
  · simpa only [fun j ↦ (hF j).2] using ideal_span_unit_mul u₂ F₂ h₂

end AlgebraicGluing
section BoxExhaustion

/-- Closed polyannulus radii `ρ i = q ^ (a i)`, `R i = q ^ (b i)` for `b ≤ a` and `0 < q < 1`. -/
def boxRadii (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (a b : Fin g → ℤ) (hab : ∀ i, b i ≤ a i) : PolyannulusRadii g where
  ρ i := q ^ (a i); R i := q ^ (b i); pos _ := zpow_pos hq0 _; le i := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (hab i)

/-- Elementary unit-exponent box `∏_i [q^{k_i + 1}, q^{k_i}]`. -/
abbrev unitBox (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (k : Fin g → ℤ) : PolyannulusRadii g :=
  boxRadii q hq0 hq1 (fun i ↦ k i + 1) k (fun _ ↦ by omega)

/-- Symmetric box `∏_i [q^N, q^{-N}]`. -/
abbrev symmBox (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (g N : ℕ) : PolyannulusRadii g :=
  boxRadii q hq0 hq1 (fun _ ↦ (N : ℤ)) (fun _ ↦ -(N : ℤ)) (fun _ ↦ by omega)

theorem boxRadii_le_boxRadii {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g : ℕ} {a₁ b₁ a₂ b₂ : Fin g → ℤ}
    {h₁ : ∀ i, b₁ i ≤ a₁ i} {h₂ : ∀ i, b₂ i ≤ a₂ i} (ha : ∀ i, a₁ i ≤ a₂ i) (hb : ∀ i, b₂ i ≤ b₁ i) :
    boxRadii q hq0 hq1 a₁ b₁ h₁ ≤ boxRadii q hq0 hq1 a₂ b₂ h₂ :=
  fun i ↦ ⟨zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (ha i), zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (hb i)⟩

private lemma boxRadii_congr {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g : ℕ} {a₁ b₁ a₂ b₂ : Fin g → ℤ}
    {h₁ : ∀ i, b₁ i ≤ a₁ i} {h₂ : ∀ i, b₂ i ≤ a₂ i} (ha : ∀ i, a₁ i = a₂ i) (hb : ∀ i, b₁ i = b₂ i) :
    boxRadii q hq0 hq1 a₁ b₁ h₁ = boxRadii q hq0 hq1 a₂ b₂ h₂ :=
  PolyannulusRadii.ext (funext fun i ↦ by simp [boxRadii, ha i]) (funext fun i ↦ by simp [boxRadii, hb i])

private lemma unitBox_le_boxRadii_iff {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g : ℕ} {k a b : Fin g → ℤ} {hab : ∀ i, b i ≤ a i} :
    unitBox q hq0 hq1 k ≤ boxRadii q hq0 hq1 a b hab ↔ ∀ i, b i ≤ k i ∧ k i + 1 ≤ a i :=
  forall_congr' fun _ ↦ ⟨fun ⟨hρ, hR⟩ ↦ ⟨(zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mp hR, (zpow_le_zpow_iff_right_of_lt_one₀ hq0 hq1).mp hρ⟩,
    fun ⟨hb, ha⟩ ↦ ⟨zpow_le_zpow_right_of_le_one₀ hq0 hq1.le ha, zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hb⟩⟩

theorem isRatPowerRadii_boxRadii {K : Type*} [NormedField K] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1)
    {m : ℕ} (hm : 0 < m) {g : ℕ} (a b : Fin g → ℤ) (hab : ∀ i, b i ≤ a i) :
    let q := ‖ϖ‖ ^ (1 / (m : ℝ))
    IsRatPowerRadii K (boxRadii q (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) a b hab) := by
  refine ⟨ϖ, hϖ0, hϖ1, m, hm, a, b, fun i ↦ ⟨?_, ?_⟩⟩ <;>
  · change (‖ϖ‖ ^ (1 / (m : ℝ))) ^ (_ : ℤ) = _; rw [← Real.rpow_intCast, ← Real.rpow_mul hϖ0.le, one_div_mul_eq_div]

theorem unitBox_adj_h {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g : ℕ} (k : Fin g → ℤ) (i : Fin g) :
    (unitBox q hq0 hq1 k).R i = (unitBox q hq0 hq1 (Function.update k i (k i - 1))).ρ i := by simp [unitBox, boxRadii]

theorem unitBox_adj_hneq {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1} {g : ℕ} (k : Fin g → ℤ) (i : Fin g) :
    ∀ j ≠ i, (unitBox q hq0 hq1 k).ρ j = (unitBox q hq0 hq1 (Function.update k i (k i - 1))).ρ j ∧
      (unitBox q hq0 hq1 k).R j = (unitBox q hq0 hq1 (Function.update k i (k i - 1))).R j :=
  fun j hj ↦ by simp [unitBox, boxRadii, Function.update_of_ne hj]

section GlueHelpers
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {g : ℕ} {ι : Type*} {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1}
private def GoodBox (F_box : ∀ k : Fin g → ℤ, ι → Polyannulus K g (unitBox q hq0 hq1 k)) (r : PolyannulusRadii g) (F : ι → Polyannulus K g r) : Prop :=
  Ideal.span (Set.range F) = ⊤ ∧
    ∀ k : Fin g → ℤ, (hk : unitBox q hq0 hq1 k ≤ r) → ∃ u : (Polyannulus K g (unitBox q hq0 hq1 k))ˣ, ∀ j : ι, Polyannulus.restrict hk (F j) = (u : Polyannulus K g _) * F_box k j
private lemma goodBox_of_eq {F_box : ∀ k : Fin g → ℤ, ι → Polyannulus K g (unitBox q hq0 hq1 k)}
    {r₁ r₂ : PolyannulusRadii g} (heq : r₁ = r₂) {F₁ : ι → Polyannulus K g r₁} (hG : GoodBox F_box r₁ F₁) :
    ∃ F₂ : ι → Polyannulus K g r₂, GoodBox F_box r₂ F₂ := by subst heq; exact ⟨F₁, hG⟩

private lemma glue_boxRadii [Fintype ι]
    (hq_aff : ∀ (a b : Fin g → ℤ) (hab : ∀ i, b i ≤ a i), IsAffinoidAlgebra K (Polyannulus K g (boxRadii q hq0 hq1 a b hab)))
    (F_box : ∀ k : Fin g → ℤ, ι → Polyannulus K g (unitBox q hq0 hq1 k)) (hF_span : ∀ k, Ideal.span (Set.range (F_box k)) = ⊤)
    (hF_adj : ∀ (k : Fin g → ℤ) (i : Fin g) (j₁ j₂ : ι),
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left (unitBox_adj_h k i) (unitBox_adj_hneq k i)) (F_box k j₁) *
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right (unitBox_adj_h k i) (unitBox_adj_hneq k i)) (F_box (Function.update k i (k i - 1)) j₂) =
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left (unitBox_adj_h k i) (unitBox_adj_hneq k i)) (F_box k j₂) *
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right (unitBox_adj_h k i) (unitBox_adj_hneq k i)) (F_box (Function.update k i (k i - 1)) j₁))
    (a b : Fin g → ℤ) (hab : ∀ i, b i + 1 ≤ a i) :
    ∃ F : ι → Polyannulus K g (boxRadii q hq0 hq1 a b (fun i ↦ by have := hab i; omega)), GoodBox F_box _ F := by
  classical
  have hadj {a₁ b₁ a₂ b₂ : Fin g → ℤ} {h₁ : ∀ i, b₁ i + 1 ≤ a₁ i} {h₂ : ∀ i, b₂ i + 1 ≤ a₂ i}
      (i₀ : Fin g) (hmeet : b₁ i₀ = a₂ i₀) (hneq_exp : ∀ j ≠ i₀, a₁ j = a₂ j ∧ b₁ j = b₂ j)
      {F₁ : ι → Polyannulus K g (boxRadii q hq0 hq1 a₁ b₁ (fun i ↦ by have := h₁ i; omega))}
      {F₂ : ι → Polyannulus K g (boxRadii q hq0 hq1 a₂ b₂ (fun i ↦ by have := h₂ i; omega))}
      (hG₁ : GoodBox F_box _ F₁) (hG₂ : GoodBox F_box _ F₂) :
      ∃ F : ι → Polyannulus K g (boxRadii q hq0 hq1 a₁ (Function.update b₁ i₀ (b₂ i₀)) (fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hi; exacts [by simp; have := h₁ i; have := h₂ i; omega, by simp [Function.update_of_ne hi]; have := h₁ i; omega])), GoodBox F_box _ F := by
    let r₁ := boxRadii q hq0 hq1 a₁ b₁ (fun i ↦ by have := h₁ i; omega); let r₂ := boxRadii q hq0 hq1 a₂ b₂ (fun i ↦ by have := h₂ i; omega)
    have h_meet : r₁.R i₀ = r₂.ρ i₀ := by simp [r₁, r₂, boxRadii, hmeet]
    have h_neq : ∀ j ≠ i₀, r₁.ρ j = r₂.ρ j ∧ r₁.R j = r₂.R j := fun j hj ↦ by simp [r₁, r₂, boxRadii, (hneq_exp j hj).1, (hneq_exp j hj).2]
    let bU := Function.update b₁ i₀ (b₂ i₀)
    have hU_le (i : Fin g) : bU i ≤ a₁ i := by
      rcases eq_or_ne i i₀ with rfl | hi; exacts [by simp [bU]; have := h₁ i; have := h₂ i; omega, by simp [bU, Function.update_of_ne hi]; have := h₁ i; omega]
    have hU_eq : PolyannulusRadii.glueUnion h_meet h_neq = boxRadii q hq0 hq1 a₁ bU hU_le :=
      PolyannulusRadii.ext rfl (funext fun j ↦ by
        by_cases hj : j = i₀; · subst hj; simp [PolyannulusRadii.glueUnion, bU, boxRadii, r₂]
        · simp [PolyannulusRadii.glueUnion, bU, boxRadii, r₂, hj, (hneq_exp j hj).2])
    let kR := Function.update b₁ i₀ (b₁ i₀ - 1)
    have hkL : unitBox q hq0 hq1 b₁ ≤ r₁ := unitBox_le_boxRadii_iff.mpr fun i ↦ ⟨le_rfl, h₁ i⟩
    have hkR : unitBox q hq0 hq1 kR ≤ r₂ := unitBox_le_boxRadii_iff.mpr fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hi; · have := h₂ i; simp [kR, hmeet]; omega
      · have := h₁ i; have := (hneq_exp i hi).1; have := (hneq_exp i hi).2; simp [kR, hi]; omega
    obtain ⟨uL, huL⟩ := hG₁.2 b₁ hkL; obtain ⟨uR, huR⟩ := hG₂.2 kR hkR
    let rL := PolyannulusRadii.glueOverlap_le_left (unitBox_adj_h (hq0 := hq0) (hq1 := hq1) b₁ i₀) (unitBox_adj_hneq b₁ i₀)
    let rR := PolyannulusRadii.glueOverlap_le_right (unitBox_adj_h (hq0 := hq0) (hq1 := hq1) b₁ i₀) (unitBox_adj_hneq b₁ i₀)
    have hface_le : PolyannulusRadii.glueOverlap (unitBox_adj_h (hq0 := hq0) (hq1 := hq1) b₁ i₀) (unitBox_adj_hneq b₁ i₀) ≤ PolyannulusRadii.glueOverlap h_meet h_neq :=
      fun i ↦ ⟨zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (unitBox_le_boxRadii_iff.mp hkR i).2, zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (unitBox_le_boxRadii_iff.mp hkL i).1⟩
    have hcross : ∀ j₁ j₂ : ι, Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h_meet h_neq) (F₁ j₁) *
          Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right h_meet h_neq) (F₂ j₂) =
        Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h_meet h_neq) (F₁ j₂) *
          Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right h_meet h_neq) (F₂ j₁) := fun j₁ j₂ ↦ by
      apply Polyannulus.restrict_injective hface_le; simp only [map_mul]
      have hL (j : ι) : Polyannulus.restrict hface_le (Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left h_meet h_neq) (F₁ j)) =
          Polyannulus.restrict rL ((uL : Polyannulus K g _) * F_box b₁ j) := by rw [← huL j]; exact Polyannulus.ext fun _ ↦ rfl
      have hR (j : ι) : Polyannulus.restrict hface_le (Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right h_meet h_neq) (F₂ j)) =
          Polyannulus.restrict rR ((uR : Polyannulus K g _) * F_box kR j) := by rw [← huR j]; exact Polyannulus.ext fun _ ↦ rfl
      rw [hL j₁, hR j₂, hL j₂, hR j₁, map_mul, map_mul, map_mul, map_mul]
      linear_combination congrArg (fun x ↦ (Polyannulus.restrict rL (uL : Polyannulus K g _) * Polyannulus.restrict rR (uR : Polyannulus K g _)) * x) (hF_adj b₁ i₀ j₁ j₂)
    obtain ⟨F, w₁, w₂, hF_span, hF₁, hF₂⟩ := glue_projective_tuples_adjacent h_meet h_neq (hU_eq ▸ hq_aff a₁ bU hU_le) F₁ F₂ hG₁.1 hG₂.1 hcross
    refine goodBox_of_eq hU_eq (F₁ := F) ⟨hF_span, fun k' hk' ↦ ?_⟩
    have hk'm := unitBox_le_boxRadii_iff.mp (hU_eq ▸ hk')
    by_cases hki : b₁ i₀ ≤ k' i₀
    · have hk'₁ : unitBox q hq0 hq1 k' ≤ r₁ := unitBox_le_boxRadii_iff.mpr fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hi; exacts [⟨hki, (hk'm i).2⟩, by simpa [bU, Function.update_of_ne hi] using hk'm i]
      obtain ⟨u', hu'⟩ := hG₁.2 k' hk'₁; refine ⟨Units.map (Polyannulus.restrict hk'₁).toMonoidHom w₁ * u', fun j ↦ ?_⟩
      rw [show Polyannulus.restrict hk' (F j) = Polyannulus.restrict hk'₁ (Polyannulus.restrict (PolyannulusRadii.left_le_glueUnion h_meet h_neq) (F j)) from Polyannulus.ext fun _ ↦ rfl, hF₁ j, map_mul, hu' j, ← mul_assoc]; rfl
    · have hk'₂ : unitBox q hq0 hq1 k' ≤ r₂ := unitBox_le_boxRadii_iff.mpr fun i ↦ by
        have hki' := hk'm i; rcases eq_or_ne i i₀ with rfl | hi; · simp [bU] at hki'; exact ⟨hki'.1, by omega⟩
        · have := (hneq_exp i hi).1; have := (hneq_exp i hi).2; simp [bU, hi] at hki'; omega
      obtain ⟨u', hu'⟩ := hG₂.2 k' hk'₂; refine ⟨Units.map (Polyannulus.restrict hk'₂).toMonoidHom w₂ * u', fun j ↦ ?_⟩
      rw [show Polyannulus.restrict hk' (F j) = Polyannulus.restrict hk'₂ (Polyannulus.restrict (PolyannulusRadii.right_le_glueUnion h_meet h_neq) (F j)) from Polyannulus.ext fun _ ↦ rfl, hF₂ j, map_mul, hu' j, ← mul_assoc]; rfl
  let slabA (d : ℕ) (k : Fin g → ℤ) (i : Fin g) := if i.val < d then a i else k i + 1
  let slabB (d : ℕ) (k : Fin g → ℤ) (i : Fin g) := if i.val < d then b i else k i
  have hslab (d : ℕ) (k : Fin g → ℤ) (i : Fin g) : slabB d k i + 1 ≤ slabA d k i := by dsimp [slabA, slabB]; split_ifs; exacts [hab i, le_rfl]
  have hind : ∀ (d : ℕ) (_ : d ≤ g) (k : Fin g → ℤ),
      ∃ F : ι → Polyannulus K g (boxRadii q hq0 hq1 (slabA d k) (slabB d k) (fun i ↦ by have := hslab d k i; omega)), GoodBox F_box _ F := by
    intro d; induction d with
    | zero =>
      intro _ k; refine ⟨F_box k, hF_span k, fun k' hk' ↦ ?_⟩
      have hk_eq : k' = k := funext fun i ↦ by have := unitBox_le_boxRadii_iff.mp hk' i; simp [slabA, slabB] at this; omega
      subst hk_eq; exact ⟨1, fun j ↦ by rw [Units.val_one, one_mul]; exact Polyannulus.ext fun _ ↦ rfl⟩
    | succ d ih =>
      intro hd k; let i₀ : Fin g := ⟨d, hd⟩; let c : ℤ := a i₀
      let stepA := Function.update (slabA d k) i₀ c; let stepB (m : ℕ) := Function.update (slabB d k) i₀ (c - (m + 1 : ℕ))
      have hstep (m : ℕ) (i : Fin g) : stepB m i + 1 ≤ stepA i := by
        rcases eq_or_ne i i₀ with rfl | hi; exacts [by simp [stepA, stepB], by simp [stepA, stepB, Function.update_of_ne hi]; exact hslab d k i]
      have h1d : ∀ m : ℕ, ∃ F : ι → Polyannulus K g (boxRadii q hq0 hq1 stepA (stepB m) (fun i ↦ by have := hstep m i; omega)), GoodBox F_box _ F := by
        intro m; induction m with
        | zero => exact goodBox_of_eq (boxRadii_congr (fun i ↦ by by_cases hi : i = i₀ <;> simp [slabA, stepA, hi, i₀])
            (fun i ↦ by by_cases hi : i = i₀ <;> simp [slabB, stepB, hi, i₀])) (ih (Nat.le_of_succ_le hd) (Function.update k i₀ (c - 1))).choose_spec
        | succ m ihm =>
          obtain ⟨F₁, hF₁⟩ := ihm; let k₂ := Function.update k i₀ (c - (m + 2 : ℕ))
          obtain ⟨F₂, hF₂⟩ := ih (Nat.le_of_succ_le hd) k₂
          obtain ⟨F_new, hF_new⟩ := hadj (h₁ := fun i ↦ hstep m i) (h₂ := fun i ↦ hslab d k₂ i) i₀
            (by simp [stepB, slabA, k₂, i₀]; omega) (fun j hj ↦ by simp [stepA, stepB, slabA, slabB, k₂, Function.update_of_ne hj]) hF₁ hF₂
          exact goodBox_of_eq (boxRadii_congr (fun _ ↦ rfl) fun j ↦ by
            by_cases hj : j = i₀; · subst hj; simp [stepB, slabB, k₂, i₀]; omega
            · simp [stepB, Function.update_of_ne hj]) hF_new
      let w : ℕ := (a i₀ - b i₀).toNat - 1; obtain ⟨Fw, hFw⟩ := h1d w
      have hsub : c - (w + 1 : ℕ) = b i₀ := by have := hab i₀; dsimp [w, c]; omega
      refine goodBox_of_eq (boxRadii_congr (fun i ↦ ?_) (fun i ↦ ?_)) hFw
      · rcases eq_or_ne i i₀ with rfl | hi; · simp [stepA, slabA, c, i₀]
        · have : i.val ≠ d := fun h ↦ hi (Fin.ext h); dsimp [stepA, slabA]; rw [Function.update_of_ne hi]; split_ifs <;> first | rfl | omega
      · rcases eq_or_ne i i₀ with rfl | hi; · simpa [stepB, slabB, i₀] using hsub
        · have : i.val ≠ d := fun h ↦ hi (Fin.ext h); dsimp [stepB, slabB]; rw [Function.update_of_ne hi]; split_ifs <;> first | rfl | omega
  exact goodBox_of_eq (boxRadii_congr (fun i ↦ by simp [slabA]) (fun i ↦ by simp [slabB])) (hind g le_rfl (fun _ ↦ 0)).choose_spec

end GlueHelpers

/-- **Coordinate-by-coordinate box gluing & exhaustion to `EntireLaurent K g`.** -/
theorem exists_entireLaurent_of_box_grid
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {g : ℕ} {ι : Type*} [Fintype ι] (ϖ : K) (hϖ0 : 0 < ‖ϖ‖) (hϖ1 : ‖ϖ‖ < 1) {m_rat : ℕ} (hm_rat : 0 < m_rat)
    (F_box : ∀ k : Fin g → ℤ, ι → Polyannulus K g
      (unitBox (‖ϖ‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) k))
    (hF_span : ∀ k, Ideal.span (Set.range (F_box k)) = ⊤)
    (hF_adj : ∀ (k : Fin g → ℤ) (i : Fin g) (j₁ j₂ : ι),
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left (unitBox_adj_h k i) (unitBox_adj_hneq k i)) (F_box k j₁) *
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right (unitBox_adj_h k i) (unitBox_adj_hneq k i)) (F_box (Function.update k i (k i - 1)) j₂) =
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_left (unitBox_adj_h k i) (unitBox_adj_hneq k i)) (F_box k j₂) *
      Polyannulus.restrict (PolyannulusRadii.glueOverlap_le_right (unitBox_adj_h k i) (unitBox_adj_hneq k i)) (F_box (Function.update k i (k i - 1)) j₁)) :
    let q := ‖ϖ‖ ^ (1 / (m_rat : ℝ))
    have hq0 : 0 < q := Real.rpow_pos_of_pos hϖ0 _; have hq1 : q < 1 := Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)
    ∃ F : ι → EntireLaurent K g,
      (∀ k : Fin g → ℤ, ∃ u : (Polyannulus K g (unitBox q hq0 hq1 k))ˣ,
        ∀ j : ι, (F j).toPolyannulus (unitBox q hq0 hq1 k) = (u : Polyannulus K g (unitBox q hq0 hq1 k)) * F_box k j) ∧
      (∀ N : ℕ, 1 ≤ N → Ideal.span (Set.range fun j ↦ (F j).toPolyannulus (symmBox q hq0 hq1 g N)) = ⊤) := by
  classical
  let q := ‖ϖ‖ ^ (1 / (m_rat : ℝ)); have hq0 : 0 < q := Real.rpow_pos_of_pos hϖ0 _; have hq1 : q < 1 := Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)
  have hq_aff (a b : Fin g → ℤ) (hab : ∀ i, b i ≤ a i) : IsAffinoidAlgebra K (Polyannulus K g (boxRadii q hq0 hq1 a b hab)) :=
    isAffinoidAlgebra_polyannulus_of_ratPower (isRatPowerRadii_boxRadii ϖ hϖ0 hϖ1 hm_rat a b hab)
  let r : ℕ → PolyannulusRadii g := fun N ↦ symmBox q hq0 hq1 g (N + 1)
  choose F_symm hF_symm using fun N : ℕ ↦ glue_boxRadii hq_aff F_box hF_span hF_adj (fun _ ↦ ((N + 1 : ℕ) : ℤ)) (fun _ ↦ -((N + 1 : ℕ) : ℤ)) (fun _ ↦ by omega)
  have hle (N : ℕ) : r N ≤ r (N + 1) := boxRadii_le_boxRadii (fun _ ↦ by omega) (fun _ ↦ by omega)
  have hk₀ (N : ℕ) : unitBox q hq0 hq1 (0 : Fin g → ℤ) ≤ r N := unitBox_le_boxRadii_iff.mpr fun _ ↦ by simp
  have hcompat_ex (N : ℕ) : ∃ u : (Polyannulus K g (r N))ˣ, ∀ j : ι, Polyannulus.restrict (hle N) (F_symm (N + 1) j) = (u : Polyannulus K g (r N)) * F_symm N j := by
    obtain ⟨u₁, hu₁⟩ := (hF_symm (N + 1)).2 0 (hk₀ (N + 1)); obtain ⟨u₀, hu₀⟩ := (hF_symm N).2 0 (hk₀ N)
    refine exists_unit_of_cross_mul_eq (ideal_span_restrict_eq_top (hle N) (F_symm (N + 1)) (hF_symm (N + 1)).1) (hF_symm N).1 fun j₁ j₂ ↦ ?_
    apply Polyannulus.restrict_injective (hk₀ N); simp only [map_mul]
    have hL (j : ι) : Polyannulus.restrict (hk₀ N) (Polyannulus.restrict (hle N) (F_symm (N + 1) j)) = (u₁ : Polyannulus K g _) * F_box 0 j := by rw [← hu₁ j]; exact Polyannulus.ext fun _ ↦ rfl
    rw [hL j₁, hu₀ j₂, hL j₂, hu₀ j₁]; ring
  choose u_step hu_step using hcompat_ex
  have hcov (R : PolyannulusRadii g) : ∃ N : ℕ, R ≤ r N := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have hfor (i : Fin g) : ∃ N : ℕ, ∀ n ≥ N, q ^ (n + 1) ≤ R.ρ i ∧ R.R i ≤ q ^ (-((n + 1 : ℕ) : ℤ)) := by
      obtain ⟨N₁, hN₁⟩ := (htend.eventually (ge_mem_nhds (R.pos i))).exists_forall_of_atTop
      obtain ⟨N₂, hN₂⟩ := (htend.eventually (ge_mem_nhds (inv_pos.mpr ((R.pos i).trans_le (R.le i))))).exists_forall_of_atTop
      refine ⟨max N₁ N₂, fun n hn ↦ ⟨hN₁ (n + 1) (by omega), ?_⟩⟩
      rw [zpow_neg, zpow_natCast]; exact (le_inv_comm₀ (pow_pos hq0 (n + 1)) ((R.pos i).trans_le (R.le i))).mp (hN₂ (n + 1) (by omega))
    choose Nf hNf using hfor; exact ⟨Finset.univ.sup Nf, fun i ↦ hNf i (Finset.univ.sup Nf) (Finset.le_sup (Finset.mem_univ i))⟩
  have hq_step : ∃ q' ∈ Set.Ioo (0 : ℝ) 1, ∀ N i, (r N).R i ≤ q' * (r (N + 1)).R i ∧ (r (N + 1)).ρ i ≤ q' * (r N).ρ i :=
    ⟨q, ⟨hq0, hq1⟩, fun N i ↦ ⟨by change q ^ (-((N + 1 : ℕ) : ℤ)) ≤ q * q ^ (-((N + 2 : ℕ) : ℤ)); rw [← zpow_one_add₀ hq0.ne']; exact le_of_eq (congrArg (q ^ ·) (by omega)),
      by change q ^ ((N + 2 : ℕ) : ℤ) ≤ q * q ^ ((N + 1 : ℕ) : ℤ); rw [← zpow_one_add₀ hq0.ne']; exact le_of_eq (congrArg (q ^ ·) (by omega))⟩⟩
  obtain ⟨F, w, hw⟩ := exists_entireLaurent_of_compatible_units hle hcov hq_step F_symm u_step hu_step
  refine ⟨F, fun k ↦ ?_, fun N hN ↦ ?_⟩
  · let N : ℕ := Finset.univ.sup fun i ↦ (k i).natAbs
    have hkN : unitBox q hq0 hq1 k ≤ r N := unitBox_le_boxRadii_iff.mpr fun i ↦ by have := Finset.le_sup (f := fun i ↦ (k i).natAbs) (Finset.mem_univ i); omega
    obtain ⟨u_k, hu_k⟩ := (hF_symm N).2 k hkN; refine ⟨Units.map (Polyannulus.restrict hkN).toMonoidHom (w N) * u_k, fun j ↦ ?_⟩
    rw [show (F j).toPolyannulus (unitBox q hq0 hq1 k) = Polyannulus.restrict hkN ((F j).toPolyannulus (r N)) from rfl, hw N j, map_mul, hu_k j, ← mul_assoc]; rfl
  · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    change Ideal.span (Set.range fun j ↦ (F j).toPolyannulus (r M)) = ⊤; simpa only [hw M] using ideal_span_unit_mul (w M) (F_symm M) (hF_symm M).1
end BoxExhaustion
end Lib.AlgebraicGeometry.Degeneration
