module

public import Lib.AlgebraicGeometry.Degeneration.UniformizationAutomorphy
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeFiber
import Lib.AlgebraicGeometry.Degeneration.UnitTorusSlice
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Polyannulus Series Utilities and Full-Torus Generation

1. Translation evaluation `eval_translate_polyannulus`, ideal-span stability
   `ideal_span_mapPolyannulus_eq_top` / `ideal_span_pow_eq_top`, and `IsDomain` lemmas.
2. `exists_torusPolyannulus_gen`: `torusPolyannulus L g δ` generates `Fin g → Lˣ` as a submonoid.
3. `exists_symmBox_scaleUnits_le`: any scaled symmetric box embeds into a larger symmetric box.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration

namespace Lib.HilbertModularForms.Geometry.Engine

section BaseChangeSeries2
variable {K L : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] {g : ℕ}

lemma eval_translate_polyannulus (r : PolyannulusRadii g) (y : Fin g → Lˣ) (x : Fin g → Lˣ)
    (hx : ∀ i, r.ρ i ≤ ‖(x i : L)‖ ∧ ‖(x i : L)‖ ≤ r.R i)
    (hxy : ∀ i, (r.scaleUnits y).ρ i ≤ ‖((x * y) i : L)‖ ∧ ‖((x * y) i : L)‖ ≤ (r.scaleUnits y).R i)
    (f : Polyannulus L g (r.scaleUnits y)) :
    Polyannulus.eval (L := L) r x hx (Polyannulus.translate y r f) =
      Polyannulus.eval (L := L) (r.scaleUnits y) (x * y) hxy f := by
  simp only [Polyannulus.eval_apply, Algebra.algebraMap_self_apply, Polyannulus.translate,
    AlgEquiv.coe_mk, Equiv.coe_fn_mk]
  refine tsum_congr fun m ↦ ?_
  rw [evalChar_mul, Units.val_mul]; ring

lemma ideal_span_mapPolyannulus_eq_top [Algebra K L] {hnorm : ∀ z : K, ‖algebraMap K L z‖ = ‖z‖}
    (r : PolyannulusRadii g) {κ' : Type*} (F : κ' → Polyannulus K g r)
    (hF : Ideal.span (Set.range F) = ⊤) :
    Ideal.span (Set.range fun j ↦ mapPolyannulus hnorm r (F j)) = ⊤ := by
  change Ideal.span (Set.range (⇑(mapPolyannulus hnorm r) ∘ F)) = ⊤
  rw [Set.range_comp, ← Ideal.map_span, hF, Ideal.map_top]

lemma ideal_span_pow_eq_top {R : Type*} [CommRing R] {κ' : Type*} [Fintype κ'] (F : κ' → R)
    (hF : Ideal.span (Set.range F) = ⊤) (M : ℕ) :
    Ideal.span (Set.range fun α : Fin M → κ' ↦ ∏ m : Fin M, F (α m)) = ⊤ := by
  induction M with
  | zero => exact (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨Fin.elim0, Fin.prod_univ_zero _⟩)
  | succ M ih =>
    rw [Ideal.eq_top_iff_one]
    obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hF ▸ Submodule.mem_top : (1 : R) ∈ _)
    obtain ⟨c₂, hc₂⟩ := Ideal.mem_span_range_iff_exists_fun.mp (ih ▸ Submodule.mem_top : (1 : R) ∈ _)
    let I := Ideal.span (Set.range fun α : Fin (M + 1) → κ' ↦ ∏ m : Fin (M + 1), F (α m))
    let join (i : κ') (β : Fin M → κ') : Fin (M + 1) → κ' := Fin.cases i β
    have h1 : (1 : R) = ∑ i : κ', ∑ β : Fin M → κ',
        (c₁ i * c₂ β) * (∏ m : Fin (M + 1), F (join i β m)) := by
      calc (1 : R) = (∑ i : κ', c₁ i * F i) * (∑ β : Fin M → κ', c₂ β * ∏ m : Fin M, F (β m)) := by
            rw [hc₁, hc₂, mul_one]
        _ = ∑ i : κ', ∑ β : Fin M → κ', (c₁ i * c₂ β) * (F i * ∏ m : Fin M, F (β m)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ by ring
        _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun β _ ↦ by
            rw [Fin.prod_univ_succ]; simp [join]
    rw [h1]
    exact Ideal.sum_mem I fun i _ ↦ Ideal.sum_mem I fun β _ ↦
      Ideal.mul_mem_left I _ (Ideal.subset_span ⟨join i β, rfl⟩)

lemma isDomain_polyannulus_of_unit_le {r : PolyannulusRadii g} (hu : PolyannulusRadii.unit g ≤ r) :
    IsDomain (Polyannulus K g r) :=
  Function.Injective.isDomain (Polyannulus.restrict (K := K) hu).toRingHom (Polyannulus.restrict_injective hu)

lemma isDomain_entireLaurent : IsDomain (EntireLaurent K g) :=
  Function.Injective.isDomain (EntireLaurent.toPolyannulus (K := K) (PolyannulusRadii.unit g)).toRingHom
    (EntireLaurent.toPolyannulus_injective (PolyannulusRadii.unit g))

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist L] [CompleteSpace L] in
lemma exists_torusPolyannulus_gen [Algebra K L] (hnorm : ∀ z : K, ‖algebraMap K L z‖ = ‖z‖)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (π : Kˣ)
    (hπ_lt : ‖(π : K)‖ < 1) (hπ_δ : 1 - δ ≤ ‖(π : K)‖ ∧ ‖(π : K)‖ ≤ 1 + δ) (hπ_inv : (1 + δ)⁻¹ ≤ ‖(π : K)‖) :
    Submonoid.closure (torusPolyannulus L g δ : Set (Fin g → Lˣ)) = ⊤ := by
  classical
  rw [eq_top_iff]; intro x _
  let q : ℝ := ‖(π : K)‖
  have hπ0 : 0 < q := norm_pos_iff.mpr π.ne_zero
  have hlog_neg : Real.log q < 0 := Real.log_neg hπ0 hπ_lt
  let πL : Lˣ := Units.map (algebraMap K L).toMonoidHom π
  have hπL : ‖(πL : L)‖ = q := hnorm (π : K)
  have hπL_mem : ∀ i : Fin g, Pi.mulSingle i πL ∈ torusPolyannulus L g δ := fun i j ↦ by
    by_cases hij : j = i
    · subst hij; simpa [hπL] using hπ_δ
    · simp only [Pi.mulSingle_eq_of_ne hij, Units.val_one, norm_one]; exact ⟨by linarith, by linarith⟩
  have hπL_inv_mem : ∀ i : Fin g, Pi.mulSingle i πL⁻¹ ∈ torusPolyannulus L g δ := fun i j ↦ by
    by_cases hij : j = i
    · subst hij; simp only [Pi.mulSingle_eq_same, Units.val_inv_eq_inv_val, norm_inv, hπL]
      exact ⟨by linarith [(one_lt_inv₀ hπ0).mpr hπ_lt], (inv_le_comm₀ hπ0 (by linarith)).mpr hπ_inv⟩
    · simp only [Pi.mulSingle_eq_of_ne hij, Units.val_one, norm_one]; exact ⟨by linarith, by linarith⟩
  let k : Fin g → ℤ := fun i ↦ ⌊Real.log ‖(x i : L)‖ / Real.log q⌋
  let x₀ : Fin g → Lˣ := fun i ↦ x i * πL ^ (-k i)
  have hx₀ : x₀ ∈ torusPolyannulus L g δ := fun i ↦ by
    have hx_pos : 0 < ‖(x i : L)‖ := norm_pos_iff.mpr (x i).ne_zero
    have hfl := Int.floor_le (Real.log ‖(x i : L)‖ / Real.log q)
    have hceil := Int.lt_floor_add_one (Real.log ‖(x i : L)‖ / Real.log q)
    have hle0 : Real.log ‖(x i : L)‖ - (k i : ℝ) * Real.log q ≤ 0 := by
      have := mul_le_mul_of_nonpos_left hfl hlog_neg.le
      rw [mul_div_cancel₀ _ hlog_neg.ne] at this; linarith
    have hgt1 : Real.log q < Real.log ‖(x i : L)‖ - (k i : ℝ) * Real.log q := by
      have := mul_lt_mul_of_neg_left hceil hlog_neg
      rw [mul_div_cancel₀ _ hlog_neg.ne] at this; linarith
    have hn : ‖(x₀ i : L)‖ = Real.exp (Real.log ‖(x i : L)‖ - (k i : ℝ) * Real.log q) := by
      change ‖(x i : L) * ((πL ^ (-k i) : Lˣ) : L)‖ = _
      rw [norm_mul, Units.val_zpow_eq_zpow_val, norm_zpow, hπL, zpow_neg,
        Real.exp_sub, Real.exp_log hx_pos, mul_comm (k i : ℝ) (Real.log q),
        Real.exp_mul, Real.exp_log hπ0, Real.rpow_intCast, div_eq_mul_inv]
    rw [hn]
    have hq_exp : (‖(π : K)‖ : ℝ) = Real.exp (Real.log q) := (Real.exp_log hπ0).symm
    refine ⟨hπ_δ.1.trans (hq_exp ▸ (Real.exp_lt_exp.mpr hgt1).le), ?_⟩
    exact (Real.exp_le_one_iff.mpr hle0).trans (by linarith)
  have hx_eq : x = x₀ * ∏ i : Fin g, (Pi.mulSingle i πL) ^ (k i) := by
    ext i
    have hpr : (∏ j : Fin g, (Pi.mulSingle j πL) ^ (k j)) i = πL ^ (k i) := by
      rw [Finset.prod_apply, Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.mulSingle_eq_of_ne hj.symm])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp
    simp only [Pi.mul_apply, hpr, x₀, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  rw [hx_eq]
  refine Submonoid.mul_mem _ (Submonoid.subset_closure hx₀) (Submonoid.prod_mem _ fun i _ ↦ ?_)
  by_cases hi : 0 ≤ k i
  · rw [← Int.toNat_of_nonneg hi, zpow_natCast]
    exact Submonoid.pow_mem _ (Submonoid.subset_closure (hπL_mem i)) _
  · rw [show k i = -((-k i).toNat : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow, ← Pi.mulSingle_inv]
    exact Submonoid.pow_mem _ (Submonoid.subset_closure (hπL_inv_mem i)) _

omit [IsUltrametricDist L] [CompleteSpace L] in
lemma exists_symmBox_scaleUnits_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) (x : Fin g → Lˣ) :
    ∃ K : ℕ, N ≤ K ∧ (symmBox q hq0 hq1 g N).scaleUnits x ≤ symmBox q hq0 hq1 g K := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hfor (i : Fin g) : ∃ K : ℕ, (symmBox q hq0 hq1 g K).ρ i ≤ (symmBox q hq0 hq1 g N).ρ i * ‖(x i : L)‖ ∧
      (symmBox q hq0 hq1 g N).R i * ‖(x i : L)‖ ≤ (symmBox q hq0 hq1 g K).R i := by
    have hpos₁ : 0 < (symmBox q hq0 hq1 g N).ρ i * ‖(x i : L)‖ :=
      mul_pos ((symmBox q hq0 hq1 g N).pos i) (norm_pos_iff.mpr (x i).ne_zero)
    have hpos₂ : 0 < ((symmBox q hq0 hq1 g N).R i * ‖(x i : L)‖)⁻¹ :=
      inv_pos.mpr (mul_pos (((symmBox q hq0 hq1 g N).pos i).trans_le ((symmBox q hq0 hq1 g N).le i))
        (norm_pos_iff.mpr (x i).ne_zero))
    obtain ⟨K₁, hK₁⟩ := (ht.eventually (ge_mem_nhds hpos₁)).exists_forall_of_atTop
    obtain ⟨K₂, hK₂⟩ := (ht.eventually (ge_mem_nhds hpos₂)).exists_forall_of_atTop
    refine ⟨max K₁ K₂, hK₁ _ (le_max_left _ _), ?_⟩
    simp only [symmBox, boxRadii, zpow_neg, zpow_natCast] at hpos₂ ⊢
    have hK : q ^ max K₁ K₂ ≤ ((q ^ N)⁻¹ * ‖(x i : L)‖)⁻¹ := by
      simpa [symmBox, boxRadii] using hK₂ (max K₁ K₂) (le_max_right K₁ K₂)
    exact (le_inv_comm₀ (pow_pos hq0 _) (inv_pos.mp hpos₂)).mp hK
  choose Kf hKf using hfor
  let K : ℕ := max N (Finset.univ.sup Kf)
  refine ⟨K, le_max_left _ _, fun i ↦ ?_⟩
  have hk : Kf i ≤ K := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)
  have hpow : q ^ K ≤ q ^ Kf i := pow_le_pow_of_le_one hq0.le hq1.le hk
  have hρ_le : (symmBox q hq0 hq1 g K).ρ i ≤ (symmBox q hq0 hq1 g (Kf i)).ρ i := by
    simpa [symmBox, boxRadii] using hpow
  have hR_le : (symmBox q hq0 hq1 g (Kf i)).R i ≤ (symmBox q hq0 hq1 g K).R i := by
    simpa [symmBox, boxRadii, zpow_neg, zpow_natCast] using inv_anti₀ (pow_pos hq0 K) hpow
  exact ⟨(hρ_le.trans (hKf i).1).trans_eq (mul_comm _ _), (mul_comm _ _).trans_le ((hKf i).2.trans hR_le)⟩

end BaseChangeSeries2
end Lib.HilbertModularForms.Geometry.Engine
