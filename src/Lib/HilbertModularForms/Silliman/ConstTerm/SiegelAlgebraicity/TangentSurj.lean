module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ClassicalModularQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareBounded
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareCuspDecay
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.NormFiltrationPow
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex Cotangent Surjectivity from Hilbert Poincaré Series

Proves `exists_weight_poincare_cotangent_surj`:
for any congruence subgroup `Γ ≤ GL₂⁺(F)` with `E : ExactCuspStabilizer Γ L M_hi hL U hU hUL`,
`2 ≤ [F : ℚ]`, `[U.FiniteIndex]`, and `L ≠ ⊥`, there exist a finite set of totally positive
representatives `reps ⊆ L` and a threshold `k_min ≥ 6` such that for every even `k ≥ k_min` and
every weight-`k` classical modular form `E_k` with nonzero constant term at `∞`, the formal
`q`-series ratios `P_{k, ν} / E_k` (`ν ∈ reps`) span `augIdeal ℂ / (augIdeal ℂ) ^ 2` over `ℂ`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped Matrix nonZeroDivisors NumberField Topology Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section TangentSurj

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {Γ : Subgroup (GL (Fin 2) F)}
  {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
  {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
  {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}

/-- Quotient of an element `p ∈ augIdeal ℂ` by a unit `e` with nonzero constant term `c` agrees
with `c⁻¹ • p` modulo `(augIdeal ℂ) ^ 2`. -/
lemma mul_inv_sub_smul_mem_augIdeal_sq
    {p e : FormalRingQ0Lat L M_hi hL U hU hUL ℂ}
    (hp : p ∈ FormalRingQ0Lat.augIdeal ℂ)
    (he : IsUnit e) :
    letI : Algebra ℂ (FormalRingQ0Lat L M_hi hL U hU hUL ℂ) :=
      (FormalRingQ0Lat.constHom ℂ).toAlgebra
    (FormalRingQ0Lat.constCoeffHom ℂ e) •
      (p * ((he.unit⁻¹ : (FormalRingQ0Lat L M_hi hL U hU hUL ℂ)ˣ) : FormalRingQ0Lat L M_hi hL U hU hUL ℂ)) - p ∈
      (FormalRingQ0Lat.augIdeal ℂ) ^ 2 := by
  let _ : Algebra ℂ (FormalRingQ0Lat L M_hi hL U hU hUL ℂ) :=
    (FormalRingQ0Lat.constHom ℂ).toAlgebra
  have hsub : FormalRingQ0Lat.constHom ℂ (FormalRingQ0Lat.constCoeffHom ℂ e) - e ∈
      FormalRingQ0Lat.augIdeal ℂ := by
    change FormalRingQ0Lat.constCoeffHom ℂ (FormalRingQ0Lat.constHom ℂ (FormalRingQ0Lat.constCoeffHom ℂ e) - e) = 0
    rw [(FormalRingQ0Lat.constCoeffHom (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
      (hUL := hUL) ℂ).map_sub]
    change (if PosSupport.zero M_hi = PosSupport.zero M_hi then FormalRingQ0Lat.constCoeffHom ℂ e else 0) -
      FormalRingQ0Lat.constCoeffHom ℂ e = 0
    simp
  let u_inv : FormalRingQ0Lat L M_hi hL U hU hUL ℂ := ↑(he.unit⁻¹)
  have hprod : (FormalRingQ0Lat.constCoeffHom ℂ e) • (p * u_inv) - p =
      p * ((FormalRingQ0Lat.constHom ℂ (FormalRingQ0Lat.constCoeffHom ℂ e) - e) * u_inv) := by
    have halg (c : ℂ) : algebraMap ℂ (FormalRingQ0Lat L M_hi hL U hU hUL ℂ) c =
        FormalRingQ0Lat.constHom ℂ c := rfl
    have heinv : e * u_inv = 1 := he.mul_val_inv
    rw [Algebra.smul_def, halg, sub_mul, mul_sub]
    rw [show p * (e * u_inv) = p by rw [heinv, mul_one]]
    ring
  rw [hprod, pow_two]
  exact Ideal.mul_mem_mul hp (Ideal.mul_mem_right _ _ hsub)

/-- **Stage 2 Master Theorem (Complex Cotangent Surjectivity via Poincaré Series):**
There exist a finite set `reps : Finset (PosSupport M_hi)` of totally positive elements of `L`
and an even threshold `k_min ≥ 6` such that for every even `k ≥ k_min` and every weight-`k`
classical modular form `E_k` with nonzero constant term at `∞`, the normalized Poincaré ratios
`P_{k, r} * E_k⁻¹` (`r ∈ reps`) span `augIdeal ℂ / (augIdeal ℂ) ^ 2` over `ℂ`. -/
theorem exists_weight_poincare_cotangent_surj (E : ExactCuspStabilizer Γ L M_hi hL U hU hUL)
    (hg : 2 ≤ Module.finrank ℚ F) [U.FiniteIndex] (hL_ne : L ≠ ⊥) :
    ∃ (reps : Finset (PosSupport M_hi))
      (hreps : ∀ r ∈ reps, r.1 ∈ L ∧ NumberField.IsTotallyPositive r.1)
      (k_min : ℤ) (hk_min : 6 ≤ k_min),
      ∀ (k : ℤ) (hk : Even k) (hk_ge : k_min ≤ k),
        have hk6 : 6 ≤ k := by omega
        letI : Algebra ℂ (FormalRingQ0Lat L M_hi hL U hU hUL ℂ) :=
          (FormalRingQ0Lat.constHom ℂ).toAlgebra
        ∀ (E_k : HilbertHalfSpace F → ℂ) (hEk : ClassicalModularForm Γ k E_k)
          (hEk_unit : IsUnit (classicalModularFormQSeries E hk hEk)),
          (FormalRingQ0Lat.augIdeal ℂ).restrictScalars ℂ ≤
            Submodule.span ℂ
              (Set.range fun r : reps ↦
                classicalModularFormQSeries E hk
                  (classicalModularForm_poincareSeries E
                    (by rwa [card_infinitePlace_eq_finrank]) hk hk6
                    (hreps r.1 r.2).1 (hreps r.1 r.2).2) *
                  ((hEk_unit.unit⁻¹ : (FormalRingQ0Lat L M_hi hL U hU hUL ℂ)ˣ) : _)) ⊔
              ((FormalRingQ0Lat.augIdeal ℂ) ^ 2).restrictScalars ℂ := by
  classical
  have hg_card : 2 ≤ Fintype.card (InfinitePlace F) := by rwa [card_infinitePlace_eq_finrank]
  let Tℂ := FormalRingQ0Lat L M_hi hL U hU hUL ℂ
  let _ : Algebra ℂ Tℂ := (FormalRingQ0Lat.constHom ℂ).toAlgebra
  obtain ⟨C₂, _, hC₂⟩ := exists_posNormFiltration_le_pow_augIdeal hg hL_ne 2 (hL := hL) (hU := hU) (hUL := hUL)
  obtain ⟨reps₀, hreps₀_mem, hreps₀_uniq, hreps₀_cov⟩ := exists_unique_orbit_reps_lt U hU hUL C₂
  let reps : Finset (PosSupport M_hi) := reps₀.erase (PosSupport.zero M_hi)
  have hreps : ∀ r ∈ reps, r.1 ∈ L ∧ NumberField.IsTotallyPositive r.1 := fun r hr ↦ by
    have hr0 : r ∈ reps₀ := Finset.mem_of_mem_erase hr
    have hne : r ≠ PosSupport.zero M_hi := Finset.ne_of_mem_erase hr
    refine ⟨(hreps₀_mem r hr0).1, r.2.2.resolve_left fun h0 ↦ hne (Subtype.ext h0)⟩
  have htrunc (f : Tℂ) (hf : f ∈ FormalRingQ0Lat.augIdeal ℂ) :
      f - ∑ r : reps, (f.1.1.coeff r.1) •
        orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
          r.1 (hreps r.1 r.2).1 ∈ (FormalRingQ0Lat.augIdeal ℂ) ^ 2 := by
    have h1 := hC₂ ℂ (sub_truncation_mem_posNormFiltration hreps₀_mem hreps₀_uniq hreps₀_cov f)
    have hsum_eq : ∑ r ∈ reps₀.attach, FormalRingQ0Lat.constHom ℂ (f.1.1.coeff r.1) *
        orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
          r.1 (hreps₀_mem r.1 r.2).1 =
        ∑ r : reps, (f.1.1.coeff r.1) •
          orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
            r.1 (hreps r.1 r.2).1 := by
      let g_term (r : PosSupport M_hi) : Tℂ :=
        if hr : r ∈ reps₀ then FormalRingQ0Lat.constHom ℂ (f.1.1.coeff r) *
          orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
            r (hreps₀_mem r hr).1 else 0
      have hlhs : ∑ r ∈ reps₀.attach, FormalRingQ0Lat.constHom ℂ (f.1.1.coeff r.1) *
          orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
            r.1 (hreps₀_mem r.1 r.2).1 = ∑ r ∈ reps₀, g_term r := by
        rw [← Finset.sum_attach reps₀ g_term]
        exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [g_term]; rw [dite_eq_left r.2]
      have hrhs : ∑ r : reps, (f.1.1.coeff r.1) •
          orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
            r.1 (hreps r.1 r.2).1 = ∑ r ∈ reps, g_term r := by
        rw [← Finset.sum_coe_sort reps g_term]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [g_term]; rw [dite_eq_left (Finset.mem_of_mem_erase r.2)]; rfl
      rw [hlhs, hrhs]
      by_cases hz : PosSupport.zero M_hi ∈ reps₀
      · have hzero_term : g_term (PosSupport.zero M_hi) = 0 := by
          dsimp only [g_term]; rw [dite_eq_left hz]
          have hf0 : f.1.1.coeff (PosSupport.zero M_hi) = 0 := hf
          rw [hf0, map_zero, zero_mul]
        rw [← Finset.add_sum_erase reps₀ g_term hz, hzero_term, zero_add]
      · dsimp only [reps]; rw [Finset.erase_eq_of_notMem hz]
    simpa only [← hsum_eq] using h1
  -- Exponential decay constants per representative in `reps`.
  choose C_r Y_r hCr_pos hYr_1 hdecay using fun r : reps ↦
    poincareSeries_qSeries_split_and_decay E hg_card (hreps r.1 r.2).1 (hreps r.1 r.2).2
  let P_q (k : ℤ) (hk : Even k) (hk6 : 6 ≤ k) (r : reps) : Tℂ :=
    classicalModularFormQSeries E hk
      (classicalModularForm_poincareSeries E hg_card hk hk6 (hreps r.1 r.2).1 (hreps r.1 r.2).2)
  let A_mat (k : ℤ) (hk : Even k) (hk6 : 6 ≤ k) : Matrix reps reps ℂ :=
    Matrix.of fun r₁ r₂ ↦ (P_q k hk hk6 r₁).1.1.coeff r₂.1
  let B_seq (m : ℕ) : Matrix reps reps ℂ :=
    A_mat (2 * (m + 3 : ℤ)) ⟨(m + 3 : ℤ), by ring⟩ (by omega)
  have hB_entry (r₁ r₂ : reps) :
      Tendsto (fun m : ℕ ↦ B_seq m r₁ r₂) atTop (𝓝 ((1 : Matrix reps reps ℂ) r₁ r₂)) := by
    let K_e : ℝ := C_r r₁ * Real.exp (2 * Real.pi * Y_r r₁ * ∑ w : InfinitePlace F, realEmb w r₂.1.1)
    have h1 : Tendsto (fun m : ℕ ↦ K_e * (2 : ℝ) ^ (-(2 * (m + 3 : ℤ) - 5 : ℤ))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun m : ℕ ↦ ((1 / 2 : ℝ) ^ (2 * m + 1))) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
      have heq : (fun m : ℕ ↦ K_e * (2 : ℝ) ^ (-(2 * (m + 3 : ℤ) - 5 : ℤ))) =
          fun m ↦ K_e * (1 / 2 : ℝ) ^ (2 * m + 1) := funext fun m ↦ by
        congr 1
        rw [show -(2 * (m + 3 : ℤ) - 5 : ℤ) = -((2 * m + 1 : ℕ) : ℤ) by push_cast; ring,
          _root_.zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [heq]; simpa using hsub.const_mul K_e
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h1)
    have horb_eq : (orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
        (hUL := hUL) r₁.1 (hreps r₁.1 r₁.2).1).1.1.coeff r₂.1 =
        (1 : Matrix reps reps ℂ) r₁ r₂ := by
      rw [coeff_orbitSumLat, Matrix.one_apply]
      by_cases heq : r₁ = r₂
      · subst heq; rw [ite_eq_left rfl, ite_eq_left ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩]
      · rw [ite_eq_right heq, ite_eq_right]
        rintro ⟨u, hu⟩
        exact heq (Subtype.ext (hreps₀_uniq r₁.1 (Finset.mem_of_mem_erase r₁.2)
          r₂.1 (Finset.mem_of_mem_erase r₂.2) ⟨u, hu⟩))
    have hdiff : B_seq m r₁ r₂ - (1 : Matrix reps reps ℂ) r₁ r₂ =
        (P_q (2 * (m + 3 : ℤ)) ⟨m + 3, by ring⟩ (by omega) r₁ -
          orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
            r₁.1 (hreps r₁.1 r₁.2).1).1.1.coeff r₂.1 := by
      rw [← horb_eq]; rfl
    rw [hdiff]
    exact (hdecay r₁ (2 * (m + 3 : ℤ)) ⟨m + 3, by ring⟩ (by omega)).2 r₂.1
  have hdet_tend : Tendsto (fun m : ℕ ↦ (B_seq m).det) atTop (𝓝 (1 : ℂ)) := by
    have hprod_t (σ : Equiv.Perm reps) :
        ∀ s : Finset reps, Tendsto (fun m : ℕ ↦ ∏ i ∈ s, B_seq m (σ i) i) atTop
          (𝓝 (∏ i ∈ s, (1 : Matrix reps reps ℂ) (σ i) i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hB_entry (σ a) a).mul ih
    have hterm_t (σ : Equiv.Perm reps) :
        Tendsto (fun m : ℕ ↦ (Equiv.Perm.sign σ : ℤ) • ∏ i : reps, B_seq m (σ i) i) atTop
          (𝓝 ((Equiv.Perm.sign σ : ℤ) • ∏ i : reps, (1 : Matrix reps reps ℂ) (σ i) i)) := by
      simp_rw [zsmul_eq_mul]
      exact (hprod_t σ Finset.univ).const_mul _
    have hsum_t : ∀ s : Finset (Equiv.Perm reps),
        Tendsto (fun m : ℕ ↦ ∑ σ ∈ s, (Equiv.Perm.sign σ : ℤ) • ∏ i : reps, B_seq m (σ i) i) atTop
          (𝓝 (∑ σ ∈ s, (Equiv.Perm.sign σ : ℤ) • ∏ i : reps, (1 : Matrix reps reps ℂ) (σ i) i)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_t a).add ih
    have h1 := hsum_t Finset.univ
    have heq_fn : (fun m : ℕ ↦ (B_seq m).det) =
        fun m ↦ ∑ σ : Equiv.Perm reps, (Equiv.Perm.sign σ : ℤ) • ∏ i : reps, B_seq m (σ i) i :=
      funext fun m ↦ Matrix.det_apply (B_seq m)
    have heq_1 : (1 : ℂ) = ∑ σ : Equiv.Perm reps,
        (Equiv.Perm.sign σ : ℤ) • ∏ i : reps, (1 : Matrix reps reps ℂ) (σ i) i :=
      Matrix.det_one.symm.trans (Matrix.det_apply (1 : Matrix reps reps ℂ))
    rwa [heq_fn, heq_1]
  have hne_ev : ∀ᶠ m : ℕ in atTop, (B_seq m).det ≠ 0 :=
    hdet_tend.eventually (isOpen_ne.mem_nhds one_ne_zero)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp hne_ev
  refine ⟨reps, hreps, 2 * (m₀ + 3 : ℤ), by omega, fun k hk hk_ge ↦ ?_⟩
  intro hk6 E_k hEk hEk_unit
  let _ : Algebra ℂ Tℂ := (FormalRingQ0Lat.constHom ℂ).toAlgebra
  have hdet_ne : (A_mat k hk hk6).det ≠ 0 := by
    have ⟨t, ht⟩ := hk
    let m : ℕ := (t - 3).toNat
    have hm_ge : m₀ ≤ m := by omega
    have hk_eq : k = 2 * (m + 3 : ℤ) := by omega
    have hA_eq : A_mat k hk hk6 = B_seq m := by
      ext r₁ r₂; dsimp only [A_mat, B_seq, Matrix.of_apply, P_q]
      have hgen : ∀ (k₁ k₂ : ℤ) (h1 : Even k₁) (h2 : Even k₂) (hk1 : 6 ≤ k₁) (hk2 : 6 ≤ k₂),
          k₁ = k₂ → (classicalModularFormQSeries E h1 (classicalModularForm_poincareSeries E hg_card
            h1 hk1 (hreps r₁.1 r₁.2).1 (hreps r₁.1 r₁.2).2)).1.1.coeff r₂.1 =
          (classicalModularFormQSeries E h2 (classicalModularForm_poincareSeries E hg_card
            h2 hk2 (hreps r₁.1 r₁.2).1 (hreps r₁.1 r₁.2).2)).1.1.coeff r₂.1 := by
        rintro _ _ _ _ _ _ rfl; rfl
      exact hgen k (2 * (m + 3 : ℤ)) hk ⟨m + 3, by ring⟩ hk6 (by omega) hk_eq
    rw [hA_eq]; exact hm₀ m hm_ge
  have hA_unit : IsUnit (A_mat k hk hk6).det := isUnit_iff_ne_zero.mpr hdet_ne
  let B_inv : Matrix reps reps ℂ := (A_mat k hk hk6)⁻¹
  have hBA : B_inv * A_mat k hk hk6 = 1 := Matrix.nonsing_inv_mul _ hA_unit
  let p_rat (r : reps) : Tℂ := P_q k hk hk6 r * ((hEk_unit.unit⁻¹ : Tℂˣ) : Tℂ)
  let S : Submodule ℂ Tℂ := Submodule.span ℂ (Set.range p_rat) ⊔
    ((FormalRingQ0Lat.augIdeal ℂ) ^ 2).restrictScalars ℂ
  have hP_mem_S (r : reps) : P_q k hk hk6 r ∈ S := by
    have hP_aug : P_q k hk hk6 r ∈ FormalRingQ0Lat.augIdeal ℂ := (hdecay r k hk hk6).1
    have hdiff := mul_inv_sub_smul_mem_augIdeal_sq hP_aug hEk_unit
    have h1 : (FormalRingQ0Lat.constCoeffHom ℂ (classicalModularFormQSeries E hk hEk)) • p_rat r ∈
        Submodule.span ℂ (Set.range p_rat) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    rw [show P_q k hk hk6 r =
        (FormalRingQ0Lat.constCoeffHom ℂ (classicalModularFormQSeries E hk hEk)) • p_rat r -
        ((FormalRingQ0Lat.constCoeffHom ℂ (classicalModularFormQSeries E hk hEk)) • p_rat r -
          P_q k hk hk6 r) by ring]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right hdiff)
  have horb_mem_S (r₀ : reps) :
      orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
        r₀.1 (hreps r₀.1 r₀.2).1 ∈ S := by
    have hlin_comb : ∑ r₁ : reps, B_inv r₀ r₁ • P_q k hk hk6 r₁ -
        orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
          r₀.1 (hreps r₀.1 r₀.2).1 =
        ∑ r₁ : reps, B_inv r₀ r₁ • (P_q k hk hk6 r₁ -
          ∑ r₂ : reps, (A_mat k hk hk6 r₁ r₂) •
            orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
              r₂.1 (hreps r₂.1 r₂.2).1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      congr 1
      rw [Finset.sum_comm]
      have hinner (r₂ : reps) :
          ∑ r₁ : reps, (B_inv r₀ r₁ * A_mat k hk hk6 r₁ r₂) •
            orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
              r₂.1 (hreps r₂.1 r₂.2).1 =
          (1 : Matrix reps reps ℂ) r₀ r₂ •
            orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
              r₂.1 (hreps r₂.1 r₂.2).1 := by
        rw [← Finset.sum_smul]
        congr 1
        simpa [Matrix.mul_apply] using congrFun (congrFun hBA r₀) r₂
      simp_rw [hinner, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ r₀)]
    have hrem_sq : ∑ r₁ : reps, B_inv r₀ r₁ • P_q k hk hk6 r₁ -
        orbitSumLat ℂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
          r₀.1 (hreps r₀.1 r₀.2).1 ∈ (FormalRingQ0Lat.augIdeal ℂ) ^ 2 := by
      rw [hlin_comb]
      refine Ideal.sum_mem _ fun r₁ _ ↦ ?_
      exact Ideal.mul_mem_left _ _ (htrunc (P_q k hk hk6 r₁) (hdecay r₁ k hk hk6).1)
    rw [show orbitSumLat ℂ r₀.1 (hreps r₀.1 r₀.2).1 =
        ∑ r₁ : reps, B_inv r₀ r₁ • P_q k hk hk6 r₁ -
        (∑ r₁ : reps, B_inv r₀ r₁ • P_q k hk hk6 r₁ - orbitSumLat ℂ r₀.1 (hreps r₀.1 r₀.2).1) by ring]
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun r₁ _ ↦ Submodule.smul_mem _ _ (hP_mem_S r₁))
      (Submodule.mem_sup_right hrem_sq)
  intro f hf
  have htr := htrunc f hf
  rw [show f = (∑ r : reps, (f.1.1.coeff r.1) •
      orbitSumLat ℂ r.1 (hreps r.1 r.2).1) +
      (f - ∑ r : reps, (f.1.1.coeff r.1) • orbitSumLat ℂ r.1 (hreps r.1 r.2).1) by ring]
  exact Submodule.add_mem _ (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (horb_mem_S r))
    (Submodule.mem_sup_right htr)

end TangentSurj

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
