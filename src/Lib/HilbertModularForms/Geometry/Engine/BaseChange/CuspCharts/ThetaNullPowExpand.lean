module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormFiltration
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Lib.Speed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import TauCeti.RingTheory.Henselian.Basic

/-!
# Denominator Norm Bound, `FormalQSeries` Power Expansion, and Uniform Power Gap (`M2b`)

1. `rmAugNullDenomQSeries_inv_support`: every nonzero exponent of `(θ_0^{4·2^g})⁻¹` has norm
   `≥ ((n/2)^g) * N(e)`.
2. `coeff_pow_eq_sum`: exact finset-sum expansion of `(f ^ D).coeff ν` over `D`-tuples in
   `PosSupport M`.
3. `thetaPowerGap`, `one_lt_thetaPowerGap`, `thetaPowerGap_le_four`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section PowExpand

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every nonzero exponent of `(rmAugNullDenomQSeries)⁻¹` has norm `≥ ((n/2)^g) * N(e)`. -/
theorem rmAugNullDenomQSeries_inv_support
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r_big : ℕ} (hn : Odd n) (hr_big : Odd r_big) {R : Type*} [CommRing R] (ζ : Rˣ)
    (ν : PosSupport (rmAugQLattice P he hn hr_big)) (hν : ν ≠ PosSupport.zero _)
    (hcoeff : (↑((isUnit_rmAugNullDenomQSeries P he hn hr_big ζ).unit⁻¹) :
      FormalQSeries F (rmAugQLattice P he hn hr_big) R).coeff ν ≠ 0) :
    ((n : ℝ) / 2) ^ Fintype.card (InfinitePlace F) *
        (∏ w : InfinitePlace F, realEmb w e) ≤ posNormReal ν := by
  let c₀ : ℝ := ((n : ℝ) / 2) ^ Fintype.card (InfinitePlace F) *
    (∏ w : InfinitePlace F, realEmb w e)
  let M_aug := rmAugQLattice P he hn hr_big
  have hθ0_supp (μ : PosSupport M_aug) (hμ0 : μ ≠ PosSupport.zero M_aug)
      (hμc : (rmThetaQLatticeToAug P he hn hr_big R
        (rmLevelThetaNullQSeries P he hn hr_big 0 ζ)).coeff μ ≠ 0) : c₀ ≤ posNormReal μ := by
    dsimp only [rmThetaQLatticeToAug, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk] at hμc
    by_cases hmem : μ.1 ∈ (rmThetaQLattice P he.2.1
        (mul_ne_zero (mul_ne_zero hr_big.pos.ne' hr_big.pos.ne') hn.pos.ne') : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left hmem] at hμc
      have hne_emp : (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r_big) 0 μ.1).toFinset.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hμc (by change ∑ x ∈ _, _ = 0; rw [hemp, Finset.sum_empty])
      obtain ⟨x, hx⟩ := hne_emp; rw [Set.Finite.mem_toFinset] at hx
      have hu0 : rmLevelU0 P e (r_big * r_big * n) 0 = 0 := by simp [rmLevelU0]
      change ((n : F) / 2) * e * ((x : F) + (r_big : F) * rmLevelU0 P e _ 0) ^ 2 = μ.1 at hx
      rw [hu0, mul_zero, add_zero] at hx
      have hx0 : x ≠ 0 := fun h0 ↦ hμ0 (Subtype.ext (by rw [← hx, h0]; simp [PosSupport.zero]))
      have hNx : (1 : ℝ) ≤ (Algebra.norm ℤ x : ℝ) ^ 2 := by
        have hNz : Algebra.norm ℤ x ≠ 0 := fun h0 ↦ hx0 ((Algebra.norm_eq_zero_iff (R := ℤ)).mp h0)
        have habs : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs hNz
        exact_mod_cast (by nlinarith [sq_abs (Algebra.norm ℤ x)] : (1 : ℤ) ≤ (Algebra.norm ℤ x) ^ 2)
      have hμ_norm : posNormReal μ = c₀ * (Algebra.norm ℤ x : ℝ) ^ 2 := by
        rw [posNormReal, ← hx]
        simp_rw [map_mul, map_div₀, map_natCast, map_ofNat, map_pow, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.prod_pow]
        have hpx : ∏ w : InfinitePlace F, realEmb w (x : F) = (Algebra.norm ℤ x : ℝ) := by
          rw [prod_realEmb_eq_norm_real (x : F), ← Algebra.coe_norm_int x]; simp
        rw [hpx]; rfl
      have hc₀_nn : 0 ≤ c₀ := mul_nonneg (by positivity) (Finset.prod_nonneg fun w _ ↦
        (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w)).le)
      rw [hμ_norm]; nlinarith
    · rw [dite_eq_right hmem] at hμc; exact absurd rfl hμc
  have hpow_supp : ∀ (k : ℕ) (μ : PosSupport M_aug), μ ≠ PosSupport.zero M_aug →
      ((rmThetaQLatticeToAug P he hn hr_big R
        (rmLevelThetaNullQSeries P he hn hr_big 0 ζ)) ^ k).coeff μ ≠ 0 → c₀ ≤ posNormReal μ := by
    intro k; induction k with
    | zero => intro μ hμ0 hμc; rw [pow_zero] at hμc; exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h hμ0) hμc
    | succ k ih =>
      intro μ hμ0 hμc; rw [pow_succ] at hμc
      obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμc
      have hadd : PosSupport.add p.1 p.2 = μ := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
      have hge := posNormReal_add_ge p.1 p.2; rw [hadd] at hge
      by_cases hp1 : p.1 = PosSupport.zero M_aug
      · have hp2 : p.2 ≠ PosSupport.zero M_aug := fun h2 ↦ hμ0 (by rw [← hadd, hp1, h2]; ext; simp [PosSupport.add, PosSupport.zero])
        exact (hθ0_supp p.2 hp2 (right_ne_zero_of_mul hterm)).trans (by linarith [posNormReal_nonneg p.1])
      · exact (ih p.1 hp1 (left_ne_zero_of_mul hterm)).trans (by linarith [posNormReal_nonneg p.2])
  let D := rmAugNullDenomQSeries P he hn hr_big ζ
  let Dinv : FormalQSeries F M_aug R := ↑((isUnit_rmAugNullDenomQSeries P he hn hr_big ζ).unit⁻¹)
  have hD0 : D.coeff (PosSupport.zero M_aug) = 1 := by
    have h1 : FormalQSeries.constCoeffHom (rmThetaQLatticeToAug P he hn hr_big R
        (rmLevelThetaNullQSeries P he hn hr_big 0 ζ) ^ (4 * 2 ^ Module.finrank ℚ F)) = 1 := by
      rw [map_pow]
      change ((rmThetaQLatticeToAug P he hn hr_big R
        (rmLevelThetaNullQSeries P he hn hr_big 0 ζ)).coeff (PosSupport.zero _)) ^ _ = 1
      rw [rmThetaQLatticeToAug_constCoeff, rmLevelThetaNullQSeries_constCoeff_zero, one_pow]
    exact h1
  have hmul1 : (D * Dinv).coeff ν = 0 := by
    rw [(isUnit_rmAugNullDenomQSeries P he hn hr_big ζ).mul_val_inv]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hν
  change ∑ p ∈ posPairs M_aug ν, D.coeff p.1 * Dinv.coeff p.2 = 0 at hmul1
  have hmem0 : (PosSupport.zero M_aug, ν) ∈ posPairs M_aug ν :=
    FormalQSeries.mem_posPairs.mpr (zero_add ν.1)
  have hsplit := Finset.add_sum_erase (posPairs M_aug ν) (fun p ↦ D.coeff p.1 * Dinv.coeff p.2) hmem0
  rw [hD0, one_mul, hmul1] at hsplit
  have hsum_ne : ∑ p ∈ (posPairs M_aug ν).erase (PosSupport.zero M_aug, ν),
      D.coeff p.1 * Dinv.coeff p.2 ≠ 0 := fun h0 ↦ hcoeff (by rw [h0, add_zero] at hsplit; exact hsplit)
  obtain ⟨p, hp, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hadd : PosSupport.add p.1 p.2 = ν := Subtype.ext (FormalQSeries.mem_posPairs.mp (Finset.mem_of_mem_erase hp))
  have hp1_ne : p.1 ≠ PosSupport.zero M_aug := fun h1 ↦ Finset.ne_of_mem_erase hp (Prod.ext h1 (by
    have := congrArg Subtype.val hadd
    exact Subtype.ext (by simpa [PosSupport.add, h1, PosSupport.zero] using this)))
  have hge := posNormReal_add_ge p.1 p.2; rw [hadd] at hge
  exact (hpow_supp (4 * 2 ^ Module.finrank ℚ F) p.1 hp1_ne (left_ne_zero_of_mul hterm)).trans
    (by linarith [posNormReal_nonneg p.2])

omit [NumberField.IsTotallyReal F] in
private def posSupportSum {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} :
    ∀ {D : ℕ}, (Fin D → PosSupport M) → PosSupport M
  | 0, _ => PosSupport.zero M
  | _ + 1, t => PosSupport.add (posSupportSum (fun k ↦ t k.castSucc)) (t (Fin.last _))

omit [NumberField.IsTotallyReal F] in
private lemma posSupportSum_val {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} :
    ∀ {D : ℕ} (t : Fin D → PosSupport M), (posSupportSum t).1 = ∑ k : Fin D, (t k).1
  | 0, _ => by simp [posSupportSum, PosSupport.zero, Finset.univ_eq_empty]
  | D + 1, t => by
    rw [posSupportSum, Fin.sum_univ_castSucc]
    exact congrArg (· + (t (Fin.last D)).1) (posSupportSum_val _)

/-- Exact finset-sum expansion of `(f ^ D).coeff ν` over `D`-tuples in `PosSupport M`. -/
theorem coeff_pow_eq_sum {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (f : FormalQSeries F M R) : ∀ (D : ℕ) (ν : PosSupport M),
    ∃ S : Finset (Fin D → PosSupport M),
      (∀ t, t ∈ S ↔ ∑ k : Fin D, (t k).1 = ν.1) ∧
      (f ^ D).coeff ν = ∑ t ∈ S, ∏ k : Fin D, f.coeff (t k)
  | 0, ν => by
    by_cases h0 : ν = PosSupport.zero M
    · refine ⟨{Fin.elim0}, fun t ↦ ?_, ?_⟩
      · simp only [Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty, h0, PosSupport.zero,
          Subsingleton.elim t Fin.elim0]
      · rw [pow_zero, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty]
        exact ite_eq_left_iff.mpr fun h ↦ absurd h0 h
    · refine ⟨∅, fun t ↦ ?_, ?_⟩
      · simp only [Finset.notMem_empty, Finset.univ_eq_empty, Finset.sum_empty, false_iff]
        exact fun h ↦ h0 (Subtype.ext h.symm)
      · rw [pow_zero, Finset.sum_empty]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h h0
  | D + 1, ν => by
    let sub (p : PosSupport M × PosSupport M) := (coeff_pow_eq_sum f D p.1).choose
    have hsub (p : PosSupport M × PosSupport M) := (coeff_pow_eq_sum f D p.1).choose_spec
    let S' : Finset (Fin (D + 1) → PosSupport M) :=
      (posPairs M ν).biUnion fun p ↦ (sub p).image fun t ↦ Fin.snoc t p.2
    refine ⟨S', fun t' ↦ ?_, ?_⟩
    · constructor
      · intro ht'
        obtain ⟨p, hp, hmem⟩ := Finset.mem_biUnion.mp ht'
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hmem
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [((hsub p).1 t).mp ht, FormalQSeries.mem_posPairs.mp hp]
      · intro hsum
        let p : PosSupport M × PosSupport M :=
          (posSupportSum (fun k : Fin D ↦ t' k.castSucc), t' (Fin.last D))
        have hp : p ∈ posPairs M ν := FormalQSeries.mem_posPairs.mpr (by
          dsimp only [p]
          rw [posSupportSum_val, ← Fin.sum_univ_castSucc (f := fun k ↦ (t' k).1)]; exact hsum)
        refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨fun k ↦ t' k.castSucc,
          ((hsub p).1 _).mpr (posSupportSum_val _).symm, ?_⟩⟩
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [p]
    · rw [pow_succ]
      change ∑ p ∈ posPairs M ν, (f ^ D).coeff p.1 * f.coeff p.2 = _
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [(hsub p).2, Finset.sum_mul, Finset.sum_image]
        · refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        · intro t₁ _ t₂ _ heq; funext k; simpa using congrFun heq k.castSucc
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro t' h1 h2
        obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp h2
        have h2eq : p₁.2 = p₂.2 := by simpa using congrFun heq.symm (Fin.last D)
        have hteq : t₁ = t₂ := funext fun k ↦ by simpa using congrFun heq.symm k.castSucc
        have h1eq : p₁.1 = p₂.1 := Subtype.ext (by
          rw [← ((hsub p₁).1 t₁).mp ht₁, hteq, ((hsub p₂).1 t₂).mp ht₂])
        exact hne (Prod.ext h1eq h2eq)

/-- Uniform multiplicative gap `r_gap > 1` for the `(4·2^g)`-th power of shifted theta-nulls,
depending ONLY on `(F, c_U)`. -/
def thetaPowerGap (c_U : ℝ) : ℝ :=
  let g : ℕ := Fintype.card (InfinitePlace F)
  let D : ℝ := (4 * 2 ^ Module.finrank ℚ F : ℕ)
  min ((1 + ((4 : ℝ) ^ (1 / (g : ℝ)) - 1) / D) ^ g)
      ((1 + 2 * ((1 + c_U / 2) ^ (1 / (2 * (g : ℝ))) - 1) / D) ^ g)

theorem one_lt_thetaPowerGap {c_U : ℝ} (hcU : 0 < c_U) : 1 < thetaPowerGap (F := F) c_U := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos_nat : 0 < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos_nat
  have hD_pos : (0 : ℝ) < (4 * 2 ^ Module.finrank ℚ F : ℕ) := by positivity
  refine lt_min ?_ ?_
  · have h4 : (1 : ℝ) < (4 : ℝ) ^ (1 / (g : ℝ)) := Real.one_lt_rpow (by norm_num) (by positivity)
    exact one_lt_pow₀ (by have := div_pos (sub_pos.mpr h4) hD_pos; linarith) hg_pos_nat.ne'
  · have hc : (1 : ℝ) < (1 + c_U / 2) ^ (1 / (2 * (g : ℝ))) :=
      Real.one_lt_rpow (by linarith) (by positivity)
    exact one_lt_pow₀ (by have := div_pos (mul_pos two_pos (sub_pos.mpr hc)) hD_pos; linarith)
      hg_pos_nat.ne'

theorem thetaPowerGap_le_four (c_U : ℝ) : thetaPowerGap (F := F) c_U ≤ 4 := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos_nat : 0 < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos_nat
  have hD_ge1 : (1 : ℝ) ≤ (4 * 2 ^ Module.finrank ℚ F : ℕ) := by
    have : 1 ≤ 4 * 2 ^ Module.finrank ℚ F := by
      have := Nat.one_le_two_pow (n := Module.finrank ℚ F); omega
    exact_mod_cast this
  refine (min_le_left _ _).trans ?_
  have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ (1 / (g : ℝ)) :=
    (Real.one_lt_rpow (by norm_num) (by positivity)).le
  have hdiv_nn : 0 ≤ ((4 : ℝ) ^ (1 / (g : ℝ)) - 1) / (4 * 2 ^ Module.finrank ℚ F : ℕ) :=
    div_nonneg (sub_nonneg.mpr h4) (by linarith)
  have hbase : 1 + ((4 : ℝ) ^ (1 / (g : ℝ)) - 1) / (4 * 2 ^ Module.finrank ℚ F : ℕ) ≤
      (4 : ℝ) ^ (1 / (g : ℝ)) := by
    have hdiv : ((4 : ℝ) ^ (1 / (g : ℝ)) - 1) / (4 * 2 ^ Module.finrank ℚ F : ℕ) ≤
        (4 : ℝ) ^ (1 / (g : ℝ)) - 1 := div_le_self (sub_nonneg.mpr h4) hD_ge1
    linarith
  have hpow := pow_le_pow_left₀ (by linarith) hbase g
  rw [← Real.rpow_natCast ((4 : ℝ) ^ (1 / (g : ℝ))), ← Real.rpow_mul (by norm_num),
    one_div_mul_cancel hg_pos.ne', Real.rpow_one] at hpow
  exact hpow

end PowExpand

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
