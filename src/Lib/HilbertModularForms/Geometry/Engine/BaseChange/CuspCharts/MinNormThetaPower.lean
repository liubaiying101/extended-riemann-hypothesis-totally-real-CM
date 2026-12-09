module

public import Lib.HilbertModularForms.Analytic.HalfSpace
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormFiltration
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Minimum-Norm Theta-Power Inequalities & Cofactor Lemmas (`M2a`)

Provides the arithmetic and analytic inequalities powering the zero-toroidal proof of `hint`:
1. `exists_cofactor_norm`, `isUnit_iff_norm_sq_eq_one`, `coprime_norm_one_add_mul`,
   `exists_pos_nat_mul_mem_ringOfIntegers`.
2. `minkowski_prod_sum_ge`: Minkowski `1/g`-th root superadditivity.
3. `prod_one_add_unit_ge`: `2^g * (1 + c_U) ≤ ∏ w, (1 + σ_w(u))` for `u ∈ U \ {1}`, giving a
   uniform cross-term multiplicative norm gap independent of `a_j` and level `M`.
4. `minNorm_shift_quadExp`: for odd `M₁ ≥ 3`, totally positive `a : 𝓞 F`, and
   `s = a / (M₁ · N(a))`, classifies `N((x + s)^2)` over `x ∈ 𝓞 F` with uniqueness.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section RingOfIntegersNorm

variable {F : Type} [Field F] [NumberField F]

/-- Every `a : 𝓞 F` admits a cofactor `a_cof : 𝓞 F` with `a * a_cof = Algebra.norm ℤ a`. -/
theorem exists_cofactor_norm (a : 𝓞 F) :
    ∃ a_cof : 𝓞 F, a * a_cof = (Algebra.norm ℤ a : 𝓞 F) := by
  let B := Module.Free.chooseBasis ℤ (𝓞 F)
  let M := Algebra.leftMulMatrix B a
  let v1 := B.repr (1 : 𝓞 F)
  let acof : 𝓞 F := B.repr.symm (Finsupp.equivFunOnFinite.symm (M.adjugate.mulVec v1))
  refine ⟨acof, B.repr.injective (Finsupp.ext fun i ↦ ?_)⟩
  have hmulVec : (M.mulVec (M.adjugate.mulVec v1)) i = (Algebra.norm ℤ a) * v1 i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, Algebra.norm_eq_matrix_det B]
  have hL : B.repr (a * acof) i = (M.mulVec (M.adjugate.mulVec v1)) i := by
    change (B.repr (Algebra.lmul ℤ (𝓞 F) a acof)) i = _
    have hM : M = LinearMap.toMatrix B B (Algebra.lmul ℤ (𝓞 F) a) := Algebra.leftMulMatrix_apply B a
    have hrep := LinearMap.toMatrix_mulVec_repr B B (Algebra.lmul ℤ (𝓞 F) a) acof
    simpa [hM, acof] using (congrFun hrep i).symm
  have hR : B.repr (Algebra.norm ℤ a : 𝓞 F) i = (Algebra.norm ℤ a) * v1 i := by
    rw [← zsmul_one, map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hL, hR, hmulVec]

/-- An integer `a : 𝓞 F` is a unit iff `(Algebra.norm ℤ a)^2 = 1`. -/
theorem isUnit_iff_norm_sq_eq_one (a : 𝓞 F) :
    IsUnit a ↔ (Algebra.norm ℤ a) ^ 2 = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : Algebra.norm ℤ (u : 𝓞 F) * Algebra.norm ℤ ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    have habs : |Algebra.norm ℤ (u : 𝓞 F)| * |Algebra.norm ℤ ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)| = 1 := by
      rw [← abs_mul, h1, abs_one]
    have hpos1 : 0 < |Algebra.norm ℤ (u : 𝓞 F)| := by
      by_contra h0; rw [le_antisymm (not_lt.mp h0) (abs_nonneg _), zero_mul] at habs; norm_num at habs
    have hpos2 : 0 < |Algebra.norm ℤ ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F)| := by
      by_contra h0; rw [le_antisymm (not_lt.mp h0) (abs_nonneg _), mul_zero] at habs; norm_num at habs
    have h2 : |Algebra.norm ℤ (u : 𝓞 F)| = 1 := by nlinarith
    nlinarith [sq_abs (Algebra.norm ℤ (u : 𝓞 F))]
  · intro hsq
    obtain ⟨acof, hacof⟩ := exists_cofactor_norm a
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · rw [h1, Int.cast_one] at hacof
      exact isUnit_iff_exists_inv.mpr ⟨acof, hacof⟩
    · rw [hm1, Int.cast_neg, Int.cast_one] at hacof
      exact isUnit_iff_exists_inv.mpr ⟨-acof, by rw [mul_neg, hacof, neg_neg]⟩

/-- If `a ≡ 1 (mod D · 𝓞 F)` in `𝓞 F`, then `Algebra.norm ℤ a ≡ 1 (mod D)`, hence
`Nat.Coprime (Algebra.norm ℤ a).natAbs D`. -/
theorem coprime_norm_one_add_mul (D : ℕ) (c : 𝓞 F) :
    Nat.Coprime (Algebra.norm ℤ ((1 : 𝓞 F) + (D : 𝓞 F) * c)).natAbs D := by
  let a : 𝓞 F := 1 + (D : 𝓞 F) * c
  let B := Module.Free.chooseBasis ℤ (𝓞 F)
  let M := Algebra.leftMulMatrix B a
  have hmod : ((Algebra.norm ℤ a : ℤ) : ZMod D) = 1 := by
    rw [Algebra.norm_eq_matrix_det B]
    change (Int.castRingHom (ZMod D)) M.det = 1
    rw [RingHom.map_det]
    have hM1 : (Int.castRingHom (ZMod D)).mapMatrix M = 1 := by
      ext i j
      simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply,
        Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
      rw [show Algebra.lmul ℤ (𝓞 F) a (B j) = B j + (D : ℤ) • (c * B j) by simp [a, mul_assoc, zsmul_eq_mul],
        map_add, map_zsmul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, B.repr_self, Finsupp.single_apply]
      simp only [map_add, map_mul, eq_intCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [hM1, Matrix.det_one]
  obtain ⟨q, hq⟩ : (D : ℤ) ∣ Algebra.norm ℤ a - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, Int.cast_one, sub_self]
  have hcopZ : IsCoprime (Algebra.norm ℤ a) (D : ℤ) := ⟨1, -q, by linarith⟩
  exact Int.isCoprime_iff_nat_coprime.mp hcopZ

/-- Every `x : F` admits a positive integer denominator `m : ℕ` with `m * x ∈ 𝓞 F`. -/
theorem exists_pos_nat_mul_mem_ringOfIntegers (x : F) :
    ∃ (m : ℕ) (b : 𝓞 F), 0 < m ∧ (b : F) = (m : F) * x := by
  obtain ⟨n, d, hd, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hNd0 : Algebra.norm ℤ d ≠ 0 := fun h0 ↦ hd0 ((Algebra.norm_eq_zero_iff (R := ℤ)).mp h0)
  obtain ⟨dcof, hdcof⟩ := exists_cofactor_norm d
  let m : ℕ := (Algebra.norm ℤ d).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hNd0
  have hd_neF : (d : F) ≠ 0 := by exact_mod_cast hd0
  have hcastF : (d : F) * (dcof : F) = (Algebra.norm ℤ d : F) := by
    simpa [map_mul] using congrArg (algebraMap (𝓞 F) F) hdcof
  rcases Int.natAbs_eq (Algebra.norm ℤ d) with hpos | hneg
  · refine ⟨m, n * dcof, hm_pos, ?_⟩
    rw [← hx]
    have hNdF : (d : F) * (dcof : F) = (m : F) := by
      have hpos' : Algebra.norm ℤ d = (m : ℤ) := hpos
      rw [hcastF]; exact_mod_cast hpos'
    change (n : F) * (dcof : F) = (m : F) * ((n : F) / (d : F))
    rw [← hNdF]; field_simp [hd_neF]
  · refine ⟨m, -(n * dcof), hm_pos, ?_⟩
    rw [← hx]
    have hNdF : (m : F) = -((d : F) * (dcof : F)) := by
      have hnegF : (Algebra.norm ℤ d : F) = -(m : F) := by
        have : (Algebra.norm ℤ d : ℤ) = -(m : ℤ) := by omega
        exact_mod_cast this
      rw [hcastF, hnegF, neg_neg]
    change -((n : F) * (dcof : F)) = (m : F) * ((n : F) / (d : F))
    rw [hNdF]; field_simp [hd_neF]

end RingOfIntegersNorm

section MinkowskiAndUnitGap

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma finset_prod_rpow' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Minkowski `1/g`-th root superadditivity (`M2a`):**
For any nonempty finite index set `s` and positive vectors `a : ι → InfinitePlace F → ℝ_{>0}`,
`∑ i ∈ s, (∏ w, a i w)^(1/g) ≤ (∏ w, ∑ i ∈ s, a i w)^(1/g)`. -/
theorem minkowski_prod_sum_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → InfinitePlace F → ℝ) (ha : ∀ i ∈ s, ∀ w : InfinitePlace F, 0 < a i w) :
    ∑ i ∈ s, (∏ w : InfinitePlace F, a i w) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) ≤
      (∏ w : InfinitePlace F, ∑ i ∈ s, a i w) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (0 : ℝ) < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  let S (w : InfinitePlace F) : ℝ := ∑ i ∈ s, a i w
  have hS_pos (w : InfinitePlace F) : 0 < S w := Finset.sum_pos (fun i hi ↦ ha i hi w) hs
  let P : ℝ := ∏ w : InfinitePlace F, S w
  have hP_pos : 0 < P := Finset.prod_pos fun w _ ↦ hS_pos w
  have hPg_pos : 0 < P ^ (1 / (g : ℝ)) := Real.rpow_pos_of_pos hP_pos _
  have hterm (i : ι) (hi : i ∈ s) :
      (∏ w : InfinitePlace F, a i w) ^ (1 / (g : ℝ)) / P ^ (1 / (g : ℝ)) ≤
        (1 / (g : ℝ)) * ∑ w : InfinitePlace F, a i w / S w := by
    have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : InfinitePlace F ↦ (1 : ℝ) / g) (fun w ↦ a i w / S w)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, g, hg_pos.ne'])
      (fun w _ ↦ (div_pos (ha i hi w) (hS_pos w)).le)
    rw [← finset_prod_rpow' _ _ _ (fun w _ ↦ (div_pos (ha i hi w) (hS_pos w)).le),
      Finset.prod_div_distrib, Real.div_rpow (Finset.prod_nonneg fun w _ ↦ (ha i hi w).le)
        hP_pos.le, ← Finset.mul_sum] at ham
    exact ham
  have hsum : (∑ i ∈ s, (∏ w : InfinitePlace F, a i w) ^ (1 / (g : ℝ))) / P ^ (1 / (g : ℝ)) ≤ 1 := by
    rw [Finset.sum_div]
    calc ∑ i ∈ s, (∏ w : InfinitePlace F, a i w) ^ (1 / (g : ℝ)) / P ^ (1 / (g : ℝ))
        ≤ ∑ i ∈ s, (1 / (g : ℝ)) * ∑ w : InfinitePlace F, a i w / S w :=
          Finset.sum_le_sum fun i hi ↦ hterm i hi
      _ = (1 / (g : ℝ)) * ∑ w : InfinitePlace F, ∑ i ∈ s, a i w / S w := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (1 / (g : ℝ)) * ∑ w : InfinitePlace F, (1 : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.sum_div, div_self (hS_pos w).ne']
      _ = 1 := by simp [Finset.sum_const, g, hg_pos.ne']
  exact (div_le_one hPg_pos).mp hsum

private lemma prod_one_add_ge {ι : Type*} (s : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i) :
    1 + ∑ i ∈ s, b i ≤ ∏ i ∈ s, (1 + b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hba : 0 ≤ b a := hb a (Finset.mem_insert_self a s)
    have hih := ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Uniform unit cross-term norm bound (`M2a`):**
If `u ∈ U \ {1}` where `U ≤ (𝓞 F)ˣ_+` has trace gap `c_U > 0` (`∀ v ∈ U, v ≠ 1 → g + c_U ≤ Tr(v)`),
then `(2^g)^2 * (1 + c_U / 2) ≤ (∏ w, (1 + σ_w(u)))^2` (and hence `2^g * √(1 + c_U / 2) ≤ ∏ w, (1 + σ_w(u))`). -/
theorem prod_one_add_unit_ge (U : Subgroup (𝓞 F)ˣ)
    (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    {c_U : ℝ} (hcU : ∀ v ∈ U, v ≠ 1 → (Fintype.card (InfinitePlace F) : ℝ) + c_U ≤
      ∑ w : InfinitePlace F, realEmb w ((v : 𝓞 F) : F))
    {u : (𝓞 F)ˣ} (hu : u ∈ U) (hu1 : u ≠ 1) :
    (2 : ℝ) ^ Fintype.card (InfinitePlace F) * Real.sqrt (1 + c_U / 2) ≤
      ∏ w : InfinitePlace F, (1 + realEmb w ((u : 𝓞 F) : F)) := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hu_pos (w : InfinitePlace F) : 0 < realEmb w ((u : 𝓞 F) : F) :=
    NumberField.isTotallyPositive_iff.mp
      (NumberField.mem_totallyPositiveIntegerUnits.mp (hU hu)) w (IsTotallyReal.isReal w)
  have hu_inv_emb (w : InfinitePlace F) :
      realEmb w (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = (realEmb w ((u : 𝓞 F) : F))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by
      rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one])
  let b (w : InfinitePlace F) : ℝ :=
    (realEmb w ((u : 𝓞 F) : F) + realEmb w (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) - 2) / 4
  have hb_nn (w : InfinitePlace F) : 0 ≤ b w := by
    dsimp only [b]; rw [hu_inv_emb w]
    have hpos := hu_pos w
    have h1 : 0 ≤ (realEmb w ((u : 𝓞 F) : F) - 1) ^ 2 / (4 * realEmb w ((u : 𝓞 F) : F)) := by positivity
    exact h1.trans_eq (by field_simp [hpos.ne']; ring)
  have hfac (w : InfinitePlace F) :
      (1 + realEmb w ((u : 𝓞 F) : F)) ^ 2 / (4 * realEmb w ((u : 𝓞 F) : F)) = 1 + b w := by
    dsimp only [b]; rw [hu_inv_emb w]; field_simp [(hu_pos w).ne']; ring
  have hquot : ((∏ w : InfinitePlace F, (1 + realEmb w ((u : 𝓞 F) : F))) / (2 : ℝ) ^ g) ^ 2 =
      ∏ w : InfinitePlace F, (1 + b w) := by
    rw [div_pow, ← Finset.prod_pow, show ((2 : ℝ) ^ g) ^ 2 = (4 : ℝ) ^ g by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      show (4 : ℝ) ^ g = (∏ _ : InfinitePlace F, (4 : ℝ)) * (∏ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F)) by
        rw [prod_realEmb_totPosUnit_eq_one (hU hu), mul_one, Finset.prod_const]; rfl,
      ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ hfac w
  have hsum_b : c_U / 2 ≤ ∑ w : InfinitePlace F, b w := by
    simp_rw [b, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 := hcU u hu hu1
    have h2 := hcU u⁻¹ (inv_mem hu) (inv_ne_one.mpr hu1)
    change c_U / 2 ≤ ((∑ w : InfinitePlace F, realEmb w ((u : 𝓞 F) : F)) +
      (∑ w : InfinitePlace F, realEmb w (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) - (g : ℝ) * 2) / 4
    linarith
  have hsq_ge : 1 + c_U / 2 ≤
      ((∏ w : InfinitePlace F, (1 + realEmb w ((u : 𝓞 F) : F))) / (2 : ℝ) ^ g) ^ 2 := by
    rw [hquot]
    exact (by linarith : 1 + c_U / 2 ≤ 1 + ∑ w : InfinitePlace F, b w).trans
      (prod_one_add_ge Finset.univ b fun w _ ↦ hb_nn w)
  have h2g : (0 : ℝ) < (2 : ℝ) ^ g := by positivity
  have hP_nn : 0 ≤ (∏ w : InfinitePlace F, (1 + realEmb w ((u : 𝓞 F) : F))) / (2 : ℝ) ^ g :=
    div_nonneg (Finset.prod_nonneg fun w _ ↦ by linarith [hu_pos w]) h2g.le
  have hge : Real.sqrt (1 + c_U / 2) ≤
      (∏ w : InfinitePlace F, (1 + realEmb w ((u : 𝓞 F) : F))) / (2 : ℝ) ^ g := by
    rw [← Real.sqrt_sq hP_nn]; exact Real.sqrt_le_sqrt hsq_ge
  rw [le_div_iff₀ h2g, mul_comm] at hge
  exact hge

end MinkowskiAndUnitGap

section MinNormShift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma prod_realEmb_int_eq_norm (a : 𝓞 F) :
    ∏ w : InfinitePlace F, realEmb w (a : F) = (Algebra.norm ℤ a : ℝ) := by
  rw [prod_realEmb_eq_norm_real (a : F), ← Algebra.coe_norm_int a]
  simp

/-- **Minimum-norm shifted-square lemma (`M2a`):**
For odd `M₁ ≥ 3`, totally positive `a : 𝓞 F` with cofactor `a * a_cof = Algebra.norm ℤ a`,
and `s := a / (M₁ · N(a))`:
1. For every `x : 𝓞 F`, `y := 1 + M₁ · a_cof · x ∈ 𝓞 F` is nonzero and `x + s = s · y`.
2. `N((x + s)^2) = N(s)^2 · (Algebra.norm ℤ y)^2`: equals `N(s)^2` iff `IsUnit y`, and
   `≥ 4 · N(s)^2` otherwise.
3. Uniqueness: `(x₁ + s)^2 = (x₂ + s)^2 → x₁ = x₂` (using `Odd M₁`). -/
theorem minNorm_shift_quadExp (M₁ : ℕ) (hM₁_odd : Odd M₁) (hM₁_ge : 3 ≤ M₁)
    (a a_cof : 𝓞 F) (ha : NumberField.IsTotallyPositive (a : F))
    (hacof : a * a_cof = (Algebra.norm ℤ a : 𝓞 F)) :
    let s : F := (a : F) / ((M₁ : F) * (Algebra.norm ℤ a : F))
    NumberField.IsTotallyPositive s ∧
    (∀ x : 𝓞 F,
      let y : 𝓞 F := 1 + (M₁ : 𝓞 F) * a_cof * x
      y ≠ 0 ∧ (x : F) + s = s * (y : F) ∧
      ∏ w : InfinitePlace F, realEmb w (((x : F) + s) ^ 2) =
        (∏ w : InfinitePlace F, realEmb w (s ^ 2)) * ((Algebra.norm ℤ y : ℝ) ^ 2) ∧
      (IsUnit y → ∏ w : InfinitePlace F, realEmb w (((x : F) + s) ^ 2) =
        ∏ w : InfinitePlace F, realEmb w (s ^ 2)) ∧
      (¬ IsUnit y → 4 * ∏ w : InfinitePlace F, realEmb w (s ^ 2) ≤
        ∏ w : InfinitePlace F, realEmb w (((x : F) + s) ^ 2))) ∧
    (∀ x₁ x₂ : 𝓞 F, ((x₁ : F) + s) ^ 2 = ((x₂ : F) + s) ^ 2 → x₁ = x₂) := by
  intro s
  have hM₁_pos : 0 < M₁ := by omega
  have hNa_pos_R : (0 : ℝ) < (Algebra.norm ℤ a : ℝ) := by
    rw [← prod_realEmb_int_eq_norm]
    exact Finset.prod_pos fun w _ ↦ NumberField.isTotallyPositive_iff.mp ha w (IsTotallyReal.isReal w)
  have hNa_pos : 0 < Algebra.norm ℤ a := by exact_mod_cast hNa_pos_R
  have hM₁_neF : (M₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr hM₁_pos.ne'
  have hNa_neF : (Algebra.norm ℤ a : F) ≠ 0 := Int.cast_ne_zero.mpr hNa_pos.ne'
  have hs_tot : NumberField.IsTotallyPositive s :=
    NumberField.isTotallyPositive_iff.mpr fun w _ ↦ by
      dsimp only [s]; rw [map_div₀, map_mul, map_natCast, map_intCast]
      exact div_pos (NumberField.isTotallyPositive_iff.mp ha w (IsTotallyReal.isReal w))
        (mul_pos (Nat.cast_pos.mpr hM₁_pos) hNa_pos_R)
  have hacofF : (a : F) * (a_cof : F) = (Algebra.norm ℤ a : F) := by
    simpa [map_mul] using congrArg (algebraMap (𝓞 F) F) hacof
  have hxs_eq (x : 𝓞 F) : (x : F) + s = s * ((1 + (M₁ : 𝓞 F) * a_cof * x : 𝓞 F) : F) := by
    dsimp only [s]; push_cast
    have hmul : (a : F) * ((M₁ : F) * (a_cof : F) * (x : F)) =
        ((M₁ : F) * (Algebra.norm ℤ a : F)) * (x : F) := by
      calc (a : F) * ((M₁ : F) * (a_cof : F) * (x : F))
          = (M₁ : F) * ((a : F) * (a_cof : F)) * (x : F) := by ring
        _ = ((M₁ : F) * (Algebra.norm ℤ a : F)) * (x : F) := by rw [hacofF]
    field_simp [hM₁_neF, hNa_neF]; linear_combination -hmul
  have hdvd_norm (k : ℕ) (hz : (M₁ : 𝓞 F) ∣ (k : 𝓞 F)) :
      (M₁ : ℤ) ^ Module.finrank ℚ F ∣ (k : ℤ) ^ Module.finrank ℚ F := by
    obtain ⟨q, hq⟩ := hz
    have h1 := congrArg (Algebra.norm ℤ) hq; rw [map_mul] at h1
    have hcast (n : ℕ) : Algebra.norm ℤ (n : 𝓞 F) = (n : ℤ) ^ Module.finrank ℚ F := by
      have hr : (n : 𝓞 F) = algebraMap ℤ (𝓞 F) (n : ℤ) := by simp
      rw [hr, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank F]
    rw [hcast k, hcast M₁] at h1; exact ⟨Algebra.norm ℤ q, h1⟩
  have hM₁_ndvd_one : ¬ ((M₁ : 𝓞 F) ∣ (1 : 𝓞 F)) := by
    intro h
    have hd := hdvd_norm 1 (by simpa using h)
    rw [Nat.cast_one, one_pow] at hd
    have hle : (M₁ : ℤ) ^ Module.finrank ℚ F ≤ 1 := Int.le_of_dvd zero_lt_one hd
    have hgt : (1 : ℤ) < (M₁ : ℤ) ^ Module.finrank ℚ F :=
      one_lt_pow₀ (by omega) Module.finrank_pos.ne'
    omega
  have hM₁_ndvd_two : ¬ ((M₁ : 𝓞 F) ∣ (2 : 𝓞 F)) := by
    intro h
    have hdN : M₁ ^ Module.finrank ℚ F ∣ 2 ^ Module.finrank ℚ F := by
      exact_mod_cast hdvd_norm 2 (by simpa using h)
    have hdM : M₁ ∣ 2 ^ Module.finrank ℚ F :=
      (dvd_pow_self M₁ Module.finrank_pos.ne').trans hdN
    have hcop : Nat.Coprime M₁ 2 := by
      rcases hM₁_odd with ⟨k, rfl⟩
      rw [Nat.coprime_comm, show 2 * k + 1 = 1 + k * 2 by ring]
      exact (Nat.coprime_add_mul_right_right 2 1 k).mpr (Nat.coprime_one_right 2)
    have h1 : M₁ ∣ 1 :=
      (hcop.pow_right _).dvd_of_dvd_mul_left (show M₁ ∣ 2 ^ Module.finrank ℚ F * 1 by simpa using hdM)
    have := Nat.le_of_dvd zero_lt_one h1; omega
  refine ⟨hs_tot, fun x ↦ ?_, fun x₁ x₂ hsq ↦ ?_⟩
  · intro y
    have hy_ne : y ≠ 0 := fun h0 ↦ hM₁_ndvd_one ⟨-(a_cof * x), by
      have : (1 : 𝓞 F) + (M₁ : 𝓞 F) * (a_cof * x) = 0 := by simpa [y, mul_assoc] using h0
      linear_combination this⟩
    have hprod_eq : ∏ w : InfinitePlace F, realEmb w (((x : F) + s) ^ 2) =
        (∏ w : InfinitePlace F, realEmb w (s ^ 2)) * ((Algebra.norm ℤ y : ℝ) ^ 2) := by
      rw [hxs_eq x, mul_pow]
      simp_rw [map_mul, Finset.prod_mul_distrib, map_pow, Finset.prod_pow, prod_realEmb_int_eq_norm]
      rfl
    have hPs_nn : 0 ≤ ∏ w : InfinitePlace F, realEmb w (s ^ 2) :=
      Finset.prod_nonneg fun w _ ↦ by rw [map_pow]; exact sq_nonneg _
    refine ⟨hy_ne, hxs_eq x, hprod_eq, fun hy_u ↦ ?_, fun hy_nu ↦ ?_⟩
    · have h1 : (Algebra.norm ℤ y : ℝ) ^ 2 = 1 := by exact_mod_cast (isUnit_iff_norm_sq_eq_one y).mp hy_u
      rw [hprod_eq, h1, mul_one]
    · have hNy_ne : Algebra.norm ℤ y ≠ 0 := fun h0 ↦ hy_ne ((Algebra.norm_eq_zero_iff (R := ℤ)).mp h0)
      have hNy_sq_ne : (Algebra.norm ℤ y) ^ 2 ≠ 1 := fun h1 ↦ hy_nu ((isUnit_iff_norm_sq_eq_one y).mpr h1)
      have hNy_abs_ge : 2 ≤ |Algebra.norm ℤ y| := by
        have h1 : 1 ≤ |Algebra.norm ℤ y| := Int.one_le_abs hNy_ne
        have hne1 : |Algebra.norm ℤ y| ≠ 1 := fun heq ↦ hNy_sq_ne (by nlinarith [sq_abs (Algebra.norm ℤ y)])
        omega
      have hsq_ge : (4 : ℝ) ≤ (Algebra.norm ℤ y : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith [sq_abs (Algebra.norm ℤ y)] : (4 : ℤ) ≤ (Algebra.norm ℤ y) ^ 2)
      rw [hprod_eq, mul_comm 4]
      exact mul_le_mul_of_nonneg_left hsq_ge hPs_nn
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | hneg
    · exact NumberField.RingOfIntegers.ext (add_right_cancel heq)
    · exfalso
      have hs_ne : s ≠ 0 := fun h0 ↦ by
        have w0 : InfinitePlace F := Classical.arbitrary _
        have hpos := NumberField.isTotallyPositive_iff.mp hs_tot w0 (IsTotallyReal.isReal w0)
        rw [h0, map_zero] at hpos; exact lt_irrefl 0 hpos
      have hsum0 : s * (((1 + (M₁ : 𝓞 F) * a_cof * x₁ : 𝓞 F) : F) +
          ((1 + (M₁ : 𝓞 F) * a_cof * x₂ : 𝓞 F) : F)) = 0 := by
        rw [mul_add, ← hxs_eq x₁, ← hxs_eq x₂, hneg, neg_add_cancel]
      have hy0 : (1 : 𝓞 F) + (M₁ : 𝓞 F) * a_cof * x₁ + (1 + (M₁ : 𝓞 F) * a_cof * x₂) = 0 :=
        NumberField.RingOfIntegers.ext (by simpa [map_add] using (mul_eq_zero.mp hsum0).resolve_left hs_ne)
      exact hM₁_ndvd_two ⟨-(a_cof * (x₁ + x₂)), by linear_combination hy0⟩

end MinNormShift

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
