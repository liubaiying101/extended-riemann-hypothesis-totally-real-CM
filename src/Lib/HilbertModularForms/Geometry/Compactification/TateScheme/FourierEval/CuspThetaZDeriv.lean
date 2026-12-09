module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.JacobianUnit
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Generalized Cusp Lattice Pairing & Weil-Transformed `z`-Derivative `q`-Series

Covers general `p`-unramified cusps `𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ` (specializing to `𝔟 = 1`
at standard `∞`):
1. `cuspLat0`, `cuspInvMulP`, `cuspDualInvMulP`, `cuspPairing`, `cuspBasis`, `cuspDualBasis`, and
   `isUnit_det_pairingMatrix_cusp`.
2. `exists_cuspJacobian_det_not_mem_span`: Voronoi determinant non-vanishing mod `ϖ` for any cusp
   lattice `𝔟`.
3. `rmCuspThetaZDerivQSeries`: Weil-transformed cusp theta `z`-derivative formal `q`-series over
   any commutative ring `R`, with Voronoi coset support and leading-term lemmas.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section CuspLatticePairing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Cusp period `ℤ`-submodule `𝔟 ⊆ F`. At standard `∞`, `𝔟 = 1` gives `𝓞_F`. -/
def cuspLat0 (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule ℤ F :=
  ((𝔟 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ

/-- Cusp shift fractional ideal `Λ'_𝔟 = e⁻¹ * P * 𝔟`. -/
def cuspInvMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F) *
      (𝔟 : FractionalIdeal (𝓞 F)⁰ F))
    (mul_ne_zero (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (inv_ne_zero (ne_zero_of_isTotallyPositive he.2.1))) P.ne_zero) 𝔟.ne_zero)

lemma cuspLat0_le_cuspInvMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    cuspLat0 𝔟 ≤ ((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F).restrictScalars ℤ := fun x hx ↦ by
  have h1 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F) :=
    one_le_invMulP P he
  have h2 : (𝔟 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (invMulP P he : FractionalIdeal (𝓞 F)⁰ F) * (𝔟 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 zero_le
  exact h2 hx

/-- Trace-dual fractional ideal `Λ''_𝔟 = dual ℤ ℚ (e⁻¹ * P * 𝔟)`. -/
def cuspDualInvMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ (cuspInvMulP P he 𝔟).ne_zero)

private lemma trace_mul_int_of_mem_cuspDualInvMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e) (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (x : ((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (y : ((cuspDualInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F).restrictScalars ℤ) :
    ((Algebra.trace ℚ F (x.1 * y.1)).num : ℚ) = Algebra.trace ℚ F (x.1 * y.1) := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (cuspInvMulP P he 𝔟).ne_zero).mp
    (y.2 : y.1 ∈ FractionalIdeal.dual ℤ ℚ (cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F)) x.1 x.2
  have hk' : (k : ℚ) = Algebra.trace ℚ F (x.1 * y.1) := by
    simpa [Algebra.traceForm_apply, mul_comm] using hk
  rw [← hk', Rat.num_intCast]

/-- Exact `ℤ`-bilinear trace pairing `Λ'_𝔟 →ₗ[ℤ] Λ''_𝔟 →ₗ[ℤ] ℤ`. -/
def cuspPairing (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ →ₗ[ℤ]
      ((cuspDualInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).restrictScalars ℤ →ₗ[ℤ] ℤ where
  toFun x :=
    { toFun := fun y ↦ (Algebra.trace ℚ F (x.1 * y.1)).num
      map_add' := fun y₁ y₂ ↦ Int.cast_injective (α := ℚ) <| by
        rw [Int.cast_add, trace_mul_int_of_mem_cuspDualInvMulP, trace_mul_int_of_mem_cuspDualInvMulP,
          trace_mul_int_of_mem_cuspDualInvMulP]
        simp [mul_add, map_add]
      map_smul' := fun c y ↦ Int.cast_injective (α := ℚ) <| by
        simp only [RingHom.id_apply, smul_eq_mul, Int.cast_mul,
          trace_mul_int_of_mem_cuspDualInvMulP]
        change Algebra.trace ℚ F (x.1 * (c • y.1)) = (c : ℚ) * Algebra.trace ℚ F (x.1 * y.1)
        rw [mul_smul_comm, map_zsmul, zsmul_eq_mul] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ Int.cast_injective (α := ℚ) <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Int.cast_add,
      trace_mul_int_of_mem_cuspDualInvMulP]
    simp [add_mul, map_add]
  map_smul' c x := LinearMap.ext fun y ↦ Int.cast_injective (α := ℚ) <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_eq_mul, Int.cast_mul]
    rw [trace_mul_int_of_mem_cuspDualInvMulP, trace_mul_int_of_mem_cuspDualInvMulP]
    change Algebra.trace ℚ F ((c • x.1) * y.1) = (c : ℚ) * Algebra.trace ℚ F (x.1 * y.1)
    rw [smul_mul_assoc, map_zsmul, zsmul_eq_mul]

def cuspIdxEquiv (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Module.Free.ChooseBasisIndex ℤ (cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) ≃
      Fin (Module.finrank ℚ F) :=
  Fintype.equivFinOfCardEq <| by
    rw [← Module.finrank_eq_card_chooseBasisIndex (R := ℤ)
      (M := (cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F))]
    exact (NumberField.fractionalIdeal_rank F (cuspInvMulP P he 𝔟)).trans
      (NumberField.RingOfIntegers.rank F)

/-- `Fin g`-indexed `ℤ`-basis of `Λ'_𝔟 = e⁻¹ * P * 𝔟`. -/
def cuspBasis (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Module.Basis (Fin (Module.finrank ℚ F)) ℤ
      ↥(Submodule.restrictScalars ℤ
        ((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :=
  let e_sub : ((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) : Type) ≃ₗ[ℤ]
      ↥(Submodule.restrictScalars ℤ
        ((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (Module.Basis.map (NumberField.fractionalIdealBasis F (cuspInvMulP P he 𝔟).val) e_sub).reindex
    (cuspIdxEquiv P he 𝔟)

/-- Dual `Fin g`-indexed family inside `Λ''_𝔟 = dual ℤ ℚ (e⁻¹ * P * 𝔟)`. -/
def cuspDualBasis (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fin (Module.finrank ℚ F) →
      ((cuspDualInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).restrictScalars ℤ :=
  let bℚ := (NumberField.basisOfFractionalIdeal F (cuspInvMulP P he 𝔟)).reindex
    (cuspIdxEquiv P he 𝔟)
  fun k ↦ ⟨bℚ.traceDual k, by
    change bℚ.traceDual k ∈ FractionalIdeal.dual ℤ ℚ
      (cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F)
    rw [FractionalIdeal.mem_dual (cuspInvMulP P he 𝔟).ne_zero]
    intro x hx
    have hx_span : x ∈ Submodule.span ℤ (Set.range bℚ) := by
      have hr : Set.range bℚ =
          Set.range (NumberField.basisOfFractionalIdeal F (cuspInvMulP P he 𝔟)) := by
        rw [Module.Basis.coe_reindex]
        exact (cuspIdxEquiv P he 𝔟).symm.surjective.range_comp _
      rw [hr, NumberField.mem_span_basisOfFractionalIdeal]
      exact hx
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx_span
    refine ⟨c k, ?_⟩
    rw [← hc, Algebra.traceForm_apply]
    dsimp only [Finsupp.sum]
    rw [Finset.mul_sum, map_sum]
    have hsum : (∑ i ∈ c.support, Algebra.trace ℚ F (bℚ.traceDual k * (c i • bℚ i))) =
        (c k : ℚ) := by
      have hterm : ∀ i ∈ c.support,
          Algebra.trace ℚ F (bℚ.traceDual k * (c i • bℚ i)) =
            if i = k then (c i : ℚ) else 0 := fun i _ ↦ by
        rw [mul_comm (bℚ.traceDual k), smul_mul_assoc, map_zsmul, zsmul_eq_mul,
          mul_comm (bℚ i), Module.Basis.trace_traceDual_mul]
        by_cases hki : k = i <;> simp [hki, eq_comm]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk : k ∈ c.support
      · simp [hk]
      · simp [hk, Finsupp.notMem_support_iff.mp hk]
    exact hsum.symm⟩

/-- Gram matrix of `(cuspBasis P he 𝔟, cuspDualBasis P he 𝔟)` is `1`. -/
theorem isUnit_det_pairingMatrix_cusp (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    IsUnit (pairingMatrix (cuspPairing P he 𝔟) (cuspBasis P he 𝔟)
      (cuspDualBasis P he 𝔟)).det := by
  have hgram : pairingMatrix (cuspPairing P he 𝔟) (cuspBasis P he 𝔟)
      (cuspDualBasis P he 𝔟) = 1 := by
    let bℚ := (NumberField.basisOfFractionalIdeal F (cuspInvMulP P he 𝔟)).reindex
      (cuspIdxEquiv P he 𝔟)
    ext i k
    refine Int.cast_injective (α := ℚ) ?_
    change ((Algebra.trace ℚ F
      ((cuspBasis P he 𝔟 i : _) * (cuspDualBasis P he 𝔟 k : _))).num : ℚ) =
        (((1 : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ) i k : ℤ) : ℚ)
    rw [trace_mul_int_of_mem_cuspDualInvMulP]
    have hb_eq : ((cuspBasis P he 𝔟 i : _) : F) = bℚ i := by
      dsimp only [cuspBasis, bℚ]
      rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply]
      exact (NumberField.basisOfFractionalIdeal_apply F (cuspInvMulP P he 𝔟)
        ((cuspIdxEquiv P he 𝔟).symm i)).symm
    change Algebra.trace ℚ F (((cuspBasis P he 𝔟 i : _) : F) * bℚ.traceDual k) = _
    rw [hb_eq, mul_comm, Module.Basis.trace_traceDual_mul]
    by_cases hik : i = k <;> simp [hik, Matrix.one_apply]
  rw [hgram, Matrix.det_one]
  exact isUnit_one

/-- General cusp Voronoi determinant non-vanishing mod `ϖ` for arbitrary `𝔟` (`𝔟 = 1` or
`𝔟 = cuspB P 𝒜`). -/
theorem exists_cuspJacobian_det_not_mem_span (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (_hr1 : 1 < r) {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O_unr : Type} [CommRing O_unr] {ϖ : O_unr} {p : ℕ} (hp : p.Prime)
    (hJ : ∀ z : ℤ, (z : O_unr) ∈ Ideal.span {ϖ} → (p : ℤ) ∣ z) :
    ∃ (c : Fin (Module.finrank ℚ F) →
          ((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
            Submodule (𝓞 F) F).restrictScalars ℤ),
      (∀ i, (c i : F) ∈ voronoiSet (cuspLat0 𝔟)
        (((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
          Submodule (𝓞 F) F).restrictScalars ℤ)
        (traceForm e) (r * n : ℕ)) ∧
      ∀ (A : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F))
          (FormalQSeries F M_hi O_unr))
        (ν : Fin (Module.finrank ℚ F) → PosSupport M_hi),
        (∀ i, (ν i).1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c i : F)) ^ 2) →
        (∀ i k (μ : PosSupport M_hi), (A i k).coeff μ ≠ 0 →
          ∃ x ∈ cuspLat0 𝔟,
            μ.1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c i : F) + x) ^ 2) →
        ∀ (u : Fin (Module.finrank ℚ F) → O_unr), (∀ i, IsUnit (u i)) →
        (∀ i k, (A i k).coeff (ν i) =
          u i * ((pairingMatrix (cuspPairing P he 𝔟) c (cuspDualBasis P he 𝔟)).map
            (Int.castRingHom O_unr)) i k) →
        ∃ μ : PosSupport M_hi, (A.det).coeff μ ∉ Ideal.span {ϖ} := by
  have hN_ge : (3 : ℚ) ≤ ((r * n : ℕ) : ℚ) := by
    have hr3 : 3 ≤ r := by rcases hr with ⟨k, rfl⟩; omega
    have hn1 : 1 ≤ n := hn.pos
    exact_mod_cast (by nlinarith : 3 ≤ r * n)
  have hspan := span_voronoiSet_traceForm_of_le he.2.1 (cuspInvMulP P he 𝔟)
    (cuspLat0_le_cuspInvMulP P he 𝔟) le_rfl (by linarith)
  obtain ⟨c, hcS, hdet⟩ := exists_pairingMatrix_det_not_dvd_of_span_eq_submodule
    (cuspPairing P he 𝔟) (cuspBasis P he 𝔟) (cuspDualBasis P he 𝔟)
    (isUnit_det_pairingMatrix_cusp P he 𝔟) hp hspan
  refine ⟨c, hcS, fun A ν hν hsupp u hu hlead ↦ ?_⟩
  have hκ : (0 : ℚ) < (n : ℚ) / 2 := half_pos (Nat.cast_pos.mpr hn.pos)
  exact exists_coeff_det_not_mem_of_intMatrix he.2.1 hκ A (fun i ↦ (c i : F)) hcS ν hν hsupp
    u hu (pairingMatrix (cuspPairing P he 𝔟) c (cuspDualBasis P he 𝔟)) hlead hJ hdet

end CuspLatticePairing

section CuspThetaZDerivSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Quadratic `q`-exponent `((n : F)/2) * e * (x + r * u₀)^2` over a cusp lattice `x ∈ 𝔟`. -/
def rmCuspQuadExp (e : F) (n r : ℕ) (u₀ x : F) : F :=
  ((n : F) / 2) * e * (x + (r : F) * u₀) ^ 2

theorem finite_rmCuspQuadExp_fiber {e : F} (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (hn : n ≠ 0) (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (r : ℕ) (u₀ ν : F) :
    {x : cuspLat0 𝔟 | rmCuspQuadExp e n r u₀ x.1 = ν}.Finite := by
  by_cases hne : Set.Nonempty {x : cuspLat0 𝔟 | rmCuspQuadExp e n r u₀ x.1 = ν}
  · obtain ⟨x₀, hx₀⟩ := hne
    have hcoeff : ((n : F) / 2) * e ≠ 0 :=
      mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero)
        (ne_zero_of_isTotallyPositive he)
    refine ((({(x₀.1 : F), -(x₀.1 : F) - 2 * ((r : F) * u₀)} : Set F).toFinite).preimage
      Subtype.coe_injective.injOn).subset fun x hx ↦ ?_
    have hsq : (x.1 + (r : F) * u₀) ^ 2 = (x₀.1 + (r : F) * u₀) ^ 2 :=
      mul_left_cancel₀ hcoeff (hx.trans hx₀.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left; change (x.1 : F) = x₀.1; linear_combination h
    · right; change (x.1 : F) = -(x₀.1 : F) - 2 * ((r : F) * u₀); linear_combination h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- Weil-transformed cusp theta `z`-derivative formal `q`-series summing over `x ∈ 𝔟`. -/
def rmCuspThetaZDerivQSeries {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (he : NumberField.IsTotallyPositive e)
    {n : ℕ} (r : ℕ) (hn : n ≠ 0) (u₀ b'' : F) {R : Type*} [CommRing R] (coeffFun : cuspLat0 𝔟 → R) :
    FormalQSeries F M_hi R where
  coeff ν := ∑ x ∈ (finite_rmCuspQuadExp_fiber he hn 𝔟 r u₀ ν.1).toFinset,
    ((Algebra.trace ℚ F (((r * n : ℕ) : F) * (x.1 + (r : F) * u₀) * b'')).num : R) *
      coeffFun x

theorem rmCuspThetaZDerivQSeries_voronoi_support {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {n r : ℕ} (hn : n ≠ 0) (_hr : r ≠ 0)
    (c : ((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (u₀ : F) (hy₀ : (r : F) * u₀ - ((r * n : ℕ) : ℚ)⁻¹ • (c : F) ∈ cuspLat0 𝔟)
    (b'' : F) {R : Type*} [CommRing R] (coeffFun : cuspLat0 𝔟 → R)
    {μ : PosSupport M_hi}
    (hμ : (rmCuspThetaZDerivQSeries (M_hi := M_hi) 𝔟 e he.2.1 r hn u₀ b'' coeffFun).coeff μ ≠ 0) :
    ∃ x ∈ cuspLat0 𝔟,
      μ.1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F) + x) ^ 2 := by
  classical
  change ∑ x ∈ _, _ ≠ 0 at hμ
  obtain ⟨x, hx, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Set.Finite.mem_toFinset] at hx
  refine ⟨x.1 + ((r : F) * u₀ - ((r * n : ℕ) : ℚ)⁻¹ • (c : F)),
    (cuspLat0 𝔟).add_mem x.2 hy₀, ?_⟩
  rw [← hx, rmCuspQuadExp, Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
  congr 1; ring

theorem rmCuspThetaZDerivQSeries_voronoi_coeff {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    (𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (c : ((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hc : (c : F) ∈ voronoiSet (cuspLat0 𝔟)
      (((cuspInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F).restrictScalars ℤ) (traceForm e) (r * n : ℕ))
    (u₀ : F) (hy₀ : (r : F) * u₀ - ((r * n : ℕ) : ℚ)⁻¹ • (c : F) ∈ cuspLat0 𝔟)
    (b'' : ((cuspDualInvMulP P he 𝔟 : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F).restrictScalars ℤ)
    {R : Type*} [CommRing R] (coeffFun : cuspLat0 𝔟 → R)
    (ν : PosSupport M_hi) (hν : ν.1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F)) ^ 2) :
    let x₀ : cuspLat0 𝔟 := ⟨((r * n : ℕ) : ℚ)⁻¹ • (c : F) - (r : F) * u₀,
      by simpa [neg_sub] using (cuspLat0 𝔟).neg_mem hy₀⟩
    (rmCuspThetaZDerivQSeries (M_hi := M_hi) 𝔟 e he.2.1 r hn u₀ b''.1 coeffFun).coeff ν =
      coeffFun x₀ * ((cuspPairing P he 𝔟 c b'' : ℤ) : R) := by
  classical
  intro x₀
  have hfin : (finite_rmCuspQuadExp_fiber he.2.1 hn 𝔟 r u₀ ν.1).toFinset = {x₀} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun x hx ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset]
      change ((n : F) / 2) * e * (x₀.1 + (r : F) * u₀) ^ 2 = ν.1
      rw [hν, Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
      dsimp only [x₀]; ring
    · rw [Set.Finite.mem_toFinset] at hx
      let y : F := x.1 + ((r : F) * u₀ - ((r * n : ℕ) : ℚ)⁻¹ • (c : F))
      have hy_mem : y ∈ cuspLat0 𝔟 := (cuspLat0 𝔟).add_mem x.2 hy₀
      by_cases hy0 : y = 0
      · exact Subtype.ext (by dsimp only [x₀]; linear_combination hy0)
      · exfalso
        have hlt := unique_min_of_mem_voronoiSet (traceForm_symm e) (traceForm_pos he.2.1) hc y
          hy_mem hy0
        have heq_q : ((n : F) / 2) * e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F) + y) ^ 2 =
            ((n : F) / 2) * e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F)) ^ 2 := by
          have hν' : ν.1 = ((n : F) / 2) * e * (((r * n : ℕ) : ℚ)⁻¹ • (c : F)) ^ 2 := by
            simpa [Rat.smul_def] using hν
          rw [← hν', ← hx, rmCuspQuadExp]; congr 1; dsimp only [y]; ring
        have htr := congrArg (Algebra.trace ℚ F) heq_q
        have hf (z : F) : Algebra.trace ℚ F (((n : F) / 2) * e * z ^ 2) =
            ((n : ℚ) / 2) * traceForm e z z := by
          rw [show ((n : F) / 2) * e * z ^ 2 = ((n : ℚ) / 2) • (e * z * z) by
            rw [Rat.smul_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]; ring,
            map_smul, smul_eq_mul, traceForm_apply]
        rw [hf, hf] at htr
        have hn_pos : (0 : ℚ) < (n : ℚ) / 2 := half_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        exact hlt.ne (mul_left_cancel₀ hn_pos.ne' htr).symm
  change ∑ x ∈ (finite_rmCuspQuadExp_fiber he.2.1 hn 𝔟 r u₀ ν.1).toFinset, _ = _
  rw [hfin, Finset.sum_singleton]
  have hval : ((r * n : ℕ) : F) * (x₀.1 + (r : F) * u₀) = (c : F) := by
    dsimp only [x₀]; rw [sub_add_cancel, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    have hrn : ((r * n : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hr hn)
    field_simp [hrn]
  rw [hval, mul_comm (coeffFun x₀)]
  rfl

end CuspThetaZDerivSeries

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
