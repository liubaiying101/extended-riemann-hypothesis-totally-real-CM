module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.FormalRing.PrimeFiber
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.PuncturedPoints
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Valuation
public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.Glue
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

/-!
# Trace-Minimal Jacobian Determinant Unit & DVR Sandwich Cancellation

Establishes the trace-minimal Jacobian determinant unit property and DVR valuation sandwich
cancellation over `O_unr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix MonoidalCategory NumberField Ideal
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  TauCeti TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

section DualPairing

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The fractional ideal `Λ'_fr = e⁻¹ · P`. When `e ∈ P`, we have `𝓞_F ≤ Λ'_fr`. -/
def invMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ e⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F))
    (mul_ne_zero
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
        (inv_ne_zero (ne_zero_of_isTotallyPositive he.2.1)))
      P.ne_zero)

lemma one_le_invMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F) := by
  refine FractionalIdeal.one_le.mpr ?_
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  rw [← inv_mul_cancel₀ he0]
  exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) he.1

lemma one_submodule_le_invMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ ≤
      ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ :=
  fun _ hx ↦ one_le_invMulP P he hx

/-- The trace-dual fractional ideal `Λ''_fr = (Λ'_fr)^* = dual ℤ ℚ Λ'_fr`. -/
def dualInvMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ (invMulP P he).ne_zero)

private lemma trace_mul_int_of_mem_dualInvMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ}
    {e : F} (he : IsOddPolChoice P p0 e)
    (x : ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
    (y : ((dualInvMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) :
    ((Algebra.trace ℚ F (x.1 * y.1)).num : ℚ) = Algebra.trace ℚ F (x.1 * y.1) := by
  obtain ⟨k, hk⟩ :=
    (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (invMulP P he).ne_zero).mp
      (y.2 : y.1 ∈ FractionalIdeal.dual ℤ ℚ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F)) x.1 x.2
  have hk' : (k : ℚ) = Algebra.trace ℚ F (x.1 * y.1) := by
    simpa [Algebra.traceForm_apply, mul_comm] using hk
  rw [← hk', Rat.num_intCast]

/-- Exact `ℤ`-bilinear trace pairing `Λ' →ₗ[ℤ] Λ'' →ₗ[ℤ] ℤ`. -/
def invMulP_pairing (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ →ₗ[ℤ]
      ((dualInvMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ →ₗ[ℤ]
        ℤ where
  toFun x :=
    { toFun := fun y ↦ (Algebra.trace ℚ F (x.1 * y.1)).num
      map_add' := fun y₁ y₂ ↦ Int.cast_injective (α := ℚ) <| by
        rw [Int.cast_add, trace_mul_int_of_mem_dualInvMulP, trace_mul_int_of_mem_dualInvMulP,
          trace_mul_int_of_mem_dualInvMulP]
        simp [mul_add, map_add]
      map_smul' := fun c y ↦ Int.cast_injective (α := ℚ) <| by
        simp only [RingHom.id_apply, smul_eq_mul, Int.cast_mul,
          trace_mul_int_of_mem_dualInvMulP]
        change Algebra.trace ℚ F (x.1 * (c • y.1)) = (c : ℚ) * Algebra.trace ℚ F (x.1 * y.1)
        rw [mul_smul_comm, map_zsmul, zsmul_eq_mul] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ Int.cast_injective (α := ℚ) <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Int.cast_add,
      trace_mul_int_of_mem_dualInvMulP]
    simp [add_mul, map_add]
  map_smul' c x := LinearMap.ext fun y ↦ Int.cast_injective (α := ℚ) <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      smul_eq_mul, Int.cast_mul]
    rw [trace_mul_int_of_mem_dualInvMulP, trace_mul_int_of_mem_dualInvMulP]
    change Algebra.trace ℚ F ((c • x.1) * y.1) = (c : ℚ) * Algebra.trace ℚ F (x.1 * y.1)
    rw [smul_mul_assoc, map_zsmul, zsmul_eq_mul]

def invMulP_idxEquiv (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    Module.Free.ChooseBasisIndex ℤ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F) ≃
      Fin (Module.finrank ℚ F) :=
  Fintype.equivFinOfCardEq <| by
    rw [← Module.finrank_eq_card_chooseBasisIndex (R := ℤ)
      (M := (invMulP P he : FractionalIdeal (𝓞 F)⁰ F))]
    exact (NumberField.fractionalIdeal_rank F (invMulP P he)).trans
      (NumberField.RingOfIntegers.rank F)

/-- `Fin g`-indexed `ℤ`-basis of `Λ' = spanSingleton e⁻¹ * P`. -/
def invMulP_basis (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) :
    Module.Basis (Fin (Module.finrank ℚ F)) ℤ
      ↥(Submodule.restrictScalars ℤ
        ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :=
  let e_sub : ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Type) ≃ₗ[ℤ]
      ↥(Submodule.restrictScalars ℤ
        ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (Module.Basis.map (NumberField.fractionalIdealBasis F (invMulP P he).val) e_sub).reindex
    (invMulP_idxEquiv P he)

/-- Dual `Fin g`-indexed family inside `Λ'' = dual ℤ ℚ Λ'`. -/
def invMulP_dualBasis (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    Fin (Module.finrank ℚ F) →
      ((dualInvMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ :=
  let bℚ := (NumberField.basisOfFractionalIdeal F (invMulP P he)).reindex (invMulP_idxEquiv P he)
  fun k ↦ ⟨bℚ.traceDual k, by
    change bℚ.traceDual k ∈ FractionalIdeal.dual ℤ ℚ (invMulP P he : FractionalIdeal (𝓞 F)⁰ F)
    rw [FractionalIdeal.mem_dual (invMulP P he).ne_zero]
    intro x hx
    have hx_span : x ∈ Submodule.span ℤ (Set.range bℚ) := by
      have hr : Set.range bℚ = Set.range (NumberField.basisOfFractionalIdeal F (invMulP P he)) := by
        rw [Module.Basis.coe_reindex]
        exact (invMulP_idxEquiv P he).symm.surjective.range_comp _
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

/-- The Gram matrix of `(invMulP_basis P he, invMulP_dualBasis P he)` is `1`, hence its determinant
is a unit (`1`). -/
theorem isUnit_det_pairingMatrix_invMulP (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) :
    IsUnit (pairingMatrix (invMulP_pairing P he) (invMulP_basis P he) (invMulP_dualBasis P he)).det := by
  have hgram : pairingMatrix (invMulP_pairing P he) (invMulP_basis P he) (invMulP_dualBasis P he) = 1 := by
    let bℚ := (NumberField.basisOfFractionalIdeal F (invMulP P he)).reindex (invMulP_idxEquiv P he)
    ext i k
    refine Int.cast_injective (α := ℚ) ?_
    change ((Algebra.trace ℚ F
      ((invMulP_basis P he i : _) * (invMulP_dualBasis P he k : _))).num : ℚ) =
        (((1 : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ) i k : ℤ) : ℚ)
    rw [trace_mul_int_of_mem_dualInvMulP]
    have hb_eq : ((invMulP_basis P he i : _) : F) = bℚ i := by
      dsimp only [invMulP_basis, bℚ]
      rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Module.Basis.reindex_apply]
      exact (NumberField.basisOfFractionalIdeal_apply F (invMulP P he)
        ((invMulP_idxEquiv P he).symm i)).symm
    change Algebra.trace ℚ F (((invMulP_basis P he i : _) : F) * bℚ.traceDual k) = _
    rw [hb_eq, mul_comm, Module.Basis.trace_traceDual_mul]
    by_cases hik : i = k <;> simp [hik, Matrix.one_apply]
  rw [hgram, Matrix.det_one]
  exact isUnit_one

end DualPairing

section JacobianUnitMain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **P5 (Voronoi leading-term determinant non-vanishing mod `ϖ`).**
Extracts Voronoi points `c : Fin g → Λ'` so that any Jacobian `A` supported on the `c i`-cosets
with leading coefficients `u i * P(c i, b'' k)` (`IsUnit (u i)`) has some Fourier coefficient of
`A.det` outside `Ideal.span {ϖ}`. -/
theorem exists_rmJacobian_det_not_mem_span (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O_unr : Type} [CommRing O_unr] {ϖ : O_unr} {p : ℕ} (hp : p.Prime)
    (hJ : ∀ z : ℤ, (z : O_unr) ∈ Ideal.span {ϖ} → (p : ℤ) ∣ z) :
    ∃ (c : Fin (Module.finrank ℚ F) →
          ((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ),
      (∀ i, (c i : F) ∈ voronoiSet
        (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
        (((invMulP P he : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ)
        (traceForm e) (r * n : ℕ)) ∧
      ∀ (A : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F))
          (FormalQSeries F M_hi O_unr))
        (ν : Fin (Module.finrank ℚ F) → PosSupport M_hi),
        (∀ i, (ν i).1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c i : F)) ^ 2) →
        (∀ i k (μ : PosSupport M_hi), (A i k).coeff μ ≠ 0 →
          ∃ x ∈ (((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ),
            μ.1 = ((n : ℚ) / 2) • e * (((r * n : ℕ) : ℚ)⁻¹ • (c i : F) + x) ^ 2) →
        ∀ (u : Fin (Module.finrank ℚ F) → O_unr), (∀ i, IsUnit (u i)) →
        (∀ i k, (A i k).coeff (ν i) =
          u i * ((pairingMatrix (invMulP_pairing P he) c (invMulP_dualBasis P he)).map
            (Int.castRingHom O_unr)) i k) →
        ∃ μ : PosSupport M_hi, (A.det).coeff μ ∉ Ideal.span {ϖ} := by
  have hN_ge : (3 : ℚ) ≤ ((r * n : ℕ) : ℚ) := by
    have hr3 : 3 ≤ r := by
      rcases hr with ⟨k, rfl⟩
      omega
    have hn1 : 1 ≤ n := hn.pos
    exact_mod_cast (by nlinarith : 3 ≤ r * n)
  have hspan := span_voronoiSet_traceForm he.2.1 (invMulP P he)
    (one_submodule_le_invMulP P he) hN_ge
  obtain ⟨c, hcS, hdet⟩ := exists_pairingMatrix_det_not_dvd_of_span_eq_submodule
    (invMulP_pairing P he) (invMulP_basis P he) (invMulP_dualBasis P he)
    (isUnit_det_pairingMatrix_invMulP P he) hp hspan
  refine ⟨c, hcS, fun A ν hν hsupp u hu hlead ↦ ?_⟩
  have hκ : (0 : ℚ) < (n : ℚ) / 2 := half_pos (Nat.cast_pos.mpr hn.pos)
  exact exists_coeff_det_not_mem_of_intMatrix he.2.1 hκ A (fun i ↦ (c i : F)) hcS ν hν hsupp
    u hu (pairingMatrix (invMulP_pairing P he) c (invMulP_dualBasis P he)) hlead hJ hdet

/-- Bridge from `∃ μ, (h_det.1.1).coeff μ ∉ Ideal.span {ϖ}` to `η_{(p)} ∈ basicOpen (puncturedFun h_det)`. -/
theorem mem_basicOpen_specialFiberPointOfDVR_of_coeff_not_mem
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (I : Ideal (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr))
    (ϖ : O_unr) (hϖ : Irreducible ϖ)
    (h_mem : specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ ∈
      formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I)
    (h_det : FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr)
    (hcoeff : ∃ μ : PosSupport M_hi, h_det.1.1.coeff μ ∉ Ideal.span {ϖ}) :
    (⟨specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ, h_mem⟩ :
        (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme) ∈
      (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme.basicOpen
        (puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I h_det) := by
  rw [mem_basicOpen_puncturedFun, specialFiberPointOfDVR_asIdeal,
    ← ker_formalRingQ0LatRedMod L M_hi hL_hi U hU hUL ϖ, RingHom.mem_ker]
  intro hker
  obtain ⟨μ, hμ⟩ := hcoeff
  have hc0 : Ideal.Quotient.mk (Ideal.span {ϖ}) (h_det.1.1.coeff μ) = 0 :=
    congrArg (fun g : FormalRingQ0Lat L M_hi hL_hi U hU hUL (O_unr ⧸ Ideal.span {ϖ}) ↦
      g.1.1.coeff μ) hker
  exact hμ (Ideal.Quotient.eq_zero_iff_mem.mp hc0)

end JacobianUnitMain

section DVRSandwich

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **DVR valuation sandwich (`n = 0`).**
From `d₀ • e(s_i^⊗N) = n₀ • u_θ i * h_i^N` with `d₀, n₀ : O_unr` nonzero, `s_{i₂}` generating at
`η_{(p)}` (P4), and `h_{i₃}` invertible at `η_{(p)}` (P5), deduces `v_ϖ(d₀) = v_ϖ(n₀)` (`n = 0`). -/
theorem exists_trivial_pow_relation_of_dvr_sandwich
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {O_unr : Type} [CommRing O_unr] [IsDomain O_unr] [IsDiscreteValuationRing O_unr]
    (ϖ : O_unr) (hϖ : Irreducible ϖ) (I : Ideal (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr))
    (h_mem : specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ ∈
      formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I)
    (M : (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _ M] {N : ℕ} (hN : 0 < N)
    (e : TauCeti.tensorPow M N ≅ 𝟙_ (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme.Modules)
    {κ : Type*} (s : κ → Γ(M, ⊤))
    (h : κ → Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme, ⊤))
    (u_θ : κ → Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme, ⊤)ˣ)
    {d₀ n₀ : O_unr} (hd₀ : d₀ ≠ 0) (hn₀ : n₀ ≠ 0)
    (he : ∀ i,
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I (FormalRingQ0Lat.constHom O_unr d₀) *
        (show Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme, ⊤) from
          Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection (s i) N)) =
      puncturedFun (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I (FormalRingQ0Lat.constHom O_unr n₀) *
        (u_θ i : Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme, ⊤)) * h i ^ N)
    (i₂ i₃ : κ)
    (hgen₂ : (⟨specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ, h_mem⟩ :
        (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme) ∈ M.nonvanishingLocus (s i₂))
    (hunit₃ : (⟨specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ, h_mem⟩ :
        (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme) ∈
      (formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme.basicOpen (h i₃)) :
    ∃ uu : κ → Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme, ⊤)ˣ,
      ∀ i, (show Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme, ⊤) from
          Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection (s i) N)) =
        (uu i : Γ((formalPunctured (FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr) I).toScheme, ⊤)) * h i ^ N := by
  let T : Type := FormalRingQ0Lat L M_hi hL_hi U hU hUL O_unr
  have : IsDomain T := isDomain_formalRingQ0Lat
  let U_f := (formalPunctured T I).toScheme
  have : IsIntegral U_f := isIntegral_formalPunctured T I _ h_mem
  let η : U_f := ⟨specialFiberPointOfDVR L M_hi hL_hi U hU hUL O_unr ϖ hϖ, h_mem⟩
  let cF : O_unr →+* Γ(U_f, ⊤) :=
    ((formalPunctured T I).ι.appTop.hom.comp (Scheme.ΓSpecIso (.of T)).inv.hom).comp
      (FormalRingQ0Lat.constHom O_unr)
  have hcF (x : O_unr) : cF x = puncturedFun T I (FormalRingQ0Lat.constHom O_unr x) := rfl
  let ϖ_f : Γ(U_f, ⊤) := cF ϖ
  have hϖ_f_ne : ϖ_f ≠ 0 := puncturedFun_ne_zero _ h_mem (constHom_ne_zero hϖ.ne_zero)
  have hϖ_f_η : η ∉ U_f.basicOpen ϖ_f := by
    rw [show ϖ_f = puncturedFun T I (FormalRingQ0Lat.constHom O_unr ϖ) from hcF ϖ]
    dsimp only [η, U_f]
    erw [mem_basicOpen_puncturedFun, specialFiberPointOfDVR_asIdeal]
    exact fun h ↦ h (Ideal.subset_span rfl)
  obtain ⟨kd, ud, hdeq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd₀ hϖ
  obtain ⟨kn, un, hneq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hn₀ hϖ
  let ud_f : Γ(U_f, ⊤)ˣ := Units.map cF.toMonoidHom ud
  let un_f : Γ(U_f, ⊤)ˣ := Units.map cF.toMonoidHom un
  let e_app (i : κ) : Γ(U_f, ⊤) :=
    Scheme.Modules.Hom.app e.hom ⊤ (Scheme.Modules.tensorPowSection (s i) N)
  have h_eq (i : κ) : ϖ_f ^ kd * ((ud_f : Γ(U_f, ⊤)) * e_app i) =
      ϖ_f ^ kn * ((un_f : Γ(U_f, ⊤)) * (u_θ i : Γ(U_f, ⊤)) * h i ^ N) := by
    have hi := he i
    rw [← hcF d₀, ← hcF n₀, hdeq, hneq, map_mul, map_pow, map_mul, map_pow] at hi
    change (cF ↑ud * ϖ_f ^ kd) * e_app i = cF ↑un * ϖ_f ^ kn * (u_θ i : Γ(U_f, ⊤)) * h i ^ N at hi
    rw [show (ud_f : Γ(U_f, ⊤)) = cF ↑ud from rfl,
      show (un_f : Γ(U_f, ⊤)) = cF ↑un from rfl]
    linear_combination hi
  have h_nonunit_η : ¬ IsUnit (U_f.presheaf.germ ⊤ η trivial ϖ_f) := fun hu ↦
    hϖ_f_η ((U_f.mem_basicOpen ϖ_f η trivial).mpr hu)
  have h_e2_η : η ∈ U_f.basicOpen (e_app i₂) := by
    have hgen' := hgen₂
    rw [← Scheme.Modules.nonvanishingLocus_tensorPowSection (s i₂) hN,
      ← Scheme.Modules.nonvanishingLocus_hom_app e] at hgen'
    erw [Scheme.Modules.nonvanishingLocus_unit] at hgen'
    exact hgen'
  have hkn_le_kd : kn ≤ kd := by
    by_contra hlt
    push Not at hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hpow : ϖ_f ^ kd * ((ud_f : Γ(U_f, ⊤)) * e_app i₂) =
        ϖ_f ^ kd * (ϖ_f ^ (m + 1) * ((un_f : Γ(U_f, ⊤)) * (u_θ i₂ : Γ(U_f, ⊤)) * h i₂ ^ N)) := by
      have h2 := h_eq i₂
      rw [show kd + m + 1 = kd + (m + 1) by omega, pow_add] at h2
      linear_combination h2
    have hgerm := congrArg (U_f.presheaf.germ ⊤ η trivial) (mul_left_cancel₀ (pow_ne_zero kd hϖ_f_ne) hpow)
    simp only [map_mul, map_pow] at hgerm
    have hu_lhs : IsUnit (U_f.presheaf.germ ⊤ η trivial (ud_f : Γ(U_f, ⊤)) *
        U_f.presheaf.germ ⊤ η trivial (e_app i₂)) :=
      (ud_f.isUnit.map _).mul ((U_f.mem_basicOpen _ η trivial).mp h_e2_η)
    rw [hgerm, pow_succ', mul_assoc] at hu_lhs
    exact h_nonunit_η (isUnit_of_mul_isUnit_left hu_lhs)
  have hkd_le_kn : kd ≤ kn := by
    by_contra hlt
    push Not at hlt
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hpow : ϖ_f ^ kn * (ϖ_f ^ (m + 1) * ((ud_f : Γ(U_f, ⊤)) * e_app i₃)) =
        ϖ_f ^ kn * ((un_f : Γ(U_f, ⊤)) * (u_θ i₃ : Γ(U_f, ⊤)) * h i₃ ^ N) := by
      have h3 := h_eq i₃
      rw [show kn + m + 1 = kn + (m + 1) by omega, pow_add] at h3
      linear_combination h3
    have hgerm := congrArg (U_f.presheaf.germ ⊤ η trivial) (mul_left_cancel₀ (pow_ne_zero kn hϖ_f_ne) hpow)
    simp only [map_mul, map_pow] at hgerm
    have hu_rhs : IsUnit (U_f.presheaf.germ ⊤ η trivial (un_f : Γ(U_f, ⊤)) *
        U_f.presheaf.germ ⊤ η trivial (u_θ i₃ : Γ(U_f, ⊤)) *
        U_f.presheaf.germ ⊤ η trivial (h i₃) ^ N) :=
      ((un_f.isUnit.map _).mul ((u_θ i₃).isUnit.map _)).mul
        (((U_f.mem_basicOpen _ η trivial).mp hunit₃).pow N)
    rw [← hgerm, pow_succ', mul_assoc] at hu_rhs
    exact h_nonunit_η (isUnit_of_mul_isUnit_left hu_rhs)
  have hk_eq : kd = kn := le_antisymm hkd_le_kn hkn_le_kd
  refine ⟨fun i ↦ ud_f⁻¹ * un_f * u_θ i, fun i ↦ ?_⟩
  have h1 := h_eq i
  rw [hk_eq] at h1
  have h2 := mul_left_cancel₀ (pow_ne_zero kn hϖ_f_ne) h1
  have h3 : e_app i = ((ud_f⁻¹ : Γ(U_f, ⊤)ˣ) : Γ(U_f, ⊤)) *
      ((un_f : Γ(U_f, ⊤)) * (u_θ i : Γ(U_f, ⊤)) * h i ^ N) := by
    calc e_app i = ((ud_f⁻¹ : Γ(U_f, ⊤)ˣ) : Γ(U_f, ⊤)) * ((ud_f : Γ(U_f, ⊤)) * e_app i) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((ud_f⁻¹ : Γ(U_f, ⊤)ˣ) : Γ(U_f, ⊤)) *
            ((un_f : Γ(U_f, ⊤)) * (u_θ i : Γ(U_f, ⊤)) * h i ^ N) := by rw [h2]
  simpa only [Units.val_mul, mul_assoc] using h3

end DVRSandwich

end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
