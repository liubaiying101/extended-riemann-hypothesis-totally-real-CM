module

public import Lib.HilbertGalois.Carayol.CarayolIntegralModel
public import Lib.HilbertGalois.Carayol.CarayolPELDatum

/-!
# Kuga–Sato fiber power `A^ν` (`ν = ∑_τ (w.k τ - 2)`) and Hodge–Tate jump calculus

Implements the Kuga–Sato variety `A^ν → M` over Carayol's Shimura curve `M` with exponent
`ν = ∑_τ (w.k τ - 2)`:
* `A^ν` carries the local system `⨂_τ Sym^{w.k τ - 2}(V_τ)` inside `H^{ν+1}(A^ν)`.
* Because `V_τ` has signature `(0, 2)` (pure Hodge type `(0, 1)`, jump `0`) at every `τ ≠ τ₀`,
  all `τ ≠ τ₀` symmetric-power factors contribute jump `0`, preserving the exact Hodge–Tate jumps
  `{0, k - 1} ⊆ [0, ν + 1]` at `τ₀` even when weights vary at places not inducing `u`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory NumberField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section KugaSatoExponent

variable {F : Type*} [Field F] [NumberField F]

/-- The Kuga–Sato fiber-power exponent `ν = ∑_τ (w.k τ - 2)` for a (possibly non-parallel)
quaternionic weight `w : QuatWeight F`. -/
def kugaSatoExp (w : QuatWeight F) : ℕ :=
  ∑ τ : InfinitePlace F, (w.k τ - 2)

/-- The middle cohomological degree `ν + 1` in which `H¹(M, ℒ_w)` embeds inside `H^{ν+1}(A^ν)`. -/
def kugaSatoCohomDeg (w : QuatWeight F) : ℕ :=
  kugaSatoExp w + 1

/-- Relative fiber dimension `4g · ν` of `A^ν → M` for Carayol's `4g`-dimensional abelian scheme. -/
def kugaSatoFiberDim (w : QuatWeight F) : ℕ :=
  kugaSatoExp w * carayolAbelianDim F

/-- Total relative dimension `4g · ν + 1` of the Kuga–Sato variety `A^ν → Spec R`. -/
def kugaSatoTotalDim (w : QuatWeight F) : ℕ :=
  kugaSatoFiberDim w + 1

/-- Local Hodge–Tate jump multiset of the `τ`-component `V_τ` of `H¹(A)`: `{0, 1}` at the split
place `τ₀` (signature `(1, 1)`) and `{0, 0}` at every ramified place `τ ≠ τ₀` (signature `(0, 2)`,
pure Hodge type `(0, 1)`). -/
def localVJumpSet (τ₀ τ : InfinitePlace F) [Decidable (τ = τ₀)] : Multiset ℤ :=
  if τ = τ₀ then {0, 1} else {0, 0}

/-- Hodge–Tate jump multiset of `Sym^n(V_τ)`: `{0, 1, ..., n}` at `τ₀`, and `n + 1` copies of `0`
at every ramified place `τ ≠ τ₀`. -/
def symJumps (n : ℕ) (τ₀ τ : InfinitePlace F) [Decidable (τ = τ₀)] : Multiset ℤ :=
  if τ = τ₀ then (Finset.range (n + 1)).val.map (fun j : ℕ ↦ (j : ℤ))
  else Multiset.replicate (n + 1) 0

/-- Hodge–Tate jumps `{0, w.k τ₀ - 1}` of the 2-dimensional `f_D`-isotypic Galois representation
at the split embedding `τ₀` (matching `HasJumpsAt ρ A (fun _ ↦ {0, k - 1})` when `w.k τ₀ = k`). -/
def carayolWeightJumps (w : QuatWeight F) (τ₀ : InfinitePlace F) : Multiset ℤ :=
  {0, (w.k τ₀ : ℤ) - 1}

end KugaSatoExponent

section FiberPowers

/-- The `ν`-fold fiber power `A^ν = A ×_S ··· ×_S A` of an `S`-scheme `A : Over S`. -/
def kugaSatoFiberPower (S : Scheme.{0}) (A : Over S) : ℕ → Over S
  | 0 => Over.mk (𝟙 S)
  | ν + 1 => kugaSatoFiberPower S A ν ⊗ A

/-- The Kuga–Sato variety `A^ν → Spec R` attached to `X : CarayolIntegralCurve E R dimA`. -/
def CarayolIntegralCurve.kugaSato {E : Type} [Field E] [NumberField E]
    {R : Subalgebra (𝓞 E) E} {dimA : ℕ} (X : CarayolIntegralCurve E R dimA) (ν : ℕ) :
    Over (Spec (CommRingCat.of R)) :=
  Over.mk ((kugaSatoFiberPower X.curve.left X.univAb ν).hom ≫ X.curve.hom)

/-- The `ν`-fold fiber power of a proper `S`-scheme is proper over `S`. -/
theorem kugaSatoFiberPower_isProper (S : Scheme.{0}) (A : Over S) [IsProper A.hom] (ν : ℕ) :
    IsProper (kugaSatoFiberPower S A ν).hom := by
  induction ν with
  | zero => exact inferInstanceAs (IsProper (𝟙 S))
  | succ ν ih =>
    change IsProper (Limits.pullback.fst (kugaSatoFiberPower S A ν).hom A.hom ≫
      (kugaSatoFiberPower S A ν).hom)
    infer_instance

/-- The `ν`-fold fiber power of a smooth `S`-scheme is smooth over `S`. -/
theorem kugaSatoFiberPower_smooth (S : Scheme.{0}) (A : Over S) [Smooth A.hom] (ν : ℕ) :
    Smooth (kugaSatoFiberPower S A ν).hom := by
  induction ν with
  | zero => exact inferInstanceAs (Smooth (𝟙 S))
  | succ ν ih =>
    change Smooth (Limits.pullback.fst (kugaSatoFiberPower S A ν).hom A.hom ≫
      (kugaSatoFiberPower S A ν).hom)
    infer_instance

/-- The Kuga–Sato variety `X.kugaSato ν` is proper over `Spec R`. -/
theorem CarayolIntegralCurve.kugaSato_isProper {E : Type} [Field E] [NumberField E]
    {R : Subalgebra (𝓞 E) E} {dimA : ℕ} (X : CarayolIntegralCurve E R dimA) (ν : ℕ) :
    IsProper (X.kugaSato ν).hom := by
  have := kugaSatoFiberPower_isProper X.curve.left X.univAb ν
  change IsProper ((kugaSatoFiberPower X.curve.left X.univAb ν).hom ≫ X.curve.hom)
  infer_instance

/-- The Kuga–Sato variety `X.kugaSato ν` is smooth over `Spec R`. -/
theorem CarayolIntegralCurve.kugaSato_smooth {E : Type} [Field E] [NumberField E]
    {R : Subalgebra (𝓞 E) E} {dimA : ℕ} (X : CarayolIntegralCurve E R dimA) (ν : ℕ) :
    Smooth (X.kugaSato ν).hom :=
  MorphismProperty.comp_mem @Smooth _ _
    (kugaSatoFiberPower_smooth X.curve.left X.univAb ν) X.smooth_curve.smooth

end FiberPowers

section JumpTheorems

variable {F : Type*} [Field F] [NumberField F]

/-- For parallel weight `k`, `kugaSatoExp = g * (k - 2)` where `g = [F : ℚ]`. -/
theorem kugaSatoExp_parallel [NumberField.IsTotallyReal F] (k : ℕ) :
    kugaSatoExp (QuatWeight.parallel (F := F) k) = Module.finrank ℚ F * (k - 2) := by
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    simpa [NumberField.IsTotallyReal.mult_eq] using (NumberField.InfinitePlace.sum_mult_eq (K := F))
  simp [kugaSatoExp, QuatWeight.parallel, hcard]

/-- For parallel weight `2`, `ν = 0` and the cohomological degree is `1`. -/
theorem kugaSatoExp_eq_zero_of_weight_two {w : QuatWeight F} (hw : ∀ τ : InfinitePlace F, w.k τ = 2) :
    kugaSatoExp w = 0 ∧ kugaSatoCohomDeg w = 1 := by
  have h : kugaSatoExp w = 0 := by simp [kugaSatoExp, hw]
  exact ⟨h, by simp [kugaSatoCohomDeg, h]⟩

/-- For any algebraic weight with `2 ≤ w.k τ` everywhere, `ν + 2g = ∑_τ w.k τ`. -/
theorem kugaSatoExp_add_two_mul_finrank [NumberField.IsTotallyReal F] {w : QuatWeight F}
    (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ) :
    kugaSatoExp w + 2 * Module.finrank ℚ F = ∑ τ : InfinitePlace F, w.k τ := by
  have hcard : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    simpa [NumberField.IsTotallyReal.mult_eq] using (NumberField.InfinitePlace.sum_mult_eq (K := F))
  have hsum : ∑ τ : InfinitePlace F, ((w.k τ - 2) + 2) = ∑ τ : InfinitePlace F, w.k τ :=
    Finset.sum_congr rfl fun τ _ ↦ Nat.sub_add_cancel (hw τ)
  simpa [kugaSatoExp, Finset.sum_add_distrib, hcard, mul_comm] using hsum

/-- Total relative dimension of the parallel-weight Kuga–Sato variety is `4g²(k - 2) + 1`. -/
theorem kugaSatoTotalDim_parallel [NumberField.IsTotallyReal F] (k : ℕ) :
    kugaSatoTotalDim (QuatWeight.parallel (F := F) k) =
      4 * Module.finrank ℚ F ^ 2 * (k - 2) + 1 := by
  simp only [kugaSatoTotalDim, kugaSatoFiberDim, kugaSatoExp_parallel, carayolAbelianDim]
  ring

open scoped Classical in
theorem symJumps_card (n : ℕ) (τ₀ τ : InfinitePlace F) :
    (symJumps n τ₀ τ).card = n + 1 := by
  let _ := ‹NumberField F›
  by_cases h : τ = τ₀ <;> simp [symJumps, h]

open scoped Classical in
theorem symJumps_non_split_eq_zero (n : ℕ) {τ₀ τ : InfinitePlace F} (hτ : τ ≠ τ₀) :
    ∀ u ∈ symJumps n τ₀ τ, u = 0 := by
  let _ := ‹NumberField F›
  intro u hu
  simp only [symJumps, hτ, ↓reduceIte, Multiset.mem_replicate] at hu
  exact hu.2

/-- Every Hodge–Tate jump in `carayolWeightJumps w τ₀` lies in `[0, ν + 1]` (nonnegative and
bounded by the Kuga–Sato cohomological degree `kugaSatoCohomDeg w`). -/
theorem carayolWeightJumps_bounds {w : QuatWeight F} (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (τ₀ : InfinitePlace F) :
    ∀ u ∈ carayolWeightJumps w τ₀, 0 ≤ u ∧ u ≤ (kugaSatoCohomDeg w : ℤ) := by
  have hle : w.k τ₀ - 2 ≤ kugaSatoExp w :=
    Finset.single_le_sum (f := fun τ ↦ w.k τ - 2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ τ₀)
  have hk0 : 2 ≤ w.k τ₀ := hw τ₀
  intro u hu
  simp only [carayolWeightJumps, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · omega
  · simp only [kugaSatoCohomDeg, Nat.cast_add, Nat.cast_one]
    omega

/-- When `w.k τ₀ = k`, `carayolWeightJumps w τ₀` is literally `{0, (k : ℤ) - 1}`. -/
theorem carayolWeightJumps_eq_of_at_split {w : QuatWeight F} {τ₀ : InfinitePlace F} {k : ℕ}
    (hk : w.k τ₀ = k) :
    carayolWeightJumps w τ₀ = ({0, (k : ℤ) - 1} : Multiset ℤ) := by
  let _ := ‹NumberField F›
  simp [carayolWeightJumps, hk]

open scoped Classical in
/-- The product of local symmetric-power jump cardinalities matches the dimension of
`QuatWeightSpace F w`. -/
theorem kugaSato_tensor_weight_dim (w : QuatWeight F) (τ₀ : InfinitePlace F) :
    ∏ τ : InfinitePlace F, (symJumps (w.k τ - 2) τ₀ τ).card =
      Fintype.card (∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1)) := by
  simp [symJumps_card, Fintype.card_pi]

end JumpTheorems

end Lib.HilbertGalois.Carayol
