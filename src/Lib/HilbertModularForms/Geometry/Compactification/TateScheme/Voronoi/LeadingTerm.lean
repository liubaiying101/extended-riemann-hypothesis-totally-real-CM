module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace

/-!
# Trace-ordered leading terms and determinants of `FormalQSeries` matrices

For a totally real number field `F`, a nonzero fractional ideal `M`, and a commutative ring `R`,
the rational trace `tr ν = Tr_{F/ℚ}(ν)` on `PosSupport M = M_+ ∪ {0}` is nonnegative, additive,
and strictly positive away from `0`.

We define `LeadAt f ν` to mean that every nonzero Fourier term `μ` of `f : FormalQSeries F M R`
satisfies `tr ν ≤ tr μ`, with equality only for `μ = ν`. This predicate is preserved by products
(multiplying leading coefficients) and sums at the same exponent, yielding a formula for the
leading-exponent coefficient of the determinant of a `g × g` matrix over `FormalQSeries F M R`:

- `PosSupport.finsetSum`, `PosSupport.sum`: finite sums of elements of `PosSupport M`.
- `tr`, `tr_nonneg`, `tr_pos_of_ne_zero`, `tr_add`: rational trace on `PosSupport M`.
- `LeadAt`, `LeadAt.mul`, `LeadAt.finsetProd`, `LeadAt.prod`: multiplicative closure and leading
  coefficient computation.
- `coeff_det_of_leadAt` / `coeff_det_of_leadAt_col`: the `(PosSupport.sum ν)`-th coefficient of
  `A.det` equals the determinant of the matrix of leading coefficients of `A`.
- `not_mem_of_coeff_det` / `not_mem_of_coeff_det_col`: if the leading-coefficient determinant
  lies outside an ideal `J ⊆ R`, then some coefficient of `A.det` lies outside `J`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification.TateScheme

namespace PosSupport

open Lib.HilbertModularForms.Geometry.Compactification.PosSupport

variable {F : Type} [Field F] [NumberField F] {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}

/-- Sum of a finite family of elements of `PosSupport M` over a `Finset`. -/
def finsetSum {ι : Type*} (s : Finset ι) (ν : ι → PosSupport M) : PosSupport M :=
  ⟨∑ i ∈ s, (ν i).1,
    Submodule.sum_mem _ fun i _ ↦ (ν i).2.1,
    by
      by_cases h0 : ∀ i ∈ s, (ν i).1 = 0
      · exact Or.inl (Finset.sum_eq_zero h0)
      · push Not at h0
        obtain ⟨i₀, hi₀, hne⟩ := h0
        refine Or.inr (NumberField.isTotallyPositive_iff.mpr fun w hw ↦ ?_)
        rw [map_sum]
        refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, hi₀, ?_⟩
        · exact (ν i).2.2.elim (fun h ↦ by simp [h])
            fun h ↦ (NumberField.isTotallyPositive_iff.mp h w hw).le
        · exact NumberField.isTotallyPositive_iff.mp ((ν i₀).2.2.resolve_left hne) w hw⟩

@[simp] theorem finsetSum_val {ι : Type*} (s : Finset ι) (ν : ι → PosSupport M) :
    (finsetSum s ν).1 = ∑ i ∈ s, (ν i).1 := rfl

@[simp] theorem finsetSum_empty {ι : Type*} (ν : ι → PosSupport M) :
    finsetSum (∅ : Finset ι) ν = zero M :=
  Subtype.ext (Finset.sum_empty (f := fun i ↦ (ν i).1))

theorem finsetSum_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (ν : ι → PosSupport M) :
    finsetSum (insert a s) ν = add (ν a) (finsetSum s ν) :=
  Subtype.ext (Finset.sum_insert ha)

theorem finsetSum_comp_equiv {ι : Type*} [Fintype ι] (e : Equiv.Perm ι) (ν : ι → PosSupport M) :
    finsetSum Finset.univ (fun i ↦ ν (e i)) = finsetSum Finset.univ ν :=
  Subtype.ext (Equiv.sum_comp e fun i ↦ (ν i).1)

/-- Sum of a `Fin n`-indexed family in `PosSupport M`. -/
def sum {n : ℕ} (ν : Fin n → PosSupport M) : PosSupport M :=
  finsetSum Finset.univ ν

@[simp] theorem sum_val {n : ℕ} (ν : Fin n → PosSupport M) : (sum ν).1 = ∑ i, (ν i).1 := rfl

theorem sum_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (ν : Fin n → PosSupport M) :
    sum (fun i ↦ ν (σ i)) = sum ν :=
  finsetSum_comp_equiv σ ν

end PosSupport

namespace FormalQSeries

open Lib.HilbertModularForms.Geometry.Compactification.FormalQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]

/-- Extracting the `μ`-th coefficient of a formal `q`-series as an additive homomorphism. -/
def coeffAddHom (μ : PosSupport M) : FormalQSeries F M R →+ R where
  toFun f := f.coeff μ
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coeffAddHom_apply (μ : PosSupport M) (f : FormalQSeries F M R) :
    coeffAddHom μ f = f.coeff μ := rfl
@[simp] theorem coeff_zero (μ : PosSupport M) : (0 : FormalQSeries F M R).coeff μ = 0 := rfl
@[simp] theorem coeff_add (f g : FormalQSeries F M R) (μ : PosSupport M) :
    (f + g).coeff μ = f.coeff μ + g.coeff μ := rfl
@[simp] theorem coeff_neg (f : FormalQSeries F M R) (μ : PosSupport M) :
    (-f).coeff μ = -f.coeff μ := rfl
@[simp] theorem coeff_sub (f g : FormalQSeries F M R) (μ : PosSupport M) :
    (f - g).coeff μ = f.coeff μ - g.coeff μ := rfl
@[simp] theorem coeff_nsmul (n : ℕ) (f : FormalQSeries F M R) (μ : PosSupport M) :
    (n • f).coeff μ = n • f.coeff μ := rfl
@[simp] theorem coeff_zsmul (n : ℤ) (f : FormalQSeries F M R) (μ : PosSupport M) :
    (n • f).coeff μ = n • f.coeff μ := rfl
@[simp] theorem coeff_units_zsmul (u : ℤˣ) (f : FormalQSeries F M R) (μ : PosSupport M) :
    (u • f).coeff μ = u • f.coeff μ := rfl

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → FormalQSeries F M R) (μ : PosSupport M) :
    (∑ i ∈ s, f i).coeff μ = ∑ i ∈ s, (f i).coeff μ :=
  map_sum (coeffAddHom μ) f s

theorem coeff_mul (f g : FormalQSeries F M R) (μ : PosSupport M) :
    (f * g).coeff μ = ∑ p ∈ posPairs M μ, f.coeff p.1 * g.coeff p.2 := rfl

@[simp] theorem coeff_one_zero : (1 : FormalQSeries F M R).coeff (PosSupport.zero M) = 1 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem coeff_one_of_ne_zero {μ : PosSupport M} (hμ : μ ≠ PosSupport.zero M) :
    (1 : FormalQSeries F M R).coeff μ = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hμ

@[simp] theorem coeff_constHom_zero (c : R) :
    (constHom (F := F) (M := M) c).coeff (PosSupport.zero M) = c := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

theorem coeff_constHom_of_ne_zero (c : R) {μ : PosSupport M} (hμ : μ ≠ PosSupport.zero M) :
    (constHom (F := F) (M := M) c).coeff μ = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hμ

@[simp] theorem coeff_constHom_mul (c : R) (f : FormalQSeries F M R) (μ : PosSupport M) :
    (constHom c * f).coeff μ = c * f.coeff μ := by
  rw [coeff_mul, Finset.sum_eq_single (PosSupport.zero M, μ)]
  · rw [coeff_constHom_zero]
  · rintro ⟨a, b⟩ hab hne
    by_cases ha : a = PosSupport.zero M
    · exact absurd (Prod.ext ha (Subtype.ext (by
        simpa [ha, PosSupport.zero] using mem_posPairs.mp hab))) hne
    · rw [coeff_constHom_of_ne_zero c ha, zero_mul]
  · intro h
    exact absurd (mem_posPairs.mpr (zero_add μ.1)) h

end FormalQSeries



section Trace

variable {F : Type} [Field F] [NumberField F] {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}

/-- The rational trace `Tr_{F/ℚ}(ν)` on the positive-or-zero support `PosSupport M`. -/
def tr (ν : PosSupport M) : ℚ :=
  Algebra.trace ℚ F ν.1

@[simp] theorem tr_zero (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : tr (PosSupport.zero M) = 0 :=
  map_zero (Algebra.trace ℚ F)

@[simp] theorem tr_add (a b : PosSupport M) : tr (PosSupport.add a b) = tr a + tr b :=
  map_add (Algebra.trace ℚ F) a.1 b.1

@[simp] theorem tr_finsetSum {ι : Type*} (s : Finset ι) (ν : ι → PosSupport M) :
    tr (PosSupport.finsetSum s ν) = ∑ i ∈ s, tr (ν i) :=
  map_sum (Algebra.trace ℚ F) (fun i ↦ (ν i).1) s

@[simp] theorem tr_sum {n : ℕ} (ν : Fin n → PosSupport M) :
    tr (PosSupport.sum ν) = ∑ i, tr (ν i) :=
  tr_finsetSum Finset.univ ν

/-- Every totally positive element of a totally real number field has strictly positive trace. -/
theorem trace_pos_of_isTotallyPositive [NumberField.IsTotallyReal F] {x : F}
    (hx : NumberField.IsTotallyPositive x) : 0 < Algebra.trace ℚ F x := by
  have hreal : (0 : ℝ) < (Algebra.trace ℚ F x : ℝ) := by
    rw [← TauCeti.NumberField.InfinitePlace.sum_mult_mul_re_embedding_eq_trace]
    refine Finset.sum_pos (fun w _ ↦ ?_) Finset.univ_nonempty
    have hw := NumberField.IsTotallyReal.isReal w
    rw [hw.mult_eq_one, Nat.cast_one, one_mul,
      ← NumberField.InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_re]
    exact NumberField.isTotallyPositive_iff.mp hx w hw
  exact_mod_cast hreal

theorem tr_pos_of_ne_zero [NumberField.IsTotallyReal F] {ν : PosSupport M}
    (hν : ν ≠ PosSupport.zero M) : 0 < tr ν :=
  trace_pos_of_isTotallyPositive (ν.2.2.resolve_left fun h ↦ hν (Subtype.ext h))

theorem tr_nonneg [NumberField.IsTotallyReal F] (ν : PosSupport M) : 0 ≤ tr ν := by
  by_cases h0 : ν = PosSupport.zero M
  · simp [h0]
  · exact (tr_pos_of_ne_zero h0).le

end Trace

section Leading

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]

/-- A formal `q`-series `f` has leading exponent `ν` (for the rational trace `tr`) if every
nonzero term `μ` of `f` satisfies `tr ν ≤ tr μ`, with equality only at `μ = ν`. -/
def LeadAt (f : FormalQSeries F M R) (ν : PosSupport M) : Prop :=
  ∀ μ, f.coeff μ ≠ 0 → tr ν ≤ tr μ ∧ (tr μ = tr ν → μ = ν)

namespace LeadAt

theorem zero (ν : PosSupport M) : LeadAt (0 : FormalQSeries F M R) ν :=
  fun _ h ↦ absurd rfl h

theorem constHom (c : R) :
    LeadAt (FormalQSeries.constHom (F := F) (M := M) c) (PosSupport.zero M) := by
  intro μ hμ
  have h0 : μ = PosSupport.zero M := by
    by_contra hne
    exact hμ (FormalQSeries.coeff_constHom_of_ne_zero c hne)
  subst h0
  exact ⟨le_rfl, fun _ ↦ rfl⟩

theorem one : LeadAt (1 : FormalQSeries F M R) (PosSupport.zero M) := by
  simpa only [map_one] using constHom (F := F) (M := M) (1 : R)

theorem neg {f : FormalQSeries F M R} {ν : PosSupport M} (hf : LeadAt f ν) :
    LeadAt (-f) ν :=
  fun μ hμ ↦ hf μ (neg_ne_zero.mp hμ)

theorem add {f g : FormalQSeries F M R} {ν : PosSupport M} (hf : LeadAt f ν) (hg : LeadAt g ν) :
    LeadAt (f + g) ν := by
  intro μ hμ
  by_cases hf0 : f.coeff μ = 0
  · exact hg μ (by simpa [hf0] using hμ)
  · exact hf μ hf0

theorem nsmul (n : ℕ) {f : FormalQSeries F M R} {ν : PosSupport M} (hf : LeadAt f ν) :
    LeadAt (n • f) ν :=
  fun μ hμ ↦ hf μ fun h0 ↦ hμ (by rw [FormalQSeries.coeff_nsmul, h0, smul_zero])

theorem zsmul (n : ℤ) {f : FormalQSeries F M R} {ν : PosSupport M} (hf : LeadAt f ν) :
    LeadAt (n • f) ν :=
  fun μ hμ ↦ hf μ fun h0 ↦ hμ (by rw [FormalQSeries.coeff_zsmul, h0, smul_zero])

theorem units_zsmul (u : ℤˣ) {f : FormalQSeries F M R} {ν : PosSupport M} (hf : LeadAt f ν) :
    LeadAt (u • f) ν :=
  hf.zsmul (u : ℤ)

theorem constHom_mul (c : R) {f : FormalQSeries F M R} {ν : PosSupport M} (hf : LeadAt f ν) :
    LeadAt (FormalQSeries.constHom c * f) ν := by
  intro μ hμ
  rw [FormalQSeries.coeff_constHom_mul] at hμ
  exact hf μ (right_ne_zero_of_mul hμ)

theorem mul_constHom (c : R) {f : FormalQSeries F M R} {ν : PosSupport M} (hf : LeadAt f ν) :
    LeadAt (f * FormalQSeries.constHom c) ν := by
  rw [mul_comm]
  exact hf.constHom_mul c

theorem sum {ι : Type*} (s : Finset ι) (f : ι → FormalQSeries F M R) {ν : PosSupport M}
    (h : ∀ i ∈ s, LeadAt (f i) ν) : LeadAt (∑ i ∈ s, f i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (F := F) (M := M) (R := R) ν
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- **Multiplicative closure and leading coefficient of products.** If `f` leads at `ν` and `g`
leads at `ν'`, then `f * g` leads at `PosSupport.add ν ν'` with leading coefficient
`f.coeff ν * g.coeff ν'`. -/
theorem mul {f g : FormalQSeries F M R} {ν ν' : PosSupport M}
    (hf : LeadAt f ν) (hg : LeadAt g ν') :
    LeadAt (f * g) (PosSupport.add ν ν') ∧
      (f * g).coeff (PosSupport.add ν ν') = f.coeff ν * g.coeff ν' := by
  constructor
  · intro μ hμ
    rw [FormalQSeries.coeff_mul] at hμ
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    have h1 := hf a (left_ne_zero_of_mul hne)
    have h2 := hg b (right_ne_zero_of_mul hne)
    have hμ_eq : PosSupport.add a b = μ := Subtype.ext (FormalQSeries.mem_posPairs.mp hab)
    have htr_μ : tr μ = tr a + tr b := by rw [← hμ_eq, tr_add]
    refine ⟨by rw [tr_add, htr_μ]; linarith [h1.1, h2.1], fun heq ↦ ?_⟩
    rw [tr_add, htr_μ] at heq
    rw [← hμ_eq, h1.2 (by linarith [h1.1, h2.1]), h2.2 (by linarith [h1.1, h2.1])]
  · rw [FormalQSeries.coeff_mul, Finset.sum_eq_single (ν, ν')]
    · rintro ⟨a, b⟩ hab hne
      by_contra hmul
      have h1 := hf a (left_ne_zero_of_mul hmul)
      have h2 := hg b (right_ne_zero_of_mul hmul)
      have htr : tr a + tr b = tr ν + tr ν' := by
        simpa only [tr_add] using congrArg tr (show PosSupport.add a b = PosSupport.add ν ν' from
          Subtype.ext (FormalQSeries.mem_posPairs.mp hab))
      exact hne (Prod.ext (h1.2 (by linarith [h1.1, h2.1])) (h2.2 (by linarith [h1.1, h2.1])))
    · intro h
      exact absurd (FormalQSeries.mem_posPairs.mpr rfl) h

/-- Closure of `LeadAt` under arbitrary finite products over a `Finset`. -/
theorem finsetProd {ι : Type*} (s : Finset ι) (f : ι → FormalQSeries F M R)
    (ν : ι → PosSupport M) (h : ∀ i ∈ s, LeadAt (f i) (ν i)) :
    LeadAt (∏ i ∈ s, f i) (PosSupport.finsetSum s ν) ∧
      (∏ i ∈ s, f i).coeff (PosSupport.finsetSum s ν) = ∏ i ∈ s, (f i).coeff (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa only [Finset.prod_empty, PosSupport.finsetSum_empty] using one
    · simp only [Finset.prod_empty, PosSupport.finsetSum_empty, FormalQSeries.coeff_one_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PosSupport.finsetSum_insert ha]
    have hih := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hmul := (h a (Finset.mem_insert_self a s)).mul hih.1
    exact ⟨hmul.1, hmul.2.trans (congrArg _ hih.2)⟩

/-- Closure of `LeadAt` under `Fin`-indexed products. -/
theorem prod {n : ℕ} (f : Fin n → FormalQSeries F M R) (ν : Fin n → PosSupport M)
    (h : ∀ i, LeadAt (f i) (ν i)) :
    LeadAt (∏ i, f i) (PosSupport.sum ν) ∧
      (∏ i, f i).coeff (PosSupport.sum ν) = ∏ i, (f i).coeff (ν i) :=
  finsetProd Finset.univ f ν fun i _ ↦ h i

end LeadAt

/-- If row `i` of `A` leads at `ν i`, then `A.det` leads at `PosSupport.sum ν`. -/
theorem leadAt_det_of_leadAt {g : ℕ} (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (ν : Fin g → PosSupport M) (h : ∀ i k, LeadAt (A i k) (ν i)) :
    LeadAt A.det (PosSupport.sum ν) := by
  rw [Matrix.det_apply]
  refine LeadAt.sum Finset.univ _ fun σ _ ↦ ?_
  have hprod := (LeadAt.prod (fun i ↦ A (σ i) i) (fun i ↦ ν (σ i)) fun i ↦ h (σ i) i).1
  rw [PosSupport.sum_comp_perm σ ν] at hprod
  exact hprod.units_zsmul (Equiv.Perm.sign σ)

/-- **Leading coefficient of a formal `q`-series determinant (row convention).** If every entry in
row `i` of `A` leads at `ν i`, then the `(PosSupport.sum ν)`-th coefficient of `A.det` equals the
determinant of the matrix of leading coefficients `(A i k).coeff (ν i)`. -/
theorem coeff_det_of_leadAt {g : ℕ} (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (ν : Fin g → PosSupport M) (h : ∀ i k, LeadAt (A i k) (ν i)) :
    (A.det).coeff (PosSupport.sum ν) = (Matrix.of fun i k ↦ (A i k).coeff (ν i)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, FormalQSeries.coeff_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [FormalQSeries.coeff_units_zsmul]
  have hprod := (LeadAt.prod (fun i ↦ A (σ i) i) (fun i ↦ ν (σ i)) fun i ↦ h (σ i) i).2
  rw [PosSupport.sum_comp_perm σ ν] at hprod
  rw [hprod]
  rfl

/-- Column-convention version of `leadAt_det_of_leadAt`. -/
theorem leadAt_det_of_leadAt_col {g : ℕ} (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (ν : Fin g → PosSupport M) (h : ∀ i k, LeadAt (A i k) (ν k)) :
    LeadAt A.det (PosSupport.sum ν) := by
  rw [← Matrix.det_transpose]
  exact leadAt_det_of_leadAt A.transpose ν fun i k ↦ h k i

/-- **Leading coefficient of a formal `q`-series determinant (column convention).** -/
theorem coeff_det_of_leadAt_col {g : ℕ} (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (ν : Fin g → PosSupport M) (h : ∀ i k, LeadAt (A i k) (ν k)) :
    (A.det).coeff (PosSupport.sum ν) = (Matrix.of fun i k ↦ (A i k).coeff (ν k)).det := by
  rw [← Matrix.det_transpose A, coeff_det_of_leadAt A.transpose ν fun i k ↦ h k i,
    ← Matrix.det_transpose]
  rfl

/-- If the leading-coefficient determinant of `A` lies outside an ideal `J ⊆ R`, then some Fourier
coefficient of `A.det` lies outside `J` (row convention). -/
theorem not_mem_of_coeff_det {g : ℕ} (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (ν : Fin g → PosSupport M) (h : ∀ i k, LeadAt (A i k) (ν i)) {J : Ideal R}
    (hdet : (Matrix.of fun i k ↦ (A i k).coeff (ν i)).det ∉ J) :
    ∃ μ : PosSupport M, (A.det).coeff μ ∉ J :=
  ⟨PosSupport.sum ν, by rwa [coeff_det_of_leadAt A ν h]⟩

/-- Column-convention version of `not_mem_of_coeff_det`. -/
theorem not_mem_of_coeff_det_col {g : ℕ} (A : Matrix (Fin g) (Fin g) (FormalQSeries F M R))
    (ν : Fin g → PosSupport M) (h : ∀ i k, LeadAt (A i k) (ν k)) {J : Ideal R}
    (hdet : (Matrix.of fun i k ↦ (A i k).coeff (ν k)).det ∉ J) :
    ∃ μ : PosSupport M, (A.det).coeff μ ∉ J :=
  ⟨PosSupport.sum ν, by rwa [coeff_det_of_leadAt_col A ν h]⟩

end Leading



end Lib.HilbertModularForms.Geometry.Compactification.TateScheme
