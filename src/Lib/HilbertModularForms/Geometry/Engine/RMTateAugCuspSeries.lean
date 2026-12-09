module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugNullMap
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Formal `q`-Series of Augmented Cusp Coordinates `rmAugNullCoords`

Upgrades `RMTateLevelQSeries` to `rmAugNullCoords` over any commutative ring `R` (including `p = 2`).
-/

@[expose] public section
noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### Part 0: General `FormalQSeries` inclusion and Cauchy-product `HasSum` helpers -/

private def QSeriesEval {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (f : FormalQSeries F M ℂ) (τ : HilbertHalfSpace F) (S : ℂ) : Prop :=
  Summable (fun ν : PosSupport M ↦ ‖f.coeff ν * eF ν.1 τ‖) ∧ HasSum (fun ν : PosSupport M ↦ f.coeff ν * eF ν.1 τ) S

private lemma eF_add (a b : F) (τ : HilbertHalfSpace F) : eF (a + b) τ = eF a τ * eF b τ := by
  simp only [eF, ← Complex.exp_add, map_add, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, mul_add]

private lemma qSeriesEval_one {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (τ : HilbertHalfSpace F) : QSeriesEval (1 : FormalQSeries F M ℂ) τ 1 := by
  classical
  have h1 : (fun ν : PosSupport M ↦ (1 : FormalQSeries F M ℂ).coeff ν * eF ν.1 τ) = fun ν ↦ if ν = PosSupport.zero M then (1 : ℂ) else 0 :=
    funext fun ν ↦ by change (if ν = PosSupport.zero M then (1 : ℂ) else 0) * eF ν.1 τ = _; split_ifs with h <;> simp [h, PosSupport.zero, eF]
  refine ⟨(summable_of_ne_finset_zero (s := {PosSupport.zero M}) fun ν hν ↦ ?_).congr fun ν ↦ by rw [congrFun h1 ν], h1 ▸ hasSum_ite_eq _ 1⟩; simp_all

private lemma qSeriesEval_add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f g : FormalQSeries F M ℂ} {τ : HilbertHalfSpace F} {A B : ℂ}
    (hf : QSeriesEval f τ A) (hg : QSeriesEval g τ B) : QSeriesEval (f + g) τ (A + B) :=
  ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by change ‖(f.coeff ν + g.coeff ν) * eF ν.1 τ‖ ≤ _; rw [add_mul]; exact norm_add_le _ _) (hf.1.add hg.1),
    by simp_rw [show ∀ ν : PosSupport M, (f + g).coeff ν * eF ν.1 τ = f.coeff ν * eF ν.1 τ + g.coeff ν * eF ν.1 τ from fun _ ↦ add_mul _ _ _]; exact hf.2.add hg.2⟩

private lemma qSeriesEval_neg {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ} {τ : HilbertHalfSpace F} {A : ℂ}
    (hf : QSeriesEval f τ A) : QSeriesEval (-f) τ (-A) :=
  ⟨hf.1.congr fun ν ↦ by change ‖f.coeff ν * eF ν.1 τ‖ = ‖(-f.coeff ν) * eF ν.1 τ‖; rw [neg_mul, norm_neg],
    by simp_rw [show ∀ ν : PosSupport M, (-f).coeff ν * eF ν.1 τ = -(f.coeff ν * eF ν.1 τ) from fun _ ↦ neg_mul _ _]; exact hf.2.neg⟩

private lemma qSeriesEval_of_proj {α : Type*} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (proj : α → PosSupport M)
    (s : PosSupport M → Finset α) (hs : ∀ ν x, x ∈ s ν ↔ proj x = ν) (f : FormalQSeries F M ℂ) (term : α → ℂ)
    {τ : HilbertHalfSpace F} {A : ℂ} (hnorm : Summable (fun x ↦ ‖term x‖)) (hsum : HasSum term A)
    (hfib : ∀ ν, ∑ x ∈ s ν, term x = f.coeff ν * eF ν.1 τ ∧ ‖f.coeff ν * eF ν.1 τ‖ ≤ ∑ x ∈ s ν, ‖term x‖) : QSeriesEval f τ A := by
  have hfib_sum (ν : PosSupport M) {β : Type} [AddCommMonoid β] [TopologicalSpace β] (g : α → β) : HasSum (fun y : {x // proj x = ν} ↦ g y.1) (∑ x ∈ s ν, g x) := by
    have : Finite {x // proj x = ν} := ((s ν).finite_toSet.subset (t := {x | proj x = ν}) fun x hx ↦ (hs ν x).mpr hx).to_subtype
    let : Fintype {x // proj x = ν} := Fintype.ofFinite _; let e : {x // proj x = ν} ≃ s ν := ⟨fun y ↦ ⟨y.1, (hs ν y.1).mpr y.2⟩, fun y ↦ ⟨y.1, (hs ν y.1).mp y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← (Fintype.sum_equiv e (fun y ↦ g y.1) (fun x ↦ g x.1) fun _ ↦ rfl).trans (Finset.sum_coe_sort (s ν) g)]; exact hasSum_fintype _
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ (hfib ν).2) (((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hnorm.hasSum).sigma fun ν ↦ hfib_sum ν fun x ↦ ‖term x‖).summable,
    ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hsum).sigma fun ν ↦ by rw [← (hfib ν).1]; exact hfib_sum ν term⟩

private lemma qSeriesEval_mul {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f g : FormalQSeries F M ℂ} {τ : HilbertHalfSpace F} {A B : ℂ}
    (hf : QSeriesEval f τ A) (hg : QSeriesEval g τ B) : QSeriesEval (f * g) τ (A * B) := by
  let term : PosSupport M × PosSupport M → ℂ := fun p ↦ (f.coeff p.1 * eF p.1.1 τ) * (g.coeff p.2 * eF p.2.1 τ)
  have hnorm : Summable (fun p ↦ ‖term p‖) := (Summable.mul_of_nonneg hf.1 hg.1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun p ↦ (norm_mul _ _).symm
  refine qSeriesEval_of_proj (fun p ↦ PosSupport.add p.1 p.2) (posPairs M)
    (fun ν p ↦ ⟨fun h ↦ Subtype.ext (show (PosSupport.add p.1 p.2).1 = ν.1 from FormalQSeries.mem_posPairs.mp h), fun h ↦ FormalQSeries.mem_posPairs.mpr (by simpa [PosSupport.add] using congrArg Subtype.val h)⟩)
    (f * g) term hnorm (hf.2.mul hg.2 hnorm.of_norm) fun ν ↦ ?_
  have hsum : ∑ p ∈ posPairs M ν, term p = (f * g).coeff ν * eF ν.1 τ := by
    change ∑ p ∈ posPairs M ν, (f.coeff p.1 * eF p.1.1 τ) * (g.coeff p.2 * eF p.2.1 τ) = (∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2) * eF ν.1 τ
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp ↦ by rw [mul_mul_mul_comm, ← eF_add, FormalQSeries.mem_posPairs.mp hp]
  exact ⟨hsum, hsum ▸ norm_sum_le _ _⟩

private lemma qSeriesEval_pow {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ} {τ : HilbertHalfSpace F} {A : ℂ}
    (hf : QSeriesEval f τ A) : ∀ k : ℕ, QSeriesEval (f ^ k) τ (A ^ k)
  | 0 => by simpa using qSeriesEval_one τ | k + 1 => by simpa [pow_succ] using qSeriesEval_mul (qSeriesEval_pow hf k) hf

private lemma qSeriesEval_prod_X_sub_C_coeff {ι : Type*} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (f : ι → FormalQSeries F M ℂ)
    (v : ι → ℂ) (τ : HilbertHalfSpace F) (s : Finset ι) (hf : ∀ i ∈ s, QSeriesEval (f i) τ (v i)) (k : ℕ) :
    QSeriesEval ((∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff k) τ ((∏ i ∈ s, (Polynomial.X - Polynomial.C (v i))).coeff k) := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
      simp only [Finset.prod_empty, Polynomial.coeff_one]; split_ifs
      · exact qSeriesEval_one τ
      · have hz (ν : PosSupport M) : (0 : FormalQSeries F M ℂ).coeff ν * eF ν.1 τ = 0 := zero_mul _
        exact ⟨summable_zero.congr fun ν ↦ by rw [hz, norm_zero], hasSum_zero.congr_fun fun ν ↦ hz ν⟩
  | @insert a s has ih =>
      have ha := hf a (Finset.mem_insert_self a s); have hs := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert has, Finset.prod_insert has, sub_mul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp only [Polynomial.coeff_X_mul_zero, zero_sub]; exact qSeriesEval_neg (qSeriesEval_mul ha (ih hs 0))
      | succ k' => simp only [Polynomial.coeff_X_mul]; rw [sub_eq_add_neg (b := f a * _), sub_eq_add_neg (b := v a * _)]
                   exact qSeriesEval_add (ih hs k') (qSeriesEval_neg (qSeriesEval_mul ha (ih hs (k' + 1))))

private lemma summable_norm_eF_quadExp {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) (a : F) (τ : HilbertHalfSpace F) :
    Summable (fun x : 𝓞 F ↦ ‖eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ‖) := by
  let τ_im : HilbertHalfSpace F := fun w ↦ ⟨Complex.I * (τ w).im, by simp [(τ w).im_pos]⟩
  refine (Complex.reCLM.summable (summable_rmThetaTerm he hn τ_im a 0)).congr fun x ↦ ?_
  have hre : ‖eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ‖ = Real.exp (-Real.pi * (n : ℝ) * ∑ w : InfinitePlace F, realEmb w e * realEmb w ((x : F) + a) ^ 2 * (τ w).im) := by
    rw [eF, Complex.norm_exp]; congr 1; rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show 2 * Real.pi * Complex.I * (((realEmb w (((n : F) / 2) * e * ((x : F) + a) ^ 2) : ℝ) : ℂ) * (τ w : ℂ)) = ((2 * Real.pi * realEmb w (((n : F) / 2) * e * ((x : F) + a) ^ 2) : ℝ) : ℂ) * (Complex.I * (τ w : ℂ)) by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im, zero_mul, sub_zero, map_mul, map_div₀, map_natCast, map_pow, map_ofNat]; ring
  have him : rmThetaTerm e n τ_im a 0 x = (Real.exp (-Real.pi * (n : ℝ) * ∑ w : InfinitePlace F, realEmb w e * realEmb w ((x : F) + a) ^ 2 * (τ w).im) : ℂ) := by
    rw [rmThetaTerm, Complex.ofReal_exp]; congr 1; rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    have htw : (τ_im w : ℂ) = Complex.I * ((τ w).im : ℂ) := rfl
    rw [htw, show (0 : RMComplexSpace F) w = 0 from rfl, mul_zero, add_zero, ← Complex.ofReal_pow]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]; ring
  rw [him, Complex.reCLM_apply, Complex.ofReal_re, hre]

private lemma qSeriesEval_quadSum (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) (a : F)
    (hq : ∀ x : 𝓞 F, ((n : F) / 2) * e * ((x : F) + a) ^ 2 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧ (((n : F) / 2) * e * ((x : F) + a) ^ 2 = 0 ∨ NumberField.IsTotallyPositive (((n : F) / 2) * e * ((x : F) + a) ^ 2)))
    (hf : ∀ ν : F, {x : 𝓞 F | ((n : F) / 2) * e * ((x : F) + a) ^ 2 = ν}.Finite) (c : 𝓞 F → ℂ) (hc : ∀ x : 𝓞 F, ‖c x‖ = 1) (τ : HilbertHalfSpace F) :
    QSeriesEval (M := M) ⟨fun ν ↦ ∑ x ∈ (hf ν.1).toFinset, c x⟩ τ (∑' x : 𝓞 F, c x * eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ) := by
  classical
  have hnorm : Summable (fun x : 𝓞 F ↦ ‖c x * eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ‖) := (summable_norm_eF_quadExp he hn a τ).congr fun x ↦ by rw [norm_mul, hc, one_mul]
  refine qSeriesEval_of_proj (fun x ↦ ⟨_, hq x⟩) (fun ν ↦ (hf ν.1).toFinset) (fun ν x ↦ by simp [Subtype.ext_iff]) _ _ hnorm hnorm.of_norm.hasSum fun ν ↦ ?_
  have hsum : ∑ x ∈ (hf ν.1).toFinset, c x * eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ = (∑ x ∈ (hf ν.1).toFinset, c x) * eF ν.1 τ := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx]
  exact ⟨hsum, hsum ▸ norm_sum_le _ _⟩

open Classical in
/-- Canonical inclusion of formal `q`-series along an inclusion of fractional ideals `M₁ ≤ M₂`. -/
def formalQSeriesOfLe {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) (R : Type*) [CommRing R] : FormalQSeries F M₁ R →+* FormalQSeries F M₂ R where
  toFun f := ⟨fun ν ↦ if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0⟩
  map_zero' := by ext ν; change (if h : _ then (0 : R) else 0) = 0; simp
  map_add' f g := by ext ν; change (if h : _ then f.coeff _ + g.coeff _ else 0) = (if h : _ then f.coeff _ else 0) + (if h : _ then g.coeff _ else 0); split_ifs <;> simp
  map_one' := by
    ext ν; change (if h : _ then (if (⟨ν.1, h, ν.2.2⟩ : PosSupport M₁) = PosSupport.zero M₁ then (1 : R) else 0) else 0) = if ν = PosSupport.zero M₂ then (1 : R) else 0
    rcases eq_or_ne ν (PosSupport.zero M₂) with rfl | hne; · simp [PosSupport.zero, FractionalIdeal.zero_mem]
    · split_ifs with h1 h2; exact absurd (Subtype.ext (congrArg (Subtype.val : PosSupport M₁ → F) h2) : ν = PosSupport.zero M₂) hne; all_goals rfl
  map_mul' f g := by
    ext ν; change (if h : ν.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then ∑ p ∈ posPairs M₁ ⟨ν.1, h, ν.2.2⟩, f.coeff p.1 * g.coeff p.2 else 0) =
      ∑ p ∈ posPairs M₂ ν, (if h₁ : p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then f.coeff ⟨p.1.1, h₁, p.1.2.2⟩ else 0) * (if h₂ : p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) then g.coeff ⟨p.2.1, h₂, p.2.2.2⟩ else 0)
    split_ifs with hν
    · rw [← Finset.sum_filter_of_ne (p := fun p : PosSupport M₂ × PosSupport M₂ ↦ p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F))
          fun p _ hp ↦ by by_cases h1 : p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) <;> by_cases h2 : p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) <;> simp [h1, h2] at hp ⊢]
      exact Finset.sum_bij (fun p _ ↦ (⟨p.1.1, hle p.1.2.1, p.1.2.2⟩, ⟨p.2.1, hle p.2.2.1, p.2.2.2⟩))
        (fun p hp ↦ Finset.mem_filter.mpr ⟨FormalQSeries.mem_posPairs.mpr (by simpa using FormalQSeries.mem_posPairs.mp hp), p.1.2.1, p.2.2.1⟩)
        (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg (fun x : PosSupport M₂ × PosSupport M₂ ↦ x.1.1) h)) (Subtype.ext (congrArg (fun x : PosSupport M₂ × PosSupport M₂ ↦ x.2.1) h)))
        (fun q hq ↦ by obtain ⟨hq1, h1, h2⟩ := Finset.mem_filter.mp hq; exact ⟨(⟨q.1.1, h1, q.1.2.2⟩, ⟨q.2.1, h2, q.2.2.2⟩), FormalQSeries.mem_posPairs.mpr (by simpa using FormalQSeries.mem_posPairs.mp hq1), rfl⟩)
        (fun p _ ↦ by simp only [p.1.2.1, p.2.2.1, ↓reduceDIte])
    · symm; exact Finset.sum_eq_zero fun p hp ↦ by by_cases h1 : p.1.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F) <;> by_cases h2 : p.2.1 ∈ (M₁ : FractionalIdeal (𝓞 F)⁰ F); exact absurd (FormalQSeries.mem_posPairs.mp hp ▸ Submodule.add_mem _ h1 h2) hν; all_goals simp [h1, h2]

/-! ### Part 1: Common augmented `q`-lattice `rmAugQLattice` and `rmThetaQLatticeToAug` -/

/-- Quadratic `q`-exponent `((n : F) / 2) * e * (x + r * α(δ))²` of the 2-torsion theta series. -/
def rmTwoTorsionQuadExp (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (δ : RMTwoTorsionIndex P) (x : 𝓞 F) : F := ((n : F) / 2) * e * ((x : F) + (r : F) * rmTwoTorsionLift0 P δ) ^ 2
/-- Common augmented `q`-lattice containing `rmThetaQLattice` and all `rmTwoTorsionQuadExp`. -/
def rmAugQLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 ((rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 : F)⁻¹ * e))
    (fun h ↦ (rmThetaQLattice P he.2.1 _).ne_zero (le_bot_iff.mp (le_sup_left.trans h.le)))
theorem rmThetaQLattice_le_rmAugQLattice (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') : FractionalIdeal (𝓞 F)⁰ F) ≤ rmAugQLattice P he hn hr := le_sup_left
/-- Canonical inclusion `FormalQSeries F (rmThetaQLattice ...) R →+* FormalQSeries F (rmAugQLattice ...) R`. -/
def rmThetaQLatticeToAug (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (R : Type*) [CommRing R] :
    FormalQSeries F (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R →+* FormalQSeries F (rmAugQLattice P he hn hr) R :=
  formalQSeriesOfLe (rmThetaQLattice_le_rmAugQLattice P he hn hr) R
open Classical in
theorem rmThetaQLatticeToAug_constCoeff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {R : Type*} [CommRing R]
    (f : FormalQSeries F (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R) :
    (rmThetaQLatticeToAug P he hn hr R f).coeff (PosSupport.zero (rmAugQLattice P he hn hr)) = f.coeff (PosSupport.zero _) := by
  dsimp [rmThetaQLatticeToAug, formalQSeriesOfLe, PosSupport.zero]; simp [FractionalIdeal.zero_mem]
theorem isUnit_rmThetaQLatticeToAug (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {R : Type*} [CommRing R]
    {f : FormalQSeries F (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R} (hf : IsUnit f) : IsUnit (rmThetaQLatticeToAug P he hn hr R f) := hf.map _
open Classical in
theorem rmThetaQLatticeToAug_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : FormalQSeries F (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) R) :
    TateCuspData.mapFormalQSeries φ (rmThetaQLatticeToAug P he hn hr R f) = rmThetaQLatticeToAug P he hn hr S (TateCuspData.mapFormalQSeries φ f) := by
  ext ν; simp only [TateCuspData.mapFormalQSeries, rmThetaQLatticeToAug, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; split_ifs <;> simp
open Classical in
theorem hasSum_rmThetaQLatticeToAug (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (f : FormalQSeries F (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) ℂ) {τ : HilbertHalfSpace F} {S : ℂ} (hf : HasSum (fun ν : PosSupport _ ↦ f.coeff ν * eF ν.1 τ) S) :
    HasSum (fun ν : PosSupport (rmAugQLattice P he hn hr) ↦ (rmThetaQLatticeToAug P he hn hr ℂ f).coeff ν * eF ν.1 τ) S := by
  let ι : PosSupport (rmThetaQLattice P he.2.1 _) → PosSupport (rmAugQLattice P he hn hr) := fun ν ↦ ⟨ν.1, rmThetaQLattice_le_rmAugQLattice P he hn hr ν.2.1, ν.2.2⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  refine (Function.Injective.hasSum_iff hι fun ν hν ↦ ?_).mp (hf.congr_fun fun ν ↦ ?_)
  · simp [rmThetaQLatticeToAug, formalQSeriesOfLe, show ν.1 ∉ _ from fun h ↦ hν ⟨⟨ν.1, h, ν.2.2⟩, rfl⟩]
  · simp [rmThetaQLatticeToAug, formalQSeriesOfLe, ι, ν.2.1]
open Classical in
private lemma qSeriesEval_rmThetaQLatticeToAug_level (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) :
    QSeriesEval (rmThetaQLatticeToAug P he hn hr ℂ (rmLevelThetaNullQSeries P he hn hr s (zetaLevelComplex P e n r))) τ (rmLevelThetaCoord P e n r τ s 0) := by
  let ι : PosSupport (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) → PosSupport (rmAugQLattice P he hn hr) := fun ν ↦ ⟨ν.1, rmThetaQLattice_le_rmAugQLattice P he hn hr ν.2.1, ν.2.2⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hζ1 (x : 𝓞 F) : ‖((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ)‖ = 1 := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow]; dsimp [zetaLevelComplex]; rw [show 2 * Real.pi * Complex.I / (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) = ((2 * Real.pi / (Nat.card (RMLevelIndex P e (r * r * n)) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_zpow]
  have hnorm_sub := (qSeriesEval_quadSum _ he.2.1 hn.pos.ne' ((r : F) * rmLevelU0 P e (r * r * n) s) (rmLevelQuadExp_mem_posSupport P he hn hr s) (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s) (fun x ↦ ((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ)) hζ1 τ).1
  refine ⟨(Function.Injective.summable_iff hι fun ν hν ↦ ?_).mp (hnorm_sub.congr fun ν ↦ congrArg (fun z ↦ ‖z * eF ν.1 τ‖) ?_), hasSum_rmThetaQLatticeToAug P he hn hr _ (hasSum_rmLevelThetaCoord_zero_eq_qSeries P he hn hr τ s)⟩
  · simp [rmThetaQLatticeToAug, formalQSeriesOfLe, show ν.1 ∉ _ from fun h ↦ hν ⟨⟨ν.1, h, ν.2.2⟩, rfl⟩]
  · simp only [rmThetaQLatticeToAug, formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ι, ν.2.1, ↓reduceDIte]; rfl

/-! ### Part 2: Formal `q`-series for `rmTwoTorsionTheta4` -/

omit [NumberField.IsTotallyReal F] in
private lemma two_mul_rmTwoTorsionLift0_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (δ : RMTwoTorsionIndex P) : (2 : F) * rmTwoTorsionLift0 P δ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  classical dsimp only [rmTwoTorsionLift0]; split_ifs
  · rw [mul_zero]; exact FractionalIdeal.zero_mem _
  · have h : (Quotient.out δ.1 : rmHalfIdeal0 F).1 ∈ (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := (Quotient.out δ.1 : rmHalfIdeal0 F).2
    rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h; obtain ⟨u, _, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
omit [NumberField.IsTotallyReal F] in
private lemma two_mul_rmTwoTorsionLift1_mem_dual (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) (δ : RMTwoTorsionIndex P) :
    (2 : F) * e * rmTwoTorsionLift1 P δ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  classical dsimp only [rmTwoTorsionLift1]; split_ifs
  · rw [mul_zero]; exact FractionalIdeal.zero_mem _
  · have h : (Quotient.out δ.2 : rmHalfIdeal1 P).1 ∈ (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := (Quotient.out δ.2 : rmHalfIdeal1 P).2
    rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h; obtain ⟨u, hu, hy⟩ := h; rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P] at hu
    rw [show (2 : F) * e * (Quotient.out δ.2 : rmHalfIdeal1 P).1 = e * u by rw [hy]; linear_combination (e * u) * (mul_inv_cancel₀ (two_ne_zero : (2 : F) ≠ 0))]; simpa only [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] using FractionalIdeal.mul_mem_mul he hu
theorem rmTwoTorsionQuadExp_mem_posSupport (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (δ : RMTwoTorsionIndex P) (x : 𝓞 F) :
    rmTwoTorsionQuadExp P e n r δ x ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) ∧ (rmTwoTorsionQuadExp P e n r δ x = 0 ∨ NumberField.IsTotallyPositive (rmTwoTorsionQuadExp P e n r δ x)) := by
  have h2x : (2 : F) * ((x : F) + (r : F) * rmTwoTorsionLift0 P δ) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_add, mul_left_comm]; exact Submodule.add_mem _ ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨2 * x, by rw [map_mul, map_ofNat]⟩) (by simpa [Algebra.smul_def] using Submodule.smul_mem _ (r : 𝓞 F) (two_mul_rmTwoTorsionLift0_mem P δ))
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp h2x; refine ⟨(le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 : F)⁻¹ * e) ≤ _) ?_, ?_⟩
  · rw [show rmTwoTorsionQuadExp P e n r δ x = ((n : 𝓞 F) * m ^ 2 : 𝓞 F) • ((8 : F)⁻¹ * e) by rw [Algebra.smul_def, map_mul, map_pow, map_natCast, hm]; simp only [rmTwoTorsionQuadExp]; ring]; exact Submodule.smul_mem _ _ (FractionalIdeal.mem_spanSingleton_self _ _)
  · by_cases hx : (x : F) + (r : F) * rmTwoTorsionLift0 P δ = 0; · exact Or.inl (by simp [rmTwoTorsionQuadExp, hx])
    · have hn2 : NumberField.IsTotallyPositive ((n : F) / 2) := by rw [show (n : F) / 2 = (((n : ℚ) / 2 : ℚ) : F) by push_cast; rfl]; exact NumberField.isTotallyPositive_ratCast (half_pos (Nat.cast_pos.mpr hn.pos))
      exact Or.inr ((hn2.mul he.2.1).mul (NumberField.isTotallyPositive_sq hx))
theorem finite_rmTwoTorsionQuadExp_fiber (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : NumberField.IsTotallyPositive e) {n r : ℕ} (hn : n ≠ 0) (δ : RMTwoTorsionIndex P) (ν : F) :
    {x : 𝓞 F | rmTwoTorsionQuadExp P e n r δ x = ν}.Finite := by
  by_cases hne : ({x : 𝓞 F | rmTwoTorsionQuadExp P e n r δ x = ν}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne; have hc : ((n : F) / 2) * e ≠ 0 := mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero) (ne_zero_of_isTotallyPositive he)
    have hsub : {x : 𝓞 F | rmTwoTorsionQuadExp P e n r δ x = ν} ⊆ Subtype.val ⁻¹' ({(x₀ : F), -(x₀ : F) - 2 * ((r : F) * rmTwoTorsionLift0 P δ)} : Set F) := fun x hx ↦ by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hc (hx.trans hx₀.symm)) with h | h; · exact Or.inl (show (x : F) = (x₀ : F) by linear_combination h)
      · exact Or.inr (Set.mem_singleton_iff.mpr (show (x : F) = -(x₀ : F) - 2 * ((r : F) * rmTwoTorsionLift0 P δ) by linear_combination h))
    exact ((Set.toFinite _).preimage Subtype.val_injective.injOn).subset hsub
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
/-- Sign exponent `Tr_{F/ℚ}(2 n r e m β(δ)).num : ℤ` for the `±1` coefficient in `rmTwoTorsionTheta4`. -/
def rmTwoTorsionSignInt (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) (δ : RMTwoTorsionIndex P) (m : 𝓞 F) : ℤ := (Algebra.trace ℚ F (2 * (n : F) * (r : F) * e * (m : F) * rmTwoTorsionLift1 P δ)).num
/-- Base `±1`-coefficient formal `q`-series whose 4th power is `rmTwoTorsionTheta4QSeries`. -/
def rmTwoTorsionThetaBaseQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (δ : RMTwoTorsionIndex P) (R : Type*) [CommRing R] :
    FormalQSeries F (rmAugQLattice P he hn hr) R where coeff ν := ∑ m ∈ (finite_rmTwoTorsionQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) δ ν.1).toFinset, (((-1 : Rˣ) ^ rmTwoTorsionSignInt P e n r δ m : Rˣ) : R)
/-- Formal `q`-series of `rmTwoTorsionTheta4 P e n r τ δ` over any commutative ring `R`. -/
def rmTwoTorsionTheta4QSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (δ : RMTwoTorsionIndex P) (R : Type*) [CommRing R] :
    FormalQSeries F (rmAugQLattice P he hn hr) R := rmTwoTorsionThetaBaseQSeries P he hn hr δ R ^ 4
theorem rmTwoTorsionTheta4QSeries_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (δ : RMTwoTorsionIndex P) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    TateCuspData.mapFormalQSeries φ (rmTwoTorsionTheta4QSeries P he hn hr δ R) = rmTwoTorsionTheta4QSeries P he hn hr δ S := by
  have hneg : Units.map φ.toMonoidHom (-1 : Rˣ) = (-1 : Sˣ) := Units.ext (by simp)
  have hbase : TateCuspData.mapFormalQSeries φ (rmTwoTorsionThetaBaseQSeries P he hn hr δ R) = rmTwoTorsionThetaBaseQSeries P he hn hr δ S := by
    ext ν; simp only [TateCuspData.mapFormalQSeries, rmTwoTorsionThetaBaseQSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [show φ ↑((-1 : Rˣ) ^ rmTwoTorsionSignInt P e n r δ m) = ↑(Units.map φ.toMonoidHom ((-1 : Rˣ) ^ rmTwoTorsionSignInt P e n r δ m)) from (Units.coe_map φ.toMonoidHom _).symm, map_zpow, hneg]
  rw [rmTwoTorsionTheta4QSeries, map_pow, hbase, rmTwoTorsionTheta4QSeries]
open Classical in
theorem rmTwoTorsionTheta4QSeries_constCoeff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (δ : RMTwoTorsionIndex P) (R : Type*) [CommRing R] :
    (rmTwoTorsionTheta4QSeries P he hn hr δ R).coeff (PosSupport.zero (rmAugQLattice P he hn hr)) = if δ.1 = 0 then 1 else 0 := by
  have hcoeff : ((n : F) / 2) * e ≠ 0 := mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn.pos.ne') two_ne_zero) (ne_zero_of_isTotallyPositive he.2.1)
  change FormalQSeries.constCoeffHom (rmTwoTorsionThetaBaseQSeries P he hn hr δ R ^ 4) = _; rw [map_pow]; split_ifs with h0
  · have hα_mem : rmTwoTorsionLift0 P δ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by dsimp only [rmTwoTorsionLift0]; split_ifs; exact FractionalIdeal.zero_mem _; exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F))).mp ((Quotient.out_eq δ.1).trans h0)
    obtain ⟨m₀, hm₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hα_mem
    have hfin : (finite_rmTwoTorsionQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) δ (PosSupport.zero (rmAugQLattice P he hn hr)).1).toFinset = {-(r : 𝓞 F) * m₀} := by
      ext m; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton, rmTwoTorsionQuadExp, PosSupport.zero]; rw [mul_eq_zero, or_iff_right hcoeff, sq_eq_zero_iff]
      refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by subst h; simp [hm₀]⟩; change (m : F) = algebraMap (𝓞 F) F (-(r : 𝓞 F) * m₀); simp only [map_mul, map_neg, map_natCast, hm₀, neg_mul]; exact eq_neg_of_add_eq_zero_left h
    change (∑ m ∈ _, _) ^ 4 = 1; rw [hfin, Finset.sum_singleton, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, show rmTwoTorsionSignInt P e n r δ (-(r : 𝓞 F) * m₀) * ((4 : ℕ) : ℤ) = 2 * (2 * rmTwoTorsionSignInt P e n r δ (-(r : 𝓞 F) * m₀)) by ring, zpow_mul, show (-1 : Rˣ) ^ (2 : ℤ) = 1 by ext; simp, one_zpow, Units.val_one]
  · have hfin : (finite_rmTwoTorsionQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) δ (PosSupport.zero (rmAugQLattice P he hn hr)).1).toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro m hm; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, rmTwoTorsionQuadExp, PosSupport.zero] at hm; rw [mul_eq_zero, or_iff_right hcoeff, sq_eq_zero_iff] at hm
      have hr_F : (r : F) = 2 * ((r / 2 : ℕ) : F) + 1 := by exact_mod_cast (show r = 2 * (r / 2) + 1 by have := Nat.div_add_mod r 2; have := Nat.odd_iff.mp hr; omega)
      have hα_mem : rmTwoTorsionLift0 P δ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [show rmTwoTorsionLift0 P δ = (r : F) * rmTwoTorsionLift0 P δ - ((r / 2 : ℕ) : 𝓞 F) • ((2 : F) * rmTwoTorsionLift0 P δ) by rw [hr_F, Algebra.smul_def]; simp; ring]
        exact Submodule.sub_mem _ ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨-m, by simp [eq_neg_of_add_eq_zero_right hm]⟩) (Submodule.smul_mem _ _ (two_mul_rmTwoTorsionLift0_mem P δ))
      have hne0 : δ ≠ 0 := fun hd ↦ h0 (by simp [hd]); exact h0 <| (Quotient.out_eq δ.1).symm.trans <| (Submodule.Quotient.mk_eq_zero _).mpr <| show (Quotient.out δ.1 : rmHalfIdeal0 F).1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) by simpa [rmTwoTorsionLift0, hne0] using hα_mem
    change (∑ m ∈ _, _) ^ 4 = 0; rw [hfin, Finset.sum_empty, zero_pow (by norm_num)]
omit [NumberField.IsTotallyReal F] in
private lemma trace_int_of_mem_dual {x : F} (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ∃ k : ℤ, Algebra.trace ℚ F x = k :=
  let ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)).mp hx 1 (FractionalIdeal.one_mem_one _); ⟨k, by simpa [Algebra.traceForm_apply] using hk.symm⟩
private lemma trace_eq_sum_realEmb_c (x : F) : (Algebra.trace ℚ F x : ℂ) = ∑ w : InfinitePlace F, (realEmb w x : ℂ) := by rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
private lemma qSeriesEval_rmTwoTorsionTheta4QSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) :
    QSeriesEval (rmTwoTorsionTheta4QSeries P he hn hr δ ℂ) τ (rmTwoTorsionTheta4 P e n r τ δ) := by
  let α := rmTwoTorsionLift0 P δ; let β := rmTwoTorsionLift1 P δ; let c : 𝓞 F → ℂ := fun m ↦ (((-1 : ℂˣ) ^ rmTwoTorsionSignInt P e n r δ m : ℂˣ) : ℂ)
  have hpow4 : QSeriesEval (rmTwoTorsionTheta4QSeries P he hn hr δ ℂ) τ ((∑' m : 𝓞 F, c m * eF (rmTwoTorsionQuadExp P e n r δ m) τ) ^ 4) :=
    qSeriesEval_pow (qSeriesEval_quadSum (rmAugQLattice P he hn hr) he.2.1 hn.pos.ne' ((r : F) * α) (rmTwoTorsionQuadExp_mem_posSupport P he hn hr δ)
      (finite_rmTwoTorsionQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) δ) c (fun m ↦ by simp [c, Units.val_zpow_eq_zpow_val]) τ) 4
  let Φ : ℂ := 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * ((r : ℂ) ^ 2 * (realEmb w α : ℂ) * (realEmb w β : ℂ))
  have hΦ4 : Complex.exp Φ ^ 4 = 1 := by
    obtain ⟨k, hk⟩ := trace_int_of_mem_dual (x := (4 : F) * e * α * β) (by rw [show (4 : F) * e * α * β = ((2 : F) * e * β) * ((2 : F) * α) by ring]; simpa only [mul_one] using FractionalIdeal.mul_mem_mul (two_mul_rmTwoTorsionLift1_mem_dual P he.1 δ) (two_mul_rmTwoTorsionLift0_mem P δ))
    have hk4 : (4 : ℂ) * (Algebra.trace ℚ F (e * α * β) : ℂ) = (k : ℂ) := by have := congrArg (fun q : ℚ ↦ (q : ℂ)) hk; rw [show (4 : F) * e * α * β = (4 : ℚ) • (e * α * β) by rw [Rat.smul_def, Rat.cast_ofNat]; ring, map_smul, smul_eq_mul] at this; simpa using this
    have htr : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * ((r : ℂ) ^ 2 * (realEmb w α : ℂ) * (realEmb w β : ℂ)) = (n : ℂ) * (r : ℂ) ^ 2 * (Algebra.trace ℚ F (e * α * β) : ℂ) := by
      rw [trace_eq_sum_realEmb_c, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, Complex.ofReal_mul]; push_cast; ring
    rw [← Complex.exp_natCast_mul, show (4 : ℕ) * Φ = (((n * r ^ 2 : ℤ) * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by dsimp only [Φ]; rw [htr]; push_cast; linear_combination (2 * Real.pi * Complex.I * (n : ℂ) * (r : ℂ) ^ 2) * hk4, Complex.exp_int_mul_two_pi_mul_I]
  have hterm (m : 𝓞 F) : Complex.exp Φ * (c m * eF (rmTwoTorsionQuadExp P e n r δ m) τ) = Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
      ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 * (τ w : ℂ) + 2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) * ((r : ℂ) * (realEmb w β : ℂ)))) := by
    obtain ⟨k, hk⟩ := trace_int_of_mem_dual (x := (2 : F) * (n : F) * (r : F) * e * (m : F) * β) (by rw [show (2 : F) * (n : F) * (r : F) * e * (m : F) * β = (((n * r : ℕ) : 𝓞 F) * m : 𝓞 F) • ((2 : F) * e * β) by simp only [Algebra.smul_def, map_mul, map_natCast]; push_cast; ring]; exact Submodule.smul_mem _ _ (two_mul_rmTwoTorsionLift1_mem_dual P he.1 δ))
    have htr_c : (rmTwoTorsionSignInt P e n r δ m : ℂ) * (Real.pi * Complex.I) = 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) * ((realEmb w (m : F) : ℂ) * ((r : ℂ) * (realEmb w β : ℂ))) := by
      have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) (show (rmTwoTorsionSignInt P e n r δ m : ℚ) = Algebra.trace ℚ F ((2 : F) * (n : F) * (r : F) * e * (m : F) * β) by dsimp only [rmTwoTorsionSignInt]; rw [hk, Rat.num_intCast])
      push_cast at hc; rw [hc, trace_eq_sum_realEmb_c, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_ofNat, map_natCast, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]; ring
    rw [show c m = ((-1 : ℂ) ^ rmTwoTorsionSignInt P e n r δ m) by simp [c, Units.val_zpow_eq_zpow_val], ← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul, htr_c, eF, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [Φ, rmTwoTorsionQuadExp, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, map_div₀, map_natCast, map_pow, map_add, map_ofNat, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_ofNat]; ring
  have hsum_cm : Summable (fun m : 𝓞 F ↦ c m * eF (rmTwoTorsionQuadExp P e n r δ m) τ) := ((summable_norm_eF_quadExp he.2.1 hn.pos.ne' ((r : F) * α) τ).congr fun m ↦ by rw [norm_mul, show ‖c m‖ = 1 by simp [c, Units.val_zpow_eq_zpow_val], one_mul]; rfl).of_norm
  suffices hS : (∑' m : 𝓞 F, c m * eF (rmTwoTorsionQuadExp P e n r δ m) τ) ^ 4 = rmTwoTorsionTheta4 P e n r τ δ by rwa [hS] at hpow4
  rw [rmTwoTorsionTheta4_eq_fourier P he hn hr τ δ, ← one_mul ((∑' m : 𝓞 F, _) ^ 4), ← hΦ4, ← mul_pow, ← hsum_cm.tsum_mul_left]; congr 1; exact tsum_congr hterm
theorem hasSum_rmTwoTorsionTheta4_eq_qSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) :
    HasSum (fun ν : PosSupport (rmAugQLattice P he hn hr) ↦ (rmTwoTorsionTheta4QSeries P he hn hr δ ℂ).coeff ν * eF ν.1 τ) (rmTwoTorsionTheta4 P e n r τ δ) :=
  (qSeriesEval_rmTwoTorsionTheta4QSeries P he hn hr τ δ).2

/-! ### Part 3: Formal `q`-series for `rmAugE0` -/

/-- Formal `q`-series of `rmAugE0 P e n r τ` over any commutative ring `R`. -/
def rmAugE0QSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (R : Type*) [CommRing R] : FormalQSeries F (rmAugQLattice P he hn hr) R :=
  letI := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
  (∏ δ : RMTwoTorsionIndex P, (Polynomial.X - Polynomial.C (rmTwoTorsionTheta4QSeries P he hn hr δ R))).coeff (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)
theorem rmAugE0QSeries_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    TateCuspData.mapFormalQSeries φ (rmAugE0QSeries P he hn hr R) = rmAugE0QSeries P he hn hr S := by
  let := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P); dsimp only [rmAugE0QSeries]; rw [← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom, map_prod]
  simp only [map_sub, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C]; congr 2; exact Finset.prod_congr rfl fun δ _ ↦ by rw [rmTwoTorsionTheta4QSeries_map]
omit [NumberField.IsTotallyReal F] in
private lemma card_halfIdeal0_quot : Nat.card (rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) = 2 ^ Module.finrank ℚ F := by
  let I₂ : Ideal (𝓞 F) := Ideal.span {(2 : 𝓞 F)}
  have hmem (x : 𝓞 F) : (x : F) / 2 ∈ rmHalfIdeal0 F := by
    change (x : F) / 2 ∈ (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ
    rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]; exact ⟨(x : F), (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩, by ring⟩
  let g : 𝓞 F →+ (rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) :=
    { toFun := fun x ↦ Submodule.Quotient.mk ⟨(x : F) / 2, hmem x⟩, map_zero' := by rw [show (⟨((0 : 𝓞 F) : F) / 2, hmem 0⟩ : rmHalfIdeal0 F) = 0 by ext; simp, Submodule.Quotient.mk_zero], map_add' := fun x y ↦ by rw [← Submodule.Quotient.mk_add]; congr 1; ext; simp [add_div] }
  have hsurj : Function.Surjective g := fun q ↦ by
    induction q using Quotient.inductionOn' with | h y =>
    have hy : y.1 ∈ (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := y.2
    rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hy; obtain ⟨u, hu, hyu⟩ := hy; obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hu; exact ⟨x, congrArg Submodule.Quotient.mk (Subtype.ext (by change algebraMap (𝓞 F) F x / 2 = y.1; rw [hx, hyu]; ring))⟩
  have hker : g.ker = I₂.toAddSubgroup := by
    ext x; simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, I₂, Ideal.mem_span_singleton]; change Submodule.Quotient.mk (⟨(x : F) / 2, hmem x⟩ : rmHalfIdeal0 F) = 0 ↔ _; rw [Submodule.Quotient.mk_eq_zero]; change (x : F) / 2 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ↔ ∃ y, x = 2 * y; rw [FractionalIdeal.mem_one_iff]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, Subtype.ext (by change (x : F) = algebraMap (𝓞 F) F (2 * z); rw [map_mul, map_ofNat, (hz : (z : F) = _)]; ring)⟩, fun ⟨z, hz⟩ ↦ ⟨z, by change (z : F) = (x : F) / 2; rw [hz]; change (z : F) = algebraMap (𝓞 F) F (2 * z) / 2; rw [map_mul, map_ofNat]; ring⟩⟩
  have heq : (𝓞 F ⧸ I₂) ≃+ (rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans (QuotientAddGroup.quotientKerEquivOfSurjective g hsurj)
  rw [← Nat.card_congr heq.toEquiv, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton, show (2 : 𝓞 F) = algebraMap ℤ (𝓞 F) 2 by simp, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow]; rfl
theorem rmAugE0QSeries_constCoeff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (R : Type*) [CommRing R] : (rmAugE0QSeries P he hn hr R).coeff (PosSupport.zero (rmAugQLattice P he hn hr)) = 1 := by
  classical
  let := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P); let c := FormalQSeries.constCoeffHom (F := F) (M := rmAugQLattice P he hn hr) (R := R)
  change c ((∏ δ : RMTwoTorsionIndex P, (Polynomial.X - Polynomial.C (rmTwoTorsionTheta4QSeries P he hn hr δ R))).coeff _) = 1; rw [← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom, map_prod]; simp only [map_sub, Polynomial.coe_mapRingHom, Polynomial.map_X, Polynomial.map_C]
  have hmap_c : (∏ δ : RMTwoTorsionIndex P, (Polynomial.X - Polynomial.C (c (rmTwoTorsionTheta4QSeries P he hn hr δ R)))) = ∏ δ : RMTwoTorsionIndex P, (Polynomial.X - Polynomial.C (if δ.1 = 0 then (1 : R) else 0)) :=
    Finset.prod_congr rfl fun δ _ ↦ by rw [show c (rmTwoTorsionTheta4QSeries P he hn hr δ R) = _ from rmTwoTorsionTheta4QSeries_constCoeff P he hn hr δ R]
  let S0 := Finset.univ.filter fun δ : RMTwoTorsionIndex P ↦ δ.1 = 0; let S1 := Finset.univ.filter fun δ : RMTwoTorsionIndex P ↦ ¬ δ.1 = 0
  have hprod_split : (∏ δ : RMTwoTorsionIndex P, (Polynomial.X - Polynomial.C (if δ.1 = 0 then (1 : R) else 0))) = (Polynomial.X - 1) ^ S0.card * Polynomial.X ^ S1.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun δ : RMTwoTorsionIndex P ↦ δ.1 = 0)]; congr 1
    · exact (Finset.prod_congr rfl fun δ hδ ↦ by simp only [(Finset.mem_filter.mp hδ).2, ↓reduceIte, map_one]).trans (Finset.prod_const _)
    · exact (Finset.prod_congr rfl fun δ hδ ↦ by simp only [(Finset.mem_filter.mp hδ).2, ↓reduceIte, map_zero, sub_zero]).trans (Finset.prod_const _)
  have hcard_S0 : S0.card = 2 ^ Module.finrank ℚ F := by
    let Q₁ := rmHalfIdeal1 P ⧸ (rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P); have : Finite Q₁ := Finite.of_surjective (fun δ : RMTwoTorsionIndex P ↦ δ.2) fun q ↦ ⟨(0, q), rfl⟩; let : Fintype Q₁ := Fintype.ofFinite Q₁
    have hcard_e : S0.card = Fintype.card Q₁ := Finset.card_bij (fun δ _ ↦ δ.2) (fun _ _ ↦ Finset.mem_univ _) (fun _ h₁ _ h₂ h ↦ Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) h) fun q _ ↦ ⟨(0, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hc := card_rmTwoTorsionIndex P; rw [Nat.card_prod, card_halfIdeal0_quot, show 2 ^ (2 * Module.finrank ℚ F) = 2 ^ Module.finrank ℚ F * 2 ^ Module.finrank ℚ F by rw [← pow_add, two_mul]] at hc
    rw [hcard_e, ← Nat.card_eq_fintype_card]; exact Nat.eq_of_mul_eq_mul_left (by positivity) hc
  have hcard_S1 : S1.card = 2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F := by
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun δ : RMTwoTorsionIndex P ↦ δ.1 = 0); rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_rmTwoTorsionIndex P] at hsum; change S0.card + S1.card = _ at hsum; omega
  rw [hmap_c, hprod_split, hcard_S0, hcard_S1]; conv_lhs => arg 2; rw [← zero_add (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)]
  rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, zero_sub, show 2 ^ Module.finrank ℚ F = 2 * 2 ^ (Module.finrank ℚ F - 1) by conv_lhs => rw [← Nat.sub_add_cancel Module.finrank_pos, pow_add, pow_one, mul_comm], pow_mul, neg_one_sq, one_pow]
theorem isUnit_rmAugE0QSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (R : Type*) [CommRing R] : IsUnit (rmAugE0QSeries P he hn hr R) :=
  (isUnit_iff_constCoeff_formalQSeries _).mpr (by rw [rmAugE0QSeries_constCoeff]; exact isUnit_one)
theorem hasSum_rmAugE0_eq_qSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    HasSum (fun ν : PosSupport (rmAugQLattice P he hn hr) ↦ (rmAugE0QSeries P he hn hr ℂ).coeff ν * eF ν.1 τ) (rmAugE0 P e n r τ) := by
  let := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P); rw [rmAugE0_eq_coeff_prod]; exact (qSeriesEval_prod_X_sub_C_coeff _ _ τ Finset.univ (fun δ _ ↦ qSeriesEval_rmTwoTorsionTheta4QSeries P he hn hr τ δ) _).2
theorem rmAugE0_eq_eval_qSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) :
    rmAugE0 P e n r τ = ∑' ν : PosSupport (rmAugQLattice P he hn hr), (rmAugE0QSeries P he hn hr ℂ).coeff ν * eF ν.1 τ := (hasSum_rmAugE0_eq_qSeries P he hn hr τ).tsum_eq.symm

/-! ### Part 4: Augmented theta-null ratio `q`-series `rmAugNullRatioQSeries` -/

/-- Denominator `θ_0(0, q)^(4·2^g)` in `FormalQSeries F (rmAugQLattice ...) R`. -/
def rmAugNullDenomQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F (rmAugQLattice P he hn hr) R := rmThetaQLatticeToAug P he hn hr R (rmLevelThetaNullQSeries P he hn hr 0 ζ) ^ (4 * 2 ^ Module.finrank ℚ F)
/-- Numerator formal `q`-series of `rmAugNullCoords P e n r τ j`. -/
def rmAugNullNumQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (j : RMLevelIndex P e (r * r * n) ⊕ Unit) {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F (rmAugQLattice P he hn hr) R :=
  match j with | Sum.inl s => rmThetaQLatticeToAug P he hn hr R (rmLevelThetaNullQSeries P he hn hr s ζ) ^ (4 * 2 ^ Module.finrank ℚ F) | Sum.inr () => rmAugE0QSeries P he hn hr R
theorem isUnit_rmAugNullDenomQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {R : Type*} [CommRing R] (ζ : Rˣ) :
    IsUnit (rmAugNullDenomQSeries P he hn hr ζ) := (isUnit_rmThetaQLatticeToAug P he hn hr (isUnit_rmLevelThetaNullQSeries_zero P he hn hr ζ)).pow _
/-- Augmented theta-null ratio `q`-series dividing `rmAugNullNumQSeries` by `rmAugNullDenomQSeries`. -/
def rmAugNullRatioQSeries (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (j : RMLevelIndex P e (r * r * n) ⊕ Unit) {R : Type*} [CommRing R] (ζ : Rˣ) :
    FormalQSeries F (rmAugQLattice P he hn hr) R := rmAugNullNumQSeries P he hn hr j ζ * ↑((isUnit_rmAugNullDenomQSeries P he hn hr ζ).unit⁻¹)
theorem rmAugNullRatioQSeries_inl_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {R : Type*} [CommRing R] (ζ : Rˣ) :
    rmAugNullRatioQSeries P he hn hr (Sum.inl 0) ζ = 1 := (isUnit_rmAugNullDenomQSeries P he hn hr ζ).mul_val_inv
theorem rmAugNullRatioQSeries_inr_constCoeff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) {R : Type*} [CommRing R] (ζ : Rˣ) :
    (rmAugNullRatioQSeries P he hn hr (Sum.inr ()) ζ).coeff (PosSupport.zero (rmAugQLattice P he hn hr)) = 1 := by
  let c := FormalQSeries.constCoeffHom (F := F) (M := rmAugQLattice P he hn hr) (R := R)
  have hden : c (rmAugNullDenomQSeries P he hn hr ζ) = 1 := by dsimp only [rmAugNullDenomQSeries]; rw [map_pow]; change (rmThetaQLatticeToAug P he hn hr R (rmLevelThetaNullQSeries P he hn hr 0 ζ)).coeff (PosSupport.zero _) ^ _ = 1; rw [rmThetaQLatticeToAug_constCoeff, rmLevelThetaNullQSeries_constCoeff_zero, one_pow]
  have hmul := congrArg c (isUnit_rmAugNullDenomQSeries P he hn hr ζ).mul_val_inv; rw [map_mul, map_one, hden, one_mul] at hmul; change c (rmAugNullRatioQSeries P he hn hr (Sum.inr ()) ζ) = 1; dsimp only [rmAugNullRatioQSeries, rmAugNullNumQSeries]; rw [map_mul, hmul, mul_one]; exact rmAugE0QSeries_constCoeff P he hn hr R
theorem rmAugNullRatioQSeries_map (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (j : RMLevelIndex P e (r * r * n) ⊕ Unit) {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (ζ : Rˣ) :
    TateCuspData.mapFormalQSeries φ (rmAugNullRatioQSeries P he hn hr j ζ) = rmAugNullRatioQSeries P he hn hr j (Units.map φ.toMonoidHom ζ) := by
  let Φ := TateCuspData.mapFormalQSeries (M := rmAugQLattice P he hn hr) φ
  have hden : Φ (rmAugNullDenomQSeries P he hn hr ζ) = rmAugNullDenomQSeries P he hn hr (Units.map φ.toMonoidHom ζ) := by dsimp only [rmAugNullDenomQSeries, Φ]; rw [map_pow, rmThetaQLatticeToAug_map, rmLevelThetaNullQSeries_map]
  have hinv : Φ ↑((isUnit_rmAugNullDenomQSeries P he hn hr ζ).unit⁻¹) = ↑((isUnit_rmAugNullDenomQSeries P he hn hr (Units.map φ.toMonoidHom ζ)).unit⁻¹) := by
    have h1 : Φ ↑((isUnit_rmAugNullDenomQSeries P he hn hr ζ).unit⁻¹) * rmAugNullDenomQSeries P he hn hr (Units.map φ.toMonoidHom ζ) = 1 := by rw [← hden, ← map_mul, (isUnit_rmAugNullDenomQSeries P he hn hr ζ).val_inv_mul, map_one]
    calc Φ ↑((isUnit_rmAugNullDenomQSeries P he hn hr ζ).unit⁻¹) = Φ ↑((isUnit_rmAugNullDenomQSeries P he hn hr ζ).unit⁻¹) * (rmAugNullDenomQSeries P he hn hr (Units.map φ.toMonoidHom ζ) * ↑((isUnit_rmAugNullDenomQSeries P he hn hr (Units.map φ.toMonoidHom ζ)).unit⁻¹)) := by rw [(isUnit_rmAugNullDenomQSeries P he hn hr (Units.map φ.toMonoidHom ζ)).mul_val_inv, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  have hnum : Φ (rmAugNullNumQSeries P he hn hr j ζ) = rmAugNullNumQSeries P he hn hr j (Units.map φ.toMonoidHom ζ) := by
    rcases j with s | ⟨⟩ <;> [ (dsimp only [rmAugNullNumQSeries, Φ]; rw [map_pow, rmThetaQLatticeToAug_map, rmLevelThetaNullQSeries_map]); exact rmAugE0QSeries_map P he hn hr φ ]
  change Φ (rmAugNullNumQSeries P he hn hr j ζ * ↑((isUnit_rmAugNullDenomQSeries P he hn hr ζ).unit⁻¹)) = _; rw [map_mul, hnum, hinv]; rfl
theorem rmAugNullRatioQSeries_mul_denom (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (j : RMLevelIndex P e (r * r * n) ⊕ Unit) {R : Type*} [CommRing R] (ζ : Rˣ) : rmAugNullRatioQSeries P he hn hr j ζ * rmAugNullDenomQSeries P he hn hr ζ = rmAugNullNumQSeries P he hn hr j ζ := by
  dsimp only [rmAugNullRatioQSeries]; rw [mul_assoc, (isUnit_rmAugNullDenomQSeries P he hn hr ζ).val_inv_mul, mul_one]
theorem hasSum_rmAugNullNum_eq_coords (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) (j : RMLevelIndex P e (r * r * n) ⊕ Unit) :
    HasSum (fun ν : PosSupport (rmAugQLattice P he hn hr) ↦ (rmAugNullNumQSeries P he hn hr j (zetaLevelComplex P e n r)).coeff ν * eF ν.1 τ) (rmAugNullCoords P e n r τ j) := by
  rcases j with s | ⟨⟩
  · exact (qSeriesEval_pow (qSeriesEval_rmThetaQLatticeToAug_level P he hn hr τ s) (4 * 2 ^ Module.finrank ℚ F)).2
  · exact hasSum_rmAugE0_eq_qSeries P he hn hr τ
theorem rmAugNullRatioQSeries_complex_eval (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F) (j : RMLevelIndex P e (r * r * n) ⊕ Unit)
    (h0 : rmAugNullCoords P e n r τ (Sum.inl 0) ≠ 0) {S : ℂ} (hnorm : Summable (fun ν : PosSupport (rmAugQLattice P he hn hr) ↦ ‖(rmAugNullRatioQSeries P he hn hr j (zetaLevelComplex P e n r)).coeff ν * eF ν.1 τ‖))
    (hsum : HasSum (fun ν : PosSupport (rmAugQLattice P he hn hr) ↦ (rmAugNullRatioQSeries P he hn hr j (zetaLevelComplex P e n r)).coeff ν * eF ν.1 τ) S) :
    S = rmAugNullCoords P e n r τ j / rmAugNullCoords P e n r τ (Sum.inl 0) := by
  have hden : QSeriesEval (rmAugNullDenomQSeries P he hn hr (zetaLevelComplex P e n r)) τ (rmAugNullCoords P e n r τ (Sum.inl 0)) := qSeriesEval_pow (qSeriesEval_rmThetaQLatticeToAug_level P he hn hr τ 0) _
  have hmul := (qSeriesEval_mul ⟨hnorm, hsum⟩ hden).2; rw [rmAugNullRatioQSeries_mul_denom] at hmul; exact eq_div_of_mul_eq h0 (hmul.unique (hasSum_rmAugNullNum_eq_coords P he hn hr τ j))

end Lib.HilbertModularForms.Geometry.Engine
