module

public import Lib.HilbertModularForms.Geometry.Engine.TateCuspFormalChart
import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Fourier Uniqueness and Algebraic-Relation Bridge for `FormalQSeries`

1. `IsConvergentQSeries f Ffn` and closure under constants, `0`, `1`, `+`, `-`, `*`, `^ k`,
   `Finset.sum`, `Finset.prod`, and `MvPolynomial.eval₂`.
2. Fourier uniqueness on `ℍ^F` (`formalQSeries_eq_zero_of_hasSum_zero_on_realLinComb`,
   `formalQSeries_eq_zero_of_isConvergentQSeries_zero`).
3. Algebraic-relation preservation (`eval₂_mvPoly_eq_zero_of_complex_vanish`,
   `eval₂_mvPoly_ratio_eq_zero_of_complex_vanish`) and affine-chart / local-ring factorization
   (`ringHom_of_closedSubscheme_affineChart_qSeries`, `localizedQSeriesHom_of_isLocalRing`).
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Module NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### 1. Absolutely convergent formal `q`-series and Cauchy product on `ℍ^F` -/

/-- A complex formal `q`-series `f` converges absolutely on `ℍ^F` to `Ffn : ℍ^F → ℂ`. -/
def IsConvergentQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (f : FormalQSeries F M ℂ) (Ffn : HilbertHalfSpace F → ℂ) : Prop :=
  ∀ τ : HilbertHalfSpace F,
    Summable (fun ν : PosSupport M ↦ ‖f.coeff ν * eF ν.1 τ‖) ∧
    HasSum (fun ν : PosSupport M ↦ f.coeff ν * eF ν.1 τ) (Ffn τ)

private lemma eF_zero (τ : HilbertHalfSpace F) : eF (0 : F) τ = 1 := by simp [eF]
private lemma eF_add (a b : F) (τ : HilbertHalfSpace F) : eF (a + b) τ = eF a τ * eF b τ := by
  simp only [eF, map_add, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, mul_add, Complex.exp_add]

open Classical in
private lemma constCoeffHom_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R] (r : R) :
    FormalQSeries.constCoeffHom (FormalQSeries.constHom (F := F) (M := M) r) = r := by
  change (if PosSupport.zero M = PosSupport.zero M then r else 0) = r; simp

open Classical in
private lemma mapFormalQSeries_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    TateCuspData.mapFormalQSeries φ (FormalQSeries.constHom (F := F) (M := M) a) = FormalQSeries.constHom (φ a) := by
  ext ν; change φ (if ν = PosSupport.zero M then a else 0) = if ν = PosSupport.zero M then φ a else 0; split_ifs <;> simp

open Classical in
theorem isConvergentQSeries_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : ℂ) :
    IsConvergentQSeries (FormalQSeries.constHom (F := F) (M := M) c) (fun _ ↦ c) := fun τ ↦ by
  have hterm (ν : PosSupport M) : (FormalQSeries.constHom (F := F) (M := M) c).coeff ν * eF ν.1 τ = if ν = PosSupport.zero M then c else 0 := by
    change (if ν = PosSupport.zero M then c else 0) * eF ν.1 τ = _; split_ifs with h
    · rw [h]; change c * eF (0 : F) τ = c; rw [eF_zero, mul_one]
    · simp
  simp_rw [hterm]
  exact ⟨summable_of_ne_finset_zero (s := {PosSupport.zero M}) fun ν hν ↦ by simp [Finset.mem_singleton.not.mp hν], hasSum_ite_eq (PosSupport.zero M) c⟩

theorem isConvergentQSeries_zero {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} : IsConvergentQSeries (0 : FormalQSeries F M ℂ) 0 := by
  rw [← map_zero (FormalQSeries.constHom (F := F) (M := M))]; exact isConvergentQSeries_constHom 0

theorem isConvergentQSeries_one {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} : IsConvergentQSeries (1 : FormalQSeries F M ℂ) 1 := by
  rw [← map_one (FormalQSeries.constHom (F := F) (M := M))]; exact isConvergentQSeries_constHom 1

theorem IsConvergentQSeries.add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f g : FormalQSeries F M ℂ}
    {Ffn Gfn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) (hg : IsConvergentQSeries g Gfn) :
    IsConvergentQSeries (f + g) (Ffn + Gfn) := fun τ ↦ by
  have hterm (ν : PosSupport M) : (f + g).coeff ν * eF ν.1 τ = f.coeff ν * eF ν.1 τ + g.coeff ν * eF ν.1 τ := by
    change (f.coeff ν + g.coeff ν) * eF ν.1 τ = _; ring
  simp_rw [hterm]
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _) ((hf τ).1.add (hg τ).1), (hf τ).2.add (hg τ).2⟩

theorem IsConvergentQSeries.neg {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ}
    {Ffn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) : IsConvergentQSeries (-f) (-Ffn) := fun τ ↦ by
  have hterm (ν : PosSupport M) : (-f).coeff ν * eF ν.1 τ = -(f.coeff ν * eF ν.1 τ) := by change (-f.coeff ν) * eF ν.1 τ = _; ring
  simp_rw [hterm, norm_neg]; exact ⟨(hf τ).1, (hf τ).2.neg⟩

theorem IsConvergentQSeries.sub {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f g : FormalQSeries F M ℂ}
    {Ffn Gfn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) (hg : IsConvergentQSeries g Gfn) :
    IsConvergentQSeries (f - g) (Ffn - Gfn) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

open Classical in
theorem hasSum_formalQSeries_mul {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f g : FormalQSeries F M ℂ}
    {Ffn Gfn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) (hg : IsConvergentQSeries g Gfn) :
    IsConvergentQSeries (f * g) (fun τ ↦ Ffn τ * Gfn τ) := fun τ ↦ by
  let a : PosSupport M → ℂ := fun x ↦ f.coeff x * eF x.1 τ
  let b : PosSupport M → ℂ := fun y ↦ g.coeff y * eF y.1 τ
  let π : PosSupport M × PosSupport M → PosSupport M := fun p ↦ PosSupport.add p.1 p.2
  have hprod_norm : Summable (fun p : PosSupport M × PosSupport M ↦ ‖a p.1‖ * ‖b p.2‖) :=
    (hf τ).1.mul_of_nonneg (hg τ).1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hhas_prod : HasSum (fun p : PosSupport M × PosSupport M ↦ a p.1 * b p.2) (Ffn τ * Gfn τ) :=
    (hf τ).2.mul (hg τ).2 (Summable.of_norm (hprod_norm.congr fun p ↦ (norm_mul (a p.1) (b p.2)).symm))
  let hfib_equiv (ν : PosSupport M) : {p : PosSupport M × PosSupport M // π p = ν} ≃ posPairs M ν :=
    ⟨fun p ↦ ⟨p.1, FormalQSeries.mem_posPairs.mpr (congrArg Subtype.val p.2)⟩,
     fun p ↦ ⟨p.1, Subtype.ext (FormalQSeries.mem_posPairs.mp p.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcoeff (ν : PosSupport M) : (f * g).coeff ν * eF ν.1 τ = ∑ p ∈ posPairs M ν, a p.1 * b p.2 := by
    change (∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2) * eF ν.1 τ = _
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp ↦ by rw [← FormalQSeries.mem_posPairs.mp hp, eF_add]; dsimp [a, b]; ring
  have hnorm_le (ν : PosSupport M) :
      ‖(f * g).coeff ν * eF ν.1 τ‖ ≤ ∑' p : {q // π q = ν}, ‖a p.1.1‖ * ‖b p.1.2‖ := by
    let : Fintype {q // π q = ν} := Fintype.ofEquiv (posPairs M ν) (hfib_equiv ν).symm
    have hts : ∑' p : {q // π q = ν}, ‖a p.1.1‖ * ‖b p.1.2‖ = ∑ p ∈ posPairs M ν, ‖a p.1‖ * ‖b p.2‖ := by
      rw [tsum_fintype, Fintype.sum_equiv (hfib_equiv ν) (fun p ↦ ‖a p.1.1‖ * ‖b p.1.2‖)
        (fun p ↦ ‖a p.1.1‖ * ‖b p.1.2‖) fun _ ↦ rfl]; exact Finset.sum_coe_sort (posPairs M ν) (fun p ↦ ‖a p.1‖ * ‖b p.2‖)
    rw [hts, hcoeff]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le (((Equiv.sigmaFiberEquiv π).summable_iff.mpr hprod_norm).sigma),
    ((Equiv.sigmaFiberEquiv π).hasSum_iff.mpr hhas_prod).sigma fun ν ↦ ?_⟩
  let : Fintype {q // π q = ν} := Fintype.ofEquiv (posPairs M ν) (hfib_equiv ν).symm
  have hfib : ∑ p : {q // π q = ν}, a p.1.1 * b p.1.2 = (f * g).coeff ν * eF ν.1 τ := by
    rw [Fintype.sum_equiv (hfib_equiv ν) (fun p ↦ a p.1.1 * b p.1.2) (fun p ↦ a p.1.1 * b p.1.2) fun _ ↦ rfl]
    exact (Finset.sum_coe_sort (posPairs M ν) (fun p ↦ a p.1 * b p.2)).trans (hcoeff ν).symm
  rw [← hfib]; exact hasSum_fintype _

theorem IsConvergentQSeries.pow {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ}
    {Ffn : HilbertHalfSpace F → ℂ} (hf : IsConvergentQSeries f Ffn) (k : ℕ) :
    IsConvergentQSeries (f ^ k) (fun τ ↦ Ffn τ ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact isConvergentQSeries_one (M := M)
  | succ k ih => simpa only [pow_succ] using hasSum_formalQSeries_mul ih hf

open Classical in
theorem isConvergentQSeries_sum {ι : Type*} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (s : Finset ι)
    {f : ι → FormalQSeries F M ℂ} {Ffn : ι → HilbertHalfSpace F → ℂ} (hf : ∀ i ∈ s, IsConvergentQSeries (f i) (Ffn i)) :
    IsConvergentQSeries (∑ i ∈ s, f i) (fun τ ↦ ∑ i ∈ s, Ffn i τ) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact isConvergentQSeries_zero (M := M)
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

open Classical in
theorem isConvergentQSeries_prod {ι : Type*} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (s : Finset ι)
    {f : ι → FormalQSeries F M ℂ} {Ffn : ι → HilbertHalfSpace F → ℂ} (hf : ∀ i ∈ s, IsConvergentQSeries (f i) (Ffn i)) :
    IsConvergentQSeries (∏ i ∈ s, f i) (fun τ ↦ ∏ i ∈ s, Ffn i τ) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact isConvergentQSeries_one (M := M)
  | @insert i s hi ih => simp_rw [Finset.prod_insert hi]; exact hasSum_formalQSeries_mul (hf i (Finset.mem_insert_self i s)) (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem isConvergentQSeries_eval₂_mvPoly {σ O : Type*} [CommRing O] {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (ιO : O →+* ℂ) (f : σ → FormalQSeries F M O) (Ffn : σ → HilbertHalfSpace F → ℂ)
    (hf : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (f i)) (Ffn i)) (P : MvPolynomial σ O) :
    IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (MvPolynomial.eval₂ FormalQSeries.constHom f P))
      (fun τ ↦ MvPolynomial.eval₂ ιO (fun i ↦ Ffn i τ) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C, mapFormalQSeries_constHom]; exact isConvergentQSeries_constHom (ιO a)
  | add p q hp hq => simp only [MvPolynomial.eval₂_add, map_add]; exact hp.add hq
  | mul_X p i hp => simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]; exact hasSum_formalQSeries_mul hp (hf i)

/-! ### 2. Fourier uniqueness theorem on `ℍ^F` -/

omit [NumberField.IsTotallyReal F] in
private lemma mem_dual_dualFractionalIdeal (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {x : F}
    (hx : x ∈ (J : FractionalIdeal (𝓞 F)⁰ F)) :
    x ∈ FractionalIdeal.dual ℤ ℚ (dualFractionalIdeal J : FractionalIdeal (𝓞 F)⁰ F) :=
  (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero (dualFractionalIdeal J))).mpr fun y hy ↦ by
    simpa [Algebra.traceForm_apply, mul_comm] using (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero J)).mp hy x hx

private lemma integral_prod_fourier {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ x : ι → UnitAddCircle, (∏ j, fourier (k j) (x j)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) =
      if k = 0 then 1 else 0 := by
  classical
  have h1d (m : ℤ) : ∫ u : UnitAddCircle, fourier m u ∂AddCircle.haarAddCircle = if m = 0 then 1 else 0 := by
    simpa [_root_.fourierCoeff, Pi.single_apply, eq_comm] using congr_fun (fourierCoeff_fourier (T := 1) 0) (-m)
  let e := (Fintype.equivFin ι).symm
  have hfin : ∀ (n : ℕ) (g : Fin n → ℤ),
      ∫ x : Fin n → UnitAddCircle, (∏ i, fourier (g i) (x i)) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) =
        ∏ i, ∫ u : UnitAddCircle, fourier (g i) u ∂AddCircle.haarAddCircle := fun n g ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ AddCircle.haarAddCircle) 0).symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [← ih (fun i ↦ g i.succ), integral_prod_mul (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
        (ν := Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle)) (fun u ↦ (fourier (g 0) u : ℂ)) (fun y ↦ ∏ i, (fourier (g i.succ) (y i) : ℂ))]
  rw [← (measurePreserving_piCongrLeft (fun _ ↦ AddCircle.haarAddCircle) e).integral_comp']
  have hp (x : Fin (Fintype.card ι) → UnitAddCircle) :
      (∏ j, fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) = ∏ i, fourier (k (e i)) (x i) :=
    (Fintype.prod_equiv e (fun i ↦ fourier (k (e i)) (x i)) (fun j ↦ fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) fun i ↦ by simp [MeasurableEquiv.coe_piCongrLeft]).symm
  simp_rw [hp, hfin, h1d, e.prod_comp (fun j ↦ if k j = 0 then (1 : ℂ) else 0)]; split_ifs with hk
  · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk; exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

/-- Fourier uniqueness on `ℍ^F` (horizontal slice version): an absolutely convergent formal
`q`-series whose sum vanishes on `realLinComb (dualFractionalIdeal M)` is identically `0`. -/
theorem formalQSeries_eq_zero_of_hasSum_zero_on_realLinComb
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ}
    (hf : ∀ t : Free.ChooseBasisIndex ℤ (dualFractionalIdeal M : FractionalIdeal (𝓞 F)⁰ F) → ℝ,
      Summable (fun ν : PosSupport M ↦ ‖f.coeff ν * eF ν.1 (realLinComb (dualFractionalIdeal M) t)‖) ∧
      HasSum (fun ν : PosSupport M ↦ f.coeff ν * eF ν.1 (realLinComb (dualFractionalIdeal M) t)) 0) : f = 0 := by
  classical
  set I := dualFractionalIdeal M; let y : InfinitePlace F → ℝ := fun _ ↦ 1; have hy : ∀ w, 0 < y w := fun _ ↦ zero_lt_one
  have hι : Function.Injective (fun μ : PosSupport M ↦ dualEquiv I ⟨μ.1, mem_dual_dualFractionalIdeal M μ.2.1⟩) :=
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj ((dualEquiv I).injective h))
  have : Countable (PosSupport M) := hι.countable; ext ν
  let g (μ : PosSupport M) (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) : ℂ :=
    (f.coeff μ * eF μ.1 (realLinComb I t)) * (eF ν.1 (realLinComb I t))⁻¹
  have hsum_t (t) : ∑' μ : PosSupport M, g μ t = 0 := by simp only [g, tsum_mul_right, (hf t).2.tsum_eq, zero_mul]
  have hint (μ : PosSupport M) : Integrable (g μ) (volume.restrict (unitCube I)) :=
    ((continuous_const.mul (continuous_comp_realLinComb (isHolomorphic_eF μ.1))).mul
      ((continuous_comp_realLinComb (isHolomorphic_eF ν.1)).inv₀ fun _ ↦ Complex.exp_ne_zero _)).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hnorm_sum : Summable fun μ : PosSupport M ↦ ∫ t in unitCube I, ‖g μ t‖ := by
    have hnorm_eq (μ t) : ‖g μ t‖ = ‖f.coeff μ * eF μ.1 (realLinComb I 0)‖ * ‖eF ν.1 (realLinComb I 0)‖⁻¹ := by
      simp only [g, norm_mul, norm_inv, ← realLinCombAt_one, norm_eF_realLinCombAt]
    simp_rw [hnorm_eq, integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
      volume_unitCube, ENNReal.toReal_one, one_mul]; exact (hf 0).1.mul_right _
  have hzero_int : (∫ t in unitCube I, ∑' μ : PosSupport M, g μ t) = 0 := by simp [hsum_t]
  rw [← integral_tsum_of_summable_integral_norm hint hnorm_sum] at hzero_int
  have hterm (μ : PosSupport M) : (∫ t in unitCube I, g μ t) = if μ = ν then f.coeff ν else 0 := by
    let bμ : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} := ⟨μ.1, mem_dual_dualFractionalIdeal M μ.2.1⟩
    let bν : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} := ⟨ν.1, mem_dual_dualFractionalIdeal M ν.2.1⟩
    let Eμ : ℂ := Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w μ.1 * y w)
    let Eν : ℂ := Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1 * y w)
    have hf_eq (t) : g μ t = (f.coeff μ * Eμ * Eν⁻¹) * ∏ j, fourier (dualEquiv I bμ j - dualEquiv I bν j) (t j : UnitAddCircle) := by
      have hinv (n : ℤ) (x : UnitAddCircle) : (fourier n x : ℂ)⁻¹ = fourier (-n) x :=
        inv_eq_of_mul_eq_one_right (by rw [← fourier_add, add_neg_cancel, fourier_zero])
      have hprod : (∏ j, fourier (dualEquiv I bμ j) (t j : UnitAddCircle)) * (∏ j, (fourier (dualEquiv I bν j) (t j : UnitAddCircle))⁻¹) =
          ∏ j, fourier (dualEquiv I bμ j - dualEquiv I bν j) (t j : UnitAddCircle) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ by rw [hinv, ← fourier_add, sub_eq_add_neg]
      change f.coeff μ * eF bμ.1 (realLinComb I t) * (eF bν.1 (realLinComb I t))⁻¹ = _
      rw [← realLinCombAt_one, eF_realLinCombAt_eq I y hy t bμ, eF_realLinCombAt_eq I y hy t bν, mul_inv, ← Finset.prod_inv_distrib]
      rw [show f.coeff μ * (Eμ * ∏ j, fourier (dualEquiv I bμ j) (t j : UnitAddCircle)) * (Eν⁻¹ * ∏ j, (fourier (dualEquiv I bν j) (t j : UnitAddCircle))⁻¹) =
          (f.coeff μ * Eμ * Eν⁻¹) * ((∏ j, fourier (dualEquiv I bμ j) (t j : UnitAddCircle)) * (∏ j, (fourier (dualEquiv I bν j) (t j : UnitAddCircle))⁻¹)) by ring, hprod]
    simp_rw [hf_eq, integral_const_mul]; change (f.coeff μ * Eμ * Eν⁻¹) * ∫ t in unitCube I, _ = _
    rw [unitCube, integral_piIcc_eq_torus (g := fun x ↦ ∏ j, fourier (dualEquiv I bμ j - dualEquiv I bν j) (x j)) (by fun_prop), integral_prod_fourier]
    have hiff : (fun j ↦ dualEquiv I bμ j - dualEquiv I bν j) = 0 ↔ μ = ν := by
      simp only [funext_iff, Pi.zero_apply, sub_eq_zero]; exact ⟨fun h ↦ hι (funext h), fun h j ↦ by subst h; rfl⟩
    simp only [hiff]; split_ifs with h
    · rw [show Eμ = Eν by simp [Eμ, Eν, h], mul_one, mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)), mul_one, h]
    · simp
  simp_rw [hterm, tsum_ite_eq] at hzero_int; exact hzero_int

/-- Fourier uniqueness on `ℍ^F`: an absolutely convergent formal `q`-series summing to `0` on `ℍ^F` is `0`. -/
theorem formalQSeries_eq_zero_of_isConvergentQSeries_zero
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f : FormalQSeries F M ℂ} (hf : IsConvergentQSeries f 0) : f = 0 :=
  formalQSeries_eq_zero_of_hasSum_zero_on_realLinComb fun t ↦ hf (realLinComb (dualFractionalIdeal M) t)

theorem formalQSeries_eq_of_isConvergentQSeries_eq
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {f g : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) (hg : IsConvergentQSeries g Ffn) : f = g :=
  sub_eq_zero.mp (formalQSeries_eq_zero_of_isConvergentQSeries_zero (by simpa only [sub_self] using hf.sub hg))

/-! ### 3. Algebraic relation preservation & affine chart factorization -/

private lemma mapFormalQSeries_injective {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O R : Type*} [CommRing O] [CommRing R] {ιO : O →+* R} (hι : Function.Injective ιO) :
    Function.Injective (TateCuspData.mapFormalQSeries (F := F) (M := M) ιO) := fun _ _ hfg ↦ by
  ext ν; exact hι (congrArg (fun s : FormalQSeries F M R ↦ s.coeff ν) hfg)

/-- Polynomial relation preservation from `ℍ^F` to `FormalQSeries F M O`. -/
theorem eval₂_mvPoly_eq_zero_of_complex_vanish {σ O : Type*} [CommRing O]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ιO : O →+* ℂ} (hι : Function.Injective ιO)
    {f : σ → FormalQSeries F M O} {Ffn : σ → HilbertHalfSpace F → ℂ}
    (hf : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (f i)) (Ffn i))
    {P : MvPolynomial σ O} (hvan : ∀ τ : HilbertHalfSpace F, MvPolynomial.eval₂ ιO (fun i ↦ Ffn i τ) P = 0) :
    MvPolynomial.eval₂ FormalQSeries.constHom f P = 0 := by
  have hconv : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (MvPolynomial.eval₂ FormalQSeries.constHom f P)) 0 := by
    have h := isConvergentQSeries_eval₂_mvPoly ιO f Ffn hf P
    simpa only [show (fun τ ↦ MvPolynomial.eval₂ ιO (fun i ↦ Ffn i τ) P) = 0 from funext hvan] using h
  exact (mapFormalQSeries_injective hι) ((formalQSeries_eq_zero_of_isConvergentQSeries_zero hconv).trans (map_zero _).symm)

private lemma clear_denom_eval₂_eq {σ O R : Type*} [CommRing O] [CommRing R]
    (φ : O →+* R) (a : σ → R) (u uinv : R) (hu : u * uinv = 1) (P : MvPolynomial σ O) :
    u ^ P.totalDegree * MvPolynomial.eval₂ φ (fun i ↦ a i * uinv) P =
      ∑ s ∈ P.support, φ (P.coeff s) * u ^ (P.totalDegree - s.sum (fun _ k ↦ k)) * ∏ i ∈ s.support, a i ^ s i := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hpow : u ^ P.totalDegree = u ^ (P.totalDegree - s.sum (fun _ k ↦ k)) * ∏ i ∈ s.support, u ^ s i := by
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm
  change u ^ P.totalDegree * (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = _
  rw [hpow, show u ^ (P.totalDegree - s.sum (fun _ k ↦ k)) * (∏ i ∈ s.support, u ^ s i) *
      (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) =
    φ (P.coeff s) * u ^ (P.totalDegree - s.sum (fun _ k ↦ k)) *
      ((∏ i ∈ s.support, u ^ s i) * ∏ i ∈ s.support, (a i * uinv) ^ s i) by ring]
  congr 1; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

/-- Ratio version of `eval₂_mvPoly_eq_zero_of_complex_vanish`: clears denominators by `u ^ P.totalDegree`. -/
theorem eval₂_mvPoly_ratio_eq_zero_of_complex_vanish {σ O : Type*} [CommRing O]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ιO : O →+* ℂ} (hι : Function.Injective ιO)
    {a : σ → FormalQSeries F M O} {A : σ → HilbertHalfSpace F → ℂ}
    (ha : ∀ i, IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (a i)) (A i))
    {u : FormalQSeries F M O} {U : HilbertHalfSpace F → ℂ}
    (hu_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO u) U)
    (hu_unit : IsUnit u) (hU : ∀ τ : HilbertHalfSpace F, U τ ≠ 0) {P : MvPolynomial σ O}
    (hvan : ∀ τ : HilbertHalfSpace F, MvPolynomial.eval₂ ιO (fun i ↦ A i τ / U τ) P = 0) :
    MvPolynomial.eval₂ FormalQSeries.constHom
      (fun i ↦ a i * ((hu_unit.unit⁻¹ : (FormalQSeries F M O)ˣ) : FormalQSeries F M O)) P = 0 := by
  let uinv : FormalQSeries F M O := ((hu_unit.unit⁻¹ : (FormalQSeries F M O)ˣ) : FormalQSeries F M O)
  have huuinv : u * uinv = 1 := hu_unit.mul_val_inv
  let Q : FormalQSeries F M O := ∑ s ∈ P.support, FormalQSeries.constHom (P.coeff s) *
    u ^ (P.totalDegree - s.sum (fun _ k ↦ k)) * ∏ i ∈ s.support, a i ^ s i
  have hQ_eq := clear_denom_eval₂_eq FormalQSeries.constHom a u uinv huuinv P
  have hQ_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO Q) 0 := by
    have hmap : TateCuspData.mapFormalQSeries ιO Q = ∑ s ∈ P.support, FormalQSeries.constHom (ιO (P.coeff s)) *
        (TateCuspData.mapFormalQSeries ιO u) ^ (P.totalDegree - s.sum (fun _ k ↦ k)) * ∏ i ∈ s.support, (TateCuspData.mapFormalQSeries ιO (a i)) ^ s i := by
      simp only [Q, map_sum, map_mul, map_pow, map_prod, mapFormalQSeries_constHom]
    have hsum := isConvergentQSeries_sum P.support
      (f := fun s ↦ FormalQSeries.constHom (ιO (P.coeff s)) * (TateCuspData.mapFormalQSeries ιO u) ^ (P.totalDegree - s.sum (fun _ k ↦ k)) * ∏ i ∈ s.support, (TateCuspData.mapFormalQSeries ιO (a i)) ^ s i)
      (Ffn := fun s τ ↦ ιO (P.coeff s) * (U τ) ^ (P.totalDegree - s.sum (fun _ k ↦ k)) * ∏ i ∈ s.support, (A i τ) ^ s i)
      fun s _ ↦ hasSum_formalQSeries_mul (hasSum_formalQSeries_mul (isConvergentQSeries_constHom (ιO (P.coeff s)))
        (hu_conv.pow (P.totalDegree - s.sum (fun _ k ↦ k)))) (isConvergentQSeries_prod s.support fun i _ ↦ (ha i).pow (s i))
    have hfn_zero : (fun τ ↦ ∑ s ∈ P.support, ιO (P.coeff s) * (U τ) ^ (P.totalDegree - s.sum (fun _ k ↦ k)) * ∏ i ∈ s.support, (A i τ) ^ s i) = 0 := by
      ext τ; have hdiv : ∀ i, A i τ / U τ = A i τ * (U τ)⁻¹ := fun _ ↦ div_eq_mul_inv _ _
      rw [← clear_denom_eval₂_eq ιO (fun i ↦ A i τ) (U τ) (U τ)⁻¹ (mul_inv_cancel₀ (hU τ)) P]; simp_rw [← hdiv]; rw [hvan τ, mul_zero]; rfl
    rw [← hmap, hfn_zero] at hsum; exact hsum
  have hQ0 : Q = 0 := (mapFormalQSeries_injective hι) ((formalQSeries_eq_zero_of_isConvergentQSeries_zero hQ_conv).trans (map_zero _).symm)
  change u ^ P.totalDegree * MvPolynomial.eval₂ FormalQSeries.constHom (fun i ↦ a i * uinv) P = Q at hQ_eq; rw [hQ0] at hQ_eq
  calc MvPolynomial.eval₂ FormalQSeries.constHom (fun i ↦ a i * uinv) P
      = uinv ^ P.totalDegree * (u ^ P.totalDegree * MvPolynomial.eval₂ FormalQSeries.constHom (fun i ↦ a i * uinv) P) := by
        rw [← mul_assoc, ← mul_pow, mul_comm uinv u, huuinv, one_pow, one_mul]
    _ = 0 := by rw [hQ_eq, mul_zero]

/-- Unique ring homomorphism factoring `MvPolynomial σ O →+* FormalQSeries F M O` through a surjective `π : MvPolynomial σ O →+* B`. -/
def affineChartQSeriesHom {σ O B : Type*} [CommRing O] [CommRing B] {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (π : MvPolynomial σ O →+* B) (hπ : Function.Surjective π) (f : σ → FormalQSeries F M O)
    (hker : ∀ P ∈ RingHom.ker π, MvPolynomial.eval₂ FormalQSeries.constHom f P = 0) : B →+* FormalQSeries F M O :=
  (Ideal.Quotient.lift (RingHom.ker π) (MvPolynomial.eval₂Hom FormalQSeries.constHom f) hker).comp
    (RingHom.quotientKerEquivOfSurjective hπ).symm.toRingHom

@[simp] theorem affineChartQSeriesHom_apply {σ O B : Type*} [CommRing O] [CommRing B] {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (π : MvPolynomial σ O →+* B) (hπ : Function.Surjective π) (f : σ → FormalQSeries F M O)
    (hker : ∀ P ∈ RingHom.ker π, MvPolynomial.eval₂ FormalQSeries.constHom f P = 0) (P : MvPolynomial σ O) :
    affineChartQSeriesHom π hπ f hker (π P) = MvPolynomial.eval₂ FormalQSeries.constHom f P := by
  change Ideal.Quotient.lift (RingHom.ker π) (MvPolynomial.eval₂Hom FormalQSeries.constHom f) hker
    ((RingHom.quotientKerEquivOfSurjective hπ).symm (π P)) = _
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply]; rfl

theorem ringHom_of_closedSubscheme_affineChart_qSeries {σ O B : Type*} [CommRing O] [CommRing B]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (π : MvPolynomial σ O →+* B) (hπ : Function.Surjective π)
    (f : σ → FormalQSeries F M O) (hker : ∀ P ∈ RingHom.ker π, MvPolynomial.eval₂ FormalQSeries.constHom f P = 0) :
    ∃! φ : B →+* FormalQSeries F M O, φ.comp π = MvPolynomial.eval₂Hom FormalQSeries.constHom f :=
  ⟨affineChartQSeriesHom π hπ f hker, RingHom.ext (affineChartQSeriesHom_apply π hπ f hker), fun ψ hψ ↦ by
    refine RingHom.ext fun b ↦ ?_; obtain ⟨P, rfl⟩ := hπ b; rw [affineChartQSeriesHom_apply]; exact RingHom.congr_fun hψ P⟩

theorem comap_constCoeffHom_maximalIdeal {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (O : Type*) [CommRing O] [IsLocalRing O] :
    Ideal.comap (FormalQSeries.constCoeffHom (F := F) (M := M) (R := O)) (IsLocalRing.maximalIdeal O) =
      (IsLocalRing.maximalIdeal O).map FormalQSeries.constHom ⊔ formalQSeriesAugIdeal M O := by
  refine le_antisymm (fun g hg ↦ ?_) (sup_le (Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by
      change FormalQSeries.constCoeffHom (FormalQSeries.constHom (F := F) (M := M) r) ∈ IsLocalRing.maximalIdeal O
      rwa [constCoeffHom_constHom])
    fun g hg ↦ by rw [formalQSeriesAugIdeal, RingHom.mem_ker] at hg; rw [Ideal.mem_comap, hg]; exact Ideal.zero_mem _)
  rw [Ideal.mem_comap] at hg
  rw [show g = FormalQSeries.constHom (g.coeff (PosSupport.zero M)) + (g - FormalQSeries.constHom (g.coeff (PosSupport.zero M))) by ring]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hg)) (Submodule.mem_sup_right ?_)
  rw [formalQSeriesAugIdeal, RingHom.mem_ker, map_sub, constCoeffHom_constHom]; exact sub_self (g.coeff (PosSupport.zero M))

/-- Localization of `φ : B →+* FormalQSeries F M O` at a prime `m_c` whose complement maps to unit constant terms. -/
def localizedQSeriesHom {B O : Type*} [CommRing B] [CommRing O] {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (φ : B →+* FormalQSeries F M O) (m_c : Ideal B) [m_c.IsPrime]
    (hunit : ∀ b : B, b ∉ m_c → IsUnit (FormalQSeries.constCoeffHom (φ b))) : Localization.AtPrime m_c →+* FormalQSeries F M O :=
  IsLocalization.lift (M := m_c.primeCompl) (S := Localization.AtPrime m_c) fun y ↦ (isUnit_iff_constCoeff_formalQSeries (φ y.1)).mpr (hunit y.1 y.2)

@[simp] theorem localizedQSeriesHom_algebraMap {B O : Type*} [CommRing B] [CommRing O] {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (φ : B →+* FormalQSeries F M O) (m_c : Ideal B) [m_c.IsPrime]
    (hunit : ∀ b : B, b ∉ m_c → IsUnit (FormalQSeries.constCoeffHom (φ b))) (b : B) :
    localizedQSeriesHom φ m_c hunit (algebraMap B (Localization.AtPrime m_c) b) = φ b := IsLocalization.lift_eq _ b

/-- When `O` is local and `m_c : Ideal B` is maximal and maps into `maximalIdeal O + augIdeal`,
`φ : B →+* FormalQSeries F M O` localizes to `Localization.AtPrime m_c →+* FormalQSeries F M O`. -/
def localizedQSeriesHom_of_isLocalRing {B O : Type*} [CommRing B] [CommRing O] [IsLocalRing O]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (φ : B →+* FormalQSeries F M O) (m_c : Ideal B) [m_c.IsMaximal]
    (hm : m_c.map φ ≤ (IsLocalRing.maximalIdeal O).map FormalQSeries.constHom ⊔ formalQSeriesAugIdeal M O) :
    Localization.AtPrime m_c →+* FormalQSeries F M O :=
  localizedQSeriesHom φ m_c fun b hb ↦ by
    let J : Ideal B := Ideal.comap (FormalQSeries.constCoeffHom.comp φ) (IsLocalRing.maximalIdeal O)
    have hmJ : m_c ≤ J := fun x hx ↦ by have h1 := hm (Ideal.mem_map_of_mem φ hx); rwa [← comap_constCoeffHom_maximalIdeal O, Ideal.mem_comap] at h1
    have hJ_ne_top : J ≠ ⊤ := fun htop ↦ by
      have h1 : (1 : B) ∈ J := htop ▸ Submodule.mem_top; rw [Ideal.mem_comap, RingHom.comp_apply, map_one, map_one] at h1
      exact (inferInstance : (IsLocalRing.maximalIdeal O).IsMaximal).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hbJ : b ∉ J := (‹m_c.IsMaximal›.eq_of_le hJ_ne_top hmJ) ▸ hb
    rwa [Ideal.mem_comap, RingHom.comp_apply, IsLocalRing.notMem_maximalIdeal] at hbJ

/-- Specialization of `localizedQSeriesHom_of_isLocalRing` when `m_c` maps into `formalQSeriesAugIdeal`. -/
def localizedQSeriesHom_of_augIdeal {B O : Type*} [CommRing B] [CommRing O] [IsLocalRing O]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (φ : B →+* FormalQSeries F M O) (m_c : Ideal B) [m_c.IsMaximal]
    (hm : m_c.map φ ≤ formalQSeriesAugIdeal M O) : Localization.AtPrime m_c →+* FormalQSeries F M O :=
  localizedQSeriesHom_of_isLocalRing φ m_c (hm.trans le_sup_right)

end Lib.HilbertModularForms.Geometry.Engine
