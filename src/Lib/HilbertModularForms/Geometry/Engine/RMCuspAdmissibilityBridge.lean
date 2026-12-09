module

public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.FormalStalkSplit
import Lib.HilbertModularForms.Hecke.CuspFiniteness
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Cusp Stabilizer Congruence and MAJOR-5 Admissibility

1. Proves that any `b ∈ BorelPlus F` stabilizing a `p`-unramified cusp `g ∈ CuspPUnram p 𝔫`
   modulo `K1 𝔫` has `(b 1 1)` an integer unit `u₁₁ ∈ (𝓞 F)ˣ` congruent to `1 mod (pPartIdeal p 𝔫)`.
2. Verifies the MAJOR-5 admissibility condition `∀ i (u : U i), ((ε i u ^ k : ℤˣ) : R_i i) = 1`
   on arbitrary `R`-algebras `R_i` from `IsAdmissibleWeight p k₀ 𝔫 R` (`Even k`, `2 = 0` at `p = 2`
   or char `2`, or `p > 2` norm positivity mod `pPartIdeal` / `𝔫`).
3. Proves `borelSign k R' b = 1` on cusp stabilizers under `IsAdmissibleWeight p k₀ 𝔫 R` and
   `Even (k - k₀)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section StabilizerAndMajor5

variable {F : Type} [Field F] [NumberField F]

private lemma inv_col_eq_det_adj {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} :
    ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
        ((↑g.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) ∧
    ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
        ((↑g.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          -(g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) := by
  have hinv : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      ((↑g.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) •
        (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
      Ring.inverse_unit]
  constructor <;> { rw [hinv, Matrix.smul_apply, Matrix.adjugate_fin_two]; rfl }

private lemma isIntegral_diag11_of_conj {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {g u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {𝔫 : (Ideal (𝓞 F))⁰} (hu : u ∈ K1 𝔫)
    (hstab : diagEmb b * g * u = g) :
    IsIntegral (𝓞 F) ((b : Matrix (Fin 2) (Fin 2) F) 1 1) := by
  have hconj_gl : diagEmb b = g * u⁻¹ * g⁻¹ := by
    calc diagEmb b = (diagEmb b * g * u) * u⁻¹ * g⁻¹ := by simp [mul_assoc]
      _ = g * u⁻¹ * g⁻¹ := by rw [hstab]
  have hconj : (↑(diagEmb b) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (g : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) * (↑u⁻¹ : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) *
        (↑g⁻¹ : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) := by
    rw [hconj_gl]; rfl
  have huinv : u⁻¹ ∈ K1 𝔫 := inv_mem hu
  have htr : Matrix.trace (b : Matrix (Fin 2) (Fin 2) F) ∈ (algebraMap (𝓞 F) F).range := by
    rw [← algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (K := F)]
    have htr_eq : algebraMap F 𝔸ᶠ[𝓞 F, F] (Matrix.trace (b : Matrix (Fin 2) (Fin 2) F)) =
        Matrix.trace (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      have h1 : algebraMap F 𝔸ᶠ[𝓞 F, F] (Matrix.trace (b : Matrix (Fin 2) (Fin 2) F)) =
          Matrix.trace (↑(diagEmb b) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
        simp [Matrix.trace, Matrix.diag, diagEmb]
      rw [h1, hconj, Matrix.trace_mul_cycle]
      have hgg : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
          (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = 1 := by simp
      rw [hgg, one_mul]
    rw [htr_eq, Matrix.trace_fin_two]
    exact add_mem ((mem_level1_iff.mp huinv).1 0 0) ((mem_level1_iff.mp huinv).1 1 1)
  have hdet : ((b : Matrix (Fin 2) (Fin 2) F).det) ∈ (algebraMap (𝓞 F) F).range := by
    rw [← algebraMap_mem_integralAdeles_iff (R := 𝓞 F) (K := F)]
    have hdet_eq : algebraMap F 𝔸ᶠ[𝓞 F, F] (b : Matrix (Fin 2) (Fin 2) F).det =
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det := by
      have h1 : algebraMap F 𝔸ᶠ[𝓞 F, F] (b : Matrix (Fin 2) (Fin 2) F).det =
          (↑(diagEmb b) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det := by
        simp [Matrix.det_fin_two, diagEmb]
      rw [h1, hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]
      have hgg : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (↑g⁻¹ : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) = 1 :=
        by simp
      rw [hgg, Matrix.det_one, one_mul]
    rw [hdet_eq, Matrix.det_fin_two]
    exact sub_mem (mul_mem ((mem_level1_iff.mp huinv).1 0 0) ((mem_level1_iff.mp huinv).1 1 1))
      (mul_mem ((mem_level1_iff.mp huinv).1 0 1) ((mem_level1_iff.mp huinv).1 1 0))
  obtain ⟨tr₀, htr₀⟩ := htr
  obtain ⟨det₀, hdet₀⟩ := hdet
  refine ⟨Polynomial.X ^ 2 - Polynomial.C tr₀ * Polynomial.X + Polynomial.C det₀,
    by monicity!, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, htr₀, hdet₀, Matrix.trace_fin_two,
    Matrix.det_fin_two, hb.2, mul_zero, sub_zero]
  ring

private lemma exists_unit_diag11_of_stabilizes {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {g u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {𝔫 : (Ideal (𝓞 F))⁰} (hu : u ∈ K1 𝔫)
    (hstab : diagEmb b * g * u = g) :
    ∃ u₁₁ : (𝓞 F)ˣ, ((u₁₁ : 𝓞 F) : F) = (b : Matrix (Fin 2) (Fin 2) F) 1 1 := by
  have hint1 := isIntegral_diag11_of_conj hb hu hstab
  have hstab_inv : diagEmb b⁻¹ * g * u⁻¹ = g := by
    calc diagEmb b⁻¹ * g * u⁻¹ = diagEmb b⁻¹ * (diagEmb b * g * u) * u⁻¹ := by rw [hstab]
      _ = (diagEmb b⁻¹ * diagEmb b) * g * (u * u⁻¹) := by simp only [mul_assoc]
      _ = g := by rw [← map_mul, inv_mul_cancel, map_one, one_mul, mul_inv_cancel, mul_one]
  have hint2 := isIntegral_diag11_of_conj (inv_mem hb) (inv_mem hu) hstab_inv
  have hinv11 : ((b⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 =
      ((b : Matrix (Fin 2) (Fin 2) F) 1 1)⁻¹ := by
    have hmul : ((b⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (b : Matrix (Fin 2) (Fin 2) F) = 1 := by simp
    have h11 := congrFun (congrFun hmul 1) 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, (inv_mem hb).2, zero_mul, zero_add,
      Matrix.one_apply_eq] at h11
    exact eq_inv_of_mul_eq_one_left h11
  rw [hinv11] at hint2
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint1
  obtain ⟨a', ha'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint2
  have haa' : a * a' = 1 := IsFractionRing.injective (𝓞 F) F <| by
    rw [map_mul, map_one, ha, ha', mul_inv_cancel₀ (borel_diag_entries_ne_zero hb).2]
  exact ⟨Units.mk a a' haa' (mul_comm a a' ▸ haa'), ha⟩

open Classical in
private lemma count_associates_prime_eq (v w : HeightOneSpectrum (𝓞 F)) :
    (Associates.mk v.asIdeal).count (Associates.mk w.asIdeal).factors =
      if v = w then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Associates.count_self v.associates_irreducible
  · by_contra h0
    have hdvd : v.asIdeal ∣ w.asIdeal :=
      (Associates.count_ne_zero_iff_dvd w.ne_bot v.irreducible).mp h0
    have hle : w.asIdeal ≤ v.asIdeal := Ideal.dvd_iff_le.mp hdvd
    exact h (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top hle).symm)

open Classical in
private lemma exponent_narrowRayModulus_prod_pow (s : Finset (HeightOneSpectrum (𝓞 F)))
    (e : HeightOneSpectrum (𝓞 F) → ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    (narrowRayModulus (∏ w ∈ s, primeIdeal0 w ^ e w)).exponent v =
      if v ∈ s then e v else 0 := by
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    simp only [Finset.notMem_empty, ↓reduceIte]
    by_contra h0
    have hdvd : v.asIdeal ∣ (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)).finitePart :=
      (Modulus.mem_support_iff _ v).mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr h0)
    change v.asIdeal ∣ (1 : Ideal (𝓞 F)) at hdvd
    rw [Ideal.one_eq_top] at hdvd
    exact v.isPrime.ne_top (eq_top_iff.mpr (Ideal.dvd_iff_le.mp hdvd))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hexp_mul : ∀ (A B : (Ideal (𝓞 F))⁰),
        (narrowRayModulus (A * B)).exponent v =
          (narrowRayModulus A).exponent v + (narrowRayModulus B).exponent v := fun A B ↦ by
      have hA : Associates.mk A.1 ≠ 0 := by
        rw [Ne, Associates.mk_eq_zero]
        exact nonZeroDivisors.ne_zero A.2
      have hB : Associates.mk B.1 ≠ 0 := by
        rw [Ne, Associates.mk_eq_zero]
        exact nonZeroDivisors.ne_zero B.2
      rw [Modulus.exponent_def, Modulus.exponent_def, Modulus.exponent_def]
      change (Associates.mk v.asIdeal).count (Associates.mk (A.1 * B.1)).factors =
        (Associates.mk v.asIdeal).count (Associates.mk A.1).factors +
          (Associates.mk v.asIdeal).count (Associates.mk B.1).factors
      rw [← Associates.mk_mul_mk, Associates.count_mul hA hB v.associates_irreducible]
    have hexp_pow : (narrowRayModulus (primeIdeal0 a ^ e a)).exponent v =
        e a * (if v = a then 1 else 0) := by
      have ha0 : Associates.mk a.asIdeal ≠ 0 := by simpa using a.ne_bot
      rw [Modulus.exponent_def]
      change (Associates.mk v.asIdeal).count (Associates.mk (a.asIdeal ^ e a)).factors = _
      rw [Associates.mk_pow, Associates.count_pow ha0 v.associates_irreducible,
        count_associates_prime_eq]
    rw [hexp_mul, hexp_pow, ih]
    by_cases hva : v = a <;> simp [hva, ha]

private lemma exponent_pPartIdeal_eq_of_dvd (p : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal ∣ (pPartIdeal p 𝔫).1) :
    0 < (narrowRayModulus (pPartIdeal p 𝔫)).exponent v ∧
      (narrowRayModulus (pPartIdeal p 𝔫)).exponent v = (narrowRayModulus 𝔫).exponent v := by
  classical
  have hmem : v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support :=
    (Modulus.mem_support_iff (narrowRayModulus (pPartIdeal p 𝔫)) v).mpr hv
  have hpos : 0 < (narrowRayModulus (pPartIdeal p 𝔫)).exponent v :=
    Modulus.exponent_pos_of_mem_support hmem
  have heq : (narrowRayModulus (pPartIdeal p 𝔫)).exponent v =
      if v ∈ (narrowRayModulus 𝔫).support.filter (fun w ↦ (p : 𝓞 F) ∈ w.asIdeal)
      then (narrowRayModulus 𝔫).exponent v else 0 :=
    exponent_narrowRayModulus_prod_pow _ _ v
  rw [heq] at hpos ⊢
  split_ifs at hpos ⊢
  · exact ⟨hpos, rfl⟩
  · exact (Nat.lt_irrefl 0 hpos).elim

/-- Any `b ∈ BorelPlus F` stabilizing a `p`-unramified cusp `g ∈ CuspPUnram p 𝔫` modulo `K1 𝔫`
has `(b 1 1)` an integer unit `u₁₁ ∈ (𝓞 F)ˣ` with `(u₁₁ : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1`. -/
theorem borel_diag_11_sub_one_mem_pPartIdeal_of_stabilizes_cuspPUnram (p : ℕ)
    {𝔫 : (Ideal (𝓞 F))⁰} {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫) {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫) (hstab : diagEmb b * g * u = g) :
    ∃ u₁₁ : (𝓞 F)ˣ, ((u₁₁ : 𝓞 F) : F) = (b : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
      (u₁₁ : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 := by
  obtain ⟨u₁₁, hu₁₁⟩ := exists_unit_diag11_of_stabilizes hb hu hstab
  refine ⟨u₁₁, hu₁₁, (narrowRayModulus (pPartIdeal p 𝔫)).mem_finitePart_of_forall_mem_pow_exponent
    fun v hv_mem ↦ ?_⟩
  have hv_dvd : v.asIdeal ∣ (pPartIdeal p 𝔫).1 := hv_mem
  obtain ⟨he_pos, he_eq⟩ := exponent_pPartIdeal_eq_of_dvd p hv_dvd
  set e : ℕ := (narrowRayModulus (pPartIdeal p 𝔫)).exponent v
  have hpred : Valued.v (invCol g 1 v) ≤ WithZero.exp (-(e : ℤ)) *
      max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) := by
    have hp := hg v
    have hmin : min ((narrowRayModulus (pPartIdeal p 𝔫)).exponent v)
        ((narrowRayModulus 𝔫).exponent v) = e := by
      change min e ((narrowRayModulus 𝔫).exponent v) = e
      rw [← he_eq, min_self]
    rwa [hmin] at hp
  have hexp_lt : WithZero.exp (-(e : ℤ)) < 1 := WithZero.exp_lt_one_iff.mpr (by omega)
  have hlt_col : Valued.v (invCol g 1 v) < Valued.v (invCol g 0 v) := by
    by_contra! hle
    rw [max_eq_right hle] at hpred
    have hzero1 : Valued.v (invCol g 1 v) = 0 := by
      by_contra hne0
      have hpos1 : 0 < Valued.v (invCol g 1 v) := lt_of_le_of_ne zero_le (Ne.symm hne0)
      exact not_lt_of_ge hpred ((mul_lt_iff_lt_one_left hpos1).mpr hexp_lt)
    have hzero0 : Valued.v (invCol g 0 v) = 0 := le_antisymm (hle.trans hzero1.le) zero_le
    have hc0 : invCol g 0 v = 0 := (Valued.v).zero_iff.mp hzero0
    have hc1 : invCol g 1 v = 0 := (Valued.v).zero_iff.mp hzero1
    have hdet0 : ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]).det) v = 0 := by
      rw [Matrix.det_fin_two]
      change invCol g 0 v * _ - _ * invCol g 1 v = 0
      simp [hc0, hc1]
    exact coe_units_apply_ne_zero g⁻¹.det v hdet0
  have h10_le : Valued.v (invCol g 1 v) ≤ WithZero.exp (-(e : ℤ)) * Valued.v (invCol g 0 v) := by
    rwa [max_eq_left hlt_col.le] at hpred
  have hdet_ne : ((↑g.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v ≠ 0 := coe_units_apply_ne_zero _ v
  have hdet_pos : 0 < Valued.v (((↑g.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) :=
    (Valued.v).pos_iff.mpr hdet_ne
  have hg11_ne : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v ≠ 0 := fun h0 ↦ by
    have hc0 : invCol g 0 v = 0 := by
      change ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v = 0
      rw [inv_col_eq_det_adj.1, FiniteAdeleRing.mul_apply, h0, mul_zero]
    rw [hc0, map_zero] at hlt_col
    exact not_lt_of_ge zero_le hlt_col
  let gM : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := g
  let uM : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] := u
  have hg_ratio : Valued.v (gM 1 0 v / gM 1 1 v) ≤ WithZero.exp (-(e : ℤ)) := by
    have h_mul : Valued.v (gM 1 0 v) ≤ WithZero.exp (-(e : ℤ)) * Valued.v (gM 1 1 v) := by
      have h0 : invCol g 0 v = ((↑g.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * gM 1 1 v := by
        change ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) v = _
        rw [congrArg (fun x : 𝔸ᶠ[𝓞 F, F] ↦ x v) (inv_col_eq_det_adj (g := g)).1]; rfl
      have h1 : invCol g 1 v = ((↑g.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * -gM 1 0 v := by
        change ((↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) v = _
        rw [congrArg (fun x : 𝔸ᶠ[𝓞 F, F] ↦ x v) (inv_col_eq_det_adj (g := g)).2]; rfl
      rw [h0, h1, map_mul, map_mul, Valuation.map_neg, mul_left_comm] at h10_le
      exact (mul_le_mul_iff_right₀ hdet_pos).mp h10_le
    rw [map_div₀, div_le_iff₀ ((Valued.v).pos_iff.mpr hg11_ne)]
    exact h_mul
  have heq_gl : g * u = diagEmb b⁻¹ * g := by
    calc g * u = (diagEmb b⁻¹ * diagEmb b) * g * u := by
          rw [← map_mul, inv_mul_cancel, map_one, one_mul]
      _ = diagEmb b⁻¹ * (diagEmb b * g * u) := by simp only [mul_assoc]
      _ = diagEmb b⁻¹ * g := by rw [hstab]
  have heq_mat : (↑(g * u) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (↑(diagEmb b⁻¹ * g) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by rw [heq_gl]
  have heq11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ M 1 1 v) heq_mat
  have h11_lhs : (↑(g * u) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v =
      gM 1 0 v * uM 0 1 v + gM 1 1 v * uM 1 1 v := by
    change (gM * uM) 1 1 v = _; rw [Matrix.mul_apply, Fin.sum_univ_two]; rfl
  have h11_rhs : (↑(diagEmb b⁻¹ * g) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 v =
      algebraMap F (v.adicCompletion F) (((u₁₁⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * gM 1 1 v := by
    change ((↑(diagEmb b⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * gM) 1 1 v = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hb10 : ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0) = 0 := (inv_mem hb).2
    have hb11 : ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1) = (((u₁₁⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) := by
      have hm : (↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) * (b : Matrix (Fin 2) (Fin 2) F) = 1 := by simp
      have h := congrFun (congrFun hm 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two, (inv_mem hb).2, zero_mul, zero_add,
        Matrix.one_apply_eq, ← hu₁₁] at h
      calc ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1)
          = ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1) *
              (algebraMap (𝓞 F) F ((u₁₁ : 𝓞 F) * ((u₁₁⁻¹ : (𝓞 F)ˣ) : 𝓞 F))) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, mul_one]
        _ = (((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1) * ((u₁₁ : 𝓞 F) : F)) *
              (((u₁₁⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) := by rw [map_mul]; ring
        _ = (((u₁₁⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) := by rw [h, one_mul]
    change (algebraMap F 𝔸ᶠ[𝓞 F, F] ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0) * gM 0 1 +
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((↑b⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1) * gM 1 1) v = _
    rw [hb10, map_zero, zero_mul, zero_add, hb11]; rfl
  rw [h11_lhs, h11_rhs] at heq11
  have hsub_id : algebraMap F (v.adicCompletion F) (((u₁₁⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 : F) =
      (gM 1 0 v / gM 1 1 v) * uM 0 1 v + (uM 1 1 v - 1) := by
    rw [map_sub, map_one]; apply mul_right_cancel₀ hg11_ne
    change _ = ((gM 1 0 v / gM 1 1 v) * uM 0 1 v + (uM 1 1 v - 1)) * gM 1 1 v
    rw [sub_mul, one_mul, ← heq11, add_mul, mul_right_comm (gM 1 0 v / gM 1 1 v),
      div_mul_cancel₀ _ hg11_ne]; ring
  have hu01_le : Valued.v (uM 0 1 v) ≤ 1 :=
    (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp
      (mem_integralAdeles.mp ((mem_level1_iff.mp hu).1 0 1) v)
  have hu11_le : Valued.v (uM 1 1 v - 1) ≤ WithZero.exp (-(e : ℤ)) := by
    rw [he_eq]
    exact valued_le_of_mem_completedIdeal
      (Ideal.le_of_dvd ((narrowRayModulus 𝔫).pow_exponent_dvd_finitePart v))
      (mem_level1_iff.mp hu).2.2.2
  have hval_inv : Valued.v (algebraMap F (v.adicCompletion F)
      ((((u₁₁⁻¹ : (𝓞 F)ˣ) - 1 : 𝓞 F) : F))) ≤ WithZero.exp (-(e : ℤ)) := by
    rw [show ((((u₁₁⁻¹ : (𝓞 F)ˣ) - 1 : 𝓞 F) : F)) =
      (((u₁₁⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) - 1 from rfl, hsub_id]
    exact (Valuation.map_add _ _ _).trans (max_le
      ((Valuation.map_mul _ _ _).trans_le ((mul_le_of_le_one_right zero_le hu01_le).trans hg_ratio))
      hu11_le)
  have h_val_eq : Valued.v (algebraMap F (v.adicCompletion F)
      ((((u₁₁⁻¹ : (𝓞 F)ˣ) - 1 : 𝓞 F) : F))) =
      v.intValuation (((u₁₁⁻¹ : (𝓞 F)ˣ) - 1 : 𝓞 F)) := by
    rw [← HeightOneSpectrum.valuation_of_algebraMap (K := F),
      ← v.valuedAdicCompletion_eq_valuation' (K := F)]; rfl
  rw [h_val_eq, v.intValuation_le_pow_iff_mem] at hval_inv
  have hdiff : ((u₁₁ : 𝓞 F) - 1) = -(u₁₁ : 𝓞 F) * ((u₁₁⁻¹ : (𝓞 F)ˣ) - 1) := by
    rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, neg_sub]
  rw [hdiff]; exact Ideal.mul_mem_left _ _ hval_inv

omit [NumberField F] in
/-- For any `R`-algebra `R'` and ring with `2 = 0` in `R'`, `((ε u ^ k : ℤˣ) : R') = 1`. -/
theorem cast_zpow_eq_one_of_two_eq_zero {U : Subgroup (𝓞 F)ˣ} (ε : U →* ℤˣ) (k : ℤ)
    {R' : Type*} [CommRing R'] (h2 : (2 : R') = 0) (u : U) :
    ((ε u ^ k : ℤˣ) : R') = 1 :=
  cast_zpow_eq_one_of_two_zsmul_eq_zero ε k (fun r ↦ by rw [two_zsmul, ← two_mul, h2, zero_mul]) u

/-- **MAJOR-5 admissibility verification** on any `R`-algebra `R'` (`p > 2` via congruence mod
`pPartIdeal`/`𝔫`, and `p = 2` via `2 = 0` in `R'` or `Even k`):
if `IsAdmissibleWeight p k₀ 𝔫 R`, `Even (k - k₀)`, `u - 1 ∈ pPartIdeal p 𝔫`, and `ε u = 1`
whenever `0 < N_{F/ℚ}(u)`, then `((ε u ^ k : ℤˣ) : R') = 1`. -/
theorem cast_zpow_eq_one_of_isAdmissibleWeight {p k₀ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    (hadm : IsAdmissibleWeight p k₀ 𝔫 R) {U : Subgroup (𝓞 F)ˣ} {ε : U →* ℤˣ} {k : ℤ}
    (hk : Even (k - (k₀ : ℤ)))
    (hU_congr : ∀ u : U, (u.1 : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1)
    (hε_pos : ∀ u : U, 0 < Algebra.norm ℚ ((u.1 : 𝓞 F) : F) → ε u = 1) (u : U) :
    ((ε u ^ k : ℤˣ) : R') = 1 := by
  rcases hadm with hk0 | h2 | hnorm
  · rcases hk0 with ⟨m, hm⟩
    have hk_even : Even k := by simpa using hk.add (⟨(m : ℤ), by omega⟩ : Even (k₀ : ℤ))
    rcases hk_even with ⟨t, rfl⟩; rw [← two_mul, zpow_mul]
    rcases Int.units_eq_one_or (ε u) with h | h <;> simp [h]
  · have h2' : (2 : R') = 0 := by
      have h2R : (2 : R) = 0 := by simpa using h2 1
      rw [← map_ofNat (algebraMap R R') 2, h2R, map_zero]
    exact cast_zpow_eq_one_of_two_eq_zero ε k h2' u
  · rw [hε_pos u (hnorm u.1 (hU_congr u)), one_zpow, Units.val_one, Int.cast_one]

/-- Specialization of `cast_zpow_eq_one_of_isAdmissibleWeight` when `U` satisfies congruence
`u ≡ 1 (mod 𝔫)` (which automatically implies `u ≡ 1 (mod pPartIdeal p 𝔫)`). -/
theorem cast_zpow_eq_one_of_isAdmissibleWeight_mod_level {p k₀ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    (hadm : IsAdmissibleWeight p k₀ 𝔫 R) {U : Subgroup (𝓞 F)ˣ} {ε : U →* ℤˣ} {k : ℤ}
    (hk : Even (k - (k₀ : ℤ)))
    (hU_congr : ∀ u : U, (u.1 : 𝓞 F) - 1 ∈ 𝔫.1)
    (hε_pos : ∀ u : U, 0 < Algebra.norm ℚ ((u.1 : 𝓞 F) : F) → ε u = 1) (u : U) :
    ((ε u ^ k : ℤˣ) : R') = 1 :=
  cast_zpow_eq_one_of_isAdmissibleWeight hadm hk (fun v ↦ by
    have hdvd : (pPartIdeal p 𝔫).1 ∣ 𝔫.1 := Ideal.dvd_iff_le.mpr fun y hy ↦
      (narrowRayModulus (pPartIdeal p 𝔫)).mem_finitePart_of_forall_mem_pow_exponent fun w hw ↦
        Ideal.dvd_iff_le.mp ((exponent_pPartIdeal_eq_of_dvd p hw).2 ▸
          (narrowRayModulus 𝔫).pow_exponent_dvd_finitePart w) hy
    exact Ideal.le_of_dvd hdvd (hU_congr v)) hε_pos u

/-- Under `IsAdmissibleWeight p k₀ 𝔫 R`, any `b ∈ BorelPlus F` stabilizing `g ∈ CuspPUnram p 𝔫`
modulo `K1 𝔫` has `borelSign k R' b = 1` in any `R`-algebra `R'` when `Even (k - k₀)`. -/
theorem borelSign_eq_one_of_stabilizes_cuspPUnram {p k₀ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    (hadm : IsAdmissibleWeight p k₀ 𝔫 R) {k : ℤ} (hk : Even (k - (k₀ : ℤ)))
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔫)
    (hstab : diagEmb b * g * u = g) :
    borelSign k R' b = 1 := by
  obtain ⟨u₁₁, hu₁₁, hu₁₁_mem⟩ :=
    borel_diag_11_sub_one_mem_pPartIdeal_of_stabilizes_cuspPUnram p hg hb hu hstab
  rcases hadm with hk0 | h2 | hnorm
  · have hk_even : Even k := by
      rcases hk0 with ⟨m, hm⟩
      have hk0' : Even (k₀ : ℤ) := ⟨m, by omega⟩
      simpa using hk.add hk0'
    simp [borelSign, hk_even]
  · have h2R : (2 : R) = 0 := by simpa using h2 1
    have h2' : (2 : R') = 0 := by rw [← map_ofNat (algebraMap R R') 2, h2R, map_zero]
    unfold borelSign
    split_ifs
    · rfl
    · rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h2']
  · have hpos : 0 < Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) := by
      rw [← hu₁₁]
      exact hnorm u₁₁ hu₁₁_mem
    simp [borelSign, hpos]

end StabilizerAndMajor5

end Lib.HilbertModularForms.Geometry.Engine
