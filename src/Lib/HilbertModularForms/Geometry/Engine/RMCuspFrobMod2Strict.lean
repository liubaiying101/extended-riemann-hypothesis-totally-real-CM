module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspFrobMod2
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries

/-!
# Strictness & Theta-Lattice Inclusion under the Frobenius-mod-2 Dichotomy
-/

@[expose] public section

noncomputable section

open NumberField FractionalIdeal
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section FrobMod2Strict

variable {F : Type} [Field F] [NumberField F]

theorem rmThetaQLattice_le_rmThetaDualLat_of_frobMod2Sq_surjective
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hsurj : Function.Surjective (frobMod2Sq F))
    [NumberField.IsTotallyReal F] :
    ((rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne') :
        FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ ≤
      rmThetaDualLat P e n r := by
  have hn0 := hn.pos.ne'
  have hr0 := hr.pos.ne'
  have hN0 := mul_ne_zero (mul_ne_zero hr0 hr0) hn0
  have hd0 := (odd_polDegree_of_isOddPolChoice he).pos.ne'
  rw [rmThetaDualLat_eq_twoBaseDual_of_frobMod2Sq_surjective P he hn hr hsurj]
  intro ν hν
  change ν ∈ (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F) at hν
  change ν ∈ (rmThetaTwoBaseDual P hn0 hr0 hd0 : FractionalIdeal (𝓞 F)⁰ F)
  have hsq : FractionalIdeal.spanSingleton (𝓞 F)⁰ (((r * r * n : ℕ) : F) * e) ⊔
      (P : FractionalIdeal (𝓞 F)⁰ F) = P := by
    rw [sup_eq_right]
    intro y hy
    rw [FractionalIdeal.mem_spanSingleton] at hy
    rcases hy with ⟨c, rfl⟩
    rw [show c • (((r * r * n : ℕ) : F) * e) = (c * (r * r * n : ℕ)) • e by
      rw [Algebra.smul_def, Algebra.smul_def]; push_cast; ring]
    exact Submodule.smul_mem _ _ he.1
  have hd_mem : ((polDegree P e : ℕ) : F) ∈
      FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have h := Ideal.absNorm_mem (polIndexIdeal P e)
    dsimp [polIndexIdeal] at h
    exact Submodule.mem_comap.mp h
  have hle : (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (rmThetaTwoBaseDual P hn0 hr0 hd0 : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp [rmThetaQLattice, rmThetaTwoBaseDual]
    have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
    have hP0 : (P : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := Units.ne_zero P
    rw [show FractionalIdeal.spanSingleton (𝓞 F)⁰ (((r * r * n : ℕ) : F) * e) +
        (P : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (((r * r * n : ℕ) : F) * e) ⊔ P from rfl, hsq, sq]
    intro x hx
    have hx' : (2 * ((r * r * n : ℕ) : F) * e) * x ∈
        (P : FractionalIdeal (𝓞 F)⁰ F) * (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have hmul := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((2 * (r * r * n : ℕ) : F) * e)) hx
      have h2Ne_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 * ((r * r * n : ℕ) : F) * e) ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr
          (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hN0)) he0)
      rwa [← mul_assoc, mul_inv_cancel₀ h2Ne_sp, one_mul] at hmul
    have hd_inv : ((polDegree P e : ℕ) : F) * e⁻¹ ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      have heinv : e⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ e)⁻¹ := by
        rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]
        exact ⟨1, by simp⟩
      have hmul := FractionalIdeal.mul_mem_mul heinv hd_mem
      have he_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ e ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr he0
      rw [← mul_assoc, inv_mul_cancel₀ he_sp, one_mul] at hmul
      rwa [mul_comm]
    have hmulP : ((2 * (r * r * n * polDegree P e) : ℕ) : F) * x ∈
        (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : ((2 * (r * r * n * polDegree P e) : ℕ) : F) * x =
          (((polDegree P e : ℕ) : F) * e⁻¹) * ((2 * ((r * r * n : ℕ) : F) * e) * x) := by
        push_cast; field_simp [he0]
      rw [heq]
      have hprod := FractionalIdeal.mul_mem_mul hd_inv hx'
      rwa [← mul_assoc, inv_mul_cancel₀ hP0, one_mul] at hprod
    have hMinv : ((2 * (r * r * n * polDegree P e) : ℕ) : F)⁻¹ ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰
          ((2 * (r * r * n * polDegree P e) : ℕ) : F))⁻¹ := by
      rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]
      exact ⟨1, by simp⟩
    have hM0 : ((2 * (r * r * n * polDegree P e) : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero two_ne_zero (mul_ne_zero hN0 hd0))
    rw [show x = ((2 * (r * r * n * polDegree P e) : ℕ) : F)⁻¹ *
        (((2 * (r * r * n * polDegree P e) : ℕ) : F) * x) by field_simp [hM0]]
    exact FractionalIdeal.mul_mem_mul hMinv hmulP
  exact hle hν

theorem strict_rmThetaUnipLat_of_not_frobMod2Sq_surjective
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hnsurj : ¬ Function.Surjective (frobMod2Sq F)) :
    (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r :
        FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) <
      rmThetaUnipLat P e n r ∧
    rmThetaDualLat P e n r <
      ((rmThetaTwoBaseDual P hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne' :
        FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let B := NumberField.RingOfIntegers.basis F
  let BQ := NumberField.integralBasis F
  let dB := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) BQ
  let π : (ι → ZMod 2) →+ (𝓞 F ⧸ twoIdeal F) :=
    { toFun := fun c ↦ Ideal.Quotient.mk (twoIdeal F) (∑ i, ((c i).val : ℤ) • B i)
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by
        rw [← map_add, Ideal.Quotient.eq]
        have hdiff : ∀ i, ∃ k : ℤ,
            ((c₁ i + c₂ i).val : ℤ) - ((c₁ i).val : ℤ) - ((c₂ i).val : ℤ) = 2 * k := fun i ↦
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simp)
        choose k hk using hdiff
        have hsum : (∑ i, ((c₁ i + c₂ i).val : ℤ) • B i) -
            ((∑ i, ((c₁ i).val : ℤ) • B i) + (∑ i, ((c₂ i).val : ℤ) • B i)) =
            2 * ∑ i, k i • B i := by
          calc (∑ i, ((c₁ i + c₂ i).val : ℤ) • B i) -
                ((∑ i, ((c₁ i).val : ℤ) • B i) + (∑ i, ((c₂ i).val : ℤ) • B i))
              = ∑ i, (((c₁ i + c₂ i).val : ℤ) - ((c₁ i).val : ℤ) - ((c₂ i).val : ℤ)) • B i := by
                rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [sub_smul, sub_smul, sub_sub]
            _ = ∑ i, (2 : ℤ) • (k i • B i) := Finset.sum_congr rfl fun i _ ↦ by rw [hk i, mul_smul]
            _ = 2 * ∑ i, k i • B i := by rw [← Finset.smul_sum, zsmul_eq_mul]; norm_num
        change (∑ i, (((c₁ + c₂) i).val : ℤ) • B i) -
            ((∑ i, ((c₁ i).val : ℤ) • B i) + (∑ i, ((c₂ i).val : ℤ) • B i)) ∈ twoIdeal F
        simp only [Pi.add_apply]
        rw [hsum]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)) }
  have hπ_surj : Function.Surjective π := fun q ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨fun i ↦ (B.repr x i : ZMod 2), ?_⟩
    dsimp [π]; rw [Ideal.Quotient.eq]
    have hmod : ∀ i, ∃ k : ℤ, ((B.repr x i : ZMod 2).val : ℤ) - B.repr x i = 2 * k := fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simp)
    choose k hk using hmod
    have hsum : (∑ i, ((B.repr x i : ZMod 2).val : ℤ) • B i) - x = 2 * ∑ i, k i • B i := by
      conv_lhs => rhs; rw [← B.sum_repr x]
      rw [← Finset.sum_sub_distrib]
      calc ∑ i, (((B.repr x i : ZMod 2).val : ℤ) • B i - B.repr x i • B i)
          = ∑ i, (2 : ℤ) • (k i • B i) := Finset.sum_congr rfl fun i _ ↦ by
            rw [← sub_smul, hk i, mul_smul]
        _ = 2 * ∑ i, k i • B i := by rw [← Finset.smul_sum, zsmul_eq_mul]; norm_num
    rw [hsum]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  let W : Submodule (ZMod 2) (ι → ZMod 2) :=
    { carrier := {c | π c ∈ Set.range (frobMod2Sq F)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {c₁ c₂} ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂, map_add]⟩
      smul_mem' := fun r {c} hc ↦ by
        fin_cases r
        · refine ⟨0, ?_⟩
          change (0 : 𝓞 F ⧸ twoIdeal F) ^ 2 = π ((0 : ZMod 2) • c)
          simp [zero_smul]
        · change π ((1 : ZMod 2) • c) ∈ Set.range (frobMod2Sq F)
          rw [one_smul]; exact hc }
  have hW_lt : W < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hnsurj fun q ↦ by
    obtain ⟨c, rfl⟩ := hπ_surj q
    exact (htop ▸ Submodule.mem_top : c ∈ W)
  obtain ⟨φ, hφ0, hW_ker⟩ := W.exists_le_ker_of_lt_top hW_lt
  let d₀ : F := ∑ i : ι, (if φ (Pi.single i 1) = 0 then (0 : F) else dB i)
  have hd₀_dual : ∀ y : 𝓞 F, Algebra.trace ℚ F (d₀ * (y : F)) =
      ∑ i : ι, (B.repr y i : ℚ) * (if φ (Pi.single i 1) = 0 then (0 : ℚ) else 1) := fun y ↦ by
    have hy : (y : F) = ∑ j : ι, (B.repr y j : ℚ) • BQ j := by
      have hy0 : y = ∑ j : ι, B.repr y j • B j := (B.sum_repr y).symm
      calc (y : F) = algebraMap (𝓞 F) F (∑ j : ι, B.repr y j • B j) := congrArg _ hy0
        _ = ∑ j : ι, (B.repr y j : ℚ) • BQ j := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [zsmul_eq_mul, map_mul, map_intCast, NumberField.integralBasis_apply, Rat.smul_def]
          push_cast; rfl
    rw [hy, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    dsimp [d₀]
    rw [Finset.sum_mul, map_sum, Finset.sum_eq_single j]
    · by_cases hφj : φ (Pi.single j 1) = 0
      · simp [hφj]
      · simp only [hφj, ↓reduceIte]
        simpa [Algebra.traceForm_apply, mul_comm] using
          LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ F) BQ j j
    · intro i _ hij
      by_cases hφi : φ (Pi.single i 1) = 0
      · simp [hφi]
      · simp only [hφi, ↓reduceIte]
        have h0 := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate ℚ F) BQ i j
        simp only [Algebra.traceForm_apply, hij.symm, ↓reduceIte] at h0
        simpa [mul_comm] using h0
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hd₀_mod2 : ∀ y : 𝓞 F, ((Algebra.trace ℚ F (d₀ * (y : F))).num : ZMod 2) =
      φ (fun i ↦ (B.repr y i : ZMod 2)) := fun y ↦ by
    have htr := hd₀_dual y
    let S : ℤ := ∑ i : ι, B.repr y i * (if φ (Pi.single i 1) = 0 then 0 else 1)
    have htrS : Algebra.trace ℚ F (d₀ * (y : F)) = (S : ℚ) := by
      rw [htr]; dsimp [S]; push_cast
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [htrS, Rat.num_intCast]
    have hc : (fun i ↦ (B.repr y i : ZMod 2)) = ∑ i : ι, (B.repr y i : ZMod 2) • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hc, map_sum]
    dsimp [S]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul]
    by_cases h : φ (Pi.single i 1) = 0
    · simp [h]
    · have h1 : φ (Pi.single i 1) = 1 := by
        generalize hval : φ (Pi.single i 1) = t at h ⊢
        fin_cases t
        · exact absurd rfl h
        · rfl
      simp [h1]
  have hd₀_mem : d₀ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    intro y hy
    rw [FractionalIdeal.mem_one_iff] at hy
    rcases hy with ⟨y₀, rfl⟩
    refine ⟨∑ i : ι, B.repr y₀ i * (if φ (Pi.single i 1) = 0 then 0 else 1), ?_⟩
    rw [Algebra.traceForm_apply, hd₀_dual]; push_cast
    refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  have hd₀_sq : ∀ x : 𝓞 F, ∃ k : ℤ, Algebra.trace ℚ F (d₀ * (x : F) ^ 2) = (2 * k : ℚ) := by
    intro x
    have hcW : (fun i ↦ (B.repr (x ^ 2) i : ZMod 2)) ∈ W := by
      change π (fun i ↦ (B.repr (x ^ 2) i : ZMod 2)) ∈ Set.range (frobMod2Sq F)
      refine ⟨Ideal.Quotient.mk (twoIdeal F) x, ?_⟩
      change Ideal.Quotient.mk (twoIdeal F) x ^ 2 = _
      dsimp [π]
      rw [← map_pow, eq_comm, Ideal.Quotient.eq]
      have hmod : ∀ i, ∃ k : ℤ, ((B.repr (x ^ 2) i : ZMod 2).val : ℤ) - B.repr (x ^ 2) i = 2 * k :=
        fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simp)
      choose k hk using hmod
      have hsum : (∑ i, ((B.repr (x ^ 2) i : ZMod 2).val : ℤ) • B i) - x ^ 2 =
          2 * ∑ i, k i • B i := by
        conv_lhs => rhs; rw [← B.sum_repr (x ^ 2)]
        rw [← Finset.sum_sub_distrib]
        calc ∑ i, (((B.repr (x ^ 2) i : ZMod 2).val : ℤ) • B i - B.repr (x ^ 2) i • B i)
            = ∑ i, (2 : ℤ) • (k i • B i) := Finset.sum_congr rfl fun i _ ↦ by
              rw [← sub_smul, hk i, mul_smul]
          _ = 2 * ∑ i, k i • B i := by rw [← Finset.smul_sum, zsmul_eq_mul]; norm_num
      change (∑ i, ((B.repr (x ^ 2) i : ZMod 2).val : ℤ) • B i) - x ^ 2 ∈ twoIdeal F
      rw [hsum]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have hker := LinearMap.mem_ker.mp (hW_ker hcW)
    have hnum0 : ((Algebra.trace ℚ F (d₀ * ((x ^ 2 : 𝓞 F) : F))).num : ZMod 2) = 0 := by
      rw [hd₀_mod2, hker]
    have hdvd : (2 : ℤ) ∣ (Algebra.trace ℚ F (d₀ * ((x ^ 2 : 𝓞 F) : F))).num :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnum0
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, ?_⟩
    have htr_int : ∃ m : ℤ, Algebra.trace ℚ F (d₀ * ((x ^ 2 : 𝓞 F) : F)) = (m : ℚ) := by
      have hm := (FractionalIdeal.mem_dual one_ne_zero).mp hd₀_mem (x ^ 2 : 𝓞 F)
        ((FractionalIdeal.mem_one_iff _).mpr ⟨x ^ 2, rfl⟩)
      obtain ⟨m, hm⟩ := hm
      exact ⟨m, by simpa [Algebra.traceForm_apply, mul_comm] using hm.symm⟩
    obtain ⟨m, hm⟩ := htr_int
    have hm_num : m = 2 * k := by
      have hnum := congrArg Rat.num hm
      rw [Rat.num_intCast] at hnum
      rw [← hnum, hk]
    push_cast at hm ⊢
    rw [hm, hm_num]; push_cast; ring
  have hex_i : ∃ i₀ : ι, φ (Pi.single i₀ 1) ≠ 0 := by
    by_contra! hall
    apply hφ0; refine LinearMap.ext fun c ↦ ?_
    have hc : c = ∑ i : ι, c i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hc, map_sum, Finset.sum_eq_zero fun i _ ↦ by simp [hall i], LinearMap.zero_apply]
  obtain ⟨i₀, hi₀⟩ := hex_i
  let a : 𝓞 F := B i₀
  have htr_a_odd : Odd (Algebra.trace ℚ F (d₀ * (a : F))).num := by
    have hmod : ((Algebra.trace ℚ F (d₀ * (a : F))).num : ZMod 2) = 1 := by
      rw [hd₀_mod2]
      have hc : (fun i ↦ (B.repr (B i₀) i : ZMod 2)) = Pi.single i₀ 1 := by
        ext j; simp [B.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [hc]
      generalize hval : φ (Pi.single i₀ 1) = t at hi₀ ⊢
      fin_cases t
      · exact absurd rfl hi₀
      · rfl
    rw [← Int.not_even_iff_odd]
    rintro ⟨k, hk⟩
    have h0 : ((2 * k : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_mul]; exact mul_eq_zero_of_left rfl _
    rw [show k + k = 2 * k by ring] at hk
    rw [hk, h0] at hmod
    exact zero_ne_one hmod
  -- Build witness `b = M_odd * q * d₀` with `q = d_pol * e⁻¹ ∈ P⁻¹`
  let M_odd : ℕ := r * r * n * polDegree P e
  let d_pol : ℕ := polDegree P e
  have hn0 := hn.pos.ne'
  have hr0 := hr.pos.ne'
  have hd_odd := odd_polDegree_of_isOddPolChoice he
  have hd0 := hd_odd.pos.ne'
  have hM_odd : Odd M_odd := ((hr.mul hr).mul hn).mul hd_odd
  have he0 : e ≠ 0 := by
    intro h0
    have hbot : polIndexIdeal P e = ⊥ := by ext y; simp [polIndexIdeal, h0]
    exact hd0 (by simp [polDegree, hbot])
  have hq_mem : (d_pol : F) * e⁻¹ ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    have hd_mem : ((d_pol : ℕ) : 𝓞 F) ∈ polIndexIdeal P e := by
      simpa [d_pol, polDegree] using Ideal.absNorm_mem (polIndexIdeal P e)
    have hd_frac : (d_pol : F) ∈
        FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      dsimp [polIndexIdeal] at hd_mem; exact Submodule.mem_comap.mp hd_mem
    have heinv : e⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ e)⁻¹ := by
      rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]; exact ⟨1, by simp⟩
    have hmul := FractionalIdeal.mul_mem_mul heinv hd_frac
    have he_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ e ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr he0
    rw [← mul_assoc, inv_mul_cancel₀ he_sp, one_mul] at hmul
    rwa [mul_comm]
  let q : F := (d_pol : F) * e⁻¹
  let b : F := (M_odd : F) * q * d₀
  have hb_base : b ∈ rmThetaBaseIdeal P e n r := by
    dsimp [b, rmThetaBaseIdeal]
    rw [show (M_odd : F) * q * d₀ = ((r * r * n * polDegree P e : ℕ) : F) * (q * d₀) by
      dsimp [M_odd]; ring]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
      (FractionalIdeal.mul_mem_mul hq_mem hd₀_mem)
  have hb_unip : b ∈ rmThetaUnipLat P e n r := by
    refine ⟨hb_base, fun x ↦ ?_⟩
    obtain ⟨kx, hkx⟩ := hd₀_sq x
    refine ⟨(M_odd * n * d_pol : ℕ) * kx, ?_⟩
    have heq : b * (n : F) * e * (x : F) ^ 2 =
        ((M_odd * n * d_pol : ℕ) : ℤ) • (d₀ * (x : F) ^ 2) := by
      dsimp [b, q]; rw [zsmul_eq_mul]; push_cast; field_simp [he0]
    rw [heq, map_zsmul, zsmul_eq_mul, hkx]; push_cast; ring
  let ν : F := ((2 * M_odd : ℕ) : F)⁻¹ * e * (a : F)
  have hν_mem : ν ∈ (rmThetaTwoBaseDual P hn0 hr0 hd0 : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp [ν, rmThetaTwoBaseDual]
    have hMinv : ((2 * M_odd : ℕ) : F)⁻¹ ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r * r * n * polDegree P e) : ℕ) : F))⁻¹ := by
      rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]
      exact ⟨1, by dsimp [M_odd]; simp⟩
    have hea : e * (a : F) ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ he.1
    simpa [mul_assoc] using FractionalIdeal.mul_mem_mul hMinv hea
  have hbν_not_int : ¬ ∃ k : ℤ, Algebra.trace ℚ F (b * ν) = (k : ℚ) := by
    rintro ⟨k, hk⟩
    have hMF : (M_odd : F) ≠ 0 := Nat.cast_ne_zero.mpr hM_odd.pos.ne'
    have heq : b * ν = (d_pol / 2 : ℚ) • (d₀ * (a : F)) := by
      dsimp [b, q, ν]; rw [Rat.smul_def]; push_cast; field_simp [he0, hMF]
    rw [heq, map_smul, smul_eq_mul] at hk
    have htr_int : ∃ m : ℤ, Algebra.trace ℚ F (d₀ * (a : F)) = (m : ℚ) := by
      have hm := (FractionalIdeal.mem_dual one_ne_zero).mp hd₀_mem a
        ((FractionalIdeal.mem_one_iff _).mpr ⟨a, rfl⟩)
      obtain ⟨m, hm⟩ := hm
      exact ⟨m, by simpa [Algebra.traceForm_apply, mul_comm] using hm.symm⟩
    obtain ⟨m, hm⟩ := htr_int
    have hm_num : m = (Algebra.trace ℚ F (d₀ * (a : F))).num := by
      have := congrArg Rat.num hm; simpa using this.symm
    have hm_odd : Odd m := hm_num ▸ htr_a_odd
    rw [hm] at hk
    have h2 : (d_pol : ℤ) * m = 2 * k := by
      exact_mod_cast (show (d_pol : ℚ) * (m : ℚ) = (2 * k : ℚ) by linarith)
    have hev : Even ((d_pol : ℤ) * m) := ⟨k, by omega⟩
    exact Int.not_even_iff_odd.mpr ((by exact_mod_cast hd_odd : Odd (d_pol : ℤ)).mul hm_odd) hev
  have hν_not : ν ∉ rmThetaDualLat P e n r := fun hν ↦ hbν_not_int (hν b hb_unip)
  have hb_not : b ∉ (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r :
      FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) := by
    intro hb2
    have h2ne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r ≠ 0 :=
      mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero)
        (rmThetaBaseIdeal_ne_zero P hn0 hr0 hd0)
    have hν_dual : ν ∈ traceDualLat
        (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) *
          rmThetaBaseIdeal P e n r : FractionalIdeal (𝓞 F)⁰ F) :
          Submodule (𝓞 F) F).restrictScalars ℤ) := by
      rw [mem_traceDualLat_fracIdeal_iff h2ne, dual_two_rmThetaBaseIdeal P hn0 hr0 hd0]
      exact hν_mem
    exact hbν_not_int (hν_dual b hb2)
  refine ⟨lt_of_le_of_ne (rmThetaTwoBase_le_rmThetaUnipLat P he.1 n r) ?_,
    lt_of_le_of_ne ?_ ?_⟩
  · intro heq; rw [← heq] at hb_unip; exact hb_not hb_unip
  · intro x hx
    change x ∈ (rmThetaTwoBaseDual P hn0 hr0 hd0 : FractionalIdeal (𝓞 F)⁰ F)
    rw [← dual_two_rmThetaBaseIdeal P hn0 hr0 hd0]
    exact rmThetaDualLat_le_rmThetaTwoBaseDual P he.1 hn0 hr0 hd0 hx
  · intro heq; rw [heq] at hν_not; exact hν_not hν_mem

end FrobMod2Strict

end Lib.HilbertModularForms.Geometry.Engine
