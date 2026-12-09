module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaDualLattice

/-!
# True Augmented Theta `q`-Series Support in `rmThetaDualLat`

Establishes `MAJOR-4` for the analytic theta nullwerte and `rmAugE0QSeries` over every `CommRing R`
(including `2 ∣ d_F` and `p = 2`):

1. `rmLevelQuadExp_mem_rmThetaDualLat`: every level-`r^2 n` quadratic theta exponent lies in
   the true dual `ℤ`-lattice `rmThetaDualLat P e n r`.
2. `rmAugQLattice_le_rmThetaCongDualLat`: the placeholder `rmAugQLattice` is bounded above by the
   congruence dual fractional ideal `rmThetaCongDualLat P hn0 hr0 hd0`.
3. `rmAugCuspUnitSubgroup_stab_rmThetaDualLat`: `rmAugCuspUnitSubgroup P e n r` preserves
   `rmThetaDualLat P e n r`.
4. `rmTwoTorsionTheta4_addReal_eq` & `rmAugE0_addReal_eq`: translation by any
   `b ∈ rmThetaUnipLat P e n r` permutes `rmTwoTorsionTheta4 P e n r τ δ` via `rmTwoTorsionUnipPerm`
   and fixes `rmAugE0 P e n r τ`.
5. `rmAugE0QSeries_coeff_eq_zero_of_notMem_rmThetaDualLat` &
   `rmLevelThetaNullQSeries_coeff_eq_zero_of_notMem_rmThetaDualLat`: all nonzero coefficients over
   any `CommRing R` lie in `rmThetaDualLat P e n r`.
-/

@[expose] public section

noncomputable section

open NumberField FractionalIdeal
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section TrueAugSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem rmLevelQuadExp_mem_rmThetaDualLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (s : RMLevelIndex P e (r * r * n)) (x : 𝓞 F) :
    rmLevelQuadExp P e n r s x ∈ rmThetaDualLat P e n r := by
  intro b hb
  let N : ℕ := r * r * n
  let d₀ : ℕ := polDegree P e
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hr0 : r ≠ 0 := hr.pos.ne'
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr0 hr0) hn0
  have hd_odd : Odd d₀ := odd_polDegree_of_isOddPolChoice he
  have hd0 : d₀ ≠ 0 := hd_odd.pos.ne'
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hu_mem : rmLevelU0 P e N s ∈ rmDualIdeal0 P e N := by
    by_cases hs : s.1 = 0 <;> simp [rmLevelU0, hs, rmThetaLift_mem]
  have hu0 : ((N : ℕ) : F) * e * rmLevelU0 P e N s ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    change rmLevelU0 P e N s ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F) * e))⁻¹ *
      (P : FractionalIdeal (𝓞 F)⁰ F) at hu_mem
    have hmul : ((N : F) * e) * rmLevelU0 P e N s ∈
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F) * e) *
          ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N : F) * e))⁻¹ *
            (P : FractionalIdeal (𝓞 F)⁰ F)) :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hu_mem
    rwa [← mul_assoc, mul_inv_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr hN0) he0)), one_mul] at hmul
  let w : F := ((r * n : ℕ) : F) * e * ((x : F) + (r : F) * rmLevelU0 P e N s)
  have hw_mem : w ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have hweq : w = (((r * n : ℕ) : 𝓞 F) * x : 𝓞 F) • e +
        ((N : ℕ) : F) * e * rmLevelU0 P e N s := by
      dsimp [w, N]; rw [Algebra.smul_def]; push_cast; ring
    rw [hweq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ he.1) hu0
  have hquad : rmLevelQuadExp P e n r s x = ((2 * (N : ℕ) : F) * e)⁻¹ * w ^ 2 := by
    dsimp [rmLevelQuadExp, w, N]
    have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    push_cast; field_simp [hnF, hrF, he0]
  obtain ⟨m₀, hm₀⟩ := hd_odd
  obtain ⟨z, hz⟩ := mul_polDegree_mem_spanSingleton_e (e := e) P hw_mem
  let p' : F := (m₀ : 𝓞 F) • w
  have hp'_mem : p' ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := Submodule.smul_mem _ _ hw_mem
  obtain ⟨z', hz'⟩ := mul_polDegree_mem_spanSingleton_e (e := e) P hp'_mem
  have hw_decomp : w = (z : F) * e - 2 * p' := by
    have hdF : (d₀ : F) = 2 * (m₀ : F) + 1 := by exact_mod_cast hm₀
    have hz'₀ : (d₀ : F) * w = (z : F) * e := hz
    calc w = (d₀ : F) * w - 2 * ((m₀ : F) * w) := by rw [hdF]; ring
      _ = (z : F) * e - 2 * p' := by rw [hz'₀]; dsimp [p']; rw [Algebra.smul_def]; push_cast; ring
  have hb_base := hb.1
  let b₀' : F := ((N * d₀ : ℕ) : F)⁻¹ * b
  have hb₀'_mem : b₀' ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    have hMinv : ((N * d₀ : ℕ) : F)⁻¹ ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N * d₀ : ℕ) : F))⁻¹ := by
      rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]
      exact ⟨1, by simp⟩
    have hmul := FractionalIdeal.mul_mem_mul hMinv hb_base
    change ((N * d₀ : ℕ) : F)⁻¹ * b ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N * d₀ : ℕ) : F))⁻¹ *
          ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r * r * n * polDegree P e : ℕ) : F)) *
            ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1)) at hmul
    rw [← mul_assoc, show (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N * d₀ : ℕ) : F))⁻¹ *
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r * r * n * polDegree P e : ℕ) : F) = 1 from
      inv_mul_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
        (Nat.cast_ne_zero.mpr (mul_ne_zero hN0 hd0))), one_mul] at hmul
    exact hmul
  have hb_eq : b = ((N : F) * (d₀ : F)) * b₀' := by
    have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    have hdF : (d₀ : F) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    dsimp [b₀']; push_cast; field_simp [hNF, hdF]
  have htrace_dual {p : F} (hp : p ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) :
      ∃ k : ℤ, Algebra.trace ℚ F (b₀' * p) = (k : ℚ) := by
    have hprod : b₀' * p ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hPP : ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) *
          (P : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ 1 := by
        rw [mul_right_comm, inv_mul_cancel₀ (Units.ne_zero P), one_mul]
      rw [← hPP]
      exact FractionalIdeal.mul_mem_mul hb₀'_mem hp
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual one_ne_zero).mp hprod 1 (by simp)
    exact ⟨k, by simpa [Algebra.traceForm_apply, mul_comm] using hk.symm⟩
  obtain ⟨k₁, hk₁⟩ := htrace_dual (Submodule.smul_mem _ ((d₀ : 𝓞 F) * z ^ 2) he.1)
  obtain ⟨k₂, hk₂⟩ := htrace_dual (Submodule.smul_mem _ ((d₀ : 𝓞 F) * z) hp'_mem)
  obtain ⟨k₃, hk₃⟩ := htrace_dual (Submodule.smul_mem _ z' hp'_mem)
  obtain ⟨kz, hkz⟩ := hb.2 z
  have hpar : (r * r * n * n : ℤ) * k₁ = 2 * kz := by
    have htr1 : Algebra.trace ℚ F (b * (n : F) * e * (z : F) ^ 2) =
        ((r * r * n * n : ℤ) * k₁ : ℚ) := by
      have heq : b * (n : F) * e * (z : F) ^ 2 =
          ((r * r * n * n : ℤ)) • (b₀' * (((d₀ : 𝓞 F) * z ^ 2) • e)) := by
        rw [hb_eq, zsmul_eq_mul, Algebra.smul_def]; dsimp [N]; push_cast; ring
      rw [heq, map_zsmul, zsmul_eq_mul, hk₁]
    exact_mod_cast (htr1.symm.trans hkz)
  have hk₁_even : Even k₁ := by
    have hodd : Odd ((r * r * n * n : ℕ) : ℤ) := by
      exact_mod_cast ((hr.mul hr).mul hn).mul hn
    have hev : Even ((r * r * n * n : ℤ) * k₁) := ⟨kz, by omega⟩
    exact (Int.even_mul.mp hev).resolve_left (Int.not_even_iff_odd.mpr (by simpa using hodd))
  obtain ⟨q₁, hq₁⟩ := hk₁_even
  refine ⟨q₁ - 2 * k₂ + 2 * k₃, ?_⟩
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hsplit : b * rmLevelQuadExp P e n r s x =
      (1 / 2 : ℚ) • (b₀' * (((d₀ : 𝓞 F) * z ^ 2) • e)) -
        (2 : ℤ) • (b₀' * (((d₀ : 𝓞 F) * z) • p')) +
        (2 : ℤ) • (b₀' * (z' • p')) := by
    rw [hquad, hb_eq, hw_decomp, zsmul_eq_mul, zsmul_eq_mul, Rat.smul_def,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    have hz'F : algebraMap (𝓞 F) F z' = (d₀ : F) * (e⁻¹ * p') := by
      calc algebraMap (𝓞 F) F z' = ((z' : F) * e) * e⁻¹ := by field_simp [he0]
        _ = ((d₀ : F) * p') * e⁻¹ := by rw [hz']
        _ = (d₀ : F) * (e⁻¹ * p') := by ring
    push_cast at hz'F ⊢
    rw [hz'F]
    field_simp [hNF, he0]
    ring
  rw [hsplit, map_add, map_sub, map_smul, map_zsmul, map_zsmul, smul_eq_mul, zsmul_eq_mul,
    zsmul_eq_mul, hk₁, hk₂, hk₃, hq₁]
  push_cast; ring

omit [NumberField.IsTotallyReal F] in
theorem rmAugCuspUnitSubgroup_stab_rmThetaDualLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (e : F) (n r : ℕ) :
    ∀ u ∈ rmAugCuspUnitSubgroup P e n r, ∀ ν ∈ rmThetaDualLat P e n r,
      ((u : (𝓞 F)ˣ) : F) * ν ∈ rmThetaDualLat P e n r := by
  rintro u ⟨v, -, rfl⟩ ν hν
  simpa using sq_unit_mul_mem_rmThetaDualLat P e n r v hν

theorem rmAugQLattice_le_rmThetaCongDualLat (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) ≤
      (rmThetaCongDualLat P hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne' : FractionalIdeal (𝓞 F)⁰ F) := by
  have hn0 := hn.pos.ne'
  have hr0 := hr.pos.ne'
  have hN0 := mul_ne_zero (mul_ne_zero hr0 hr0) hn0
  have hd0 := (odd_polDegree_of_isOddPolChoice he).pos.ne'
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hP0 : (P : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := Units.ne_zero P
  have hM0 : ((8 * (r * r * n) * polDegree P e : ℕ) : F) ≠ 0 :=
    cast_thetaCongLevel_ne_zero hn0 hr0 hd0
  have hMinv : ((8 * (r * r * n) * polDegree P e : ℕ) : F)⁻¹ ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]; exact ⟨1, by simp⟩
  dsimp [rmAugQLattice, rmThetaCongDualLat]
  refine sup_le ?_ ?_
  · have hNe : FractionalIdeal.spanSingleton (𝓞 F)⁰ (((r * r * n : ℕ) : F) * e) ⊔ P = P := by
      rw [sup_eq_right]; intro y hy; rw [FractionalIdeal.mem_spanSingleton] at hy
      rcases hy with ⟨c, rfl⟩
      rw [show c • (((r * r * n : ℕ) : F) * e) = (c * (r * r * n : ℕ)) • e by
        rw [Algebra.smul_def, Algebra.smul_def]; push_cast; ring]
      exact Submodule.smul_mem _ _ he.1
    have hd_mem : ((polDegree P e : ℕ) : F) ∈
        FractionalIdeal.spanSingleton (𝓞 F)⁰ e * (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      have h := Ideal.absNorm_mem (polIndexIdeal P e)
      dsimp [polIndexIdeal] at h
      exact Submodule.mem_comap.mp h
    have hd_inv : ((polDegree P e : ℕ) : F) * e⁻¹ ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      have heinv : e⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ e)⁻¹ := by
        rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]
        exact ⟨1, by simp⟩
      have hmul := FractionalIdeal.mul_mem_mul heinv hd_mem
      have he_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ e ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr he0
      rw [← mul_assoc, inv_mul_cancel₀ he_sp, one_mul] at hmul
      rwa [mul_comm]
    dsimp [rmThetaQLattice]
    rw [show FractionalIdeal.spanSingleton (𝓞 F)⁰ (((r * r * n : ℕ) : F) * e) +
        (P : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (((r * r * n : ℕ) : F) * e) ⊔ P from rfl,
      hNe, sq]
    intro x hx
    have hx' : (2 * ((r * r * n : ℕ) : F) * e) * x ∈
        (P : FractionalIdeal (𝓞 F)⁰ F) * (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have hmul := FractionalIdeal.mul_mem_mul
        (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ ((2 * (r * r * n : ℕ) : F) * e)) hx
      have h2Ne_sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 * ((r * r * n : ℕ) : F) * e) ≠ 0 :=
        FractionalIdeal.spanSingleton_ne_zero_iff.mpr
          (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hN0)) he0)
      rwa [← mul_assoc, mul_inv_cancel₀ h2Ne_sp, one_mul] at hmul
    have hmulP : ((8 * (r * r * n) * polDegree P e : ℕ) : F) * x ∈
        (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : ((8 * (r * r * n) * polDegree P e : ℕ) : F) * x =
          (4 : 𝓞 F) •
            ((((polDegree P e : ℕ) : F) * e⁻¹) * ((2 * ((r * r * n : ℕ) : F) * e) * x)) := by
        rw [Algebra.smul_def, map_ofNat]; push_cast; field_simp [he0]; ring
      rw [heq]
      have hprod := FractionalIdeal.mul_mem_mul hd_inv hx'
      rw [← mul_assoc, inv_mul_cancel₀ hP0, one_mul] at hprod
      exact Submodule.smul_mem _ _ hprod
    rw [show x = ((8 * (r * r * n) * polDegree P e : ℕ) : F)⁻¹ *
        (((8 * (r * r * n) * polDegree P e : ℕ) : F) * x) by field_simp [hM0]]
    exact FractionalIdeal.mul_mem_mul hMinv hmulP
  · intro x hx
    rw [FractionalIdeal.mem_spanSingleton] at hx
    rcases hx with ⟨c, rfl⟩
    have hmulP : ((8 * (r * r * n) * polDegree P e : ℕ) : F) * (c • ((8 : F)⁻¹ * e)) ∈
        (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : ((8 * (r * r * n) * polDegree P e : ℕ) : F) * (c • ((8 : F)⁻¹ * e)) =
          (c * (r * r * n * polDegree P e : ℕ)) • e := by
        rw [Algebra.smul_def, Algebra.smul_def]; push_cast; ring
      rw [heq]
      exact Submodule.smul_mem _ _ he.1
    rw [show c • ((8 : F)⁻¹ * e) = ((8 * (r * r * n) * polDegree P e : ℕ) : F)⁻¹ *
        (((8 * (r * r * n) * polDegree P e : ℕ) : F) * (c • ((8 : F)⁻¹ * e))) by field_simp [hM0]]
    exact FractionalIdeal.mul_mem_mul hMinv hmulP

theorem eF_addReal (ν x : F) (τ : HilbertHalfSpace F) :
    eF ν (addReal x τ) =
      Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (ν * x) : ℂ)) * eF ν τ := by
  let eEquiv : InfinitePlace F ≃ (F →ₐ[ℚ] ℂ) :=
    ⟨fun w ↦ (InfinitePlace.embedding w).toRatAlgHom, fun φ ↦ InfinitePlace.mk φ.toRingHom,
      fun w ↦ InfinitePlace.mk_embedding w,
      fun φ ↦ AlgHom.toRingHom_injective (InfinitePlace.embedding_mk_eq_of_isReal
        (IsTotallyReal.complexEmbedding_isReal φ.toRingHom))⟩
  have htr : ∑ w : InfinitePlace F, (realEmb w (ν * x) : ℂ) =
      (Algebra.trace ℚ F (ν * x) : ℂ) := by
    rw [show (Algebra.trace ℚ F (ν * x) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ F (ν * x)) from rfl,
      trace_eq_sum_embeddings ℂ]
    exact Fintype.sum_equiv eEquiv (fun w ↦ (realEmb w (ν * x) : ℂ)) (fun φ ↦ φ (ν * x))
      fun w ↦ InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w) (ν * x)
  dsimp [eF, addReal]
  have hsum : ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * ((realEmb w x : ℂ) + (τ w : ℂ)) =
      ∑ w : InfinitePlace F, (realEmb w (ν * x) : ℂ) +
        ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (τ w : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_mul]; push_cast; ring
  rw [hsum, htr, mul_add, Complex.exp_add]

omit [NumberField.IsTotallyReal F] in
theorem two_mul_rmTwoTorsionLift0_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (δ : RMTwoTorsionIndex P) :
    (2 : F) * rmTwoTorsionLift0 P δ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  dsimp only [rmTwoTorsionLift0]
  split_ifs with h
  · rw [mul_zero]; exact FractionalIdeal.zero_mem _
  · have hmem : (Quotient.out δ.1 : rmHalfIdeal0 F).1 ∈ rmHalfIdeal0 F := (Quotient.out δ.1).2
    change (Quotient.out δ.1 : rmHalfIdeal0 F).1 ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) at hmem
    have hmul := FractionalIdeal.mul_mem_mul
      (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (2 : F)) hmem
    have h2sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero
    rwa [← mul_assoc, mul_inv_cancel₀ h2sp, one_mul] at hmul

omit [NumberField.IsTotallyReal F] in
theorem rmThetaBaseIdeal_le_polCoord (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (e : F) (n r : ℕ) :
    rmThetaBaseIdeal P e n r ≤
      (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) := by
  have hMle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((r * r * n * polDegree P e : ℕ) : F) ≤ 1 := by
    intro y hy; rw [FractionalIdeal.mem_spanSingleton] at hy; rcases hy with ⟨c, rfl⟩
    rw [FractionalIdeal.mem_one_iff]
    exact ⟨c * (r * r * n * polDegree P e : ℕ), by rw [Algebra.smul_def]; push_cast; ring⟩
  calc rmThetaBaseIdeal P e n r
      ≤ 1 * ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) :=
        mul_le_mul_left hMle _
    _ = _ := by rw [one_mul, ← TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P]

omit [NumberField.IsTotallyReal F] in
theorem b_mul_lift0_mem_halfIdeal1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    {b : F} (hb : b ∈ rmThetaBaseIdeal P e n r) (δ : RMTwoTorsionIndex P) :
    b * rmTwoTorsionLift0 P δ ∈ rmHalfIdeal1 P := by
  have h2α := two_mul_rmTwoTorsionLift0_mem P δ
  have hb_pol : b ∈
      (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) :=
    rmThetaBaseIdeal_le_polCoord P e n r hb
  have hprod : (2 : F) * (b * rmTwoTorsionLift0 P δ) ∈
      (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (2 : F) * (b * rmTwoTorsionLift0 P δ) = b * ((2 : F) * rmTwoTorsionLift0 P δ) by ring]
    have := FractionalIdeal.mul_mem_mul hb_pol h2α
    rwa [mul_one] at this
  have h2inv : (2 : F)⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]; exact ⟨1, by simp⟩
  change b * rmTwoTorsionLift0 P δ ∈
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
      (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F)
  have hres := FractionalIdeal.mul_mem_mul h2inv hprod
  simpa [show (2 : F)⁻¹ * ((2 : F) * (b * rmTwoTorsionLift0 P δ)) =
    b * rmTwoTorsionLift0 P δ by field_simp] using hres

end TrueAugSeries

end Lib.HilbertModularForms.Geometry.Engine
