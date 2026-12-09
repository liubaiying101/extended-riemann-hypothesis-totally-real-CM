module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaDualLattice
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Frobenius mod 2 Dichotomy for the Augmented Theta Unipotent Lattice

Analyzes the quadratic condition `Tr_{F/ℚ}(b * n * e * x^2) ∈ 2 ℤ` defining `rmThetaUnipLat`
via the Frobenius square endomorphism `frobMod2Sq : 𝓞_F / 2 𝓞_F →+* 𝓞_F / 2 𝓞_F`:

1. When `2 ∤ discr F`, `frobMod2Sq F` is surjective (`frobMod2Sq_surjective_of_not_two_dvd_discr`).
2. Whenever `frobMod2Sq F` is surjective, `rmThetaUnipLat = 2 * M_odd * P⁻¹ * 𝔡⁻¹`,
   `rmThetaDualLat = (2 * M_odd)⁻¹ * P` is an `𝓞_F`-fractional ideal, and it contains
   `rmThetaQLattice P he (r * r * n)`.
3. Whenever `frobMod2Sq F` is NOT surjective (e.g. `2 ∣ discr F` such as `ℚ(√2)`),
   `2 * M_odd * P⁻¹ * 𝔡⁻¹ < rmThetaUnipLat` and `rmThetaDualLat < (2 * M_odd)⁻¹ * P` strictly.
-/

@[expose] public section

noncomputable section

open NumberField FractionalIdeal
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section FrobMod2

variable {F : Type} [Field F] [NumberField F]

/-- The principal ideal `(2) ⊆ 𝓞_F`. -/
def twoIdeal (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) :=
  Ideal.span {(2 : 𝓞 F)}

private lemma two_quot_twoIdeal_eq_zero :
    (2 : 𝓞 F ⧸ twoIdeal F) = 0 := by
  rw [show (2 : 𝓞 F ⧸ twoIdeal F) = Ideal.Quotient.mk (twoIdeal F) (2 : 𝓞 F) from rfl,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The Frobenius square ring endomorphism `x ↦ x ^ 2` on `𝓞_F / 2 𝓞_F`. -/
def frobMod2Sq (F : Type) [Field F] [NumberField F] :
    (𝓞 F ⧸ twoIdeal F) →+* (𝓞 F ⧸ twoIdeal F) where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := mul_pow x y 2
  map_zero' := zero_pow two_ne_zero
  map_add' x y := by
    have h2 : (2 : 𝓞 F ⧸ twoIdeal F) = 0 := two_quot_twoIdeal_eq_zero
    calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma finite_quot_twoIdeal (F : Type) [Field F] [NumberField F] :
    Finite (𝓞 F ⧸ twoIdeal F) := by
  let B := NumberField.RingOfIntegers.basis F
  let g : (Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ZMod 2) → (𝓞 F ⧸ twoIdeal F) :=
    fun c ↦ Ideal.Quotient.mk (twoIdeal F) (∑ i, ((c i).val : ℤ) • B i)
  refine Finite.of_surjective g fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨fun i ↦ ((B.repr x i : ℤ) : ZMod 2), ?_⟩
  dsimp only [g]
  rw [Ideal.Quotient.eq]
  have hmod : ∀ i, ∃ k : ℤ, B.repr x i - (((((B.repr x i : ℤ) : ZMod 2)).val : ℕ) : ℤ) = 2 * k :=
    fun i ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simp)
  choose k hk using hmod
  have hsub : x - ∑ i, (((((B.repr x i : ℤ) : ZMod 2)).val : ℕ) : ℤ) • B i =
      2 * ∑ i, k i • B i := by
    calc x - ∑ i, (((((B.repr x i : ℤ) : ZMod 2)).val : ℕ) : ℤ) • B i
        = (∑ i, B.repr x i • B i) -
            ∑ i, (((((B.repr x i : ℤ) : ZMod 2)).val : ℕ) : ℤ) • B i := by
          rw [B.sum_repr]
      _ = ∑ i, (B.repr x i - (((((B.repr x i : ℤ) : ZMod 2)).val : ℕ) : ℤ)) • B i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
      _ = ∑ i, (2 : ℤ) • (k i • B i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [hk i, mul_smul]
      _ = 2 * ∑ i, k i • B i := by
          rw [← Finset.smul_sum, show (2 : ℤ) • (∑ i, k i • B i) = 2 * ∑ i, k i • B i by
            rw [zsmul_eq_mul]; norm_num]
  rw [← neg_mem_iff, neg_sub, hsub]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

theorem frobMod2Sq_surjective_of_not_two_dvd_discr
    (hdiscr : ¬ (2 : ℤ) ∣ NumberField.discr F) :
    Function.Surjective (frobMod2Sq F) := by
  have := finite_quot_twoIdeal F
  rw [← Finite.injective_iff_surjective, RingHom.injective_iff_ker_eq_bot,
    RingHom.ker_eq_bot_iff_eq_zero]
  intro q hq
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  change (Ideal.Quotient.mk (twoIdeal F) a) ^ 2 = 0 at hq
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, twoIdeal, Ideal.mem_span_singleton] at hq
  let B := NumberField.RingOfIntegers.basis F
  have htr : ∀ i, (2 : ℤ) ∣ Algebra.trace ℤ (𝓞 F) (B i * a) := fun i ↦ by
    let y : 𝓞 F := B i * a
    obtain ⟨z₀, hz₀⟩ := hq
    let z : 𝓞 F := B i ^ 2 * z₀
    have hy2 : y ^ 2 = 2 * z := by
      calc y ^ 2 = B i ^ 2 * a ^ 2 := mul_pow _ _ 2
        _ = B i ^ 2 * (2 * z₀) := by rw [hz₀]
        _ = 2 * z := by dsimp [z]; ring
    let f : 𝓞 F →ₗ[ℤ] 𝓞 F := Algebra.lmul ℤ (𝓞 F) y
    let M : Matrix _ _ ℤ := LinearMap.toMatrix B B f
    let M2 : Matrix _ _ (ZMod 2) := M.map (Int.castRingHom (ZMod 2))
    have hf2 : f * f = (2 : ℕ) • Algebra.lmul ℤ (𝓞 F) z := by
      refine LinearMap.ext fun w ↦ ?_
      change y * (y * w) = (2 : ℕ) • (z * w)
      rw [← mul_assoc, ← sq, hy2, nsmul_eq_mul]; push_cast; ring
    have hM2_sq : M2 ^ 2 = 0 := by
      rw [sq, ← Matrix.map_mul]
      ext j k
      have hmul : (M * M) j k = 2 * (LinearMap.toMatrix B B (Algebra.lmul ℤ (𝓞 F) z)) j k := by
        rw [← LinearMap.toMatrix_mul, hf2, map_nsmul, Matrix.smul_apply, nsmul_eq_mul]
        rfl
      rw [Matrix.map_apply, Matrix.zero_apply, hmul, map_mul]
      exact mul_eq_zero_of_left (by decide) _
    have htr0 : M2.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, hM2_sq⟩).eq_zero
    have htr_eq : M2.trace = (Algebra.trace ℤ (𝓞 F) y : ZMod 2) := by
      rw [Algebra.trace_eq_matrix_trace B y]
      change (∑ j, ((M j j : ℤ) : ZMod 2)) = (M.trace : ZMod 2)
      rw [Matrix.trace, Int.cast_sum]; rfl
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (htr_eq.symm.trans htr0)
  let T : Matrix _ _ (ZMod 2) := (Algebra.traceMatrix ℤ B).map (Int.castRingHom (ZMod 2))
  have hTdet : T.det ≠ 0 := by
    have hdet : T.det = ((Algebra.traceMatrix ℤ B).det : ZMod 2) := by
      simpa [T] using ((Int.castRingHom (ZMod 2)).map_det (Algebra.traceMatrix ℤ B)).symm
    rw [hdet, ← Algebra.discr_def]
    exact fun h ↦ hdiscr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  let c : Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ZMod 2 := fun j ↦ (B.repr a j : ZMod 2)
  have hTc : T.mulVec c = 0 := by
    ext i
    simp only [T, Matrix.mulVec, dotProduct, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, eq_intCast, Pi.zero_apply]
    have hsum : (∑ j, (Algebra.trace ℤ (𝓞 F) (B i * B j) : ZMod 2) * c j) =
        (Algebra.trace ℤ (𝓞 F) (B i * a) : ZMod 2) := by
      have ha_eq : B i * a = ∑ j, B.repr a j • (B i * B j) := by
        conv_lhs => rw [← B.sum_repr a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact mul_smul_comm _ _ _
      rw [ha_eq, map_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, mul_comm]; rfl
    rw [hsum]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (htr i)
  have hc0 : c = 0 := by
    calc c = Matrix.mulVec 1 c := (Matrix.one_mulVec c).symm
      _ = Matrix.mulVec (T⁻¹ * T) c := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hTdet)]
      _ = Matrix.mulVec T⁻¹ (Matrix.mulVec T c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hTc, Matrix.mulVec_zero]
  rw [Ideal.Quotient.eq_zero_iff_mem, twoIdeal, Ideal.mem_span_singleton]
  have hdvd : ∀ j, ∃ k : ℤ, B.repr a j = 2 * k := fun j ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun hc0 j)
  choose k hk using hdvd
  refine ⟨∑ j, k j • B j, ?_⟩
  calc a = ∑ j, B.repr a j • B j := (B.sum_repr a).symm
    _ = ∑ j, (2 : ℤ) • (k j • B j) := Finset.sum_congr rfl fun j _ ↦ by rw [hk j, mul_smul]
    _ = 2 * ∑ j, k j • B j := by
      rw [← Finset.smul_sum, zsmul_eq_mul]; norm_num

/-- Fractional ideal `(2 * r^2 * n * polDegree P e)⁻¹ * P`. -/
def rmThetaTwoBaseDual (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    ((FractionalIdeal.spanSingleton (𝓞 F)⁰
      ((2 * (r * r * n * polDegree P e) : ℕ) : F))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F))
    (mul_ne_zero
      (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
        (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero two_ne_zero
          (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero hr hr) hn) hd)))))
      (Units.ne_zero P))

theorem dual_two_rmThetaBaseIdeal (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0) (hd : polDegree P e ≠ 0) :
    FractionalIdeal.dual ℤ ℚ
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r) =
      (rmThetaTwoBaseDual P hn hr hd : FractionalIdeal (𝓞 F)⁰ F) := by
  have h2ne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero)
      (rmThetaBaseIdeal_ne_zero P hn hr hd)
  have hD0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  change FractionalIdeal.dual ℤ ℚ _ =
    (FractionalIdeal.spanSingleton (𝓞 F)⁰
      ((2 * (r * r * n * polDegree P e) : ℕ) : F))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F)
  rw [FractionalIdeal.dual_eq_mul_inv]
  dsimp [rmThetaBaseIdeal]
  rw [← mul_assoc, ← map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰), mul_inv, mul_inv, inv_inv]
  have hcast : (2 : F) * ((r * r * n * polDegree P e : ℕ) : F) =
      ((2 * (r * r * n * polDegree P e) : ℕ) : F) := by push_cast; ring
  rw [hcast]
  calc FractionalIdeal.dual ℤ ℚ 1 *
        ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (r * r * n * polDegree P e) : ℕ) : F))⁻¹ *
          ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹))
      = (FractionalIdeal.dual ℤ ℚ 1 * (FractionalIdeal.dual ℤ ℚ 1)⁻¹) *
          ((FractionalIdeal.spanSingleton (𝓞 F)⁰
            ((2 * (r * r * n * polDegree P e) : ℕ) : F))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F)) := by
          ring
    _ = _ := by rw [mul_inv_cancel₀ hD0, one_mul]

theorem rmThetaUnipLat_eq_twoBase_of_frobMod2Sq_surjective
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hsurj : Function.Surjective (frobMod2Sq F)) :
    rmThetaUnipLat P e n r =
      (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r :
          FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ) := by
  refine le_antisymm ?_ (rmThetaTwoBase_le_rmThetaUnipLat P he.1 n r)
  intro b hb
  let M_odd : ℕ := r * r * n * polDegree P e
  let d₀ : ℕ := polDegree P e
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hr0 : r ≠ 0 := hr.pos.ne'
  have hd_odd : Odd d₀ := odd_polDegree_of_isOddPolChoice he
  have hM_odd : Odd M_odd := ((hr.mul hr).mul hn).mul hd_odd
  have hMF : (M_odd : F) ≠ 0 := Nat.cast_ne_zero.mpr hM_odd.pos.ne'
  have hb_base := hb.1
  let b₀' : F := (M_odd : F)⁻¹ * b
  have hb₀'_mem : b₀' ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    have hMinv : (M_odd : F)⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_odd : F))⁻¹ := by
      rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]; exact ⟨1, by simp⟩
    have hmul := FractionalIdeal.mul_mem_mul hMinv hb_base
    change (M_odd : F)⁻¹ * b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_odd : F))⁻¹ *
        ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_odd : F)) *
          ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1)) at hmul
    rwa [← mul_assoc, inv_mul_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hMF),
      one_mul] at hmul
  have hba_eq : b = (M_odd : F) * b₀' := by dsimp [b₀']; field_simp [hMF]
  have hhalf_mem : (2 : F)⁻¹ * b₀' ∈ FractionalIdeal.dual ℤ ℚ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.mem_dual (Units.ne_zero P)]
    intro p hp
    obtain ⟨y, hy⟩ := mul_polDegree_mem_spanSingleton_e (e := e) P hp
    obtain ⟨qx, hqx⟩ := hsurj (Ideal.Quotient.mk (twoIdeal F) y)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective qx
    change Ideal.Quotient.mk (twoIdeal F) x ^ 2 = Ideal.Quotient.mk (twoIdeal F) y at hqx
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, twoIdeal, Ideal.mem_span_singleton] at hqx
    obtain ⟨t, ht⟩ := hqx
    have hy_eq : (y : F) = (x : F) ^ 2 + 2 * (t : F) := by
      have hy0 : y = x ^ 2 + 2 * t := by linear_combination ht
      rw [show (y : F) = algebraMap (𝓞 F) F (x ^ 2 + 2 * t) from congrArg _ hy0]
      simp [map_add, map_pow, map_mul, map_ofNat]
    have hdual_p : b₀' * p ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hPP : ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) *
          (P : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ 1 := by
        rw [mul_right_comm, inv_mul_cancel₀ (Units.ne_zero P), one_mul]
      rw [← hPP]; exact FractionalIdeal.mul_mem_mul hb₀'_mem hp
    obtain ⟨kp, hkp⟩ := (FractionalIdeal.mem_dual one_ne_zero).mp hdual_p 1 (by simp)
    have hkp' : Algebra.trace ℚ F (b₀' * p) = (kp : ℚ) := by
      simpa [Algebra.traceForm_apply, mul_comm] using hkp.symm
    have hdual_et : b₀' * ((t : 𝓞 F) • e) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hPP : ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) *
          (P : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ 1 := by
        rw [mul_right_comm, inv_mul_cancel₀ (Units.ne_zero P), one_mul]
      rw [← hPP]; exact FractionalIdeal.mul_mem_mul hb₀'_mem (Submodule.smul_mem _ _ he.1)
    obtain ⟨kt, hkt⟩ := (FractionalIdeal.mem_dual one_ne_zero).mp hdual_et 1 (by simp)
    have hkt' : Algebra.trace ℚ F (b₀' * ((t : F) * e)) = (kt : ℚ) := by
      simpa [Algebra.traceForm_apply, Algebra.smul_def, mul_comm] using hkt.symm
    have hdual_ex2 : b₀' * ((x ^ 2 : 𝓞 F) • e) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hPP : ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) *
          (P : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.dual ℤ ℚ 1 := by
        rw [mul_right_comm, inv_mul_cancel₀ (Units.ne_zero P), one_mul]
      rw [← hPP]; exact FractionalIdeal.mul_mem_mul hb₀'_mem (Submodule.smul_mem _ _ he.1)
    obtain ⟨kx, hkx⟩ := (FractionalIdeal.mem_dual one_ne_zero).mp hdual_ex2 1 (by simp)
    have hkx' : Algebra.trace ℚ F (b₀' * ((x : F) ^ 2 * e)) = (kx : ℚ) := by
      simpa [Algebra.traceForm_apply, Algebra.smul_def, mul_comm] using hkx.symm
    obtain ⟨kb, hkb⟩ := hb.2 x
    have hpar_x : ((M_odd * n : ℕ) : ℤ) * kx = 2 * kb := by
      have heq : b * (n : F) * e * (x : F) ^ 2 =
          ((M_odd * n : ℕ) : ℤ) • (b₀' * ((x : F) ^ 2 * e)) := by
        rw [hba_eq, zsmul_eq_mul]; push_cast; ring
      rw [heq, map_zsmul, zsmul_eq_mul, hkx'] at hkb
      exact_mod_cast hkb
    have hkx_even : Even kx := by
      have hev : Even (((M_odd * n : ℕ) : ℤ) * kx) := ⟨kb, by omega⟩
      exact (Int.even_mul.mp hev).resolve_left
        (Int.not_even_iff_odd.mpr (by exact_mod_cast hM_odd.mul hn))
    obtain ⟨qx_int, hqx_int⟩ := hkx_even
    have hpar_p : (d₀ : ℤ) * kp = 2 * (qx_int + kt) := by
      have heq : (d₀ : ℤ) • (b₀' * p) =
          b₀' * ((x : F) ^ 2 * e) + (2 : ℤ) • (b₀' * ((t : F) * e)) := by
        rw [zsmul_eq_mul, zsmul_eq_mul]
        calc ((d₀ : ℤ) : F) * (b₀' * p) = b₀' * ((d₀ : F) * p) := by push_cast; ring
          _ = b₀' * ((y : F) * e) := by rw [hy]
          _ = b₀' * (((x : F) ^ 2 + 2 * (t : F)) * e) := by rw [hy_eq]
          _ = _ := by push_cast; ring
      have htr_eq := congrArg (Algebra.trace ℚ F) heq
      rw [map_zsmul, map_add, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, hkp', hkx', hkt',
        hqx_int] at htr_eq
      exact_mod_cast (show ((d₀ : ℤ) * kp : ℚ) = (2 * (qx_int + kt) : ℚ) by
        push_cast at htr_eq ⊢; linarith)
    have hkp_even : Even kp := by
      have hev : Even ((d₀ : ℤ) * kp) := ⟨qx_int + kt, by omega⟩
      exact (Int.even_mul.mp hev).resolve_left
        (Int.not_even_iff_odd.mpr (by exact_mod_cast hd_odd))
    obtain ⟨qp, hqp⟩ := hkp_even
    refine ⟨qp, ?_⟩
    rw [Algebra.traceForm_apply]
    have hmul_eq : (2 : F)⁻¹ * b₀' * p = (1 / 2 : ℚ) • (b₀' * p) := by
      rw [Rat.smul_def]; push_cast; ring
    rw [hmul_eq, map_smul, smul_eq_mul, hkp', hqp]
    rw [eq_intCast]; push_cast; ring
  have hdualP : FractionalIdeal.dual ℤ ℚ (P : FractionalIdeal (𝓞 F)⁰ F) =
      (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    rw [FractionalIdeal.dual_eq_mul_inv, mul_comm]
  rw [hdualP] at hhalf_mem
  change b ∈
    FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r
  rw [hba_eq, show (M_odd : F) * b₀' = 2 * ((M_odd : F) * ((2 : F)⁻¹ * b₀')) by
    field_simp]
  have hm2 : (2 : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) :=
    FractionalIdeal.mem_spanSingleton_self _ _
  have hmM : (M_odd : F) * ((2 : F)⁻¹ * b₀') ∈ rmThetaBaseIdeal P e n r :=
    FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hhalf_mem
  exact FractionalIdeal.mul_mem_mul hm2 hmM

theorem rmThetaDualLat_eq_twoBaseDual_of_frobMod2Sq_surjective
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hsurj : Function.Surjective (frobMod2Sq F)) :
    rmThetaDualLat P e n r =
      ((rmThetaTwoBaseDual P hn.pos.ne' hr.pos.ne' (odd_polDegree_of_isOddPolChoice he).pos.ne' :
        FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
  have h2ne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) * rmThetaBaseIdeal P e n r ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero)
      (rmThetaBaseIdeal_ne_zero P hn.pos.ne' hr.pos.ne'
        (odd_polDegree_of_isOddPolChoice he).pos.ne')
  ext ν
  change ν ∈ traceDualLat (rmThetaUnipLat P e n r) ↔
    ν ∈ (rmThetaTwoBaseDual P hn.pos.ne' hr.pos.ne'
      (odd_polDegree_of_isOddPolChoice he).pos.ne' : FractionalIdeal (𝓞 F)⁰ F)
  rw [rmThetaUnipLat_eq_twoBase_of_frobMod2Sq_surjective P he hn hr hsurj,
    mem_traceDualLat_fracIdeal_iff h2ne,
    dual_two_rmThetaBaseIdeal P hn.pos.ne' hr.pos.ne'
      (odd_polDegree_of_isOddPolChoice he).pos.ne']

end FrobMod2

end Lib.HilbertModularForms.Geometry.Engine
