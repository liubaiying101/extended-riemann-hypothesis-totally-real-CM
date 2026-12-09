module

public import Lib.ClassField.Places.ProfiniteGalois
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Trace-dual and covolume of `shiftedPeriod d 𝔟`
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain MeasureTheory Module NumberField Lib.HilbertModularForms
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- The trace-dual of `shiftedPeriod d 𝔟 = 𝔟 (𝔟')⁻¹ 𝔡⁻¹` is `shiftedIdeal d 𝔟 = 𝔟⁻¹ 𝔟'`. -/
theorem dual_shiftedPeriod_eq_aux {d : ℕ} (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    FractionalIdeal.dual ℤ ℚ
        (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) =
      (shiftedIdeal d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) := by
  rw [shiftedPeriod, Units.val_mul, Units.val_inv_eq_inv_val,
    TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul,
    FractionalIdeal.dual_eq_mul_inv, mul_inv, inv_inv, mul_left_comm,
    mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one]

private lemma absNorm_conjIdeal {d : ℕ} (hd : d.Prime) (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    Ideal.absNorm (conjIdeal d 𝔟).1 = Ideal.absNorm 𝔟.1 := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  have hmap : ∀ x : 𝓞 (realQuadField d),
      x ∈ (conjIdeal d 𝔟).1 → realQuadConj d x ∈ 𝔟.1 := fun x hx ↦ by
    have hle : (conjIdeal d 𝔟).1 ≤ 𝔟.1.comap (realQuadConj d) :=
      Ideal.map_le_iff_le_comap.mpr fun z hz ↦ by
        change realQuadConj d (realQuadConj d z) ∈ 𝔟.1
        rwa [realQuadConj_involutive hd]
    exact hle hx
  refine Nat.card_congr
    { toFun := Ideal.Quotient.lift (conjIdeal d 𝔟).1
        ((Ideal.Quotient.mk 𝔟.1).comp (realQuadConj d))
        fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hmap x hx)
      invFun := Ideal.Quotient.lift 𝔟.1
        ((Ideal.Quotient.mk (conjIdeal d 𝔟).1).comp (realQuadConj d))
        fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change Ideal.Quotient.mk (conjIdeal d 𝔟).1 (realQuadConj d (realQuadConj d x)) =
          Ideal.Quotient.mk (conjIdeal d 𝔟).1 x
        rw [realQuadConj_involutive hd]
      right_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change Ideal.Quotient.mk 𝔟.1 (realQuadConj d (realQuadConj d x)) =
          Ideal.Quotient.mk 𝔟.1 x
        rw [realQuadConj_involutive hd] }

/-- The covolume of `shiftedPeriod d 𝔟` equals `(Real.sqrt d)⁻¹` (independent of `𝔟`). -/
theorem abs_det_basisEmb_shiftedPeriod_aux {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰)
    (eι : Fin 2 ≃ Free.ChooseBasisIndex ℤ
      (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)))
    (eW : Fin 2 ≃ InfinitePlace (realQuadField d))
    (heW0 : eW 0 = realQuadPosPlace d) (heW1 : eW 1 = realQuadNegPlace d) :
    |(Matrix.of fun i j : Fin 2 ↦
        realEmb (eW i) (basisOfFractionalIdeal (realQuadField d) (shiftedPeriod d 𝔟) (eι j))).det| =
      (Real.sqrt d)⁻¹ := by
  have : Fact d.Prime := ⟨hd⟩
  let K := realQuadField d
  let I := shiftedPeriod d 𝔟
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd.pos)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hnorm_sqrt : Algebra.norm ℚ (realQuadSqrtMem d) = -(d : ℚ) := by
    have h1 := (realQuadNorm_trace_sqrtInt hd hd8).1
    rw [realQuadNorm] at h1
    change Algebra.norm ℚ ((realQuadSqrtInt d : 𝓞 K) : K) = -(d : ℚ)
    rw [← Algebra.coe_norm_int]
    exact_mod_cast h1
  have habs_I : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) = (d : ℚ)⁻¹ := by
    have hI_eq : (I : FractionalIdeal (𝓞 K)⁰ K) =
        (FractionalIdeal.mk0 K 𝔟 : FractionalIdeal (𝓞 K)⁰ K) *
          (FractionalIdeal.mk0 K (conjIdeal d 𝔟) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
          FractionalIdeal.dual ℤ ℚ 1 := by
      rw [show I = shiftedPeriod d 𝔟 from rfl, shiftedPeriod, shiftedIdeal, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv,
        TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, Units.val_one, inv_one, one_mul]
    have habs_inv : FractionalIdeal.absNorm
        ((FractionalIdeal.mk0 K (conjIdeal d 𝔟) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) =
        (Ideal.absNorm 𝔟.1 : ℚ)⁻¹ := by
      have hmul : FractionalIdeal.absNorm
          ((FractionalIdeal.mk0 K (conjIdeal d 𝔟) : FractionalIdeal (𝓞 K)⁰ K)⁻¹) *
          FractionalIdeal.absNorm
          (FractionalIdeal.mk0 K (conjIdeal d 𝔟) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ (Units.ne_zero _), FractionalIdeal.absNorm_one]
      rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, absNorm_conjIdeal hd 𝔟] at hmul
      exact eq_inv_of_mul_eq_one_left hmul
    have habs_dual : FractionalIdeal.absNorm
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) = (d : ℚ)⁻¹ := by
      have hne : realQuadSqrtMem d ≠ 0 := fun h0 ↦ by
        rw [h0, Algebra.norm_zero] at hnorm_sqrt
        exact hd.ne_zero (by exact_mod_cast neg_eq_zero.mp hnorm_sqrt.symm)
      have hnorm_inv : Algebra.norm ℚ (realQuadSqrtMem d)⁻¹ = -(d : ℚ)⁻¹ := by
        have hmul : Algebra.norm ℚ (realQuadSqrtMem d)⁻¹ * Algebra.norm ℚ (realQuadSqrtMem d) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hne, map_one]
        rw [hnorm_sqrt] at hmul
        apply mul_right_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne_zero))
        rw [hmul]
        field_simp [Nat.cast_ne_zero.mpr hd.ne_zero]
      rw [realQuad_dual_one_eq hd hd8, FractionalIdeal.absNorm_span_singleton, hnorm_inv,
        abs_neg, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hd.pos))]
    rw [hI_eq, map_mul, map_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm,
      habs_inv, habs_dual, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)),
      one_mul]
  have hcard₀ : Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank,
      finrank_realQuadField_of_prime hd]
  let e₀ : Fin 2 ≃ Free.ChooseBasisIndex ℤ (𝓞 K) := (Fintype.equivFinOfCardEq hcard₀).symm
  let bInt : Basis (Fin 2) ℚ K := (integralBasis K).reindex e₀.symm
  let bI : Basis (Fin 2) ℚ K := (basisOfFractionalIdeal K I).reindex eι.symm
  let M : Basis (Fin 2) ℚ K → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦
    Matrix.of fun i j ↦ realEmb (eW i) (b j)
  have hM_mul : ∀ b₁ b₂ : Basis (Fin 2) ℚ K,
      M b₂ = M b₁ * (b₁.toMatrix b₂).map (Rat.cast : ℚ → ℝ) := fun b₁ b₂ ↦ by
    ext i j
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Basis.toMatrix_apply]
    conv_lhs => rw [← b₁.sum_repr (b₂ j), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Algebra.smul_def, eq_ratCast, mul_comm]
  have hdet_I : |bInt.det bI| = (d : ℚ)⁻¹ := by
    have he := NumberField.det_basisOfFractionalIdeal_eq_absNorm K I (e₀.symm.trans eι)
    rw [habs_I] at he
    have hdet_eq : bInt.det bI =
        (integralBasis K).det ((basisOfFractionalIdeal K I).reindex (e₀.symm.trans eι).symm) := by
      simp only [bInt, bI, Basis.det_apply]
      have hmat : bInt.toMatrix bI =
          (Matrix.reindex e₀.symm e₀.symm
            ((integralBasis K).toMatrix ((basisOfFractionalIdeal K I).reindex (e₀.symm.trans eι).symm))) := by
        ext i j; simp [bInt, bI, Basis.toMatrix_apply]
      rw [hmat, Matrix.det_reindex_self]
    rwa [hdet_eq]
  let b₁ : Fin 2 → K := ![1, (realQuadOmega d hd8 : K)]
  have hbInt_span : ∀ j : Fin 2, ∃ c : Fin 2 → ℤ, bInt j = ∑ k : Fin 2, (c k : K) * b₁ k := fun j ↦ by
    let x : 𝓞 K := RingOfIntegers.basis K (e₀ j)
    have hx : (x : K) = bInt j := by simp [x, bInt, integralBasis_apply]
    obtain ⟨⟨u, B⟩, hxu, -⟩ := exists_unique_int_omega hd hd8 x
    refine ⟨![u, B], ?_⟩
    rw [← hx, hxu, Fin.sum_univ_two]
    push_cast
    simp only [b₁, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    rfl
  have hb₁_span : ∀ k : Fin 2, ∃ c : Fin 2 → ℤ, b₁ k = ∑ j : Fin 2, (c j : K) * bInt j := fun k ↦ by
    let x : 𝓞 K := if k = 0 then 1 else realQuadOmega d hd8
    have hx : (x : K) = b₁ k := by fin_cases k <;> simp [x, b₁]; rfl
    let repr := (RingOfIntegers.basis K).repr x
    refine ⟨fun j ↦ repr (e₀ j), ?_⟩
    rw [← hx]
    have hsum : ∑ i, algebraMap (𝓞 K) K (repr i • RingOfIntegers.basis K i) = (x : K) := by
      rw [← map_sum, (RingOfIntegers.basis K).sum_repr x]
    rw [← e₀.sum_comp] at hsum
    conv_lhs => rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [repr, bInt, integralBasis_apply, Algebra.smul_def]
  choose P hP using hbInt_span
  choose Q hQ using hb₁_span
  let Pm : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun k j ↦ P j k
  let Qm : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun j k ↦ Q k j
  have hQP : Qm * Pm = 1 := by
    ext j' j
    have hrep : bInt j = ∑ i : Fin 2, (((Qm * Pm) i j : ℤ) : ℚ) • bInt i := by
      calc bInt j = ∑ k, (Pm k j : K) * b₁ k := hP j
        _ = ∑ k, (Pm k j : K) * ∑ i, (Qm i k : K) * bInt i :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hQ k]; rfl
        _ = ∑ i, (((Qm * Pm) i j : ℤ) : ℚ) • bInt i := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mul_apply, Qm, Pm, Matrix.of_apply, Int.cast_sum, Int.cast_mul,
            Algebra.smul_def, eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hcoeff := congrArg (fun x : K ↦ Finsupp.lapply (R := ℚ) j' (bInt.repr x)) hrep
    simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul, bInt.repr_self_apply,
      mul_ite, mul_one, mul_zero] at hcoeff
    exact Int.cast_injective (α := ℚ) (by simpa [Matrix.one_apply, eq_comm] using hcoeff.symm)
  have hP_det : |(Pm.map (Int.cast : ℤ → ℝ)).det| = 1 := by
    have h1 : Qm.det * Pm.det = 1 := by simpa [Matrix.det_mul] using congrArg Matrix.det hQP
    rw [show Pm.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix Pm from rfl, ← RingHom.map_det]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨_, hp⟩ | ⟨_, hp⟩ <;> simp [hp]
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i k ↦ realEmb (eW i) (b₁ k)
  have hM_eq : M bInt = M₁ * Pm.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [M, M₁, Matrix.mul_apply, Matrix.of_apply, Pm, Matrix.map_apply, hP j,
      map_sum, map_mul, map_intCast]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  obtain ⟨hp_s, hn_s⟩ := realEmb_pos_neg_sqrt hd
  have hM₁_det : M₁.det = -Real.sqrt d := by
    have hw1 : realEmb (realQuadPosPlace d) (realQuadOmega d hd8 : K) = (1 + Real.sqrt d) / 2 := by
      change realEmb (realQuadPosPlace d) ((1 + realQuadSqrtMem d) / 2) = _
      simp [map_div₀, map_add, map_one, map_ofNat, hp_s]
    have hw2 : realEmb (realQuadNegPlace d) (realQuadOmega d hd8 : K) = (1 - Real.sqrt d) / 2 := by
      change realEmb (realQuadNegPlace d) ((1 + realQuadSqrtMem d) / 2) = _
      simp [map_div₀, map_add, map_one, map_ofNat, hn_s]; ring
    rw [Matrix.det_fin_two]
    simp only [M₁, Matrix.of_apply, heW0, heW1, b₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, hw1, hw2]
    ring
  have hMbInt_det : |(M bInt).det| = Real.sqrt d := by
    rw [hM_eq, Matrix.det_mul, abs_mul, hP_det, mul_one, hM₁_det, abs_neg, abs_of_pos hsqrt_pos]
  have hmat_det : |((bInt.toMatrix bI).map (Rat.cast : ℚ → ℝ)).det| = (d : ℝ)⁻¹ := by
    rw [show (bInt.toMatrix bI).map (Rat.cast : ℚ → ℝ) =
        (Rat.castHom ℝ).mapMatrix (bInt.toMatrix bI) from rfl,
      ← RingHom.map_det, ← Basis.det_apply]
    change |((bInt.det bI : ℚ) : ℝ)| = (d : ℝ)⁻¹
    rw [← Rat.cast_abs, hdet_I, Rat.cast_inv, Rat.cast_natCast]
  have hfinal : |(M bI).det| = (Real.sqrt d)⁻¹ := by
    rw [hM_mul bInt bI, Matrix.det_mul, abs_mul, hMbInt_det, hmat_det]
    have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
    field_simp [hsqrt_pos.ne', hd_pos.ne']
    linarith
  simpa [M, bI] using hfinal


end Lib.HilbertGalois.Rational
