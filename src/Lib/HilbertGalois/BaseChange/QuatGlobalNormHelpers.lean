module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.BaseChange.BaseChangeQuatDefs
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Algebraic helpers for the global norm correspondence on definite quaternion algebras

* `twistedNorm_conj`, `twistedNorm_map`: formal identities for a twisted norm
  `N (n + 1) x = x * θ (N n x)` on a group (used for `globalTwistedNorm` and `locTwistedNorm`).
* `quatImSq x`: the scalar `(x - x.re)²`; `quatNrd x = x.re² - quatImSq x`.
* Commutants of non-central elements, invariance of `re` and `quatImSq` under conjugation.
* Totally definite algebras: sign of parameters, anisotropy, units, and explicit Skolem–Noether
  conjugacy `exists_conj_of_re_eq_of_quatImSq_eq`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section TwistedNorm

variable {G : Type*} [Group G]

/-- Twisted conjugation: if `N 0 x = 1` and `N (n + 1) x = x * θ (N n x)`, then
`N n (h⁻¹ * x * θ h) = h⁻¹ * N n x * θⁿ h`. -/
theorem twistedNorm_conj (θ : G →* G) (N : ℕ → G → G) (h0 : ∀ x, N 0 x = 1)
    (hs : ∀ n x, N (n + 1) x = x * θ (N n x)) (n : ℕ) (h x : G) :
    N n (h⁻¹ * x * θ h) = h⁻¹ * N n x * (θ^[n]) h := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hs, ih, hs, map_mul, map_mul, map_inv, Function.iterate_succ_apply']
    group

/-- Action of the twist on a twisted norm: `θ (N n x) = x⁻¹ * N n x * θⁿ x`. -/
theorem twistedNorm_map (θ : G →* G) (N : ℕ → G → G) (h0 : ∀ x, N 0 x = 1)
    (hs : ∀ n x, N (n + 1) x = x * θ (N n x)) (n : ℕ) (x : G) :
    θ (N n x) = x⁻¹ * N n x * (θ^[n]) x := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    conv_lhs => rw [hs, map_mul, ih]
    rw [hs, map_mul, map_mul, map_inv, Function.iterate_succ_apply']
    group

end TwistedNorm

section QuatAlgebra

variable {R : Type*} [CommRing R] {a b : R}

/-- The scalar square of the imaginary part: `(x - x.re)² = quatImSq x` in `ℍ[R, a, b]`. -/
def quatImSq (x : ℍ[R, a, b]) : R := a * x.imI ^ 2 + b * x.imJ ^ 2 - a * b * x.imK ^ 2

/-- The reduced norm is `x.re² - quatImSq x`. -/
theorem quatNrd_eq_re_sq_sub_quatImSq (x : ℍ[R, a, b]) : quatNrd x = x.re ^ 2 - quatImSq x := by
  rcases x with ⟨_, _, _, _⟩
  simp [quatNrd, quatImSq]
  ring

/-- `quatImSq` commutes with coefficientwise base change. -/
theorem quatImSq_quatMap {S : Type*} [CommRing S] (f : R →+* S) (x : ℍ[R, a, b]) :
    quatImSq (quatMap f x) = f (quatImSq x) := by
  simp [quatImSq, quatMap]

/-- Conjugation by a unit preserves the real part (half the reduced trace) and `quatImSq`. -/
theorem re_quatImSq_conj (u : (ℍ[R, a, b])ˣ) (x : ℍ[R, a, b]) :
    ((u⁻¹ : (ℍ[R, a, b])ˣ).val * x * u.val).re = x.re ∧
      quatImSq ((u⁻¹ : (ℍ[R, a, b])ˣ).val * x * u.val) = quatImSq x := by
  have hmul_re : ∀ y z : ℍ[R, a, b], (y * z).re = (z * y).re := fun y z ↦ by
    rcases y with ⟨_, _, _, _⟩; rcases z with ⟨_, _, _, _⟩; simp; ring
  have hre : ((u⁻¹ : (ℍ[R, a, b])ˣ).val * x * u.val).re = x.re := by
    rw [hmul_re, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  refine ⟨hre, ?_⟩
  have hnrd : quatNrd ((u⁻¹ : (ℍ[R, a, b])ˣ).val * x * u.val) = quatNrd x := by
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, map_one, one_mul]
  have h1 := quatNrd_eq_re_sq_sub_quatImSq ((u⁻¹ : (ℍ[R, a, b])ˣ).val * x * u.val)
  have h2 := quatNrd_eq_re_sq_sub_quatImSq x
  rw [hre, hnrd] at h1
  exact sub_right_inj.mp (h1.symm.trans h2)

variable {K : Type*} [Field K] {c e : K}

/-- Commutant of a non-central element: if `x` commutes with `g` and `quatImSq g ≠ 0`, the
imaginary part of `x` is a scalar multiple of that of `g`. -/
theorem exists_im_eq_mul_of_commute (h2 : (2 : K) ≠ 0) (hc : c ≠ 0) (he : e ≠ 0)
    (g x : ℍ[K, c, e]) (hg : quatImSq g ≠ 0) (hx : x * g = g * x) :
    ∃ β : K, x.imI = β * g.imI ∧ x.imJ = β * g.imJ ∧ x.imK = β * g.imK := by
  have hi := congrArg QuaternionAlgebra.imI hx
  have hj := congrArg QuaternionAlgebra.imJ hx
  have hk := congrArg QuaternionAlgebra.imK hx
  simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
    QuaternionAlgebra.imK_mul] at hi hj hk
  have hJK : x.imJ * g.imK = x.imK * g.imJ := by
    apply mul_left_cancel₀ (mul_ne_zero h2 he)
    linear_combination -hi
  have hIK : x.imI * g.imK = x.imK * g.imI := by
    apply mul_left_cancel₀ (mul_ne_zero h2 hc)
    linear_combination hj
  have hIJ : x.imI * g.imJ = x.imJ * g.imI := by
    apply mul_left_cancel₀ h2
    linear_combination hk
  by_cases hgI : g.imI ≠ 0
  · refine ⟨x.imI / g.imI, ?_, ?_, ?_⟩ <;> field_simp [hgI]
    · exact hIJ.symm
    · exact hIK.symm
  · by_cases hgJ : g.imJ ≠ 0
    · refine ⟨x.imJ / g.imJ, ?_, ?_, ?_⟩ <;> field_simp [hgJ]
      · exact hIJ
      · exact hJK.symm
    · have hgK : g.imK ≠ 0 := by
        intro h
        apply hg
        simp [quatImSq, not_not.mp hgI, not_not.mp hgJ, h]
      refine ⟨x.imK / g.imK, ?_, ?_, ?_⟩ <;> field_simp [hgK]
      · exact hIK
      · exact hJK

end QuatAlgebra

section Definite

private def quatRealSplitPosA (a b : ℝ) (ha : 0 < a) (hb : b ≠ 0) :
    ℍ[ℝ, a, b] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  let s : ℝ := Real.sqrt a
  have hs2 : s ^ 2 = a := Real.sq_sqrt ha.le
  have hs : s ≠ 0 := fun h ↦ ha.ne' (by rw [← hs2, h, zero_pow two_ne_zero])
  { toFun x := !![x.re + s * x.imI, b * (x.imJ + s * x.imK); x.imJ - s * x.imK, x.re - s * x.imI]
    invFun M := ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * s),
                 (M 0 1 / b + M 1 0) / 2, (M 0 1 / b - M 1 0) / (2 * s)⟩
    left_inv x := by rcases x with ⟨_, _, _, _⟩; ext <;> dsimp <;> field_simp [hs, hb] <;> ring
    right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [hs, hb] <;> ring
    map_mul' x y := by
      rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two]; rw [← hs2]; ring)
    map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    commutes' _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal] }

private def quatRealSwap (a b : ℝ) : ℍ[ℝ, a, b] ≃ₐ[ℝ] ℍ[ℝ, b, a] where
  toFun x := ⟨x.re, x.imJ, x.imI, -x.imK⟩
  invFun y := ⟨y.re, y.imJ, y.imI, -y.imK⟩
  left_inv x := by rcases x with ⟨_, _, _, _⟩; ext <;> simp
  right_inv y := by rcases y with ⟨_, _, _, _⟩; ext <;> simp
  map_mul' x y := by rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; ext <;> simp <;> ring
  map_add' _ _ := by ext <;> simp [add_comm]
  commutes' _ := by ext <;> simp

variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- Under every real embedding, both parameters of a totally definite quaternion algebra are
negative (otherwise an explicit real splitting exists). -/
theorem map_a_b_neg_of_isDefiniteQuat (D : QuatAlg K) (hD : D.IsDefiniteQuat) (ψ : K →+* ℝ) :
    ψ D.a < 0 ∧ ψ D.b < 0 := by
  let _ := ‹NumberField K›
  let φ : K →+* ℂ := Complex.ofRealHom.comp ψ
  let τ : InfinitePlace K := InfinitePlace.mk φ
  have hreal : Lib.HilbertModularForms.realEmb τ = ψ := by
    ext x
    apply Complex.ofReal_injective
    rw [Lib.HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply,
      InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)]
    rfl
  have hram : ¬ D.IsSplitAtInfPlace τ := hD τ
  have ha0 : Lib.HilbertModularForms.realEmb τ D.a ≠ 0 :=
    (map_ne_zero_iff _ (Lib.HilbertModularForms.realEmb τ).injective).mpr D.ha
  have hb0 : Lib.HilbertModularForms.realEmb τ D.b ≠ 0 :=
    (map_ne_zero_iff _ (Lib.HilbertModularForms.realEmb τ).injective).mpr D.hb
  rw [← hreal]
  refine ⟨lt_of_not_ge fun ha ↦ hram ⟨quatRealSplitPosA _ _ (lt_of_le_of_ne ha ha0.symm) hb0⟩,
    lt_of_not_ge fun hb ↦ hram ⟨(quatRealSwap _ _).trans
      (quatRealSplitPosA _ _ (lt_of_le_of_ne hb hb0.symm) ha0)⟩⟩

/-- In a totally definite algebra, a nonzero `quatImSq x` is totally negative. -/
theorem map_quatImSq_neg (D : QuatAlg K) (hD : D.IsDefiniteQuat) (ψ : K →+* ℝ) (x : D.Carrier)
    (hx : quatImSq x ≠ 0) : ψ (quatImSq x) < 0 := by
  obtain ⟨ha, hb⟩ := map_a_b_neg_of_isDefiniteQuat D hD ψ
  have hne : ψ (quatImSq x) ≠ 0 := (map_ne_zero_iff _ ψ.injective).mpr hx
  have hle : ψ (quatImSq x) ≤ 0 := by
    simp only [quatImSq, map_sub, map_add, map_mul, map_pow]
    have h1 : ψ D.a * ψ x.imI ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
    have h2 : ψ D.b * ψ x.imJ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg _)
    have h3 : 0 ≤ ψ D.a * ψ D.b * ψ x.imK ^ 2 :=
      mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha.le hb.le) (sq_nonneg _)
    linarith
  exact lt_of_le_of_ne hle hne

/-- In a totally definite algebra, `quatImSq x = 0` forces `x` to be central. -/
theorem im_eq_zero_of_quatImSq_eq_zero (D : QuatAlg K) (hD : D.IsDefiniteQuat) (x : D.Carrier)
    (hx : quatImSq x = 0) : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
  have hcard : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
    simpa [NumberField.IsTotallyReal.mult_eq] using (NumberField.InfinitePlace.sum_mult_eq (K := K))
  obtain ⟨τ⟩ := Fintype.card_pos_iff.mp (hcard ▸ Module.finrank_pos (R := ℚ) (M := K))
  let ψ := Lib.HilbertModularForms.realEmb τ
  obtain ⟨ha, hb⟩ := map_a_b_neg_of_isDefiniteQuat D hD ψ
  have h0 : ψ (quatImSq x) = 0 := by rw [hx, map_zero]
  simp only [quatImSq, map_sub, map_add, map_mul, map_pow] at h0
  have h1 : 0 ≤ (-ψ D.a) * ψ x.imI ^ 2 := mul_nonneg (neg_pos.mpr ha).le (sq_nonneg _)
  have h2 : 0 ≤ (-ψ D.b) * ψ x.imJ ^ 2 := mul_nonneg (neg_pos.mpr hb).le (sq_nonneg _)
  have h3 : 0 ≤ (-ψ D.a) * (-ψ D.b) * ψ x.imK ^ 2 :=
    mul_nonneg (mul_nonneg (neg_pos.mpr ha).le (neg_pos.mpr hb).le) (sq_nonneg _)
  have hI : ψ x.imI = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (neg_pos.mpr ha).ne')
  have hJ : ψ x.imJ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left (neg_pos.mpr hb).ne')
  have hK : ψ x.imK = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left
      (mul_pos (neg_pos.mpr ha) (neg_pos.mpr hb)).ne')
  exact ⟨ψ.injective (by simpa using hI), ψ.injective (by simpa using hJ),
    ψ.injective (by simpa using hK)⟩

/-- A totally definite quaternion algebra is a division algebra. -/
theorem quatGlobalNorm_isUnit_of_ne_zero (D : QuatAlg K) (hD : D.IsDefiniteQuat)
    (x : D.Carrier) (hx : x ≠ 0) : IsUnit x := by
  have hn : quatNrd x ≠ 0 := by
    by_cases hsq : quatImSq x = 0
    · obtain ⟨hI, hJ, hK⟩ := im_eq_zero_of_quatImSq_eq_zero D hD x hsq
      have hre : x.re ≠ 0 := fun hr ↦ hx (by ext <;> simp [hr, hI, hJ, hK])
      rw [quatNrd_eq_re_sq_sub_quatImSq, hsq, sub_zero]
      exact pow_ne_zero 2 hre
    · have hcard : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
        simpa [NumberField.IsTotallyReal.mult_eq] using
          (NumberField.InfinitePlace.sum_mult_eq (K := K))
      obtain ⟨τ⟩ := Fintype.card_pos_iff.mp (hcard ▸ Module.finrank_pos (R := ℚ) (M := K))
      have hneg := map_quatImSq_neg D hD (Lib.HilbertModularForms.realEmb τ) x hsq
      intro hn0
      have hmap : Lib.HilbertModularForms.realEmb τ (quatNrd x) = 0 := by rw [hn0, map_zero]
      rw [quatNrd_eq_re_sq_sub_quatImSq, map_sub, map_pow] at hmap
      have hsq0 : 0 ≤ Lib.HilbertModularForms.realEmb τ x.re ^ 2 := sq_nonneg _
      linarith
  have hxy : x * ((quatNrd x)⁻¹ • star x) = 1 := by
    have hmul : x * star x = ((quatNrd x : K) : D.Carrier) := QuaternionAlgebra.mul_star_eq_coe x
    rw [mul_smul_comm, hmul]
    ext <;> simp [hn]
  have hyx : ((quatNrd x)⁻¹ • star x) * x = 1 := by
    have hstar : star x * x = ((quatNrd x : K) : D.Carrier) := by
      rcases x with ⟨_, _, _, _⟩
      ext <;> simp [quatNrd] <;> ring
    rw [smul_mul_assoc, hstar]
    ext <;> simp [hn]
  exact ⟨⟨x, (quatNrd x)⁻¹ • star x, hxy, hyx⟩, rfl⟩

/-- **Skolem–Noether for a definite quaternion algebra**: two non-central units with the same real
part and the same `quatImSq` (i.e. the same reduced characteristic polynomial) are conjugate. -/
theorem exists_conj_of_re_eq_of_quatImSq_eq (D : QuatAlg K) (hD : D.IsDefiniteQuat)
    (x y : D.Carrierˣ) (hre : x.val.re = y.val.re) (hsq : quatImSq x.val = quatImSq y.val)
    (hx : quatImSq x.val ≠ 0) : ∃ h : D.Carrierˣ, h⁻¹ * x * h = y := by
  let u : D.Carrier := ⟨0, x.val.imI, x.val.imJ, x.val.imK⟩
  let v : D.Carrier := ⟨0, y.val.imI, y.val.imJ, y.val.imK⟩
  have hu_sq : u * u = ((quatImSq x.val : K) : D.Carrier) := by
    refine QuaternionAlgebra.ext ?_ (by simp [u]; ring) (by simp [u]; ring) (by simp [u]; ring)
    simp [u]; simp [quatImSq]; ring
  have hv_sq : v * v = ((quatImSq x.val : K) : D.Carrier) := by
    rw [hsq]
    refine QuaternionAlgebra.ext ?_ (by simp [v]; ring) (by simp [v]; ring) (by simp [v]; ring)
    simp [v]; simp [quatImSq]; ring
  have hconj_of : ∀ h₀ : D.Carrier, h₀ ≠ 0 → u * h₀ = h₀ * v →
      ∃ h : D.Carrierˣ, h⁻¹ * x * h = y := fun h₀ hh0 huh ↦ by
    obtain ⟨h, rfl⟩ := quatGlobalNorm_isUnit_of_ne_zero D hD h₀ hh0
    refine ⟨h, Units.ext ?_⟩
    have hx_dec : x.val = (x.val.re : D.Carrier) + u := by ext <;> simp [u]
    have hy_dec : y.val = (x.val.re : D.Carrier) + v := by ext <;> simp [v, hre]
    have hmul : x.val * h.val = h.val * y.val := by
      rw [hx_dec, hy_dec, add_mul, mul_add, huh, QuaternionAlgebra.coe_commutes]
    calc (h⁻¹ * x * h).val = (h⁻¹).val * x.val * h.val := by simp
      _ = (h⁻¹).val * (x.val * h.val) := mul_assoc _ _ _
      _ = (h⁻¹).val * (h.val * y.val) := by rw [hmul]
      _ = ((h⁻¹).val * h.val) * y.val := (mul_assoc _ _ _).symm
      _ = y.val := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  by_cases huv : u + v ≠ 0
  · refine hconj_of (u + v) huv ?_
    calc u * (u + v) = u * u + u * v := mul_add _ _ _
      _ = ((quatImSq x.val : K) : D.Carrier) + u * v := by rw [hu_sq]
      _ = u * v + ((quatImSq x.val : K) : D.Carrier) := add_comm _ _
      _ = u * v + v * v := by rw [hv_sq]
      _ = (u + v) * v := (add_mul _ _ _).symm
  · have hv_eq : v = -u := eq_neg_of_add_eq_zero_right (not_not.mp huv)
    have hex_w : ∃ w : D.Carrier, u * w - w * u ≠ 0 := by
      by_cases hI : u * quatUnitI - quatUnitI * u ≠ 0
      · exact ⟨quatUnitI, hI⟩
      · by_cases hJ : u * quatUnitJ - quatUnitJ * u ≠ 0
        · exact ⟨quatUnitJ, hJ⟩
        · exfalso
          have h1 := sub_eq_zero.mp (not_not.mp hI)
          have h2 := sub_eq_zero.mp (not_not.mp hJ)
          have h1k := congrArg QuaternionAlgebra.imK h1
          have h2k := congrArg QuaternionAlgebra.imK h2
          have h2i := congrArg QuaternionAlgebra.imI h2
          simp [u, quatUnitI, quatUnitJ] at h1k h2k h2i
          have h2ne : (2 : K) ≠ 0 := two_ne_zero
          have hj0 : x.val.imJ = 0 := by
            apply mul_left_cancel₀ h2ne; linear_combination -h1k
          have hi0 : x.val.imI = 0 := by
            apply mul_left_cancel₀ h2ne; linear_combination h2k
          have hk0 : x.val.imK = 0 := by
            apply mul_left_cancel₀ (mul_ne_zero h2ne D.hb); linear_combination h2i
          exact hx (by simp [quatImSq, hi0, hj0, hk0])
    obtain ⟨w, hw⟩ := hex_w
    refine hconj_of (u * w - w * u) hw ?_
    rw [hv_eq, mul_neg]
    calc u * (u * w - w * u) = (u * u) * w - u * w * u := by
          rw [mul_sub, mul_assoc, mul_assoc]
      _ = ((quatImSq x.val : K) : D.Carrier) * w - u * w * u := by rw [hu_sq]
      _ = w * ((quatImSq x.val : K) : D.Carrier) - u * w * u := by
          rw [QuaternionAlgebra.coe_commutes]
      _ = w * (u * u) - u * w * u := by rw [hu_sq]
      _ = -((u * w - w * u) * u) := by rw [sub_mul, mul_assoc, mul_assoc]; abel

end Definite

end Lib.HilbertGalois.BaseChange
