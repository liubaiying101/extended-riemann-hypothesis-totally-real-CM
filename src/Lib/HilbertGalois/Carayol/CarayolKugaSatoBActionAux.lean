module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Quaternion ring homomorphisms and integer denominator clearing helpers

Provides:
1. `carayol_exists_pos_nat_mul_isIntegral` & `carayol_exists_pos_zsmul_mem_of_mem_span_rat`:
   integer denominator clearing in number fields and `ℚ`-spans of additive subgroups.
2. `carayolQuatRingHom`: universal ring homomorphism `ℍ[E, a, 0, b] →+* A` from a base ring
   homomorphism `GE : E →+* A` and commuting quaternion generators `mI, mJ, mK : A`.
-/

@[expose] public section

noncomputable section

open NumberField Submodule
open scoped NumberField Quaternion

namespace Lib.HilbertGalois.Carayol

lemma carayol_exists_pos_nat_mul_isIntegral {K : Type} [Field K] [NumberField K] (z : K) :
    ∃ m : ℕ, 0 < m ∧ ∃ a₀ : 𝓞 K, (a₀ : K) = (m : K) * z := by
  obtain ⟨⟨m, hm⟩, hmz⟩ :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) z).exists_multiple_integral_of_isLocalization
      (nonZeroDivisors ℤ) z
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  change IsIntegral ℤ (m • z) at hmz
  rw [zsmul_eq_mul] at hmz
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm0, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h, Int.cast_natCast] at hmz
    exact ⟨⟨(m.natAbs : K) * z, hmz⟩, rfl⟩
  · rw [h, Int.cast_neg, Int.cast_natCast, neg_mul] at hmz
    have hneg := hmz.neg
    rw [neg_neg] at hneg
    exact ⟨⟨(m.natAbs : K) * z, hneg⟩, rfl⟩

lemma carayol_exists_pos_zsmul_mem_of_mem_span_rat {M : Type*} [AddCommGroup M] [Module ℚ M]
    (L : AddSubgroup M) {x : M} (hx : x ∈ Submodule.span ℚ (L : Set M)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℤ) • x ∈ L :=
  Submodule.span_induction (fun y hy ↦ ⟨1, one_pos, by simpa using hy⟩)
    ⟨1, one_pos, by simp⟩
    (fun a b _ _ ⟨m₁, hm₁, ha⟩ ⟨m₂, hm₂, hb⟩ ↦ ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, by
      rw [Nat.cast_mul, smul_add]
      exact L.add_mem (by rw [mul_comm (m₁ : ℤ), mul_smul]; exact L.zsmul_mem ha m₂)
        (by rw [mul_smul]; exact L.zsmul_mem hb m₁)⟩)
    (fun r a _ ⟨m, hm, ha⟩ ↦ ⟨m * r.den, Nat.mul_pos hm r.pos, by
      have hq : (r.den : ℤ) • (r • a) = r.num • a := by
        rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]; simp [Rat.den_mul_eq_num]
      rw [Nat.cast_mul, mul_smul, hq, smul_comm]; exact L.zsmul_mem ha r.num⟩) hx

lemma carayol_exists_pos_zsmul_mem_quatOrder {F : Type} [Field F] [NumberField F]
    {D : QuatAlg F} (𝒪 : D.QuatOrder) (q : D.Carrier) :
    ∃ m : ℕ, 0 < m ∧ (m : ℤ) • q ∈ 𝒪.carrier := by
  refine Submodule.span_induction
    (fun y hy ↦ ⟨1, one_pos, by simpa using hy⟩)
    ⟨1, one_pos, by simp⟩
    (fun a b _ _ ⟨m₁, hm₁, ha⟩ ⟨m₂, hm₂, hb⟩ ↦ ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, by
      rw [Nat.cast_mul, smul_add]
      exact 𝒪.carrier.add_mem (by rw [mul_comm (m₁ : ℤ), mul_smul]; exact 𝒪.carrier.toAddSubgroup.zsmul_mem ha m₂)
        (by rw [mul_smul]; exact 𝒪.carrier.toAddSubgroup.zsmul_mem hb m₁)⟩)
    (fun r a _ ⟨m, hm, ha⟩ ↦ by
      obtain ⟨k, hk, c₀, hc₀⟩ := carayol_exists_pos_nat_mul_isIntegral r
      refine ⟨k * m, Nat.mul_pos hk hm, ?_⟩
      have hEq : ((k * m : ℕ) : ℤ) • (r • a) = algebraMap F D.Carrier (c₀ : F) * ((m : ℤ) • a) := by
        calc ((k * m : ℕ) : ℤ) • (r • a)
            = ((k : D.Carrier) * (m : D.Carrier)) * (algebraMap F D.Carrier r * a) := by
              rw [zsmul_eq_mul, Algebra.smul_def, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
                Int.cast_natCast]
          _ = ((k : D.Carrier) * algebraMap F D.Carrier r) * ((m : D.Carrier) * a) := by
              rw [mul_assoc, ← mul_assoc (m : D.Carrier), Nat.cast_comm m (algebraMap F D.Carrier r),
                mul_assoc, ← mul_assoc (k : D.Carrier)]
          _ = algebraMap F D.Carrier (c₀ : F) * ((m : ℤ) • a) := by
              rw [hc₀, map_mul, map_natCast, zsmul_eq_mul, Int.cast_natCast]
      rw [hEq]; exact 𝒪.carrier.mul_mem (𝒪.int_mem c₀) ha)
    (𝒪.span_eq_top.symm ▸ Submodule.mem_top : q ∈ Submodule.span F (𝒪.carrier : Set D.Carrier))

/-- Universal ring homomorphism `ℍ[E, a, 0, b] →+* A` from a base homomorphism `GE : E →+* A` and
commuting quaternion generators `mI, mJ, mK : A`. -/
def carayolQuatRingHom {E A : Type*} [CommRing E] [Ring A] (a b : E)
    (GE : E →+* A) (mI mJ mK : A)
    (hcI : ∀ r : E, GE r * mI = mI * GE r)
    (hcJ : ∀ r : E, GE r * mJ = mJ * GE r)
    (hcK : ∀ r : E, GE r * mK = mK * GE r)
    (hmI_sq : mI * mI = GE a) (hmJ_sq : mJ * mJ = GE b)
    (hmIJ : mI * mJ = mK) (hmJI : mJ * mI = -mK) :
    QuaternionAlgebra E a 0 b →+* A where
  toFun q := GE q.re + GE q.imI * mI + GE q.imJ * mJ + GE q.imK * mK
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    change GE (x.re + y.re) + GE (x.imI + y.imI) * mI + GE (x.imJ + y.imJ) * mJ +
      GE (x.imK + y.imK) * mK = _
    simp only [map_add, add_mul]; abel
  map_mul' x y := by
    have hmIK : mI * mK = GE a * mJ := by rw [← hmIJ, ← mul_assoc, hmI_sq]
    have hmKI : mK * mI = -(GE a * mJ) := by rw [← hmIJ, mul_assoc, hmJI, mul_neg, hmIK]
    have hmKJ : mK * mJ = GE b * mI := by rw [← hmIJ, mul_assoc, hmJ_sq, hcI]
    have hmJK : mJ * mK = -(GE b * mI) := by
      rw [← hmIJ, ← mul_assoc, hmJI, neg_mul, ← hmIJ, mul_assoc, hmJ_sq, hcI]
    have hmK_sq : mK * mK = -(GE a * GE b) := by
      rw [← hmIJ, ← mul_assoc, mul_assoc mI mJ mI, hmJI, mul_neg, neg_mul, hmIK, mul_assoc, hmJ_sq]
    have h00 (r s : E) : GE r * GE s = GE (r * s) := (map_mul GE r s).symm
    have h0I (r s : E) : (GE r * mI) * GE s = GE (r * s) * mI := by rw [mul_assoc, ← hcI, ← mul_assoc, ← map_mul]
    have h0J (r s : E) : (GE r * mJ) * GE s = GE (r * s) * mJ := by rw [mul_assoc, ← hcJ, ← mul_assoc, ← map_mul]
    have h0K (r s : E) : (GE r * mK) * GE s = GE (r * s) * mK := by rw [mul_assoc, ← hcK, ← mul_assoc, ← map_mul]
    have hI0 (r s : E) : GE r * (GE s * mI) = GE (r * s) * mI := by rw [← mul_assoc, ← map_mul]
    have hJ0 (r s : E) : GE r * (GE s * mJ) = GE (r * s) * mJ := by rw [← mul_assoc, ← map_mul]
    have hK0 (r s : E) : GE r * (GE s * mK) = GE (r * s) * mK := by rw [← mul_assoc, ← map_mul]
    have h1 (r s : E) : (GE r * mI) * (GE s * mI) = GE (a * r * s) := by
      rw [mul_assoc, ← mul_assoc mI, ← hcI, mul_assoc, hmI_sq, ← mul_assoc, ← map_mul, ← map_mul]; congr 1; ring
    have h2 (r s : E) : (GE r * mJ) * (GE s * mJ) = GE (b * r * s) := by
      rw [mul_assoc, ← mul_assoc mJ, ← hcJ, mul_assoc, hmJ_sq, ← mul_assoc, ← map_mul, ← map_mul]; congr 1; ring
    have h3 (r s : E) : (GE r * mK) * (GE s * mK) = -GE (a * b * r * s) := by
      rw [mul_assoc, ← mul_assoc mK, ← hcK, mul_assoc, hmK_sq, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul, ← map_mul]; congr 2; ring
    have hIJ (r s : E) : (GE r * mI) * (GE s * mJ) = GE (r * s) * mK := by
      rw [mul_assoc, ← mul_assoc mI, ← hcI, mul_assoc, hmIJ, ← mul_assoc, ← map_mul]
    have hJI (r s : E) : (GE r * mJ) * (GE s * mI) = -(GE (r * s) * mK) := by
      rw [mul_assoc, ← mul_assoc mJ, ← hcJ, mul_assoc, hmJI, mul_neg, mul_neg, ← mul_assoc, ← map_mul]
    have hIK (r s : E) : (GE r * mI) * (GE s * mK) = GE (a * r * s) * mJ := by
      rw [mul_assoc, ← mul_assoc mI, ← hcI, mul_assoc, hmIK, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2; ring
    have hKI (r s : E) : (GE r * mK) * (GE s * mI) = -(GE (a * r * s) * mJ) := by
      rw [mul_assoc, ← mul_assoc mK, ← hcK, mul_assoc, hmKI, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul]; congr 3; ring
    have hJK (r s : E) : (GE r * mJ) * (GE s * mK) = -(GE (b * r * s) * mI) := by
      rw [mul_assoc, ← mul_assoc mJ, ← hcJ, mul_assoc, hmJK, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc,
        ← map_mul, ← map_mul]; congr 3; ring
    have hKJ (r s : E) : (GE r * mK) * (GE s * mJ) = GE (b * r * s) * mI := by
      rw [mul_assoc, ← mul_assoc mK, ← hcK, mul_assoc, hmKJ, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      congr 2; ring
    simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, zero_mul, add_zero, map_add, map_sub,
      add_mul, mul_add, sub_mul, h00, h0I, h0J, h0K, hI0, hJ0, hK0,
      h1, h2, h3, hIJ, hJI, hIK, hKI, hJK, hKJ]
    abel

end Lib.HilbertGalois.Carayol
