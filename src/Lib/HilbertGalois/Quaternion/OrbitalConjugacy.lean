module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Skolem–Noether conjugacy in totally definite quaternion algebras

Re-exports `OrbitalConjugacyBase` and proves `quat_conj_iff_trd_nrd_eq` for definite `D/F`
(fixing the split unipotent-vs-central counterexample via `hdef : D.IsDefiniteQuat`).
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma nrd_ne_zero_of_definite {D : QuatAlg F} (hdef : D.IsDefiniteQuat)
    {x : D.Carrier} (hx : x ≠ 0) : D.nrd x ≠ 0 := by
  obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
  have ha : realEmb τ D.a < 0 := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
  have hb : realEmb τ D.b < 0 := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
  have hre : realEmb τ (D.nrd x) = (realEmb τ x.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ x.imI) ^ 2 +
      (-realEmb τ D.b) * (realEmb τ x.imJ) ^ 2 + (realEmb τ D.a * realEmb τ D.b) * (realEmb τ x.imK) ^ 2 := by
    simp [QuatAlg.nrd, quatNrd]; ring
  intro h0
  have hτ0 : realEmb τ (D.nrd x) = 0 := by rw [h0, map_zero]
  rw [hre] at hτ0
  have ha' : 0 < -realEmb τ D.a := neg_pos.mpr ha
  have hb' : 0 < -realEmb τ D.b := neg_pos.mpr hb
  have hab' : 0 < realEmb τ D.a * realEmb τ D.b := mul_pos_of_neg_of_neg ha hb
  have h1 : (realEmb τ x.re) ^ 2 = 0 := by
    nlinarith [sq_nonneg (realEmb τ x.re), mul_nonneg ha'.le (sq_nonneg (realEmb τ x.imI)),
      mul_nonneg hb'.le (sq_nonneg (realEmb τ x.imJ)), mul_nonneg hab'.le (sq_nonneg (realEmb τ x.imK))]
  have h2 : (-realEmb τ D.a) * (realEmb τ x.imI) ^ 2 = 0 := by
    nlinarith [sq_nonneg (realEmb τ x.re), mul_nonneg ha'.le (sq_nonneg (realEmb τ x.imI)),
      mul_nonneg hb'.le (sq_nonneg (realEmb τ x.imJ)), mul_nonneg hab'.le (sq_nonneg (realEmb τ x.imK))]
  have h3 : (-realEmb τ D.b) * (realEmb τ x.imJ) ^ 2 = 0 := by
    nlinarith [sq_nonneg (realEmb τ x.re), mul_nonneg ha'.le (sq_nonneg (realEmb τ x.imI)),
      mul_nonneg hb'.le (sq_nonneg (realEmb τ x.imJ)), mul_nonneg hab'.le (sq_nonneg (realEmb τ x.imK))]
  have h4 : (realEmb τ D.a * realEmb τ D.b) * (realEmb τ x.imK) ^ 2 = 0 := by
    nlinarith [sq_nonneg (realEmb τ x.re), mul_nonneg ha'.le (sq_nonneg (realEmb τ x.imI)),
      mul_nonneg hb'.le (sq_nonneg (realEmb τ x.imJ))]
  apply hx
  ext <;> apply (realEmb τ).injective <;> simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
    QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero, map_zero]
  · exact sq_eq_zero_iff.mp h1
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left ha'.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left hb'.ne')
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h4).resolve_left hab'.ne')

/-- Skolem–Noether conjugacy in definite `Dˣ`: two elements of `Dˣ` (with `δ₁ ∉ Fˣ`) are conjugate
iff they have the same reduced trace and reduced norm. -/
theorem quat_conj_iff_trd_nrd_eq (D : QuatAlg F) (hdef : D.IsDefiniteQuat) {δ₁ δ₂ : D.Carrierˣ}
    (hnc : δ₁ ∉ D.centerUnits) :
    (∃ g : D.Carrierˣ, g * δ₁ * g⁻¹ = δ₂) ↔
      D.trd δ₁.val = D.trd δ₂.val ∧ D.nrd δ₁.val = D.nrd δ₂.val := by
  constructor
  · rintro ⟨g, rfl⟩
    have htr_comm (x y : D.Carrier) : D.trd (x * y) = D.trd (y * x) := by
      simp [QuatAlg.trd, quatTrd]; ring
    refine ⟨?_, ?_⟩
    · change D.trd δ₁.val = D.trd (g.val * δ₁.val * g.inv)
      rw [htr_comm (g.val * δ₁.val) g.inv, ← mul_assoc, g.inv_val, one_mul]
    · change D.nrd δ₁.val = D.nrd (g.val * δ₁.val * g.inv)
      rw [map_mul, map_mul, mul_comm (D.nrd g.val * D.nrd δ₁.val), ← mul_assoc, ← map_mul,
        g.inv_val, map_one, one_mul]
  · rintro ⟨htr, hnrd⟩
    let T : F := D.trd δ₁.val
    let N : F := D.nrd δ₁.val
    have hsq (q : D.Carrier) : q * q = D.trd q • q - D.nrd q • (1 : D.Carrier) := by
      ext <;> simp [QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd] <;> ring
    have hinter (y : D.Carrier) :
        δ₂.val * (y * δ₁.val + δ₂.val * y - T • y) = (y * δ₁.val + δ₂.val * y - T • y) * δ₁.val := by
      have h1 : δ₁.val * δ₁.val = T • δ₁.val - N • (1 : D.Carrier) := hsq δ₁.val
      have h2 : δ₂.val * δ₂.val = T • δ₂.val - N • (1 : D.Carrier) := by rw [hsq, ← htr, ← hnrd]
      calc δ₂.val * (y * δ₁.val + δ₂.val * y - T • y)
          = δ₂.val * y * δ₁.val + (δ₂.val * δ₂.val) * y - T • (δ₂.val * y) := by
            simp only [mul_add, mul_sub, mul_assoc, Algebra.mul_smul_comm]
        _ = δ₂.val * y * δ₁.val - N • y := by
            rw [h2, sub_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, one_mul]; abel
        _ = y * (T • δ₁.val - N • (1 : D.Carrier)) + δ₂.val * y * δ₁.val - T • (y * δ₁.val) := by
            simp only [mul_sub, Algebra.mul_smul_comm, mul_one]; abel
        _ = (y * δ₁.val + δ₂.val * y - T • y) * δ₁.val := by
            rw [← h1]; simp only [add_mul, sub_mul, mul_assoc, Algebra.smul_mul_assoc]
    have hex : ∃ y : D.Carrier, y * δ₁.val + δ₂.val * y - T • y ≠ 0 := by
      by_contra! hall
      have h1 : δ₂.val = T • (1 : D.Carrier) - δ₁.val := by
        have := hall 1; simp only [one_mul, mul_one, sub_eq_zero] at this
        exact eq_sub_of_add_eq' this
      have hcomm (y : D.Carrier) : y * δ₁.val = δ₁.val * y := by
        have := hall y; rw [h1, sub_mul, Algebra.smul_mul_assoc, one_mul] at this
        exact sub_eq_zero.mp (by rw [← this]; abel)
      have hi := hcomm ⟨0, 1, 0, 0⟩; have hj := hcomm ⟨0, 0, 1, 0⟩
      have hj0 : δ₁.val.imJ = 0 := by
        have h := congrArg QuaternionAlgebra.imK hi; simp at h
        exact (mul_eq_zero.mp (by linear_combination h : (2 : F) * δ₁.val.imJ = 0)).resolve_left two_ne_zero
      have hk0 : δ₁.val.imK = 0 := by
        have h := congrArg QuaternionAlgebra.imJ hi; simp at h
        have h2a : (2 : F) * D.a ≠ 0 := mul_ne_zero two_ne_zero D.ha
        exact (mul_eq_zero.mp (by linear_combination h : (2 : F) * D.a * δ₁.val.imK = 0)).resolve_left h2a
      have hi0 : δ₁.val.imI = 0 := by
        have h := congrArg QuaternionAlgebra.imK hj; simp at h
        exact (mul_eq_zero.mp (by linear_combination -h : (2 : F) * δ₁.val.imI = 0)).resolve_left two_ne_zero
      have hre0 : δ₁.val.re ≠ 0 := fun h0 ↦ δ₁.ne_zero (QuaternionAlgebra.ext h0 hi0 hj0 hk0)
      exact hnc ⟨Units.mk0 δ₁.val.re hre0, Units.ext (QuaternionAlgebra.ext rfl hi0.symm hj0.symm hk0.symm)⟩
    obtain ⟨y, hy⟩ := hex
    let x : D.Carrier := y * δ₁.val + δ₂.val * y - T • y
    have hnx : D.nrd x ≠ 0 := nrd_ne_zero_of_definite hdef hy
    have hmul_star : x * star x = (D.nrd x) • 1 := by ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring
    have hstar_mul : star x * x = (D.nrd x) • 1 := by ext <;> simp [QuatAlg.nrd, quatNrd] <;> ring
    let g : D.Carrierˣ := ⟨x, (D.nrd x)⁻¹ • star x,
      by rw [Algebra.mul_smul_comm, hmul_star, smul_smul, inv_mul_cancel₀ hnx, one_smul],
      by rw [Algebra.smul_mul_assoc, hstar_mul, smul_smul, inv_mul_cancel₀ hnx, one_smul]⟩
    refine ⟨g, Units.ext ?_⟩
    have hg : g.val * δ₁.val = δ₂.val * g.val := (hinter y).symm
    change g.val * δ₁.val * g.inv = δ₂.val
    rw [hg, mul_assoc, g.val_inv, mul_one]

end Lib.HilbertGalois
