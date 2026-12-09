module

public import Lib.BrumerStark.ClassNumber.ArtinFormalism
public import Lib.BrumerStark.ClassNumber.CharBridge
public import Lib.BrumerStark.ClassNumber.MinusFormula
import Lib.BrumerStark.ClassNumber.PadicDVR
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# Product of Odd `L`-Values Realized in `O` (DK Lemma 5.3 via Lemma 2.1)

If `y_α ∈ O` realizes `L_{∅,T}(H/K, α, 0)` through a `CharBridge` for every odd
`α : Gal(H/K) →* Oˣ`, then `∏_{α odd} #(O / (y_α)) = (#Cl^T(H)_ℓ⁻)^{rank O}` by the analytic minus
class number formula `card_rayClassMinusP_dksData` (Dasgupta–Kakde (2023), Lemmas 2.1 and 5.3).
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

/-- **`∏_{α odd} #(O / (L_{∅,T}(α, 0))) = (#Cl^T(H)_ℓ⁻)^{rank O}`.**

Proof sketch: `B.toComplex` restricts to a bijection `oddCharacters O G c ≃ oddGalChars K H`
(`CharBridge.toComplex_apply_eq_neg_one_iff`). With `b_α` from `hy` and `q ∈ ℚ` from
`exists_rat_prod_odd_smoothedLValueT_empty` (`q ≠ 0`), `B.toC (q.den * ∏ b_α) = B.toC q.num`,
hence `q.den * ∏ y_α = q.num` in `O` (as in `CharBridge.prod_charEval_rat_eq`). In the DVR `O`,
`#O/(xy) = #O/(x) · #O/(y)` for nonzero `x, y` (e.g. `Ideal.absNorm`/`cardQuot_mul`), and
`#O/(n) = ‖n‖_ℓ^{-rank O}` for `n ∈ ℤ \ {0}` (`card_quotient_span_algebraMap_padicInt`,
`card_quotient_span_padicInt_eq_inv_norm`). Conclude with `card_rayClassMinusP_dksData`. -/
theorem prod_card_quotient_bridged_odd
    {ℓ : ℕ} [Fact ℓ.Prime]
    (K H : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra K H] [IsAbelianGalois K H]
    (D : DKSData ℓ K H)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    (B : CharBridge O (H ≃ₐ[K] H))
    [Fintype (oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H))]
    (y : ((H ≃ₐ[K] H) →* Oˣ) → O)
    (hy : ∀ α ∈ oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H), ∃ b : B.baseRing,
      B.toO b = y α ∧ B.toC b = smoothedLValueT K H ∅ D.T (B.toComplex α)) :
    ∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H), Nat.card (O ⧸ Ideal.span {y α.1}) =
      Nat.card (rayClassMinusP K H D.T ℓ) ^ Module.finrank ℤ_[ℓ] O := by
  classical
  have : CharZero O := charZero_of_isDVR_padicInt ℓ O
  let e : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H) ≃ oddGalChars K H :=
    { toFun := fun α ↦ ⟨B.toComplex α.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (B.toComplex_apply_eq_neg_one_iff α.1 (cmConjAut K H)).mpr α.2⟩⟩
      invFun := fun χ ↦ ⟨B.toComplex.symm χ.1,
        (B.toComplex_apply_eq_neg_one_iff (B.toComplex.symm χ.1) (cmConjAut K H)).mp
          (by simpa using (Finset.mem_filter.mp χ.2).2)⟩
      left_inv := fun α ↦ Subtype.ext (B.toComplex.symm_apply_apply α.1)
      right_inv := fun χ ↦ Subtype.ext (B.toComplex.apply_symm_apply χ.1) }
  choose b hbO hbC using fun α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H) ↦ hy α.1 α.2
  obtain ⟨q, hq, hq_abs⟩ := exists_rat_prod_odd_smoothedLValueT_empty K H D.T
    (fun v hv ↦ D.hram v (D.hT_ℓ v hv)) D.hT_cond1
  have hq_ne : q ≠ 0 := by
    have := Nat.card_pos (α := RayClassGroup (smoothingModulusT K H D.T))
    have := Nat.card_pos (α := RayClassGroup (smoothingModulusT K (cmMaximalReal K H) D.T))
    rw [← abs_pos, hq_abs]
    positivity
  have hprodC : (∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H), B.toC (b α)) = (q : ℂ) := by
    calc (∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H), B.toC (b α))
        = ∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H),
            smoothedLValueT K H ∅ D.T (B.toComplex α.1) :=
          Finset.prod_congr rfl fun α _ ↦ hbC α
      _ = ∏ χ : oddGalChars K H, smoothedLValueT K H ∅ D.T χ.1 :=
          Fintype.prod_equiv e _ _ fun _ ↦ rfl
      _ = ∏ χ ∈ oddGalChars K H, smoothedLValueT K H ∅ D.T χ :=
          Finset.prod_coe_sort (oddGalChars K H) _
      _ = (q : ℂ) := hq.symm
  have hbase : (q.den : B.baseRing) * ∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H), b α =
      (q.num : B.baseRing) := by
    apply B.toC_injective
    rw [map_mul, map_natCast, map_prod, map_intCast, hprodC, ← Rat.cast_natCast, ← Rat.cast_mul,
      mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num, Rat.cast_intCast]
  have hO : (q.den : O) * ∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H), y α.1 =
      (q.num : O) := by
    simpa only [map_mul, map_natCast, map_prod, map_intCast, hbO] using congrArg B.toO hbase
  have hspan_prod : ∀ (s : Finset (oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H)))
      (f : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H) → O),
      Ideal.span {∏ α ∈ s, f α} = ∏ α ∈ s, Ideal.span {f α} := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ← Ideal.span_singleton_mul_span_singleton, ih,
        Finset.prod_insert ha]
  have hspan_num : Ideal.span {(q.num : O)} = Ideal.span {((q.num.natAbs : ℕ) : O)} := by
    rcases Int.natAbs_eq q.num with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      rw [Ideal.span_singleton_neg]
  have hcard_eq : Nat.card (O ⧸ Ideal.span {(q.den : O)}) *
      ∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H), Nat.card (O ⧸ Ideal.span {y α.1}) =
      Nat.card (O ⧸ Ideal.span {((q.num.natAbs : ℕ) : O)}) := by
    have hnorm := congrArg (fun x : O ↦ Ideal.absNorm (Ideal.span {x})) hO
    rw [← Ideal.span_singleton_mul_span_singleton, hspan_prod, map_mul, map_prod, hspan_num] at hnorm
    simpa only [Ideal.absNorm_eq_natCard] using hnorm
  have hcard_nat : ∀ m : ℕ, m ≠ 0 →
      (Nat.card (O ⧸ Ideal.span {(m : O)}) : ℝ) =
        (‖(m : ℚ_[ℓ])‖⁻¹) ^ Module.finrank ℤ_[ℓ] O := fun m hm ↦ by
    have hmZ : (m : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have h1 := card_quotient_span_algebraMap_padicInt (ℓ := ℓ) O (m : ℤ_[ℓ])
    rw [map_natCast] at h1
    have h2 := card_quotient_span_padicInt_eq_inv_norm hmZ
    rw [PadicInt.coe_natCast] at h2
    rw [h1, Nat.cast_pow, h2]
  have hnorm_num : ‖((q.num.natAbs : ℕ) : ℚ_[ℓ])‖ = ‖(q.num : ℚ_[ℓ])‖ := by
    rcases Int.natAbs_eq q.num with h | h
    · conv_rhs => rw [h, Int.cast_natCast]
    · conv_rhs => rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
  have hden_ne : (q.den : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul_q : (q.den : ℚ_[ℓ]) * (q : ℚ_[ℓ]) = (q.num : ℚ_[ℓ]) := by
    rw [← Rat.cast_natCast, ← Rat.cast_mul, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num,
      Rat.cast_intCast]
  have hreal : ((∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H),
        Nat.card (O ⧸ Ideal.span {y α.1}) : ℕ) : ℝ) =
      ((Nat.card (rayClassMinusP K H D.T ℓ) ^ Module.finrank ℤ_[ℓ] O : ℕ) : ℝ) := by
    apply mul_left_cancel₀ (pow_ne_zero (Module.finrank ℤ_[ℓ] O) (inv_ne_zero (norm_ne_zero_iff.mpr hden_ne)))
    calc ‖(q.den : ℚ_[ℓ])‖⁻¹ ^ Module.finrank ℤ_[ℓ] O *
          ((∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H),
            Nat.card (O ⧸ Ideal.span {y α.1}) : ℕ) : ℝ)
        = (Nat.card (O ⧸ Ideal.span {(q.den : O)}) : ℝ) *
            (∏ α : oddCharacters O (H ≃ₐ[K] H) (cmConjAut K H),
              (Nat.card (O ⧸ Ideal.span {y α.1}) : ℝ)) := by
          rw [hcard_nat q.den q.den_nz, Nat.cast_prod]
      _ = (Nat.card (O ⧸ Ideal.span {((q.num.natAbs : ℕ) : O)}) : ℝ) := by
          exact_mod_cast hcard_eq
      _ = ‖(q.num : ℚ_[ℓ])‖⁻¹ ^ Module.finrank ℤ_[ℓ] O := by
          rw [hcard_nat q.num.natAbs (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq_ne)),
            hnorm_num]
      _ = (‖(q.den : ℚ_[ℓ])‖ * ‖(q : ℚ_[ℓ])‖)⁻¹ ^ Module.finrank ℤ_[ℓ] O := by
          rw [← norm_mul, hmul_q]
      _ = ‖(q.den : ℚ_[ℓ])‖⁻¹ ^ Module.finrank ℤ_[ℓ] O *
            ((Nat.card (rayClassMinusP K H D.T ℓ) ^ Module.finrank ℤ_[ℓ] O : ℕ) : ℝ) := by
          rw [mul_inv, mul_pow, Nat.cast_pow, card_rayClassMinusP_dksData K H D hq]
  exact Nat.cast_injective hreal

end Lib.BrumerStark.ClassNumber
