module

public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
public import Lib.HilbertGalois.Quaternion.QuatEmbeddings
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceNormAux
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Twisted Hilbert 90 for quadratic base change (`twistedConj_of_norm_eq`)

For totally real `F ⊆ New.Ω`, `F₀ = quadExtField F d` totally real of degree `2` with Galois
involution `σ`, and totally imaginary elliptic `δ ∈ GL₂(F)`:

* `det_ne_zero_of_commute_of_not_isSquare_disc`: a nonzero `2 × 2` matrix commuting with a matrix
  whose discriminant is not a square is invertible (the commutant is a field).
* `quadExtSqrtMem_ne_zero`: `√d ≠ 0` in `F₀` when `[F₀ : F] = 2`.
* `twistedConj_of_norm_eq`: if `N_σ(γ₁) = δ = N_σ(γ₂)` then `γ₁`, `γ₂` are `σ`-twisted conjugate:
  `∃ t ∈ GL₂(F₀), t γ₁ σ(t)⁻¹ = γ₂`.

The proof is the explicit order-`2` Hilbert 90: `t = 1 + γ₂ γ₁⁻¹` satisfies `t γ₁ = γ₂ σ(t)`, and
`γ₁ + γ₂` lies in the field `F₀[δ]`, so `t` is invertible unless `γ₂ = -γ₁`, where `t = √d` works.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Matrix NumberField

namespace Lib.HilbertGalois

/-- A nonzero `2 × 2` matrix `M` commuting with a matrix `N` whose discriminant
`tr(N)² - 4 det(N)` is not a square is invertible. -/
theorem det_ne_zero_of_commute_of_not_isSquare_disc {K : Type*} [Field K]
    {M N : Matrix (Fin 2) (Fin 2) K}
    (hN : ¬ IsSquare ((N 0 0 + N 1 1) ^ 2 - 4 * (N 0 0 * N 1 1 - N 0 1 * N 1 0)))
    (hc : M * N = N * M) (hM : M ≠ 0) : M.det ≠ 0 := by
  intro hdet
  rw [Matrix.det_fin_two] at hdet
  have e1 : M 0 1 * N 1 0 = N 0 1 * M 1 0 := by
    have h := congrFun (congrFun hc 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h
  have e2 : M 0 1 * (N 0 0 - N 1 1) = N 0 1 * (M 0 0 - M 1 1) := by
    have h := congrFun (congrFun hc 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination -h
  have e3 : M 1 0 * (N 0 0 - N 1 1) = N 1 0 * (M 0 0 - M 1 1) := by
    have h := congrFun (congrFun hc 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h
  have key {x m : K} (hm : m ≠ 0)
      (h : x ^ 2 * (M 0 0 + M 1 1) ^ 2 =
        m ^ 2 * ((N 0 0 + N 1 1) ^ 2 - 4 * (N 0 0 * N 1 1 - N 0 1 * N 1 0))) : False :=
    hN ⟨x * (M 0 0 + M 1 1) / m, by field_simp; linear_combination -h⟩
  have h01 : M 0 1 = 0 := by
    by_contra hm
    refine key (x := N 0 1) hm ?_
    linear_combination (-(N 0 1 * (M 0 0 - M 1 1) + M 0 1 * (N 0 0 - N 1 1))) * e2 -
      4 * N 0 1 * M 0 1 * e1 + 4 * N 0 1 ^ 2 * hdet
  have h10 : M 1 0 = 0 := by
    by_contra hm
    refine key (x := N 1 0) hm ?_
    linear_combination (-(N 1 0 * (M 0 0 - M 1 1) + M 1 0 * (N 0 0 - N 1 1))) * e3 +
      4 * N 1 0 * M 1 0 * e1 + 4 * N 1 0 ^ 2 * hdet
  have hdiag : M 0 0 - M 1 1 = 0 := by
    by_contra hm
    refine key (x := N 0 0 - N 1 1) hm ?_
    linear_combination 4 * (M 1 0 * (N 0 0 - N 1 1)) * e2 +
      4 * (N 0 1 * (M 0 0 - M 1 1)) * e3 + 4 * (N 0 0 - N 1 1) ^ 2 * hdet
  have h11 : M 1 1 = M 0 0 := by linear_combination -hdiag
  have h00 : M 0 0 = 0 := by
    rw [h01, h11] at hdet
    have h : M 0 0 * M 0 0 = 0 := by linear_combination hdet
    exact mul_self_eq_zero.mp h
  apply hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [NumberField F] in
/-- `√d ≠ 0` in `F₀ = F(√d)` when `[F₀ : F] = 2`. -/
theorem quadExtSqrtMem_ne_zero {d : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2) :
    quadExtSqrtMem F d ≠ 0 := by
  intro hs
  have h0 : Rational.realQuadSqrt d = 0 := congrArg Subtype.val hs
  have hbot : quadExtField F d = ⊥ := by
    unfold quadExtField
    rw [h0]
    exact IntermediateField.adjoin_zero
  have h1 : Module.finrank F (quadExtField F d) = 1 :=
    IntermediateField.finrank_eq_one_iff.mpr hbot
  omega

/-- **Twisted Hilbert 90**: two elements of `GL₂(F₀)` with the same twisted norm `δ ∈ GL₂(F)`
(totally imaginary elliptic) are `σ`-twisted conjugate. -/
theorem twistedConj_of_norm_eq [NumberField.IsTotallyReal F] {d : ℕ}
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {γ₁ γ₂ : GL (Fin 2) (quadExtField F d)}
    (h₁ : quadTwistedNormGL2 F d γ₁ =
      Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ)
    (h₂ : quadTwistedNormGL2 F d γ₂ =
      Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ) :
    ∃ t : GL (Fin 2) (quadExtField F d), t * γ₁ * (quadSigmaGL2 F d t)⁻¹ = γ₂ := by
  let F₀ := quadExtField F d
  let σ := quadExtGalAut F d
  let δ₀ : GL (Fin 2) F₀ := Matrix.GeneralLinearGroup.map (algebraMap F F₀) δ
  have hσδ : quadSigmaGL2 F d δ₀ = δ₀ :=
    Units.ext (Matrix.ext fun i j ↦ (quadExtGalAut F d).commutes (δ.1 i j))
  have hcomm (γ : GL (Fin 2) F₀) (hγ : quadTwistedNormGL2 F d γ = δ₀) : γ * δ₀ = δ₀ * γ := by
    have h := quadSigmaGL2_twistedNorm F hσ γ
    rw [hγ, hσδ] at h
    calc γ * δ₀ = γ * (γ⁻¹ * δ₀ * γ) := by rw [← h]
      _ = δ₀ * γ := by group
  -- `γ₁ σ(γ₁) = γ₂ σ(γ₂)` at the matrix level
  have hN : γ₁.1 * (quadSigmaGL2 F d γ₁).1 = γ₂.1 * (quadSigmaGL2 F d γ₂).1 :=
    congrArg Units.val (h₁.trans h₂.symm)
  -- reduce to `t γ₁ = γ₂ σ(t)`
  suffices h : ∃ t : GL (Fin 2) F₀, t.1 * γ₁.1 = γ₂.1 * (quadSigmaGL2 F d t).1 by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, mul_inv_eq_iff_eq_mul.mpr (Units.ext ht)⟩
  by_cases hsum : γ₁.1 + γ₂.1 = 0
  · -- `γ₂ = -γ₁`: take `t = √d`
    have hs0 : quadExtSqrtMem F d ≠ 0 := quadExtSqrtMem_ne_zero F h2
    let s : F₀ := quadExtSqrtMem F d
    have hdet : (s • (1 : Matrix (Fin 2) (Fin 2) F₀)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      exact pow_ne_zero 2 hs0
    let t : GL (Fin 2) F₀ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
    have hσt : (quadSigmaGL2 F d t).1 = (-s) • (1 : Matrix (Fin 2) (Fin 2) F₀) := by
      refine Matrix.ext fun i j ↦ ?_
      change σ ((s • (1 : Matrix (Fin 2) (Fin 2) F₀)) i j) = _
      fin_cases i <;> fin_cases j <;> simp [σ, s, hσ]
    have hγ₂ : γ₂.1 = -γ₁.1 := eq_neg_of_add_eq_zero_right hsum
    refine ⟨t, ?_⟩
    rw [hσt, hγ₂]
    change (s • (1 : Matrix (Fin 2) (Fin 2) F₀)) * γ₁.1 = _
    simp
  · -- `γ₁ + γ₂ ≠ 0` lies in the field `F₀[δ]`, hence is invertible; take `t = 1 + γ₂ γ₁⁻¹`
    have hdisc : ¬ IsSquare ((δ₀.1 0 0 + δ₀.1 1 1) ^ 2 -
        4 * (δ₀.1 0 0 * δ₀.1 1 1 - δ₀.1 0 1 * δ₀.1 1 0)) := by
      have h := not_isSquare_disc_of_isTotallyImaginaryElliptic F d hδ
      have heq : (δ₀.1 0 0 + δ₀.1 1 1) ^ 2 - 4 * (δ₀.1 0 0 * δ₀.1 1 1 - δ₀.1 0 1 * δ₀.1 1 0) =
          algebraMap F F₀
            (Matrix.trace (δ : Matrix (Fin 2) (Fin 2) F) ^ 2 - 4 * (δ.det : F)) := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.trace_fin_two]
        simp [δ₀, Matrix.GeneralLinearGroup.map_apply, map_ofNat]
      rw [heq]; exact h
    have hc : (γ₁.1 + γ₂.1) * δ₀.1 = δ₀.1 * (γ₁.1 + γ₂.1) := by
      rw [add_mul, mul_add]
      exact congrArg₂ (· + ·) (congrArg Units.val (hcomm γ₁ h₁))
        (congrArg Units.val (hcomm γ₂ h₂))
    have hdet : (γ₁.1 + γ₂.1).det ≠ 0 :=
      det_ne_zero_of_commute_of_not_isSquare_disc hdisc hc hsum
    let u : GL (Fin 2) F₀ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
    have hσu : (quadSigmaGL2 F d u).1 = (quadSigmaGL2 F d γ₁).1 + (quadSigmaGL2 F d γ₂).1 :=
      Matrix.ext fun i j ↦ map_add σ (γ₁.1 i j) (γ₂.1 i j)
    have hu : u.1 * (quadSigmaGL2 F d γ₁).1 = γ₂.1 * (quadSigmaGL2 F d u).1 := by
      rw [hσu]
      change (γ₁.1 + γ₂.1) * _ = _
      rw [add_mul, mul_add, hN, add_comm]
    have hu' : u * quadSigmaGL2 F d γ₁ = γ₂ * quadSigmaGL2 F d u := Units.ext hu
    refine ⟨u * γ₁⁻¹, congrArg Units.val (?_ : u * γ₁⁻¹ * γ₁ = γ₂ * quadSigmaGL2 F d (u * γ₁⁻¹))⟩
    rw [inv_mul_cancel_right, map_mul, map_inv, ← mul_assoc, ← hu', mul_inv_cancel_right]

end Lib.HilbertGalois
