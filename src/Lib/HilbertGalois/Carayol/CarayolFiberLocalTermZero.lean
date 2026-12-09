module

public import Lib.HilbertGalois.Carayol.CarayolFiberLocalTerm

/-!
# Constant-term (`h = 0`) Carayol Morita separation (`K5`, companion to `CarayolFiberLocalTerm`)

Companion to `CarayolFiberLocalTerm.carayol_morita_separation_trace_of_null` extracting
the constant coefficient (`coeff 0`, Hodge weight `h = 0`):
1. `split_poly_coeff_zero`:
   `((C μ₁ * X - C μ₂) * hₙ(μ₁ X, μ₁ X, μ₂, μ₂)).coeff 0 = -(n + 1) * μ₂ ^ (n + 1)`.
2. `carayol_morita_separation_trace_of_null_zero`:
   extracting `coeff 0` from a null family of Carayol local terms isolates the Cauchy
   combination of `tr(D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) γ)` times the
   conjugate one-sided `τ₀` elliptic factor `μ₂^{k₀ - 1} / (μ₂ - μ₁)`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Polynomial Finset
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

section ConstantCoeff

/-- Constant-term (`h = 0`) Hodge extraction:
`((C μ₁ * X - C μ₂) * hₙ(μ₁ X, μ₁ X, μ₂, μ₂)).coeff 0 = -(n + 1) * μ₂ ^ (n + 1)`. -/
lemma split_poly_coeff_zero (μ₁ μ₂ : ℂ) (n : ℕ) :
    ((C μ₁ * X - C μ₂) * carayolCompleteHomog4 ![C μ₁ * X, C μ₁ * X, C μ₂, C μ₂] n).coeff 0 =
      -((n + 1 : ℕ) : ℂ) * μ₂ ^ (n + 1) := by
  rw [carayolCompleteHomog4_split_poly, coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_mul,
    eval_C, eval_C, eval_X, mul_zero, zero_sub, eval_finsetSum]
  have hs : (∑ i ∈ range (n + 1),
      (C ((((i + 1) * (n - i + 1) : ℕ) : ℂ) * μ₁ ^ i * μ₂ ^ (n - i)) * X ^ i).eval 0) =
      ((n + 1 : ℕ) : ℂ) * μ₂ ^ n := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h0
      exact (h0 (mem_range.mpr (Nat.zero_lt_succ n))).elim
  rw [hs, pow_succ]
  ring

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Constant-term Hodge-weight extraction (`K5`, `h = 0`)**: extracting `coeff 0` from a null
family of Carayol local terms yields the Cauchy linear combination of
`tr(D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) γ)` times the one-sided `τ₀` elliptic
factor `μ₂^{k₀ - 1} / (μ₂ - μ₁)`. -/
theorem carayol_morita_separation_trace_of_null_zero {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (hw : ∀ τ, 2 ≤ w.k τ)
    {J : Type*} (c_pt : J → ℂ) (μ₁ μ₂ : J → InfinitePlace F → ℂ) (γ_pt : J → D.Carrierˣ)
    (hγ_tr : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}),
      μ₁ j τ.1 + μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.trace)
    (hγ_det : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}),
      μ₁ j τ.1 * μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.det)
    (M : (J → ℂ) →ₗ[ℂ] ℂ)
    (hnull : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      M (fun j ↦ (C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        carayolFiberLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * α)).coeff 0) = 0) :
    ∑ b ∈ Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1)),
      ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b *
        M (fun j ↦ c_pt j * (μ₂ j τ₀ ^ (w.k τ₀ - 1) / (μ₂ j τ₀ - μ₁ j τ₀)) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ (carayolCauchyWeight w τ₀ b))
            (D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j))) = 0 := by
  classical
  let L : (J → Polynomial ℂ) →ₗ[ℂ] ℂ :=
    { toFun g := M fun j ↦ (g j).coeff 0
      map_add' f g := by
        rw [show (fun j ↦ ((f + g) j).coeff 0) =
          (fun j ↦ (f j).coeff 0) + (fun j ↦ (g j).coeff 0) from
            funext fun j ↦ by simp only [Pi.add_apply, coeff_add], map_add]
      map_smul' a f := by
        rw [show (fun j ↦ ((a • f) j).coeff 0) = a • fun j ↦ (f j).coeff 0 from
          funext fun j ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, ← C_eq_algebraMap,
              coeff_C_mul],
          map_smul]
        rfl }
  have hsep := carayol_morita_separation_of_null (d := d) hw
    (fun j ↦ c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
      (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) μ₁ μ₂ L hnull
  have hk₀ : w.k τ₀ - 2 + 1 = w.k τ₀ - 1 := by have := hw τ₀; omega
  let S := Fintype.piFinset
    (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1))
  let term (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) (j : J) : ℂ :=
    c_pt j * (μ₂ j τ₀ ^ (w.k τ₀ - 1) / (μ₂ j τ₀ - μ₁ j τ₀)) *
      LinearMap.trace ℂ (IndefWeightSpace F τ₀ (carayolCauchyWeight w τ₀ b))
        (D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j))
  let lhs (j : J) : Polynomial ℂ :=
    C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
      ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
      carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)]
        (w.k τ₀ - 2) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
        ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k *
          carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k))
  have hcoeff (j : J) :
      (lhs j).coeff 0 = ∑ b ∈ S, ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b * term b j := by
    dsimp only [lhs]
    rw [← map_prod C _ _]
    set A := c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
      (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1
    set B := (μ₁ j τ₀ - μ₂ j τ₀)⁻¹
    set Pτ := ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
      ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k *
        carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k)
    set F₀ := (C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) *
      carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)]
        (w.k τ₀ - 2)
    rw [show C A * ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C B) *
        carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)]
          (w.k τ₀ - 2) * C Pτ = C (A * B * Pτ) * F₀ by simp only [F₀, map_mul]; ring]
    rw [coeff_C_mul, split_poly_coeff_zero (μ₁ j τ₀) (μ₂ j τ₀) (w.k τ₀ - 2), hk₀]
    dsimp only [Pτ]
    rw [Finset.prod_univ_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun b _ ↦ ?_
    have htr_b := trace_indefWeightRep_eq D τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j)
      (hγ_tr j) (hγ_det j)
    have hdet_b :
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ (carayolCauchyWeight w τ₀ b).detPow τ.1) =
        (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun τ _ ↦ ?_
      dsimp only [carayolCauchyWeight]
      split_ifs with h
      · exact absurd h τ.2
      · rw [zpow_add₀ (Units.ne_zero _), zpow_natCast, hγ_det j τ]; rfl
    have hprod_b :
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          ((w.k τ.1 - 1 - 2 * b τ : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ *
            carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * b τ) =
        carayolCauchyMult w τ₀ b *
          (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ) *
          ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
            carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1)
              ((carayolCauchyWeight w τ₀ b).k τ.1 - 2) := by
      simp only [carayolCauchyMult, ← prod_mul_distrib]
      refine prod_congr rfl fun τ _ ↦ ?_
      dsimp only [carayolCauchyWeight]
      split_ifs with h
      · exact absurd h τ.2
      · rw [show w.k τ.1 - 2 - 2 * b τ = w.k τ.1 - 2 * b ⟨τ.1, h⟩ - 2 by
          change _ = w.k τ.1 - 2 * b τ - 2; omega]
    have hB : -B = (μ₂ j τ₀ - μ₁ j τ₀)⁻¹ := by
      dsimp only [B]
      rw [← inv_neg, neg_sub]
    dsimp only [term, A]
    rw [htr_b, hdet_b, hprod_b, div_eq_mul_inv, ← hB]
    ring
  have hfun : (fun j ↦ (lhs j).coeff 0) =
      ∑ b ∈ S, (((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b) • term b :=
    funext fun j ↦ by
      rw [hcoeff j, Finset.sum_apply]
      exact sum_congr rfl fun b _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hsep' : M (fun j ↦ (lhs j).coeff 0) = 0 := hsep
  rw [hfun, map_sum] at hsep'
  dsimp only [S, term] at hsep'
  simp only [map_smul, smul_eq_mul] at hsep'
  simp_rw [mul_assoc] at hsep' ⊢
  exact hsep'

end ConstantCoeff

end Lib.HilbertGalois.Carayol
