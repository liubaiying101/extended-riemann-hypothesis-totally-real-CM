module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoCentral
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Integral Polarized Hecke Isogeny Elements & `U_p^{isog}`

Constructs:
1. `carayolHeckeIsogElem`: `c_w ^ (dim A) * h_A` for `A ≤ (ResField (w.below F))²`, with exact
   scale `p ^ (f * dim A)`.
2. `carayolUpIsogElem`: integral `U_p^{isog}` elements at an auxiliary `Γ₁(w₁)` place `w₁`.
3. `carayol_upWord_discr_ne_zero` & `carayol_upWord_mul_preserves`: mod-`ϖ_{w₁}` central-orbit
   killing for every word `k₁ * (U_p^{isog})^m * (away) * k₂` (`m ≥ 1`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section IntegralHeckeIsog

/-- Integral polarized Hecke isogeny element `h_A^{isog} := c_w^{dim A} * h_A` in `G'(𝔸_f)`. -/
def carayolHeckeIsogElem {D : QuatAlg F} {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
    carayolSimilAdelic D d :=
  let c := carayolCentralScalar D (f := f) hp hdvd hcop
  if h0 : A = ⊥ then 1
  else if h2 : A = ⊤ then c ^ 2 * carayolSimilS w hstar φ_v
  else
    have h1 : Module.finrank (New.ResField (w.below F)) A = 1 := by
      have hle : Module.finrank (New.ResField (w.below F)) A ≤ 2 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le A
      have hne0 : Module.finrank (New.ResField (w.below F)) A ≠ 0 :=
        fun hz ↦ h0 (Submodule.finrank_eq_zero.mp hz)
      have hne2 : Module.finrank (New.ResField (w.below F)) A ≠ 2 := fun h2' ↦ h2 <|
        Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h2')
      omega
    c * carayolSimilCosetElem w hstar φ_v ⟨A, h1⟩

lemma carayolHeckeIsogElem_scale {D : QuatAlg F} {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) :
    carayolSimilScaleVal (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A) =
      (((p ^ f) ^ Module.finrank (New.ResField (w.below F)) A : ℕ) : ℚ) := by
  have hsc_c := carayolCentralScalar_scale D (f := f) hp hdvd hcop
  have hsc_one (g : carayolSimilAdelic D d) (hg : g.val.val * carayolStarAdelic g.val.val = 1) :
      carayolSimilScaleVal g = 1 := by
    have h₁ := g.property.choose_spec.choose_spec.2
    have h₂ : g.val.val * carayolStarAdelic g.val.val =
        carayolCMInclAdelic D (cmCompositum F d)
          (New.finAdeleIncl ℚ (cmCompositum F d) ((1 : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
      rw [hg]; ext <;> simp [carayolCMInclAdelic]
    exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos g) one_pos
      (New.adeleMap_injective (algebraMap ℚ _) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))
  unfold carayolHeckeIsogElem
  split_ifs with h0 h2
  · subst h0
    have h1 : carayolSimilScaleVal (1 : carayolSimilAdelic D d) = 1 :=
      hsc_one 1 (by change (1 : carayolAdelicAlg D _) * carayolStarAdelic 1 = 1
                    rw [one_mul]; ext <;> simp [carayolStarAdelic])
    simp [h1]
  · subst h2
    have hfin2 : Module.finrank (New.ResField (w.below F))
        (⊤ : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F))) = 2 := by
      simp
    have hsc_S : carayolSimilScaleVal (carayolSimilS w hstar φ_v) = 1 :=
      hsc_one _ (carayolSplitHeckeRaw_mul_star w hstar φ_v _ _)
    rw [hfin2, carayolSimilScaleVal_mul, sq, carayolSimilScaleVal_mul, hsc_c, hsc_S, mul_one]
    push_cast; ring
  · have h1 : Module.finrank (New.ResField (w.below F)) A = 1 := by
      have hle : Module.finrank (New.ResField (w.below F)) A ≤ 2 := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le A
      have hne0 : Module.finrank (New.ResField (w.below F)) A ≠ 0 :=
        fun hz ↦ h0 (Submodule.finrank_eq_zero.mp hz)
      have hne2 : Module.finrank (New.ResField (w.below F)) A ≠ 2 := fun h2' ↦ h2 <|
        Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h2')
      omega
    have hsc_unit (y : (D.atFinPlace (w.below F))ˣ) :
        carayolSimilScaleVal (carayolSplitUnitElem w hstar y) = 1 :=
      hsc_one _ (carayolSplitUnitRaw_mul_star w hstar y)
    conv_rhs => rw [h1, pow_one]
    dsimp only
    rw [carayolSimilScaleVal_mul, hsc_c, carayolSimilCosetElem, hsc_unit, mul_one]

/-- Integral `U_p` matrix `[[ϖ_v, a], [0, 1]] ∈ GL₂(LocField v)`. -/
def carayolUpMat {v : New.FinPlace F} (a : New.LocInt v) : GL (Fin 2) (New.LocField v) :=
  let ϖ := New.uniformizer v
  { val := !![ϖ.val, a.1; 0, 1]
    inv := !![ϖ.val⁻¹, -(ϖ.val⁻¹ * a.1); 0, 1]
    val_inv := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ϖ.ne_zero]
    inv_val := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, ϖ.ne_zero] }

/-- Integral `U_p^{isog}` element at an auxiliary `Γ₁(w₁)` place `w₁`. -/
def carayolUpIsogElem {D : QuatAlg F} {d p₁ f₁ : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp₁ : p₁.Prime) {b₁ : ℤ}
    (hdvd₁ : (p₁ : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₁ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₁ : 𝓞 (cmCompositum F d))))
    (hcop₁ : IsCoprime (carayolHalfInt F d - (b₁ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₁ : 𝓞 (cmCompositum F d))))
    (w₁ : New.FinPlace (cmCompositum F d)) (hstar₁ : star w₁ ≠ w₁)
    (φ₁ : D.atFinPlace (w₁.below F) ≃ₐ[New.LocField (w₁.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w₁.below F)))
    (a : New.LocInt (w₁.below F)) : carayolSimilAdelic D d :=
  carayolCentralScalar D (f := f₁) hp₁ hdvd₁ hcop₁ *
    carayolSplitUnitElem w₁ hstar₁ (Units.map φ₁.symm.toMonoidHom (carayolUpMat a))

omit [IsTotallyReal F] in
/-- **Central-orbit killing mod `ϖ_{w₁}`**: if `M ∈ M₂(LocInt w₁)` satisfies `M 0 0, M 1 0 ∈ 𝔪_{w₁}`
and `M 1 1 - 1 ∈ 𝔪_{w₁}`, then `discr M = (tr M)^2 - 4 * det M` is a unit in `LocInt w₁`, hence
nonzero (`M` cannot be scalar/central). -/
theorem carayol_upWord_discr_ne_zero {d : ℕ} [Fact (d % 4 = 3)]
    {w₁ : New.FinPlace (cmCompositum F d)}
    (M : Matrix (Fin 2) (Fin 2) (New.LocField w₁))
    (hInt : ∀ i j, M i j ∈ New.LocInt w₁)
    (h00 : Valued.v (M 0 0) < 1) (h10 : Valued.v (M 1 0) < 1)
    (h11 : Valued.v (M 1 1 - 1) < 1) :
    (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) ≠ 0 := by
  intro h0
  have hv_lt : Valued.v ((M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - 1) < 1 := by
    have hEq : (M 0 0 + M 1 1) ^ 2 - 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - 1 =
        (M 1 1 - 1) * (M 1 1 + 1) + M 0 0 * (M 0 0 - 2 * M 1 1) + 4 * M 0 1 * M 1 0 := by ring
    rw [hEq]
    have h4 : Valued.v (4 : New.LocField w₁) ≤ 1 :=
      New.mem_LocInt.mp (natCast_mem (New.LocInt w₁) 4)
    have h2 : Valued.v (2 : New.LocField w₁) ≤ 1 :=
      New.mem_LocInt.mp (natCast_mem (New.LocInt w₁) 2)
    have ht1 : Valued.v ((M 1 1 - 1) * (M 1 1 + 1)) < 1 := by
      rw [map_mul]
      exact mul_lt_one_of_lt_of_le h11 (Valued.v.map_add_le (New.mem_LocInt.mp (hInt 1 1)) (by simp))
    have ht2 : Valued.v (M 0 0 * (M 0 0 - 2 * M 1 1)) < 1 := by
      rw [map_mul]
      refine mul_lt_one_of_lt_of_le h00 (Valued.v.map_sub_le (New.mem_LocInt.mp (hInt 0 0)) ?_)
      rw [map_mul]; exact mul_le_one' h2 (New.mem_LocInt.mp (hInt 1 1))
    have ht3 : Valued.v (4 * M 0 1 * M 1 0) < 1 := by
      rw [map_mul, map_mul, mul_comm _ (Valued.v (M 1 0))]
      exact mul_lt_one_of_lt_of_le h10 (mul_le_one' h4 (New.mem_LocInt.mp (hInt 0 1)))
    exact Valued.v.map_add_lt (Valued.v.map_add_lt ht1 ht2) ht3
  rw [h0, zero_sub, Valuation.map_neg, map_one] at hv_lt
  exact lt_irrefl 1 hv_lt

omit [IsTotallyReal F] in
/-- Closure of the upper-`U_p` mod-`ϖ_{w₁}` congruence condition (`a ≡ c ≡ 0, d ≡ 1 mod ϖ_{w₁}`)
under multiplication on either side by `Γ₁(w₁)` and powers of `U_p`. -/
theorem carayol_upWord_mul_preserves {d : ℕ} [Fact (d % 4 = 3)]
    {w₁ : New.FinPlace (cmCompositum F d)}
    {M N : Matrix (Fin 2) (Fin 2) (New.LocField w₁)}
    (hM_int : ∀ i j, M i j ∈ New.LocInt w₁) (hN_int : ∀ i j, N i j ∈ New.LocInt w₁)
    (hM00 : Valued.v (M 0 0) < 1) (hM10 : Valued.v (M 1 0) < 1) (hM11 : Valued.v (M 1 1 - 1) < 1)
    (hN10 : Valued.v (N 1 0) < 1) (hN11 : Valued.v (N 1 1 - 1) < 1) :
    (∀ i j, (M * N) i j ∈ New.LocInt w₁) ∧
      Valued.v ((M * N) 0 0) < 1 ∧ Valued.v ((M * N) 1 0) < 1 ∧
      Valued.v ((M * N) 1 1 - 1) < 1 ∧
    (∀ i j, (N * M) i j ∈ New.LocInt w₁) ∧
      Valued.v ((N * M) 0 0) < 1 ∧ Valued.v ((N * M) 1 0) < 1 ∧
      Valued.v ((N * M) 1 1 - 1) < 1 := by
  have hint_mul (A B : Matrix (Fin 2) (Fin 2) (New.LocField w₁))
      (hA : ∀ i j, A i j ∈ New.LocInt w₁) (hB : ∀ i j, B i j ∈ New.LocInt w₁) (i j : Fin 2) :
      (A * B) i j ∈ New.LocInt w₁ := by
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hA i k) (hB k j)
  have hlt_add {x y : New.LocField w₁} (hx : Valued.v x < 1) (hy : Valued.v y < 1) :
      Valued.v (x + y) < 1 := Valued.v.map_add_lt hx hy
  have hlt_ml {x y : New.LocField w₁} (hx : Valued.v x < 1) (hy : y ∈ New.LocInt w₁) :
      Valued.v (x * y) < 1 := by rw [map_mul]; exact mul_lt_one_of_lt_of_le hx (New.mem_LocInt.mp hy)
  have hlt_mr {x y : New.LocField w₁} (hx : x ∈ New.LocInt w₁) (hy : Valued.v y < 1) :
      Valued.v (x * y) < 1 := by rw [mul_comm]; exact hlt_ml hy hx
  have h11_prod {a b : New.LocField w₁} (ha : Valued.v (a - 1) < 1) (hb : Valued.v (b - 1) < 1)
      (haI : a ∈ New.LocInt w₁) : Valued.v (a * b - 1) < 1 := by
    rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
    exact hlt_add (hlt_mr haI hb) ha
  refine ⟨hint_mul M N hM_int hN_int, ?_, ?_, ?_, hint_mul N M hN_int hM_int, ?_, ?_, ?_⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact hlt_add (hlt_ml hM00 (hN_int 0 0)) (hlt_mr (hM_int 0 1) hN10)
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact hlt_add (hlt_ml hM10 (hN_int 0 0)) (hlt_mr (hM_int 1 1) hN10)
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [show M 1 0 * N 0 1 + M 1 1 * N 1 1 - 1 = M 1 0 * N 0 1 + (M 1 1 * N 1 1 - 1) by ring]
    exact hlt_add (hlt_ml hM10 (hN_int 0 1)) (h11_prod hM11 hN11 (hM_int 1 1))
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact hlt_add (hlt_mr (hN_int 0 0) hM00) (hlt_mr (hN_int 0 1) hM10)
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact hlt_add (hlt_ml hN10 (hM_int 0 0)) (hlt_mr (hN_int 1 1) hM10)
  · simp only [Matrix.mul_apply, Fin.sum_univ_two]
    rw [show N 1 0 * M 0 1 + N 1 1 * M 1 1 - 1 = N 1 0 * M 0 1 + (N 1 1 * M 1 1 - 1) by ring]
    exact hlt_add (hlt_ml hN10 (hM_int 0 1)) (h11_prod hN11 hM11 (hN_int 1 1))

end IntegralHeckeIsog

end Lib.HilbertGalois.Carayol
