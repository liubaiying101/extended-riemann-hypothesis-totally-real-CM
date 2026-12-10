module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP22
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma split_conj_std {K : Type*} [Field K] (γ : GL (Fin 2) K)
    {r₁ r₂ : K} (htr : (γ : Matrix (Fin 2) (Fin 2) K).trace = r₁ + r₂)
    (hdet : (γ.det : K) = r₁ * r₂)
    (hns : ¬ ∃ c : Kˣ, γ = Matrix.GeneralLinearGroup.scalar (Fin 2) c) :
    (r₁ ≠ r₂ ∧ ∃ (u₁ u₂ : Kˣ) (P : GL (Fin 2) K),
      u₁.1 = r₁ ∧ u₂.1 = r₂ ∧
      γ = P * upperMat K u₁ u₂ 0 * P⁻¹) ∨
    (r₁ = r₂ ∧ ∃ (u : Kˣ) (P : GL (Fin 2) K),
      u.1 = r₁ ∧ γ = P * upperMat K u u 1 * P⁻¹) := by
  have hu1_ne : r₁ ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdet; exact γ.det.ne_zero hdet
  have hu2_ne : r₂ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hdet; exact γ.det.ne_zero hdet
  let u₁ := Units.mk0 r₁ hu1_ne
  let u₂ := Units.mk0 r₂ hu2_ne
  have hch : (γ.1 - Matrix.scalar (Fin 2) r₁) * (γ.1 - Matrix.scalar (Fin 2) r₂) = 0 := by
    have htr' : γ.1 0 0 + γ.1 1 1 = r₁ + r₂ := by simpa [Matrix.trace] using htr
    have hdet' : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = r₁ * r₂ := by
      change γ.1.det = r₁ * r₂ at hdet
      rwa [Matrix.det_fin_two] at hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
    · linear_combination γ.1 0 0 * htr' - hdet'
    · linear_combination γ.1 0 1 * htr'
    · linear_combination γ.1 1 0 * htr'
    · linear_combination γ.1 1 1 * htr' - hdet'
  have hch' : ∀ x : K, (γ.1 - Matrix.scalar (Fin 2) x) ≠ 0 := by
    intro x hx
    apply hns
    have hx_ne : x ≠ 0 := fun h0 => by
      have h0' : γ.1 = 0 := by simpa [h0] using sub_eq_zero.mp hx
      have hd : (γ.det : K) = 0 := by
        change γ.1.det = 0; rw [h0', Matrix.det_zero]
      exact γ.det.ne_zero hd
    refine ⟨Units.mk0 x hx_ne, Units.ext ?_⟩
    rw [sub_eq_zero] at hx
    exact hx
  have hex_col (M : Matrix (Fin 2) (Fin 2) K) (hM : M ≠ 0) :
      ∃ v : Fin 2 → K, v ≠ 0 ∧ (∀ i, ∃ j, v i = M i j) ∧
        (∃ j, v = fun i => M i j) := by
    by_cases h0 : (fun i => M i 0) = 0
    · refine ⟨fun i => M i 1, fun h1 => hM ?_, fun i => ⟨1, rfl⟩, ⟨1, rfl⟩⟩
      ext i j; fin_cases j
      · exact congrFun h0 i
      · exact congrFun h1 i
    · exact ⟨fun i => M i 0, h0, fun i => ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  let mkP (v₁ v₂ : Fin 2 → K) (hd : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) : GL (Fin 2) K :=
    let M : Matrix (Fin 2) (Fin 2) K := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
    let d := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
    ⟨M, d⁻¹ • !![v₂ 1, -v₂ 0; -v₁ 1, v₁ 0],
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;>
          · dsimp [d]; field_simp [hd]; ring,
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [M, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;>
          · dsimp [d]; field_simp [hd]; ring⟩
  by_cases hne : r₁ ≠ r₂
  · left
    obtain ⟨v₁, hv₁, _, j₁, rfl⟩ := hex_col _ (hch' r₂)
    obtain ⟨v₂, hv₂, _, j₂, rfl⟩ := hex_col _ (hch' r₁)
    have hmul₁ : γ.1 *ᵥ (fun i => (γ.1 - Matrix.scalar (Fin 2) r₂) i j₁) =
        r₁ • (fun i => (γ.1 - Matrix.scalar (Fin 2) r₂) i j₁) := by
      ext i
      have hi := congrFun (congrFun hch i) j₁
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      fin_cases i <;> fin_cases j₁ <;> simp at hi ⊢ <;> linear_combination hi
    have hmul₂ : γ.1 *ᵥ (fun i => (γ.1 - Matrix.scalar (Fin 2) r₁) i j₂) =
        r₂ • (fun i => (γ.1 - Matrix.scalar (Fin 2) r₁) i j₂) := by
      have hch2 : (γ.1 - Matrix.scalar (Fin 2) r₂) * (γ.1 - Matrix.scalar (Fin 2) r₁) = 0 := by
        rw [← hch]
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply] <;> ring
      ext i
      have hi := congrFun (congrFun hch2 i) j₂
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.zero_apply] at hi
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
      fin_cases i <;> fin_cases j₂ <;> simp at hi ⊢ <;> linear_combination hi
    set w₁ := fun i => (γ.1 - Matrix.scalar (Fin 2) r₂) i j₁
    set w₂ := fun i => (γ.1 - Matrix.scalar (Fin 2) r₁) i j₂
    have hdetP : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0 := by
      intro hd0
      have h00 : w₂ 1 • w₁ - w₁ 1 • w₂ = 0 := by
        ext i; fin_cases i
        · simp [Pi.smul_apply, smul_eq_mul]; linear_combination hd0
        · simp [Pi.smul_apply, smul_eq_mul]; ring
      have h11 : w₂ 0 • w₁ - w₁ 0 • w₂ = 0 := by
        ext i; fin_cases i
        · simp [Pi.smul_apply, smul_eq_mul]; ring
        · simp [Pi.smul_apply, smul_eq_mul]; linear_combination -hd0
      have hlin_zero (a b : K) (hlin : a • w₁ + b • w₂ = 0) : a = 0 ∧ b = 0 := by
        have hg := congrArg (γ.1 *ᵥ ·) hlin
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hmul₁, hmul₂, Matrix.mulVec_zero] at hg
        have hcomb : (a * (r₁ - r₂)) • w₁ = 0 := by
          ext i
          have hi1 := congrFun hlin i
          have hi2 := congrFun hg i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi1 hi2 ⊢
          linear_combination hi2 - r₂ * hi1
        have ha : a = 0 := by
          by_contra ha0
          apply hv₁; ext i
          have hi := congrFun hcomb i
          simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi).resolve_left (mul_ne_zero ha0 (sub_ne_zero.mpr hne))
        have hb : b = 0 := by
          by_contra hb0
          apply hv₂; ext i
          have hi := congrFun hlin i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ha, zero_mul, zero_add] at hi
          exact (mul_eq_zero.mp hi).resolve_left hb0
        exact ⟨ha, hb⟩
      have hw2_1 : w₂ 1 = 0 := (hlin_zero (w₂ 1) (-w₁ 1) (by simpa [sub_eq_add_neg, neg_smul] using h00)).1
      have hw2_0 : w₂ 0 = 0 := (hlin_zero (w₂ 0) (-w₁ 0) (by simpa [sub_eq_add_neg, neg_smul] using h11)).1
      have hw₂ : w₂ = 0 := by
        ext i; fin_cases i <;> [exact hw2_0; exact hw2_1]
      exact hv₂ hw₂
    let P := mkP w₁ w₂ hdetP
    refine ⟨hne, u₁, u₂, P, rfl, rfl, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    ext i j
    fin_cases j
    · fin_cases i
      · have hi := congrFun hmul₁ 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hi
        simp [P, mkP, upperMat, Matrix.mul_apply, Fin.sum_univ_two, u₁]; linear_combination hi
      · have hi := congrFun hmul₁ 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hi
        simp [P, mkP, upperMat, Matrix.mul_apply, Fin.sum_univ_two, u₁]; linear_combination hi
    · fin_cases i
      · have hi := congrFun hmul₂ 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hi
        simp [P, mkP, upperMat, Matrix.mul_apply, Fin.sum_univ_two, u₂]; linear_combination hi
      · have hi := congrFun hmul₂ 1
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at hi
        simp [P, mkP, upperMat, Matrix.mul_apply, Fin.sum_univ_two, u₂]; linear_combination hi
  · right
    push Not at hne
    subst hne
    let N : Matrix (Fin 2) (Fin 2) K := γ.1 - Matrix.scalar (Fin 2) r₁
    have hN2 : N * N = 0 := hch
    have hN0 : N ≠ 0 := hch' r₁
    obtain ⟨w₁, hw₁, _, j₀, hw₁_col⟩ := hex_col N hN0
    let w₂ : Fin 2 → K := fun i => if i = j₀ then 1 else 0
    have hNw₂ : N *ᵥ w₂ = w₁ := by
      ext i; rw [hw₁_col]; fin_cases j₀ <;> simp [w₂, Matrix.mulVec, dotProduct]
    have hNw₁ : N *ᵥ w₁ = 0 := by
      rw [← hNw₂, Matrix.mulVec_mulVec, hN2, Matrix.zero_mulVec]
    have hdetP : w₁ 0 * w₂ 1 - w₁ 1 * w₂ 0 ≠ 0 := by
      intro hd0
      apply hw₁
      ext i
      fin_cases j₀
      · have hw1_1 : w₁ 1 = 0 := by
          simp [w₂] at hd0; exact hd0
        have hw1_0 : w₁ 0 = 0 := by
          have h0 := congrFun hNw₁ 0
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw1_1, mul_zero,
            add_zero, Pi.zero_apply] at h0
          rw [hw₁_col] at h0 ⊢
          exact mul_self_eq_zero.mp h0
        fin_cases i <;> simp [hw1_0, hw1_1]
      · have hw1_0 : w₁ 0 = 0 := by
          simp [w₂] at hd0; exact hd0
        have hw1_1 : w₁ 1 = 0 := by
          have h1 := congrFun hNw₁ 1
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw1_0, mul_zero,
            zero_add, Pi.zero_apply] at h1
          rw [hw₁_col] at h1 ⊢
          exact mul_self_eq_zero.mp h1
        fin_cases i <;> simp [hw1_0, hw1_1]
    let P := mkP w₁ w₂ hdetP
    refine ⟨rfl, u₁, P, rfl, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    ext i j
    fin_cases j
    · fin_cases i
      · have hi := congrFun hNw₁ 0
        simp only [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, Pi.zero_apply, ↓reduceIte, Fin.reduceEq] at hi
        simp [P, mkP, upperMat, Matrix.mul_apply, Fin.sum_univ_two, u₁]
        linear_combination hi
      · have hi := congrFun hNw₁ 1
        simp only [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, Pi.zero_apply, ↓reduceIte, Fin.reduceEq] at hi
        simp [P, mkP, upperMat, Matrix.mul_apply, Fin.sum_univ_two, u₁]
        linear_combination hi
    · fin_cases i
      · have hi := congrFun hNw₂ 0
        simp only [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq] at hi
        simp [P, mkP, upperMat, Matrix.mul_apply, Fin.sum_univ_two, u₁]
        linear_combination hi
      · have hi := congrFun hNw₂ 1
        simp only [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq] at hi
        simp [P, mkP, upperMat, Matrix.mul_apply, Fin.sum_univ_two, u₁]
        linear_combination hi

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_scalar_eq (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) (c : (New.ResField v₀)ˣ) :
    depth0CuspidalChar v₀ K₂ θ (Matrix.GeneralLinearGroup.scalar (Fin 2) c) =
      ((v₀.q : ℂ) - 1) * (θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom c) : ℂ) := by
  have h1 : ∃ c' : (New.ResField v₀)ˣ,
      Matrix.GeneralLinearGroup.scalar (Fin 2) c = Matrix.GeneralLinearGroup.scalar (Fin 2) c' := ⟨c, rfl⟩
  simp only [depth0CuspidalChar, h1, ↓reduceDIte]
  have hchoose : h1.choose = c := by
    apply Units.ext
    have h0 := congrArg (fun X : GL (Fin 2) (New.ResField v₀) => (X : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) 0 0)
      h1.choose_spec
    simpa [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] using h0.symm
  rw [hchoose]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_parab_eq (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) (c : (New.ResField v₀)ˣ)
    (u : New.ResField v₀) (hu : u ≠ 0) :
    depth0CuspidalChar v₀ K₂ θ
      (Matrix.GeneralLinearGroup.map (RingHom.id (New.ResField v₀))
        (upperMat (New.ResField v₀) c c u)) =
      -(θ (Units.map (algebraMap (New.ResField v₀) K₂).toMonoidHom c) : ℂ) := by
  let M : GL (Fin 2) (New.ResField v₀) :=
    Matrix.GeneralLinearGroup.map (RingHom.id (New.ResField v₀)) (upperMat (New.ResField v₀) c c u)
  change depth0CuspidalChar v₀ K₂ θ M = _
  have h1 : ¬ ∃ c' : (New.ResField v₀)ˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c' := by
    rintro ⟨c', hc'⟩
    have h01 := congrArg (fun X : GL (Fin 2) (New.ResField v₀) => (X : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) 0 1) hc'
    simp [M, upperMat, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] at h01
    exact hu h01
  have h2 : ∃ c' : (New.ResField v₀)ˣ,
      ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) - Matrix.scalar (Fin 2) c'.1) ^ 2 = 0 := by
    refine ⟨c, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, upperMat, sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  simp only [depth0CuspidalChar, h1, h2, ↓reduceDIte]
  have hchoose : h2.choose = c := by
    apply Units.ext
    have h00 := congrFun (congrFun h2.choose_spec 0) 0
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp [M, upperMat, Matrix.scalar_apply] at h00
    exact (sub_eq_zero.mp h00).symm
  rw [hchoose]

omit [NumberField.IsTotallyReal F] in
lemma depth0CuspidalChar_split_eq (v₀ : New.FinPlace F) {K₂ : Type} [Field K₂]
    [Algebra (New.ResField v₀) K₂] (θ : K₂ˣ →* ℂˣ) {a b : (New.ResField v₀)ˣ} (hab : a ≠ b) :
    depth0CuspidalChar v₀ K₂ θ (upperMat (New.ResField v₀) a b 0) = 0 := by
  let M := upperMat (New.ResField v₀) a b 0
  have h1 : ¬ ∃ c : (New.ResField v₀)ˣ, M = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
    rintro ⟨c, hc⟩
    apply hab; apply Units.ext
    have h0 := congrArg (fun X : GL (Fin 2) (New.ResField v₀) => (X : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) 0 0) hc
    have h1 := congrArg (fun X : GL (Fin 2) (New.ResField v₀) => (X : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) 1 1) hc
    simp [M, upperMat, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply] at h0 h1
    exact h0.trans h1.symm
  have h2 : ¬ ∃ c : (New.ResField v₀)ˣ,
      ((M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) - Matrix.scalar (Fin 2) c.1) ^ 2 = 0 := by
    rintro ⟨c, hc⟩
    apply hab; apply Units.ext
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
    simp [M, upperMat, Matrix.scalar_apply] at h00 h11
    exact (sub_eq_zero.mp h00).trans (sub_eq_zero.mp h11).symm
  have h3 : ∃ a' b' : (New.ResField v₀)ˣ, a' ≠ b' ∧
      (M : Matrix (Fin 2) (Fin 2) (New.ResField v₀)).trace = a'.1 + b'.1 ∧
      (M.det : New.ResField v₀) = a'.1 * b'.1 :=
    ⟨a, b, hab, by simp [M, upperMat, Matrix.trace],
      by change M.1.det = a.1 * b.1; simp [M, upperMat, Matrix.det_fin_two]⟩
  change depth0CuspidalChar v₀ K₂ θ M = 0
  rw [depth0CuspidalChar]
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]
  split_ifs
  rfl

end SplitVanish

end Lib.HilbertGalois.LCO
