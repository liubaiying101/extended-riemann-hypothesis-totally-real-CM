module

public import Lib.HilbertModularForms.Silliman.Theta.E8OddAndAdelic
public import Lib.HilbertModularForms.Silliman.Theta.E8ZOmega
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Local Henselian Splitting and Global Adelic `U_adelic ∈ GL_8(Ô)`

Proves `E8_iso_H4_adicCompletionIntegers` at every finite place `v` (using `HenselianLocalRing`
on the integer ring of `v.adicCompletion F`) and assembles the single global invertible matrix
`U_adelic ∈ GL (Fin 8) (integralAdeles (𝓞 F) F)` and its finite-adelic image `U_adelic_GL_A`
splitting `E_8 ⊗ 𝔸ᶠ ≅ H^4_{𝔸ᶠ}`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.Theta

/-- Splitting of `E_8` over `v.adicCompletionIntegers F` at EVERY finite place `v`
(covering `v ∣ 2` and wildly ramified `2 ∣ d_F`). -/
theorem E8_iso_H4_adicCompletionIntegers {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    ∃ U : GL (Fin 8) (v.adicCompletionIntegers F),
      (U : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F))ᵀ *
          G_E8.map (Int.castRingHom (v.adicCompletionIntegers F)) *
          (U : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F)) =
        H4_mat (v.adicCompletionIntegers F) ∧
      ∀ x : Fin 8 → v.adicCompletionIntegers F,
        Q_E8 ((U : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F)).mulVec x) =
          x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7 := by
  have : IsNonarchimedeanLocalField (v.adicCompletion F) := inferInstance
  let R₀ := (ValuativeRel.valuation (v.adicCompletion F)).integer
  let eO := v.integerEquivAdicCompletionIntegers (K := F)
  have hU₀ : ∃ U : GL (Fin 8) R₀,
      (U : Matrix (Fin 8) (Fin 8) R₀)ᵀ * G_E8.map (Int.castRingHom R₀) *
          (U : Matrix (Fin 8) (Fin 8) R₀) = H4_mat R₀ ∧
      ∀ x : Fin 8 → R₀,
        Q_E8 ((U : Matrix (Fin 8) (Fin 8) R₀).mulVec x) =
          x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7 := by
    by_cases h2 : (2 : 𝓞 F) ∈ v.asIdeal
    · have h2m : (2 : R₀) ∈ IsLocalRing.maximalIdeal R₀ := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ((v.isUnit_natCast_integer_adicCompletion_iff (K := F) 2).mp hu) h2
      let P : Polynomial R₀ := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 2
      have hdeg1 :
          (Polynomial.X : Polynomial R₀).degree < (Polynomial.X ^ 2 : Polynomial R₀).degree := by
        rw [Polynomial.degree_X_pow 2]; exact Polynomial.degree_X_le.trans_lt (by norm_num)
      have hm1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial R₀).Monic :=
        (Polynomial.monic_X_pow 2).sub_of_left hdeg1
      have hdeg2 : (Polynomial.C (2 : R₀)).degree <
          (Polynomial.X ^ 2 - Polynomial.X : Polynomial R₀).degree := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt hdeg1, Polynomial.degree_X_pow 2]
        exact Polynomial.degree_C_le.trans_lt (by norm_num)
      have hP_eval0 : P.eval 0 ∈ IsLocalRing.maximalIdeal R₀ := by simpa [P] using h2m
      have hP_deriv0 : IsUnit (P.derivative.eval 0) := by
        simp [P, Polynomial.derivative_add, Polynomial.derivative_sub, isUnit_one.neg]
      obtain ⟨ω, hω, _⟩ :=
        HenselianLocalRing.is_henselian P (hm1.add_of_left hdeg2) 0 hP_eval0 hP_deriv0
      have hω_eq : ω ^ 2 - ω + 2 = 0 := by simpa [P, Polynomial.IsRoot] using hω
      exact ⟨⟨U_E8 ω, U_E8_inv ω, U_E8_mul_inv ω hω_eq, U_E8_inv_mul ω hω_eq⟩,
        U_E8_gram ω hω_eq, U_E8_quad ω hω_eq⟩
    · have h2u : IsUnit (2 : R₀) :=
        (v.isUnit_natCast_integer_adicCompletion_iff (K := F) 2).mpr h2
      obtain ⟨inv2_u, hinv2_u⟩ := h2u
      let inv2 : R₀ := inv2_u⁻¹.val
      have h2inv : 2 * inv2 = 1 := by
        change (2 : R₀) * (inv2_u⁻¹ : R₀ˣ).val = 1
        rw [← hinv2_u]; exact inv2_u.mul_inv
      let k := IsLocalRing.ResidueField R₀
      have : Finite k :=
        (Equiv.finite_iff (v.residueFieldEquivAdicCompletion (K := F)).toEquiv).mp inferInstance
      have h2k : (2 : k) ≠ 0 := fun h0 ↦ by
        have hmem : (2 : R₀) ∈ IsLocalRing.maximalIdeal R₀ := by
          rw [← IsLocalRing.residue_eq_zero_iff]
          exact_mod_cast h0
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
        exact hmem ⟨inv2_u, hinv2_u⟩
      obtain ⟨a₀_k, b_k, hab_k, ha₀_k⟩ := exists_sq_add_sq_add_one_finiteField k
      obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective a₀_k
      obtain ⟨b, hb⟩ := IsLocalRing.residue_surjective b_k
      let P : Polynomial R₀ := Polynomial.X ^ 2 + Polynomial.C (b ^ 2 + 1)
      have hP_monic : P.Monic := (Polynomial.monic_X_pow 2).add_of_left <| by
        rw [Polynomial.degree_X_pow 2]; exact Polynomial.degree_C_le.trans_lt (by norm_num)
      have hP_eval : P.eval a₀ ∈ IsLocalRing.maximalIdeal R₀ := by
        rw [← IsLocalRing.residue_eq_zero_iff]
        have heval : P.eval a₀ = a₀ ^ 2 + b ^ 2 + 1 := by simp [P]; ring
        rw [heval]
        simpa only [map_add, map_pow, map_one, ha₀, hb] using hab_k
      have hP_deriv : IsUnit (P.derivative.eval a₀) := by
        have hderiv : P.derivative.eval a₀ = 2 * a₀ := by
          simp only [P, Polynomial.derivative_add, Polynomial.derivative_X_pow,
            Polynomial.derivative_C, add_zero, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          ring
        have hnz : IsLocalRing.residue R₀ (P.derivative.eval a₀) ≠ 0 := by
          rw [hderiv, map_mul, map_ofNat, ha₀]
          exact mul_ne_zero h2k ha₀_k
        by_contra hnu
        rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
          ← IsLocalRing.residue_eq_zero_iff] at hnu
        exact hnz hnu
      obtain ⟨a, ha, _⟩ := HenselianLocalRing.is_henselian P hP_monic a₀ hP_eval hP_deriv
      have hab : a ^ 2 + b ^ 2 + 1 = 0 := by
        have : a ^ 2 + (b ^ 2 + 1) = 0 := by simpa [P, Polynomial.IsRoot] using ha
        linear_combination this
      exact ⟨⟨U_odd inv2 a b, U_odd_inv inv2 a b, U_odd_mul_inv h2inv hab, U_odd_inv_mul h2inv hab⟩,
        U_odd_gram h2inv hab, U_odd_quad h2inv hab⟩
  obtain ⟨U₀, hgram₀, hquad₀⟩ := hU₀
  refine ⟨Matrix.GeneralLinearGroup.map eO.toRingHom U₀, ?_, ?_⟩
  · have hm := congrArg (Matrix.map · eO.toRingHom) hgram₀
    simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_map] at hm
    have hG : G_E8.map (⇑eO.toRingHom ∘ ⇑(Int.castRingHom R₀)) =
        G_E8.map (Int.castRingHom (v.adicCompletionIntegers F)) := by
      ext i j; simp
    have hH : (H4_mat R₀).map eO.toRingHom = H4_mat (v.adicCompletionIntegers F) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H4_mat]
    rw [hG, hH] at hm
    simpa using hm
  · intro x
    let y : Fin 8 → R₀ := fun i ↦ eO.symm (x i)
    have hx : x = fun i ↦ eO (y i) := funext fun i ↦ (eO.apply_symm_apply (x i)).symm
    have hmul : ((Matrix.GeneralLinearGroup.map eO.toRingHom U₀ :
        Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F))).mulVec x =
        fun i ↦ eO ((U₀ : Matrix (Fin 8) (Fin 8) R₀).mulVec y i) := by
      change ((U₀ : Matrix (Fin 8) (Fin 8) R₀).map eO.toRingHom).mulVec x = _
      ext i
      simp only [Matrix.mulVec, Matrix.map_apply, dotProduct, hx, map_sum, map_mul]
      rfl
    rw [hmul]
    have hQ : Q_E8 (fun i ↦ eO ((U₀ : Matrix (Fin 8) (Fin 8) R₀).mulVec y i)) =
        eO (Q_E8 ((U₀ : Matrix (Fin 8) (Fin 8) R₀).mulVec y)) := by
      simp [Q_E8, map_sub, map_sum, map_pow, map_add, map_mul]
    rw [hQ, hquad₀ y]
    simp only [map_add, map_mul, y, RingEquiv.apply_symm_apply]

section AdelicSplitting

variable {F : Type*} [Field F] [NumberField F]

/-- Chosen local splitting matrix at finite place `v`. -/
def localU (v : HeightOneSpectrum (𝓞 F)) : GL (Fin 8) (v.adicCompletionIntegers F) :=
  Classical.choose (E8_iso_H4_adicCompletionIntegers (F := F) v)

theorem localU_gram (v : HeightOneSpectrum (𝓞 F)) :
    (localU v : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F))ᵀ *
        G_E8.map (Int.castRingHom (v.adicCompletionIntegers F)) *
        (localU v : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F)) =
      H4_mat (v.adicCompletionIntegers F) :=
  (Classical.choose_spec (E8_iso_H4_adicCompletionIntegers (F := F) v)).1

theorem localU_quad (v : HeightOneSpectrum (𝓞 F)) (x : Fin 8 → v.adicCompletionIntegers F) :
    Q_E8 ((localU v : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F)).mulVec x) =
      x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7 :=
  (Classical.choose_spec (E8_iso_H4_adicCompletionIntegers (F := F) v)).2 x

/-- Ring homomorphism `(∏ v, 𝒪_v) →+* integralAdeles (𝓞 F) F`. -/
def piToIntegralAdeles :
    (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) →+* integralAdeles (𝓞 F) F where
  toFun x := ⟨integralEmbedding (R := 𝓞 F) (K := F) x,
    mem_integralAdeles.mpr fun v ↦ by rw [integralEmbedding_apply]; exact (x v).2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

@[simp]
theorem piToIntegralAdeles_apply_val
    (x : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F)
    (v : HeightOneSpectrum (𝓞 F)) :
    ((piToIntegralAdeles x : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v = (x v : v.adicCompletion F) :=
  integralEmbedding_apply x v

/-- Global integral-adelic `8 × 8` invertible matrix `U_adelic` splitting `E_8 ⊗ Ô ≅ H^4_{Ô}`. -/
def U_adelic : GL (Fin 8) (integralAdeles (𝓞 F) F) :=
  let M : Matrix (Fin 8) (Fin 8) (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) :=
    Matrix.of fun i j v ↦ (localU v : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F)) i j
  let Minv : Matrix (Fin 8) (Fin 8) (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) :=
    Matrix.of fun i j v ↦ ((localU v)⁻¹).val i j
  have h1 : M * Minv = 1 := by
    refine Matrix.ext fun i j ↦ funext fun v ↦ ?_
    have h := congrFun (congrFun (Units.mul_inv (localU v)) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [M, Minv, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, Matrix.one_apply,
      Matrix.of_apply]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte, Pi.one_apply, Pi.zero_apply] at h ⊢ <;>
      exact h
  have h2 : Minv * M = 1 := by
    refine Matrix.ext fun i j ↦ funext fun v ↦ ?_
    have h := congrFun (congrFun (Units.inv_mul (localU v)) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [M, Minv, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, Matrix.one_apply,
      Matrix.of_apply]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte, Pi.one_apply, Pi.zero_apply] at h ⊢ <;>
      exact h
  Matrix.GeneralLinearGroup.map piToIntegralAdeles ⟨M, Minv, h1, h2⟩

theorem U_adelic_apply_val (i j : Fin 8) (v : HeightOneSpectrum (𝓞 F)) :
    (((U_adelic (F := F)).val i j : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v =
      ((localU v : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F)) i j : v.adicCompletion F) := by
  change ((piToIntegralAdeles _ : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v = _
  rw [piToIntegralAdeles_apply_val]; rfl

theorem U_adelic_inv_apply_val (i j : Fin 8) (v : HeightOneSpectrum (𝓞 F)) :
    ((((U_adelic (F := F))⁻¹).val i j : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v =
      (((localU v)⁻¹).val i j : v.adicCompletion F) := by
  change ((piToIntegralAdeles _ : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v = _
  rw [piToIntegralAdeles_apply_val]; rfl

/-- `U_adelic` viewed in `GL (Fin 8) 𝔸ᶠ[𝓞 F, F]`. -/
def U_adelic_GL_A : GL (Fin 8) 𝔸ᶠ[𝓞 F, F] :=
  Matrix.GeneralLinearGroup.map (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F]) U_adelic

@[simp]
theorem U_adelic_GL_A_apply (i j : Fin 8) (v : HeightOneSpectrum (𝓞 F)) :
    ((U_adelic_GL_A (F := F)).val i j) v =
      ((localU v : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F)) i j : v.adicCompletion F) :=
  U_adelic_apply_val i j v

@[simp]
theorem U_adelic_GL_A_inv_apply (i j : Fin 8) (v : HeightOneSpectrum (𝓞 F)) :
    (((U_adelic_GL_A (F := F))⁻¹).val i j) v =
      (((localU v)⁻¹).val i j : v.adicCompletion F) := by
  have hinv : (U_adelic_GL_A (F := F))⁻¹ =
      Matrix.GeneralLinearGroup.map (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F])
        (U_adelic (F := F))⁻¹ :=
    (map_inv _ _).symm
  rw [hinv]
  exact U_adelic_inv_apply_val i j v

theorem U_adelic_GL_A_gram :
    (U_adelic_GL_A (F := F) : Matrix (Fin 8) (Fin 8) 𝔸ᶠ[𝓞 F, F])ᵀ *
        G_E8.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F]) *
        (U_adelic_GL_A (F := F) : Matrix (Fin 8) (Fin 8) 𝔸ᶠ[𝓞 F, F]) =
      H4_mat 𝔸ᶠ[𝓞 F, F] := by
  have sum_apply (s : Finset (Fin 8)) (f : Fin 8 → 𝔸ᶠ[𝓞 F, F])
      (v : HeightOneSpectrum (𝓞 F)) : (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, FiniteAdeleRing.add_apply, ih]
  have intCast_apply (z : ℤ) (v : HeightOneSpectrum (𝓞 F)) :
      (Int.castRingHom 𝔸ᶠ[𝓞 F, F] z) v =
        algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)
          (Int.castRingHom (v.adicCompletionIntegers F) z) := by
    let f1 : ℤ →+* v.adicCompletion F :=
      { toFun := fun n ↦ (Int.castRingHom 𝔸ᶠ[𝓞 F, F] n) v
        map_one' := by simp
        map_mul' := fun a b ↦ by simp [FiniteAdeleRing.mul_apply]
        map_zero' := by simp
        map_add' := fun a b ↦ by simp [FiniteAdeleRing.add_apply] }
    let f2 : ℤ →+* v.adicCompletion F :=
      (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)).comp
        (Int.castRingHom (v.adicCompletionIntegers F))
    exact congrArg (fun φ : ℤ →+* v.adicCompletion F ↦ φ z) (RingHom.ext_int f1 f2)
  refine Matrix.ext fun i j ↦ Subtype.ext (funext fun v ↦ ?_)
  have hv := congrArg (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))
    (congrFun (congrFun (localU_gram v) i) j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul] at hv
  change (((U_adelic_GL_A (F := F) : Matrix (Fin 8) (Fin 8) 𝔸ᶠ[𝓞 F, F])ᵀ *
      G_E8.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F]) *
      (U_adelic_GL_A (F := F) : Matrix (Fin 8) (Fin 8) 𝔸ᶠ[𝓞 F, F])) i j) v =
    (H4_mat 𝔸ᶠ[𝓞 F, F] i j) v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, sum_apply,
    FiniteAdeleRing.mul_apply, U_adelic_GL_A_apply, intCast_apply]
  rw [show (H4_mat 𝔸ᶠ[𝓞 F, F] i j) v =
      algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F)
        (H4_mat (v.adicCompletionIntegers F) i j) by
      fin_cases i <;> fin_cases j <;> simp [H4_mat]]
  exact hv

theorem U_adelic_GL_A_quad (x : Fin 8 → 𝔸ᶠ[𝓞 F, F]) :
    Q_E8 ((U_adelic_GL_A (F := F) : Matrix (Fin 8) (Fin 8) 𝔸ᶠ[𝓞 F, F]).mulVec x) =
      x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7 := by
  have h2Q : (2 : 𝔸ᶠ[𝓞 F, F]) *
      Q_E8 ((U_adelic_GL_A (F := F) : Matrix (Fin 8) (Fin 8) 𝔸ᶠ[𝓞 F, F]).mulVec x) =
      (2 : 𝔸ᶠ[𝓞 F, F]) * (x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7) := by
    rw [two_mul_Q_E8, B_E8_eq_dot]
    calc dotProduct ((U_adelic_GL_A (F := F) : Matrix _ _ _).mulVec x)
            ((G_E8.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F])).mulVec
              ((U_adelic_GL_A (F := F) : Matrix _ _ _).mulVec x))
        = dotProduct (Matrix.vecMul x (U_adelic_GL_A (F := F) : Matrix _ _ _)ᵀ)
            ((G_E8.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F])).mulVec
              ((U_adelic_GL_A (F := F) : Matrix _ _ _).mulVec x)) := by
            rw [Matrix.vecMul_transpose]
      _ = dotProduct x (((U_adelic_GL_A (F := F) : Matrix _ _ _)ᵀ).mulVec
            ((G_E8.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F])).mulVec
              ((U_adelic_GL_A (F := F) : Matrix _ _ _).mulVec x))) := by
            rw [← Matrix.dotProduct_mulVec]
      _ = dotProduct x ((((U_adelic_GL_A (F := F) : Matrix _ _ _)ᵀ *
            G_E8.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F])) *
            (U_adelic_GL_A (F := F) : Matrix _ _ _)).mulVec x) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct x ((H4_mat 𝔸ᶠ[𝓞 F, F]).mulVec x) := by rw [U_adelic_GL_A_gram]
      _ = 2 * (x 0 * x 4 + x 1 * x 5 + x 2 * x 6 + x 3 * x 7) := by
            simp [dotProduct, Matrix.mulVec, H4_mat, Fin.sum_univ_eight]; ring
  have h2_unit : IsUnit (2 : 𝔸ᶠ[𝓞 F, F]) := by
    rw [← map_ofNat (algebraMap F 𝔸ᶠ[𝓞 F, F]) 2]
    exact IsUnit.map _ (by norm_num : IsUnit (2 : F))
  exact h2_unit.mul_left_cancel h2Q

end AdelicSplitting

end Lib.HilbertModularForms.Silliman.Theta
