module

public import Lib.HilbertModularForms.Silliman.Theta.UnimodularLattice
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.Data

/-!
# Adelic Splitting Matrices for `ThetaLatticeData`

Constructs `U_adelic`, `U_adelic_GL_A` (Gram and quadratic splitting over `𝔸ᶠ`), and `U_res`
from the local splittings `D.U_local v`. Also proves that the integral-adelic conjugate
`σ_adelic = U⁻¹ σ U ∈ M_{m+m}(Ô)` is block-diagonal and `U_GL_A⁻¹ σ U_GL_A = σ_adelic` in `𝔸ᶠ`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (piToIntegralAdeles
  piToIntegralAdeles_apply_val resMap)

variable {F : Type} [Field F] [NumberField F]

/-- Evaluation `Ô →+* 𝒪_v` at a finite place. -/
def evalInt (v : HeightOneSpectrum (𝓞 F)) :
    integralAdeles (𝓞 F) F →+* v.adicCompletionIntegers F where
  toFun x := ⟨(x : 𝔸ᶠ[𝓞 F, F]) v, mem_integralAdeles.mp x.2 v⟩
  map_one' := Subtype.ext (FiniteAdeleRing.one_apply v)
  map_mul' _ _ := Subtype.ext (FiniteAdeleRing.mul_apply _ _ v)
  map_zero' := Subtype.ext (FiniteAdeleRing.zero_apply v)
  map_add' _ _ := Subtype.ext (FiniteAdeleRing.add_apply _ _ v)

@[simp]
theorem evalInt_val (v : HeightOneSpectrum (𝓞 F)) (x : integralAdeles (𝓞 F) F) :
    (evalInt v x : v.adicCompletion F) = (x : 𝔸ᶠ[𝓞 F, F]) v := rfl

theorem integralAdeles_ext {x y : integralAdeles (𝓞 F) F}
    (h : ∀ v : HeightOneSpectrum (𝓞 F), evalInt v x = evalInt v y) : x = y :=
  Subtype.ext (Subtype.ext (funext fun v ↦ congrArg Subtype.val (h v)))

theorem evalInt_piToIntegralAdeles (v : HeightOneSpectrum (𝓞 F))
    (x : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) :
    evalInt v (piToIntegralAdeles x) = x v :=
  Subtype.ext (piToIntegralAdeles_apply_val x v)

namespace ThetaLatticeData

variable {m p : ℕ} (D : ThetaLatticeData m p F)

/-- Global integral-adelic splitting matrix `U_adelic ∈ GL_{m+m}(Ô)` assembled from `U_local`. -/
def U_adelic : GL (Fin (m + m)) (integralAdeles (𝓞 F) F) :=
  let M : Matrix (Fin (m + m)) (Fin (m + m))
      (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) :=
    Matrix.of fun i j v ↦ (D.U_local v : Matrix _ _ (v.adicCompletionIntegers F)) i j
  let Minv : Matrix (Fin (m + m)) (Fin (m + m))
      (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) :=
    Matrix.of fun i j v ↦ ((D.U_local v)⁻¹).val i j
  have h1 : M * Minv = 1 := by
    refine Matrix.ext fun i j ↦ funext fun v ↦ ?_
    have h := congrFun (congrFun (Units.mul_inv (D.U_local v)) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [M, Minv, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, Matrix.one_apply,
      Matrix.of_apply]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte, Pi.one_apply, Pi.zero_apply] at h ⊢ <;>
      exact h
  have h2 : Minv * M = 1 := by
    refine Matrix.ext fun i j ↦ funext fun v ↦ ?_
    have h := congrFun (congrFun (Units.inv_mul (D.U_local v)) i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [M, Minv, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, Matrix.one_apply,
      Matrix.of_apply]
    by_cases hij : i = j <;> simp only [hij, ↓reduceIte, Pi.one_apply, Pi.zero_apply] at h ⊢ <;>
      exact h
  Matrix.GeneralLinearGroup.map piToIntegralAdeles ⟨M, Minv, h1, h2⟩

theorem evalInt_U_adelic (v : HeightOneSpectrum (𝓞 F)) (i j : Fin (m + m)) :
    evalInt v ((D.U_adelic).val i j) = (D.U_local v : Matrix _ _ (v.adicCompletionIntegers F)) i j :=
  evalInt_piToIntegralAdeles v _

theorem evalInt_U_adelic_inv (v : HeightOneSpectrum (𝓞 F)) (i j : Fin (m + m)) :
    evalInt v ((D.U_adelic)⁻¹.val i j) = ((D.U_local v)⁻¹).val i j :=
  evalInt_piToIntegralAdeles v _

theorem U_adelic_apply_val (i j : Fin (m + m)) (v : HeightOneSpectrum (𝓞 F)) :
    (((D.U_adelic).val i j : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v =
      ((D.U_local v : Matrix _ _ (v.adicCompletionIntegers F)) i j : v.adicCompletion F) :=
  congrArg Subtype.val (D.evalInt_U_adelic v i j)

theorem U_adelic_inv_apply_val (i j : Fin (m + m)) (v : HeightOneSpectrum (𝓞 F)) :
    ((((D.U_adelic)⁻¹).val i j : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) v =
      (((D.U_local v)⁻¹).val i j : v.adicCompletion F) :=
  congrArg Subtype.val (D.evalInt_U_adelic_inv v i j)

/-- `U_adelic` viewed in `GL (Fin (m + m)) 𝔸ᶠ[𝓞 F, F]`. -/
def U_adelic_GL_A : GL (Fin (m + m)) 𝔸ᶠ[𝓞 F, F] :=
  Matrix.GeneralLinearGroup.map (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F]) D.U_adelic

@[simp]
theorem U_adelic_GL_A_apply (i j : Fin (m + m)) (v : HeightOneSpectrum (𝓞 F)) :
    ((D.U_adelic_GL_A).val i j) v =
      ((D.U_local v : Matrix _ _ (v.adicCompletionIntegers F)) i j : v.adicCompletion F) :=
  D.U_adelic_apply_val i j v

theorem U_adelic_GL_A_inv_eq :
    (D.U_adelic_GL_A)⁻¹ =
      Matrix.GeneralLinearGroup.map (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F])
        (D.U_adelic)⁻¹ :=
  (map_inv _ _).symm

@[simp]
theorem U_adelic_GL_A_inv_apply (i j : Fin (m + m)) (v : HeightOneSpectrum (𝓞 F)) :
    (((D.U_adelic_GL_A)⁻¹).val i j) v = (((D.U_local v)⁻¹).val i j : v.adicCompletion F) := by
  rw [U_adelic_GL_A_inv_eq]; exact D.U_adelic_inv_apply_val i j v

/-- Residue-field reduction of `U_local v`. -/
def U_res (v : HeightOneSpectrum (𝓞 F)) : GL (Fin (m + m)) (𝓞 F ⧸ v.asIdeal) :=
  Matrix.GeneralLinearGroup.map (resMap v) (D.U_local v)

/-! ### Gram and quadratic splitting over `𝔸ᶠ` -/

theorem U_adelic_gram :
    (D.U_adelic : Matrix (Fin (m + m)) (Fin (m + m)) (integralAdeles (𝓞 F) F))ᵀ *
        D.G.map (Int.castRingHom _) * (D.U_adelic : Matrix _ _ (integralAdeles (𝓞 F) F)) =
      H_mat m (integralAdeles (𝓞 F) F) := by
  refine Matrix.ext fun i j ↦ integralAdeles_ext fun v ↦ ?_
  have hv := congrFun (congrFun (D.hU_gram v) i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, map_sum, map_mul,
    eq_intCast, map_intCast, evalInt_U_adelic] at hv ⊢
  rw [hv]
  simp only [H_mat, Matrix.of_apply]
  split_ifs <;> simp

theorem U_adelic_GL_A_gram :
    (D.U_adelic_GL_A : Matrix (Fin (m + m)) (Fin (m + m)) 𝔸ᶠ[𝓞 F, F])ᵀ *
        D.G.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F]) *
        (D.U_adelic_GL_A : Matrix (Fin (m + m)) (Fin (m + m)) 𝔸ᶠ[𝓞 F, F]) =
      H_mat m 𝔸ᶠ[𝓞 F, F] := by
  let f := algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F]
  have hG : D.G.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F]) = (D.G.map (Int.castRingHom _)).map f := by
    ext i j; simp
  have hH : H_mat m 𝔸ᶠ[𝓞 F, F] = (H_mat m (integralAdeles (𝓞 F) F)).map f := by
    ext i j; simp only [H_mat, Matrix.of_apply, Matrix.map_apply]; split_ifs <;> simp
  rw [hG, hH, ← D.U_adelic_gram, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  rfl

theorem U_adelic_GL_A_quad (x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) :
    Q_mat D.G ((D.U_adelic_GL_A : Matrix (Fin (m + m)) (Fin (m + m)) 𝔸ᶠ[𝓞 F, F]).mulVec x) =
      ∑ j : Fin m, x (Fin.castAdd m j) * x (Fin.natAdd m j) := by
  have h2_unit : IsUnit (2 : 𝔸ᶠ[𝓞 F, F]) := by
    rw [← map_ofNat (algebraMap F 𝔸ᶠ[𝓞 F, F]) 2]
    exact IsUnit.map _ (by norm_num : IsUnit (2 : F))
  refine h2_unit.mul_left_cancel ?_
  rw [two_mul_Q_mat D.G D.hG_symm D.hG_even, B_mat_eq_dot, Matrix.mulVec_mulVec,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, D.U_adelic_GL_A_gram, dotProduct_H_mat_mulVec]

/-! ### `σ` in the adelic splitting coordinates -/

/-- `σ_adelic = U_adelic⁻¹ σ U_adelic ∈ M_{m+m}(Ô)`. -/
def σ_adelic : Matrix (Fin (m + m)) (Fin (m + m)) (integralAdeles (𝓞 F) F) :=
  ((D.U_adelic)⁻¹ : GL (Fin (m + m)) (integralAdeles (𝓞 F) F)).val *
    D.σ.map (Int.castRingHom (integralAdeles (𝓞 F) F)) * (D.U_adelic).val

theorem evalInt_σ_adelic (v : HeightOneSpectrum (𝓞 F)) (i j : Fin (m + m)) :
    evalInt v (D.σ_adelic i j) =
      (((D.U_local v)⁻¹ : GL (Fin (m + m)) (v.adicCompletionIntegers F)).val *
        D.σ.map (Int.castRingHom (v.adicCompletionIntegers F)) * (D.U_local v).val) i j := by
  simp only [σ_adelic, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, eq_intCast,
    map_intCast, evalInt_U_adelic, evalInt_U_adelic_inv]

theorem σ_adelic_block (i j : Fin m) :
    D.σ_adelic (Fin.castAdd m i) (Fin.natAdd m j) = 0 ∧
      D.σ_adelic (Fin.natAdd m i) (Fin.castAdd m j) = 0 :=
  ⟨integralAdeles_ext fun v ↦ by rw [evalInt_σ_adelic, (D.hσ_block v i j).1, map_zero],
   integralAdeles_ext fun v ↦ by rw [evalInt_σ_adelic, (D.hσ_block v i j).2, map_zero]⟩

/-- In `𝔸ᶠ`, `U_GL_A⁻¹ σ U_GL_A` is the image of the integral matrix `σ_adelic`. -/
theorem U_adelic_GL_A_conj_σ :
    ((D.U_adelic_GL_A)⁻¹ : GL (Fin (m + m)) 𝔸ᶠ[𝓞 F, F]) *
        D.σ.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F]) *
        (D.U_adelic_GL_A : Matrix (Fin (m + m)) (Fin (m + m)) 𝔸ᶠ[𝓞 F, F]) =
      D.σ_adelic.map (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F]) := by
  have hσ : D.σ.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F]) =
      (D.σ.map (Int.castRingHom (integralAdeles (𝓞 F) F))).map
        (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F]) := by
    ext i j; simp
  rw [σ_adelic, Matrix.map_mul, Matrix.map_mul, hσ, U_adelic_GL_A_inv_eq]
  rfl

/-- `U_GL_A⁻¹ (σ x)` in block coordinates: first block. -/
theorem U_adelic_GL_A_inv_σ_castAdd (x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) (i : Fin m) :
    ((D.U_adelic_GL_A)⁻¹.val.mulVec ((D.σ.map (Int.castRingHom _)).mulVec x)) (Fin.castAdd m i) =
      ∑ j, (D.σ_adelic (Fin.castAdd m i) (Fin.castAdd m j) : 𝔸ᶠ[𝓞 F, F]) *
        ((D.U_adelic_GL_A)⁻¹.val.mulVec x) (Fin.castAdd m j) := by
  have hx : (D.U_adelic_GL_A)⁻¹.val.mulVec ((D.σ.map (Int.castRingHom _)).mulVec x) =
      (D.σ_adelic.map (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F])).mulVec
        ((D.U_adelic_GL_A)⁻¹.val.mulVec x) := by
    rw [← U_adelic_GL_A_conj_σ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [hx, mulVec_castAdd_of_block _ (fun i j ↦ by
    simp only [Matrix.map_apply, (D.σ_adelic_block i j).1, map_zero])]
  rfl

/-- `U_GL_A⁻¹ (σ x)` in block coordinates: second block. -/
theorem U_adelic_GL_A_inv_σ_natAdd (x : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) (i : Fin m) :
    ((D.U_adelic_GL_A)⁻¹.val.mulVec ((D.σ.map (Int.castRingHom _)).mulVec x)) (Fin.natAdd m i) =
      ∑ j, (D.σ_adelic (Fin.natAdd m i) (Fin.natAdd m j) : 𝔸ᶠ[𝓞 F, F]) *
        ((D.U_adelic_GL_A)⁻¹.val.mulVec x) (Fin.natAdd m j) := by
  have hx : (D.U_adelic_GL_A)⁻¹.val.mulVec ((D.σ.map (Int.castRingHom _)).mulVec x) =
      (D.σ_adelic.map (algebraMap (integralAdeles (𝓞 F) F) 𝔸ᶠ[𝓞 F, F])).mulVec
        ((D.U_adelic_GL_A)⁻¹.val.mulVec x) := by
    rw [← U_adelic_GL_A_conj_σ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [hx, mulVec_natAdd_of_block _ (fun i j ↦ by
    simp only [Matrix.map_apply, (D.σ_adelic_block i j).2, map_zero])]
  rfl

end ThetaLatticeData

end Lib.HilbertModularForms.Silliman.ThetaGeneric
