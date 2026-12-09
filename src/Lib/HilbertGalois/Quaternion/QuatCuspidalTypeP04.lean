module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois.QCT

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma exists_simultaneous_eigenvector (n : ℕ) :
    ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (T : Fin n → (V →ₗ[ℂ] V)), (∀ i j, Commute (T i) (T j)) →
      ∃ (v : V) (μ : Fin n → ℂ), v ≠ 0 ∧ ∀ i, T i v = μ i • v := by
  induction n with
  | zero =>
    intro V _ _ _ _ _ _
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, Fin.elim0, hv, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro V _ _ _ _ T hcomm
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue (T 0)
    let E₀ : Submodule ℂ V := Module.End.eigenspace (T 0) μ₀
    have _ : Nontrivial E₀ := Submodule.nontrivial_iff_ne_bot.mpr hμ₀
    have hpres (i : Fin n) (x : V) (hx : x ∈ E₀) : T i.succ x ∈ E₀ := by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      calc T 0 (T i.succ x) = (T 0 * T i.succ) x := rfl
        _ = (T i.succ * T 0) x := by rw [(hcomm 0 i.succ).eq]
        _ = T i.succ (μ₀ • x) := by simp [hx]
        _ = μ₀ • T i.succ x := map_smul _ _ _
    let T' : Fin n → (E₀ →ₗ[ℂ] E₀) := fun i ↦ (T i.succ).restrict (hpres i)
    have hcomm' : ∀ i j, Commute (T' i) (T' j) := fun i j ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
      change (T i.succ * T j.succ) x.1 = (T j.succ * T i.succ) x.1
      rw [(hcomm i.succ j.succ).eq]
    obtain ⟨v, μ', hv0, hTv⟩ := ih T' hcomm'
    refine ⟨v.1, Fin.cons μ₀ μ', Subtype.val_injective.ne hv0, fun i ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [Fin.cons_zero] using (Module.End.mem_eigenspace_iff.mp v.2)
    · have hj := congrArg Subtype.val (hTv j)
      simpa [T', Fin.cons_succ] using hj

lemma symMatrix_diagonal' {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    symMatrix n (Matrix.diagonal fun _ : Fin 2 ↦ c) = c ^ n • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  have hmon : MvPolynomial.monomial (symExp n j) (1 : R) =
      MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
    simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
  have heval : symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.monomial (symExp n j) (1 : R)) =
      MvPolynomial.monomial (symExp n j) (c ^ n) := by
    rw [hmon, map_mul, map_pow, map_pow,
      show symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.X (0 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 0 by simp [symLinHom],
      show symLinHom (Matrix.diagonal fun _ : Fin 2 ↦ c) (MvPolynomial.X (1 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 1 by simp [symLinHom],
      mul_pow, mul_pow,
      show (MvPolynomial.C c ^ (n - j.1) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) *
          (MvPolynomial.C c ^ j.1 * MvPolynomial.X 1 ^ j.1) =
        MvPolynomial.C (c ^ (n - j.1) * c ^ j.1) *
          (MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by
        simp only [map_mul, map_pow]; ring,
      ← pow_add, show n - j.1 + j.1 = n by omega, ← hmon, MvPolynomial.C_mul_monomial, mul_one]
  simp only [symMatrix, heval, MvPolynomial.coeff_monomial, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : j = i
  · subst hij; simp
  · simp [show symExp n j ≠ symExp n i from fun h ↦
      hij (Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)), Ne.symm hij]

omit [IsTotallyReal F] in
lemma weightRep_centerUnitsHom' (D : QuatAlg F) (k : ℕ) (a : Fˣ)
    (v : QuatWeightSpace F (QuatWeight.parallel k)) :
    D.weightRep (QuatWeight.parallel k) (D.centerUnitsHom a) v =
      (∏ τ : InfinitePlace F, (τ.embedding (a : F)) ^ (k - 2)) • v := by
  have hgl (τ : InfinitePlace F) :
      (D.toGL2Complex τ (D.centerUnitsHom a)).val = Matrix.diagonal fun _ : Fin 2 ↦ τ.embedding (a : F) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [QuatAlg.toGL2Complex, QuatAlg.centerUnitsHom, quatMap, quatComplexSplit]
  ext idx
  dsimp [QuatAlg.weightRep, QuatAlg.weightRepOn]
  erw [Matrix.mulVecLin_apply]
  simp only [Matrix.mulVec, dotProduct, hgl, symMatrix_diagonal', Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single idx (fun idx' _ hne ↦ by
    obtain ⟨τ, hτ⟩ := Function.ne_iff.mp hne
    rw [Finset.prod_eq_zero (f := fun x ↦ if idx x = idx' x then x.embedding (a : F) ^ ((QuatWeight.parallel k).k x - 2) else 0)
      (Finset.mem_univ τ) (by simp [Ne.symm hτ]), mul_zero, zero_mul]) (fun h ↦ absurd (Finset.mem_univ idx) h)]
  simp [show ∀ τ, (QuatWeight.parallel k).k τ = k from fun _ ↦ rfl,
    show ∀ τ, (QuatWeight.parallel k).detPow τ = 0 from fun _ ↦ rfl]

end Lib.HilbertGalois.QCT
