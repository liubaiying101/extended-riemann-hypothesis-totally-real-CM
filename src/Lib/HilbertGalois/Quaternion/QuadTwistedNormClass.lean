module

public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar

/-!
# Twisted norm classes of `GL₂(F₀)`, `F₀ = F(√d)`

For `γ ∈ GL₂(F₀)` the twisted norm is `N_σ(γ) = γ · σ(γ)`.

* `quadTwistedNormGL2_twistedConj`: `N_σ(g γ σ(g)⁻¹) = g N_σ(γ) g⁻¹`.
* `quadSigmaGL2_twistedNorm`: `σ(N_σ(γ)) = γ⁻¹ N_σ(γ) γ`.
* `exists_algebraMap_eq_of_quadExtGalAut_eq`: the fixed field of `σ` is `F`.
* `exists_trace_det_twistedNorm`: the trace and determinant of `N_σ(γ)` lie in `F`.
* `exists_conj_twistedNorm_mem_base`: `N_σ(γ)` is `GL₂(F₀)`-conjugate to an element of `GL₂(F)`
  (the existence statement appearing in `quadTwistedEllOrbitalTerm`).
* `exists_conj_companion`: a non-scalar `2 × 2` matrix over a field is conjugate to its companion
  matrix.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms Polynomial
open scoped Matrix

namespace Lib.HilbertGalois

/-- A non-scalar `2 × 2` matrix `M` over a field satisfies `M Q = Q C` with `Q` invertible and `C`
the companion matrix of its characteristic polynomial. -/
theorem exists_conj_companion {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (hM : ¬ (M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1)) :
    ∃ Q : Matrix (Fin 2) (Fin 2) K, Q.det ≠ 0 ∧ M * Q = Q * !![0, -M.det; 1, M.trace] := by
  by_cases hc : M 1 0 = 0
  · by_cases hb : M 0 1 = 0
    · have had : M 0 0 ≠ M 1 1 := fun h ↦ hM ⟨hb, hc, h⟩
      refine ⟨!![1, M 0 0; 1, M 1 1], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]
        intro h; exact had (by linear_combination -h)
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two,
            hb, hc] <;> ring
    · refine ⟨!![0, M 0 1; 1, M 1 1], ?_, ?_⟩
      · rw [Matrix.det_fin_two_of]; simpa using hb
      · ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;>
          ring
  · refine ⟨!![1, M 0 0; 0, M 1 0], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of]; simpa using hc
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;>
        ring

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [NumberField F] in
/-- `σ` is an involution of `GL₂(F₀)`. -/
theorem quadSigmaGL2_involutive {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (g : GL (Fin 2) (quadExtField F d)) : quadSigmaGL2 F d (quadSigmaGL2 F d g) = g :=
  Matrix.GeneralLinearGroup.ext fun i j ↦ quadExtGalAut_sq F hσ (g.1 i j)

omit [NumberField F] in
/-- The twisted norm of a twisted conjugate is the conjugate of the twisted norm. -/
theorem quadTwistedNormGL2_twistedConj {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (g γ : GL (Fin 2) (quadExtField F d)) :
    quadTwistedNormGL2 F d (g * γ * (quadSigmaGL2 F d g)⁻¹) =
      g * quadTwistedNormGL2 F d γ * g⁻¹ := by
  simp only [quadTwistedNormGL2, map_mul, map_inv, quadSigmaGL2_involutive F hσ]
  group

omit [NumberField F] in
/-- `σ(N_σ(γ)) = γ⁻¹ N_σ(γ) γ`. -/
theorem quadSigmaGL2_twistedNorm {d : ℕ}
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (γ : GL (Fin 2) (quadExtField F d)) :
    quadSigmaGL2 F d (quadTwistedNormGL2 F d γ) = γ⁻¹ * quadTwistedNormGL2 F d γ * γ := by
  simp only [quadTwistedNormGL2, map_mul, quadSigmaGL2_involutive F hσ]
  group

/-- The fixed field of `σ` in `F₀ = F(√d)` is `F`. -/
theorem exists_algebraMap_eq_of_quadExtGalAut_eq {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {x : quadExtField F d} (hx : quadExtGalAut F d x = x) :
    ∃ a : F, algebraMap F (quadExtField F d) a = x := by
  let pb : PowerBasis F (quadExtField F d) :=
    IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
  have hdim : pb.dim = 2 := by rw [← pb.finrank, h2]
  obtain ⟨f, hf_deg, hf⟩ := pb.exists_eq_aeval x
  have hf_lt : f.natDegree < 2 := hdim ▸ hf_deg
  have hf_eq : f = C (f.coeff 0) + C (f.coeff 1) * X := by
    ext n; rcases n with _ | _ | n <;> [simp; simp;
      simp [coeff_eq_zero_of_natDegree_lt (show f.natDegree < n + 2 by omega)]]
  have hx_eq : x = algebraMap F (quadExtField F d) (f.coeff 0) +
      algebraMap F (quadExtField F d) (f.coeff 1) * quadExtSqrtMem F d := by
    rw [hf]; conv_lhs => rw [hf_eq]
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]; rfl
  have hσx : quadExtGalAut F d x = algebraMap F (quadExtField F d) (f.coeff 0) -
      algebraMap F (quadExtField F d) (f.coeff 1) * quadExtSqrtMem F d := by
    rw [hx_eq, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, hσ]; ring
  have h0 : algebraMap F (quadExtField F d) (f.coeff 1) * quadExtSqrtMem F d = 0 := by
    have h := hσx.symm.trans (hx.trans hx_eq)
    have h2' : (2 : quadExtField F d) *
        (algebraMap F (quadExtField F d) (f.coeff 1) * quadExtSqrtMem F d) = 0 := by
      linear_combination (-1 : quadExtField F d) * h
    exact (mul_eq_zero.mp h2').resolve_left two_ne_zero
  exact ⟨f.coeff 0, by rw [hx_eq, h0, add_zero]⟩

/-- The trace and determinant of the twisted norm lie in `F`. -/
theorem exists_trace_det_twistedNorm {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (γ : GL (Fin 2) (quadExtField F d)) :
    ∃ t D : F,
      algebraMap F (quadExtField F d) t =
        Matrix.trace (quadTwistedNormGL2 F d γ : Matrix (Fin 2) (Fin 2) (quadExtField F d)) ∧
      algebraMap F (quadExtField F d) D = ((quadTwistedNormGL2 F d γ).det : quadExtField F d) := by
  set N := quadTwistedNormGL2 F d γ with hN
  have hσN := quadSigmaGL2_twistedNorm F hσ γ
  have hentry (i j : Fin 2) : quadExtGalAut F d (N.1 i j) = (γ⁻¹ * N * γ).1 i j := by
    rw [← hσN]; rfl
  have htr : quadExtGalAut F d (Matrix.trace N.1) = Matrix.trace N.1 := by
    rw [Matrix.trace_fin_two, map_add, hentry, hentry, ← Matrix.trace_fin_two]
    change Matrix.trace (γ⁻¹.1 * N.1 * γ.1) = _
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, one_mul]
    exact Matrix.trace_fin_two _
  have hdet : quadExtGalAut F d (N.det : quadExtField F d) = (N.det : quadExtField F d) := by
    have h1 : (quadSigmaGL2 F d N).det = N.det := by
      rw [hσN, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
    have h2' : ((quadSigmaGL2 F d N).det : quadExtField F d) =
        quadExtGalAut F d (N.det : quadExtField F d) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply]
      change ((quadExtGalAut F d).toRingHom.mapMatrix N.1).det = _
      rw [← RingHom.map_det]; rfl
    rw [← h2', h1]
  obtain ⟨t, ht⟩ := exists_algebraMap_eq_of_quadExtGalAut_eq F h2 hσ htr
  obtain ⟨D, hD⟩ := exists_algebraMap_eq_of_quadExtGalAut_eq F h2 hσ hdet
  exact ⟨t, D, ht, hD⟩

/-- **The twisted norm is conjugate into `GL₂(F)`.** -/
theorem exists_conj_twistedNorm_mem_base {d : ℕ}
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (γ : GL (Fin 2) (quadExtField F d)) :
    ∃ (δ_F : GL (Fin 2) F) (h_conj : GL (Fin 2) (quadExtField F d)),
      Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ_F =
        h_conj * quadTwistedNormGL2 F d γ * h_conj⁻¹ := by
  obtain ⟨t, D, ht, hD⟩ := exists_trace_det_twistedNorm F h2 hσ γ
  set N := quadTwistedNormGL2 F d γ with hN
  have hinj := (algebraMap F (quadExtField F d)).injective
  have hdetN : (N.det : quadExtField F d) = N.1.det := Matrix.GeneralLinearGroup.val_det_apply N
  have hD0 : D ≠ 0 := fun h ↦ N.det.ne_zero (by rw [← hD, h, map_zero])
  by_cases hsc : N.1 0 1 = 0 ∧ N.1 1 0 = 0 ∧ N.1 0 0 = N.1 1 1
  · obtain ⟨h01, h10, h00⟩ := hsc
    have h11 : N.1 1 1 = algebraMap F (quadExtField F d) (t / 2) := by
      rw [map_div₀, ht, Matrix.trace_fin_two, h00, map_ofNat]; ring
    have ht0 : t / 2 ≠ 0 := fun h ↦ N.det.ne_zero (by
      rw [hdetN, Matrix.det_fin_two, h01, h00, h11, h, map_zero]; ring)
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![t / 2, 0; 0, t / 2]
      (by rw [Matrix.det_fin_two_of]; simpa using ht0), 1, ?_⟩
    rw [one_mul, inv_one, mul_one]
    refine Matrix.GeneralLinearGroup.ext fun i j ↦ ?_
    rw [Matrix.GeneralLinearGroup.map_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, h01, h10, h00, h11]
  · obtain ⟨Q, hQ, hNQ⟩ := exists_conj_companion N.1 hsc
    let Q' : GL (Fin 2) (quadExtField F d) := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ
    let δ : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -D; 1, t]
      (by rw [Matrix.det_fin_two_of]; simpa using hD0)
    have hC : (Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ :
        Matrix (Fin 2) (Fin 2) (quadExtField F d)) = !![0, -N.1.det; 1, Matrix.trace N.1] := by
      ext i j
      rw [Matrix.GeneralLinearGroup.map_apply]
      fin_cases i <;> fin_cases j <;>
        simp [δ, Matrix.GeneralLinearGroup.mkOfDetNeZero, ht, hD, hdetN]
    have hkey : Q' * Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ =
        N * Q' := Units.ext (by
      change Q * (Matrix.GeneralLinearGroup.map (algebraMap F (quadExtField F d)) δ :
        Matrix (Fin 2) (Fin 2) (quadExtField F d)) = N.1 * Q
      rw [hC, hNQ])
    exact ⟨δ, Q'⁻¹, by rw [inv_inv, mul_assoc, ← hkey, inv_mul_cancel_left]⟩

end Lib.HilbertGalois
