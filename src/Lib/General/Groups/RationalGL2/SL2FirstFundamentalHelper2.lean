module

public import Lib.General.Groups.RationalGL2.SL2FirstFundamentalHelper1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Helper part 2 for `SL2FirstFundamental`
-/

@[expose] public section

namespace RationalGL2

namespace SL2FirstFundamentalHelper

universe u

section

variable (k : Type u) [Field k] [Infinite k]

/-- **Characteristic-free `SL₂` First Fundamental Theorem**: over any infinite field `k`
(including `char k = 2`), every `SL₂(k)`-invariant polynomial in `m` vectors lies in
`bracketSubalgebra k m`. -/
theorem sl2_fft_vectors (m : ℕ) {f : vecCoordRing k m}
    (hf : ∀ g : Matrix.SpecialLinearGroup (Fin 2) k, sl2Act k g f = f) :
    f ∈ bracketSubalgebra k m := by
  by_cases hm : 2 ≤ m
  · obtain ⟨N, hN⟩ := exists_pow_p01_mul_mem_bracketSubalgebra k hm hf
    induction N with
    | zero => simpa using hN
    | succ n ih =>
      apply ih; apply mem_bracketSubalgebra_of_mul_p01_mem k hm
      simpa [pow_succ', mul_assoc] using hN
  · interval_cases m
    · have hfC : f = MvPolynomial.C (f.coeff 0) := by
        apply MvPolynomial.ext; intro μ
        have hμ : μ = 0 := Subsingleton.elim _ _; subst hμ; simp
      rw [hfC]; exact Subalgebra.algebraMap_mem _ _
    · let c0 : k := MvPolynomial.eval (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then 1 else 0) f
      have hfC : f = MvPolynomial.C c0 := by
        rw [← sub_eq_zero]
        let e : Fin 1 × Fin 2 ≃ Fin 2 :=
          { toFun := Prod.snd, invFun := fun j ↦ (0, j),
            left_inv := fun ⟨a, j⟩ ↦ by fin_cases a; rfl, right_inv := fun _ ↦ rfl }
        let P : MvPolynomial (Fin 2) k := MvPolynomial.rename e (f - MvPolynomial.C c0)
        have hP : P = 0 := by
          apply mvPolynomial_eq_zero_of_eval_eq_zero_infinite k
            (fun i : Fin 2 ↦ match i with | 0 => Set.univ \ {0} | 1 => Set.univ)
            (fun i ↦ by
              fin_cases i
              · exact Set.infinite_univ.sdiff (Set.finite_singleton 0)
              · exact Set.infinite_univ)
          intro x hx
          have hx0 : x 0 ≠ 0 := by simpa using hx 0
          let gMat : Matrix (Fin 2) (Fin 2) k := !![(x 0)⁻¹, -x 1; 0, x 0]
          have hgdet : gMat.det = 1 := by simp [gMat, Matrix.det_fin_two, inv_mul_cancel₀ hx0]
          let g : Matrix.SpecialLinearGroup (Fin 2) k := ⟨gMat, hgdet⟩
          have hfg := congr_arg (MvPolynomial.eval (fun p : Fin 1 × Fin 2 ↦ x (e p))) (hf g)
          have hcomp : (MvPolynomial.aeval (fun p : Fin 1 × Fin 2 ↦ x (e p))).comp (sl2Act k g) =
              MvPolynomial.aeval (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then 1 else 0) := by
            apply MvPolynomial.algHom_ext
            rintro ⟨a, j⟩
            fin_cases a; fin_cases j
            · simp [sl2Act, e, g, gMat, Fin.sum_univ_two, hx0]
            · simp [sl2Act, e, g, gMat, Fin.sum_univ_two]; ring
          have hlhs : MvPolynomial.eval (fun p : Fin 1 × Fin 2 ↦ x (e p)) (sl2Act k g f) = c0 := by
            have hc := AlgHom.congr_fun hcomp f
            simpa [c0, MvPolynomial.coe_aeval_eq_eval] using hc
          rw [hlhs] at hfg
          simp [P, MvPolynomial.eval_rename, Function.comp_def, ← hfg]
        exact (MvPolynomial.rename_injective e e.injective) (by simpa [P] using hP)
      rw [hfC]; exact Subalgebra.algebraMap_mem _ _

end

end SL2FirstFundamentalHelper

end RationalGL2
