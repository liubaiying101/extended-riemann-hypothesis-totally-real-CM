module

public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper7
import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper3
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Helper part 8 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

lemma splitDeg_sum_id (r d : ℕ) :
    (∑ a : Fin (d + 1), splitDegProj k r d a ≫ splitDegIncl k r d a) =
      𝟙 (matrixCoordDegObj k (r + 1) d) := by
  let eR := splitRingEquiv k r
  ext p
  apply Subtype.ext
  let incA (n : ℕ) : matrixCoordDegObj k r n →ₗ[k] matrixCoordRing k r :=
    SMulMemClass.subtype (matrixCoordDegSubcomodule k k r n)
  let incB (n : ℕ) : matrixCoordDegObj k 1 n →ₗ[k] matrixCoordRing k 1 :=
    SMulMemClass.subtype (matrixCoordDegSubcomodule k k 1 n)
  let prA (n : ℕ) : matrixCoordRing k r →ₗ[k] matrixCoordDegObj k r n := (projDegHom k r n).toLinearMap
  let prB (n : ℕ) : matrixCoordRing k 1 →ₗ[k] matrixCoordDegObj k 1 n := (projDegHom k 1 n).toLinearMap
  let p0 : matrixCoordRing k (r + 1) := p.1
  have hcoe : (((∑ a : Fin (d + 1), splitDegProj k r d a ≫ splitDegIncl k r d a) p).1 : matrixCoordRing k (r + 1)) =
      ∑ a : Fin (d + 1), (splitDegIncl k r d a (splitDegProj k r d a p)).1 := by
    rw [hom_sum_apply]
    exact map_sum (SMulMemClass.subtype (matrixCoordDegSubcomodule k k (r + 1) d))
      (fun a ↦ splitDegIncl k r d a (splitDegProj k r d a p)) Finset.univ
  have hsum_eq : ∑ a : Fin (d + 1), ((splitDegIncl k r d a (splitDegProj k r d a p)).1 : matrixCoordRing k (r + 1)) =
      ∑ a : Fin (d + 1), eR (TensorProduct.map (incA a.1 ∘ₗ prA a.1) (incB (d - a.1) ∘ₗ prB (d - a.1))
        (eR.symm p0)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [splitDegIncl_apply_val, splitDegProj_apply]
    change eR (TensorProduct.map (incA a.1) (incB (d - a.1))
        (TensorProduct.map (prA a.1) (prB (d - a.1)) (eR.symm p0))) = _
    rw [← LinearMap.comp_apply, TensorProduct.map_comp]
  have hsplit_mon : ∀ (s : (Fin (r + 1) × Fin 2 × Fin 2) →₀ ℕ) (c : k),
      s.degree = d →
      ∑ a : Fin (d + 1), eR (TensorProduct.map (incA a.1 ∘ₗ prA a.1) (incB (d - a.1) ∘ₗ prB (d - a.1))
        (eR.symm (MvPolynomial.monomial s c))) = MvPolynomial.monomial s c := by
    intro s c hs
    have hmon_tmul : ∃ (s₁ : (Fin r × Fin 2 × Fin 2) →₀ ℕ) (s₂ : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ),
        s₁.degree + s₂.degree = d ∧
        eR.symm (MvPolynomial.monomial s c) = MvPolynomial.monomial s₁ c ⊗ₜ[k] MvPolynomial.monomial s₂ 1 := by
      rw [MvPolynomial.monomial_eq]
      have hprod : ∃ (s₁ : (Fin r × Fin 2 × Fin 2) →₀ ℕ) (s₂ : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ),
          s₁.degree + s₂.degree = s.degree ∧
          eR.symm (s.prod fun v e ↦ MvPolynomial.X v ^ e) =
            MvPolynomial.monomial s₁ 1 ⊗ₜ[k] MvPolynomial.monomial s₂ 1 := by
        clear hs
        induction s using Finsupp.induction with
        | zero => exact ⟨0, 0, by simp, by simp [Algebra.TensorProduct.one_def]⟩
        | single_add v e s hv he ih =>
          obtain ⟨s₁, s₂, hdeg, hprod⟩ := ih
          simp only [Finsupp.degree_eq_weight_one, map_add]
          simp only [← Finsupp.degree_eq_weight_one, Finsupp.degree_single]
          rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
          simp only [Finsupp.prod_single_index, pow_zero]
          rw [map_mul, map_pow, hprod]
          cases hv' : splitVarEquiv r v with
          | inl w =>
            have hx : eR.symm (MvPolynomial.X v) = MvPolynomial.X w ⊗ₜ[k] (1 : matrixCoordRing k 1) := by
              simp [eR, splitRingEquiv, hv']
            refine ⟨Finsupp.single w e + s₁, s₂, by
              simp only [Finsupp.degree_eq_weight_one, map_add]
              simp only [← Finsupp.degree_eq_weight_one, Finsupp.degree_single]; omega, ?_⟩
            rw [hx, Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            congr 1
            rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial, one_mul,
              Finsupp.smul_single, smul_eq_mul, mul_one]
          | inr w =>
            have hx : eR.symm (MvPolynomial.X v) = (1 : matrixCoordRing k r) ⊗ₜ[k] MvPolynomial.X w := by
              simp [eR, splitRingEquiv, hv']
            refine ⟨s₁, Finsupp.single w e + s₂, by
              simp only [Finsupp.degree_eq_weight_one, map_add]
              simp only [← Finsupp.degree_eq_weight_one, Finsupp.degree_single]; omega, ?_⟩
            rw [hx, Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            congr 1
            rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul_monomial, one_mul,
              Finsupp.smul_single, smul_eq_mul, mul_one]
      obtain ⟨s₁, s₂, hdeg, hprod⟩ := hprod
      refine ⟨s₁, s₂, hs ▸ hdeg, ?_⟩
      rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, hprod,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, TensorProduct.smul_tmul',
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    obtain ⟨s₁, s₂, hdeg, hsymm⟩ := hmon_tmul
    have ha₀ : s₁.degree < d + 1 := Nat.lt_succ_of_le (by omega)
    let a₀ : Fin (d + 1) := ⟨s₁.degree, ha₀⟩
    rw [Finset.sum_eq_single a₀]
    · rw [hsymm, TensorProduct.map_tmul]
      have hm₁ : (MvPolynomial.monomial s₁ c).IsHomogeneous a₀.1 :=
        (MvPolynomial.isHomogeneous_monomial c (by rfl) : (MvPolynomial.monomial s₁ c).IsHomogeneous a₀.1)
      have hm₂ : (MvPolynomial.monomial s₂ (1 : k)).IsHomogeneous (d - a₀.1) :=
        MvPolynomial.isHomogeneous_monomial (1 : k) (show s₂.degree = d - a₀.1 by change s₂.degree = d - s₁.degree; omega)
      have hl1 : (incA a₀.1 ∘ₗ prA a₀.1) (MvPolynomial.monomial s₁ c) = MvPolynomial.monomial s₁ c := by
        change MvPolynomial.homogeneousComponent a₀.1 (MvPolynomial.monomial s₁ c) = MvPolynomial.monomial s₁ c
        rw [MvPolynomial.homogeneousComponent_of_mem hm₁]
        exact ite_eq_left rfl
      have hl2 : (incB (d - a₀.1) ∘ₗ prB (d - a₀.1)) (MvPolynomial.monomial s₂ (1 : k)) =
          MvPolynomial.monomial s₂ (1 : k) := by
        change MvPolynomial.homogeneousComponent (d - a₀.1) (MvPolynomial.monomial s₂ (1 : k)) =
          MvPolynomial.monomial s₂ (1 : k)
        rw [MvPolynomial.homogeneousComponent_of_mem hm₂]
        exact ite_eq_left rfl
      rw [hl1, hl2, ← hsymm, eR.apply_symm_apply]
    · intro a _ ha
      rw [hsymm, TensorProduct.map_tmul]
      have hne : s₁.degree ≠ a.1 := fun h ↦ ha (Fin.ext h.symm)
      have hm₁ : (MvPolynomial.monomial s₁ c).IsHomogeneous s₁.degree :=
        (MvPolynomial.isHomogeneous_monomial c (by rfl) : (MvPolynomial.monomial s₁ c).IsHomogeneous s₁.degree)
      have hl1 : (incA a.1 ∘ₗ prA a.1) (MvPolynomial.monomial s₁ c) = 0 := by
        change MvPolynomial.homogeneousComponent a.1 (MvPolynomial.monomial s₁ c) = 0
        rw [MvPolynomial.homogeneousComponent_of_mem hm₁]
        exact ite_eq_right hne.symm
      rw [hl1, TensorProduct.zero_tmul, map_zero]
    · intro ha₀'; exact absurd (Finset.mem_univ a₀) ha₀'
  have hlhs : ∑ a : Fin (d + 1), eR (TensorProduct.map (incA a.1 ∘ₗ prA a.1)
        (incB (d - a.1) ∘ₗ prB (d - a.1)) (eR.symm p0)) =
      ∑ s ∈ p0.support, ∑ a : Fin (d + 1), eR (TensorProduct.map (incA a.1 ∘ₗ prA a.1)
        (incB (d - a.1) ∘ₗ prB (d - a.1)) (eR.symm (MvPolynomial.monomial s (p0.coeff s)))) := by
    refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) Finset.sum_comm
    conv_lhs => rw [p0.as_sum]
    rw [map_sum, map_sum, map_sum]
  change (((∑ a : Fin (d + 1), splitDegProj k r d a ≫ splitDegIncl k r d a) p).1 : matrixCoordRing k (r + 1)) = p0
  rw [hcoe, hsum_eq, hlhs]
  conv_rhs => rw [p0.as_sum]
  refine Finset.sum_congr rfl fun s hs ↦ hsplit_mon s (p0.coeff s) ?_
  have hdeg := (MvPolynomial.mem_homogeneousSubmodule (σ := Fin (r + 1) × Fin 2 × Fin 2)
    (R := k) d p0).mp p.2 (MvPolynomial.mem_support_iff.mp hs)
  rw [Finsupp.degree_eq_weight_one]
  exact hdeg

end

end MatrixDetQuotientHelper

end RationalGL2
