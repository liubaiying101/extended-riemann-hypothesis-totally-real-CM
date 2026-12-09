module

public import Lib.BrumerStark.DyadicRibet.ComplexConstruction
public import Lib.General.Algebra.Determinantal.Main
public import Lib.General.Algebra.Determinantal.RegularLinearForms
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Flat.Basic
import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper7
import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper8

/-!
# Exactness of `C•` over `ℤ` via Segre Cohen–Macaulayness and Buchsbaum–Rim Acyclicity

Exhibits the invertible polynomial change of variables
`R_poly ≃ₐ[ℤ] T₀[V_{u,j}][b₁,...,b_k][b_{v,σ}, b'_{v,σ}]` matching
`Lib.General.Algebra.Determinantal.MultiBlockVar`, and proves `H_q(C•) = 0` for all `q ≥ 1`
using `Lib.General.Algebra.Determinantal.Main` (`genericBarBRComplex_exactAt_of_flat`,
`determinantalQuot_flat_int`, and `koszulComplex_genericLinearForms_exactAt_int`).
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet

section VariableChange

/-- Index type for the auxiliary polynomial variables `T₀` of BS2 eq. (7.7) (`L774–775`):
`ν_i` (`r`), `C_{u, τ}` for `τ ∈ B₀` (`(k+s) × m₀`), `x_{v, σ}` (`∑ m_v`), `a_i` for `i ∉ L`
(`k + m₀`), `c_i` (`r`), and `d_i` (`r`). -/
abbrev AuxVar (sh : MatrixShape) : Type :=
  Fin sh.r ⊕ (Fin (sh.k + sh.s) × Fin sh.m₀) ⊕ ((v : Fin sh.s) × Fin (sh.m v)) ⊕
    (Fin sh.k ⊕ Fin sh.m₀) ⊕ Fin sh.r ⊕ Fin sh.r

/-- Number of auxiliary variables in `T₀`. -/
abbrev nAux (sh : MatrixShape) : ℕ := Fintype.card (AuxVar sh)

/-- The polynomial ring `ℤ[T₀, V_{u,j}, b₁..b_k, {b_{v,σ}, b'_{v,σ}}]` of BS2 eq. (7.7). -/
abbrev MultiBlockPoly (sh : MatrixShape) : Type :=
  MvPolynomial
    (Lib.General.Algebra.Determinantal.MultiBlockVar (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) ℤ

/-- The multi-block Segre ring `S_ℤ = R_poly / ∑_v J'_v` (`BS2` L794–796). -/
abbrev MultiBlockQuot (sh : MatrixShape) : Type :=
  Lib.General.Algebra.Determinantal.MultiBlockSegreRing ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m

/-- **BS2 eq. (7.7) (`L769–775`)**: invertible `ℤ`-algebra equivalence
`R_poly ≃ₐ[ℤ] MultiBlockPoly sh` sending the Type-L variables `(b_{v,σ}, b'_{v,σ})` to the `v`-th
determinantal block, `∑_v J'_v` to `multiBlockDetIdeal`, and each `L_u` to the `u`-th generic
bilinear form `∑_j V_{u,j} b_j`. -/
theorem exists_rPoly_multiBlockEquiv (sh : MatrixShape) :
    ∃ e : RPoly sh ≃ₐ[ℤ] MultiBlockPoly sh,
      (∀ (v : Fin sh.s) (σ : Fin (sh.m v)),
        e (fB sh (sh.colL ⟨v, σ⟩)) =
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (0, σ)⟩))) ∧
        e (fB' sh ⟨v, σ⟩) =
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (1, σ)⟩)))) ∧
      Ideal.map e.toRingHom (⨆ v : Fin sh.s, idealJ'v sh v) =
        Lib.General.Algebra.Determinantal.multiBlockDetIdeal
          ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m ∧
      (∀ u : Fin (sh.k + sh.s),
        Ideal.Quotient.mk
            (Lib.General.Algebra.Determinantal.multiBlockDetIdeal
              ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m)
            (e (LForm sh u)) =
          Lib.General.Algebra.Determinantal.genericLinearForm
            ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m u) := by
  exact ComplexExactnessHelper.exists_rPoly_multiBlockEquiv sh

end VariableChange

section Exactness

/-- **BS2 Prop. 7.13 Step 1a (`L798`)**: each Type-L bar-expanded Buchsbaum–Rim complex
`brFactorC sh v` is exact in all positive degrees (flat base change of universal acyclicity). -/
theorem brFactorC_exactAt (sh : MatrixShape) (v : Fin sh.s) (q : ℕ) :
    (brFactorC sh v).ExactAt (q + 1) := by
  exact ComplexExactnessHelper.brFactorC_exactAt sh v q

/-- **BS2 Prop. 7.13 Step 1b (`L798`)**: the tensor product `brTensorComplexC sh` of all active
Buchsbaum–Rim factors (`m_v ≥ 2`) is exact in all positive degrees over `R_poly`, and its `H₀`
identifies with `MultiBlockQuot sh`. -/
theorem brTensorComplexC_exactAt (sh : MatrixShape) (q : ℕ) :
    (brTensorComplexC sh).ExactAt (q + 1) := by
  exact ComplexExactnessHelper.brTensorComplexC_exactAt sh q

/-- **BS2 Prop. 7.13 (`L790–811`)**: `C• = complexC sh` is exact in all positive degrees over `ℤ`
(combining Step 1 with `Determinantal.koszulComplex_genericLinearForms_exactAt_int`). -/
theorem complexC_exactAt (sh : MatrixShape) (q : ℕ) :
    (complexC sh).ExactAt (q + 1) := by
  exact ComplexExactnessHelper.complexC_exactAt sh q

end Exactness

end Lib.BrumerStark.DyadicRibet
