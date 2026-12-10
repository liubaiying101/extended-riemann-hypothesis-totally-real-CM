module

public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.KempfVanishingHelper1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Division by `x₀` and the evaluation functional on `Symⁿ(std)` (for `KempfVanishing`)

Split off from `KempfVanishing` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

namespace KempfVanishingHelper

noncomputable def divX0 : MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (Fin 2) R where
  toFun p := ∑ d ∈ p.support,
    if 0 < d 0 then MvPolynomial.monomial (d - Finsupp.single 0 1) (p.coeff d) else 0
  map_add' p q := by
    classical
    have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hpq : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hpq (fun d _ hd ↦ by
        have hc : p.coeff d + q.coeff d = 0 := by
          simpa [AddMonoidAlgebra.coeff_add] using MvPolynomial.notMem_support_iff.1 hd
        by_cases h0 : 0 < d 0
        · simp [h0, hc]
        · simp [h0]),
      Finset.sum_subset hp (fun d _ hd ↦ by
        simp [MvPolynomial.notMem_support_iff.1 hd]),
      Finset.sum_subset hq (fun d _ hd ↦ by
        simp [MvPolynomial.notMem_support_iff.1 hd]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h0 : 0 < d 0
    · simp [h0, AddMonoidAlgebra.coeff_add, map_add]
    · simp [h0]
  map_smul' r p := by
    classical
    have hrp : (r • p).support ⊆ p.support := MvPolynomial.support_smul
    rw [Finset.sum_subset hrp (fun d _ hd ↦ by
        have hc : r * p.coeff d = 0 := by
          simpa [AddMonoidAlgebra.coeff_smul, smul_eq_mul] using MvPolynomial.notMem_support_iff.1 hd
        by_cases h0 : 0 < d 0
        · simp [h0, hc]
        · simp [h0]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases h0 : 0 < d 0
    · simp [h0, AddMonoidAlgebra.coeff_smul, MvPolynomial.smul_monomial]
    · simp [h0]

lemma divX0_monomial (d : Fin 2 →₀ ℕ) (c : R) :
    divX0 R (MvPolynomial.monomial d c) =
      if 0 < d 0 then MvPolynomial.monomial (d - Finsupp.single 0 1) c else 0 := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · have hsup : (MvPolynomial.monomial d c).support = {d} := by
      simp [MvPolynomial.support_monomial, hc]
    change ∑ e ∈ (MvPolynomial.monomial d c).support, _ = _
    rw [hsup, Finset.sum_singleton, MvPolynomial.coeff_monomial]; simp

lemma divX0_X_mul (q : MvPolynomial (Fin 2) R) :
    divX0 R (MvPolynomial.X 0 * q) = q := by
  induction q using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂]
  | monomial d c =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, divX0_monomial]
    have h0 : 0 < ((Finsupp.single (0 : Fin 2) (1 : ℕ) + d : Fin 2 →₀ ℕ) 0) := by simp
    simp only [h0, ↓reduceIte]
    congr 2
    exact Finsupp.ext fun i ↦ by fin_cases i <;> simp

lemma divX0_homog {n : ℕ} (hn : 1 ≤ n) {p : MvPolynomial (Fin 2) R}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R n) :
    divX0 R p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R (n - 1) := by
  change ∑ d ∈ p.support, _ ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R (n - 1)
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  split_ifs with h0
  · intro m hm
    simp only [MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with hdm
    · subst hdm
      have hdeg : d.degree = n := by
        rw [Finsupp.degree_eq_weight_one]; exact hp (by simpa using hd)
      have hsum : d 0 + d 1 = n := by
        rw [← hdeg, Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp),
          Fin.sum_univ_two]
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
      simp [Finsupp.tsub_apply]; omega
    · exact (hm rfl).elim
  · exact Submodule.zero_mem _

lemma X_mul_divX0_of_aeval_zero {n : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R n)
    (hev : MvPolynomial.aeval (![0, 1] : Fin 2 → R) p = 0) :
    MvPolynomial.X 0 * divX0 R p = p := by
  have haev : MvPolynomial.aeval (![0, 1] : Fin 2 → R) p = p.coeff (Finsupp.single 1 n) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      Finset.sum_eq_single (Finsupp.single 1 n)]
    · simp
    · intro e he hne
      have hed : e.degree = n := by
        rw [Finsupp.degree_eq_weight_one]; exact hp (by simpa using he)
      have he0 : e 0 ≠ 0 := by
        intro h0e; apply hne
        have hsum : e 0 + e 1 = n := by
          rw [← hed, Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp),
            Fin.sum_univ_two]
        exact Finsupp.ext fun i ↦ by fin_cases i <;> simp [h0e]; omega
      simp [Fin.prod_univ_two, zero_pow he0]
    · intro hns; simp [MvPolynomial.notMem_support_iff.1 hns]
  have h1n : p.coeff (Finsupp.single 1 n) = 0 := haev.symm.trans hev
  conv_rhs => rw [p.as_sum]
  change MvPolynomial.X 0 * ∑ d ∈ p.support, _ = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (by simpa using hd)
  have hsum : d 0 + d 1 = n := by
    rw [← hdeg, Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp),
      Fin.sum_univ_two]
  by_cases h0 : 0 < d 0
  · simp only [h0, ↓reduceIte, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    congr 2; exact Finsupp.ext fun i ↦ by fin_cases i <;> simp; omega
  · exfalso
    have hd1 : d = Finsupp.single 1 n := by
      exact Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega
    exact (MvPolynomial.mem_support_iff.1 hd) (hd1 ▸ h1n)

/-! ### Coordinates on `Sym(std)` for the dual short exact sequence -/

/-- The coordinate `x₀ ∈ Sym(std)`. -/
noncomputable abbrev sdX0 : SymmetricAlgebra R (Std R) :=
  SymmetricAlgebra.ι R (Std R) (Pi.single 0 (1 : R))

/-- The coordinate `x₁ ∈ Sym(std)`. -/
noncomputable abbrev sdX1 : SymmetricAlgebra R (Std R) :=
  SymmetricAlgebra.ι R (Std R) (Pi.single 1 (1 : R))

/-- The identification `Sym(std) ≃ R[X₀, X₁]`. -/
noncomputable abbrev sdEMv := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 2))

lemma sdX0_mem : sdX0 R ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Std R) _

/-- Multiplication by `x₀` as a linear map `Symⁿ⁻¹(std) → Symⁿ(std)`. -/
noncomputable abbrev sdMulX0 (n : ℕ) (hn : 1 ≤ n) : symPowStd R (n - 1) →ₗ[R] symPowStd R n :=
  letI _instStd := stdComodule R
  letI _instSym := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  { toFun y := ⟨sdX0 R * y.1, by
      have hy : y.1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) (n - 1) :=
        TauCeti.Comodule.mem_symmetricPowerSubcomodule.1 y.2
      have h : sdX0 R * y.1 ∈
          TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) (1 + (n - 1)) :=
        SetLike.mul_mem_graded (sdX0_mem R) hy
      rw [show 1 + (n - 1) = n by omega] at h
      exact TauCeti.Comodule.mem_symmetricPowerSubcomodule.2 h⟩
    map_add' _ _ := Subtype.ext (mul_add _ _ _)
    map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _) }

/-- Evaluation at `(x₀, x₁) = (0, 1)` on `Sym(std)`. -/
noncomputable abbrev sdEvAlg : SymmetricAlgebra R (Std R) →ₐ[R] R :=
  (MvPolynomial.aeval (![0, 1] : Fin 2 → R)).comp (sdEMv R).toAlgHom

/-- Evaluation at `(0, 1)` restricted to `Symⁿ(std)`. -/
noncomputable abbrev sdEv (n : ℕ) : symPowStd R n →ₗ[R] R :=
  letI _instStd := stdComodule R
  letI _instSym := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  (sdEvAlg R).toLinearMap.comp
    (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) n).toSubmodule.subtype

/-- The `B`-coaction on `Sym(std)` as an algebra map. -/
noncomputable abbrev sdRhoB :
    SymmetricAlgebra R (Std R) →ₐ[R] SymmetricAlgebra R (Std R) ⊗[R] OB R :=
  letI _instStd := stdComodule R
  (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom).comp
    (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R))

lemma sdEMv_x0 : sdEMv R (sdX0 R) = MvPolynomial.X 0 := by
  let b := Pi.basisFun R (Fin 2)
  let eMv := SymmetricAlgebra.equivMvPolynomial b
  let x0 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 0 (1 : R))
  change eMv x0 = MvPolynomial.X 0
  have hx0b : x0 = SymmetricAlgebra.ι R (Std R) (b 0) :=
    congrArg (SymmetricAlgebra.ι R (Std R)) (Pi.basisFun_apply R (Fin 2) 0).symm
  rw [hx0b, SymmetricAlgebra.equivMvPolynomial_ι b (b 0), b.constr_basis]

lemma sdEMv_x1 : sdEMv R (sdX1 R) = MvPolynomial.X 1 := by
  let b := Pi.basisFun R (Fin 2)
  let eMv := SymmetricAlgebra.equivMvPolynomial b
  let x1 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 1 (1 : R))
  change eMv x1 = MvPolynomial.X 1
  have hx1b : x1 = SymmetricAlgebra.ι R (Std R) (b 1) :=
    congrArg (SymmetricAlgebra.ι R (Std R)) (Pi.basisFun_apply R (Fin 2) 1).symm
  rw [hx1b, SymmetricAlgebra.equivMvPolynomial_ι b (b 1), b.constr_basis]

lemma sdEvAlg_x0 : sdEvAlg R (sdX0 R) = 0 := by
  let b := Pi.basisFun R (Fin 2)
  let eMv := SymmetricAlgebra.equivMvPolynomial b
  let x0 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 0 (1 : R))
  let evAlg : SymmetricAlgebra R (Std R) →ₐ[R] R :=
    (MvPolynomial.aeval (![0, 1] : Fin 2 → R)).comp eMv.toAlgHom
  have hx0_ev : eMv x0 = MvPolynomial.X 0 := sdEMv_x0 R
  change evAlg x0 = 0
  simp [evAlg, hx0_ev]

lemma sdEvAlg_x1 : sdEvAlg R (sdX1 R) = 1 := by
  let b := Pi.basisFun R (Fin 2)
  let eMv := SymmetricAlgebra.equivMvPolynomial b
  let x1 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 1 (1 : R))
  let evAlg : SymmetricAlgebra R (Std R) →ₐ[R] R :=
    (MvPolynomial.aeval (![0, 1] : Fin 2 → R)).comp eMv.toAlgHom
  have hx1_ev : eMv x1 = MvPolynomial.X 1 := sdEMv_x1 R
  change evAlg x1 = 1
  simp [evAlg, hx1_ev]

lemma sdRhoB_x0 : sdRhoB R (sdX0 R) = sdX0 R ⊗ₜ[R] (weightChar R 1 0 : OB R) := by
  let x0 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 0 (1 : R))
  let x1 : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 1 (1 : R))
  let _instStd := stdComodule R
  let _instSym := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let ρB : SymmetricAlgebra R (Std R) →ₐ[R] SymmetricAlgebra R (Std R) ⊗[R] OB R :=
    (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom).comp
      (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R))
  change ρB x0 = x0 ⊗ₜ[R] (weightChar R 1 0 : OB R)
  have hco : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := Std R) (Pi.single 0 (1 : R)) =
      (Pi.single 0 (1 : R) : Std R) ⊗ₜ[R] matEntry R 0 0 +
        (Pi.single 1 (1 : R) : Std R) ⊗ₜ[R] matEntry R 1 0 := by
    rw [TauCeti.GeneralLinear.standardComodule_coact,
      TauCeti.GeneralLinear.standardCoact_apply_basisFun]
    simp [Fin.sum_univ_two, matEntry]
  have hι : (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R)) x0 =
      x0 ⊗ₜ[R] matEntry R 0 0 + x1 ⊗ₜ[R] matEntry R 1 0 := by
    rw [TauCeti.Comodule.symmetricAlgebraCoact_ι, hco, map_add,
      LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
  change Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom
    (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R) x0) = _
  rw [hι, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  change x0 ⊗ₜ[R] borelEntry R 0 0 + x1 ⊗ₜ[R] borelEntry R 1 0 = _
  rw [borelEntry_one_zero, TensorProduct.tmul_zero, add_zero]
  simp [weightChar, borelDiagGroupLike, borelEntry]

lemma sdRhoB_sub (m : ℕ) (y : symPowStd R m) :
    letI _instStd := stdComodule R
    letI _instSym := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
    (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m).toSubmodule.subtype.rTensor (OB R)
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R m))
          (y : (resB R).obj (symPowStd R m))) =
      sdRhoB R y.1 := by
  let _instStd := stdComodule R
  let _instSym := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let ρB : SymmetricAlgebra R (Std R) →ₐ[R] SymmetricAlgebra R (Std R) ⊗[R] OB R :=
    (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom).comp
      (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R))
  change (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m).toSubmodule.subtype.rTensor (OB R)
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R m))
          (y : (resB R).obj (symPowStd R m))) =
      ρB y.1
  let N := TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m
  let inc := N.toSubmodule.subtype
  have hco : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R m))
        (y : (resB R).obj (symPowStd R m)) =
      (gl2ToB R).hom.toLinearMap.lTensor (symPowStd R m)
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := symPowStd R m) y) := by
    rw [resB_coact_apply R (symPowStd R m) y, LinearMap.lTensor_def]
  rw [hco]
  let cy : N.toSubmodule ⊗[R] OGL2 R :=
    TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := symPowStd R m) y
  have hl : (gl2ToB R).hom.toLinearMap.lTensor (SymmetricAlgebra R (Std R)) (inc.rTensor (OGL2 R) cy) =
      inc.rTensor (OB R) ((gl2ToB R).hom.toLinearMap.lTensor N.toSubmodule cy) := by
    induction cy using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul u c => rfl
  change inc.rTensor (OB R) ((gl2ToB R).hom.toLinearMap.lTensor N.toSubmodule cy) = ρB y.1
  rw [← hl]
  have hsub : inc.rTensor (OGL2 R) cy =
      TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R) y.1 := by
    let yN : N := y
    change (SMulMemClass.subtype N).rTensor (OGL2 R)
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := N) yN) = _
    rw [TauCeti.Subcomodule.subtype_rTensor_coact, TauCeti.Comodule.symmetricAlgebra_coact]; rfl
  have hmap (z : SymmetricAlgebra R (Std R) ⊗[R] OGL2 R) :
      (gl2ToB R).hom.toLinearMap.lTensor (SymmetricAlgebra R (Std R)) z =
        Algebra.TensorProduct.map (AlgHom.id R (SymmetricAlgebra R (Std R)))
          (gl2ToB R).hom.toAlgHom z := by
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    | tmul u c => rfl
  rw [hsub, hmap]; rfl

end KempfVanishingHelper

end RationalGL2
