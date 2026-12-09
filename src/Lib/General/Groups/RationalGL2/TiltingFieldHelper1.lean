module

public import Lib.General.Groups.RationalGL2.BorelFiniteGen
public import Lib.General.Groups.RationalGL2.ExtCohomology
public import Lib.General.Groups.RationalGL2.GoodFiltrationAny
public import Lib.General.Groups.RationalGL2.InductionCofree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Lib.General.Groups.RationalGL2.GL2Monoidal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# The `Sym²(std) ⊗ det⁻¹` pairing (helpers for `TiltingFieldHelpers`)

Split off from `TiltingFieldHelpers` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

namespace TiltingFieldHelper

section FieldLevelHelpers

lemma finite_degree_eq (n : ℕ) : Finite {d : Fin 2 →₀ ℕ // d.degree = n} := by
  have hsum : ∀ d : {d : Fin 2 →₀ ℕ // d.degree = n}, d.1 0 + d.1 1 = n := fun d ↦ by
    simpa [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _), Fin.sum_univ_two] using d.2
  refine Finite.of_injective (f := fun d : {d : Fin 2 →₀ ℕ // d.degree = n} ↦
    ((⟨d.1 0, Nat.lt_succ_of_le (by have := hsum d; omega)⟩,
      ⟨d.1 1, Nat.lt_succ_of_le (by have := hsum d; omega)⟩) : Fin (n + 1) × Fin (n + 1)))
    fun a b hab ↦ Subtype.ext (Finsupp.ext fun i ↦ by
      fin_cases i; exact congrArg (fun p ↦ p.1.val) hab; exact congrArg (fun p ↦ p.2.val) hab)

lemma symPowStdBasis_val (k : Type u) [Field k] (n : ℕ)
    (d : {d : Fin 2 →₀ ℕ // d.degree = n}) :
    let _ := stdComodule k; let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (Std k)
    ((symPowStdBasis k n d : TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n).1 :
        SymmetricAlgebra k (Std k)) =
      SymmetricAlgebra.ι k (Std k) (Pi.single 0 (1 : k)) ^ (d.1 0) *
        SymmetricAlgebra.ι k (Std k) (Pi.single 1 (1 : k)) ^ (d.1 1) := by
  let _ := stdComodule k; let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (Std k)
  let eMv := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun k (Fin 2))
  apply eMv.injective
  let p : TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n := symPowStdBasis k n d
  have hp_hom : eMv p.1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k n := by
    rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial k (Std k)
      (Pi.basisFun k (Fin 2)) n]
    exact ⟨p.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp p.2, rfl⟩
  have hrep : symPowStdEquivFinsupp k n (symPowStdBasis k n d) = Finsupp.single d 1 := by
    simp [symPowStdBasis]
  have hd_eq : Finsupp.single 0 (d.1 0) + Finsupp.single 1 (d.1 1) = d.1 := by
    ext i; fin_cases i <;> simp
  have hR : eMv (SymmetricAlgebra.ι k (Std k) (Pi.single 0 (1 : k)) ^ (d.1 0) *
      SymmetricAlgebra.ι k (Std k) (Pi.single 1 (1 : k)) ^ (d.1 1)) =
      MvPolynomial.monomial d.1 (1 : k) := by
    rw [map_mul, map_pow, map_pow,
      show eMv (SymmetricAlgebra.ι k (Std k) (Pi.single 0 (1 : k))) = MvPolynomial.X 0 by simp [eMv],
      show eMv (SymmetricAlgebra.ι k (Std k) (Pi.single 1 (1 : k))) = MvPolynomial.X 1 by simp [eMv],
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, hd_eq]
  change eMv p.1 = _; rw [hR]; ext m; rw [MvPolynomial.coeff_monomial]
  by_cases hm : m.degree = n
  · change (symPowStdEquivFinsupp k n (symPowStdBasis k n d)) ⟨m, hm⟩ = _
    rw [hrep, Finsupp.single_apply]
    by_cases hdm : d.1 = m
    · have : d = ⟨m, hm⟩ := Subtype.ext hdm; simp [this]
    · have : d ≠ ⟨m, hm⟩ := fun h ↦ hdm (congrArg Subtype.val h); simp [this, hdm]
  · have h0 : (eMv p.1).coeff m = 0 := by
      by_contra hnz
      have hw := (MvPolynomial.mem_homogeneousSubmodule n (eMv p.1)).mp hp_hom hnz
      exact hm ((by rw [Finsupp.degree_eq_weight_one]; exact hw : m.degree = n))
    have hdm : d.1 ≠ m := fun h ↦ hm (h ▸ d.2)
    rw [h0]; simp [hdm]

noncomputable def deg2List : Fin 3 → {d : Fin 2 →₀ ℕ // d.degree = 2}
  | 0 => ⟨Finsupp.single 0 2, by simp⟩
  | 1 => ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by
      rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp), Fin.sum_univ_two]; simp⟩
  | 2 => ⟨Finsupp.single 1 2, by simp⟩

lemma deg2List_injective : Function.Injective deg2List := by
  intro i j h; have hv := congrArg Subtype.val h
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; exact absurd (DFunLike.congr_fun hv 0) (by simp [deg2List]))

lemma symPow2_expand (k : Type u) [Field k] (p : symPowStd k 2) :
    p = ∑ i : Fin 3,
      (symPowStdBasis k 2).repr p (deg2List i) • symPowStdBasis k 2 (deg2List i) := by
  let _ := finite_degree_eq 2; let _ := Fintype.ofFinite {d : Fin 2 →₀ ℕ // d.degree = 2}
  have huniv : (Finset.univ : Finset {d : Fin 2 →₀ ℕ // d.degree = 2}) =
      Finset.image deg2List Finset.univ := by
    ext d; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
    have hsum : d.1 0 + d.1 1 = 2 := by
      simpa [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _), Fin.sum_univ_two] using d.2
    rcases (by omega : d.1 0 = 2 ∧ d.1 1 = 0 ∨ d.1 0 = 1 ∧ d.1 1 = 1 ∨ d.1 0 = 0 ∧ d.1 1 = 2) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨0, Subtype.ext (by ext i; fin_cases i <;> simp [deg2List, h0, h1])⟩
    · exact ⟨1, Subtype.ext (by ext i; fin_cases i <;> simp [deg2List, h0, h1])⟩
    · exact ⟨2, Subtype.ext (by ext i; fin_cases i <;> simp [deg2List, h0, h1])⟩
  conv_lhs => rw [← (symPowStdBasis k 2).sum_repr p]
  change ∑ d : {d : Fin 2 →₀ ℕ // d.degree = 2}, _ = _
  rw [huniv, Finset.sum_image (fun x _ y _ h ↦ deg2List_injective h)]

noncomputable def symPow2Form (k : Type u) [Field k] :
    (tensorGL2 k (symPowStd k 2) (detPowModule k (-1)) ⊗[k]
      tensorGL2 k (symPowStd k 2) (detPowModule k (-1))) →ₗ[k] trivialGL2 k :=
  let c (p : symPowStd k 2) (i : Fin 3) : k := (symPowStdBasis k 2).repr p (deg2List i)
  let form : symPowStd k 2 →ₗ[k] symPowStd k 2 →ₗ[k] k :=
    LinearMap.mk₂ k (fun p q ↦ 2 * c p 0 * c q 2 - c p 1 * c q 1 + 2 * c p 2 * c q 0)
      (fun _ _ _ ↦ by simp only [c, map_add, Finsupp.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [c, map_smul, Finsupp.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [c, map_add, Finsupp.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [c, map_smul, Finsupp.smul_apply, smul_eq_mul]; ring)
  (TensorProduct.lift form).comp
    (TensorProduct.map (TensorProduct.rid k (symPowStd k 2)).toLinearMap
      (TensorProduct.rid k (symPowStd k 2)).toLinearMap)

lemma symPow2Form_b_b (k : Type u) [Field k] (i j : Fin 3) :
    (symPow2Form k (((symPowStdBasis k 2 (deg2List i) ⊗ₜ[k] ((1 : k) : detPowModule k (-1)) :
        tensorGL2 k (symPowStd k 2) (detPowModule k (-1))) ⊗ₜ[k]
      (symPowStdBasis k 2 (deg2List j) ⊗ₜ[k] ((1 : k) : detPowModule k (-1)) :
        tensorGL2 k (symPowStd k 2) (detPowModule k (-1))))) : k) =
      ![![(0 : k), 0, 2], ![0, -1, 0], ![2, 0, 0]] i j := by
  have hc (u v : Fin 3) :
      (symPowStdBasis k 2).repr (symPowStdBasis k 2 (deg2List u)) (deg2List v) =
        if u = v then 1 else 0 := by
    simp only [Module.Basis.repr_self, Finsupp.single_apply, deg2List_injective.eq_iff]
  have hval : (symPow2Form k (((symPowStdBasis k 2 (deg2List i) ⊗ₜ[k] ((1 : k) : detPowModule k (-1)) :
        tensorGL2 k (symPowStd k 2) (detPowModule k (-1))) ⊗ₜ[k]
      (symPowStdBasis k 2 (deg2List j) ⊗ₜ[k] ((1 : k) : detPowModule k (-1)) :
        tensorGL2 k (symPowStd k 2) (detPowModule k (-1))))) : k) =
      2 * (symPowStdBasis k 2).repr ((1 : k) • symPowStdBasis k 2 (deg2List i)) (deg2List 0) *
          (symPowStdBasis k 2).repr ((1 : k) • symPowStdBasis k 2 (deg2List j)) (deg2List 2) -
        (symPowStdBasis k 2).repr ((1 : k) • symPowStdBasis k 2 (deg2List i)) (deg2List 1) *
          (symPowStdBasis k 2).repr ((1 : k) • symPowStdBasis k 2 (deg2List j)) (deg2List 1) +
      2 * (symPowStdBasis k 2).repr ((1 : k) • symPowStdBasis k 2 (deg2List i)) (deg2List 2) *
          (symPowStdBasis k 2).repr ((1 : k) • symPowStdBasis k 2 (deg2List j)) (deg2List 0) := rfl
  rw [hval]; simp only [one_smul, hc]
  fin_cases i <;> fin_cases j <;> simp <;> rfl

lemma symPow2DetInvPairing_map_coact (k : Type u) [Field k] :
    let P := tensorGL2 k (symPowStd k 2) (detPowModule k (-1))
    let _ := (tensorGL2 k P P).instComodule
    let _ := (trivialGL2 k).instComodule
    TensorProduct.map (symPow2Form k) LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k P P) =
      TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k) ∘ₗ symPow2Form k := by
  let _ := stdComodule k; let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (Std k)
  let P := tensorGL2 k (symPowStd k 2) (detPowModule k (-1))
  let oneD : detPowModule k (-1) := (1 : k)
  let B₀ := symPowStdBasis k 2
  let b (i : Fin 3) : symPowStd k 2 := B₀ (deg2List i)
  let B := symPow2Form k
  have hBe (i j : Fin 3) :
      (B ((b i ⊗ₜ[k] oneD : P) ⊗ₜ[k] (b j ⊗ₜ[k] oneD : P)) : k) =
        ![![(0 : k), 0, 2], ![0, -1, 0], ![2, 0, 0]] i j := symPow2Form_b_b k i j
  let ρ := TauCeti.Comodule.symmetricAlgebraCoact k (OGL2 k) (Std k)
  let m00 := matEntry k 0 0; let m01 := matEntry k 0 1
  let m10 := matEntry k 1 0; let m11 := matEntry k 1 1
  let dInv : OGL2 k := ((detGroupLike k ^ (-1 : ℤ) : GroupLike k (OGL2 k)) : OGL2 k)
  let x₀ := SymmetricAlgebra.ι k (Std k) (Pi.single 0 (1 : k))
  let x₁ := SymmetricAlgebra.ι k (Std k) (Pi.single 1 (1 : k))
  have hρ0 : ρ x₀ = x₀ ⊗ₜ[k] m00 + x₁ ⊗ₜ[k] m10 := by
    simp only [ρ, x₀, x₁, m00, m10, TauCeti.Comodule.symmetricAlgebraCoact_ι,
      TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun,
      Fin.sum_univ_two, map_add, LinearMap.rTensor_tmul, ← TauCeti.GeneralLinear.genericMatrix_apply]; rfl
  have hρ1 : ρ x₁ = x₀ ⊗ₜ[k] m01 + x₁ ⊗ₜ[k] m11 := by
    simp only [ρ, x₀, x₁, m01, m11, TauCeti.Comodule.symmetricAlgebraCoact_ι,
      TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun,
      Fin.sum_univ_two, map_add, LinearMap.rTensor_tmul, ← TauCeti.GeneralLinear.genericMatrix_apply]; rfl
  have hb_val (i : Fin 3) :
      ((b i : TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) 2).1 :
          SymmetricAlgebra k (Std k)) = ![x₀ * x₀, x₀ * x₁, x₁ * x₁] i := by
    have hv := symPowStdBasis_val k 2 (deg2List i)
    fin_cases i <;> simpa [b, B₀, deg2List, x₀, x₁, sq] using hv
  have hco_b (i : Fin 3) :
      TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := symPowStd k 2) (b i) =
        ∑ r : Fin 3, b r ⊗ₜ[k] (![![m00 ^ 2, 2 * m00 * m10, m10 ^ 2],
          ![m00 * m01, m00 * m11 + m01 * m10, m10 * m11],
          ![m01 ^ 2, 2 * m01 * m11, m11 ^ 2]] i r) := by
    apply Module.Flat.rTensor_preserves_injective_linearMap
      (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) 2))
      Subtype.val_injective
    let bi' : TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) 2 := b i
    let br' (r : Fin 3) : TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) 2 := b r
    have hsub : (SMulMemClass.subtype _).rTensor (OGL2 k)
        (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := symPowStd k 2) (b i)) = ρ bi'.1 := by
      change (SMulMemClass.subtype _).rTensor (OGL2 k)
        (TauCeti.Comodule.coact (R := k) (C := OGL2 k)
          (M := TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) 2) bi') = _
      rw [TauCeti.Subcomodule.subtype_rTensor_coact, TauCeti.ComoduleCat.of_coact,
        TauCeti.Comodule.symmetricAlgebra_coact]; rfl
    rw [hsub]
    change ρ bi'.1 = (SMulMemClass.subtype _).rTensor (OGL2 k) (∑ r : Fin 3, br' r ⊗ₜ[k] _)
    rw [map_sum, show bi'.1 = ![x₀ * x₀, x₀ * x₁, x₁ * x₁] i from hb_val i]
    simp_rw [LinearMap.rTensor_tmul, SMulMemClass.subtype_apply,
      show ∀ r, (br' r).1 = ![x₀ * x₀, x₀ * x₁, x₁ * x₁] r from hb_val, Fin.sum_univ_three]
    have hx_mul : x₁ * x₀ = x₀ * x₁ := mul_comm x₁ x₀
    fin_cases i
    · change ρ (x₀ * x₀) = _; rw [map_mul, hρ0, add_mul, mul_add, mul_add]; dsimp
      simp only [hx_mul, two_mul, add_mul, TensorProduct.tmul_add, sq, mul_comm m10 m00]; abel
    · change ρ (x₀ * x₁) = _; rw [map_mul, hρ0, hρ1, add_mul, mul_add, mul_add]; dsimp
      simp only [hx_mul, mul_comm m10 m01, TensorProduct.tmul_add]; abel
    · change ρ (x₁ * x₁) = _; rw [map_mul, hρ1, add_mul, mul_add, mul_add]; dsimp
      simp only [hx_mul, two_mul, add_mul, TensorProduct.tmul_add, sq, mul_comm m11 m01,
        Matrix.cons_val_zero, Matrix.cons_val_one]; abel
  have hd_inv : (m00 * m11 - m01 * m10) * dInv = 1 := by
    have hd : m00 * m11 - m01 * m10 = (detGroupLike k : OGL2 k) := by
      rw [detGroupLike, ← TauCeti.GeneralLinear.det_genericMatrix, Matrix.det_fin_two]; rfl
    rw [hd]; dsimp only [dInv]; rw [zpow_neg_one, ← GroupLike.val_mul, mul_inv_cancel, GroupLike.val_one]
  let Φ₀ : (symPowStd k 2 ⊗[k] detPowModule k (-1)) →ₗ[k]
      (symPowStd k 2 ⊗[k] detPowModule k (-1)) →ₗ[k] (trivialGL2 k ⊗[k] OGL2 k) :=
    TensorProduct.curry (TensorProduct.map B LinearMap.id ∘ₗ
      TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k P P))
  let Ψ₀ : (symPowStd k 2 ⊗[k] detPowModule k (-1)) →ₗ[k]
      (symPowStd k 2 ⊗[k] detPowModule k (-1)) →ₗ[k] (trivialGL2 k ⊗[k] OGL2 k) :=
    TensorProduct.curry (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k) ∘ₗ B)
  have hΦΨ : Φ₀ = Ψ₀ := by
    refine TensorProduct.ext' fun p r₁ ↦ TensorProduct.ext' fun q r₂ ↦ ?_
    let r₁' : k := r₁; let r₂' : k := r₂
    have hp : (p ⊗ₜ[k] r₁ : symPowStd k 2 ⊗[k] detPowModule k (-1)) =
        r₁' • (p ⊗ₜ[k] oneD : symPowStd k 2 ⊗[k] detPowModule k (-1)) := by
      rw [show r₁ = r₁' • oneD from ((smul_eq_mul r₁' (1 : k)).trans (mul_one r₁')).symm,
        TensorProduct.tmul_smul]
    have hq : (q ⊗ₜ[k] r₂ : symPowStd k 2 ⊗[k] detPowModule k (-1)) =
        r₂' • (q ⊗ₜ[k] oneD : symPowStd k 2 ⊗[k] detPowModule k (-1)) := by
      rw [show r₂ = r₂' • oneD from ((smul_eq_mul r₂' (1 : k)).trans (mul_one r₂')).symm,
        TensorProduct.tmul_smul]
    simp only [hp, hq, map_smul, LinearMap.smul_apply]
    congr 2
    have hp_sum : (p ⊗ₜ[k] oneD : symPowStd k 2 ⊗[k] detPowModule k (-1)) = ∑ i : Fin 3,
        (symPowStdBasis k 2).repr p (deg2List i) •
          (b i ⊗ₜ[k] oneD : symPowStd k 2 ⊗[k] detPowModule k (-1)) := by
      conv_lhs => rw [symPow2_expand k p]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun i _ ↦ TensorProduct.smul_tmul' _ _ oneD
    have hq_sum : (q ⊗ₜ[k] oneD : symPowStd k 2 ⊗[k] detPowModule k (-1)) = ∑ j : Fin 3,
        (symPowStdBasis k 2).repr q (deg2List j) •
          (b j ⊗ₜ[k] oneD : symPowStd k 2 ⊗[k] detPowModule k (-1)) := by
      conv_lhs => rw [symPow2_expand k q]
      rw [TensorProduct.sum_tmul]
      exact Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul' _ _ oneD
    simp only [hp_sum, hq_sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    let bu (u : Fin 3) : P := b u ⊗ₜ[k] oneD
    change (TensorProduct.map B LinearMap.id)
        (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k P P)
          (bu i ⊗ₜ[k] bu j)) =
      TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := trivialGL2 k)
        (B (bu i ⊗ₜ[k] bu j))
    have hco_P (u : Fin 3) : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := P) (bu u) =
        ∑ r : Fin 3, bu r ⊗ₜ[k] ((![![m00 ^ 2, 2 * m00 * m10, m10 ^ 2],
          ![m00 * m01, m00 * m11 + m01 * m10, m10 * m11],
          ![m01 ^ 2, 2 * m01 * m11, m11 ^ 2]] u r) * dInv) := by
      have hco1 : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := detPowModule k (-1)) oneD =
          oneD ⊗ₜ[k] dInv := by
        dsimp only [detPowModule]; erw [TauCeti.ComoduleCat.of_coact]
        exact TauCeti.Comodule.groupLike_coact_apply (detGroupLike k ^ (-1 : ℤ)) (1 : k)
      rw [tensorGL2_coact_tmul, hco_b u, hco1, TensorProduct.sum_tmul, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦
        (TauCeti.Comodule.tensorCombine_tmul_tmul (b r) _ oneD dInv).trans rfl
    have hco_PP : TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := tensorGL2 k P P)
        (bu i ⊗ₜ[k] bu j) =
        TauCeti.Comodule.tensorCombine (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := P) (bu i) ⊗ₜ[k]
          TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := P) (bu j)) :=
      TauCeti.Comodule.tensorCoact_tmul (bu i) (bu j)
    rw [hco_PP, hco_P i, hco_P j, TensorProduct.sum_tmul, map_sum, map_sum]
    simp_rw [TensorProduct.tmul_sum, map_sum,
      TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    rw [trivialGL2_coact]
    let oneT : trivialGL2 k := (1 : k)
    have hterm (r s : Fin 3) (g : OGL2 k) : B (bu r ⊗ₜ[k] bu s) ⊗ₜ[k] g =
        oneT ⊗ₜ[k] (![![(0 : k), 0, 2], ![0, -1, 0], ![2, 0, 0]] r s • g) := by
      let c : k := ![![(0 : k), 0, 2], ![0, -1, 0], ![2, 0, 0]] r s
      have hval : (B (bu r ⊗ₜ[k] bu s) : k) = c := hBe r s
      have h1 : c ⊗ₜ[k] g = (1 : k) ⊗ₜ[k] (c • g) := by
        apply (TensorProduct.lid k (OGL2 k)).injective
        simp [TensorProduct.lid_tmul]
      exact (congrArg (fun x : k ↦ x ⊗ₜ[k] g) hval).trans h1
    change ∑ r : Fin 3, ∑ s : Fin 3, B (bu r ⊗ₜ[k] bu s) ⊗ₜ[k] _ =
      B (bu i ⊗ₜ[k] bu j) ⊗ₜ[k] (1 : OGL2 k)
    simp_rw [hterm, ← TensorProduct.tmul_sum]
    refine congrArg (oneT ⊗ₜ[k] ·) ?_
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_three, Fin.isValue, zero_smul, one_smul, neg_smul, two_smul]
    · ring
    · ring
    · trans 2 * ((m00 * m11 - m01 * m10) * dInv) ^ 2
      · ring
      · rw [hd_inv, one_pow]; ring
    · ring
    · trans (-(((m00 * m11 - m01 * m10) * dInv) ^ 2))
      · ring
      · rw [hd_inv, one_pow]
    · ring
    · trans 2 * ((m00 * m11 - m01 * m10) * dInv) ^ 2
      · ring
      · rw [hd_inv, one_pow]; ring
    · ring
    · ring
  exact TensorProduct.ext' fun (x y : symPowStd k 2 ⊗[k] detPowModule k (-1)) ↦
    LinearMap.congr_fun (LinearMap.congr_fun hΦΨ x) y

noncomputable def symPow2DetInvPairing (k : Type u) [Field k] :
    tensorGL2 k (tensorGL2 k (symPowStd k 2) (detPowModule k (-1)))
      (tensorGL2 k (symPowStd k 2) (detPowModule k (-1))) ⟶ trivialGL2 k :=
  let P := tensorGL2 k (symPowStd k 2) (detPowModule k (-1))
  letI : TauCeti.Comodule k (OGL2 k) (P ⊗[k] P) := (tensorGL2 k P P).instComodule
  letI : TauCeti.Comodule k (OGL2 k) k := (trivialGL2 k).instComodule
  TauCeti.ComoduleCat.ofHom k (OGL2 k)
    { toLinearMap := symPow2Form k, map_coact := symPow2DetInvPairing_map_coact k }

end FieldLevelHelpers

end TiltingFieldHelper

end RationalGL2
