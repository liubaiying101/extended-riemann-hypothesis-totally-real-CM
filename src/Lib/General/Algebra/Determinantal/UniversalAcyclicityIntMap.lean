module

public import Lib.General.Algebra.Determinantal.UniversalAcyclicityIntProj
public import TauCeti.Algebra.Homology.ModuleCat.Basic
import Mathlib.Tactic.Lemma

/-!
# Graded `ZMod p` Splitting Maps for Universal `ℤ` Acyclicity

Helper module defining the degree-`d` polynomial projection `rpDegProj`, the degree-`n` subcomplex
`enChain m n` of `eagonNorthcottComplex (genericTwoByMLin ℤ m)`, and the splitting maps `enι`/`enπ`
between `enChain m n ⊗[ℤ] ZMod p` and `eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace Lib.General.Algebra.Determinantal

section GenericIntMaps

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def rpDegProj {p : ℕ} (m d : ℕ) :
    TwoByMMatrixPoly (ZMod p) m →ₗ[ℤ]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d) ⊗[ℤ] ZMod p := by
  classical
  refine
    { toFun := fun c => ∑ α ∈ c.support.filter (·.degree = d),
        if hα : α.degree = d then
          (⟨MvPolynomial.monomial α 1, MvPolynomial.isHomogeneous_monomial 1 hα⟩ :
            ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d)) ⊗ₜ[ℤ] (c.coeff α)
        else 0
      map_add' := fun c₁ c₂ => ?_
      map_smul' := fun z c => ?_ }
  · let U := (c₁.support ∪ c₂.support).filter (·.degree = d)
    have hsum (c : TwoByMMatrixPoly (ZMod p) m) (hsub : c.support ⊆ c₁.support ∪ c₂.support) :
        ∑ α ∈ c.support.filter (·.degree = d), (if hα : α.degree = d then
          (⟨MvPolynomial.monomial α 1, MvPolynomial.isHomogeneous_monomial 1 hα⟩ :
            ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d)) ⊗ₜ[ℤ] (c.coeff α) else 0) =
        ∑ α ∈ U, (if hα : α.degree = d then
          (⟨MvPolynomial.monomial α 1, MvPolynomial.isHomogeneous_monomial 1 hα⟩ :
            ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d)) ⊗ₜ[ℤ] (c.coeff α) else 0) :=
      Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun α _ hα => by
        split_ifs with hd <;> [simp [MvPolynomial.notMem_support_iff.mp (fun h => hα (Finset.mem_filter.mpr ⟨h, hd⟩))]; rfl]
    rw [hsum (c₁ + c₂) (MvPolynomial.support_add.trans subset_rfl),
      hsum c₁ Finset.subset_union_left, hsum c₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs <;> [simp [TensorProduct.tmul_add]; simp]
  · simp only [RingHom.id_apply, Finset.smul_sum]
    refine (Finset.sum_subset (Finset.filter_subset_filter _ (MvPolynomial.support_smul.trans subset_rfl))
      fun α _ hα2 => by
        split_ifs with hd
        · have h0 : (z • c).coeff α = 0 :=
            MvPolynomial.notMem_support_iff.mp fun h => hα2 (Finset.mem_filter.mpr ⟨h, hd⟩)
          rw [h0, TensorProduct.tmul_zero]
        · rfl).trans ?_
    refine Finset.sum_congr rfl fun α _ => ?_
    have hsm : (z • c).coeff α = z • c.coeff α := by rw [AddMonoidAlgebra.coeff_smul]; rfl
    split_ifs <;> [rw [hsm, TensorProduct.tmul_smul]; simp]

lemma rpDegProj_C_mul_map {p : ℕ} (m d d' : ℕ) (t : ZMod p)
    {a : TwoByMMatrixPoly ℤ m} (ha : a ∈ MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d') :
    rpDegProj (p := p) m d (MvPolynomial.C t * MvPolynomial.map (Int.castRingHom (ZMod p)) a) =
      if h : d' = d then (h ▸ (⟨a, ha⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d'))) ⊗ₜ[ℤ] t
      else 0 := by
  classical
  let inc : TwoByMMatrixPoly ℤ m →+* TwoByMMatrixPoly (ZMod p) m := MvPolynomial.map (Int.castRingHom (ZMod p))
  have hC_sup : ∀ β ∈ (MvPolynomial.C t : TwoByMMatrixPoly (ZMod p) m).support, β = 0 := fun β hβ => by
    by_contra h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, ite_eq_right (Ne.symm h)] at hβ
    exact hβ rfl
  have hmem : ∀ α ∈ (MvPolynomial.C t * inc a).support, α.degree = d' := fun α hα => by
    have hmul := MvPolynomial.support_mul (MvPolynomial.C t) (inc a) hα
    rw [Finset.mem_add] at hmul; rcases hmul with ⟨β, hβ, γ, hγ, rfl⟩
    rw [hC_sup β hβ, zero_add, Finsupp.degree_eq_weight_one]
    exact ha (MvPolynomial.mem_support_iff.mp (MvPolynomial.support_map_subset _ a hγ))
  by_cases hdd' : d' = d
  · subst hdd'; simp only [↓reduceDIte, rpDegProj, LinearMap.coe_mk, AddHom.coe_mk]
    have hsub : (MvPolynomial.C t * inc a).support ⊆ a.support := fun α hα => by
      have hmul := MvPolynomial.support_mul (MvPolynomial.C t) (inc a) hα
      rw [Finset.mem_add] at hmul; rcases hmul with ⟨β, hβ, γ, hγ, rfl⟩
      rw [hC_sup β hβ, zero_add]
      exact MvPolynomial.support_map_subset _ a hγ
    have hfilt : ((MvPolynomial.C t * inc a).support.filter (·.degree = d')) = (MvPolynomial.C t * inc a).support :=
      Finset.filter_true_of_mem fun α hα => hmem α hα
    rw [hfilt, Finset.sum_subset hsub fun α _ hα => by
      have h0 : t * (inc a).coeff α = 0 := by simpa [inc] using MvPolynomial.notMem_support_iff.mp hα
      split_ifs <;> [rw [MvPolynomial.coeff_C_mul, h0, TensorProduct.tmul_zero]; rfl]]
    have ha_sum : (⟨a, ha⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d')) =
        ∑ α ∈ a.support, if h : α.degree = d' then a.coeff α • ⟨MvPolynomial.monomial α 1,
          MvPolynomial.isHomogeneous_monomial 1 h⟩ else 0 := by
      ext1
      have hd_eq : ∀ α ∈ a.support, α.degree = d' := fun α hα => by
        rw [Finsupp.degree_eq_weight_one]; exact ha (MvPolynomial.mem_support_iff.mp hα)
      simp only [Submodule.coe_sum]
      symm; refine (Finset.sum_congr rfl fun α hα =>
        show (((if h : α.degree = d' then a.coeff α • (⟨MvPolynomial.monomial α 1,
            MvPolynomial.isHomogeneous_monomial 1 h⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d'))
            else 0) : ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d')) : TwoByMMatrixPoly ℤ m) =
            a.coeff α • MvPolynomial.monomial α 1 by
          rw [dite_eq_left (hd_eq α hα)]; rfl).trans ?_
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
      exact MvPolynomial.support_sum_monomial_coeff a
    conv_rhs => rw [ha_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hαd : α.degree = d' := by
      rw [Finsupp.degree_eq_weight_one]; exact ha (MvPolynomial.mem_support_iff.mp hα)
    simp only [hαd, ↓reduceDIte, TensorProduct.smul_tmul, zsmul_eq_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm t]; rfl
  · simp only [hdd', ↓reduceDIte, rpDegProj, LinearMap.coe_mk, AddHom.coe_mk]
    exact Finset.sum_eq_zero fun α hα => by
      have h1 := (Finset.mem_filter.mp hα).1; have h2 := (Finset.mem_filter.mp hα).2
      exact absurd (hmem α h1 |>.symm.trans h2) hdd'

noncomputable def coordToEnSubmod (m j n : ℕ) (a : Fin (j + 1)) (s : Set.powersetCard (Fin m) (j + 2)) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ (n - (j + 2))) →ₗ[ℤ] enSubmod m (j + 1) n where
  toFun c := ⟨fun b => if j + 2 ≤ n ∧ b = a then (c : TwoByMMatrixPoly ℤ m) • extB _ m (j + 2) s else 0,
    (mem_enSubmod_iff m (j + 1) n _).mpr (funext fun b => by
      change projExt m (j + 2) n (if j + 2 ≤ n ∧ b = a then (c : TwoByMMatrixPoly ℤ m) • extB _ m (j + 2) s else 0) = _
      by_cases h : j + 2 ≤ n ∧ b = a
      · rw [ite_eq_left h]; dsimp only [projExt, LinearMap.coe_mk, AddHom.coe_mk]
        rw [ite_eq_left h.1]
        simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
          Finsupp.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single s (fun t _ hts => by simp [hts.symm]) (fun hs => absurd (Finset.mem_univ s) hs)]
        simp
      · simp [h])⟩
  map_add' c₁ c₂ := Subtype.ext (funext fun b => by
    change (if j + 2 ≤ n ∧ b = a then ((c₁ + c₂ : ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ (n - (j + 2)))) : TwoByMMatrixPoly ℤ m) •
        extB (TwoByMMatrixPoly ℤ m) m (j + 2) s else 0) =
      (if j + 2 ≤ n ∧ b = a then (c₁ : TwoByMMatrixPoly ℤ m) • extB (TwoByMMatrixPoly ℤ m) m (j + 2) s else 0) +
      (if j + 2 ≤ n ∧ b = a then (c₂ : TwoByMMatrixPoly ℤ m) • extB (TwoByMMatrixPoly ℤ m) m (j + 2) s else 0)
    split_ifs <;> simp [add_smul])
  map_smul' z c := Subtype.ext (funext fun b => by
    change (if j + 2 ≤ n ∧ b = a then ((z • c : ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ (n - (j + 2)))) : TwoByMMatrixPoly ℤ m) •
        extB (TwoByMMatrixPoly ℤ m) m (j + 2) s else 0) =
      z • (if j + 2 ≤ n ∧ b = a then (c : TwoByMMatrixPoly ℤ m) • extB (TwoByMMatrixPoly ℤ m) m (j + 2) s else 0)
    split_ifs
    · rw [Submodule.coe_smul, zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul (TwoByMMatrixPoly ℤ m)]
    · simp)

noncomputable def enDiff (m n k : ℕ) : enSubmod m (k + 1) n →ₗ[ℤ] enSubmod m k n :=
  (((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d (k + 1) k).hom.restrictScalars ℤ |>.comp
    (enSubmod m (k + 1) n).subtype).codRestrict (enSubmod m k n) fun w =>
      ⟨_, (enProj_d m k n w.2.choose).trans (congrArg _ w.2.choose_spec)⟩

noncomputable def enChain (m n : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (enSubmod m k n)) (fun k => ModuleCat.ofHom (enDiff m n k))
    fun k => ModuleCat.hom_ext (LinearMap.ext fun w =>
      Subtype.ext ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d_comp_d_apply (k + 2) (k + 1) k w.1))

noncomputable def enι (p m n k : ℕ) :
    enSubmod m k n ⊗[ℤ] ZMod p →ₗ[ℤ] (eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)).X k :=
  TensorProduct.lift (LinearMap.mk₂ ℤ
    (fun w t => (MvPolynomial.C t : TwoByMMatrixPoly (ZMod p) m) • enBC (Int.castRingHom (ZMod p)) m k w.1)
    (fun _ _ _ => by simp [map_add, smul_add])
    (fun c w t => by
      change (MvPolynomial.C t : TwoByMMatrixPoly (ZMod p) m) • enBC (Int.castRingHom (ZMod p)) m k (c • w.1) =
        c • ((MvPolynomial.C t : TwoByMMatrixPoly (ZMod p) m) • enBC (Int.castRingHom (ZMod p)) m k w.1)
      rw [map_zsmul, smul_comm])
    (fun _ _ _ => by rw [map_add, add_smul])
    (fun c w t => by
      rw [zsmul_eq_mul, map_mul, mul_smul, map_intCast (MvPolynomial.C (σ := Fin 2 × Fin m) (R := ZMod p)) c,
        Int.cast_smul_eq_zsmul (TwoByMMatrixPoly (ZMod p) m)]))

noncomputable def enπ (p m n : ℕ) :
    ∀ k : ℕ, (eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)).X k →ₗ[ℤ] enSubmod m k n ⊗[ℤ] ZMod p
  | 0 => ((enSubmodEquivZero m n).symm.toLinearMap.rTensor (ZMod p)).comp (rpDegProj m n)
  | j + 1 =>
    ({ toFun := fun (u : Fin (j + 1) → ⋀[TwoByMMatrixPoly (ZMod p) m]^(j + 2) (Fin m → TwoByMMatrixPoly (ZMod p) m)) =>
        if j + 2 ≤ n then ∑ a : Fin (j + 1), ∑ s : Set.powersetCard (Fin m) (j + 2),
          (coordToEnSubmod m j n a s).rTensor (ZMod p)
            (rpDegProj m (n - (j + 2)) ((extB (TwoByMMatrixPoly (ZMod p) m) m (j + 2)).repr (u a) s))
        else 0
       map_add' := fun _ _ => by split_ifs <;> simp [map_add, Finset.sum_add_distrib]
       map_smul' := fun c u => by
         dsimp; split_ifs with h
         · simp only [Finset.smul_sum]
           refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
           rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, map_zsmul, map_zsmul]
         · simp } :
      (Fin (j + 1) → ⋀[TwoByMMatrixPoly (ZMod p) m]^(j + 2) (Fin m → TwoByMMatrixPoly (ZMod p) m)) →ₗ[ℤ]
        enSubmod m (j + 1) n ⊗[ℤ] ZMod p)

lemma enι_tmul (p m n k : ℕ) (w : enSubmod m k n) (t : ZMod p) :
    enι p m n k (w ⊗ₜ[ℤ] t) =
      (MvPolynomial.C t : TwoByMMatrixPoly (ZMod p) m) • enBC (Int.castRingHom (ZMod p)) m k w.1 := rfl

lemma enπ_zero (p m n : ℕ) (u : (eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)).X 0) :
    enπ p m n 0 u = ((enSubmodEquivZero m n).symm.toLinearMap.rTensor (ZMod p)) (rpDegProj m n u) := rfl

lemma enπ_succ (p m n j : ℕ) (u : (eagonNorthcottComplex (genericTwoByMLin (ZMod p) m)).X (j + 1)) :
    enπ p m n (j + 1) u =
      if j + 2 ≤ n then ∑ a : Fin (j + 1), ∑ s : Set.powersetCard (Fin m) (j + 2),
        (coordToEnSubmod m j n a s).rTensor (ZMod p)
          (rpDegProj m (n - (j + 2)) ((extB (TwoByMMatrixPoly (ZMod p) m) m (j + 2)).repr
            ((u : Fin (j + 1) → _) a) s))
      else 0 := rfl

lemma enDiff_val (m n k : ℕ) (w : enSubmod m (k + 1) n) :
    (enDiff m n k w).1 = ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d (k + 1) k).hom w.1 := rfl

lemma enX_smul_apply (R : Type) [CommRing R] (m k : ℕ) (c : TwoByMMatrixPoly R m)
    (u : (eagonNorthcottComplex (genericTwoByMLin R m)).X (k + 1)) (b : Fin (k + 1)) :
    ((c • u : (eagonNorthcottComplex (genericTwoByMLin R m)).X (k + 1)) : Fin (k + 1) → _) b =
      c • ((u : Fin (k + 1) → _) b) := rfl

lemma enBC_succ_apply {R T : Type} [CommRing R] [CommRing T] (g : R →+* T) (m j : ℕ)
    (u : (eagonNorthcottComplex (genericTwoByMLin R m)).X (j + 1)) (b : Fin (j + 1)) :
    ((enBC g m (j + 1) u : (eagonNorthcottComplex (genericTwoByMLin T m)).X (j + 1)) : Fin (j + 1) → _) b =
      extBC (MvPolynomial.map g) m (j + 2) ((u : Fin (j + 1) → _) b) := rfl

lemma enProj_succ_apply (m j n : ℕ)
    (u : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X (j + 1)) (b : Fin (j + 1)) :
    ((enProj m (j + 1) n u : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X (j + 1)) : Fin (j + 1) → _) b =
      projExt m (j + 2) n ((u : Fin (j + 1) → _) b) := rfl

lemma en_d_smul (R : Type) [CommRing R] (m k : ℕ) (c : TwoByMMatrixPoly R m)
    (u : (eagonNorthcottComplex (genericTwoByMLin R m)).X (k + 1)) :
    ((eagonNorthcottComplex (genericTwoByMLin R m)).d (k + 1) k).hom (c • u) =
      c • ((eagonNorthcottComplex (genericTwoByMLin R m)).d (k + 1) k).hom u :=
  LinearMap.map_smul _ c u

end GenericIntMaps

end Lib.General.Algebra.Determinantal
