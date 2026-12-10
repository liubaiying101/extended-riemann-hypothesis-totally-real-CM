module

public import Lib.General.Algebra.Determinantal.EagonNorthcottComplex
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Graded Projections and Base-Change Helpers for Universal `ℤ` Acyclicity

Helper module providing the exterior-power basis `extB`, coefficient-wise base change `extBC`/`enBC`,
and degree-`n` homogeneous projections `projExt`/`enProj`/`enSubmod` on the generic `2 × m`
Eagon–Northcott complex over `ℤ`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace Lib.General.Algebra.Determinantal

section GenericIntProj

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def extB (R : Type*) [CommRing R] (m k : ℕ) :
    Module.Basis (Set.powersetCard (Fin m) k) R (⋀[R]^k (Fin m → R)) :=
  (Pi.basisFun R (Fin m)).exteriorPower k

noncomputable def extBC {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (m k : ℕ) :
    ⋀[R]^k (Fin m → R) →+ ⋀[T]^k (Fin m → T) where
  toFun z := ∑ s, f ((extB R m k).repr z s) • extB T m k s
  map_zero' := by simp
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]

lemma extBC_smul {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (m k : ℕ)
    (c : R) (z : ⋀[R]^k (Fin m → R)) : extBC f m k (c • z) = f c • extBC f m k z := by
  simp [extBC, Finset.smul_sum, smul_smul]

lemma extB_repr_extBC {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (m k : ℕ)
    (z : ⋀[R]^k (Fin m → R)) (t : Set.powersetCard (Fin m) k) :
    (extB T m k).repr (extBC f m k z) t = f ((extB R m k).repr z t) := by
  rw [extBC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← (extB T m k).coord_apply t, map_sum]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

lemma extBC_extB {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (m k : ℕ)
    (s : Set.powersetCard (Fin m) k) : extBC f m k (extB R m k s) = extB T m k s := by
  apply (extB T m k).repr.injective; ext t
  rw [extB_repr_extBC, Module.Basis.repr_self, Module.Basis.repr_self]; simp [Finsupp.single_apply]

lemma extB_eq_ιMulti (R : Type*) [CommRing R] {m k : ℕ} (s : Set.powersetCard (Fin m) k) :
    extB R m k s = exteriorPower.ιMulti R k (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s j) 1) := by
  simp [extB, exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_def, Pi.basisFun_apply]

private lemma extB_two_eq_ιMulti (R : Type*) [CommRing R] {m : ℕ} (s : Set.powersetCard (Fin m) 2) :
    extB R m 2 s = exteriorPower.ιMulti R 2 ![Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s 0) 1,
      Pi.single (Set.powersetCard.ofFinEmbEquiv.symm s 1) 1] := by
  rw [extB_eq_ιMulti]; congr 1; funext j; fin_cases j <;> rfl

lemma extBC_ιMulti {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (m k : ℕ) (u : Fin k → Fin m) :
    extBC f m k (exteriorPower.ιMulti R k (fun j => Pi.single (u j) 1)) =
      exteriorPower.ιMulti T k (fun j => Pi.single (u j) 1) := by
  apply (extB T m k).repr.injective; ext t
  rw [extB_repr_extBC, extB, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    extB, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti, RingHom.map_det]
  congr 1; ext i j; simp [RingHom.mapMatrix_apply, Matrix.map_apply, Pi.single_apply]

lemma coord_genericTwoByMLin (R : Type*) [CommRing R] (m : ℕ) (r : Fin 2) :
    (LinearMap.proj r).comp (genericTwoByMLin R m) =
      Fintype.linearCombination (TwoByMMatrixPoly R m) (fun i => MvPolynomial.X (r, i)) :=
  LinearMap.ext fun v => by
    simp [genericTwoByMLin, Matrix.toLin'_apply, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, mul_comm]

lemma extBC_koszulDiff_generic {R T : Type} [CommRing R] [CommRing T] (g : R →+* T) (m : ℕ) (r : Fin 2) (k : ℕ)
    (z : ⋀[TwoByMMatrixPoly R m]^(k + 1) (Fin m → TwoByMMatrixPoly R m)) :
    extBC (MvPolynomial.map g) m k (TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin R m)) k z) =
      TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin T m)) k (extBC (MvPolynomial.map g) m (k + 1) z) := by
  rw [← (extB _ m (k + 1)).sum_repr z]; simp only [map_sum, map_smul, extBC_smul, extBC_extB]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  let v := ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)
  rw [extB_eq_ιMulti _ s, extB_eq_ιMulti _ s, TauCeti.koszulDifferential_ιMulti, TauCeti.koszulDifferential_ιMulti]
  simp only [coord_genericTwoByMLin, map_sum, extBC_smul, Fintype.linearCombination_apply,
    Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrm {A : Type} [CommRing A] : (i.removeNth fun j => (Pi.single ((Set.powersetCard.ofFinEmbEquiv.symm s) j) 1 : Fin m → A)) =
      fun j => Pi.single (i.removeNth (Set.powersetCard.ofFinEmbEquiv.symm s) j) 1 := by ext j; rfl
  rw [map_mul, map_pow, map_neg, map_one, MvPolynomial.map_X, hrm (A := TwoByMMatrixPoly R m), hrm (A := TwoByMMatrixPoly T m), extBC_ιMulti]

noncomputable def enBC {R T : Type} [CommRing R] [CommRing T] (g : R →+* T) (m : ℕ) :
    ∀ k : ℕ, (eagonNorthcottComplex (genericTwoByMLin R m)).X k →+ (eagonNorthcottComplex (genericTwoByMLin T m)).X k
  | 0 => (MvPolynomial.map g).toAddMonoidHom
  | j + 1 =>
    ({ toFun := fun z a => extBC (MvPolynomial.map g) m (j + 2) (z a)
       map_zero' := funext fun _ => by simp
       map_add' := fun _ _ => funext fun _ => by simp } :
      (Fin (j + 1) → ⋀[TwoByMMatrixPoly R m]^(j + 2) (Fin m → TwoByMMatrixPoly R m)) →+
      (Fin (j + 1) → ⋀[TwoByMMatrixPoly T m]^(j + 2) (Fin m → TwoByMMatrixPoly T m)))

lemma en_d_succ_apply (R : Type*) [CommRing R] (m j : ℕ)
    (z : (eagonNorthcottComplex (genericTwoByMLin R m)).X (j + 2)) (a : Fin (j + 1)) :
    (((eagonNorthcottComplex (genericTwoByMLin R m)).d (j + 2) (j + 1)).hom z : Fin (j + 1) → _) a =
      TauCeti.koszulDifferential (coord0 (genericTwoByMLin R m)) (j + 2) ((z : Fin (j + 2) → _) a.succ) +
      TauCeti.koszulDifferential (coord1 (genericTwoByMLin R m)) (j + 2) ((z : Fin (j + 2) → _) a.castSucc) := by
  rw [show (eagonNorthcottComplex (genericTwoByMLin R m)).d (j + 2) (j + 1) =
    eagonNorthcottDiff (genericTwoByMLin R m) (j + 1) from ChainComplex.of_d _ _ _]; rfl

lemma enBC_d {R T : Type} [CommRing R] [CommRing T] (g : R →+* T) (m k : ℕ)
    (z : (eagonNorthcottComplex (genericTwoByMLin R m)).X (k + 1)) :
    enBC g m k (((eagonNorthcottComplex (genericTwoByMLin R m)).d (k + 1) k).hom z) =
      ((eagonNorthcottComplex (genericTwoByMLin T m)).d (k + 1) k).hom (enBC g m (k + 1) z) := by
  cases k with
  | zero =>
    let z' : Fin 1 → ⋀[TwoByMMatrixPoly R m]^2 (Fin m → TwoByMMatrixPoly R m) := z
    let e0 (s : Set.powersetCard (Fin m) 2) : ↑((eagonNorthcottComplex (genericTwoByMLin R m)).X 1) := fun _ => extB _ m 2 s
    let e0T (s : Set.powersetCard (Fin m) 2) : ↑((eagonNorthcottComplex (genericTwoByMLin T m)).X 1) := fun _ => extB _ m 2 s
    have hzR : z = ∑ s, (extB _ m 2).repr (z' 0) s • e0 s := funext fun a => by
      change z' a = (∑ s, (extB _ m 2).repr (z' 0) s • (fun _ : Fin 1 => extB _ m 2 s)) a
      rw [Finset.sum_apply]; simp only [Pi.smul_apply]; rw [Fin.eq_zero a, (extB _ m 2).sum_repr (z' 0)]
    have hzT : enBC g m 1 z = ∑ s, MvPolynomial.map g ((extB _ m 2).repr (z' 0) s) • e0T s := funext fun a => by
      change extBC (MvPolynomial.map g) m 2 (z' a) =
        (∑ s, MvPolynomial.map g ((extB _ m 2).repr (z' 0) s) • (fun _ : Fin 1 => extB _ m 2 s)) a
      rw [Finset.sum_apply]; simp only [Pi.smul_apply]
      rw [Fin.eq_zero a, ← (extB _ m 2).sum_repr (z' 0), map_sum]; simp [extBC_smul, extBC_extB]
    conv_lhs => rw [hzR]
    conv_rhs => rw [hzT]
    change MvPolynomial.map g (((eagonNorthcottComplex (genericTwoByMLin R m)).d 1 0).hom _) =
      ((eagonNorthcottComplex (genericTwoByMLin T m)).d 1 0).hom _
    rw [map_sum, map_sum]; erw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [LinearMap.map_smul, LinearMap.map_smul]
    let yR : TwoByMMatrixPoly R m := ((eagonNorthcottComplex (genericTwoByMLin R m)).d 1 0).hom (e0 s)
    let yT : TwoByMMatrixPoly T m := ((eagonNorthcottComplex (genericTwoByMLin T m)).d 1 0).hom (e0T s)
    change MvPolynomial.map g (((extB _ m 2).repr (z' 0) s) * yR) = MvPolynomial.map g ((extB _ m 2).repr (z' 0) s) * yT
    rw [map_mul]; congr 1
    change MvPolynomial.map g (((eagonNorthcottComplex (genericTwoByMLin R m)).d 1 0).hom (fun _ => extB _ m 2 s)) =
      ((eagonNorthcottComplex (genericTwoByMLin T m)).d 1 0).hom (fun _ => extB _ m 2 s)
    rw [extB_two_eq_ιMulti, extB_two_eq_ιMulti, eagonNorthcottComplex_d_zero_ιMulti, eagonNorthcottComplex_d_zero_ιMulti]
    simp [genericTwoByMLin, Matrix.toLin'_apply]
  | succ j =>
    let z' : Fin (j + 2) → ⋀[TwoByMMatrixPoly R m]^(j + 3) (Fin m → TwoByMMatrixPoly R m) := z
    funext a
    change extBC (MvPolynomial.map g) m (j + 2)
        ((((eagonNorthcottComplex (genericTwoByMLin R m)).d (j + 2) (j + 1)).hom z : Fin (j + 1) → _) a) =
      (((eagonNorthcottComplex (genericTwoByMLin T m)).d (j + 2) (j + 1)).hom (enBC g m (j + 2) z) : Fin (j + 1) → _) a
    rw [en_d_succ_apply, en_d_succ_apply, map_add]
    exact congrArg₂ (· + ·) (extBC_koszulDiff_generic g m 0 (j + 2) (z' a.succ))
      (extBC_koszulDiff_generic g m 1 (j + 2) (z' a.castSucc))

noncomputable def projExt (m k n : ℕ) :
    ⋀[TwoByMMatrixPoly ℤ m]^k (Fin m → TwoByMMatrixPoly ℤ m) →ₗ[ℤ]
      ⋀[TwoByMMatrixPoly ℤ m]^k (Fin m → TwoByMMatrixPoly ℤ m) where
  toFun z := if k ≤ n then
    ∑ s, GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ) (n - k)
      ((extB _ m k).repr z s) • extB _ m k s else 0
  map_add' _ _ := by split_ifs <;> simp [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c z := by
    split_ifs with h
    · simp only [RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, map_zsmul, smul_assoc]
    · simp

noncomputable def enProj (m : ℕ) :
    ∀ k _n : ℕ, (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X k →ₗ[ℤ]
      (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X k
  | 0, n => GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ) n
  | j + 1, n =>
    ({ toFun := fun z a => projExt m (j + 2) n (z a)
       map_add' := fun _ _ => funext fun _ => map_add _ _ _
       map_smul' := fun c z => funext fun a => map_smul _ c (z a) } :
      (Fin (j + 1) → ⋀[TwoByMMatrixPoly ℤ m]^(j + 2) (Fin m → TwoByMMatrixPoly ℤ m)) →ₗ[ℤ]
      (Fin (j + 1) → ⋀[TwoByMMatrixPoly ℤ m]^(j + 2) (Fin m → TwoByMMatrixPoly ℤ m)))

lemma extB_repr_koszulDiff_mem {m : ℕ} (r : Fin 2) (k : ℕ)
    (s : Set.powersetCard (Fin m) (k + 1)) (t : Set.powersetCard (Fin m) k) :
    (extB (TwoByMMatrixPoly ℤ m) m k).repr
      (TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin ℤ m)) k (extB _ m (k + 1) s)) t ∈
      MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ 1 := by
  let S := TwoByMMatrixPoly ℤ m; let A := MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ
  let v := ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)
  rw [extB_eq_ιMulti S s, TauCeti.koszulDifferential_ιMulti, ← (extB S m k).coord_apply t, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Module.Basis.coord_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    coord_genericTwoByMLin ℤ m r, Fintype.linearCombination_apply]
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hx : ((-1 : S) ^ (i : ℕ) * MvPolynomial.X (r, v i)) ∈ A 1 := by
    have hX : MvPolynomial.X (r, v i) ∈ A 1 := MvPolynomial.isHomogeneous_X ℤ (r, v i)
    rcases neg_one_pow_eq_or S (i : ℕ) with h1 | h1 <;> rw [h1]
    · rw [one_mul]; exact hX
    · rw [neg_one_mul]; exact (A 1).neg_mem hX
  have hbc := congrArg (fun w => (extB S m k).repr w t)
    (extBC_ιMulti (Int.castRingHom S) m k (i.removeNth v))
  rw [extB_repr_extBC] at hbc
  have hrm : (i.removeNth fun j => (Pi.single (v j) 1 : Fin m → S)) = fun j => Pi.single (i.removeNth v j) 1 := by ext j; rfl
  rw [hrm, ← hbc, eq_intCast, mul_comm, ← zsmul_eq_mul]; exact zsmul_mem hx _

lemma extB_repr_sum {R : Type*} [CommRing R] (m k : ℕ)
    (f : Set.powersetCard (Fin m) k → R) (t : Set.powersetCard (Fin m) k) :
    (extB R m k).repr (∑ s, f s • extB R m k s) t = f t := by
  simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply]

private lemma en_d_zero_smul (m : ℕ) (a : TwoByMMatrixPoly ℤ m)
    (u : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X 1) :
    ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d 1 0).hom (a • u) =
      a • ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d 1 0).hom u :=
  LinearMap.map_smul ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d 1 0).hom a u

private lemma enProj_one_apply (m n : ℕ)
    (u : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X 1) (b : Fin 1) :
    ((enProj m 1 n u : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X 1) : Fin 1 → _) b =
      projExt m 2 n ((u : Fin 1 → _) b) := rfl

private lemma enX1_smul_apply (m : ℕ) (a : TwoByMMatrixPoly ℤ m)
    (u : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X 1) (b : Fin 1) :
    ((a • u : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X 1) : Fin 1 → _) b =
      a • ((u : Fin 1 → _) b) := rfl

private lemma projExt_smul_extB (m k n d : ℕ) (s : Set.powersetCard (Fin m) k)
    (a : TwoByMMatrixPoly ℤ m) (ha : a ∈ MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ d) :
    projExt m k n (a • extB (TwoByMMatrixPoly ℤ m) m k s) =
      if k ≤ n ∧ d = n - k then a • extB _ m k s else 0 := by
  classical
  dsimp only [projExt, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  by_cases h1 : k ≤ n
  · simp only [h1, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single s (fun t _ hts => by simp [hts.symm]) (fun hs => absurd (Finset.mem_univ s) hs)]
    simp only [↓reduceIte]
    by_cases h2 : d = n - k
    · subst h2; simp [DirectSum.decompose_of_mem_same _ ha]
    · simp [h2, DirectSum.decompose_of_mem_ne _ ha h2]
  · simp [h1]

lemma enProj_d (m k n : ℕ) (z : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X (k + 1)) :
    enProj m k n (((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d (k + 1) k).hom z) =
      ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d (k + 1) k).hom (enProj m (k + 1) n z) := by
  classical
  let A := MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ
  have hproj_mem {d₁ d₂ : ℕ} {a : TwoByMMatrixPoly ℤ m} (ha : a ∈ A d₁) :
      GradedAlgebra.proj A d₂ a = if d₁ = d₂ then a else 0 := by
    split_ifs with h
    · subst h; exact DirectSum.decompose_of_mem_same A ha
    · exact DirectSum.decompose_of_mem_ne A ha h
  cases k with
  | zero =>
    let z' : Fin 1 → ⋀[TwoByMMatrixPoly ℤ m]^2 (Fin m → TwoByMMatrixPoly ℤ m) := z
    let e0 (s : Set.powersetCard (Fin m) 2) : ↑((eagonNorthcottComplex (genericTwoByMLin ℤ m)).X 1) :=
      fun _ => extB _ m 2 s
    have hsingle (s : Set.powersetCard (Fin m) 2) (d : ℕ) (a : TwoByMMatrixPoly ℤ m) (ha : a ∈ A d) :
        enProj m 0 n (((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d 1 0).hom (a • e0 s)) =
          ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d 1 0).hom (enProj m 1 n (a • e0 s)) := by
      let y0 : TwoByMMatrixPoly ℤ m := ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d 1 0).hom (e0 s)
      have hd0_mem : y0 ∈ A 2 := by
        let v := ⇑(Set.powersetCard.ofFinEmbEquiv.symm s)
        have hdet : y0 = MvPolynomial.X (0, v 0) * MvPolynomial.X (1, v 1) -
            MvPolynomial.X (0, v 1) * MvPolynomial.X (1, v 0) := by
          change ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d 1 0).hom (fun _ => extB _ m 2 s) = _
          rw [extB_two_eq_ιMulti, eagonNorthcottComplex_d_zero_ιMulti]
          simp only [genericTwoByMLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
            Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]; rfl
        rw [hdet]; simpa [show (2 : ℕ) = 1 + 1 from rfl] using (A 2).sub_mem
          ((MvPolynomial.isHomogeneous_X ℤ (0, v 0)).mul (MvPolynomial.isHomogeneous_X ℤ (1, v 1)))
          ((MvPolynomial.isHomogeneous_X ℤ (0, v 1)).mul (MvPolynomial.isHomogeneous_X ℤ (1, v 0)))
      rw [en_d_zero_smul]
      have hmul : enProj m 0 n (a • y0) = if d + 2 = n then a • y0 else 0 := by
        change GradedAlgebra.proj A n (a * y0) = if d + 2 = n then a * y0 else 0
        exact hproj_mem (SetLike.GradedMul.mul_mem ha hd0_mem)
      change enProj m 0 n (a • y0) = _; rw [hmul]
      have hrhs : enProj m 1 n (a • e0 s) = if d + 2 = n then a • e0 s else 0 := by
        have hps := projExt_smul_extB m 2 n d s a ha
        simp only [show (2 ≤ n ∧ d = n - 2) ↔ d + 2 = n by omega] at hps
        split_ifs with hd2 <;> funext b
        · rw [enProj_one_apply, enX1_smul_apply]; exact hps.trans (ite_eq_left hd2)
        · rw [enProj_one_apply, enX1_smul_apply]; exact hps.trans (ite_eq_right hd2)
      rw [hrhs]; split_ifs
      · exact (en_d_zero_smul m a (e0 s)).symm
      · exact (map_zero _).symm
    have hz : z = ∑ s, ∑ d ∈ (DirectSum.decompose A ((extB _ m 2).repr (z' 0) s)).support,
        (DirectSum.decompose A ((extB _ m 2).repr (z' 0) s) d : TwoByMMatrixPoly ℤ m) • e0 s := funext fun b => by
      change z' b = (∑ s, ∑ d ∈ (DirectSum.decompose A ((extB _ m 2).repr (z' 0) s)).support,
        (DirectSum.decompose A ((extB _ m 2).repr (z' 0) s) d : TwoByMMatrixPoly ℤ m) • (fun _ : Fin 1 => extB _ m 2 s)) b
      simp_rw [← Finset.sum_smul, DirectSum.sum_support_decompose A]
      rw [Finset.sum_apply]; simp only [Pi.smul_apply]; rw [Fin.eq_zero b, (extB _ m 2).sum_repr (z' 0)]
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d _ => hsingle s d _ (SetLike.coe_mem _)
  | succ j =>
    let k' := j + 2
    have hstep (r : Fin 2) (w : ⋀[TwoByMMatrixPoly ℤ m]^(k' + 1) (Fin m → TwoByMMatrixPoly ℤ m)) :
        projExt m k' n (TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin ℤ m)) k' w) =
          TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin ℤ m)) k' (projExt m (k' + 1) n w) := by
      rw [← (extB _ m (k' + 1)).sum_repr w]; simp only [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      set c := (extB _ m (k' + 1)).repr w s; rw [← DirectSum.sum_support_decompose A c]
      simp_rw [Finset.sum_smul, map_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      set a : TwoByMMatrixPoly ℤ m := (DirectSum.decompose A c d : TwoByMMatrixPoly ℤ m)
      have ha : a ∈ A d := SetLike.coe_mem _
      have hpr_rhs := projExt_smul_extB m (k' + 1) n d s a ha
      have hpr_lhs : projExt m k' n (a • TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin ℤ m)) k'
            (extB _ m (k' + 1) s)) =
          if k' ≤ n ∧ d + 1 = n - k' then
            a • TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin ℤ m)) k' (extB _ m (k' + 1) s)
          else 0 := by
        dsimp only [projExt, LinearMap.coe_mk, AddHom.coe_mk]
        simp_rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases h1 : k' ≤ n
        · by_cases h2 : d + 1 = n - k'
          · simp only [h1, h2, and_self, ↓reduceIte]
            have hs (t) : GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ) (n - k')
                (a * (extB _ m k').repr (TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin ℤ m)) k'
                  (extB _ m (k' + 1) s)) t) =
                a * (extB _ m k').repr (TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin ℤ m)) k'
                  (extB _ m (k' + 1) s)) t := by
              rw [show GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ) (n - k') _ =
                if d + 1 = n - k' then _ else 0 from hproj_mem (SetLike.GradedMul.mul_mem ha (extB_repr_koszulDiff_mem r k' s t)),
                ite_eq_left h2]
            simp_rw [hs, mul_smul]; rw [← Finset.smul_sum, (extB _ m k').sum_repr]
          · simp only [h1, h2, and_false, ↓reduceIte]
            refine Finset.sum_eq_zero fun t _ => ?_
            rw [show GradedAlgebra.proj (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ) (n - k') _ =
              if d + 1 = n - k' then _ else 0 from hproj_mem (SetLike.GradedMul.mul_mem ha (extB_repr_koszulDiff_mem r k' s t)),
              ite_eq_right h2, zero_smul]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1)]
      rw [LinearMap.map_smul (TauCeti.koszulDifferential ((LinearMap.proj r).comp (genericTwoByMLin ℤ m)) k'),
        hpr_lhs, hpr_rhs]
      by_cases hcond : k' + 1 ≤ n ∧ d = n - (k' + 1)
      · rw [ite_eq_left (show k' ≤ n ∧ d + 1 = n - k' by omega), ite_eq_left hcond, LinearMap.map_smul]
      · rw [ite_eq_right (fun ⟨h1, h2⟩ => hcond ⟨by omega, by omega⟩), ite_eq_right hcond, map_zero]
    let z' : Fin (j + 2) → ⋀[TwoByMMatrixPoly ℤ m]^(j + 3) (Fin m → TwoByMMatrixPoly ℤ m) := z
    funext a
    change projExt m (j + 2) n ((((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d (j + 2) (j + 1)).hom z : Fin (j + 1) → _) a) =
      (((eagonNorthcottComplex (genericTwoByMLin ℤ m)).d (j + 2) (j + 1)).hom (enProj m (j + 2) n z) : Fin (j + 1) → _) a
    rw [en_d_succ_apply, en_d_succ_apply, map_add]
    exact congrArg₂ (· + ·) (hstep 0 (z' a.succ)) (hstep 1 (z' a.castSucc))

lemma enProj_idem (m k n : ℕ) (z : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X k) :
    enProj m k n (enProj m k n z) = enProj m k n z := by
  cases k with
  | zero =>
    exact DirectSum.decompose_of_mem_same _
      (SetLike.coe_mem (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ) z n))
  | succ j =>
    funext a; change projExt m (j + 2) n (projExt m (j + 2) n (z a)) = projExt m (j + 2) n (z a)
    dsimp only [projExt, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · refine Finset.sum_congr rfl fun t _ => congrArg (· • _) ?_
      rw [extB_repr_sum (R := TwoByMMatrixPoly ℤ m)]
      exact DirectSum.decompose_of_mem_same _
        (SetLike.coe_mem (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ) _ _))
    · rfl

noncomputable def enSubmod (m k n : ℕ) : Submodule ℤ ((eagonNorthcottComplex (genericTwoByMLin ℤ m)).X k) :=
  LinearMap.range (enProj m k n)

lemma mem_enSubmod_iff (m k n : ℕ) (z : (eagonNorthcottComplex (genericTwoByMLin ℤ m)).X k) :
    z ∈ enSubmod m k n ↔ enProj m k n z = z :=
  ⟨fun ⟨w, hw⟩ => hw ▸ enProj_idem m k n w, fun h => ⟨z, h⟩⟩

noncomputable def enSubmodEquivZero (m n : ℕ) :
    enSubmod m 0 n ≃ₗ[ℤ] ↥(MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ n) where
  toFun z := ⟨z.1, by rw [← (mem_enSubmod_iff m 0 n z.1).mp z.2]; exact SetLike.coe_mem _⟩
  invFun a := ⟨a.1, (mem_enSubmod_iff m 0 n a.1).mpr (DirectSum.decompose_of_mem_same _ a.2)⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

noncomputable def enSubmodEquivSucc (m j n : ℕ) :
    enSubmod m (j + 1) n ≃ₗ[ℤ] (Fin (j + 1) → Set.powersetCard (Fin m) (j + 2) →
      ↥(if j + 2 ≤ n then MvPolynomial.homogeneousSubmodule (Fin 2 × Fin m) ℤ (n - (j + 2)) else ⊥)) where
  toFun z a s := ⟨(extB _ m (j + 2)).repr (z.1 a) s, by
    rw [← (mem_enSubmod_iff m (j + 1) n z.1).mp z.2]
    change ((extB _ m (j + 2)).repr (projExt m (j + 2) n (z.1 a)) s) ∈ _
    dsimp only [projExt, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · rw [extB_repr_sum (R := TwoByMMatrixPoly ℤ m)]; exact SetLike.coe_mem _
    · simp⟩
  invFun f := ⟨fun a => ∑ s, (f a s : TwoByMMatrixPoly ℤ m) • extB _ m (j + 2) s,
    (mem_enSubmod_iff m (j + 1) n _).mpr (funext fun a => by
      change projExt m (j + 2) n _ = _; dsimp only [projExt, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · refine Finset.sum_congr rfl fun s _ => congrArg (· • _) ?_
        rw [extB_repr_sum (R := TwoByMMatrixPoly ℤ m)]
        have hf := (f a s).2; simp only [h, ↓reduceIte] at hf; exact DirectSum.decompose_of_mem_same _ hf
      · symm; refine Finset.sum_eq_zero fun s _ => ?_
        have hf := (f a s).2; simp only [h, ↓reduceIte, Submodule.mem_bot] at hf; simp [hf])⟩
  map_add' x y := funext fun a => funext fun s => Subtype.ext <| by
    let x' : Fin (j + 1) → ⋀[TwoByMMatrixPoly ℤ m]^(j + 2) (Fin m → TwoByMMatrixPoly ℤ m) := x.1
    let y' : Fin (j + 1) → ⋀[TwoByMMatrixPoly ℤ m]^(j + 2) (Fin m → TwoByMMatrixPoly ℤ m) := y.1
    change (extB _ m (j + 2)).repr ((x' + y') a) s = (extB _ m (j + 2)).repr (x' a) s + (extB _ m (j + 2)).repr (y' a) s
    rw [Pi.add_apply, map_add, Finsupp.coe_add, Pi.add_apply]
  map_smul' c x := funext fun a => funext fun s => Subtype.ext <| by
    let x' : Fin (j + 1) → ⋀[TwoByMMatrixPoly ℤ m]^(j + 2) (Fin m → TwoByMMatrixPoly ℤ m) := x.1
    change (extB _ m (j + 2)).repr ((c • x') a) s = c • (extB _ m (j + 2)).repr (x' a) s
    rw [Pi.smul_apply, map_zsmul, Finsupp.coe_smul, Pi.smul_apply]
  left_inv z := Subtype.ext (funext fun a => (extB _ m (j + 2)).sum_repr (z.1 a))
  right_inv f := by ext a s; dsimp; rw [extB_repr_sum (R := TwoByMMatrixPoly ℤ m)]

end GenericIntProj

end Lib.General.Algebra.Determinantal
