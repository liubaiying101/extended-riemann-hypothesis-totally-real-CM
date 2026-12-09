module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Base-change quaternion algebra and Galois action definitions

Foundational vocabulary for scalar-extended quaternion algebras `D ⊗_F L`:
* `baseChangeQuat`, `quatUnitI/J/K`, `matUnit`, `quat_decomp`, `mat_decomp`;
* `baseChangeFinSplit`, `baseChangeAdelic`, `galoisAdelic`, `infPlaceComap`, `galoisWeightMap`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertModularForms Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section BaseChangeQuat

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Scalar extension `D ⊗_F L` of a global quaternion algebra `D = (a, b)_F`. -/
def baseChangeQuat (D : QuatAlg F) (L : Type*) [Field L] [Algebra F L] : QuatAlg L where
  a := algebraMap F L D.a
  b := algebraMap F L D.b
  ha := (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr D.ha
  hb := (map_ne_zero_iff (algebraMap F L) (algebraMap F L).injective).mpr D.hb

/-- Standard basis elements `i, j, k` in `ℍ[R, a, b]`. -/
def quatUnitI {R : Type*} [CommRing R] {a b : R} : ℍ[R, a, b] := ⟨0, 1, 0, 0⟩
def quatUnitJ {R : Type*} [CommRing R] {a b : R} : ℍ[R, a, b] := ⟨0, 0, 1, 0⟩
def quatUnitK {R : Type*} [CommRing R] {a b : R} : ℍ[R, a, b] := ⟨0, 0, 0, 1⟩

/-- Standard matrix unit `E_{r, c}` in `M₂(R)`. -/
def matUnit (R : Type*) [Semiring R] (r c : Fin 2) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = r ∧ j = c then 1 else 0

lemma quat_decomp {R : Type*} [CommRing R] {a b : R} (x : ℍ[R, a, b]) :
    x = x.re • (1 : ℍ[R, a, b]) + x.imI • quatUnitI + x.imJ • quatUnitJ + x.imK • quatUnitK := by
  ext <;> simp [quatUnitI, quatUnitJ, quatUnitK]

lemma mat_decomp {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M = ∑ r : Fin 2, ∑ c : Fin 2, M r c • matUnit R r c := by
  ext i j
  simp only [Matrix.sum_apply, matUnit, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

variable [NumberField F] [NumberField L]

/-- Base change of a local splitting `D_u ≃ₐ M₂(F_u)` to `(D ⊗_F L)_w ≃ₐ M₂(L_w)`. -/
def baseChangeFinSplit (D : QuatAlg F) {u : New.FinPlace F} {w : New.FinPlace L}
    (hw : w.below F = u)
    (φ : D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u)) :
    (baseChangeQuat D L).atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) :=
  let f : New.LocField u →+* New.LocField w := New.locMap (algebraMap F L) hw
  let Mi : Matrix (Fin 2) (Fin 2) (New.LocField w) := (φ quatUnitI).map f
  let Mj : Matrix (Fin 2) (Fin 2) (New.LocField w) := (φ quatUnitJ).map f
  let Mk : Matrix (Fin 2) (Fin 2) (New.LocField w) := (φ quatUnitK).map f
  let qE (r c : Fin 2) : (baseChangeQuat D L).atFinPlace w :=
    let q := φ.symm (matUnit (New.LocField u) r c)
    ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  let toF (x : (baseChangeQuat D L).atFinPlace w) : Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    x.re • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) + x.imI • Mi + x.imJ • Mj + x.imK • Mk
  let invF (M : Matrix (Fin 2) (Fin 2) (New.LocField w)) : (baseChangeQuat D L).atFinPlace w :=
    ∑ r : Fin 2, ∑ c : Fin 2, M r c • qE r c
  have hmap_mul : ∀ A B : Matrix (Fin 2) (Fin 2) (New.LocField u),
      (A * B).map f = A.map f * B.map f := fun A B ↦ by
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  have hmap_one : (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)).map f = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmap_smul : ∀ (s : New.LocField u) (A : Matrix (Fin 2) (Fin 2) (New.LocField u)),
      (s • A).map f = f s • A.map f := fun s A ↦ by ext i j; simp
  have hfa : f (algebraMap F (New.LocField u) D.a) =
      algebraMap L (New.LocField w) (baseChangeQuat D L).a := by
    simp [f, baseChangeQuat]
  have hfb : f (algebraMap F (New.LocField u) D.b) =
      algebraMap L (New.LocField w) (baseChangeQuat D L).b := by
    simp [f, baseChangeQuat]
  have hMi2 : Mi * Mi = algebraMap L (New.LocField w) (baseChangeQuat D L).a • 1 := by
    have h1 : (quatUnitI : D.atFinPlace u) * quatUnitI =
        algebraMap (New.LocField u) (D.atFinPlace u) (algebraMap F (New.LocField u) D.a) := by
      ext <;> simp [quatUnitI]
    have h2 : φ quatUnitI * φ quatUnitI = algebraMap F (New.LocField u) D.a • 1 := by
      rw [← map_mul, h1, φ.commutes, Algebra.algebraMap_eq_smul_one]
    rw [← hmap_mul, h2, hmap_smul, hmap_one, hfa]
  have hMj2 : Mj * Mj = algebraMap L (New.LocField w) (baseChangeQuat D L).b • 1 := by
    have h1 : (quatUnitJ : D.atFinPlace u) * quatUnitJ =
        algebraMap (New.LocField u) (D.atFinPlace u) (algebraMap F (New.LocField u) D.b) := by
      ext <;> simp [quatUnitJ]
    have h2 : φ quatUnitJ * φ quatUnitJ = algebraMap F (New.LocField u) D.b • 1 := by
      rw [← map_mul, h1, φ.commutes, Algebra.algebraMap_eq_smul_one]
    rw [← hmap_mul, h2, hmap_smul, hmap_one, hfb]
  have hMiMj : Mi * Mj = Mk := by
    have h1 : (quatUnitI : D.atFinPlace u) * quatUnitJ = quatUnitK := by
      ext <;> simp [quatUnitI, quatUnitJ, quatUnitK]
    rw [← hmap_mul, ← map_mul, h1]
  have hMjMi : Mj * Mi = -Mk := by
    have h1 : (quatUnitJ : D.atFinPlace u) * quatUnitI = -quatUnitK := by
      ext <;> simp [quatUnitI, quatUnitJ, quatUnitK]
    rw [← hmap_mul, ← map_mul, h1, map_neg]; ext i j; simp [Mk]
  have hMiMk : Mi * Mk = algebraMap L (New.LocField w) (baseChangeQuat D L).a • Mj := by
    rw [← hMiMj, ← Matrix.mul_assoc, hMi2, Matrix.smul_mul, Matrix.one_mul]
  have hMkMi : Mk * Mi = -(algebraMap L (New.LocField w) (baseChangeQuat D L).a • Mj) := by
    rw [← hMiMj, Matrix.mul_assoc, hMjMi, Matrix.mul_neg, hMiMk]
  have hMkMj : Mk * Mj = algebraMap L (New.LocField w) (baseChangeQuat D L).b • Mi := by
    rw [← hMiMj, Matrix.mul_assoc, hMj2, Matrix.mul_smul, Matrix.mul_one]
  have hMjMk : Mj * Mk = -(algebraMap L (New.LocField w) (baseChangeQuat D L).b • Mi) := by
    rw [← hMiMj, ← Matrix.mul_assoc, hMjMi, Matrix.neg_mul, hMkMj]
  have hMk2 : Mk * Mk =
      (-(algebraMap L (New.LocField w) (baseChangeQuat D L).a *
        algebraMap L (New.LocField w) (baseChangeQuat D L).b)) • 1 := by
    calc Mk * Mk = (Mi * Mj) * Mk := by rw [hMiMj]
      _ = Mi * (Mj * Mk) := Matrix.mul_assoc _ _ _
      _ = -(algebraMap L (New.LocField w) (baseChangeQuat D L).a *
            algebraMap L (New.LocField w) (baseChangeQuat D L).b) • 1 := by
          rw [hMjMk, Matrix.mul_neg, Matrix.mul_smul, hMi2, smul_smul, ← neg_smul, mul_comm]
  have hto_add : ∀ x y, toF (x + y) = toF x + toF y := fun x y ↦ by
    dsimp only [toF]; simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, add_smul]; abel
  have hto_smul : ∀ (s : New.LocField w) x, toF (s • x) = s • toF x := fun s x ↦ by
    dsimp only [toF]; simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_add, smul_smul, smul_eq_mul]
  have hto_qE : ∀ r c : Fin 2, toF (qE r c) = matUnit (New.LocField w) r c := fun r c ↦ by
    set q := φ.symm (matUnit (New.LocField u) r c)
    have hq_eq : q.re • (1 : Matrix (Fin 2) (Fin 2) (New.LocField u)) + q.imI • φ quatUnitI +
        q.imJ • φ quatUnitJ + q.imK • φ quatUnitK = matUnit (New.LocField u) r c := by
      have hdec := congrArg φ (quat_decomp q)
      simp only [map_add, map_smul, map_one] at hdec
      exact hdec.symm.trans (φ.apply_symm_apply _)
    have hmap := congrArg (fun M ↦ M.map f) hq_eq
    have hmu : (matUnit (New.LocField u) r c).map f = matUnit (New.LocField w) r c := by
      ext i j; dsimp [matUnit]; split_ifs <;> simp
    rw [hmu] at hmap
    simpa [toF, qE, Mi, Mj, Mk, Matrix.map_add, hmap_smul, hmap_one] using hmap
  have hinv_add : ∀ A B, invF (A + B) = invF A + invF B := fun A B ↦ by
    simp only [invF, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  have hinv_smul : ∀ (s : New.LocField w) A, invF (s • A) = s • invF A := fun s A ↦ by
    simp only [invF, Matrix.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum]
  have hinv_map : ∀ q : D.atFinPlace u,
      invF ((φ q).map f) = ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩ := fun q ↦ by
    have hdec := congrArg φ.symm (mat_decomp (φ q))
    rw [φ.symm_apply_apply] at hdec
    simp only [map_sum, map_smul] at hdec
    have h_re := congrArg (fun z : D.atFinPlace u ↦ f z.re) hdec
    have h_i := congrArg (fun z : D.atFinPlace u ↦ f z.imI) hdec
    have h_j := congrArg (fun z : D.atFinPlace u ↦ f z.imJ) hdec
    have h_k := congrArg (fun z : D.atFinPlace u ↦ f z.imK) hdec
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · simp only [invF, qE, Fin.sum_univ_two, QuaternionAlgebra.re_add,
        QuaternionAlgebra.re_smul, Matrix.map_apply, smul_eq_mul]
      simpa [Fin.sum_univ_two, map_add, map_mul] using h_re.symm
    · simp only [invF, qE, Fin.sum_univ_two, QuaternionAlgebra.imI_add,
        QuaternionAlgebra.imI_smul, Matrix.map_apply, smul_eq_mul]
      simpa [Fin.sum_univ_two, map_add, map_mul] using h_i.symm
    · simp only [invF, qE, Fin.sum_univ_two, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imJ_smul, Matrix.map_apply, smul_eq_mul]
      simpa [Fin.sum_univ_two, map_add, map_mul] using h_j.symm
    · simp only [invF, qE, Fin.sum_univ_two, QuaternionAlgebra.imK_add,
        QuaternionAlgebra.imK_smul, Matrix.map_apply, smul_eq_mul]
      simpa [Fin.sum_univ_two, map_add, map_mul] using h_k.symm
  { toFun := toF
    invFun := invF
    left_inv := fun x ↦ by
      rw [quat_decomp x, hto_add, hto_add, hto_add, hto_smul, hto_smul, hto_smul, hto_smul,
        hinv_add, hinv_add, hinv_add, hinv_smul, hinv_smul, hinv_smul, hinv_smul]
      have h1 : toF 1 = (φ 1).map f := by simp [toF, hmap_one]
      have hI : toF quatUnitI = (φ quatUnitI).map f := by simp [toF, quatUnitI, Mi]
      have hJ : toF quatUnitJ = (φ quatUnitJ).map f := by simp [toF, quatUnitJ, Mj]
      have hK : toF quatUnitK = (φ quatUnitK).map f := by simp [toF, quatUnitK, Mk]
      rw [h1, hI, hJ, hK, hinv_map, hinv_map, hinv_map, hinv_map]
      ext <;> simp [quatUnitI, quatUnitJ, quatUnitK]
    right_inv := fun M ↦ by
      conv_rhs => rw [mat_decomp M]
      simp only [invF, Fin.sum_univ_two, hto_add, hto_smul, hto_qE]
    map_add' := hto_add
    map_mul' := fun x y ↦ by
      dsimp only [toF]
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
        QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, zero_mul, add_zero]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hMi2, hMj2, hMiMj, hMjMi, hMiMk, hMkMi, hMkMj, hMjMk,
        hMk2, smul_neg, smul_smul, add_smul, sub_smul, neg_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring_nf
    commutes' := fun r ↦ by
      simp only [toF, Algebra.algebraMap_eq_smul_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp }

/-- Adelic base-change inclusion `Dˣ(𝔸_F^f) →* (D ⊗_F L)ˣ(𝔸_L^f)`. -/
def baseChangeAdelic (D : QuatAlg F) (L : Type*) [Field L] [NumberField L] [Algebra F L] :
    D.QuatAdelic →* (baseChangeQuat D L).QuatAdelic :=
  let φ : D.AdelicRing →+* (baseChangeQuat D L).AdelicRing :=
    { toFun := fun x ↦ ⟨New.finAdeleIncl F L x.re, New.finAdeleIncl F L x.imI,
        New.finAdeleIncl F L x.imJ, New.finAdeleIncl F L x.imK⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y ↦ by
        have ha : New.finAdeleIncl F L (algebraMap F (New.𝔸f F) D.a) =
            algebraMap L (New.𝔸f L) (baseChangeQuat D L).a := by
          simp [baseChangeQuat]
        have hb : New.finAdeleIncl F L (algebraMap F (New.𝔸f F) D.b) =
            algebraMap L (New.𝔸f L) (baseChangeQuat D L).b := by
          simp [baseChangeQuat]
        ext <;> simp [ha, hb]
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp }
  Units.map φ.toMonoidHom

/-- Galois automorphism action on `(D ⊗_F L)ˣ(𝔸_L^f)` induced by `σ ∈ Gal(L/F)`. -/
def galoisAdelic (D : QuatAlg F) (σ : L ≃ₐ[F] L) :
    (baseChangeQuat D L).QuatAdelic ≃* (baseChangeQuat D L).QuatAdelic :=
  let φ (τ : L ≃ₐ[F] L) : (baseChangeQuat D L).AdelicRing →+* (baseChangeQuat D L).AdelicRing :=
    { toFun := fun x ↦ ⟨New.adeleMap (τ : L →+* L) x.re, New.adeleMap (τ : L →+* L) x.imI,
        New.adeleMap (τ : L →+* L) x.imJ, New.adeleMap (τ : L →+* L) x.imK⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y ↦ by
        have ha : New.adeleMap (τ : L →+* L) (algebraMap L (New.𝔸f L) (baseChangeQuat D L).a) =
            algebraMap L (New.𝔸f L) (baseChangeQuat D L).a := by
          rw [New.adeleMap_algebraMap]; simp [baseChangeQuat]
        have hb : New.adeleMap (τ : L →+* L) (algebraMap L (New.𝔸f L) (baseChangeQuat D L).b) =
            algebraMap L (New.𝔸f L) (baseChangeQuat D L).b := by
          rw [New.adeleMap_algebraMap]; simp [baseChangeQuat]
        ext <;> simp [ha, hb]
      map_zero' := by ext <;> simp
      map_add' := fun x y ↦ by ext <;> simp }
  { toFun := Units.map (φ σ).toMonoidHom
    invFun := Units.map (φ σ.symm).toMonoidHom
    left_inv := fun g ↦ Units.ext (QuaternionAlgebra.ext
      (New.adeleMap_ringEquiv_symm_apply_apply σ.toRingEquiv g.val.re)
      (New.adeleMap_ringEquiv_symm_apply_apply σ.toRingEquiv g.val.imI)
      (New.adeleMap_ringEquiv_symm_apply_apply σ.toRingEquiv g.val.imJ)
      (New.adeleMap_ringEquiv_symm_apply_apply σ.toRingEquiv g.val.imK))
    right_inv := fun g ↦ Units.ext (QuaternionAlgebra.ext
      (New.adeleMap_ringEquiv_symm_apply_apply σ.symm.toRingEquiv g.val.re)
      (New.adeleMap_ringEquiv_symm_apply_apply σ.symm.toRingEquiv g.val.imI)
      (New.adeleMap_ringEquiv_symm_apply_apply σ.symm.toRingEquiv g.val.imJ)
      (New.adeleMap_ringEquiv_symm_apply_apply σ.symm.toRingEquiv g.val.imK))
    map_mul' := map_mul _ }

/-- Pullback of an infinite place of `L` along `σ ∈ Gal(L/F)`. -/
def infPlaceComap (σ : L ≃ₐ[F] L) (τ : InfinitePlace L) : InfinitePlace L :=
  InfinitePlace.mk (τ.embedding.comp σ.toRingHom)

/-- Galois permutation `s_σ` on `QuatWeightSpace L (QuatWeight.parallel k)`. -/
def galoisWeightMap (σ : L ≃ₐ[F] L) (k : ℕ) :
    QuatWeightSpace L (QuatWeight.parallel k) →ₗ[ℂ] QuatWeightSpace L (QuatWeight.parallel k) where
  toFun v idx := v (fun τ ↦ idx (infPlaceComap σ.symm τ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BaseChangeQuat

end Lib.HilbertGalois.BaseChange
