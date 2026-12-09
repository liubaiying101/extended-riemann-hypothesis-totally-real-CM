module

public import Lib.General.Groups.RationalGL2.BigCellCech
public import Lib.General.Groups.RationalGL2.BigCellCover
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Explicit Laurent model and big-cell trivializations `eU0`, `eU01`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

/-- Explicit Laurent-polynomial transition map `R[X] × R[X] →ₗ[R] R[X, X⁻¹]` modeling the 2-open
Čech differential on `χ(a, b)`: `(p, q) ↦ p(T) - (-1)^a · T^{b - a} · q(T⁻¹)`. -/
noncomputable def charCechModel (a b : ℤ) :
    Polynomial R × Polynomial R →ₗ[R] LaurentPolynomial R :=
  let toLaurent : Polynomial R →ₗ[R] LaurentPolynomial R :=
    (Polynomial.aeval (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R)).toLinearMap
  let flipLaurent : Polynomial R →ₗ[R] LaurentPolynomial R :=
    (Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R)).toLinearMap
  let scale : LaurentPolynomial R →ₗ[R] LaurentPolynomial R :=
    LinearMap.mulLeft R (((-1 : R) ^ a.natAbs) • LaurentPolynomial.T (b - a))
  toLaurent.comp (LinearMap.fst R _ _) - (scale.comp flipLaurent).comp (LinearMap.snd R _ _)

lemma isUnit_borelDiag (i : Fin 2) : IsUnit (borelEntry R i i) :=
  (GroupLike.toUnits R (borelDiagGroupLike R i)).isUnit

lemma isUnit_toOU0_11 : IsUnit (toOU0 R (matEntry R 1 1)) :=
  IsLocalization.Away.algebraMap_isUnit (matEntry R 1 1)

lemma isUnit_toOU1_10 : IsUnit (toOU1 R (matEntry R 1 0)) :=
  IsLocalization.Away.algebraMap_isUnit (matEntry R 1 0)

lemma isUnit_det_OGL2 : IsUnit ((detGroupLike R : OGL2 R)) :=
  (GroupLike.toUnits R (detGroupLike R)).isUnit

lemma det_matEntry :
    matEntry R 0 0 * matEntry R 1 1 - matEntry R 0 1 * matEntry R 1 0 = (detGroupLike R : OGL2 R) := by
  rw [← TauCeti.GeneralLinear.det_genericMatrix, Matrix.det_fin_two]
  rfl

lemma gl2LeftBCoact_matEntry (i j : Fin 2) :
    gl2LeftBCoact R (matEntry R i j) =
      borelEntry R i 0 ⊗ₜ[R] matEntry R 0 j + borelEntry R i 1 ⊗ₜ[R] matEntry R 1 j := by
  have h := congrFun (congrFun (TauCeti.GeneralLinear.map_comul_genericMatrix R 2) i) j
  simp only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h
  change Algebra.TensorProduct.map (gl2ToB R).hom.toAlgHom (AlgHom.id R (OGL2 R))
      (Coalgebra.comul (R := R) (TauCeti.GeneralLinear.genericMatrix R 2 i j)) = _
  rw [h, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
  rfl

noncomputable def ogl2MkAlgHom {A : Type u} [CommRing A] [Algebra R A]
    (M : Matrix (Fin 2) (Fin 2) A) (hdet : IsUnit M.det) : OGL2 R →ₐ[R] A :=
  (TauCeti.GeneralLinear.generalLinearToPoint (R := R) 2
    (Matrix.GeneralLinearGroup.mk'' M hdet)).ofConv

lemma ogl2MkAlgHom_matEntry {A : Type u} [CommRing A] [Algebra R A]
    (M : Matrix (Fin 2) (Fin 2) A) (hdet : IsUnit M.det) (i j : Fin 2) :
    ogl2MkAlgHom R M hdet (matEntry R i j) = M i j := by
  simp [ogl2MkAlgHom, matEntry]

noncomputable def obMkAlgHom {A : Type u} [CommRing A] [Algebra R A]
    (M : Matrix (Fin 2) (Fin 2) A) (hdet : IsUnit M.det) (h10 : M 1 0 = 0) : OB R →ₐ[R] A :=
  Ideal.Quotient.liftₐ (TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal R 2).toIdeal
    (ogl2MkAlgHom R M hdet) (by
      intro x hx
      have hle := TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal_le_ker R 2
        (ogl2MkAlgHom R M hdet).toRingHom fun i j hij ↦ by
          have hij' : i = 1 ∧ j = 0 := by fin_cases i <;> fin_cases j <;> simp_all
          rw [hij'.1, hij'.2, ← TauCeti.GeneralLinear.genericMatrix_apply]
          change (ogl2MkAlgHom R M hdet) (matEntry R 1 0) = 0
          rw [ogl2MkAlgHom_matEntry]; exact h10
      exact hle hx)

lemma obMkAlgHom_borelEntry {A : Type u} [CommRing A] [Algebra R A]
    (M : Matrix (Fin 2) (Fin 2) A) (hdet : IsUnit M.det) (h10 : M 1 0 = 0) (i j : Fin 2) :
    obMkAlgHom R M hdet h10 (borelEntry R i j) = M i j := by
  change (obMkAlgHom R M hdet h10)
    ((TauCeti.GeneralLinear.UpperTriangular.coordinateMap R 2).hom (matEntry R i j)) = M i j
  rw [TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]
  exact ogl2MkAlgHom_matEntry R M hdet i j

lemma ogl2_algHom_ext {A : Type u} [CommRing A] [Algebra R A]
    {f g : OGL2 R →ₐ[R] A} (h : ∀ i j : Fin 2, f (matEntry R i j) = g (matEntry R i j)) :
    f = g :=
  TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext R 2 fun i j ↦ by
    simpa [matEntry, TauCeti.GeneralLinear.genericMatrix_apply] using h i j

lemma ob_algHom_ext {A : Type u} [CommRing A] [Algebra R A]
    {f g : OB R →ₐ[R] A} (h : ∀ i j : Fin 2, f (borelEntry R i j) = g (borelEntry R i j)) :
    f = g := by
  have hcomp := ogl2_algHom_ext R (f := f.comp (gl2ToB R).hom.toAlgHom)
    (g := g.comp (gl2ToB R).hom.toAlgHom) h
  ext x
  have hsurj : Function.Surjective (gl2ToB R).hom.toAlgHom := by
    change Function.Surjective (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R 2).hom
    rw [TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]
    exact Ideal.Quotient.mk_surjective
  obtain ⟨y, rfl⟩ := hsurj x
  exact congrArg (fun k : OGL2 R →ₐ[R] A ↦ k y) hcomp

lemma locAway_algHom_ext {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (s : A) {f g : Localization.Away s →ₐ[R] B}
    (h : f.comp (IsScalarTower.toAlgHom R A (Localization.Away s)) =
      g.comp (IsScalarTower.toAlgHom R A (Localization.Away s))) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers s)
  ext a
  exact congrArg (fun k : A →ₐ[R] B ↦ k a) h

lemma isUnit_det2 {A : Type u} [CommRing A] (a b c d : A)
    (h : IsUnit (a * d - b * c)) : IsUnit !![a, b; c, d].det := by
  simpa [Matrix.det_fin_two] using h

lemma isUnit_tmul_left {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {a : A} (ha : IsUnit a) : IsUnit (a ⊗ₜ[R] (1 : B)) :=
  ha.map (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)

lemma isUnit_tmul_right {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {b : B} (hb : IsUnit b) : IsUnit ((1 : A) ⊗ₜ[R] b) :=
  hb.map (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)

lemma map_inv_of_map_eq {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (u : Aˣ) (v : Bˣ) (h : f u = v) : f (↑u⁻¹ : A) = (↑v⁻¹ : B) := by
  calc f (↑u⁻¹ : A) = f (↑u⁻¹ : A) * ((v : B) * (↑v⁻¹ : B)) := by simp
    _ = (f (↑u⁻¹ : A) * (v : B)) * (↑v⁻¹ : B) := by rw [mul_assoc]
    _ = 1 * (↑v⁻¹ : B) := by rw [← h, ← map_mul, Units.inv_mul, map_one]
    _ = (↑v⁻¹ : B) := one_mul _

noncomputable def laurentAlgHom {A : Type u} [CommRing A] [Algebra R A]
    (u : A) (hu : IsUnit u) : LaurentPolynomial R →ₐ[R] A :=
  { LaurentPolynomial.eval₂ (algebraMap R A) hu.unit with
    commutes' := fun r ↦ by simp [LaurentPolynomial.algebraMap_apply] }

lemma det_ob_tmul {K : Type u} [CommRing K] [Algebra R K] (a : K) :
    ((borelEntry R 0 0 ⊗ₜ[R] 1 + borelEntry R 0 1 ⊗ₜ[R] a) * (borelEntry R 1 1 ⊗ₜ[R] 1) -
      (borelEntry R 0 1 ⊗ₜ[R] 1) * (borelEntry R 1 1 ⊗ₜ[R] a)) =
    (borelEntry R 0 0 * borelEntry R 1 1) ⊗ₜ[R] 1 := by
  rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, add_sub_cancel_right]

noncomputable def eU0CellMat {K : Type u} [CommRing K] [Algebra R K] (k : K) :
    Matrix (Fin 2) (Fin 2) (OB R ⊗[R] K) :=
  !![borelEntry R 0 0 ⊗ₜ[R] 1 + borelEntry R 0 1 ⊗ₜ[R] k, borelEntry R 0 1 ⊗ₜ[R] 1;
    borelEntry R 1 1 ⊗ₜ[R] k, borelEntry R 1 1 ⊗ₜ[R] 1]

lemma isUnit_eU0CellMat {K : Type u} [CommRing K] [Algebra R K] (k : K) :
    IsUnit (eU0CellMat R k).det :=
  isUnit_det2 _ _ _ _ (by
    simp only [add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      add_sub_cancel_right]
    exact isUnit_tmul_left R ((isUnit_borelDiag R 0).mul (isUnit_borelDiag R 1)))

noncomputable def eU0CellFwd {K : Type u} [CommRing K] [Algebra R K]
    (s : OGL2 R) (k : K)
    (hsf : ∀ n : ℕ, IsUnit (ogl2MkAlgHom R (eU0CellMat R k) (isUnit_eU0CellMat R k) (s ^ n))) :
    Localization.Away s →ₐ[R] OB R ⊗[R] K :=
  IsLocalization.liftAlgHom (M := Submonoid.powers s)
    (f := ogl2MkAlgHom R (eU0CellMat R k) (isUnit_eU0CellMat R k)) (by
      rintro ⟨_, n, rfl⟩; exact hsf n)

lemma eU0CellFwd_matEntry {K : Type u} [CommRing K] [Algebra R K]
    (s : OGL2 R) (k : K)
    (hsf : ∀ n : ℕ, IsUnit (ogl2MkAlgHom R (eU0CellMat R k) (isUnit_eU0CellMat R k) (s ^ n)))
    (a b : Fin 2) :
    eU0CellFwd R s k hsf (algebraMap (OGL2 R) (Localization.Away s) (matEntry R a b)) =
      eU0CellMat R k a b := by
  rw [eU0CellFwd, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact ogl2MkAlgHom_matEntry R (eU0CellMat R k) (isUnit_eU0CellMat R k) a b

noncomputable def eU0CellEquiv {K : Type u} [CommRing K] [Algebra R K]
    (s : OGL2 R) (k : K) (hs : IsUnit (algebraMap (OGL2 R) (Localization.Away s) (matEntry R 1 1)))
    (hsf : ∀ n : ℕ, IsUnit (ogl2MkAlgHom R (eU0CellMat R k) (isUnit_eU0CellMat R k) (s ^ n)))
    (bwdK : K →ₐ[R] Localization.Away s)
    (hbwdK : bwdK k = algebraMap (OGL2 R) (Localization.Away s) (matEntry R 1 0) * (↑hs.unit⁻¹))
    (hk_ext : ∀ f g : K →ₐ[R] OB R ⊗[R] K, f k = g k → f = g) :
    Localization.Away s ≃ₐ[R] OB R ⊗[R] K :=
  let b00 := borelEntry R 0 0; let b01 := borelEntry R 0 1; let b11 := borelEntry R 1 1
  let A := Localization.Away s
  let toA : OGL2 R →ₐ[R] A := IsScalarTower.toAlgHom R (OGL2 R) A
  let M := eU0CellMat R k
  have hdet := isUnit_eU0CellMat R k
  let fwd := eU0CellFwd R s k hsf
  let u11 := hs.unit
  let d : A := toA (detGroupLike R : OGL2 R)
  let MB : Matrix (Fin 2) (Fin 2) A := !![d * (↑u11⁻¹ : A), toA (matEntry R 0 1); 0, toA (matEntry R 1 1)]
  have hdetB : IsUnit MB.det := isUnit_det2 _ _ _ _ (by
    have h : d * (↑u11⁻¹ : A) * toA (matEntry R 1 1) - toA (matEntry R 0 1) * 0 = d := by
      rw [mul_zero, sub_zero, mul_assoc, show (↑u11⁻¹ : A) * toA (matEntry R 1 1) = 1 from u11.inv_mul,
        mul_one]
    rw [h]; exact (isUnit_det_OGL2 R).map toA)
  let bwdB := obMkAlgHom R MB hdetB rfl
  have hbwdB (i j : Fin 2) : bwdB (borelEntry R i j) = MB i j := obMkAlgHom_borelEntry R MB hdetB rfl i j
  let bwd : OB R ⊗[R] K →ₐ[R] A := Algebra.TensorProduct.lift bwdB bwdK fun _ _ ↦ Commute.all _ _
  have hfwd (i j : Fin 2) : fwd (toA (matEntry R i j)) = M i j :=
    eU0CellFwd_matEntry R s k hsf i j
  let v11 := Units.map (Algebra.TensorProduct.includeLeft : OB R →ₐ[R] OB R ⊗[R] K).toMonoidHom
    (isUnit_borelDiag R 1).unit
  have hfu11 : fwd (↑u11⁻¹ : A) = (↑(isUnit_borelDiag R 1).unit⁻¹ : OB R) ⊗ₜ[R] (1 : K) :=
    map_inv_of_map_eq fwd.toRingHom u11 v11 (hfwd 1 1)
  have hfd : fwd d = (b00 * b11) ⊗ₜ[R] 1 := by
    rw [show d = toA (matEntry R 0 0) * toA (matEntry R 1 1) - toA (matEntry R 0 1) * toA (matEntry R 1 0) by
      rw [← map_mul, ← map_mul, ← map_sub, det_matEntry]]
    rw [map_sub, map_mul, map_mul, hfwd 0 0, hfwd 1 1, hfwd 0 1, hfwd 1 0]
    exact det_ob_tmul R k
  AlgEquiv.ofAlgHom fwd bwd
    (Algebra.TensorProduct.ext
      (ob_algHom_ext R fun i j ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.lift_tmul, map_one, mul_one, bwd]
        rw [hbwdB]
        match i, j with
        | 0, 0 =>
          change fwd (d * ↑u11⁻¹) = b00 ⊗ₜ[R] 1
          rw [map_mul, hfd, hfu11, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc,
            show b11 * (↑(isUnit_borelDiag R 1).unit⁻¹ : OB R) = 1 from (isUnit_borelDiag R 1).unit.mul_inv,
            mul_one]
        | 0, 1 => exact hfwd 0 1
        | 1, 0 => simp [MB, borelEntry_one_zero]
        | 1, 1 => exact hfwd 1 1)
      (hk_ext _ _ (by
        change fwd (bwd (1 ⊗ₜ[R] k)) = 1 ⊗ₜ[R] k
        simp only [bwd, Algebra.TensorProduct.lift_tmul, map_one, one_mul, hbwdK, map_mul]
        rw [show algebraMap (OGL2 R) A (matEntry R 1 0) = toA (matEntry R 1 0) from rfl,
          hfwd 1 0, hfu11]
        change (b11 ⊗ₜ[R] k) * ((↑(isUnit_borelDiag R 1).unit⁻¹ : OB R) ⊗ₜ[R] 1) = 1 ⊗ₜ[R] k
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          show b11 * (↑(isUnit_borelDiag R 1).unit⁻¹ : OB R) = 1 from (isUnit_borelDiag R 1).unit.mul_inv])))
    (locAway_algHom_ext R s <| ogl2_algHom_ext R fun i j ↦ by
      change bwd (fwd (toA (matEntry R i j))) = toA (matEntry R i j)
      rw [hfwd]
      have hu : (↑u11⁻¹ : A) * toA (matEntry R 1 1) = 1 := u11.inv_mul
      have hu' : toA (matEntry R 1 1) * (↑u11⁻¹ : A) = 1 := u11.mul_inv
      have hM00 : M 0 0 = b00 ⊗ₜ[R] 1 + b01 ⊗ₜ[R] k := rfl
      have hM01 : M 0 1 = b01 ⊗ₜ[R] 1 := rfl
      have hM10 : M 1 0 = b11 ⊗ₜ[R] k := rfl
      have hM11 : M 1 1 = b11 ⊗ₜ[R] 1 := rfl
      match i, j with
      | 0, 0 =>
        rw [hM00, map_add]
        change bwdB (borelEntry R 0 0) * bwdK 1 + bwdB (borelEntry R 0 1) * bwdK k = toA (matEntry R 0 0)
        rw [map_one, mul_one, hbwdK, hbwdB 0 0, hbwdB 0 1]
        change (d * ↑u11⁻¹) + toA (matEntry R 0 1) * (toA (matEntry R 1 0) * ↑u11⁻¹) = toA (matEntry R 0 0)
        simp only [d, ← det_matEntry, map_sub, map_mul]
        rw [sub_mul, mul_assoc, hu', mul_one]; ring
      | 0, 1 =>
        rw [hM01]
        change bwdB (borelEntry R 0 1) * bwdK 1 = toA (matEntry R 0 1)
        rw [map_one, mul_one, hbwdB 0 1]; rfl
      | 1, 0 =>
        rw [hM10]
        change bwdB (borelEntry R 1 1) * bwdK k = toA (matEntry R 1 0)
        rw [hbwdK, hbwdB 1 1]
        change toA (matEntry R 1 1) * (toA (matEntry R 1 0) * ↑u11⁻¹) = toA (matEntry R 1 0)
        rw [mul_comm (toA (matEntry R 1 0)), ← mul_assoc, hu', one_mul]
      | 1, 1 =>
        rw [hM11]
        change bwdB (borelEntry R 1 1) * bwdK 1 = toA (matEntry R 1 1)
        rw [map_one, mul_one, hbwdB 1 1]; rfl)

lemma eU0CellEquiv_matEntry {K : Type u} [CommRing K] [Algebra R K]
    (s : OGL2 R) (k : K) (hs) (hsf) (bwdK) (hbwdK) (hk_ext) (a b : Fin 2) :
    eU0CellEquiv R s k hs hsf bwdK hbwdK hk_ext
        (algebraMap (OGL2 R) (Localization.Away s) (matEntry R a b)) =
      eU0CellMat R k a b :=
  eU0CellFwd_matEntry R s k hsf a b

noncomputable def eU0 : OU0 R ≃ₐ[R] OB R ⊗[R] Polynomial R :=
  eU0CellEquiv R (matEntry R 1 1) Polynomial.X (isUnit_toOU0_11 R)
    (fun n ↦ by rw [map_pow, ogl2MkAlgHom_matEntry]; exact (isUnit_tmul_left R (isUnit_borelDiag R 1)).pow n)
    (Polynomial.aeval (toOU0 R (matEntry R 1 0) * ↑(isUnit_toOU0_11 R).unit⁻¹))
    (Polynomial.aeval_X _)
    (fun _ _ h ↦ Polynomial.algHom_ext h)

noncomputable def eU01 : OU01 R ≃ₐ[R] OB R ⊗[R] LaurentPolynomial R :=
  let u11 := isUnit_toOU01_11 R; let u10 := isUnit_toOU01_10 R
  eU0CellEquiv R (matEntry R 1 0 * matEntry R 1 1) (LaurentPolynomial.T 1) u11
    (fun n ↦ by
      rw [map_pow, map_mul, ogl2MkAlgHom_matEntry, ogl2MkAlgHom_matEntry]
      change IsUnit (((borelEntry R 1 1 ⊗ₜ[R] LaurentPolynomial.T 1) * (borelEntry R 1 1 ⊗ₜ[R] 1)) ^ n)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have h11 : IsUnit ((borelEntry R 1 1 * borelEntry R 1 1) ⊗ₜ[R] (1 : LaurentPolynomial R)) :=
        isUnit_tmul_left R ((isUnit_borelDiag R 1).mul (isUnit_borelDiag R 1))
      have hT : IsUnit ((1 : OB R) ⊗ₜ[R] (LaurentPolynomial.T 1 : LaurentPolynomial R)) :=
        isUnit_tmul_right R (B := LaurentPolynomial R) (by simpa using LaurentPolynomial.isUnit_T (R := R) 1)
      convert (h11.mul hT).pow n using 2
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    (laurentAlgHom R (toOU01 R (matEntry R 1 0) * ↑u11.unit⁻¹) (u10.mul u11.unit⁻¹.isUnit))
    (by simp [laurentAlgHom])
    (fun f g h ↦ AlgHom.ext fun p ↦ by
      have h1m : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) * LaurentPolynomial.T (-1) = 1 := by
        rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
      have hTm : f (LaurentPolynomial.T (-1)) = g (LaurentPolynomial.T (-1)) := by
        calc f (LaurentPolynomial.T (-1))
            = f (LaurentPolynomial.T (-1)) * (g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1))) := by
              rw [← map_mul, h1m, map_one, mul_one]
          _ = (f (LaurentPolynomial.T (-1)) * f (LaurentPolynomial.T 1)) * g (LaurentPolynomial.T (-1)) := by
              rw [h, mul_assoc]
          _ = g (LaurentPolynomial.T (-1)) := by
              rw [← map_mul, mul_comm (LaurentPolynomial.T (-1)), h1m, map_one, one_mul]
      have hT (n : ℤ) : f (LaurentPolynomial.T n) = g (LaurentPolynomial.T n) := by
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih => rw [LaurentPolynomial.T_add, map_mul, map_mul, ih, h]
        | pred n ih => rw [sub_eq_add_neg, LaurentPolynomial.T_add, map_mul, map_mul, ih, hTm]
      induction p using LaurentPolynomial.induction_on' with
      | add p q hp hq => simp only [map_add, hp, hq]
      | C_mul_T n r => rw [LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def, map_smul, map_smul, hT])


end RationalGL2
