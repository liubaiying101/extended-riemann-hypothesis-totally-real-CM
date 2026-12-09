module

public import Lib.General.Groups.RationalGL2.MatrixCoordRing
public import Lib.General.Groups.RationalGL2.RationalModules
import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
import Mathlib.Tactic.Lemma

/-!
# Helper part 1 for `MatrixCoordProps`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixCoordPropsHelper

universe u

section

variable (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀] [Algebra R R₀] {r : ℕ}

lemma detGroupLike_mul_antipode :
    (detGroupLike R : OGL2 R) * HopfAlgebra.antipode R (detGroupLike R : OGL2 R) = 1 := by
  rw [← TauCeti.GeneralLinear.ringInverse_det_genericMatrix R 2,
    ← TauCeti.GeneralLinear.det_genericMatrix R 2]
  obtain ⟨u, hu⟩ := TauCeti.GeneralLinear.isUnit_det_genericMatrix R 2
  rw [← hu, Ring.inverse_unit, Units.mul_inv]

lemma gl2ToB_antipode_matEntry (b q : Fin 2) :
    (gl2ToB R).hom (HopfAlgebra.antipode R (matEntry R b q)) =
      (weightChar R (-1) (-1) : OB R) *
        !![borelEntry R 1 1, -borelEntry R 0 1; 0, borelEntry R 0 0] b q := by
  have hdet : (gl2ToB R).hom (HopfAlgebra.antipode R (detGroupLike R : OGL2 R)) =
      (weightChar R (-1) (-1) : OB R) := by
    have hb := congrArg (gl2ToB R).hom (detGroupLike_mul_antipode R)
    rw [map_mul, map_one, map_detGroupLike_gl2ToB] at hb
    have h := congrArg ((weightChar R (-1) (-1) : OB R) * ·) hb
    rw [← mul_assoc, mul_one] at h
    have hw : (weightChar R (-1) (-1) : OB R) * (weightChar R 1 1 : OB R) = 1 := by
      change ((weightChar R (-1) (-1) * weightChar R 1 1 : GroupLike R (OB R)) : OB R) = 1
      rw [← weightChar_add, neg_add_cancel, weightChar_zero, GroupLike.val_one]
    rwa [hw, one_mul] at h
  rw [matEntry, TauCeti.GeneralLinear.antipode_genericMatrix R 2 b q, map_mul, hdet]
  congr 1
  have hadj := congrFun (congrFun (RingHom.map_adjugate (gl2ToB R).hom.toAlgHom.toRingHom
    (TauCeti.GeneralLinear.genericMatrix R 2)) b) q
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    BialgHom.coe_toAlgHom] at hadj
  rw [hadj, Matrix.adjugate_fin_two]
  have h10 : (TauCeti.GeneralLinear.genericMatrix R 2).map (gl2ToB R).hom 1 0 = 0 :=
    borelEntry_one_zero R
  fin_cases b <;> fin_cases q <;> simp [borelEntry, matEntry]
  simpa [borelEntry, matEntry] using h10

lemma borelEntry_zero_zero : borelEntry R 0 0 = (weightChar R 1 0 : OB R) := by
  simp [weightChar, borelDiagGroupLike]

lemma borelEntry_one_one : borelEntry R 1 1 = (weightChar R 0 1 : OB R) := by
  simp [weightChar, borelDiagGroupLike]

lemma gl2ToB_antipode_matEntry_zero_zero :
    (gl2ToB R).hom (HopfAlgebra.antipode R (matEntry R 0 0)) = (weightChar R (-1) 0 : OB R) := by
  rw [gl2ToB_antipode_matEntry]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    borelEntry_one_one R]
  change ((weightChar R (-1) (-1) * weightChar R 0 1 : GroupLike R (OB R)) : OB R) = _
  rw [← weightChar_add]; simp

lemma gl2ToB_antipode_matEntry_one_one :
    (gl2ToB R).hom (HopfAlgebra.antipode R (matEntry R 1 1)) = (weightChar R 0 (-1) : OB R) := by
  rw [gl2ToB_antipode_matEntry]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    borelEntry_zero_zero R]
  change ((weightChar R (-1) (-1) * weightChar R 1 0 : GroupLike R (OB R)) : OB R) = _
  rw [← weightChar_add]; simp

lemma borelCoact_matX (i : Fin r) (a b : Fin 2) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (matrixCoordExtObj R R₀ r))
        (MvPolynomial.X (i, a, b)) =
      ∑ p : Fin 2, ∑ q : Fin 2,
        (MvPolynomial.X (i, p, q) : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R]
          (borelEntry R p a * (gl2ToB R).hom (HopfAlgebra.antipode R (matEntry R b q))) := by
  let _ := matrixCoordComodule R R₀ r
  erw [TauCeti.Comodule.corestrict_coact_apply (M := matrixCoordRing R₀ r)
    (gl2ToB R).hom.toCoalgHom (MvPolynomial.X (i, a, b))]
  change TensorProduct.map LinearMap.id (gl2ToB R).hom.toLinearMap
      (matrixCoordCoactAlgHom R R₀ r (MvPolynomial.X (i, a, b))) = _
  rw [matrixCoordCoactAlgHom_X]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  change _ ⊗ₜ[R] (gl2ToB R).hom (matEntry R p a * HopfAlgebra.antipode R (matEntry R b q)) = _
  rw [map_mul]; rfl

/-- Under `resB`, `bᵢ` scales by the twist character `χ(1, -1) = twistChar R 1`. -/
theorem borelCoact_matB (i : Fin r) :
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (matrixCoordExtObj R R₀ r))
        (matB R₀ i) =
      (matB R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] (twistChar R 1 : OB R) := by
  have h10 : (gl2ToB R).hom (HopfAlgebra.antipode R (matEntry R 1 0)) = 0 := by
    rw [gl2ToB_antipode_matEntry]; simp
  change TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (matrixCoordExtObj R R₀ r))
      (MvPolynomial.X (i, (0 : Fin 2), (1 : Fin 2))) = _
  rw [borelCoact_matX]
  simp only [Fin.sum_univ_two, borelEntry_one_zero R, h10, mul_zero, zero_mul,
    TensorProduct.tmul_zero, add_zero, zero_add]
  rw [borelEntry_zero_zero R, gl2ToB_antipode_matEntry_one_one R]
  change (MvPolynomial.X (i, 0, 1) : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R]
      ((weightChar R 1 0 * weightChar R 0 (-1) : GroupLike R (OB R)) : OB R) = _
  rw [← weightChar_add]; simp [twistChar]; rfl

/-- Under `resB`, `aᵢ` is `B`-invariant modulo `(bᵢ)`. -/
theorem borelCoact_matA (i : Fin r) :
    ∃ u : OB R,
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (matrixCoordExtObj R R₀ r))
          (matA R₀ i) =
        (matA R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] (1 : OB R) +
          (matB R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] u := by
  refine ⟨borelEntry R 0 0 * (gl2ToB R).hom (HopfAlgebra.antipode R (matEntry R 0 1)), ?_⟩
  rw [matA, borelCoact_matX]
  simp only [Fin.sum_univ_two, borelEntry_one_zero R, zero_mul, TensorProduct.tmul_zero, add_zero]
  rw [borelEntry_zero_zero R, gl2ToB_antipode_matEntry_zero_zero R]
  have h1 : (weightChar R 1 0 : OB R) * (weightChar R (-1) 0 : OB R) = 1 := by
    change ((weightChar R 1 0 * weightChar R (-1) 0 : GroupLike R (OB R)) : OB R) = 1
    rw [← weightChar_add, add_neg_cancel, add_zero, weightChar_zero, GroupLike.val_one]
  rw [h1]; rfl

/-- Under `resB`, `dᵢ` is `B`-invariant modulo `(bᵢ)`. -/
theorem borelCoact_matD (i : Fin r) :
    ∃ u : OB R,
      TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (matrixCoordExtObj R R₀ r))
          (matD R₀ i) =
        (matD R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] (1 : OB R) +
          (matB R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ⊗ₜ[R] u := by
  refine ⟨borelEntry R 0 1 * (gl2ToB R).hom (HopfAlgebra.antipode R (matEntry R 1 1)), ?_⟩
  have h10 : (gl2ToB R).hom (HopfAlgebra.antipode R (matEntry R 1 0)) = 0 := by
    rw [gl2ToB_antipode_matEntry]; simp
  rw [matD, borelCoact_matX]
  simp only [Fin.sum_univ_two, h10, mul_zero, TensorProduct.tmul_zero, zero_add]
  rw [borelEntry_one_one R, gl2ToB_antipode_matEntry_one_one R]
  have h1 : (weightChar R 0 1 : OB R) * (weightChar R 0 (-1) : OB R) = 1 := by
    change ((weightChar R 0 1 * weightChar R 0 (-1) : GroupLike R (OB R)) : OB R) = 1
    rw [← weightChar_add, add_zero, add_neg_cancel, weightChar_zero, GroupLike.val_one]
  rw [h1, add_comm]; rfl

/-- Under the diagonal torus `T`, `cᵢ` has weight `(-1, 1)`. -/
theorem matC_mem_borelWeightSpace (i : Fin r) :
    (matC R₀ i : (resB R).obj (matrixCoordExtObj R R₀ r)) ∈
      borelWeightSpace R ((resB R).obj (matrixCoordExtObj R R₀ r)) (-1) 1 := by
  erw [mem_borelWeightSpace, mem_tWeightSpace]
  let fT := (TauCeti.GeneralLinear.diagonalTorusCoordinateMap (R := R) (N := 2)).hom
  have hfT_eq (x : OGL2 R) : (bToT R).hom ((gl2ToB R).hom x) = fT x :=
    congrArg (fun g ↦ g.hom x)
      (TauCeti.GeneralLinear.UpperTriangular.coordinateMap_comp_diagonalTorusCoordinateMap R 2)
  have hfT_X (a b : Fin 2) : fT (matEntry R a b) =
      if a = b then MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up a) (1 : ℤ))) (1 : R)
      else 0 := by
    rw [matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
    exact TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X (R := R) (N := 2) a b
  have hfT_det : fT (HopfAlgebra.antipode R (detGroupLike R : OGL2 R)) =
      MonoidAlgebra.single (torusWeight.{u} (-1) (-1)) (1 : R) := by
    have h1 := congrArg fT (detGroupLike_mul_antipode R)
    rw [map_mul, map_one, ← hfT_eq, map_detGroupLike_gl2ToB, bToT_weightChar] at h1
    have h2 := congrArg (MonoidAlgebra.single (torusWeight.{u} (-1) (-1)) (1 : R) * ·) h1
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, ← torusWeight_add, neg_add_cancel,
      torusWeight_zero, mul_one, ← MonoidAlgebra.one_def, one_mul, mul_one] at h2
    exact h2
  have hfT_adj (b q : Fin 2) : fT ((TauCeti.GeneralLinear.genericMatrix R 2).adjugate b q) =
      ((TauCeti.GeneralLinear.genericMatrix R 2).map fT).adjugate b q := by
    have h := congrFun (congrFun (RingHom.map_adjugate fT.toAlgHom.toRingHom
      (TauCeti.GeneralLinear.genericMatrix R 2)) b) q
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using h
  have hfT_S00 : fT (HopfAlgebra.antipode R (matEntry R 0 0)) =
      MonoidAlgebra.single (torusWeight.{u} (-1) 0) (1 : R) := by
    rw [matEntry, TauCeti.GeneralLinear.antipode_genericMatrix R 2 0 0, map_mul, hfT_det,
      hfT_adj, Matrix.adjugate_fin_two]
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    have h11 : fT (TauCeti.GeneralLinear.genericMatrix R 2 1 1) =
        MonoidAlgebra.single (torusWeight.{u} 0 1) (1 : R) := by
      simpa [matEntry, torusWeight] using hfT_X 1 1
    rw [h11, MonoidAlgebra.single_mul_single, ← torusWeight_add, mul_one]; simp
  have hfT_S01 : fT (HopfAlgebra.antipode R (matEntry R 0 1)) = 0 := by
    rw [matEntry, TauCeti.GeneralLinear.antipode_genericMatrix R 2 0 1, map_mul,
      hfT_adj, Matrix.adjugate_fin_two]
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h01 : fT (TauCeti.GeneralLinear.genericMatrix R 2 0 1) = 0 := by
      simpa [matEntry] using hfT_X 0 1
    rw [h01, neg_zero, mul_zero]
  have hco : TauCeti.Comodule.coact (R := R) (C := OT R)
      (M := (resT R).obj ((resB R).obj (matrixCoordExtObj R R₀ r))) (matC R₀ i) =
      TensorProduct.map LinearMap.id fT.toLinearMap (matrixCoordCoactAlgHom R R₀ r (matC R₀ i)) := by
    let _ := matrixCoordComodule R R₀ r
    erw [TauCeti.Comodule.corestrict_coact_apply (M := (resB R).obj (matrixCoordExtObj R R₀ r))
      (bToT R).hom.toCoalgHom (matC R₀ i)]
    erw [TauCeti.Comodule.corestrict_coact_apply (M := matrixCoordRing R₀ r)
      (gl2ToB R).hom.toCoalgHom (matC R₀ i)]
    change (TensorProduct.map LinearMap.id (bToT R).hom.toLinearMap)
        ((TensorProduct.map LinearMap.id (gl2ToB R).hom.toLinearMap)
          (matrixCoordCoactAlgHom R R₀ r (matC R₀ i))) = _
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
    have hcomp : (bToT R).hom.toLinearMap ∘ₗ (gl2ToB R).hom.toLinearMap = fT.toLinearMap :=
      LinearMap.ext hfT_eq
    rw [hcomp]
  erw [hco]
  rw [matC, matrixCoordCoactAlgHom_X, map_sum]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
  have hterm (p q : Fin 2) :
      fT.toLinearMap (matEntry R p 1 * HopfAlgebra.antipode R (matEntry R 0 q)) =
        fT (matEntry R p 1) * fT (HopfAlgebra.antipode R (matEntry R 0 q)) := map_mul fT _ _
  simp_rw [hterm, hfT_X]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp only [Fin.sum_univ_two, h01, ↓reduceIte, zero_mul, TensorProduct.tmul_zero, zero_add,
    hfT_S00, hfT_S01, mul_zero, add_zero]
  rw [MonoidAlgebra.single_mul_single, one_mul, ← matC]
  refine congrArg (fun g ↦ (matC R₀ i : (resT R).obj ((resB R).obj (matrixCoordExtObj R R₀ r))) ⊗ₜ[R]
    MonoidAlgebra.single g (1 : R)) ?_
  apply Multiplicative.toAdd.injective
  ext k; fin_cases k <;> simp [torusWeight]

lemma matrixCoordCoact_coordMat (i : Fin r) :
    (coordMat R₀ i).map (matrixCoordCoactAlgHom R R₀ r) =
      Matrix.transpose ((TauCeti.GeneralLinear.genericMatrix R 2).map
        (Algebra.TensorProduct.includeRight : OGL2 R →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R)) *
        (coordMat R₀ i).map
          (Algebra.TensorProduct.includeLeft : matrixCoordRing R₀ r →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R) *
        Matrix.transpose (((TauCeti.GeneralLinear.genericMatrix R 2)⁻¹).map
          (Algebra.TensorProduct.includeRight : OGL2 R →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R)) := by
  ext a b
  simp only [Matrix.map_apply, coordMat, Matrix.of_apply, matrixCoordCoactAlgHom_X, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← TauCeti.GeneralLinear.map_antipode_genericMatrix R 2, Matrix.map_apply,
    HopfAlgebra.antipodeAlgHom_apply]
  simp only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, matEntry]

lemma gl2_conjugation_left_inv :
    Matrix.transpose ((TauCeti.GeneralLinear.genericMatrix R 2).map
        (Algebra.TensorProduct.includeRight : OGL2 R →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R)) *
      Matrix.transpose (((TauCeti.GeneralLinear.genericMatrix R 2)⁻¹).map
        (Algebra.TensorProduct.includeRight : OGL2 R →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R)) = 1 := by
  rw [← Matrix.transpose_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply,
    ← map_mul, Matrix.nonsing_inv_mul _ (TauCeti.GeneralLinear.isUnit_det_genericMatrix R 2),
    map_one, Matrix.transpose_one]

lemma gl2_conjugation_right_inv :
    Matrix.transpose (((TauCeti.GeneralLinear.genericMatrix R 2)⁻¹).map
        (Algebra.TensorProduct.includeRight : OGL2 R →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R)) *
      Matrix.transpose ((TauCeti.GeneralLinear.genericMatrix R 2).map
        (Algebra.TensorProduct.includeRight : OGL2 R →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R)) = 1 := by
  rw [← Matrix.transpose_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply,
    ← map_mul, Matrix.mul_nonsing_inv _ (TauCeti.GeneralLinear.isUnit_det_genericMatrix R 2),
    map_one, Matrix.transpose_one]

/-- `det(ρᵢ)` is `GL₂`-invariant in `R₀[M₂ʳ]`. -/
theorem mem_fixedSubcomodule_matDet (i : Fin r) :
    (matDet R₀ i : matrixCoordExtObj R R₀ r) ∈
      TauCeti.Comodule.fixedSubcomodule R (OGL2 R) (matrixCoordExtObj R R₀ r) := by
  erw [TauCeti.Comodule.mem_fixedSubcomodule (R := R) (C := OGL2 R) (M := matrixCoordExtObj R R₀ r)]
  change matrixCoordCoactAlgHom R R₀ r (coordMat R₀ i).det =
    (matDet R₀ i : matrixCoordRing R₀ r) ⊗ₜ[R] (1 : OGL2 R)
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, matrixCoordCoact_coordMat, Matrix.det_mul,
    Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, gl2_conjugation_left_inv R R₀, Matrix.det_one,
    one_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  rfl

/-- `tr(ρ_{i₁} ⋯ ρ_{iₘ})` is `GL₂`-invariant in `R₀[M₂ʳ]`. -/
theorem mem_fixedSubcomodule_matTrWord (w : List (Fin r)) :
    (matTrWord R₀ w : matrixCoordExtObj R R₀ r) ∈
      TauCeti.Comodule.fixedSubcomodule R (OGL2 R) (matrixCoordExtObj R R₀ r) := by
  erw [TauCeti.Comodule.mem_fixedSubcomodule (R := R) (C := OGL2 R) (M := matrixCoordExtObj R R₀ r)]
  change matrixCoordCoactAlgHom R R₀ r (w.map (coordMat R₀)).prod.trace =
    (matTrWord R₀ w : matrixCoordRing R₀ r) ⊗ₜ[R] (1 : OGL2 R)
  let G := Matrix.transpose ((TauCeti.GeneralLinear.genericMatrix R 2).map
    (Algebra.TensorProduct.includeRight : OGL2 R →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R))
  let Ginv := Matrix.transpose (((TauCeti.GeneralLinear.genericMatrix R 2)⁻¹).map
    (Algebra.TensorProduct.includeRight : OGL2 R →ₐ[R] matrixCoordRing R₀ r ⊗[R] OGL2 R))
  let M : Fin r → Matrix (Fin 2) (Fin 2) (matrixCoordRing R₀ r ⊗[R] OGL2 R) := fun i ↦
    (coordMat R₀ i).map (Algebra.TensorProduct.includeLeft : matrixCoordRing R₀ r →ₐ[R] _)
  have hprod : (w.map fun i ↦ (coordMat R₀ i).map (matrixCoordCoactAlgHom R R₀ r)).prod =
      G * (w.map M).prod * Ginv := by
    induction w with
    | nil => simp [G, Ginv, gl2_conjugation_left_inv]
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      rw [matrixCoordCoact_coordMat]
      calc (G * M i * Ginv) * (G * (w.map M).prod * Ginv)
          = G * (M i * ((Ginv * G) * (w.map M).prod)) * Ginv := by simp only [mul_assoc]
        _ = G * (M i * (w.map M).prod) * Ginv := by
            rw [show Ginv * G = 1 from gl2_conjugation_right_inv R R₀, one_mul]
  have htrace : matrixCoordCoactAlgHom R R₀ r (w.map (coordMat R₀)).prod.trace =
      ((w.map (coordMat R₀)).prod.map (matrixCoordCoactAlgHom R R₀ r)).trace := by
    simp [Matrix.trace]
  rw [htrace, ← AlgHom.mapMatrix_apply, map_list_prod, List.map_map]
  change (w.map fun i ↦ (coordMat R₀ i).map (matrixCoordCoactAlgHom R R₀ r)).prod.trace = _
  rw [hprod, Matrix.trace_mul_comm, ← mul_assoc,
    show Ginv * G = 1 from gl2_conjugation_right_inv R R₀, one_mul]
  have hL : (w.map M).prod = (w.map (coordMat R₀)).prod.map
      (Algebra.TensorProduct.includeLeft : matrixCoordRing R₀ r →ₐ[R] _) := by
    rw [← AlgHom.mapMatrix_apply, map_list_prod, List.map_map]; rfl
  rw [hL]
  change ((w.map (coordMat R₀)).prod 0 0 ⊗ₜ[R] (1 : OGL2 R)) +
      ((w.map (coordMat R₀)).prod 1 1 ⊗ₜ[R] (1 : OGL2 R)) = _
  rw [← TensorProduct.add_tmul]
  simp [matTrWord, Matrix.trace, Fin.sum_univ_two]

end

end MatrixCoordPropsHelper

end RationalGL2
