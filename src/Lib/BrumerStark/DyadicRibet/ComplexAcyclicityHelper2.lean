module

public import Lib.General.Groups.RationalGL2.RPolyDef
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

def rPolyCoactAlgHom (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) :
    RationalGL2.rPolyRing R₀ r B₀ →ₐ[R]
      RationalGL2.rPolyRing R₀ r B₀ ⊗[R] RationalGL2.OB R :=
  let φ : RationalGL2.matrixCoordRing R₀ r →ₐ[R]
      RationalGL2.rPolyRing R₀ r B₀ ⊗[R] RationalGL2.OB R :=
    (Algebra.TensorProduct.map
      ((RationalGL2.rPolyMk R₀ B₀).restrictScalars R)
      (AlgHom.id R (RationalGL2.OB R))).comp
      (RationalGL2.matrixCoordBorelCoact R R₀ r)
  let f : RationalGL2.rPolyRing R₀ r B₀ →+*
      RationalGL2.rPolyRing R₀ r B₀ ⊗[R] RationalGL2.OB R :=
    Ideal.Quotient.lift (RationalGL2.bIdeal R₀ B₀) φ.toRingHom (fun x hx ↦ by
      have hx0 : RationalGL2.rPolyMk R₀ B₀ x = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hx
      have h0 := RationalGL2.rPolyBMod_coact_mk R R₀ B₀ x
      change TensorProduct.map ((RationalGL2.rPolyMk R₀ B₀).restrictScalars R).toLinearMap
          (LinearMap.id (R := R) (M := RationalGL2.OB R))
          (RationalGL2.matrixCoordBorelCoact R R₀ r x) = 0
      rw [← h0, hx0]
      exact (TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
        (M := RationalGL2.rPolyBMod R R₀ r B₀)).map_zero)
  AlgHom.mk f fun c ↦ by
    change f (RationalGL2.rPolyMk R₀ B₀ (algebraMap R _ c)) = _
    change φ (algebraMap R _ c) = _
    exact φ.commutes c

lemma rPolyCoactAlgHom_apply (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) (x : RationalGL2.rPolyRing R₀ r B₀) :
    rPolyCoactAlgHom R R₀ r B₀ x =
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
        (M := RationalGL2.rPolyBMod R R₀ r B₀) x := by
  induction x using Submodule.Quotient.induction_on with
  | _ p =>
    change TensorProduct.map ((RationalGL2.rPolyMk R₀ B₀).restrictScalars R).toLinearMap
        (LinearMap.id (R := R) (M := RationalGL2.OB R))
        (RationalGL2.matrixCoordBorelCoact R R₀ r p) =
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
        (M := RationalGL2.rPolyBMod R R₀ r B₀) (RationalGL2.rPolyMk R₀ B₀ p)
    exact (RationalGL2.rPolyBMod_coact_mk R R₀ B₀ p).symm

lemma rPolyCoactAlgHom_mk (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) (p : RationalGL2.matrixCoordRing R₀ r) :
    rPolyCoactAlgHom R R₀ r B₀ (RationalGL2.rPolyMk R₀ B₀ p) =
      TensorProduct.map ((RationalGL2.rPolyMk R₀ B₀).restrictScalars R).toLinearMap
        (LinearMap.id (R := R) (M := RationalGL2.OB R))
        (RationalGL2.matrixCoordBorelCoact R R₀ r p) := rfl

lemma rPolyCoactAlgHom_algebraMap (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) (c : R₀) :
    rPolyCoactAlgHom R R₀ r B₀ (algebraMap R₀ (RationalGL2.rPolyRing R₀ r B₀) c) =
      algebraMap R₀ (RationalGL2.rPolyRing R₀ r B₀) c ⊗ₜ[R] (1 : RationalGL2.OB R) := by
  have hm : algebraMap R₀ (RationalGL2.rPolyRing R₀ r B₀) c =
      RationalGL2.rPolyMk R₀ B₀ (MvPolynomial.C c) := rfl
  rw [hm, rPolyCoactAlgHom_mk]
  change (TensorProduct.map ((RationalGL2.rPolyMk R₀ B₀).restrictScalars R).toLinearMap
      (LinearMap.id (R := R) (M := RationalGL2.OB R)))
    (Algebra.TensorProduct.map (AlgHom.id R _) (RationalGL2.gl2ToB R).hom.toAlgHom
      (RationalGL2.matrixCoordCoactAlgHom R R₀ r (MvPolynomial.C c))) = _
  rw [RationalGL2.matrixCoordCoactAlgHom_C]
  simp [TensorProduct.map_tmul]

lemma antipode_matEntry_eq (R : Type) [CommRing R] (p q : Fin 2) :
    (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R p q)) =
      (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R
        (RationalGL2.detGroupLike R : RationalGL2.OGL2 R)) *
        (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s).adjugate p q := by
  have h := congrArg (RationalGL2.gl2ToB R).hom
    (TauCeti.GeneralLinear.antipode_genericMatrix R 2 p q)
  rw [map_mul] at h
  refine h.trans (congrArg _ ?_)
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.adjugate_fin_two, RationalGL2.borelEntry, RationalGL2.matEntry]

lemma antipode_det_mul_borelDet (R : Type) [CommRing R] :
    (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R
        (RationalGL2.detGroupLike R : RationalGL2.OGL2 R)) *
      (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s).det = 1 := by
  have hs : (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R
      (RationalGL2.detGroupLike R : RationalGL2.OGL2 R)) *
      (RationalGL2.gl2ToB R).hom (RationalGL2.detGroupLike R : RationalGL2.OGL2 R) = 1 := by
    rw [← map_mul]
    have hi : HopfAlgebra.antipode R (RationalGL2.detGroupLike R : RationalGL2.OGL2 R) *
        (RationalGL2.detGroupLike R : RationalGL2.OGL2 R) = 1 := by
      rw [← GroupLike.val_inv, ← GroupLike.val_mul, inv_mul_cancel, GroupLike.val_one]
    rw [hi, map_one]
  have hd : (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s).det =
      (RationalGL2.gl2ToB R).hom (RationalGL2.detGroupLike R : RationalGL2.OGL2 R) := by
    rw [← TauCeti.GeneralLinear.det_genericMatrix]
    change _ = (RationalGL2.gl2ToB R).hom
      ((Matrix.of fun r s ↦ RationalGL2.matEntry R r s).det)
    rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]; rfl
  rwa [hd]

lemma matEntry_mul_antipode (R : Type) [CommRing R] (a b : Fin 2) :
    ∑ c : Fin 2, RationalGL2.borelEntry R a c *
        (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R c b)) =
      if a = b then 1 else 0 := by
  have hma := congrFun (congrFun (Matrix.mul_adjugate
    (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s)) a) b
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply] at hma
  calc ∑ c : Fin 2, RationalGL2.borelEntry R a c *
        (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R c b))
      = ∑ c : Fin 2, (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R
          (RationalGL2.detGroupLike R : RationalGL2.OGL2 R)) *
          (RationalGL2.borelEntry R a c *
            (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s).adjugate c b) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [antipode_matEntry_eq]; ring
    _ = (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R
          (RationalGL2.detGroupLike R : RationalGL2.OGL2 R)) *
        ∑ c : Fin 2, RationalGL2.borelEntry R a c *
          (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s).adjugate c b := by
        rw [← Finset.mul_sum]
    _ = if a = b then 1 else 0 := by
        rw [hma]; split_ifs
        · rw [mul_one, antipode_det_mul_borelDet]
        · rw [mul_zero, mul_zero]

lemma antipode_mul_matEntry (R : Type) [CommRing R] (a b : Fin 2) :
    ∑ c : Fin 2, (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R
        (RationalGL2.matEntry R a c)) * RationalGL2.borelEntry R c b =
      if a = b then 1 else 0 := by
  have ham := congrFun (congrFun (Matrix.adjugate_mul
    (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s)) a) b
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply] at ham
  calc ∑ c : Fin 2, (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R
          (RationalGL2.matEntry R a c)) * RationalGL2.borelEntry R c b
      = ∑ c : Fin 2, (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R
          (RationalGL2.detGroupLike R : RationalGL2.OGL2 R)) *
          ((Matrix.of fun r s ↦ RationalGL2.borelEntry R r s).adjugate a c *
            RationalGL2.borelEntry R c b) := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [antipode_matEntry_eq, mul_assoc]
    _ = (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R
          (RationalGL2.detGroupLike R : RationalGL2.OGL2 R)) *
        ∑ c : Fin 2, (Matrix.of fun r s ↦ RationalGL2.borelEntry R r s).adjugate a c *
          RationalGL2.borelEntry R c b := by
        rw [← Finset.mul_sum]
    _ = if a = b then 1 else 0 := by
        rw [ham]; split_ifs
        · rw [mul_one, antipode_det_mul_borelDet]
        · rw [mul_zero, mul_zero]

def IsAdMat (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    (A : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)) : Prop :=
  ∀ a b : Fin 2, rPolyCoactAlgHom R R₀ r B₀ (A a b) = ∑ p : Fin 2, ∑ q : Fin 2,
    A p q ⊗ₜ[R] (RationalGL2.borelEntry R p a *
      (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R b q)))

lemma isAdMat_fRho (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) (i : Fin r) :
    IsAdMat R R₀ r B₀ ((RationalGL2.coordMat R₀ i).map (RationalGL2.rPolyMk R₀ B₀)) := by
  intro a b
  have hx : (RationalGL2.coordMat R₀ i).map (RationalGL2.rPolyMk R₀ B₀) a b =
      RationalGL2.rPolyMk R₀ B₀ (MvPolynomial.X (i, a, b)) := rfl
  rw [hx, rPolyCoactAlgHom_mk]
  change (TensorProduct.map ((RationalGL2.rPolyMk R₀ B₀).restrictScalars R).toLinearMap
      (LinearMap.id (R := R) (M := RationalGL2.OB R)))
    (Algebra.TensorProduct.map (AlgHom.id R _) (RationalGL2.gl2ToB R).hom.toAlgHom
      (RationalGL2.matrixCoordCoactAlgHom R R₀ r (MvPolynomial.X (i, a, b)))) = _
  rw [RationalGL2.matrixCoordCoactAlgHom_X]
  simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.toLinearMap_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_mul]
  rfl

lemma isAdMat_one (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) : IsAdMat R R₀ r B₀ 1 := by
  intro a b
  have hsum : ∑ p : Fin 2, ∑ q : Fin 2,
      ((1 : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)) p q) ⊗ₜ[R]
      (RationalGL2.borelEntry R p a *
        (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R b q))) =
      (1 : RationalGL2.rPolyRing R₀ r B₀) ⊗ₜ[R] ∑ p : Fin 2, (RationalGL2.gl2ToB R).hom
        (HopfAlgebra.antipode R (RationalGL2.matEntry R b p)) * RationalGL2.borelEntry R p a := by
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_two, TensorProduct.tmul_add, mul_comm]
  rw [hsum, antipode_mul_matEntry]
  fin_cases a <;> fin_cases b <;> simp [Algebra.TensorProduct.one_def]

lemma isAdMat_smul_inv (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) {c : RationalGL2.rPolyRing R₀ r B₀}
    (hc : rPolyCoactAlgHom R R₀ r B₀ c = c ⊗ₜ[R] 1)
    {A : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)} (hA : IsAdMat R R₀ r B₀ A) :
    IsAdMat R R₀ r B₀ (c • A) := fun a b ↦ by
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, hc, hA a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl

lemma isAdMat_add (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {A B : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)}
    (hA : IsAdMat R R₀ r B₀ A) (hB : IsAdMat R R₀ r B₀ B) : IsAdMat R R₀ r B₀ (A + B) :=
  fun a b ↦ by simp only [Matrix.add_apply, map_add, hA a b, hB a b, TensorProduct.add_tmul,
    Finset.sum_add_distrib]

lemma isAdMat_sub (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {A B : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)}
    (hA : IsAdMat R R₀ r B₀ A) (hB : IsAdMat R R₀ r B₀ B) : IsAdMat R R₀ r B₀ (A - B) :=
  fun a b ↦ by simp only [Matrix.sub_apply, map_sub, hA a b, hB a b, TensorProduct.sub_tmul,
    Finset.sum_sub_distrib]

lemma isAdMat_neg (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {A : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)}
    (hA : IsAdMat R R₀ r B₀ A) : IsAdMat R R₀ r B₀ (-A) :=
  fun a b ↦ by simp only [Matrix.neg_apply, map_neg, hA a b, TensorProduct.neg_tmul,
    Finset.sum_neg_distrib]

lemma isAdMat_mul (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {A B : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)}
    (hA : IsAdMat R R₀ r B₀ A) (hB : IsAdMat R R₀ r B₀ B) : IsAdMat R R₀ r B₀ (A * B) := fun a b ↦ by
  rw [Matrix.mul_apply, map_sum]
  have hterm : ∀ x : Fin 2, rPolyCoactAlgHom R R₀ r B₀ (A a x * B x b) =
      ∑ p : Fin 2, ∑ r' : Fin 2, ∑ s : Fin 2, ∑ q : Fin 2,
        (A p r' * B s q) ⊗ₜ[R]
          ((RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
            (HopfAlgebra.antipode R (RationalGL2.matEntry R x r'))) *
          (RationalGL2.borelEntry R s x * (RationalGL2.gl2ToB R).hom
            (HopfAlgebra.antipode R (RationalGL2.matEntry R b q)))) := fun x ↦ by
    rw [map_mul, hA a x, hB x b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  calc ∑ c : Fin 2, ∑ r' : Fin 2, ∑ s : Fin 2, ∑ q : Fin 2,
        (A p r' * B s q) ⊗ₜ[R] ((RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
          (HopfAlgebra.antipode R (RationalGL2.matEntry R c r'))) *
        (RationalGL2.borelEntry R s c * (RationalGL2.gl2ToB R).hom
          (HopfAlgebra.antipode R (RationalGL2.matEntry R b q))))
      = ∑ r' : Fin 2, ∑ c : Fin 2, ∑ s : Fin 2, ∑ q : Fin 2,
        (A p r' * B s q) ⊗ₜ[R] ((RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
          (HopfAlgebra.antipode R (RationalGL2.matEntry R c r'))) *
        (RationalGL2.borelEntry R s c * (RationalGL2.gl2ToB R).hom
          (HopfAlgebra.antipode R (RationalGL2.matEntry R b q)))) := Finset.sum_comm
    _ = _ := by
      have h1 : ∀ q s r' : Fin 2, ∑ c : Fin 2, (A p r' * B s q) ⊗ₜ[R]
          ((RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
            (HopfAlgebra.antipode R (RationalGL2.matEntry R c r'))) *
          (RationalGL2.borelEntry R s c * (RationalGL2.gl2ToB R).hom
            (HopfAlgebra.antipode R (RationalGL2.matEntry R b q)))) =
          (A p r' * B s q) ⊗ₜ[R] ((RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
            (HopfAlgebra.antipode R (RationalGL2.matEntry R b q))) *
            if s = r' then 1 else 0) := fun q s r' ↦ by
        rw [← TensorProduct.tmul_sum]; congr 1
        calc ∑ c : Fin 2, (RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
                (HopfAlgebra.antipode R (RationalGL2.matEntry R c r'))) *
              (RationalGL2.borelEntry R s c * (RationalGL2.gl2ToB R).hom
                (HopfAlgebra.antipode R (RationalGL2.matEntry R b q)))
            = (RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
                (HopfAlgebra.antipode R (RationalGL2.matEntry R b q))) *
              ∑ c : Fin 2, RationalGL2.borelEntry R s c * (RationalGL2.gl2ToB R).hom
                (HopfAlgebra.antipode R (RationalGL2.matEntry R c r')) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
          _ = _ := by rw [matEntry_mul_antipode]
      calc ∑ r' : Fin 2, ∑ c : Fin 2, ∑ s : Fin 2, ∑ q : Fin 2,
            (A p r' * B s q) ⊗ₜ[R] ((RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
              (HopfAlgebra.antipode R (RationalGL2.matEntry R c r'))) *
            (RationalGL2.borelEntry R s c * (RationalGL2.gl2ToB R).hom
              (HopfAlgebra.antipode R (RationalGL2.matEntry R b q))))
          = ∑ r' : Fin 2, ∑ s : Fin 2, ∑ q : Fin 2, ∑ c : Fin 2,
            (A p r' * B s q) ⊗ₜ[R] ((RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
              (HopfAlgebra.antipode R (RationalGL2.matEntry R c r'))) *
            (RationalGL2.borelEntry R s c * (RationalGL2.gl2ToB R).hom
              (HopfAlgebra.antipode R (RationalGL2.matEntry R b q)))) := by
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
        _ = ∑ r' : Fin 2, ∑ q : Fin 2, ∑ s : Fin 2, (A p r' * B s q) ⊗ₜ[R]
              ((RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
                (HopfAlgebra.antipode R (RationalGL2.matEntry R b q))) *
                if s = r' then 1 else 0) := by
            refine Finset.sum_congr rfl fun r' _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun s _ ↦ h1 q s r'
        _ = ∑ q : Fin 2, (∑ r' : Fin 2, A p r' * B r' q) ⊗ₜ[R]
              (RationalGL2.borelEntry R p a * (RationalGL2.gl2ToB R).hom
                (HopfAlgebra.antipode R (RationalGL2.matEntry R b q))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            simp [Fin.sum_univ_two, TensorProduct.add_tmul]

lemma isAdMat_trace (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {A : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)} (hA : IsAdMat R R₀ r B₀ A) :
    rPolyCoactAlgHom R R₀ r B₀ A.trace = A.trace ⊗ₜ[R] 1 := by
  rw [Matrix.trace_fin_two, map_add, hA 0 0, hA 1 1, ← Finset.sum_add_distrib]
  calc ∑ p : Fin 2, (∑ q : Fin 2, A p q ⊗ₜ[R] (RationalGL2.borelEntry R p 0 *
          (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 0 q))) +
        ∑ q : Fin 2, A p q ⊗ₜ[R] (RationalGL2.borelEntry R p 1 *
          (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R 1 q))))
      = ∑ p : Fin 2, ∑ q : Fin 2, A p q ⊗ₜ[R] (if p = q then 1 else 0) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← TensorProduct.tmul_add]
        have hm := matEntry_mul_antipode R p q
        rw [Fin.sum_univ_two] at hm
        rw [hm]
    _ = (A 0 0 + A 1 1) ⊗ₜ[R] 1 := by simp [Fin.sum_univ_two, TensorProduct.add_tmul]

lemma isAdMat_adjugate (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {A : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)} (hA : IsAdMat R R₀ r B₀ A) :
    IsAdMat R R₀ r B₀ A.adjugate := by
  have hadj : A.adjugate = A.trace • 1 - A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  rw [hadj]
  exact isAdMat_sub R R₀ r B₀ (isAdMat_smul_inv R R₀ r B₀ (isAdMat_trace R R₀ r B₀ hA)
    (isAdMat_one R R₀ r B₀)) hA


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
