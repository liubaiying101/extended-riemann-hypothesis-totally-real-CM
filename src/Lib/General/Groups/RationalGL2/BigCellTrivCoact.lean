module

public import Lib.General.Groups.RationalGL2.BigCellTrivExplicit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Left `O(B)`-coaction equivariance of `eU0`, `eU1`, and `eU01`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

noncomputable def wSwap : OGL2 R ≃ₐ[R] OGL2 R :=
  let fwd := ogl2MkAlgHom R !![matEntry R 0 1, -matEntry R 0 0; matEntry R 1 1, -matEntry R 1 0]
    (isUnit_det2 _ _ _ _ (by rw [show matEntry R 0 1 * (-matEntry R 1 0) -
      (-matEntry R 0 0) * matEntry R 1 1 = (detGroupLike R : OGL2 R) by
        rw [← det_matEntry]; ring]; exact isUnit_det_OGL2 R))
  let bwd := ogl2MkAlgHom R !![-matEntry R 0 1, matEntry R 0 0; -matEntry R 1 1, matEntry R 1 0]
    (isUnit_det2 _ _ _ _ (by rw [show (-matEntry R 0 1) * matEntry R 1 0 -
      matEntry R 0 0 * (-matEntry R 1 1) = (detGroupLike R : OGL2 R) by
        rw [← det_matEntry]; ring]; exact isUnit_det_OGL2 R))
  AlgEquiv.ofAlgHom fwd bwd
    (ogl2_algHom_ext R fun i j ↦ by match i, j with
      | 0, 0 => simp [fwd, bwd, ogl2MkAlgHom_matEntry]
      | 0, 1 => simp [fwd, bwd, ogl2MkAlgHom_matEntry]
      | 1, 0 => simp [fwd, bwd, ogl2MkAlgHom_matEntry]
      | 1, 1 => simp [fwd, bwd, ogl2MkAlgHom_matEntry])
    (ogl2_algHom_ext R fun i j ↦ by match i, j with
      | 0, 0 => simp [fwd, bwd, ogl2MkAlgHom_matEntry]
      | 0, 1 => simp [fwd, bwd, ogl2MkAlgHom_matEntry]
      | 1, 0 => simp [fwd, bwd, ogl2MkAlgHom_matEntry]
      | 1, 1 => simp [fwd, bwd, ogl2MkAlgHom_matEntry])

lemma liftAway_algebraMap {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {M : Submonoid (OGL2 R)} [Algebra (OGL2 R) A] [IsScalarTower R (OGL2 R) A] [IsLocalization M A]
    (f : OGL2 R →ₐ[R] B) (hf : ∀ x : M, IsUnit (f x)) (x : OGL2 R) :
    IsLocalization.liftAlgHom (M := M) (f := f) hf (algebraMap (OGL2 R) A x) = f x :=
  IsLocalization.lift_eq _ x

noncomputable def u1EquivU0Fwd : OU1 R →ₐ[R] OU0 R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (matEntry R 1 0))
    (f := (toOU0 R).comp (wSwap R).toAlgHom) (by
      rintro ⟨_, n, rfl⟩
      change IsUnit (toOU0 R (wSwap R (matEntry R 1 0 ^ n)))
      rw [map_pow, show wSwap R (matEntry R 1 0) = matEntry R 1 1 from ogl2MkAlgHom_matEntry _ _ _ 1 0,
        map_pow]
      exact (isUnit_toOU0_11 R).pow n)

noncomputable def u1EquivU0 : OU1 R ≃ₐ[R] OU0 R :=
  let fwd := u1EquivU0Fwd R
  let bwd : OU0 R →ₐ[R] OU1 R :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (matEntry R 1 1))
      (f := (toOU1 R).comp (wSwap R).symm.toAlgHom) (by
        rintro ⟨_, n, rfl⟩
        change IsUnit (toOU1 R ((wSwap R).symm (matEntry R 1 1 ^ n)))
        rw [map_pow, show (wSwap R).symm (matEntry R 1 1) = matEntry R 1 0 from ogl2MkAlgHom_matEntry _ _ _ 1 1,
          map_pow]
        exact (isUnit_toOU1_10 R).pow n)
  have hfwd (x : OGL2 R) : fwd (toOU1 R x) = toOU0 R (wSwap R x) := IsLocalization.lift_eq _ x
  have hbwd (x : OGL2 R) : bwd (toOU0 R x) = toOU1 R ((wSwap R).symm x) := IsLocalization.lift_eq _ x
  AlgEquiv.ofAlgHom fwd bwd
    (locAway_algHom_ext R (matEntry R 1 1) <| ogl2_algHom_ext R fun i j ↦ by
      change fwd (bwd (toOU0 R (matEntry R i j))) = toOU0 R (matEntry R i j)
      rw [hbwd, hfwd]; exact congrArg (toOU0 R) ((wSwap R).apply_symm_apply _))
    (locAway_algHom_ext R (matEntry R 1 0) <| ogl2_algHom_ext R fun i j ↦ by
      change bwd (fwd (toOU1 R (matEntry R i j))) = toOU1 R (matEntry R i j)
      rw [hfwd, hbwd]; exact congrArg (toOU1 R) ((wSwap R).symm_apply_apply _))

noncomputable def flipPoly : Polynomial R ≃ₐ[R] Polynomial R :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (-Polynomial.X)) (Polynomial.aeval (-Polynomial.X))
    (Polynomial.algHom_ext <| by simp) (Polynomial.algHom_ext <| by simp)

noncomputable def eU1 : OU1 R ≃ₐ[R] OB R ⊗[R] Polynomial R :=
  (u1EquivU0 R).trans ((eU0 R).trans (Algebra.TensorProduct.congr AlgEquiv.refl (flipPoly R)))

private lemma comul_borelEntry (i j : Fin 2) :
    Coalgebra.comul (R := R) (A := OB R) (borelEntry R i j) =
      borelEntry R i 0 ⊗ₜ[R] borelEntry R 0 j + borelEntry R i 1 ⊗ₜ[R] borelEntry R 1 j := by
  have h1 := LinearMap.congr_fun (gl2ToB R).hom.toCoalgHom.map_comp_comul (matEntry R i j)
  have h2 := congrFun (congrFun (TauCeti.GeneralLinear.map_comul_genericMatrix R 2) i) j
  simp only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at h2
  change TensorProduct.map (gl2ToB R).hom.toLinearMap (gl2ToB R).hom.toLinearMap
      (Coalgebra.comul (R := R) (matEntry R i j)) =
    Coalgebra.comul (R := R) (A := OB R) (borelEntry R i j) at h1
  rw [← h1, show matEntry R i j = TauCeti.GeneralLinear.genericMatrix R 2 i j from rfl, h2,
    map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl

private lemma tmul_comul_borelEntry {K : Type u} [AddCommMonoid K] [Module R K]
    (i j : Fin 2) (k : K) :
    (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap
      (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id
        (borelEntry R i j ⊗ₜ[R] k)) =
      borelEntry R i 0 ⊗ₜ[R] (borelEntry R 0 j ⊗ₜ[R] k) +
      borelEntry R i 1 ⊗ₜ[R] (borelEntry R 1 j ⊗ₜ[R] k) := by
  rw [TensorProduct.map_tmul, LinearMap.id_apply, comul_borelEntry R i j,
    TensorProduct.add_tmul, map_add]
  simp [TensorProduct.assoc_tmul]

lemma eU0_matEntry (a b : Fin 2) :
    eU0 R (algebraMap (OGL2 R) (OU0 R) (matEntry R a b)) =
      !![borelEntry R 0 0 ⊗ₜ[R] 1 + borelEntry R 0 1 ⊗ₜ[R] Polynomial.X, borelEntry R 0 1 ⊗ₜ[R] 1;
        borelEntry R 1 1 ⊗ₜ[R] Polynomial.X, borelEntry R 1 1 ⊗ₜ[R] 1] a b := by
  rw [eU0]; exact eU0CellEquiv_matEntry R _ _ _ _ _ _ _ a b

lemma eU01_matEntry (a b : Fin 2) :
    eU01 R (algebraMap (OGL2 R) (OU01 R) (matEntry R a b)) =
      !![borelEntry R 0 0 ⊗ₜ[R] 1 + borelEntry R 0 1 ⊗ₜ[R] LaurentPolynomial.T 1, borelEntry R 0 1 ⊗ₜ[R] 1;
        borelEntry R 1 1 ⊗ₜ[R] LaurentPolynomial.T 1, borelEntry R 1 1 ⊗ₜ[R] 1] a b := by
  rw [eU01]; exact eU0CellEquiv_matEntry R _ _ _ _ _ _ _ a b

lemma eU1_matEntry (a b : Fin 2) :
    eU1 R (algebraMap (OGL2 R) (OU1 R) (matEntry R a b)) =
      !![borelEntry R 0 1 ⊗ₜ[R] 1, borelEntry R 0 1 ⊗ₜ[R] Polynomial.X - borelEntry R 0 0 ⊗ₜ[R] 1;
        borelEntry R 1 1 ⊗ₜ[R] 1, borelEntry R 1 1 ⊗ₜ[R] Polynomial.X] a b := by
  have hu : u1EquivU0 R (algebraMap (OGL2 R) (OU1 R) (matEntry R a b)) =
      algebraMap (OGL2 R) (OU0 R) (wSwap R (matEntry R a b)) := by
    change u1EquivU0Fwd R (algebraMap (OGL2 R) (OU1 R) (matEntry R a b)) = _
    rw [u1EquivU0Fwd, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl
  have h00 : wSwap R (matEntry R 0 0) = matEntry R 0 1 := ogl2MkAlgHom_matEntry _ _ _ 0 0
  have h01 : wSwap R (matEntry R 0 1) = -matEntry R 0 0 := ogl2MkAlgHom_matEntry _ _ _ 0 1
  have h10 : wSwap R (matEntry R 1 0) = matEntry R 1 1 := ogl2MkAlgHom_matEntry _ _ _ 1 0
  have h11 : wSwap R (matEntry R 1 1) = -matEntry R 1 0 := ogl2MkAlgHom_matEntry _ _ _ 1 1
  change Algebra.TensorProduct.congr AlgEquiv.refl (flipPoly R)
    (eU0 R (u1EquivU0 R (algebraMap (OGL2 R) (OU1 R) (matEntry R a b)))) = _
  rw [hu]
  match a, b with
  | 0, 0 => rw [h00, eU0_matEntry]; simp
  | 0, 1 =>
    rw [h01, map_neg, map_neg, eU0_matEntry]
    simp [flipPoly, TensorProduct.tmul_neg, sub_eq_add_neg, add_comm]
  | 1, 0 => rw [h10, eU0_matEntry]; simp
  | 1, 1 =>
    rw [h11, map_neg, map_neg, eU0_matEntry]
    simp [flipPoly, TensorProduct.tmul_neg]

private lemma cell_coact {K : Type u} [CommRing K] [Algebra R K]
    (s : OGL2 R)
    (e : Localization.Away s →ₐ[R] OB R ⊗[R] K)
    (ρ : Localization.Away s →ₐ[R] OB R ⊗[R] Localization.Away s)
    (hmat : ∀ i j : Fin 2,
      (Algebra.TensorProduct.map (AlgHom.id R (OB R)) e)
        (ρ (algebraMap (OGL2 R) (Localization.Away s) (matEntry R i j))) =
      (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id
          (e (algebraMap (OGL2 R) (Localization.Away s) (matEntry R i j)))))
    (f : Localization.Away s) :
    TensorProduct.map LinearMap.id e.toLinearMap (ρ f) =
      (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (e f)) := by
  let L : Localization.Away s →ₐ[R] OB R ⊗[R] (OB R ⊗[R] K) :=
    (Algebra.TensorProduct.map (AlgHom.id R (OB R)) e).comp ρ
  let rStep : OB R ⊗[R] K →ₐ[R] OB R ⊗[R] (OB R ⊗[R] K) :=
    Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.map (AlgHom.id R (OB R)) Algebra.TensorProduct.includeLeft).comp
        (Bialgebra.comulAlgHom R (OB R)))
      (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
      fun _ _ ↦ Commute.all _ _
  have hrStep (z : OB R ⊗[R] K) : rStep z =
      (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id z) := by
    let g₁ : OB R ⊗[R] K →ₗ[R] OB R ⊗[R] (OB R ⊗[R] K) := rStep.toLinearMap
    let g₂ : OB R ⊗[R] K →ₗ[R] OB R ⊗[R] (OB R ⊗[R] K) :=
      (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap ∘ₗ
        TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id
    have hlin : g₁ = g₂ := TensorProduct.ext' fun b k ↦ by
      let m₁ : OB R ⊗[R] OB R →ₗ[R] OB R ⊗[R] (OB R ⊗[R] K) :=
        LinearMap.mulRight R ((1 : OB R) ⊗ₜ[R] ((1 : OB R) ⊗ₜ[R] k)) ∘ₗ
          (Algebra.TensorProduct.map (AlgHom.id R (OB R)) Algebra.TensorProduct.includeLeft).toLinearMap
      let m₂ : OB R ⊗[R] OB R →ₗ[R] OB R ⊗[R] (OB R ⊗[R] K) :=
        (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap ∘ₗ
          (TensorProduct.mk R (OB R ⊗[R] OB R) K).flip k
      have hm : m₁ = m₂ := TensorProduct.ext' fun b₁ b₂ ↦ by
        simp [m₁, m₂, Algebra.TensorProduct.tmul_mul_tmul]
      exact LinearMap.congr_fun hm (Coalgebra.comul (R := R) b)
    exact LinearMap.congr_fun hlin z
  have heq : L = rStep.comp e := locAway_algHom_ext R s <| ogl2_algHom_ext R fun i j ↦ by
    change (Algebra.TensorProduct.map (AlgHom.id R (OB R)) e)
        (ρ (algebraMap (OGL2 R) (Localization.Away s) (matEntry R i j))) =
      rStep (e (algebraMap (OGL2 R) (Localization.Away s) (matEntry R i j)))
    rw [hrStep]; exact hmat i j
  have h := AlgHom.congr_fun heq f
  change TensorProduct.map LinearMap.id e.toLinearMap (ρ f) = rStep (e f) at h
  rw [hrStep] at h; exact h

lemma eU0_coact (f : OU0 R) :
    TensorProduct.map LinearMap.id (eU0 R).toLinearMap (ou0LeftBCoact R f) =
      (TensorProduct.assoc R (OB R) (OB R) (Polynomial R)).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (eU0 R f)) :=
  cell_coact R (matEntry R 1 1) (eU0 R).toAlgHom (ou0LeftBCoact R) (fun i j ↦ by
    have hL : ou0LeftBCoact R (algebraMap (OGL2 R) (OU0 R) (matEntry R i j)) =
        borelEntry R i 0 ⊗ₜ[R] algebraMap (OGL2 R) (OU0 R) (matEntry R 0 j) +
        borelEntry R i 1 ⊗ₜ[R] algebraMap (OGL2 R) (OU0 R) (matEntry R 1 j) := by
      rw [ou0LeftBCoact, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      change (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU0 R)) (gl2LeftBCoact R (matEntry R i j)) = _
      rw [gl2LeftBCoact_matEntry, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]; rfl
    change (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (eU0 R).toAlgHom) _ = _
    rw [hL, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    change borelEntry R i 0 ⊗ₜ[R] eU0 R (algebraMap (OGL2 R) (OU0 R) (matEntry R 0 j)) +
        borelEntry R i 1 ⊗ₜ[R] eU0 R (algebraMap (OGL2 R) (OU0 R) (matEntry R 1 j)) =
      (TensorProduct.assoc R (OB R) (OB R) (Polynomial R)).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id
          (eU0 R (algebraMap (OGL2 R) (OU0 R) (matEntry R i j))))
    rw [eU0_matEntry, eU0_matEntry, eU0_matEntry]
    match i, j with
    | 0, 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, TensorProduct.tmul_add, map_add]
      rw [tmul_comul_borelEntry R, tmul_comul_borelEntry R]; simp [borelEntry_one_zero]; abel
    | 0, 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tmul_comul_borelEntry R]
    | 1, 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tmul_comul_borelEntry R]; simp [borelEntry_one_zero]
    | 1, 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tmul_comul_borelEntry R]) f

lemma eU1_coact (f : OU1 R) :
    TensorProduct.map LinearMap.id (eU1 R).toLinearMap (ou1LeftBCoact R f) =
      (TensorProduct.assoc R (OB R) (OB R) (Polynomial R)).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (eU1 R f)) :=
  cell_coact R (matEntry R 1 0) (eU1 R).toAlgHom (ou1LeftBCoact R) (fun i j ↦ by
    have hL : ou1LeftBCoact R (algebraMap (OGL2 R) (OU1 R) (matEntry R i j)) =
        borelEntry R i 0 ⊗ₜ[R] algebraMap (OGL2 R) (OU1 R) (matEntry R 0 j) +
        borelEntry R i 1 ⊗ₜ[R] algebraMap (OGL2 R) (OU1 R) (matEntry R 1 j) := by
      rw [ou1LeftBCoact, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      change (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU1 R)) (gl2LeftBCoact R (matEntry R i j)) = _
      rw [gl2LeftBCoact_matEntry, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]; rfl
    change (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (eU1 R).toAlgHom) _ = _
    rw [hL, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    change borelEntry R i 0 ⊗ₜ[R] eU1 R (algebraMap (OGL2 R) (OU1 R) (matEntry R 0 j)) +
        borelEntry R i 1 ⊗ₜ[R] eU1 R (algebraMap (OGL2 R) (OU1 R) (matEntry R 1 j)) =
      (TensorProduct.assoc R (OB R) (OB R) (Polynomial R)).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id
          (eU1 R (algebraMap (OGL2 R) (OU1 R) (matEntry R i j))))
    rw [eU1_matEntry, eU1_matEntry, eU1_matEntry]
    match i, j with
    | 0, 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero]
      rw [tmul_comul_borelEntry R]; simp
    | 0, 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        TensorProduct.tmul_sub, map_sub]
      rw [tmul_comul_borelEntry R, tmul_comul_borelEntry R]; simp [borelEntry_one_zero]; abel
    | 1, 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tmul_comul_borelEntry R]
    | 1, 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tmul_comul_borelEntry R]; simp [borelEntry_one_zero]) f

lemma eU01_coact (f : OU01 R) :
    TensorProduct.map LinearMap.id (eU01 R).toLinearMap (ou01LeftBCoact R f) =
      (TensorProduct.assoc R (OB R) (OB R) (LaurentPolynomial R)).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (eU01 R f)) :=
  cell_coact R (matEntry R 1 0 * matEntry R 1 1) (eU01 R).toAlgHom (ou01LeftBCoact R) (fun i j ↦ by
    have hL : ou01LeftBCoact R (algebraMap (OGL2 R) (OU01 R) (matEntry R i j)) =
        borelEntry R i 0 ⊗ₜ[R] algebraMap (OGL2 R) (OU01 R) (matEntry R 0 j) +
        borelEntry R i 1 ⊗ₜ[R] algebraMap (OGL2 R) (OU01 R) (matEntry R 1 j) := by
      rw [ou01LeftBCoact, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
      change (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU01 R)) (gl2LeftBCoact R (matEntry R i j)) = _
      rw [gl2LeftBCoact_matEntry, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]; rfl
    change (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (eU01 R).toAlgHom) _ = _
    rw [hL, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    change borelEntry R i 0 ⊗ₜ[R] eU01 R (algebraMap (OGL2 R) (OU01 R) (matEntry R 0 j)) +
        borelEntry R i 1 ⊗ₜ[R] eU01 R (algebraMap (OGL2 R) (OU01 R) (matEntry R 1 j)) =
      (TensorProduct.assoc R (OB R) (OB R) (LaurentPolynomial R)).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id
          (eU01 R (algebraMap (OGL2 R) (OU01 R) (matEntry R i j))))
    rw [eU01_matEntry, eU01_matEntry, eU01_matEntry]
    match i, j with
    | 0, 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, TensorProduct.tmul_add, map_add]
      rw [tmul_comul_borelEntry R, tmul_comul_borelEntry R]; simp [borelEntry_one_zero]; abel
    | 0, 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tmul_comul_borelEntry R]
    | 1, 0 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tmul_comul_borelEntry R]; simp [borelEntry_one_zero]
    | 1, 1 =>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [tmul_comul_borelEntry R]) f


end RationalGL2
