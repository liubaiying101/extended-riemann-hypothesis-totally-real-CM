module

public import Lib.General.Groups.RationalGL2.BigCellCotensor
public import Lib.General.Groups.RationalGL2.BigCellTrivCoact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

/-!
# Equivalence of `cechDiff R (charModule R a b)` with `charCechModel R a b`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

noncomputable def cotensorCharEquiv (a b : ℤ) {A K : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup K] [Module R K]
    (ρA : A →ₗ[R] OB R ⊗[R] A) (e : A ≃ₗ[R] OB R ⊗[R] K)
    (he : ∀ x, TensorProduct.map LinearMap.id e.toLinearMap (ρA x) =
      (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap
        (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (e x))) :
    cotensorB R (charModule R a b) A ρA ≃ₗ[R] K :=
  let χ := (weightChar R a b : OB R)
  let one : charModule R a b := (1 : R)
  let fwd : cotensorB R (charModule R a b) A ρA →ₗ[R] K :=
    ((TensorProduct.lid R K).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := OB R)).rTensor K ∘ₗ
      e.toLinearMap ∘ₗ (TensorProduct.lid R A).toLinearMap).comp (Submodule.subtype _)
  let bwdAmb : K →ₗ[R] charModule R a b ⊗[R] A :=
    TensorProduct.mk R (charModule R a b) A one ∘ₗ e.symm.toLinearMap ∘ₗ
      TensorProduct.mk R (OB R) K χ
  have hbwd_mem (k : K) : bwdAmb k ∈ cotensorB R (charModule R a b) A ρA := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    dsimp only [bwdAmb, LinearMap.comp_apply, TensorProduct.mk_apply]
    have hco : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R a b) one =
        one ⊗ₜ[R] χ := TauCeti.Comodule.groupLike_coact_apply (weightChar R a b) (1 : R)
    have hρ : ρA (e.symm (χ ⊗ₜ[R] k)) =
        TensorProduct.map LinearMap.id e.symm.toLinearMap (χ ⊗ₜ[R] (χ ⊗ₜ[R] k)) := by
      apply (TensorProduct.congr (LinearEquiv.refl R (OB R)) e).injective
      change TensorProduct.map LinearMap.id e.toLinearMap (ρA (e.symm (χ ⊗ₜ[R] k))) =
        TensorProduct.map LinearMap.id e.toLinearMap
          (TensorProduct.map LinearMap.id e.symm.toLinearMap (χ ⊗ₜ[R] (χ ⊗ₜ[R] k)))
      rw [he, e.apply_symm_apply]
      simp [χ, (weightChar R a b).isGroupLikeElem_val.comul_eq_tmul_self]
    rw [LinearMap.rTensor_tmul, hco, LinearMap.lTensor_tmul]
    change one ⊗ₜ[R] χ ⊗ₜ[R] e.symm (χ ⊗ₜ[R] k) =
      (TensorProduct.assoc R (charModule R a b) (OB R) A).symm.toLinearMap
        (one ⊗ₜ[R] ρA (e.symm (χ ⊗ₜ[R] k)))
    rw [hρ, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe,
      TensorProduct.assoc_symm_tmul]
    rfl
  let bwd : K →ₗ[R] cotensorB R (charModule R a b) A ρA :=
    LinearMap.codRestrict (cotensorB R (charModule R a b) A ρA) bwdAmb hbwd_mem
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun k ↦ by
      change (TensorProduct.lid R K) ((Coalgebra.counit (R := R) (A := OB R)).rTensor K
        (e ((TensorProduct.lid R A) (one ⊗ₜ[R] e.symm (χ ⊗ₜ[R] k))))) = k
      rw [TensorProduct.lid_tmul, one_smul, e.apply_symm_apply, LinearMap.rTensor_tmul,
        (weightChar R a b).isGroupLikeElem_val.counit_eq_one, TensorProduct.lid_tmul, one_smul])
    (LinearMap.ext fun ⟨x, hx⟩ ↦ by
      ext1
      obtain ⟨y, hy⟩ : ∃ y : A, x = one ⊗ₜ[R] y :=
        ⟨TensorProduct.lid R A x, ((TensorProduct.lid R A).symm_apply_apply x).symm⟩
      subst hy
      change bwdAmb (fwd ⟨one ⊗ₜ[R] y, hx⟩) = one ⊗ₜ[R] y
      have hx0 : ((TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R a b)).rTensor A -
          (TensorProduct.assoc R (charModule R a b) (OB R) A).symm.toLinearMap ∘ₗ
            ρA.lTensor (charModule R a b)) (one ⊗ₜ[R] y) = 0 := hx
      rw [LinearMap.sub_apply, sub_eq_zero] at hx0
      have hco : TauCeti.Comodule.coact (R := R) (C := OB R) (M := charModule R a b) one =
          one ⊗ₜ[R] χ := TauCeti.Comodule.groupLike_coact_apply (weightChar R a b) (1 : R)
      have hx2 : one ⊗ₜ[R] (χ ⊗ₜ[R] y) = one ⊗ₜ[R] ρA y := by
        have h := congrArg (TensorProduct.assoc R (charModule R a b) (OB R) A).toLinearMap hx0
        dsimp only [LinearMap.comp_apply] at h
        rw [LinearMap.rTensor_tmul, hco, LinearMap.lTensor_tmul] at h
        simpa using h
      have hx3 : χ ⊗ₜ[R] y = ρA y := by
        have hx2' : (1 : R) ⊗ₜ[R] (χ ⊗ₜ[R] y) = (1 : R) ⊗ₜ[R] ρA y := hx2
        simpa using congrArg (TensorProduct.lid R (OB R ⊗[R] A)) hx2'
      have h1 : χ ⊗ₜ[R] e y =
          (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap
            (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (e y)) := by
        simpa [he] using congrArg (TensorProduct.map LinearMap.id e.toLinearMap) hx3
      have hlin : (TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R)
          ((TensorProduct.lid R K).toLinearMap ∘ₗ
            (Coalgebra.counit (R := R) (A := OB R)).rTensor K)) ∘ₗ
          (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := OB R)).rTensor K = LinearMap.id := by
        refine TensorProduct.ext' fun b k ↦ ?_
        have haux : (TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R)
            ((TensorProduct.lid R K).toLinearMap ∘ₗ
              (Coalgebra.counit (R := R) (A := OB R)).rTensor K)) ∘ₗ
            (TensorProduct.assoc R (OB R) (OB R) K).toLinearMap =
            ((TensorProduct.rid R (OB R)).toLinearMap.rTensor K) ∘ₗ
            ((Coalgebra.counit (R := R) (A := OB R)).lTensor (OB R)).rTensor K := by
          refine TensorProduct.ext' fun w k' ↦ ?_
          induction w using TensorProduct.inductionOn with
          | tmul b₁ b₂ => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
          | add w₁ w₂ hx₁ hx₂ => simp [TensorProduct.add_tmul, map_add, hx₁, hx₂]
        have hc := LinearMap.congr_fun (Coalgebra.lTensor_counit_comp_comul (R := R) (A := OB R)) b
        have h1' := LinearMap.congr_fun haux (Coalgebra.comul (R := R) b ⊗ₜ[R] k)
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.id_apply] at h1' hc ⊢
        rw [h1']
        change (TensorProduct.rid R (OB R))
          ((Coalgebra.counit (R := R) (A := OB R)).lTensor (OB R) (Coalgebra.comul (R := R) b)) ⊗ₜ[R] k =
          b ⊗ₜ[R] k
        rw [hc]; simp
      have h2 := congrArg (TensorProduct.map (LinearMap.id : OB R →ₗ[R] OB R)
        ((TensorProduct.lid R K).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := OB R)).rTensor K)) h1
      have h3 : χ ⊗ₜ[R] fwd ⟨one ⊗ₜ[R] y, hx⟩ = e y := by
        calc χ ⊗ₜ[R] fwd ⟨one ⊗ₜ[R] y, hx⟩
            = _ := by
                change χ ⊗ₜ[R] ((TensorProduct.lid R K)
                  ((Coalgebra.counit (R := R) (A := OB R)).rTensor K
                    (e ((TensorProduct.lid R A) ((1 : R) ⊗ₜ[R] y))))) = _
                simp
          _ = _ := h2
          _ = e y := LinearMap.congr_fun hlin (e y)
      simp [bwdAmb, h3])

lemma ou0ToOU01_eU0_symm :
    (eU01 R).toAlgHom.comp ((ou0ToOU01 R).comp (eU0 R).symm.toAlgHom) =
      Algebra.TensorProduct.map (AlgHom.id R (OB R)) (Polynomial.toLaurentAlg (R := R)) := by
  have hcomp : (ou0ToOU01 R).comp (toOU0 R) = toOU01 R :=
    ogl2_algHom_ext R fun i j ↦ IsLocalization.lift_eq _ (matEntry R i j)
  have heq : (eU01 R).toAlgHom.comp (ou0ToOU01 R) =
      (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (Polynomial.toLaurentAlg (R := R))).comp
        (eU0 R).toAlgHom :=
    locAway_algHom_ext R (matEntry R 1 1)
      (f := (eU01 R).toAlgHom.comp (ou0ToOU01 R))
      (g := (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (Polynomial.toLaurentAlg (R := R))).comp
        (eU0 R).toAlgHom)
      (ogl2_algHom_ext R fun i j ↦ by
        change eU01 R (ou0ToOU01 R (toOU0 R (matEntry R i j))) =
          (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (Polynomial.toLaurentAlg (R := R)))
            (eU0 R (algebraMap (OGL2 R) (OU0 R) (matEntry R i j)))
        rw [show ou0ToOU01 R (toOU0 R (matEntry R i j)) = algebraMap (OGL2 R) (OU01 R) (matEntry R i j) from
          AlgHom.congr_fun hcomp (matEntry R i j), eU0_matEntry, eU01_matEntry]
        fin_cases i <;> fin_cases j <;> simp)
  refine AlgHom.ext fun x ↦ ?_
  have h := AlgHom.congr_fun heq ((eU0 R).symm x)
  simpa using h

lemma ou1ToOU01_eU1_symm (a b : ℤ) (q : Polynomial R) :
    eU01 R (ou1ToOU01 R ((eU1 R).symm ((weightChar R a b : OB R) ⊗ₜ[R] q))) =
      (weightChar R a b : OB R) ⊗ₜ[R]
        (LaurentPolynomial.T (b - a) * LaurentPolynomial.invert (Polynomial.toLaurent q)) := by
  let g : OB R ⊗[R] Polynomial R →ₐ[R] OB R ⊗[R] LaurentPolynomial R :=
    (eU01 R).toAlgHom.comp ((ou1ToOU01 R).comp (eU1 R).symm.toAlgHom)
  have hcomp (x : OGL2 R) : ou1ToOU01 R (toOU1 R x) = toOU01 R x :=
    IsLocalization.lift_eq _ x
  have hg_u1 (i j : Fin 2) :
      g (eU1 R (algebraMap (OGL2 R) (OU1 R) (matEntry R i j))) =
        eU01 R (algebraMap (OGL2 R) (OU01 R) (matEntry R i j)) := by
    change eU01 R (ou1ToOU01 R ((eU1 R).symm (eU1 R (toOU1 R (matEntry R i j))))) = _
    rw [(eU1 R).symm_apply_apply, hcomp]; rfl
  have hg11 : g (borelEntry R 1 1 ⊗ₜ[R] 1) = borelEntry R 1 1 ⊗ₜ[R] LaurentPolynomial.T 1 := by
    have h := hg_u1 1 0; rw [eU1_matEntry, eU01_matEntry] at h; simpa using h
  have hg01 : g (borelEntry R 0 1 ⊗ₜ[R] 1) =
      borelEntry R 0 0 ⊗ₜ[R] 1 + borelEntry R 0 1 ⊗ₜ[R] LaurentPolynomial.T 1 := by
    have h := hg_u1 0 0; rw [eU1_matEntry, eU01_matEntry] at h; simpa using h
  have hgX : g (1 ⊗ₜ[R] Polynomial.X) = 1 ⊗ₜ[R] LaurentPolynomial.T (-1) := by
    have h11 : g (borelEntry R 1 1 ⊗ₜ[R] Polynomial.X) = borelEntry R 1 1 ⊗ₜ[R] 1 := by
      have h := hg_u1 1 1; rw [eU1_matEntry, eU01_matEntry] at h; simpa using h
    have hmul : (borelEntry R 1 1 ⊗ₜ[R] 1 : OB R ⊗[R] LaurentPolynomial R) *
        (1 ⊗ₜ[R] LaurentPolynomial.T 1) = borelEntry R 1 1 ⊗ₜ[R] LaurentPolynomial.T 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hu : IsUnit (borelEntry R 1 1 ⊗ₜ[R] LaurentPolynomial.T 1 : OB R ⊗[R] LaurentPolynomial R) := by
      rw [← hmul]
      exact (isUnit_tmul_left R (isUnit_borelDiag R 1)).mul
        (isUnit_tmul_right R (B := LaurentPolynomial R) (by simpa using LaurentPolynomial.isUnit_T (R := R) 1))
    apply hu.mul_left_cancel
    calc (borelEntry R 1 1 ⊗ₜ[R] LaurentPolynomial.T 1) * g (1 ⊗ₜ[R] Polynomial.X)
        = g ((borelEntry R 1 1 ⊗ₜ[R] 1) * (1 ⊗ₜ[R] Polynomial.X)) := by rw [map_mul, hg11]
      _ = g (borelEntry R 1 1 ⊗ₜ[R] Polynomial.X) := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      _ = borelEntry R 1 1 ⊗ₜ[R] 1 := h11
      _ = (borelEntry R 1 1 ⊗ₜ[R] LaurentPolynomial.T 1) * (1 ⊗ₜ[R] LaurentPolynomial.T (-1)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add, add_neg_cancel,
            LaurentPolynomial.T_zero]
  have hg00 : g (borelEntry R 0 0 ⊗ₜ[R] 1) = borelEntry R 0 0 ⊗ₜ[R] LaurentPolynomial.T (-1) := by
    have h01 : g (borelEntry R 0 1 ⊗ₜ[R] Polynomial.X - borelEntry R 0 0 ⊗ₜ[R] 1) =
        borelEntry R 0 1 ⊗ₜ[R] 1 := by
      have h := hg_u1 0 1; rw [eU1_matEntry, eU01_matEntry] at h; simpa using h
    have hsplit : borelEntry R 0 1 ⊗ₜ[R] Polynomial.X =
        (borelEntry R 0 1 ⊗ₜ[R] (1 : Polynomial R)) * ((1 : OB R) ⊗ₜ[R] Polynomial.X) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [map_sub, hsplit, map_mul, hg01, hgX, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero] at h01
    rw [sub_eq_iff_eq_add, one_mul, mul_one] at h01
    rw [add_comm (borelEntry R 0 1 ⊗ₜ[R] 1)] at h01
    exact (add_right_cancel h01).symm
  have hdiag (d : Fin 2) (m : ℤ) :
      g (((borelDiagGroupLike R d ^ m : GroupLike R (OB R)) : OB R) ⊗ₜ[R] 1) =
        ((borelDiagGroupLike R d ^ m : GroupLike R (OB R)) : OB R) ⊗ₜ[R]
          LaurentPolynomial.T (if d = 0 then -m else m) := by
    let x := borelDiagGroupLike R d
    let s : ℤ := if d = 0 then -1 else 1
    have hs : (if d = 0 then -m else m) = m * s := by fin_cases d <;> simp [s]
    have hbase : g ((x : OB R) ⊗ₜ[R] 1) = (x : OB R) ⊗ₜ[R] LaurentPolynomial.T s := by
      fin_cases d <;> simp [x, s, borelDiagGroupLike, hg00, hg11]
    have hinv : g (((x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] 1) =
        ((x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] LaurentPolynomial.T (-s) := by
      have h1 : (((x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] (LaurentPolynomial.T (-s) : LaurentPolynomial R)) *
          ((x : OB R) ⊗ₜ[R] (LaurentPolynomial.T s : LaurentPolynomial R)) = 1 := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add, neg_add_cancel,
          LaurentPolynomial.T_zero]
        change ((x⁻¹ * x : GroupLike R (OB R)) : OB R) ⊗ₜ[R] (1 : LaurentPolynomial R) = 1
        rw [inv_mul_cancel]; rfl
      have h2 : ((x : OB R) ⊗ₜ[R] LaurentPolynomial.T s) *
          g (((x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] 1) = 1 := by
        rw [← hbase, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        change g (((x * x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] 1) = 1
        rw [mul_inv_cancel]; exact map_one g
      calc g (((x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] 1)
          = 1 * g (((x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] 1) := (one_mul _).symm
        _ = ((((x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] LaurentPolynomial.T (-s)) *
              ((x : OB R) ⊗ₜ[R] LaurentPolynomial.T s)) *
              g (((x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] 1) := by rw [h1]
        _ = (((x⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] LaurentPolynomial.T (-s)) * 1 := by
            rw [mul_assoc, h2]
        _ = _ := mul_one _
    rw [hs]
    refine Int.induction_on m ?_ (fun n ih ↦ ?_) (fun n ih ↦ ?_)
    · simp only [zero_mul, zpow_zero, GroupLike.val_one, LaurentPolynomial.T_zero]
      exact map_one g
    · rw [zpow_add, zpow_one, GroupLike.val_mul, ← mul_one (1 : Polynomial R),
        ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, ih, hbase,
        Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add,
        add_mul, one_mul]
    · rw [sub_eq_add_neg, zpow_add, zpow_neg_one, GroupLike.val_mul, ← mul_one (1 : Polynomial R),
        ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, ih, hinv,
        Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add,
        add_mul, neg_one_mul]
  have hpoly : g (1 ⊗ₜ[R] q) =
      (1 : OB R) ⊗ₜ[R] LaurentPolynomial.invert (Polynomial.toLaurent q) := by
    let φ₁ : Polynomial R →ₐ[R] OB R ⊗[R] LaurentPolynomial R :=
      g.comp Algebra.TensorProduct.includeRight
    let φ₂ : Polynomial R →ₐ[R] OB R ⊗[R] LaurentPolynomial R :=
      Algebra.TensorProduct.includeRight.comp
        (LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg (R := R)))
    have heq : φ₁ = φ₂ := Polynomial.algHom_ext (by simpa [φ₁, φ₂] using hgX)
    exact AlgHom.congr_fun heq q
  have hwt : g ((weightChar R a b : OB R) ⊗ₜ[R] 1) =
      (weightChar R a b : OB R) ⊗ₜ[R] LaurentPolynomial.T (b - a) := by
    change g (((borelDiagGroupLike R 0 ^ a * borelDiagGroupLike R 1 ^ b : GroupLike R (OB R)) : OB R) ⊗ₜ[R] 1) = _
    rw [GroupLike.val_mul, ← mul_one (1 : Polynomial R), ← Algebra.TensorProduct.tmul_mul_tmul,
      map_mul, hdiag 0 a, hdiag 1 b, Algebra.TensorProduct.tmul_mul_tmul,
      ← GroupLike.val_mul, ← LaurentPolynomial.T_add]
    simp [weightChar, sub_eq_neg_add]
  have hsplit : (weightChar R a b : OB R) ⊗ₜ[R] q = ((weightChar R a b : OB R) ⊗ₜ[R] 1) * (1 ⊗ₜ[R] q) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change g ((weightChar R a b : OB R) ⊗ₜ[R] q) = _
  rw [hsplit, map_mul, hwt, hpoly, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The Čech differential `cechDiff R (charModule R a b)` is equivalent to `charCechModel R a b`. -/
theorem cechDiff_char_equiv_model (a b : ℤ) :
    ∃ (e₀ : (cech0 R (charModule R a b) × cech1 R (charModule R a b)) ≃ₗ[R]
          (Polynomial R × Polynomial R))
      (e₁ : cech01 R (charModule R a b) ≃ₗ[R] LaurentPolynomial R),
      e₁.toLinearMap ∘ₗ cechDiff R (charModule R a b) = charCechModel R a b ∘ₗ e₀.toLinearMap := by
  let e0 := cotensorCharEquiv R a b (ou0LeftBCoact R) (eU0 R).toLinearEquiv (eU0_coact R)
  let e1 := cotensorCharEquiv R a b (ou1LeftBCoact R) (eU1 R).toLinearEquiv (eU1_coact R)
  let e01 := cotensorCharEquiv R a b (ou01LeftBCoact R) (eU01 R).toLinearEquiv (eU01_coact R)
  let c : R := (-1 : R) ^ a.natAbs
  have hc2 : c * c = 1 := by simp [c, ← mul_pow]
  let scale1 : Polynomial R ≃ₗ[R] Polynomial R :=
    LinearEquiv.ofLinearMap (c • LinearMap.id) (c • LinearMap.id)
      (LinearMap.ext fun p ↦ by simp [smul_smul, hc2])
      (LinearMap.ext fun p ↦ by simp [smul_smul, hc2])
  let e₀ := e0.prodCongr (e1.trans scale1)
  refine ⟨e₀, e01, ?_⟩
  have hcomp : e01.toLinearMap ∘ₗ cechDiff R (charModule R a b) ∘ₗ e₀.symm.toLinearMap =
      charCechModel R a b := by
    refine LinearMap.ext fun ⟨p, q⟩ ↦ ?_
    change e01 (cechDiff R (charModule R a b) ⟨e0.symm p, e1.symm (c • q)⟩) = charCechModel R a b (p, q)
    let χ := (weightChar R a b : OB R)
    let one : charModule R a b := (1 : R)
    let z := ou0ToOU01 R ((eU0 R).symm (χ ⊗ₜ[R] p)) - ou1ToOU01 R ((eU1 R).symm (χ ⊗ₜ[R] (c • q)))
    have hdiff : (cechDiff R (charModule R a b) ⟨e0.symm p, e1.symm (c • q)⟩).1 = one ⊗ₜ[R] z := by
      change (ou0ToOU01 R).toLinearMap.lTensor (charModule R a b)
          (one ⊗ₜ[R] (eU0 R).symm (χ ⊗ₜ[R] p)) -
        (ou1ToOU01 R).toLinearMap.lTensor (charModule R a b)
          (one ⊗ₜ[R] (eU1 R).symm (χ ⊗ₜ[R] (c • q))) = _
      simp [z, LinearMap.lTensor_tmul, TensorProduct.tmul_sub]
    have hdiff' : (TensorProduct.lid R (OU01 R))
        (cechDiff R (charModule R a b) ⟨e0.symm p, e1.symm (c • q)⟩).1 = z := by
      have h : (cechDiff R (charModule R a b) ⟨e0.symm p, e1.symm (c • q)⟩).1 = (1 : R) ⊗ₜ[R] z := hdiff
      simpa using congrArg (TensorProduct.lid R (OU01 R)) h
    have h0' : eU01 R (ou0ToOU01 R ((eU0 R).symm (χ ⊗ₜ[R] p))) =
        χ ⊗ₜ[R] (Polynomial.toLaurent p) := by
      have h := AlgHom.congr_fun (ou0ToOU01_eU0_symm R) (χ ⊗ₜ[R] p)
      simpa using h
    have h1' := ou1ToOU01_eU1_symm R a b (c • q)
    have hval : eU01 R z = χ ⊗ₜ[R] (Polynomial.toLaurent p -
          (c • LaurentPolynomial.T (b - a)) * LaurentPolynomial.invert (Polynomial.toLaurent q)) := by
      dsimp only [z]
      rw [map_sub, h0', h1',
        show Polynomial.toLaurent (c • q) = (Polynomial.toLaurentAlg (R := R)) (c • q) from rfl,
        map_smul, map_smul, mul_smul_comm, smul_mul_assoc, TensorProduct.tmul_sub]
      rfl
    have hlhs : e01 (cechDiff R (charModule R a b) ⟨e0.symm p, e1.symm (c • q)⟩) =
        Polynomial.toLaurent p -
          (c • LaurentPolynomial.T (b - a)) * LaurentPolynomial.invert (Polynomial.toLaurent q) := by
      change (TensorProduct.lid R (LaurentPolynomial R))
        ((Coalgebra.counit (R := R) (A := OB R)).rTensor (LaurentPolynomial R)
          (eU01 R ((TensorProduct.lid R (OU01 R))
            (cechDiff R (charModule R a b) ⟨e0.symm p, e1.symm (c • q)⟩).1))) = _
      rw [hdiff', hval, LinearMap.rTensor_tmul,
        (weightChar R a b).isGroupLikeElem_val.counit_eq_one, TensorProduct.lid_tmul, one_smul]
    have ha : Polynomial.aeval (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) p =
        Polynomial.toLaurent p :=
      AlgHom.congr_fun (Polynomial.algHom_ext
        (f := Polynomial.aeval (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R))
        (g := Polynomial.toLaurentAlg (R := R)) (by simp)) p
    have hb : Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) q =
        LaurentPolynomial.invert (Polynomial.toLaurent q) :=
      AlgHom.congr_fun (Polynomial.algHom_ext
        (f := Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R))
        (g := LaurentPolynomial.invert.toAlgHom.comp (Polynomial.toLaurentAlg (R := R)))
        (by simp)) q
    rw [hlhs]
    change _ = Polynomial.aeval (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial R) p -
      (c • LaurentPolynomial.T (b - a)) *
        Polynomial.aeval (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial R) q
    rw [ha, hb]
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  have h := LinearMap.congr_fun hcomp (e₀ (x, y))
  change e01 (cechDiff R (charModule R a b) (e₀.symm (e₀ (x, y)))) = (charCechModel R a b) (e₀ (x, y)) at h
  rw [e₀.symm_apply_apply] at h
  exact h


end RationalGL2
