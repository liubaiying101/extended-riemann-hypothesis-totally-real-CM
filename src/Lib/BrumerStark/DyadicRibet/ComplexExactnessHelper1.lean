module

public import Lib.BrumerStark.DyadicRibet.FormalMatrices
public import Lib.General.Algebra.Determinantal.RegularLinearForms
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.Lemma

/-!
# Helper part 1 for `ComplexExactness`
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper

/-- Index type for the auxiliary polynomial variables `T₀` of BS2 eq. (7.7) (`L774–775`):
`ν_i` (`r`), `C_{u, τ}` for `τ ∈ B₀` (`(k+s) × m₀`), `x_{v, σ}` (`∑ m_v`), `a_i` for `i ∉ L`
(`k + m₀`), `c_i` (`r`), and `d_i` (`r`). -/
abbrev AuxVar (sh : MatrixShape) : Type :=
  Fin sh.r ⊕ (Fin (sh.k + sh.s) × Fin sh.m₀) ⊕ ((v : Fin sh.s) × Fin (sh.m v)) ⊕
    (Fin sh.k ⊕ Fin sh.m₀) ⊕ Fin sh.r ⊕ Fin sh.r

/-- Number of auxiliary variables in `T₀`. -/
abbrev nAux (sh : MatrixShape) : ℕ := Fintype.card (AuxVar sh)

/-- The polynomial ring `ℤ[T₀, V_{u,j}, b₁..b_k, {b_{v,σ}, b'_{v,σ}}]` of BS2 eq. (7.7). -/
abbrev MultiBlockPoly (sh : MatrixShape) : Type :=
  MvPolynomial
    (Lib.General.Algebra.Determinantal.MultiBlockVar (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) ℤ

/-- The multi-block Segre ring `S_ℤ = R_poly / ∑_v J'_v` (`BS2` L794–796). -/
abbrev MultiBlockQuot (sh : MatrixShape) : Type :=
  Lib.General.Algebra.Determinantal.MultiBlockSegreRing ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m

noncomputable def auxEquiv (sh : MatrixShape) : AuxVar sh ≃ Fin (nAux sh) :=
  Fintype.equivFin (AuxVar sh)

noncomputable def auxX (sh : MatrixShape) (a : AuxVar sh) : MultiBlockPoly sh :=
  MvPolynomial.X (Sum.inl (auxEquiv sh a))

noncomputable def fwdFNu (sh : MatrixShape) (i : Fin sh.r) : MultiBlockPoly sh :=
  auxX sh (Sum.inl i)

noncomputable def fwdFD (sh : MatrixShape) (i : Fin sh.r) : MultiBlockPoly sh :=
  auxX sh (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))

noncomputable def fwdFA (sh : MatrixShape) (i : Fin sh.r) : MultiBlockPoly sh :=
  match sh.colEquiv.symm i with
  | Sum.inl j => auxX sh (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl j)))))
  | Sum.inr (Sum.inl τ) => auxX sh (Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr τ)))))
  | Sum.inr (Sum.inr p) =>
    auxX sh (Sum.inr (Sum.inr (Sum.inl p))) -
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨p.1, (1, p.2)⟩)))

noncomputable def fwdFB (sh : MatrixShape) (i : Fin sh.r) : MultiBlockPoly sh :=
  match sh.colEquiv.symm i with
  | Sum.inl j => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr p) => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨p.1, (0, p.2)⟩)))

noncomputable def bIdxToCol (sh : MatrixShape) :
    Lib.General.Algebra.Determinantal.BIdx sh.k sh.s sh.m → Fin sh.r
  | Sum.inl i => sh.colInit i
  | Sum.inr p => sh.colL p

noncomputable def coeffShiftMB (sh : MatrixShape) (u : Fin (sh.k + sh.s)) (l : Fin sh.r) :
    MultiBlockPoly sh :=
  match sh.rowKind u with
  | none => 0
  | some (i₀, j₀) =>
    (if l = j₀ then fwdFA sh i₀ + fwdFNu sh i₀ else 0) + (if l = i₀ then fwdFD sh j₀ else 0)

noncomputable def coeffShiftRP (sh : MatrixShape) (u : Fin (sh.k + sh.s)) (l : Fin sh.r) :
    RPoly sh :=
  match sh.rowKind u with
  | none => 0
  | some (i₀, j₀) =>
    (if l = j₀ then fA sh i₀ + fNu sh i₀ else 0) + (if l = i₀ then fD sh j₀ else 0)

noncomputable def LFormCoeffRP (sh : MatrixShape) (u : Fin (sh.k + sh.s)) (l : Fin sh.r) :
    RPoly sh :=
  match sh.rowKind u with
  | none => fCoeff sh u l
  | some _ => coeffShiftRP sh u l - fCoeff sh u l

noncomputable def rPolyToMBFwdR0 (sh : MatrixShape) : R0Ring sh →+* MultiBlockPoly sh :=
  MvPolynomial.eval₂Hom (Int.castRingHom (MultiBlockPoly sh)) fun
    | R0Var.nu i => fwdFNu sh i
    | R0Var.x p => auxX sh (Sum.inr (Sum.inr (Sum.inl p)))
    | R0Var.coeff u l =>
      let mkV (j : Lib.General.Algebra.Determinantal.BIdx sh.k sh.s sh.m) : MultiBlockPoly sh :=
        let V := MvPolynomial.X (Sum.inr (Sum.inl (u, j)))
        match sh.rowKind u with | none => V | some _ => coeffShiftMB sh u l - V
      match sh.colEquiv.symm l with
      | Sum.inr (Sum.inl τ) => auxX sh (Sum.inr (Sum.inl (u, τ)))
      | Sum.inl j => mkV (Sum.inl j)
      | Sum.inr (Sum.inr p) => mkV (Sum.inr p)

noncomputable def rPolyToMBFwdR1 (sh : MatrixShape) : R1Ring sh →+* MultiBlockPoly sh :=
  MvPolynomial.eval₂Hom (rPolyToMBFwdR0 sh) fun ⟨i, a, b⟩ ↦
    match a, b with
    | 0, 0 => fwdFA sh i | 0, 1 => fwdFB sh i
    | 1, 0 => auxX sh (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) | 1, 1 => fwdFD sh i

lemma bIdeal_le_ker_rPolyToMBFwdR1 (sh : MatrixShape) :
    ∀ p ∈ RationalGL2.bIdeal (R0Ring sh) sh.B0, rPolyToMBFwdR1 sh p = 0 := fun p hp ↦ by
  have hle : RationalGL2.bIdeal (R0Ring sh) sh.B0 ≤ RingHom.ker (rPolyToMBFwdR1 sh) := by
    rw [RationalGL2.bIdeal, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hi with ⟨τ, _, rfl⟩
    simp [rPolyToMBFwdR1, RationalGL2.matB, fwdFB, MatrixShape.colB0]
  exact hle hp

noncomputable def rPolyToMBFwd (sh : MatrixShape) : RPoly sh →ₐ[ℤ] MultiBlockPoly sh :=
  { Ideal.Quotient.lift (RationalGL2.bIdeal (R0Ring sh) sh.B0) (rPolyToMBFwdR1 sh)
      (bIdeal_le_ker_rPolyToMBFwdR1 sh) with
    commutes' := fun n ↦ by
      change Ideal.Quotient.lift _ (rPolyToMBFwdR1 sh) (bIdeal_le_ker_rPolyToMBFwdR1 sh)
          (Ideal.Quotient.mk _ (MvPolynomial.C (MvPolynomial.C (n : ℤ)))) = algebraMap ℤ _ n
      rw [Ideal.Quotient.lift_mk]; simp [rPolyToMBFwdR1, rPolyToMBFwdR0] }

noncomputable def rPolyToMBBwd (sh : MatrixShape) : MultiBlockPoly sh →ₐ[ℤ] RPoly sh :=
  MvPolynomial.aeval fun
    | Sum.inl a =>
      match (auxEquiv sh).symm a with
      | Sum.inl i => fNu sh i
      | Sum.inr (Sum.inl (u, τ)) => fCoeff sh u (sh.colB0 τ)
      | Sum.inr (Sum.inr (Sum.inl p)) => fX sh p
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl j)))) => fA sh (sh.colInit j)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr τ)))) => fA sh (sh.colB0 τ)
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => fC sh i
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => fD sh i
    | Sum.inr (Sum.inl (u, j)) => LFormCoeffRP sh u (bIdxToCol sh j)
    | Sum.inr (Sum.inr (Sum.inl j)) => fB sh (sh.colInit j)
    | Sum.inr (Sum.inr (Sum.inr ⟨v, (r, σ)⟩)) =>
      match r with | 0 => fB sh (sh.colL ⟨v, σ⟩) | 1 => fB' sh ⟨v, σ⟩

lemma rPolyToMBFwd_ofR0 (sh : MatrixShape) (p : R0Ring sh) :
    rPolyToMBFwd sh (ofR0 sh p) = rPolyToMBFwdR0 sh p := by
  change Ideal.Quotient.lift _ (rPolyToMBFwdR1 sh) (bIdeal_le_ker_rPolyToMBFwdR1 sh)
    (Ideal.Quotient.mk _ (MvPolynomial.C p)) = _
  rw [Ideal.Quotient.lift_mk]; exact MvPolynomial.eval₂Hom_C _ _ p

lemma rPolyToMBFwd_mat (sh : MatrixShape) (i : Fin sh.r) (a b : Fin 2) :
    rPolyToMBFwd sh (RationalGL2.rPolyMk (R0Ring sh) sh.B0 (MvPolynomial.X (i, a, b))) =
      match a, b with
      | 0, 0 => fwdFA sh i | 0, 1 => fwdFB sh i
      | 1, 0 => auxX sh (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) | 1, 1 => fwdFD sh i := by
  change Ideal.Quotient.lift _ (rPolyToMBFwdR1 sh) (bIdeal_le_ker_rPolyToMBFwdR1 sh)
    (Ideal.Quotient.mk _ (MvPolynomial.X (i, a, b))) = _
  rw [Ideal.Quotient.lift_mk]; exact MvPolynomial.eval₂Hom_X' _ _ (i, a, b)

lemma fB_colB0 (sh : MatrixShape) (τ : Fin sh.m₀) : fB sh (sh.colB0 τ) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).mpr
    (Ideal.subset_span ⟨sh.colB0 τ, Finset.mem_image_of_mem _ (Finset.mem_univ τ), rfl⟩)

lemma rPolyToMBFwd_shift (sh : MatrixShape) (u : Fin (sh.k + sh.s)) (l : Fin sh.r) :
    rPolyToMBFwd sh (coeffShiftRP sh u l) = coeffShiftMB sh u l := by
  dsimp only [coeffShiftRP, coeffShiftMB]
  cases sh.rowKind u with
  | none => simp
  | some ij =>
    simp only [map_add]
    have hA : rPolyToMBFwd sh (fA sh ij.1) = fwdFA sh ij.1 := rPolyToMBFwd_mat sh ij.1 0 0
    have hD : rPolyToMBFwd sh (fD sh ij.2) = fwdFD sh ij.2 := rPolyToMBFwd_mat sh ij.2 1 1
    have hN : rPolyToMBFwd sh (fNu sh ij.1) = fwdFNu sh ij.1 := by
      rw [fNu, rPolyToMBFwd_ofR0]; simp [rPolyToMBFwdR0]
    congr 1 <;> split_ifs <;> simp [hA, hD, hN]

lemma rPolyToMBFwd_LFormCoeffRP (sh : MatrixShape) (u : Fin (sh.k + sh.s))
    (j : Lib.General.Algebra.Determinantal.BIdx sh.k sh.s sh.m) :
    rPolyToMBFwd sh (LFormCoeffRP sh u (bIdxToCol sh j)) =
      MvPolynomial.X (Sum.inr (Sum.inl (u, j))) := by
  dsimp only [LFormCoeffRP]
  have hc (l : Fin sh.r) (hl : l = bIdxToCol sh j) :
      rPolyToMBFwd sh (fCoeff sh u l) =
        match sh.rowKind u with
        | none => MvPolynomial.X (Sum.inr (Sum.inl (u, j)))
        | some _ => coeffShiftMB sh u l - MvPolynomial.X (Sum.inr (Sum.inl (u, j))) := by
    subst hl; rw [fCoeff, rPolyToMBFwd_ofR0]; rcases j with i | p <;>
      simp [rPolyToMBFwdR0, bIdxToCol, MatrixShape.colInit, MatrixShape.colL]
  cases hk : sh.rowKind u
  · simpa [hk] using hc (bIdxToCol sh j) rfl
  · rw [map_sub, rPolyToMBFwd_shift, hc (bIdxToCol sh j) rfl, hk, sub_sub_cancel]

noncomputable def rPolyMultiBlockEquiv (sh : MatrixShape) :
    RPoly sh ≃ₐ[ℤ] MultiBlockPoly sh :=
  let fwd := rPolyToMBFwd sh
  let bwd := rPolyToMBBwd sh
  have hbwd_a (i : Fin sh.r) : bwd (fwdFA sh i) = fA sh i := by
    obtain ⟨z, rfl⟩ := sh.colEquiv.surjective i
    rcases z with j | τ | p <;>
      simp [bwd, rPolyToMBBwd, fwdFA, auxX, MatrixShape.colInit, MatrixShape.colB0,
        MatrixShape.colL, fB']
  have hbwd_nu (i : Fin sh.r) : bwd (fwdFNu sh i) = fNu sh i := by
    simp [bwd, rPolyToMBBwd, fwdFNu, auxX]
  have hbwd_d (i : Fin sh.r) : bwd (fwdFD sh i) = fD sh i := by
    simp [bwd, rPolyToMBBwd, fwdFD, auxX]
  have hbwd_shift (u : Fin (sh.k + sh.s)) (l : Fin sh.r) :
      bwd (coeffShiftMB sh u l) = coeffShiftRP sh u l := by
    dsimp only [coeffShiftMB, coeffShiftRP]
    cases sh.rowKind u with
    | none => simp
    | some ij =>
      simp only [map_add]
      congr 1 <;> split_ifs <;> simp [hbwd_a, hbwd_nu, hbwd_d]
  have hfwd_a (i : Fin sh.r) : fwd (fA sh i) = fwdFA sh i := rPolyToMBFwd_mat sh i 0 0
  have hfwd_b (i : Fin sh.r) : fwd (fB sh i) = fwdFB sh i := rPolyToMBFwd_mat sh i 0 1
  have hfwd_c (i : Fin sh.r) : fwd (fC sh i) = auxX sh (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) :=
    rPolyToMBFwd_mat sh i 1 0
  have hfwd_d (i : Fin sh.r) : fwd (fD sh i) = fwdFD sh i := rPolyToMBFwd_mat sh i 1 1
  have hfwd_nu (i : Fin sh.r) : fwd (fNu sh i) = fwdFNu sh i := by
    change rPolyToMBFwd sh (ofR0 sh _) = _; rw [rPolyToMBFwd_ofR0]; simp [rPolyToMBFwdR0]
  have hL : ∀ x : RPoly sh, bwd (fwd x) = x := by
    suffices h : bwd.toRingHom.comp fwd.toRingHom = RingHom.id (RPoly sh) from
      fun x ↦ RingHom.congr_fun h x
    apply Ideal.Quotient.ringHom_ext; apply MvPolynomial.ringHom_ext
    · intro r₀
      change bwd (rPolyToMBFwd sh (ofR0 sh r₀)) = ofR0 sh r₀
      rw [rPolyToMBFwd_ofR0]
      induction r₀ using MvPolynomial.induction_on with
      | C n =>
        rw [← MvPolynomial.algebraMap_eq, show (algebraMap ℤ (R0Ring sh) n) = (n : R0Ring sh) from rfl,
          map_intCast, map_intCast]
        rfl
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, hp]; congr 1
        cases v with
        | nu i =>
          dsimp only [rPolyToMBFwdR0]; rw [MvPolynomial.eval₂Hom_X']; exact hbwd_nu i
        | x p => simp [rPolyToMBFwdR0, bwd, rPolyToMBBwd, auxX, fX]
        | coeff u l =>
          obtain ⟨z, rfl⟩ := sh.colEquiv.surjective l
          have hcv (j : Lib.General.Algebra.Determinantal.BIdx sh.k sh.s sh.m)
              (hl : sh.colEquiv z = bIdxToCol sh j) :
              bwd (match sh.rowKind u with
                | none => MvPolynomial.X (Sum.inr (Sum.inl (u, j)))
                | some _ => coeffShiftMB sh u (sh.colEquiv z) -
                    MvPolynomial.X (Sum.inr (Sum.inl (u, j)))) = fCoeff sh u (sh.colEquiv z) := by
            cases hk : sh.rowKind u with
            | none => simp [bwd, rPolyToMBBwd, LFormCoeffRP, hk, ← hl]
            | some ij =>
              rw [map_sub, hbwd_shift]; dsimp only [bwd, rPolyToMBBwd]; rw [MvPolynomial.aeval_X]
              simp [LFormCoeffRP, hk, ← hl]
          rcases z with j | τ | p
          · dsimp only [rPolyToMBFwdR0]; rw [MvPolynomial.eval₂Hom_X']; simp only [Equiv.symm_apply_apply]
            exact hcv (Sum.inl j) rfl
          · simp [rPolyToMBFwdR0, bwd, rPolyToMBBwd, auxX, fCoeff, MatrixShape.colB0]
          · dsimp only [rPolyToMBFwdR0]; rw [MvPolynomial.eval₂Hom_X']; simp only [Equiv.symm_apply_apply]
            exact hcv (Sum.inr p) rfl
    · intro ⟨i, a, b⟩
      change bwd (rPolyToMBFwd sh (RationalGL2.rPolyMk (R0Ring sh) sh.B0 (MvPolynomial.X (i, a, b)))) = _
      rw [rPolyToMBFwd_mat]
      fin_cases a <;> fin_cases b
      · exact hbwd_a i
      · obtain ⟨z, rfl⟩ := sh.colEquiv.surjective i
        rcases z with j | τ | p
        · simp [fwdFB, bwd, rPolyToMBBwd, fB, RationalGL2.rPolyMk, RationalGL2.matB, MatrixShape.colInit]
        · exact (by simpa [fwdFB, fB, RationalGL2.rPolyMk, RationalGL2.matB, MatrixShape.colB0] using
            (fB_colB0 sh τ).symm)
        · simp [fwdFB, bwd, rPolyToMBBwd, fB, RationalGL2.rPolyMk, RationalGL2.matB, MatrixShape.colL]
      · simp [bwd, rPolyToMBBwd, auxX, fC, RationalGL2.rPolyMk, RationalGL2.matC]
      · exact hbwd_d i
  have hR : ∀ y : MultiBlockPoly sh, fwd (bwd y) = y := by
    suffices h : fwd.comp bwd = AlgHom.id ℤ (MultiBlockPoly sh) from
      fun y ↦ AlgHom.congr_fun h y
    apply MvPolynomial.algHom_ext; intro w
    dsimp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, rPolyToMBBwd]
    rw [MvPolynomial.aeval_X]
    rcases w with a | ⟨u, j⟩ | j | ⟨v, r, σ⟩
    · obtain ⟨z, rfl⟩ := (auxEquiv sh).surjective a
      dsimp only; rw [Equiv.symm_apply_apply]
      rcases z with i | ⟨u, τ⟩ | p | (j | τ) | i | i
      · exact hfwd_nu i
      · change rPolyToMBFwd sh (fCoeff sh u (sh.colB0 τ)) = _
        rw [fCoeff, rPolyToMBFwd_ofR0]; simp [rPolyToMBFwdR0, MatrixShape.colB0, auxX]
      · change rPolyToMBFwd sh (fX sh p) = _
        rw [fX, rPolyToMBFwd_ofR0]; simp [rPolyToMBFwdR0, auxX]
      · exact (hfwd_a (sh.colInit j)).trans (by simp [fwdFA, MatrixShape.colInit, auxX])
      · exact (hfwd_a (sh.colB0 τ)).trans (by simp [fwdFA, MatrixShape.colB0, auxX])
      · exact hfwd_c i
      · exact hfwd_d i
    · exact rPolyToMBFwd_LFormCoeffRP sh u j
    · exact (hfwd_b (sh.colInit j)).trans (by simp [fwdFB, MatrixShape.colInit])
    · fin_cases r <;> dsimp only
      · exact (hfwd_b (sh.colL ⟨v, σ⟩)).trans (by simp [fwdFB, MatrixShape.colL])
      · change rPolyToMBFwd sh (fB' sh ⟨v, σ⟩) = _
        rw [fB', fX, fA, map_sub, rPolyToMBFwd_ofR0]; dsimp only [RationalGL2.matA]
        rw [rPolyToMBFwd_mat]; simp [rPolyToMBFwdR0, fwdFA, MatrixShape.colL]
  AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext hR) (AlgHom.ext hL)

lemma rPolyMultiBlockEquiv_apply (sh : MatrixShape) (x : RPoly sh) :
    rPolyMultiBlockEquiv sh x = rPolyToMBFwd sh x := rfl

end Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper
