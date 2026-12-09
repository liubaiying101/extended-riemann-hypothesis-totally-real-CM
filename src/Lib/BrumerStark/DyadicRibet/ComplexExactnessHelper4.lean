module

public import Lib.BrumerStark.DyadicRibet.ComplexConstruction
public import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper3
import Lib.General.Algebra.Determinantal.BaseChangeNaturality
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Helper part 4 for `ComplexExactness`
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper

lemma quotBlockStep_flat (R : Type) [CommRing R] (sh : MatrixShape)
    (hflat : ∀ m, Module.Flat R (Lib.General.Algebra.Determinantal.DeterminantalQuot R m))
    (l : List (Fin sh.s)) (v : Fin sh.s) (hv : v ∉ l) :
    let A := Lib.General.Algebra.Determinantal.TwoByMMatrixPoly R (sh.m v)
    let S := MvPolynomial (RestVar sh l) (QuotBlock R sh l)
    letI : Algebra A S :=
      (MvPolynomial.aeval (R := R) fun p : Fin 2 × Fin (sh.m v) ↦
        (MvPolynomial.X ⟨Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)), fun _w hw _ heq ↦
          hv (mvar_blk_eq heq.symm ▸ hw)⟩ : S)).toRingHom.toAlgebra
    Module.Flat A S := by
  let A := Lib.General.Algebra.Determinantal.TwoByMMatrixPoly R (sh.m v)
  let Q := QuotBlock R sh l
  let S := MvPolynomial (RestVar sh l) Q
  let vVar : Fin 2 × Fin (sh.m v) → RestVar sh l := fun p ↦
    ⟨Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)), fun w hw _ heq ↦
      hv (mvar_blk_eq heq.symm ▸ hw)⟩
  let := Classical.decPred (fun z : Lib.General.Algebra.Determinantal.MultiBlockVar
      (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m ↦
    ∃ p, z = Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)))
  let eVar : RestVar sh l ≃ (Fin 2 × Fin (sh.m v)) ⊕ RestVar sh (v :: l) :=
    { toFun := fun ⟨z, hz⟩ ↦
        if h : ∃ p, z = Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)) then Sum.inl h.choose
        else Sum.inr ⟨z, fun w hw p heq ↦ by
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact h ⟨p, heq⟩
          · exact hz w hw' p heq⟩
      invFun := fun
        | Sum.inl p => vVar p
        | Sum.inr ⟨z, hz⟩ => ⟨z, fun w hw ↦ hz w (List.mem_cons_of_mem v hw)⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        by_cases h : ∃ p, z = Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩))
        · simp only [h, ↓reduceDIte]; ext1; exact h.choose_spec.symm
        · simp only [h, ↓reduceDIte]
      right_inv := fun
        | Sum.inl p => by
          have h : ∃ p', (Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)) :
              Lib.General.Algebra.Determinantal.MultiBlockVar
                (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) =
              Sum.inr (Sum.inr (Sum.inr ⟨v, p'⟩)) := ⟨p, rfl⟩
          dsimp only [vVar]; simp only [h, ↓reduceDIte]; congr 1
          exact eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h.choose_spec.symm)))).2
        | Sum.inr ⟨z, hz⟩ => by
          have h : ¬ ∃ p, z = Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)) :=
            fun ⟨p, hp⟩ ↦ hz v List.mem_cons_self p hp
          simp only [h, ↓reduceDIte] }
  let B := A ⊗[R] Q
  let T := MvPolynomial (RestVar sh (v :: l)) B
  let inclR : Q →ₐ[R] T :=
    { MvPolynomial.C.comp Algebra.TensorProduct.includeRight.toRingHom with
      commutes' := fun r ↦ by
        change MvPolynomial.C ((1 : A) ⊗ₜ[R] algebraMap R Q r) =
          MvPolynomial.C (algebraMap R B r)
        rw [← Algebra.TensorProduct.algebraMap_apply'] }
  let gVar : RestVar sh l → T := fun z ↦ match eVar z with
    | Sum.inl p => MvPolynomial.C (MvPolynomial.X p ⊗ₜ[R] (1 : Q))
    | Sum.inr z' => MvPolynomial.X z'
  let fwd : S →ₐ[R] T :=
    { MvPolynomial.eval₂Hom inclR.toRingHom gVar with
      commutes' := fun r ↦ by
        change MvPolynomial.eval₂Hom inclR.toRingHom gVar (MvPolynomial.C (algebraMap R Q r)) = _
        rw [MvPolynomial.eval₂Hom_C]; exact inclR.commutes r }
  let cAlgS : Q →ₐ[R] S := { (MvPolynomial.C : Q →+* S) with commutes' := fun _ ↦ rfl }
  let cAlgT : B →ₐ[R] T := { (MvPolynomial.C : B →+* T) with commutes' := fun _ ↦ rfl }
  let bwdB : B →ₐ[R] S :=
    Algebra.TensorProduct.productMap (MvPolynomial.aeval fun p ↦ MvPolynomial.X (vVar p)) cAlgS
  let bwd : T →ₐ[R] S :=
    { MvPolynomial.eval₂Hom bwdB.toRingHom fun z' ↦ MvPolynomial.X (eVar.symm (Sum.inr z')) with
      commutes' := fun r ↦ by
        change MvPolynomial.eval₂Hom bwdB.toRingHom _ (MvPolynomial.C (algebraMap R B r)) = _
        rw [MvPolynomial.eval₂Hom_C]; exact bwdB.commutes r }
  have hfb : ∀ b : B, fwd (bwd (MvPolynomial.C b)) = MvPolynomial.C b := by
    suffices h : (fwd.comp bwd).comp cAlgT = cAlgT from fun b ↦ AlgHom.congr_fun h b
    apply Algebra.TensorProduct.ext (A := A) (B := Q)
    · apply MvPolynomial.algHom_ext; intro p
      change fwd (bwd (MvPolynomial.C (MvPolynomial.X p ⊗ₜ[R] (1 : Q)))) =
        MvPolynomial.C (MvPolynomial.X p ⊗ₜ[R] (1 : Q))
      rw [show bwd (MvPolynomial.C (MvPolynomial.X p ⊗ₜ[R] (1 : Q))) =
          bwdB (MvPolynomial.X p ⊗ₜ[R] (1 : Q)) from MvPolynomial.eval₂Hom_C _ _ _]
      dsimp only [bwdB]; rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one,
        MvPolynomial.aeval_X]
      change MvPolynomial.eval₂Hom inclR.toRingHom gVar (MvPolynomial.X (vVar p)) = _
      rw [MvPolynomial.eval₂Hom_X']; dsimp only [gVar]
      rw [show vVar p = eVar.symm (Sum.inl p) from rfl, eVar.apply_symm_apply]
    · apply AlgHom.ext; intro q
      change fwd (bwd (MvPolynomial.C ((1 : A) ⊗ₜ[R] q))) = MvPolynomial.C ((1 : A) ⊗ₜ[R] q)
      rw [show bwd (MvPolynomial.C ((1 : A) ⊗ₜ[R] q)) = bwdB ((1 : A) ⊗ₜ[R] q) from
        MvPolynomial.eval₂Hom_C _ _ _]
      dsimp only [bwdB]; rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      change fwd (MvPolynomial.C q) = _; exact MvPolynomial.eval₂Hom_C _ _ q
  have hR : ∀ t : T, fwd (bwd t) = t := fun t ↦ by
    suffices h : fwd.comp bwd = AlgHom.id R T from AlgHom.congr_fun h t
    refine AlgHom.ext fun x ↦ RingHom.congr_fun (MvPolynomial.ringHom_ext (fun b ↦ hfb b) fun z' ↦ ?_) x
    change fwd (bwd (MvPolynomial.X z')) = MvPolynomial.X z'
    rw [show bwd (MvPolynomial.X z') = MvPolynomial.X (eVar.symm (Sum.inr z')) from
      MvPolynomial.eval₂Hom_X' _ _ z']
    change MvPolynomial.eval₂Hom inclR.toRingHom gVar (MvPolynomial.X (eVar.symm (Sum.inr z'))) = _
    rw [MvPolynomial.eval₂Hom_X']; dsimp only [gVar]; rw [eVar.apply_symm_apply]
  have hL : ∀ s : S, bwd (fwd s) = s := fun s ↦ by
    suffices h : bwd.comp fwd = AlgHom.id R S from AlgHom.congr_fun h s
    refine AlgHom.ext fun x ↦ RingHom.congr_fun (MvPolynomial.ringHom_ext (fun q ↦ ?_) fun z ↦ ?_) x
    · change bwd (fwd (MvPolynomial.C q)) = MvPolynomial.C q
      rw [show fwd (MvPolynomial.C q) = MvPolynomial.C ((1 : A) ⊗ₜ[R] q) from
        MvPolynomial.eval₂Hom_C _ _ q]
      rw [show bwd (MvPolynomial.C ((1 : A) ⊗ₜ[R] q)) = bwdB ((1 : A) ⊗ₜ[R] q) from
        MvPolynomial.eval₂Hom_C _ _ _]
      dsimp only [bwdB]; rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]; rfl
    · change bwd (fwd (MvPolynomial.X z)) = MvPolynomial.X z
      rw [show fwd (MvPolynomial.X z) = gVar z from MvPolynomial.eval₂Hom_X' _ _ z]
      dsimp only [gVar]
      cases hcase : eVar z with
      | inl p =>
        rw [show bwd (MvPolynomial.C (MvPolynomial.X p ⊗ₜ[R] (1 : Q))) =
            bwdB (MvPolynomial.X p ⊗ₜ[R] (1 : Q)) from MvPolynomial.eval₂Hom_C _ _ _]
        dsimp only [bwdB]; rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one,
          MvPolynomial.aeval_X]
        change MvPolynomial.X (eVar.symm (Sum.inl p)) = MvPolynomial.X z
        rw [← hcase, eVar.symm_apply_apply]
      | inr z' =>
        rw [show bwd (MvPolynomial.X z') = MvPolynomial.X (eVar.symm (Sum.inr z')) from
          MvPolynomial.eval₂Hom_X' _ _ z', ← hcase, eVar.symm_apply_apply]
  let ψ : S ≃ₐ[R] T := AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext hR) (AlgHom.ext hL)
  let fAS : A →+* S := (MvPolynomial.aeval (R := R) fun p ↦ (MvPolynomial.X (vVar p) : S)).toRingHom
  have hψ_alg : ∀ a : A, ψ (fAS a) = algebraMap A T a := by
    intro a
    suffices h : ψ.toRingEquiv.toRingHom.comp fAS = algebraMap A T from RingHom.congr_fun h a
    apply MvPolynomial.ringHom_ext
    · intro r
      change ψ (fAS (algebraMap R A r)) = algebraMap A T (algebraMap R A r)
      have hfR : fAS (algebraMap R A r) = algebraMap R S r :=
        (MvPolynomial.aeval (R := R) fun p ↦ (MvPolynomial.X (vVar p) : S)).commutes r
      rw [hfR, ψ.commutes, IsScalarTower.algebraMap_apply R A T]
    · intro p
      simp only [RingHom.coe_comp, Function.comp_apply, fAS, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.aeval_X]
      change MvPolynomial.eval₂Hom inclR.toRingHom gVar (MvPolynomial.X (vVar p)) =
        MvPolynomial.C (MvPolynomial.X p ⊗ₜ[R] (1 : Q))
      rw [MvPolynomial.eval₂Hom_X']; dsimp only [gVar]
      rw [show vVar p = eVar.symm (Sum.inl p) from rfl, eVar.apply_symm_apply]
  refine flat_of_ringEquiv_compat fAS ψ.toRingEquiv hψ_alg ?_
  have hflQ := quotBlock_flat R sh hflat l
  have hflB : Module.Flat A B := Module.Flat.baseChange R A Q
  have : Module.Free B T := Module.Free.of_basis (MvPolynomial.basisMonomials (RestVar sh (v :: l)) B)
  have hflT : Module.Flat B T := Module.Flat.of_free
  exact Module.Flat.trans A B T

noncomputable def fBRMat (sh : MatrixShape) (v : Fin sh.s) :
    Matrix (Fin 2) (Fin (sh.m v)) (RPoly sh) :=
  Matrix.of fun r σ ↦ match r with | 0 => fB sh (sh.colL ⟨v, σ⟩) | 1 => fB' sh ⟨v, σ⟩

lemma fBR_eq_toLin' (sh : MatrixShape) (v : Fin sh.s) :
    fBR sh v = Matrix.toLin' (fBRMat sh v) := by
  ext σ r; fin_cases r <;> rfl

lemma quot_barBRComplex_exactAt (sh : MatrixShape) (l : List (Fin sh.s)) (hl : l.Nodup)
    (v : Fin sh.s) (hv : v ∉ l) (q : ℕ) :
    (Lib.General.Algebra.Determinantal.barBRComplex
      (Matrix.toLin' ((fBRMat sh v).map (Ideal.Quotient.mk (idealL sh l))))).ExactAt (q + 1) := by
  let S := RPoly sh ⧸ idealL sh l
  let mk : RPoly sh →+* S := Ideal.Quotient.mk (idealL sh l)
  let M : Matrix (Fin 2) (Fin (sh.m v)) S := (fBRMat sh v).map mk
  let A := Lib.General.Algebra.Determinantal.TwoByMMatrixPoly ℤ (sh.m v)
  let e₁ : S ≃+* (MultiBlockPoly sh ⧸ detIdealL sh l) :=
    Ideal.quotientEquiv (idealL sh l) (detIdealL sh l) (rPolyMultiBlockEquiv sh).toRingEquiv
      (map_idealL sh l).symm
  let e₂ := mbQuotEquiv ℤ sh l hl
  let T₀ := MvPolynomial (RestVar sh l) (QuotBlock ℤ sh l)
  let ψ : S ≃+* T₀ := e₁.trans e₂.toRingEquiv
  let vVar : Fin 2 × Fin (sh.m v) → RestVar sh l := fun p ↦
    ⟨Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)), fun w hw _ heq ↦
      hv (mvar_blk_eq heq.symm ▸ hw)⟩
  let _ : Algebra A T₀ :=
    (MvPolynomial.aeval (R := ℤ) fun p ↦ (MvPolynomial.X (vVar p) : T₀)).toRingHom.toAlgebra
  have hψ_alg : ∀ a : A, ψ (Lib.General.Algebra.Determinantal.matrixEvalHom M a) =
      algebraMap A T₀ a := by
    intro a
    suffices h : ψ.toRingHom.comp (Lib.General.Algebra.Determinantal.matrixEvalHom M) =
        algebraMap A T₀ from RingHom.congr_fun h a
    apply MvPolynomial.ringHom_ext
    · intro n; simp [Lib.General.Algebra.Determinantal.matrixEvalHom, map_intCast]
    · rintro ⟨r, σ⟩
      simp only [RingHom.coe_comp, Function.comp_apply,
        Lib.General.Algebra.Determinantal.matrixEvalHom, MvPolynomial.eval₂Hom_X']
      change e₂ (e₁ (mk (fBRMat sh v r σ))) =
        MvPolynomial.aeval (R := ℤ) (fun p ↦ (MvPolynomial.X (vVar p) : T₀)) (MvPolynomial.X (r, σ))
      rw [MvPolynomial.aeval_X]
      have hfv : (rPolyMultiBlockEquiv sh) (fBRMat sh v r σ) =
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (r, σ)⟩))) := by
        fin_cases r <;> dsimp only [fBRMat, Matrix.of_apply]
        · simp only [rPolyMultiBlockEquiv_apply]
          rw [fB]; dsimp only [RationalGL2.matB]; rw [rPolyToMBFwd_mat]; simp [fwdFB, MatrixShape.colL]
        · simp only [rPolyMultiBlockEquiv_apply]
          rw [fB', fX, fA, map_sub, rPolyToMBFwd_ofR0]; dsimp only [RationalGL2.matA]
          rw [rPolyToMBFwd_mat]; simp [rPolyToMBFwdR0, fwdFA, MatrixShape.colL]
      have he1 : e₁ (mk (fBRMat sh v r σ)) =
          Ideal.Quotient.mk (detIdealL sh l)
            (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (r, σ)⟩)))) := by
        dsimp only [e₁]; erw [Ideal.quotientEquiv_mk]; rw [← hfv]; rfl
      rw [he1]
      exact mbQuotEquiv_mk_X_blk ℤ sh l hl v hv (r, σ)
  exact Lib.General.Algebra.Determinantal.genericBarBRComplex_exactAt_of_flat M
    (flat_of_ringEquiv_compat (Lib.General.Algebra.Determinantal.matrixEvalHom M) ψ hψ_alg
      (quotBlockStep_flat ℤ sh Lib.General.Algebra.Determinantal.determinantalQuot_flat_int l v hv))
    q

/-- **BS2 Prop. 7.13 Step 1a (`L798`)**: each Type-L bar-expanded Buchsbaum–Rim complex
`brFactorC sh v` is exact in all positive degrees (flat base change of universal acyclicity). -/
theorem brFactorC_exactAt (sh : MatrixShape) (v : Fin sh.s) (q : ℕ) :
    (brFactorC sh v).ExactAt (q + 1) := by
  have hbot : idealL sh [] = ⊥ := by simp [idealL]
  let e : RPoly sh ≃+* (RPoly sh ⧸ idealL sh []) :=
    (RingEquiv.quotientBot (RPoly sh)).symm.trans (Ideal.quotEquivOfEq hbot.symm)
  have hmap : ((fBRMat sh v).map (Ideal.Quotient.mk (idealL sh []))).map e.symm.toRingHom =
      fBRMat sh v := by
    ext r σ
    have he : e (fBRMat sh v r σ) = Ideal.Quotient.mk (idealL sh []) (fBRMat sh v r σ) := by
      dsimp only [e, RingEquiv.trans_apply]; erw [Ideal.quotEquivOfEq_mk]
    change e.symm (Ideal.Quotient.mk (idealL sh []) (fBRMat sh v r σ)) = fBRMat sh v r σ
    rw [← he, e.symm_apply_apply]
  have hex := quot_barBRComplex_exactAt sh [] List.nodup_nil v List.not_mem_nil q
  have hres := Lib.General.Algebra.Determinantal.barBRComplex_exactAt_of_flat_baseChange
    e.symm.toRingHom ((fBRMat sh v).map (Ideal.Quotient.mk (idealL sh [])))
    (flat_of_ringEquiv_symm e) hex
  rw [hmap, ← fBR_eq_toLin'] at hres
  exact hres

end Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper
