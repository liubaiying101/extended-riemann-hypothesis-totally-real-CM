module

public import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper2
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 3 for `ComplexExactness`
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper

lemma detIdeal2_le_ker_R {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {m : ℕ}
    (f : Lib.General.Algebra.Determinantal.TwoByMMatrixPoly R m →ₐ[R] A)
    (hf : ∀ i j : Fin m, f (MvPolynomial.X (0, i)) * f (MvPolynomial.X (1, j)) -
      f (MvPolynomial.X (0, j)) * f (MvPolynomial.X (1, i)) = 0) :
    ∀ a ∈ Lib.General.Algebra.Determinantal.detIdeal2 R m, f a = 0 := by
  change Lib.General.Algebra.Determinantal.detIdeal2 R m ≤ RingHom.ker f.toRingHom
  rw [Lib.General.Algebra.Determinantal.detIdeal2, MvPolynomial.determinantalIdeal_le_iff]
  intro row col
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Matrix.mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det, Matrix.det_fin_two]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
    Matrix.mvPolynomialX_apply]
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ match i with | 0 => Or.inl rfl | 1 => Or.inr rfl
  rcases hfin2 (row 0) with h0 | h0 <;> rcases hfin2 (row 1) with h1 | h1 <;>
    simp [h0, h1, mul_comm]
  · exact hf (col 0) (col 1)
  · rw [show f (MvPolynomial.X (0, col 1)) * f (MvPolynomial.X (1, col 0)) -
        f (MvPolynomial.X (0, col 0)) * f (MvPolynomial.X (1, col 1)) =
      -(f (MvPolynomial.X (0, col 0)) * f (MvPolynomial.X (1, col 1)) -
        f (MvPolynomial.X (0, col 1)) * f (MvPolynomial.X (1, col 0))) by ring,
      hf (col 0) (col 1), neg_zero]

noncomputable def bwdBlockL (R : Type) [CommRing R] (sh : MatrixShape)
    (l : List (Fin sh.s)) :
    ∀ l' : List (Fin sh.s), (∀ w ∈ l', w ∈ l) →
      QuotBlock R sh l' →ₐ[R]
        (MvPolynomial
          (Lib.General.Algebra.Determinantal.MultiBlockVar (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) R ⧸
          detIdealLR R sh l)
  | [], _ => Algebra.ofId R _
  | w :: ws, hw =>
    let f0 : Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m w) →ₐ[R] _ :=
      Ideal.Quotient.liftₐ _
        (MvPolynomial.aeval fun p ↦ Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨w, p⟩)))))
        (detIdeal2_le_ker_R _ fun i j ↦ by
          simp only [MvPolynomial.aeval_X, ← map_mul, ← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.subset_span ⟨w, hw w List.mem_cons_self, i, j, rfl⟩))
    show (Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m w) ⊗[R]
        QuotBlock R sh ws) →ₐ[R] _ from
      Algebra.TensorProduct.productMap f0
        (bwdBlockL R sh l ws fun u hu ↦ hw u (List.mem_cons_of_mem w hu))

lemma bwdBlockL_blockGenL (R : Type) [CommRing R] (sh : MatrixShape) (l : List (Fin sh.s)) :
    ∀ (l' : List (Fin sh.s)) (_hl' : l'.Nodup) (hw : ∀ w ∈ l', w ∈ l)
      (v : Fin sh.s) (_hv : v ∈ l') (p : Fin 2 × Fin (sh.m v)),
      bwdBlockL R sh l l' hw (blockGenL R sh l' v p) =
        Ideal.Quotient.mk (detIdealLR R sh l) (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩))))
  | [], _, _, _, hv, _ => nomatch hv
  | w :: ws, hl', hw, v, hv, p => by
    by_cases h : v = w
    · subst h; dsimp only [bwdBlockL, blockGenL]; simp only [↓reduceDIte]
      erw [Algebra.TensorProduct.productMap_apply_tmul, Ideal.Quotient.lift_mk]; simp
    · have hv' : v ∈ ws := (List.mem_cons.mp hv).resolve_left h
      dsimp only [bwdBlockL, blockGenL]; simp only [h, ↓reduceDIte]
      erw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      exact bwdBlockL_blockGenL R sh l ws hl'.of_cons _ v hv' p

lemma quotBlock_algHom_ext (R : Type) [CommRing R] (sh : MatrixShape)
    {A : Type*} [CommRing A] [Algebra R A] :
    ∀ (l : List (Fin sh.s)) (_hl : l.Nodup) (g₁ g₂ : QuotBlock R sh l →ₐ[R] A),
      (∀ v ∈ l, ∀ p, g₁ (blockGenL R sh l v p) = g₂ (blockGenL R sh l v p)) → g₁ = g₂
  | [], _, g₁, g₂, _ => AlgHom.ext fun n ↦ (g₁.commutes n).trans (g₂.commutes n).symm
  | w :: ws, hl, g₁, g₂, h => by
    apply Algebra.TensorProduct.ext
      (A := Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m w))
      (B := QuotBlock R sh ws)
    · apply Ideal.Quotient.algHom_ext; ext p
      have hw := h w List.mem_cons_self p
      dsimp only [blockGenL] at hw; simp only [↓reduceDIte] at hw; exact hw
    · exact quotBlock_algHom_ext R sh ws hl.of_cons
        (g₁.comp Algebra.TensorProduct.includeRight)
        (g₂.comp Algebra.TensorProduct.includeRight) fun v hv p ↦ by
          have hvw : v ≠ w := fun heq ↦ (List.nodup_cons.mp hl).1 (heq ▸ hv)
          have hmem := h v (List.mem_cons_of_mem w hv) p
          dsimp only [blockGenL] at hmem; simp only [hvw, ↓reduceDIte] at hmem; exact hmem

lemma mvar_blk_eq {nAux k s nForms : ℕ} {bs : Fin s → ℕ} {v w : Fin s}
    {p : Fin 2 × Fin (bs v)} {q : Fin 2 × Fin (bs w)}
    (h : (Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)) :
        Lib.General.Algebra.Determinantal.MultiBlockVar nAux k s nForms bs) =
        Sum.inr (Sum.inr (Sum.inr ⟨w, q⟩))) : v = w :=
  (Sigma.ext_iff.mp (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))).1

noncomputable def mbQuotFwd0 (R : Type) [CommRing R] (sh : MatrixShape)
    (l : List (Fin sh.s)) :
    MvPolynomial
      (Lib.General.Algebra.Determinantal.MultiBlockVar (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) R →ₐ[R]
      MvPolynomial (RestVar sh l) (QuotBlock R sh l) :=
  letI := Classical.decPred (· ∈ l)
  let mkRest : ∀ z : Lib.General.Algebra.Determinantal.MultiBlockVar
      (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m,
      (∀ v ∈ l, ∀ p, z ≠ Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩))) →
      MvPolynomial (RestVar sh l) (QuotBlock R sh l) :=
    fun z hz ↦ MvPolynomial.X ⟨z, hz⟩
  MvPolynomial.aeval fun
    | Sum.inl a => mkRest (Sum.inl a) fun _ _ _ h ↦ by cases h
    | Sum.inr (Sum.inl uj) => mkRest (Sum.inr (Sum.inl uj)) fun _ _ _ h ↦ by cases h
    | Sum.inr (Sum.inr (Sum.inl i)) =>
      mkRest (Sum.inr (Sum.inr (Sum.inl i))) fun _ _ _ h ↦ by cases h
    | Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)) =>
      if hv : v ∈ l then MvPolynomial.C (blockGenL R sh l v p)
      else mkRest (Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩))) fun w hw _ heq ↦
        hv (mvar_blk_eq heq.symm ▸ hw)

noncomputable def mbQuotEquiv (R : Type) [CommRing R] (sh : MatrixShape)
    (l : List (Fin sh.s)) (hl : l.Nodup) :
    (MvPolynomial
      (Lib.General.Algebra.Determinantal.MultiBlockVar (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) R ⧸
      detIdealLR R sh l) ≃ₐ[R] MvPolynomial (RestVar sh l) (QuotBlock R sh l) :=
  let fwd0 := mbQuotFwd0 R sh l
  have hfwd_blk (v : Fin sh.s) (hv : v ∈ l) (p : Fin 2 × Fin (sh.m v)) :
      fwd0 (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)))) =
        MvPolynomial.C (blockGenL R sh l v p) := by
    dsimp only [fwd0, mbQuotFwd0]; rw [MvPolynomial.aeval_X]; simp [hv]
  have hfwd_rest (z : RestVar sh l) :
      fwd0 (MvPolynomial.X z.1) = MvPolynomial.X z := by
    rcases z with ⟨a | uj | i | ⟨v, p⟩, hz⟩
    · dsimp only [fwd0, mbQuotFwd0]; rw [MvPolynomial.aeval_X]
    · dsimp only [fwd0, mbQuotFwd0]; rw [MvPolynomial.aeval_X]
    · dsimp only [fwd0, mbQuotFwd0]; rw [MvPolynomial.aeval_X]
    · have hnv : v ∉ l := fun hv ↦ hz v hv p rfl
      dsimp only [fwd0, mbQuotFwd0]; rw [MvPolynomial.aeval_X]; simp [hnv]
  let fwd : (MvPolynomial (Lib.General.Algebra.Determinantal.MultiBlockVar
        (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) R ⧸ detIdealLR R sh l) →ₐ[R]
      MvPolynomial (RestVar sh l) (QuotBlock R sh l) :=
    Ideal.Quotient.liftₐ (detIdealLR R sh l) fwd0 (by
      change detIdealLR R sh l ≤ RingHom.ker fwd0.toRingHom
      rw [detIdealLR, Ideal.span_le]; rintro _ ⟨v, hv, i, j, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_sub, map_mul, map_mul, hfwd_blk v hv, hfwd_blk v hv, hfwd_blk v hv, hfwd_blk v hv,
        ← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_sub, blockGenL_det, map_zero])
  let bwdBlock := bwdBlockL R sh l l fun _ h ↦ h
  let bwd : MvPolynomial (RestVar sh l) (QuotBlock R sh l) →ₐ[R]
      (MvPolynomial (Lib.General.Algebra.Determinantal.MultiBlockVar
        (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) R ⧸ detIdealLR R sh l) :=
    { MvPolynomial.eval₂Hom bwdBlock.toRingHom fun z ↦ Ideal.Quotient.mk _ (MvPolynomial.X z.1) with
      commutes' := fun r ↦ by simp [bwdBlock.commutes] }
  let cAlg : QuotBlock R sh l →ₐ[R] MvPolynomial (RestVar sh l) (QuotBlock R sh l) :=
    { (MvPolynomial.C : QuotBlock R sh l →+* MvPolynomial (RestVar sh l) (QuotBlock R sh l)) with
      commutes' := fun _ ↦ rfl }
  have hR : fwd.comp bwd = AlgHom.id R _ := by
    refine AlgHom.ext fun x ↦ RingHom.congr_fun (MvPolynomial.ringHom_ext ?_ ?_) x
    · have heq : (fwd.comp bwd).comp cAlg = cAlg := by
        refine quotBlock_algHom_ext R sh l hl _ _ fun v hv p ↦ ?_
        change fwd (bwd (MvPolynomial.C (blockGenL R sh l v p))) = MvPolynomial.C (blockGenL R sh l v p)
        rw [show bwd (MvPolynomial.C (blockGenL R sh l v p)) = bwdBlock (blockGenL R sh l v p) from
          MvPolynomial.eval₂Hom_C _ _ _]
        rw [bwdBlockL_blockGenL R sh l l hl _ v hv p]
        exact hfwd_blk v hv p
      intro q; exact AlgHom.congr_fun heq q
    · intro z
      change fwd (bwd (MvPolynomial.X z)) = MvPolynomial.X z
      rw [show bwd (MvPolynomial.X z) = Ideal.Quotient.mk (detIdealLR R sh l) (MvPolynomial.X z.1) from
        MvPolynomial.eval₂Hom_X' _ _ z]
      exact hfwd_rest z
  have hL : bwd.comp fwd = AlgHom.id R _ := by
    apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro z
    change bwd (fwd0 (MvPolynomial.X z)) = Ideal.Quotient.mk _ (MvPolynomial.X z)
    rcases z with a | uj | i | ⟨v, p⟩
    · rw [hfwd_rest ⟨Sum.inl a, fun _ _ _ h ↦ by cases h⟩]
      exact MvPolynomial.eval₂Hom_X' _ _ _
    · rw [hfwd_rest ⟨Sum.inr (Sum.inl uj), fun _ _ _ h ↦ by cases h⟩]
      exact MvPolynomial.eval₂Hom_X' _ _ _
    · rw [hfwd_rest ⟨Sum.inr (Sum.inr (Sum.inl i)), fun _ _ _ h ↦ by cases h⟩]
      exact MvPolynomial.eval₂Hom_X' _ _ _
    · by_cases hv : v ∈ l
      · rw [hfwd_blk v hv p, show bwd (MvPolynomial.C (blockGenL R sh l v p)) =
            bwdBlock (blockGenL R sh l v p) from MvPolynomial.eval₂Hom_C _ _ _]
        exact bwdBlockL_blockGenL R sh l l hl _ v hv p
      · have hz : ∀ w ∈ l, ∀ p', (Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)) :
            Lib.General.Algebra.Determinantal.MultiBlockVar
              (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) ≠ Sum.inr (Sum.inr (Sum.inr ⟨w, p'⟩)) :=
          fun w hw _ heq ↦ hv (mvar_blk_eq heq.symm ▸ hw)
        rw [hfwd_rest ⟨Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)), hz⟩]
        exact MvPolynomial.eval₂Hom_X' _ _ _
  AlgEquiv.ofAlgHom fwd bwd hR hL

lemma mbQuotEquiv_mk_X_blk (R : Type) [CommRing R] (sh : MatrixShape)
    (l : List (Fin sh.s)) (hl : l.Nodup) (v : Fin sh.s) (hv : v ∉ l) (p : Fin 2 × Fin (sh.m v)) :
    mbQuotEquiv R sh l hl (Ideal.Quotient.mk (detIdealLR R sh l)
      (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩))))) =
    MvPolynomial.X ⟨Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)), fun _w hw _ heq ↦
      hv (mvar_blk_eq heq.symm ▸ hw)⟩ := by
  change mbQuotFwd0 R sh l (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)))) = _
  dsimp only [mbQuotFwd0]; rw [MvPolynomial.aeval_X]; simp [hv]

lemma flat_of_ringEquiv_compat {A S T : Type} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A T] (f : A →+* S) (ψ : S ≃+* T) (hcompat : ∀ a, ψ (f a) = algebraMap A T a)
    (hflat : Module.Flat A T) :
    letI : Algebra A S := f.toAlgebra; Module.Flat A S := by
  let _ : Algebra A S := f.toAlgebra
  exact Module.Flat.of_linearEquiv
    { ψ.toAddEquiv with
      map_smul' := fun a s ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        change ψ (f a * s) = algebraMap A T a * ψ s
        rw [map_mul, hcompat] }

lemma flat_of_ringEquiv_symm {S T : Type} [CommRing S] [CommRing T] (e : T ≃+* S) :
    letI : Algebra S T := e.symm.toRingHom.toAlgebra; Module.Flat S T := by
  let _ : Algebra S T := e.symm.toRingHom.toAlgebra
  exact Module.Flat.of_linearEquiv
    { e.toAddEquiv with
      map_smul' := fun s x ↦ by
        change e (e.symm s * x) = s * e x
        rw [map_mul, e.apply_symm_apply] }

end Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper
