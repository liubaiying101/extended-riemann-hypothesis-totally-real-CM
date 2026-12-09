module

public import Lib.HilbertGalois.Quaternion.AdelicSplitting
public import Lib.HilbertGalois.Quaternion.GL2EllipticOrbit
import Lib.HilbertGalois.Quaternion.HilbertReciprocity
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Archimedean character matching between `ellOrbital1D` and `D.weightRep`

Round-3 skeleton split from `EllipticMatching.lean`:
* `trace_symMatrix_conj`: conjugation invariance of `Matrix.trace (symMatrix n A)`.
* `finIdeleNorm_adelicNrd_conj`: conjugation invariance of `finIdeleNorm (D.adelicNrd _)`.
* `trace_weightRep_eq_prod_ellOrbital1D`: for definite `D` split at all finite places (`k ≥ 3`)
  and matching elliptic `(δ, γ)`, the algebraic-normalized `Tr(weightRep (parallel k) δ)` equals
  `∏_τ (ellOrbital1D k (ellAngle γ τ) + ellOrbital1D k (-ellAngle γ τ))`.
-/

@[expose] public section
noncomputable section

open Complex NumberField Lib.HilbertModularForms IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Conjugation invariance of the trace of `symMatrix n`. -/
theorem trace_symMatrix_conj (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (P : GL (Fin 2) ℂ) :
    Matrix.trace (symMatrix n (P.val * A * P.inv)) = Matrix.trace (symMatrix n A) := by
  rw [symMatrix_mul, symMatrix_mul, Matrix.trace_mul_cycle, ← symMatrix_mul,
    show P.inv * P.val = 1 from P.inv_val, symMatrix_one, Matrix.one_mul]

omit [IsTotallyReal F] in
/-- Conjugation invariance of `finIdeleNorm (D.adelicNrd _)`. -/
theorem finIdeleNorm_adelicNrd_conj (D : QuatAlg F) (q : D.QuatAdelic) (δ : D.Carrierˣ) :
    finIdeleNorm (D.adelicNrd (q⁻¹ * D.diagEmb δ * q)) =
      finIdeleNorm (D.adelicNrd (D.diagEmb δ)) := by
  simp only [map_mul, map_inv]
  rw [mul_right_comm, inv_mul_cancel, one_mul]

private lemma symMatrix_smul_trace (n : ℕ) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (symMatrix n (c • A)) = c ^ n * Matrix.trace (symMatrix n A) := by
  have h1 : symMatrix n (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = c ^ n • 1 := by
    ext i j
    have hmon : MvPolynomial.monomial (symExp n j) (1 : ℂ) =
        MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1 := by
      simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    have hx0 : symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (0 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 0 := by simp [symLinHom]
    have hx1 : symLinHom (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (1 : Fin 2)) =
        MvPolynomial.C c * MvPolynomial.X 1 := by simp [symLinHom]
    have hpow : n - j.1 + j.1 = n := Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)
    dsimp [symMatrix]
    rw [hmon, map_mul, map_pow, map_pow, hx0, hx1, mul_pow, mul_pow,
      show (MvPolynomial.C c ^ (n - j.1) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) *
          (MvPolynomial.C c ^ j.1 * MvPolynomial.X 1 ^ j.1) =
          MvPolynomial.C (c ^ (n - j.1 + j.1)) *
            (MvPolynomial.X (0 : Fin 2) ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by
        rw [pow_add, map_mul, map_pow, map_pow]; ring,
      hpow, ← hmon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have hinj : (symExp n j = symExp n i) ↔ i = j := by
      refine ⟨fun h ↦ Fin.ext (by simpa [symExp] using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h).symm),
        fun h ↦ by subst h; rfl⟩
    simp [Matrix.one_apply, hinj]
  rw [show c • A = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * A by simp,
    symMatrix_mul, h1, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

private lemma exists_conj_diag_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) (l₁ l₂ : ℂ)
    (hne : l₁ ≠ l₂) (htr : Matrix.trace M = l₁ + l₂) (hdet : M.det = l₁ * l₂) :
    ∃ P : GL (Fin 2) ℂ, P.val * M * P.inv = !![l₁, 0; 0, l₂] := by
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have htr' : a + d = l₁ + l₂ := by simpa [Matrix.trace_fin_two] using htr
  have hdet' : a * d - b * c = l₁ * l₂ := by simpa [Matrix.det_fin_two] using hdet
  have mkConj (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : Q.det ≠ 0)
      (hMQ : M * Q = Q * !![l₁, 0; 0, l₂]) :
      ∃ P : GL (Fin 2) ℂ, P.val * M * P.inv = !![l₁, 0; 0, l₂] := by
    let g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mk'' Q (isUnit_iff_ne_zero.mpr hQ)
    refine ⟨g⁻¹, ?_⟩
    have hg : (g⁻¹).val * M * (g⁻¹).inv = g.inv * M * g.val := rfl
    rw [hg, mul_assoc, show M * g.val = g.val * !![l₁, 0; 0, l₂] from hMQ, ← mul_assoc,
      g.inv_val, Matrix.one_mul]
  by_cases hb : b ≠ 0
  · refine mkConj !![b, b; l₁ - a, l₂ - a] ?_ ?_
    · rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show b * (l₂ - a) - b * (l₁ - a) = b * (l₂ - l₁) by ring]
      exact mul_ne_zero hb (sub_ne_zero.mpr hne.symm)
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · dsimp [a, b]; ring
      · dsimp [a, b]; ring
      · dsimp [a, b, c, d]; linear_combination -hdet' + l₁ * htr'
      · dsimp [a, b, c, d]; linear_combination -hdet' + l₂ * htr'
  · push Not at hb
    have hroots : (a - l₁) * (a - l₂) = 0 := by
      rw [hb, zero_mul, sub_zero] at hdet'
      linear_combination a * htr' - hdet'
    rcases mul_eq_zero.mp hroots with ha1 | ha2
    · have ha_eq : a = l₁ := sub_eq_zero.mp ha1
      have hd_eq : d = l₂ := by linear_combination htr' - ha_eq
      refine mkConj !![1, 0; c / (l₁ - l₂), 1] (by simp [Matrix.det_fin_two]) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hb, ha_eq, hd_eq]
      field_simp [sub_ne_zero.mpr hne]; ring
    · have ha_eq : a = l₂ := sub_eq_zero.mp ha2
      have hd_eq : d = l₁ := by linear_combination htr' - ha_eq
      refine mkConj !![0, 1; 1, c / (l₂ - l₁)] (by simp [Matrix.det_fin_two]) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, hb, ha_eq, hd_eq]
      field_simp [sub_ne_zero.mpr hne.symm]; ring

private lemma prod_realEmb_eq_norm_local (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    exact Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F, fun φ ↦
      ⟨InfinitePlace.mk φ, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
      _ _ fun _ ↦ rfl
  exact_mod_cast h

/-- **Archimedean matching** (even `[F : ℚ]` forced by definite `D` + `e : AdelicSplitIso D`):
for `k ≥ 3` and matching elliptic `(δ, γ)` with `D.trd δ = tr γ` and `D.nrd δ = det γ`,
`|nrd δ|_f^{(k-2)/2} Tr(weightRep (parallel k) δ) = ∏_τ (ellOrbital1D k θ_τ + ellOrbital1D k (-θ_τ))`. -/
theorem trace_weightRep_eq_prod_ellOrbital1D
    (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (e : AdelicSplitIso D)
    {k : ℕ} (hk : 3 ≤ k) (δ : D.Carrierˣ) (γ : GL (Fin 2) F)
    (hγ : IsTotallyImaginaryElliptic γ)
    (htr : D.trd δ.val = Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))
    (hnrd : D.nrd δ.val = (γ.det : F)) :
    (((finIdeleNorm (D.adelicNrd (D.diagEmb δ))) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
        LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) δ) =
      ∏ τ : InfinitePlace F, (ellOrbital1D k (ellAngle γ τ) + ellOrbital1D k (-ellAngle γ τ)) := by
  have heven_inf : Even (Finset.univ : Finset (InfinitePlace F)).card := by
    have hev := D.even_ramPlaces_card
    have hinf : D.ramInfPlaces = Set.univ := Set.eq_univ_iff_forall.mpr fun τ ↦ hdef τ
    have hfin : D.ramFinPlaces = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
      hv ⟨e.localSplit v⟩
    rw [hinf, hfin, Set.ncard_empty, add_zero, Set.ncard_univ, Nat.card_eq_fintype_card,
      ← Finset.card_univ] at hev
    exact hev
  have hdet_pos (τ : InfinitePlace F) : 0 < realEmb τ (γ.det : F) := by
    nlinarith [hγ τ, sq_nonneg (realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)))]
  have hsin_ne (τ : InfinitePlace F) : Real.sin (ellAngle γ τ) ≠ 0 := by
    dsimp only [ellAngle]
    set t := realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))
    set d := realEmb τ (γ.det : F)
    have hr : 0 < 2 * Real.sqrt d := mul_pos two_pos (Real.sqrt_pos.mpr (hdet_pos τ))
    have hsq : t ^ 2 < (2 * Real.sqrt d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hdet_pos τ).le]; linarith [hγ τ]
    have hlt1 : (t / (2 * Real.sqrt d)) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos hr)]; exact hsq
    rw [Real.sin_arccos]
    exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have htrace_rep : LinearMap.trace ℂ _ (D.weightRep (QuatWeight.parallel k) δ) =
      ∏ τ : InfinitePlace F, Matrix.trace (symMatrix (k - 2) (D.toGL2Complex τ δ).val) := by
    let M : Matrix (InfinitePlace F → Fin (k - 2 + 1)) (InfinitePlace F → Fin (k - 2 + 1)) ℂ :=
      fun idx idx' ↦ ∏ τ, symMatrix (k - 2) (D.toGL2Complex τ δ).val (idx τ) (idx' τ)
    change LinearMap.trace ℂ ((InfinitePlace F → Fin (k - 2 + 1)) → ℂ)
        (Matrix.mulVecLin fun idx idx' ↦
          (∏ τ, ((D.toGL2Complex τ δ).det.val) ^ (0 : ℤ)) * M idx idx') = _
    simp only [zpow_zero, Finset.prod_const_one, one_mul]
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (InfinitePlace F → Fin (k - 2 + 1)))]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr]
    have hdiag (idx : InfinitePlace F → Fin (k - 2 + 1)) :
        (Matrix.mulVecLin M) ((Pi.basisFun ℂ (InfinitePlace F → Fin (k - 2 + 1))) idx) idx =
          M idx idx := by
      simp [Pi.basisFun_apply, Matrix.mulVec_single]
    simp_rw [hdiag]
    exact (Fintype.prod_sum fun τ i ↦ symMatrix (k - 2) (D.toGL2Complex τ δ).val i i).symm
  have hplace (τ : InfinitePlace F) :
      Matrix.trace (symMatrix (k - 2) (D.toGL2Complex τ δ).val) =
        ((Real.sqrt (realEmb τ (γ.det : F)) ^ (k - 2) : ℝ) : ℂ) *
          Matrix.trace (symMatrix (k - 2)
            !![Complex.exp (Complex.I * (ellAngle γ τ : ℂ)), 0;
               0, Complex.exp (-Complex.I * (ellAngle γ τ : ℂ))]) := by
    set d := realEmb τ (γ.det : F)
    set t := realEmb τ (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F))
    set r := Real.sqrt d
    set θ := ellAngle γ τ
    have hd_pos : 0 < d := hdet_pos τ
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
    have hcos : Real.cos θ = t / (2 * r) := by
      dsimp only [θ, ellAngle, t, r, d]
      have hsq : t ^ 2 < (2 * r) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith [hγ τ]
      have habs : |t / (2 * r)| < 1 := by
        rw [abs_div, abs_of_pos (mul_pos two_pos hr_pos), div_lt_one (mul_pos two_pos hr_pos)]
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (mul_pos two_pos hr_pos).le)
      exact Real.cos_arccos (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le
    let α₁ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let α₂ : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
    let l₁ : ℂ := (r : ℂ) * α₁
    let l₂ : ℂ := (r : ℂ) * α₂
    have hne : l₁ ≠ l₂ := by
      intro heq
      have hα : α₁ = α₂ := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') heq
      have him := congrArg Complex.im (sub_eq_zero.mpr hα)
      rw [show α₁ = Complex.exp ((θ : ℂ) * Complex.I) from by dsimp [α₁]; ring_nf,
        show α₂ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by dsimp [α₂]; push_cast; ring_nf,
        Complex.exp_mul_I, Complex.exp_mul_I] at him
      simp [Complex.sin_neg] at him
      exact hsin_ne τ him
    let s : ℂ := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose
    have hs2 : s ^ 2 = τ.embedding D.a :=
      (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose_spec
    have hM_eq : (D.toGL2Complex τ δ).val =
        !![τ.embedding δ.val.re + s * τ.embedding δ.val.imI,
           τ.embedding D.b * (τ.embedding δ.val.imJ + s * τ.embedding δ.val.imK);
           τ.embedding δ.val.imJ - s * τ.embedding δ.val.imK,
           τ.embedding δ.val.re - s * τ.embedding δ.val.imI] := rfl
    have hM_tr : Matrix.trace (D.toGL2Complex τ δ).val = l₁ + l₂ := by
      have hq_tr : Matrix.trace (D.toGL2Complex τ δ).val = τ.embedding (D.trd δ.val) := by
        rw [hM_eq, Matrix.trace_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuatAlg.trd, quatTrd, LinearMap.coe_mk, AddHom.coe_mk,
          map_mul, map_ofNat]
        ring
      have hsum : α₁ + α₂ = 2 * (Real.cos θ : ℂ) := by
        rw [show α₁ = Complex.exp ((θ : ℂ) * Complex.I) from by dsimp [α₁]; ring_nf,
          show α₂ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) from by dsimp [α₂]; push_cast; ring_nf,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      rw [hq_tr, htr]
      have htr_emb : τ.embedding (Matrix.trace (γ : Matrix (Fin 2) (Fin 2) F)) = (t : ℂ) := by
        dsimp [t, realEmb]; rw [InfinitePlace.embedding_of_isReal_apply]
      rw [htr_emb, show l₁ + l₂ = (r : ℂ) * (α₁ + α₂) from (mul_add _ _ _).symm, hsum, hcos]
      push_cast; field_simp [hr_pos.ne']
    have hM_det : (D.toGL2Complex τ δ).val.det = l₁ * l₂ := by
      have hq_det : (D.toGL2Complex τ δ).val.det = τ.embedding (D.nrd δ.val) := by
        rw [hM_eq, Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuatAlg.nrd, quatNrd, MonoidWithZeroHom.coe_mk,
          ZeroHom.coe_mk, QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star,
          QuaternionAlgebra.imI_star, QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
          map_add, map_sub, map_mul, map_neg, map_zero]
        ring_nf
        rw [hs2]
        ring
      have hmul : α₁ * α₂ = 1 := by
        dsimp [α₁, α₂]
        rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring,
          Complex.exp_zero]
      rw [hq_det, hnrd]
      have hdet_emb : τ.embedding (γ.det : F) = (d : ℂ) := by
        dsimp [d, realEmb]; rw [InfinitePlace.embedding_of_isReal_apply]
      rw [hdet_emb, show l₁ * l₂ = (r : ℂ) ^ 2 * (α₁ * α₂) from by dsimp [l₁, l₂]; ring,
        hmul, mul_one, ← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le]
    obtain ⟨P, hP⟩ := exists_conj_diag_fin_two (D.toGL2Complex τ δ).val l₁ l₂ hne hM_tr hM_det
    rw [← trace_symMatrix_conj (k - 2) (D.toGL2Complex τ δ).val P, hP,
      show !![l₁, 0; 0, l₂] = (r : ℂ) • !![α₁, 0; 0, α₂] by ext i j; fin_cases i <;> fin_cases j <;> simp [l₁, l₂],
      symMatrix_smul_trace, Complex.ofReal_pow]
  have hr_prod : ∏ τ : InfinitePlace F, (Real.sqrt (realEmb τ (γ.det : F)) ^ (k - 2) : ℝ) =
      |(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ (((k : ℝ) - 2) / 2) := by
    have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : F) : ℝ) := by
      rw [← prod_realEmb_eq_norm_local]
      exact Finset.prod_pos fun τ _ ↦ hdet_pos τ
    have hterm (τ : InfinitePlace F) :
        Real.sqrt (realEmb τ (γ.det : F)) ^ (k - 2) =
          (realEmb τ (γ.det : F)) ^ (((k : ℝ) - 2) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (_ ^ (1 / 2 : ℝ)) (k - 2),
        ← Real.rpow_mul (hdet_pos τ).le, Nat.cast_sub (by omega), Nat.cast_ofNat]
      congr 1; ring
    simp_rw [hterm]
    rw [← prod_rpow_eq Finset.univ _ (fun τ _ ↦ (hdet_pos τ).le),
      prod_realEmb_eq_norm_local, abs_of_pos hnorm_pos]
  have hfin_norm : finIdeleNorm (D.adelicNrd (D.diagEmb δ)) =
      |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ := by
    have heq : D.adelicNrd (D.diagEmb δ) = New.principalIdele γ.det := by
      apply Units.ext
      change quatNrd (quatMap (algebraMap F (New.𝔸f F)) δ.val) = algebraMap F (New.𝔸f F) (γ.det : F)
      have hq : quatNrd (quatMap (algebraMap F (New.𝔸f F)) δ.val) =
          algebraMap F (New.𝔸f F) (D.nrd δ.val) := by simp [quatNrd, quatMap]
      rw [hq, hnrd]
    rw [heq]
    exact eq_inv_of_mul_eq_one_left (finIdeleNorm_principal_mul_norm γ.det)
  rw [htrace_rep]
  simp_rw [hplace]
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, hr_prod, hfin_norm, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.mul_rpow (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _)]
  have hnorm_ne : |(Algebra.norm ℚ (γ.det : F) : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero))
  rw [inv_mul_cancel₀ hnorm_ne, Real.one_rpow, Complex.ofReal_one, one_mul]
  exact (prod_ellOrbital1D_even_sign heven_inf hk (ellAngle γ) fun τ _ ↦ hsin_ne τ).symm

end Lib.HilbertGalois
