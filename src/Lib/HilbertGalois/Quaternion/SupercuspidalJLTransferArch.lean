module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
public import Lib.HilbertGalois.Quaternion.EllipticOrbital1D
import Lib.HilbertGalois.Quaternion.ArchimedeanMatching
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferNeatOrd
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# General-weight archimedean trace matching for `D_∞` vs `D_{v₀}`

Provides `archimedean_trace_match_general_weight`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem archimedean_trace_match_general_weight
    (D_inf D_v₀ : QuatAlg F) (hdef : D_inf.IsDefiniteQuat) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) (hw : ∀ τ : InfinitePlace F, 2 ≤ w.k τ) (hw₀ : 3 ≤ w.k τ₀)
    {δ : D_inf.Carrierˣ} (hnc : δ ∉ D_inf.centerUnits)
    {δ' : D_v₀.Carrierˣ} (htr : D_inf.trd δ.val = D_v₀.trd δ'.val)
    (hnrd : D_inf.nrd δ.val = D_v₀.nrd δ'.val) :
    let θ₀ := Real.arccos (realEmb τ₀ (D_v₀.trd δ'.val) / (2 * Real.sqrt (realEmb τ₀ (D_v₀.nrd δ'.val))))
    (((realEmb τ₀ (D_v₀.nrd δ'.val) : ℝ) ^ (((w.k τ₀ : ℝ) - 2) / 2 + (w.detPow τ₀ : ℝ)) : ℝ) : ℂ) *
        (ellOrbital1D (w.k τ₀) θ₀ + ellOrbital1D (w.k τ₀) (-θ₀)) *
        LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D_v₀.indefWeightRep τ₀ w δ') =
      -LinearMap.trace ℂ (QuatWeightSpace F w) (D_inf.weightRep w δ) := by
  have hneg (τ : InfinitePlace F) :
      (realEmb τ (D_inf.trd δ.val)) ^ 2 < 4 * realEmb τ (D_inf.nrd δ.val) := by
    let x : D_inf.Carrier := ⟨0, δ.val.imI, δ.val.imJ, δ.val.imK⟩
    have hdiff : 4 * realEmb τ (D_inf.nrd δ.val) - (realEmb τ (D_inf.trd δ.val)) ^ 2 =
        4 * realEmb τ (D_inf.nrd x) := by simp [x, QuatAlg.trd, quatTrd, QuatAlg.nrd, quatNrd, map_ofNat]; ring
    obtain ⟨hnn, hz⟩ := realEmb_nrd_nonneg_of_ram (hdef τ) x
    refine lt_of_sub_pos (lt_of_le_of_ne (by rw [hdiff]; positivity) (Ne.symm fun h0 ↦ hnc ?_))
    have hx0 := hz (by rw [hdiff] at h0; linarith)
    have hxi : δ.val.imI = 0 := congrArg QuaternionAlgebra.imI hx0
    have hxj : δ.val.imJ = 0 := congrArg QuaternionAlgebra.imJ hx0
    have hxk : δ.val.imK = 0 := congrArg QuaternionAlgebra.imK hx0
    exact ⟨Units.mk0 δ.val.re fun hr ↦ δ.ne_zero (QuaternionAlgebra.ext hr hxi hxj hxk),
      Units.ext (QuaternionAlgebra.ext rfl hxi.symm hxj.symm hxk.symm)⟩
  let θ (τ : InfinitePlace F) : ℝ :=
    Real.arccos (realEmb τ (D_inf.trd δ.val) / (2 * Real.sqrt (realEmb τ (D_inf.nrd δ.val))))
  have hdet_pos (τ : InfinitePlace F) : 0 < realEmb τ (D_inf.nrd δ.val) := by
    nlinarith [hneg τ, sq_nonneg (realEmb τ (D_inf.trd δ.val))]
  have hsin_ne (τ : InfinitePlace F) : Real.sin (θ τ) ≠ 0 := by
    dsimp [θ]; set t := realEmb τ (D_inf.trd δ.val); set d := realEmb τ (D_inf.nrd δ.val)
    have hlt1 : (t / (2 * Real.sqrt d)) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr (hdet_pos τ)))),
        mul_pow, Real.sq_sqrt (hdet_pos τ).le]; linarith [hneg τ]
    rw [Real.sin_arccos]; exact (Real.sqrt_pos.mpr (by linarith)).ne'
  have htr_def : LinearMap.trace ℂ (QuatWeightSpace F w) (D_inf.weightRep w δ) =
      ∏ τ : InfinitePlace F,
        (((D_inf.toGL2Complex τ δ).det.val) ^ w.detPow τ *
          Matrix.trace (symMatrix (w.k τ - 2) (D_inf.toGL2Complex τ δ).val)) := by
    let ι := ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1)
    let M : Matrix ι ι ℂ := fun idx idx' ↦
      (∏ τ, ((D_inf.toGL2Complex τ δ).det.val) ^ w.detPow τ) *
        ∏ τ, symMatrix (w.k τ - 2) (D_inf.toGL2Complex τ δ).val (idx τ) (idx' τ)
    change LinearMap.trace ℂ (ι → ℂ) (Matrix.mulVecLin M) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
    have hdiag (idx : ι) : (Matrix.mulVecLin M) ((Pi.basisFun ℂ ι) idx) idx = M idx idx := by
      simp [Pi.basisFun_apply, Matrix.mulVec_single]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, hdiag, M,
      ← Finset.mul_sum]
    rw [← Fintype.prod_sum fun τ i ↦ symMatrix (w.k τ - 2) (D_inf.toGL2Complex τ δ).val i i,
      ← Finset.prod_mul_distrib]
  have htr_indef : LinearMap.trace ℂ (IndefWeightSpace F τ₀ w) (D_v₀.indefWeightRep τ₀ w δ') =
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (((D_v₀.toGL2Complex τ.1 δ').det.val) ^ w.detPow τ.1 *
          Matrix.trace (symMatrix (w.k τ.1 - 2) (D_v₀.toGL2Complex τ.1 δ').val)) := by
    let ι := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
    let M : Matrix ι ι ℂ := fun idx idx' ↦
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          ((D_v₀.toGL2Complex τ.1 δ').det.val) ^ w.detPow τ.1) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
          symMatrix (w.k τ.1 - 2) (D_v₀.toGL2Complex τ.1 δ').val (idx τ) (idx' τ)
    have hrep : D_v₀.indefWeightRep τ₀ w δ' = Matrix.mulVecLin M := LinearMap.ext fun v ↦ funext fun idx ↦ rfl
    rw [hrep, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι)]
    have hdiag (idx : ι) : (Matrix.mulVecLin M) ((Pi.basisFun ℂ ι) idx) idx = M idx idx := by
      simp [Pi.basisFun_apply, Matrix.mulVec_single]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_repr, hdiag, M,
      ← Finset.mul_sum]
    rw [← Fintype.prod_sum fun (τ : {τ : InfinitePlace F // τ ≠ τ₀}) i ↦
        symMatrix (w.k τ.1 - 2) (D_v₀.toGL2Complex τ.1 δ').val i i,
      ← Finset.prod_mul_distrib]
  have hfactor (D : QuatAlg F) (q : D.Carrierˣ) (htr_q : D.trd q.val = D_inf.trd δ.val)
      (hnrd_q : D.nrd q.val = D_inf.nrd δ.val) (τ : InfinitePlace F) :
      ((D.toGL2Complex τ q).det.val) ^ w.detPow τ *
          Matrix.trace (symMatrix (w.k τ - 2) (D.toGL2Complex τ q).val) =
        (((realEmb τ (D_inf.nrd δ.val) : ℝ) ^ (((w.k τ : ℝ) - 2) / 2 + (w.detPow τ : ℝ)) : ℝ) : ℂ) *
          Matrix.trace (symMatrix (w.k τ - 2)
            !![Complex.exp (Complex.I * (θ τ : ℂ)), 0; 0, Complex.exp (-Complex.I * (θ τ : ℂ))]) := by
    set d := realEmb τ (D_inf.nrd δ.val); set t := realEmb τ (D_inf.trd δ.val)
    set r := Real.sqrt d; have hd_pos : 0 < d := hdet_pos τ; have hr_pos : 0 < r := Real.sqrt_pos.mpr hd_pos
    have hcos : Real.cos (θ τ) = t / (2 * r) := by
      dsimp [θ, t, r, d]; have hsq : t ^ 2 < (2 * r) ^ 2 := by rw [mul_pow, Real.sq_sqrt hd_pos.le]; linarith [hneg τ]
      have habs : |t / (2 * r)| < 1 := by
        rw [abs_div, abs_of_pos (mul_pos two_pos hr_pos), div_lt_one (mul_pos two_pos hr_pos)]
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq (mul_pos two_pos hr_pos).le)
      exact Real.cos_arccos (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le
    let α₁ : ℂ := Complex.exp (Complex.I * (θ τ : ℂ)); let α₂ : ℂ := Complex.exp (-Complex.I * (θ τ : ℂ))
    let l₁ : ℂ := (r : ℂ) * α₁; let l₂ : ℂ := (r : ℂ) * α₂
    have hne : l₁ ≠ l₂ := fun heq ↦ by
      have him := congrArg Complex.im (sub_eq_zero.mpr (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') heq))
      rw [show α₁ = Complex.exp ((θ τ : ℂ) * Complex.I) from by dsimp [α₁]; ring_nf,
        show α₂ = Complex.exp (((-θ τ : ℝ) : ℂ) * Complex.I) from by dsimp [α₂]; push_cast; ring_nf,
        Complex.exp_mul_I, Complex.exp_mul_I] at him
      simp [Complex.sin_neg] at him; exact hsin_ne τ him
    let s : ℂ := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose
    have hs2 : s ^ 2 = τ.embedding D.a := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose_spec
    have hM_eq : (D.toGL2Complex τ q).val = !![τ.embedding q.val.re + s * τ.embedding q.val.imI,
        τ.embedding D.b * (τ.embedding q.val.imJ + s * τ.embedding q.val.imK);
        τ.embedding q.val.imJ - s * τ.embedding q.val.imK, τ.embedding q.val.re - s * τ.embedding q.val.imI] := rfl
    have hq_tr : Matrix.trace (D.toGL2Complex τ q).val = τ.embedding (D.trd q.val) := by
      rw [hM_eq, Matrix.trace_fin_two]; simp [QuatAlg.trd, quatTrd, LinearMap.coe_mk, AddHom.coe_mk, map_mul, map_ofNat]; ring
    have hq_det : (D.toGL2Complex τ q).val.det = τ.embedding (D.nrd q.val) := by
      rw [hM_eq, Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, QuatAlg.nrd, quatNrd, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
        QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, map_add, map_sub, map_mul, map_neg, map_zero]
      ring_nf; rw [hs2]; ring
    have hM_tr : Matrix.trace (D.toGL2Complex τ q).val = l₁ + l₂ := by
      have hsum : α₁ + α₂ = 2 * (Real.cos (θ τ) : ℂ) := by
        rw [show α₁ = Complex.exp ((θ τ : ℂ) * Complex.I) from by dsimp [α₁]; ring_nf,
          show α₂ = Complex.exp (((-θ τ : ℝ) : ℂ) * Complex.I) from by dsimp [α₂]; push_cast; ring_nf,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
      rw [hq_tr, htr_q, show τ.embedding (D_inf.trd δ.val) = (t : ℂ) from by
        dsimp [t, realEmb]; rw [InfinitePlace.embedding_of_isReal_apply],
        show l₁ + l₂ = (r : ℂ) * (α₁ + α₂) from (mul_add _ _ _).symm, hsum, hcos]
      push_cast; field_simp [hr_pos.ne']
    have hM_det : (D.toGL2Complex τ q).val.det = l₁ * l₂ := by
      have hmul : α₁ * α₂ = 1 := by
        dsimp [α₁, α₂]; rw [← Complex.exp_add, show Complex.I * (θ τ : ℂ) + -Complex.I * (θ τ : ℂ) = 0 by ring, Complex.exp_zero]
      rw [hq_det, hnrd_q, show τ.embedding (D_inf.nrd δ.val) = (d : ℂ) from by
        dsimp [d, realEmb]; rw [InfinitePlace.embedding_of_isReal_apply],
        show l₁ * l₂ = (r : ℂ) ^ 2 * (α₁ * α₂) from by dsimp [l₁, l₂]; ring, hmul, mul_one,
        ← Complex.ofReal_pow, Real.sq_sqrt hd_pos.le]
    have hdet_rpow : ((D.toGL2Complex τ q).det.val) ^ w.detPow τ * ((r ^ (w.k τ - 2) : ℝ) : ℂ) =
        (((d : ℝ) ^ (((w.k τ : ℝ) - 2) / 2 + (w.detPow τ : ℝ)) : ℝ) : ℂ) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, hq_det, hnrd_q,
        show τ.embedding (D_inf.nrd δ.val) = (d : ℂ) from by dsimp [d, realEmb]; rw [InfinitePlace.embedding_of_isReal_apply],
        ← Complex.ofReal_zpow, ← Complex.ofReal_mul]
      congr 1; rw [Real.rpow_add hd_pos, mul_comm, Real.rpow_intCast]; congr 1
      dsimp [r]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le,
        Nat.cast_sub (hw τ), Nat.cast_ofNat]; congr 1; ring
    have hsym_diag : ∃ P : GL (Fin 2) ℂ, P.val * (D.toGL2Complex τ q).val * P.inv = !![l₁, 0; 0, l₂] := by
      set a := (D.toGL2Complex τ q).val 0 0; set b := (D.toGL2Complex τ q).val 0 1
      set c := (D.toGL2Complex τ q).val 1 0; set e := (D.toGL2Complex τ q).val 1 1
      have htr' : a + e = l₁ + l₂ := by simpa [Matrix.trace_fin_two] using hM_tr
      have hdet' : a * e - b * c = l₁ * l₂ := by simpa [Matrix.det_fin_two] using hM_det
      have mkC (Q : Matrix (Fin 2) (Fin 2) ℂ) (hQ : Q.det ≠ 0) (hMQ : (D.toGL2Complex τ q).val * Q = Q * !![l₁, 0; 0, l₂]) :
          ∃ P : GL (Fin 2) ℂ, P.val * (D.toGL2Complex τ q).val * P.inv = !![l₁, 0; 0, l₂] := by
        let g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mk'' Q (isUnit_iff_ne_zero.mpr hQ)
        exact ⟨g⁻¹, by rw [show (g⁻¹ : GL (Fin 2) ℂ).val = g.inv from rfl, show (g⁻¹ : GL (Fin 2) ℂ).inv = g.val from rfl,
          mul_assoc, show (D.toGL2Complex τ q).val * g.val = g.val * !![l₁, 0; 0, l₂] from hMQ,
          ← mul_assoc, g.inv_val, Matrix.one_mul]⟩
      by_cases hb : b ≠ 0
      · refine mkC !![b, b; l₁ - a, l₂ - a] (by rw [Matrix.det_fin_two]; simp; rw [show b * (l₂ - a) - b * (l₁ - a) = b * (l₂ - l₁) by ring]; exact mul_ne_zero hb (sub_ne_zero.mpr hne.symm)) ?_
        ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
          [(dsimp [a, b]; ring); (dsimp [a, b]; ring); (dsimp [a, b, c, e]; linear_combination -hdet' + l₁ * htr'); (dsimp [a, b, c, e]; linear_combination -hdet' + l₂ * htr')]
      · push Not at hb
        rcases mul_eq_zero.mp (by rw [hb, zero_mul, sub_zero] at hdet'; linear_combination a * htr' - hdet' : (a - l₁) * (a - l₂) = 0) with ha1 | ha2
        · have ha_eq : a = l₁ := sub_eq_zero.mp ha1; have he_eq : e = l₂ := by linear_combination htr' - ha_eq
          refine mkC !![1, 0; c / (l₁ - l₂), 1] (by simp [Matrix.det_fin_two]) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, e, hb, ha_eq, he_eq]; field_simp [sub_ne_zero.mpr hne]; ring)
        · have ha_eq : a = l₂ := sub_eq_zero.mp ha2; have he_eq : e = l₁ := by linear_combination htr' - ha_eq
          refine mkC !![0, 1; 1, c / (l₂ - l₁)] (by simp [Matrix.det_fin_two]) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, e, hb, ha_eq, he_eq]; field_simp [sub_ne_zero.mpr hne.symm]; ring)
    obtain ⟨P, hP⟩ := hsym_diag
    have hsmul : symMatrix (w.k τ - 2) ((r : ℂ) • !![α₁, 0; 0, α₂]) = ((r : ℂ) ^ (w.k τ - 2)) • symMatrix (w.k τ - 2) !![α₁, 0; 0, α₂] := by
      rw [show (r : ℂ) • !![α₁, 0; 0, α₂] = ((r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * !![α₁, 0; 0, α₂] by simp, symMatrix_mul]
      have h1 (c₀ : ℂ) : symMatrix (w.k τ - 2) (c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (c₀ ^ (w.k τ - 2)) • 1 := by
        ext i j
        have hmon : MvPolynomial.monomial (symExp (w.k τ - 2) j) (1 : ℂ) = MvPolynomial.X (0 : Fin 2) ^ (w.k τ - 2 - j.1) * MvPolynomial.X 1 ^ j.1 := by
          simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
        have hx0 : symLinHom (c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (0 : Fin 2)) = MvPolynomial.C c₀ * MvPolynomial.X 0 := by simp [symLinHom]
        have hx1 : symLinHom (c₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (MvPolynomial.X (1 : Fin 2)) = MvPolynomial.C c₀ * MvPolynomial.X 1 := by simp [symLinHom]
        dsimp [symMatrix]; rw [hmon, map_mul, map_pow, map_pow, hx0, hx1, mul_pow, mul_pow,
          show (MvPolynomial.C c₀ ^ (w.k τ - 2 - j.1) * MvPolynomial.X (0 : Fin 2) ^ (w.k τ - 2 - j.1)) * (MvPolynomial.C c₀ ^ j.1 * MvPolynomial.X 1 ^ j.1) =
            MvPolynomial.C (c₀ ^ (w.k τ - 2 - j.1 + j.1)) * (MvPolynomial.X (0 : Fin 2) ^ (w.k τ - 2 - j.1) * MvPolynomial.X 1 ^ j.1) by rw [pow_add, map_mul, map_pow, map_pow]; ring,
          Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt), ← hmon, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        simp [Matrix.one_apply, show (symExp (w.k τ - 2) j = symExp (w.k τ - 2) i) ↔ i = j from
          ⟨fun h ↦ Fin.ext (by simpa [symExp] using (congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h).symm), fun h ↦ by subst h; rfl⟩]
      rw [h1 (r : ℂ), Matrix.smul_mul, Matrix.one_mul]
    rw [← trace_symMatrix_conj (w.k τ - 2) _ P, hP, show !![l₁, 0; 0, l₂] = (r : ℂ) • !![α₁, 0; 0, α₂] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [l₁, l₂], hsmul, Matrix.trace_smul, smul_eq_mul,
      ← mul_assoc, ← Complex.ofReal_pow, hdet_rpow]
  let F_arch (τ : InfinitePlace F) : ℂ :=
    (((realEmb τ (D_inf.nrd δ.val) : ℝ) ^ (((w.k τ : ℝ) - 2) / 2 + (w.detPow τ : ℝ)) : ℝ) : ℂ) *
      Matrix.trace (symMatrix (w.k τ - 2)
        !![Complex.exp (Complex.I * (θ τ : ℂ)), 0; 0, Complex.exp (-Complex.I * (θ τ : ℂ))])
  rw [htr_def, htr_indef]
  simp_rw [hfactor D_inf δ rfl rfl, hfactor D_v₀ δ' htr.symm hnrd.symm]
  change _ * _ * (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, F_arch τ.1) = -∏ τ : InfinitePlace F, F_arch τ
  rw [Fintype.prod_equiv (Equiv.subtypeEquivRight fun τ ↦ by simp)
      (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ F_arch τ.1)
      (fun τ : ↥(Finset.univ.erase τ₀) ↦ F_arch τ.1) fun _ ↦ rfl,
    Finset.prod_coe_sort (Finset.univ.erase τ₀) F_arch,
    ← hnrd, ← htr,
    show Real.arccos (realEmb τ₀ (D_inf.trd δ.val) / (2 * Real.sqrt (realEmb τ₀ (D_inf.nrd δ.val)))) = θ τ₀ from rfl,
    ellOrbital1D_add_neg_eq_neg_symTrace hw₀ (hsin_ne τ₀),
    mul_neg, neg_mul]
  congr 1
  simpa [F_arch] using Finset.mul_prod_erase Finset.univ F_arch (Finset.mem_univ τ₀)

end Lib.HilbertGalois.SJL