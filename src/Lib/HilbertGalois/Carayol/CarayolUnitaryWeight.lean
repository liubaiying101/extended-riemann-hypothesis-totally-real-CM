module

public import Lib.HilbertGalois.Interface.QuaternionDefs
public import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.HilbertGalois.Carayol.CarayolProperCurve
import Lib.HilbertGalois.Carayol.CarayolSymUnitary
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Canonical Unitary Inner Product on `IndefWeightSpace`

For an indefinite quaternion algebra `D / F` split at `τ₀` and ramified at all `τ ≠ τ₀`,
each ramified local embedding conjugates into a unitary-similitude group up to `√(τ(nrd γ))`.
Combined with the Bombieri–Weyl binomial scaling (`CarayolSymUnitary`), this defines a
`ContinuousLinearEquiv` `indefWeightUnitaryEquiv : IndefWeightSpace F τ₀ w ≃L[ℂ] EuclideanSpace ℂ _`
under which `D.indefWeightRep τ₀ w γ` scales the Hermitian inner product by
`∏_{τ ≠ τ₀} τ(nrd γ)^{2 * detPow τ + (k τ - 2)}`.
-/

@[expose] public section

noncomputable section

open Complex Matrix NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix InnerProductSpace

namespace Lib.HilbertGalois.Carayol

section RamifiedQuatUnitary

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] in
private lemma embedding_eq_realEmb (τ : InfinitePlace F) (x : F) :
    τ.embedding x = (realEmb τ x : ℂ) :=
  (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) x).symm

lemma toGL2Complex_det_eq_realEmb_nrd (D : QuatAlg F) (τ : InfinitePlace F) (γ : D.Carrierˣ) :
    (D.toGL2Complex τ γ).det.val = (realEmb τ (D.nrd γ.val) : ℂ) := by
  let a := τ.embedding D.a
  let b := τ.embedding D.b
  have ha : a ≠ 0 := (map_ne_zero_iff _ τ.embedding.injective).mpr D.ha
  have hb : b ≠ 0 := (map_ne_zero_iff _ τ.embedding.injective).mpr D.hb
  let s := (IsAlgClosed.exists_pow_nat_eq a two_pos).choose
  have hs2 : s ^ 2 = a := (IsAlgClosed.exists_pow_nat_eq a two_pos).choose_spec
  rcases γ with ⟨⟨r, i, j, k⟩, γ_inv, h1, h2⟩
  have hq : quatMap τ.embedding (⟨r, i, j, k⟩ : D.Carrier) =
      (⟨(realEmb τ r : ℂ), (realEmb τ i : ℂ), (realEmb τ j : ℂ), (realEmb τ k : ℂ)⟩ : D.atComplex τ) := by
    ext <;> simp [quatMap, embedding_eq_realEmb]
  have hn : D.nrd ⟨r, i, j, k⟩ = r ^ 2 - D.a * i ^ 2 - D.b * j ^ 2 + D.a * D.b * k ^ 2 := by
    simp [QuatAlg.nrd, quatNrd]; ring
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change (quatComplexSplit a b ha hb (quatMap τ.embedding (⟨r, i, j, k⟩ : D.Carrier))).det = _
  rw [hq, hn]
  simp only [quatComplexSplit, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, AlgEquiv.coe_mk, Equiv.coe_fn_mk, map_add, map_sub, map_mul, map_pow,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [show b = (realEmb τ D.b : ℂ) from embedding_eq_realEmb τ D.b]
  have hs2' : s ^ 2 = (realEmb τ D.a : ℂ) := hs2.trans (embedding_eq_realEmb τ D.a)
  dsimp only [s, a] at hs2' ⊢
  linear_combination -(Complex.ofReal (realEmb τ i) ^ 2 -
    Complex.ofReal (realEmb τ D.b) * Complex.ofReal (realEmb τ k) ^ 2) * hs2'

def ramConjMat (D : QuatAlg F) (τ : InfinitePlace F) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(Real.sqrt (-realEmb τ D.b) : ℂ), (1 : ℂ)]

lemma ramConjMat_mul_inv (D : QuatAlg F) (τ : InfinitePlace F) (hns : ¬ D.IsSplitAtInfPlace τ) :
    ramConjMat D τ * Matrix.diagonal ![(Real.sqrt (-realEmb τ D.b) : ℂ)⁻¹, (1 : ℂ)] = 1 := by
  have hsb_ne : (Real.sqrt (-realEmb τ D.b) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (realEmb_a_b_neg_of_not_split hns).2)).ne'
  ext i j; fin_cases i <;> fin_cases j <;> simp [ramConjMat, mul_inv_cancel₀ hsb_ne]

lemma ramConjMat_inv_mul (D : QuatAlg F) (τ : InfinitePlace F) (hns : ¬ D.IsSplitAtInfPlace τ) :
    Matrix.diagonal ![(Real.sqrt (-realEmb τ D.b) : ℂ)⁻¹, (1 : ℂ)] * ramConjMat D τ = 1 := by
  have hsb_ne : (Real.sqrt (-realEmb τ D.b) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr (realEmb_a_b_neg_of_not_split hns).2)).ne'
  ext i j; fin_cases i <;> fin_cases j <;> simp [ramConjMat, inv_mul_cancel₀ hsb_ne]

lemma ramConjMat_unitary_similitude (D : QuatAlg F) (τ : InfinitePlace F)
    (hns : ¬ D.IsSplitAtInfPlace τ) (γ : D.Carrierˣ) :
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(Real.sqrt (-realEmb τ D.b) : ℂ)⁻¹, (1 : ℂ)]
    let U := Pinv * (D.toGL2Complex τ γ).val * ramConjMat D τ
    Uᴴ * U = (realEmb τ (D.nrd γ.val) : ℂ) • 1 := by
  have hab := realEmb_a_b_neg_of_not_split hns
  let s := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose
  have hs2 : s ^ 2 = τ.embedding D.a := (IsAlgClosed.exists_pow_nat_eq _ two_pos).choose_spec
  let sb : ℝ := Real.sqrt (-realEmb τ D.b)
  have hsb2 : (sb : ℂ) ^ 2 = -(τ.embedding D.b) := by
    rw [embedding_eq_realEmb, ← Complex.ofReal_pow, Real.sq_sqrt (neg_pos.mpr hab.2).le]; push_cast; ring
  have hsb_c : (sb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hab.2)).ne'
  have hs_conj : starRingEnd ℂ s = -s := by
    let z : ℂ := s / Complex.I
    have hsq : z ^ 2 = ((-realEmb τ D.a : ℝ) : ℂ) := by
      dsimp only [z]; rw [div_pow, Complex.I_sq, hs2, embedding_eq_realEmb, div_neg, div_one, Complex.ofReal_neg]
    have him : z.im = 0 := by
      have h0 : z.re * z.im = 0 := by
        have him2 := congrArg Complex.im hsq
        rw [sq, Complex.mul_im, Complex.ofReal_im] at him2; linarith
      rcases mul_eq_zero.mp h0 with hre | him
      · have hsq_re := congrArg Complex.re hsq
        rw [sq, Complex.mul_re, hre, Complex.ofReal_re] at hsq_re; nlinarith [hab.1, sq_nonneg z.im]
      · exact him
    obtain ⟨x, hx⟩ : ∃ x : ℝ, s = Complex.I * (x : ℂ) :=
      ⟨z.re, (mul_div_cancel₀ s Complex.I_ne_zero).symm.trans
        (congrArg (Complex.I * ·) (Complex.ext rfl (by simp only [Complex.ofReal_im]; exact him)))⟩
    rw [hx]; simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  rcases γ with ⟨⟨r, i, j, k⟩, γ_inv, h1, h2⟩
  let xr := realEmb τ r; let xi := realEmb τ i; let xj := realEmb τ j; let xk := realEmb τ k
  have hM : (D.toGL2Complex τ ⟨⟨r, i, j, k⟩, γ_inv, h1, h2⟩).val =
      !![(xr : ℂ) + s * xi, -((sb : ℂ) ^ 2) * (xj + s * xk); (xj : ℂ) - s * xk, (xr : ℂ) - s * xi] := by
    have ha' : τ.embedding D.a ≠ 0 := (map_ne_zero_iff _ τ.embedding.injective).mpr D.ha
    have hb' : τ.embedding D.b ≠ 0 := (map_ne_zero_iff _ τ.embedding.injective).mpr D.hb
    change quatComplexSplit (τ.embedding D.a) (τ.embedding D.b) ha' hb' (quatMap τ.embedding ⟨r, i, j, k⟩) = _
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [s, quatComplexSplit, quatMap, embedding_eq_realEmb, xr, xi, xj, xk]
    rw [← embedding_eq_realEmb, neg_eq_iff_eq_neg.mp hsb2.symm]; ring
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(sb : ℂ)⁻¹, (1 : ℂ)]
  let U := Pinv * (D.toGL2Complex τ ⟨⟨r, i, j, k⟩, γ_inv, h1, h2⟩).val * ramConjMat D τ
  have hU : U = !![(xr : ℂ) + s * xi, -(sb : ℂ) * (xj + s * xk); (sb : ℂ) * (xj - s * xk), (xr : ℂ) - s * xi] := by
    change Pinv * (D.toGL2Complex τ ⟨⟨r, i, j, k⟩, γ_inv, h1, h2⟩).val * Matrix.diagonal ![(sb : ℂ), (1 : ℂ)] = _
    rw [hM]; ext p q; fin_cases p <;> fin_cases q <;> simp [Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hsb_c]
  have hUH : Uᴴ = !![(xr : ℂ) - s * xi, (sb : ℂ) * (xj + s * xk); -(sb : ℂ) * (xj - s * xk), (xr : ℂ) + s * xi] := by
    rw [hU]; ext p q; fin_cases p <;> fin_cases q <;>
      simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, Matrix.conjTranspose_apply,
        Complex.star_def, hs_conj, Complex.conj_ofReal] <;> ring
  have hnrd : (realEmb τ (D.nrd ⟨r, i, j, k⟩) : ℂ) =
      (xr : ℂ) ^ 2 - s ^ 2 * xi ^ 2 + (sb : ℂ) ^ 2 * (xj ^ 2 - s ^ 2 * xk ^ 2) := by
    have hnrd1 : (realEmb τ (D.nrd ⟨r, i, j, k⟩) : ℂ) = (xr : ℂ) ^ 2 - (realEmb τ D.a : ℂ) * xi ^ 2 -
        (realEmb τ D.b : ℂ) * xj ^ 2 + (realEmb τ D.a : ℂ) * (realEmb τ D.b : ℂ) * xk ^ 2 := by
      simp [QuatAlg.nrd, quatNrd, xr, xi, xj, xk]; ring
    rw [hnrd1, hs2, embedding_eq_realEmb, hsb2, embedding_eq_realEmb]; ring
  change Uᴴ * U = (realEmb τ (D.nrd ⟨r, i, j, k⟩) : ℂ) • 1
  rw [hUH, hU, hnrd]
  ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def ramSymUnitary (D : QuatAlg F) (τ : InfinitePlace F) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (fun i ↦ ((Real.sqrt (n.choose i.1) : ℂ)⁻¹)) * symMatrix n (Matrix.diagonal ![(Real.sqrt (-realEmb τ D.b) : ℂ)⁻¹, (1 : ℂ)])

def ramSymUnitaryInv (D : QuatAlg F) (τ : InfinitePlace F) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  symMatrix n (ramConjMat D τ) * Matrix.diagonal (fun i ↦ (Real.sqrt (n.choose i.1) : ℂ))

lemma ramSymUnitary_mul_inv (D : QuatAlg F) (τ : InfinitePlace F) (hns : ¬ D.IsSplitAtInfPlace τ) (n : ℕ) :
    ramSymUnitary D τ n * ramSymUnitaryInv D τ n = 1 := by
  have hc (i : Fin (n + 1)) : (Real.sqrt (n.choose i.1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).ne'
  rw [ramSymUnitary, ramSymUnitaryInv, Matrix.mul_assoc, ← Matrix.mul_assoc (symMatrix n _),
    ← symMatrix_mul, ramConjMat_inv_mul D τ hns, symMatrix_one, Matrix.one_mul]
  ext i j; by_cases h : i = j <;> simp [h, inv_mul_cancel₀ (hc _), Matrix.one_apply]

lemma ramSymUnitaryInv_mul (D : QuatAlg F) (τ : InfinitePlace F) (hns : ¬ D.IsSplitAtInfPlace τ) (n : ℕ) :
    ramSymUnitaryInv D τ n * ramSymUnitary D τ n = 1 := by
  have hc (i : Fin (n + 1)) : (Real.sqrt (n.choose i.1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).ne'
  have hdiag : Matrix.diagonal (fun i : Fin (n + 1) ↦ (Real.sqrt (n.choose i.1) : ℂ)) *
      Matrix.diagonal (fun i : Fin (n + 1) ↦ ((Real.sqrt (n.choose i.1) : ℂ)⁻¹)) = 1 := by
    ext i j; by_cases h : i = j <;> simp [h, mul_inv_cancel₀ (hc _), Matrix.one_apply]
  rw [ramSymUnitaryInv, ramSymUnitary, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
    hdiag, Matrix.one_mul, ← symMatrix_mul, ramConjMat_mul_inv D τ hns, symMatrix_one]

lemma ramSymUnitary_conj_eq (D : QuatAlg F) (τ : InfinitePlace F) (hns : ¬ D.IsSplitAtInfPlace τ)
    (n : ℕ) (γ : D.Carrierˣ) :
    let V := ramSymUnitary D τ n * symMatrix n (D.toGL2Complex τ γ).val * ramSymUnitaryInv D τ n
    Vᴴ * V = ((realEmb τ (D.nrd γ.val) : ℂ) ^ n) • 1 := by
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(Real.sqrt (-realEmb τ D.b) : ℂ)⁻¹, (1 : ℂ)]
  let U := Pinv * (D.toGL2Complex τ γ).val * ramConjMat D τ
  have hU := ramConjMat_unitary_similitude D τ hns γ
  let c : Fin (n + 1) → ℝ := fun i ↦ Real.sqrt (n.choose i.1)
  have hc_pos (i : Fin (n + 1)) : 0 < c i := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
  have hc_sq (i : Fin (n + 1)) : (c i : ℂ) ^ 2 = (n.choose i.1 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  have hV : ramSymUnitary D τ n * symMatrix n (D.toGL2Complex τ γ).val * ramSymUnitaryInv D τ n =
      Matrix.diagonal (fun i ↦ (c i : ℂ)⁻¹) * symMatrix n U * Matrix.diagonal (fun i ↦ (c i : ℂ)) := by
    change (Matrix.diagonal (fun i ↦ (c i : ℂ)⁻¹) * symMatrix n Pinv) * symMatrix n (D.toGL2Complex τ γ).val *
      (symMatrix n (ramConjMat D τ) * Matrix.diagonal (fun i ↦ (c i : ℂ))) = _
    simp only [U, symMatrix_mul, Matrix.mul_assoc]
  rw [hV]; ext j k
  have h_entry (p q : Fin (n + 1)) :
      (Matrix.diagonal (fun i ↦ (c i : ℂ)⁻¹) * symMatrix n U * Matrix.diagonal (fun i ↦ (c i : ℂ))) p q =
        (c p : ℂ)⁻¹ * symMatrix n U p q * (c q : ℂ) := by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h_entry, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hcol := symUnitary_col_sum hU j k
  have hstar (i : Fin (n + 1)) : star ((c i : ℂ)⁻¹ * symMatrix n U i j * (c j : ℂ)) =
      (c i : ℂ)⁻¹ * starRingEnd ℂ (symMatrix n U i j) * (c j : ℂ) := by
    simp only [RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
  simp_rw [hstar]
  calc ∑ i : Fin (n + 1), ((c i : ℂ)⁻¹ * starRingEnd ℂ (symMatrix n U i j) * (c j : ℂ)) *
        ((c i : ℂ)⁻¹ * symMatrix n U i k * (c k : ℂ))
      = (c j : ℂ) * (c k : ℂ) * ∑ i : Fin (n + 1),
          ((n.choose i.1 : ℂ)⁻¹) * starRingEnd ℂ (symMatrix n U i j) * symMatrix n U i k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hci : ((c i : ℂ)⁻¹) * (c i : ℂ)⁻¹ = (n.choose i.1 : ℂ)⁻¹ := by
            rw [← mul_inv, ← sq, hc_sq]
          rw [← hci]; ring
    _ = (c j : ℂ) * (c k : ℂ) * (((n.choose j.1 : ℂ)⁻¹) * (realEmb τ (D.nrd γ.val) : ℂ) ^ n *
          (if j = k then 1 else 0)) := by rw [hcol]
    _ = (realEmb τ (D.nrd γ.val) : ℂ) ^ n * (if j = k then 1 else 0) := by
          by_cases hjk : j = k
          · subst hjk
            simp only [ite_true, mul_one]
            rw [← sq, hc_sq, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)).ne')]
          · simp [hjk]

end RamifiedQuatUnitary

section IndefWeightNorm

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def tensorSymMat {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (A : ∀ i : ι, Matrix (Fin (n i + 1)) (Fin (n i + 1)) ℂ) :
    Matrix (∀ i : ι, Fin (n i + 1)) (∀ i : ι, Fin (n i + 1)) ℂ :=
  fun p q ↦ ∏ i : ι, A i (p i) (q i)

lemma tensorSymMat_one {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} :
    tensorSymMat (fun i : ι ↦ (1 : Matrix (Fin (n i + 1)) (Fin (n i + 1)) ℂ)) = 1 := by
  ext p q; by_cases h : p = q
  · subst h; simp [tensorSymMat]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma tensorSymMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (A B : ∀ i : ι, Matrix (Fin (n i + 1)) (Fin (n i + 1)) ℂ) :
    tensorSymMat (fun i ↦ A i * B i) = tensorSymMat A * tensorSymMat B := by
  ext p q
  simp only [tensorSymMat, Matrix.mul_apply, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]

lemma tensorSymMat_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (A : ∀ i : ι, Matrix (Fin (n i + 1)) (Fin (n i + 1)) ℂ) :
    (tensorSymMat A)ᴴ = tensorSymMat (fun i ↦ (A i)ᴴ) := by
  ext p q; simp [tensorSymMat]

lemma tensorSymMat_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (c : ι → ℂ) :
    tensorSymMat (fun i ↦ c i • (1 : Matrix (Fin (n i + 1)) (Fin (n i + 1)) ℂ)) =
      (∏ i : ι, c i) • 1 := by
  ext p q; by_cases h : p = q
  · subst h; simp [tensorSymMat]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

def indefWeightUnitaryMat (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F) :
    Matrix (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1))
      (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) ℂ :=
  tensorSymMat (fun τ ↦ ramSymUnitary D τ.1 (w.k τ.1 - 2))

def indefWeightUnitaryEquiv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (w : QuatWeight F) :
    IndefWeightSpace F τ₀ w ≃L[ℂ]
      EuclideanSpace ℂ (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) :=
  let Q := indefWeightUnitaryMat D τ₀ w
  let Qinv := tensorSymMat (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ ramSymUnitaryInv D τ.1 (w.k τ.1 - 2))
  have h1 : Q * Qinv = 1 := by
    dsimp only [Q, Qinv, indefWeightUnitaryMat]
    rw [← tensorSymMat_mul (n := fun τ : {τ // τ ≠ τ₀} ↦ w.k τ.1 - 2),
      show (fun τ : {τ // τ ≠ τ₀} ↦ ramSymUnitary D τ.1 (w.k τ.1 - 2) * ramSymUnitaryInv D τ.1 (w.k τ.1 - 2)) =
        fun _ ↦ 1 from funext fun τ ↦ ramSymUnitary_mul_inv D τ.1 (hindef.2 τ.1 τ.2) (w.k τ.1 - 2), tensorSymMat_one]
  have h2 : Qinv * Q = 1 := by
    dsimp only [Q, Qinv, indefWeightUnitaryMat]
    rw [← tensorSymMat_mul (n := fun τ : {τ // τ ≠ τ₀} ↦ w.k τ.1 - 2),
      show (fun τ : {τ // τ ≠ τ₀} ↦ ramSymUnitaryInv D τ.1 (w.k τ.1 - 2) * ramSymUnitary D τ.1 (w.k τ.1 - 2)) =
        fun _ ↦ 1 from funext fun τ ↦ ramSymUnitaryInv_mul D τ.1 (hindef.2 τ.1 τ.2) (w.k τ.1 - 2), tensorSymMat_one]
  LinearEquiv.toContinuousLinearEquiv
    { toFun v := WithLp.toLp 2 (Q *ᵥ v), invFun u := Qinv *ᵥ u.ofLp
      left_inv v := by simp only [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
      right_inv u := by apply WithLp.ofLp_injective; simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      map_add' u v := by apply WithLp.ofLp_injective; simp [Matrix.mulVec_add]
      map_smul' c v := by apply WithLp.ofLp_injective; simp [Matrix.mulVec_smul] }

/-- Hermitian inner-product transformation of `D.indefWeightRep τ₀ w γ` under `indefWeightUnitaryEquiv`. -/
theorem indefWeightUnitaryEquiv_inner_rep (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (w : QuatWeight F) (γ : D.Carrierˣ)
    (u v : IndefWeightSpace F τ₀ w) :
    ⟪indefWeightUnitaryEquiv D τ₀ hindef w (D.indefWeightRep τ₀ w γ u),
      indefWeightUnitaryEquiv D τ₀ hindef w (D.indefWeightRep τ₀ w γ v)⟫_ℂ =
      ((∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (realEmb τ.1 (D.nrd γ.val)) ^ (2 * w.detPow τ.1 + ((w.k τ.1 - 2 : ℕ) : ℤ)) : ℝ) : ℂ) *
        ⟪indefWeightUnitaryEquiv D τ₀ hindef w u, indefWeightUnitaryEquiv D τ₀ hindef w v⟫_ℂ := by
  let ι := {τ : InfinitePlace F // τ ≠ τ₀}
  let n (τ : ι) : ℕ := w.k τ.1 - 2
  let Q := indefWeightUnitaryMat D τ₀ w
  let Qinv := tensorSymMat (fun τ : ι ↦ ramSymUnitaryInv D τ.1 (n τ))
  let detScal : ℂ := ∏ τ : ι, ((D.toGL2Complex τ.1 γ).det.val) ^ w.detPow τ.1
  let symM : Matrix (∀ τ : ι, Fin (n τ + 1)) (∀ τ : ι, Fin (n τ + 1)) ℂ :=
    tensorSymMat (fun τ : ι ↦ symMatrix (n τ) (D.toGL2Complex τ.1 γ).val)
  have hrep (x : IndefWeightSpace F τ₀ w) : D.indefWeightRep τ₀ w γ x = detScal • (symM *ᵥ x) := by
    ext p
    change ∑ q, detScal * symM p q * x q = detScal * ∑ q, symM p q * x q
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; ring
  have hQinv : Qinv * Q = 1 := by
    dsimp only [Q, Qinv, indefWeightUnitaryMat]
    rw [← tensorSymMat_mul (n := n),
      show (fun τ : ι ↦ ramSymUnitaryInv D τ.1 (n τ) * ramSymUnitary D τ.1 (n τ)) = fun _ ↦ 1 from
        funext fun τ ↦ ramSymUnitaryInv_mul D τ.1 (hindef.2 τ.1 τ.2) (n τ),
      tensorSymMat_one]
  let V : Matrix (∀ τ : ι, Fin (n τ + 1)) (∀ τ : ι, Fin (n τ + 1)) ℂ := Q * symM * Qinv
  have hV_mul (x : IndefWeightSpace F τ₀ w) : Q *ᵥ (symM *ᵥ x) = V *ᵥ (Q *ᵥ x) := by
    simp only [V, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQinv, Matrix.mul_one]
  have hV_unit : Vᴴ * V = (∏ τ : ι, (realEmb τ.1 (D.nrd γ.val) : ℂ) ^ n τ) • 1 := by
    have hVeq : V = tensorSymMat (fun τ : ι ↦ ramSymUnitary D τ.1 (n τ) * symMatrix (n τ) (D.toGL2Complex τ.1 γ).val *
        ramSymUnitaryInv D τ.1 (n τ)) := by
      dsimp only [V, Q, Qinv, symM, indefWeightUnitaryMat]
      rw [← tensorSymMat_mul (n := n), ← tensorSymMat_mul (n := n)]
    rw [hVeq, tensorSymMat_conjTranspose, ← tensorSymMat_mul (n := n), ← tensorSymMat_scalar]
    exact congrArg tensorSymMat (funext fun τ ↦ ramSymUnitary_conj_eq D τ.1 (hindef.2 τ.1 τ.2) (n τ) γ)
  have h_inner_V (x y : EuclideanSpace ℂ (∀ τ : ι, Fin (n τ + 1))) :
      ⟪WithLp.toLp 2 (V *ᵥ x.ofLp), WithLp.toLp 2 (V *ᵥ y.ofLp)⟫_ℂ =
        (∏ τ : ι, (realEmb τ.1 (D.nrd γ.val) : ℂ) ^ n τ) * ⟪x, y⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
    have hsum : ∑ p, inner ℂ ((V *ᵥ x.ofLp) p) ((V *ᵥ y.ofLp) p) =
        ((star x.ofLp) ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ y.ofLp) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [RCLike.inner_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
        Matrix.conjTranspose_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.star_apply, RCLike.star_def]; ring)
    rw [hsum, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV_unit,
      Matrix.vecMul_smul, Matrix.vecMul_one, smul_dotProduct, smul_eq_mul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
  have h_eu (x : IndefWeightSpace F τ₀ w) :
      indefWeightUnitaryEquiv D τ₀ hindef w (D.indefWeightRep τ₀ w γ x) =
        detScal • WithLp.toLp 2 (V *ᵥ (indefWeightUnitaryEquiv D τ₀ hindef w x).ofLp) := by
    apply WithLp.ofLp_injective
    change Q *ᵥ (D.indefWeightRep τ₀ w γ x) = detScal • (V *ᵥ (Q *ᵥ x))
    rw [hrep x, Matrix.mulVec_smul, hV_mul]
  rw [h_eu u, h_eu v, inner_smul_left, inner_smul_right, h_inner_V]
  have hdet_real : detScal = ((∏ τ : ι, (realEmb τ.1 (D.nrd γ.val)) ^ w.detPow τ.1 : ℝ) : ℂ) := by
    simp only [detScal, toGL2Complex_det_eq_realEmb_nrd, Complex.ofReal_prod, Complex.ofReal_zpow]
  rw [hdet_real, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc]
  congr 1
  push_cast
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hpos : (realEmb τ.1 (D.nrd γ.val) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (realEmb_nrd_pos_of_not_split (hindef.2 τ.1 τ.2) (Units.ne_zero _)).ne'
  rw [← zpow_natCast _ (n τ), ← zpow_add₀ hpos, ← zpow_add₀ hpos]
  congr 1; ring

lemma norm_sq_indefWeightUnitaryEquiv_rep (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hindef : D.IsIndefiniteCurveQuat τ₀) (w : QuatWeight F) (γ : D.Carrierˣ)
    (v : IndefWeightSpace F τ₀ w) :
    ‖indefWeightUnitaryEquiv D τ₀ hindef w (D.indefWeightRep τ₀ w γ v)‖ ^ 2 =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        (realEmb τ.1 (D.nrd γ.val)) ^ (2 * w.detPow τ.1 + ((w.k τ.1 - 2 : ℕ) : ℤ))) *
        ‖indefWeightUnitaryEquiv D τ₀ hindef w v‖ ^ 2 := by
  simpa [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re, ← Complex.ofReal_zpow, ← Complex.ofReal_prod] using
    congrArg Complex.re (indefWeightUnitaryEquiv_inner_rep D τ₀ hindef w γ v v)

lemma indefWeightRep_centralUnit (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F)
    (z : Fˣ) (v : IndefWeightSpace F τ₀ w) :
    D.indefWeightRep τ₀ w (Units.map (algebraMap F D.Carrier).toMonoidHom z) v =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        ((realEmb τ.1 z.val : ℂ) ^ (2 * w.detPow τ.1 + ((w.k τ.1 - 2 : ℕ) : ℤ)))) • v := by
  let ι := {τ : InfinitePlace F // τ ≠ τ₀}
  let γ := Units.map (algebraMap F D.Carrier).toMonoidHom z
  have hM (τ : ι) : (D.toGL2Complex τ.1 γ).val = (realEmb τ.1 z.val : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have ha : τ.1.embedding D.a ≠ 0 := (map_ne_zero_iff _ τ.1.embedding.injective).mpr D.ha
    have hb : τ.1.embedding D.b ≠ 0 := (map_ne_zero_iff _ τ.1.embedding.injective).mpr D.hb
    change quatComplexSplit _ _ ha hb (quatMap τ.1.embedding (algebraMap F D.Carrier z.val)) = _
    rw [show quatMap τ.1.embedding (algebraMap F D.Carrier z.val) =
        algebraMap ℂ (D.atComplex τ.1) (τ.1.embedding z.val) by ext <;> simp [quatMap],
      AlgEquiv.commutes, embedding_eq_realEmb τ.1]
    ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.algebraMap_eq_diagonal]
  have hdet (τ : ι) : (D.toGL2Complex τ.1 γ).det.val = (realEmb τ.1 z.val : ℂ) ^ 2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hM τ, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  ext idx
  change ∑ idx', ((∏ τ : ι, (D.toGL2Complex τ.1 γ).det.val ^ w.detPow τ.1) *
    ∏ τ : ι, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx' τ)) * v idx' = _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hsym (idx' : _) : (∏ τ : ι, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ).val (idx τ) (idx' τ)) =
      if idx = idx' then ∏ τ : ι, (realEmb τ.1 z.val : ℂ) ^ (w.k τ.1 - 2) else 0 := by
    simp_rw [hM, symMatrix_scalar, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : idx = idx'
    · subst h; simp
    · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp h
      rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim]
      exact Finset.prod_eq_zero (Finset.mem_univ τ)
        (by rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hτ, mul_zero])
  simp only [hsym, hdet, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have hz : (realEmb τ.1 z.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb τ.1)).mpr z.ne_zero)
  rw [← zpow_natCast _ (w.k τ.1 - 2), ← zpow_natCast _ 2, ← _root_.zpow_mul, ← zpow_add₀ hz]; norm_cast

end IndefWeightNorm

end Lib.HilbertGalois.Carayol
