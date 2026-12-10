module

public import Lib.HilbertModularForms.Silliman.Theta.E8AdelicSplitting
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.Data
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.DeltaP
import Mathlib.Tactic.TypeStar

/-!
# `E_8 ⊗ Δ`: from `DeltaData p r` to `ThetaLatticeData (4 r) p F`

For `D : DeltaData p r`, the lattice `Λ = E_8 ⊗ Δ` (Gram `G_E8 ⊗ D.G`, reindexed to
`Fin (4r + 4r)` by `kidx`) is even, unimodular and positive definite. With the `E_8` local
splitting `U = localU v` and `DK X = P ⊗ 1 + Q ⊗ X` (`P`, `Q` the projections onto the first and
last four `E_8` coordinates), `U' = (U ⊗ 1) · DK (D.G⁻¹)` splits `Λ ⊗ 𝒪_v` hyperbolically, and
`U'⁻¹ (1 ⊗ σ) U' = P ⊗ σ + Q ⊗ (G σ G⁻¹)` is block-diagonal.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Matrix Kronecker

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (G_E8 A_E8 H4_mat localU localU_gram
  G_E8_isSymm G_E8_even_diag A_E8_transpose_mul A_E8_det)

namespace Kron

/-- `Fin 8 × Fin r ≃ Fin (4r + 4r)`: `(castAdd a, i) ↦ castAdd (a, i)`, `(natAdd a, i) ↦ natAdd (a, i)`. -/
def kidx (r : ℕ) : Fin 8 × Fin r ≃ Fin (4 * r + 4 * r) :=
  ((Equiv.prodCongr (finSumFinEquiv (m := 4) (n := 4)).symm (Equiv.refl (Fin r))).trans
    (Equiv.sumProdDistrib _ _ _)).trans
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)

@[simp] theorem kidx_castAdd (r : ℕ) (a : Fin 4) (i : Fin r) :
    kidx r (Fin.castAdd 4 a, i) = Fin.castAdd (4 * r) (finProdFinEquiv (a, i)) := by
  simp only [kidx, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumProdDistrib_apply_left, Equiv.sumCongr_apply,
    Sum.map_inl, finSumFinEquiv_apply_left]

@[simp] theorem kidx_natAdd (r : ℕ) (a : Fin 4) (i : Fin r) :
    kidx r (Fin.natAdd 4 a, i) = Fin.natAdd (4 * r) (finProdFinEquiv (a, i)) := by
  simp only [kidx, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumProdDistrib_apply_right, Equiv.sumCongr_apply,
    Sum.map_inr, finSumFinEquiv_apply_right]

theorem fin8_cases (a : Fin 8) : (∃ a' : Fin 4, a = Fin.castAdd 4 a') ∨
    ∃ a' : Fin 4, a = Fin.natAdd 4 a' :=
  Fin.addCases (motive := fun a : Fin (4 + 4) ↦ (∃ a' : Fin 4, a = Fin.castAdd 4 a') ∨
    ∃ a' : Fin 4, a = Fin.natAdd 4 a') (fun a' ↦ Or.inl ⟨a', rfl⟩) (fun a' ↦ Or.inr ⟨a', rfl⟩) a

variable {r : ℕ} {R : Type*} [CommRing R]

/-- Reindexing `Fin 8 × Fin r → Fin (4r + 4r)` as an algebra map. -/
abbrev rx (R : Type*) [CommRing R] (r : ℕ) :
    Matrix (Fin 8 × Fin r) (Fin 8 × Fin r) R ≃ₐ[R] Matrix (Fin (4 * r + 4 * r)) (Fin (4 * r + 4 * r)) R :=
  Matrix.reindexAlgEquiv R R (kidx r)

theorem rx_apply_kidx (M : Matrix (Fin 8 × Fin r) (Fin 8 × Fin r) R) (x y : Fin 8 × Fin r) :
    rx R r M (kidx r x) (kidx r y) = M x y := by
  simp [rx, Matrix.coe_reindexAlgEquiv]

theorem rx_transpose (M : Matrix (Fin 8 × Fin r) (Fin 8 × Fin r) R) :
    (rx R r M)ᵀ = rx R r Mᵀ := by
  simp [rx, Matrix.coe_reindexAlgEquiv]

theorem rx_map {S : Type*} [CommRing S] (f : R →+* S) (M : Matrix (Fin 8 × Fin r) (Fin 8 × Fin r) R) :
    (rx R r M).map f = rx S r (M.map f) := rfl

theorem kron_map {S : Type*} [CommRing S] (f : R →+* S) {m n : Type*}
    (A : Matrix m m R) (B : Matrix n n R) : (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext; simp

/-- Projection onto the first four `E_8` coordinates. -/
def P8 (R : Type*) [CommRing R] : Matrix (Fin 8) (Fin 8) R :=
  Matrix.diagonal fun a ↦ if a.1 < 4 then 1 else 0

/-- Projection onto the last four `E_8` coordinates. -/
def Q8 (R : Type*) [CommRing R] : Matrix (Fin 8) (Fin 8) R :=
  Matrix.diagonal fun a ↦ if a.1 < 4 then 0 else 1

theorem P8_mul_P8 : P8 R * P8 R = P8 R := by
  simp only [P8, Matrix.diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem Q8_mul_Q8 : Q8 R * Q8 R = Q8 R := by
  simp only [Q8, Matrix.diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem P8_mul_Q8 : P8 R * Q8 R = 0 := by
  simp only [P8, Q8, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext a
  split_ifs <;> simp
theorem Q8_mul_P8 : Q8 R * P8 R = 0 := by
  simp only [P8, Q8, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]; congr 1; funext a
  split_ifs <;> simp
theorem P8_add_Q8 : P8 R + Q8 R = 1 := by
  simp only [P8, Q8, Matrix.diagonal_add, ← Matrix.diagonal_one]; congr 1; funext a
  split_ifs <;> simp

theorem P8_H_P8 : P8 R * H4_mat R * P8 R = 0 := by
  ext i j
  simp only [P8, Matrix.mul_diagonal, Matrix.diagonal_mul, H4_mat, Matrix.of_apply,
    Matrix.zero_apply]
  have := i.isLt; have := j.isLt
  split_ifs <;> first | ring1 | (exfalso; omega)

theorem Q8_H_Q8 : Q8 R * H4_mat R * Q8 R = 0 := by
  ext i j
  simp only [Q8, Matrix.mul_diagonal, Matrix.diagonal_mul, H4_mat, Matrix.of_apply,
    Matrix.zero_apply]
  have := i.isLt; have := j.isLt
  split_ifs <;> first | ring1 | (exfalso; omega)

theorem PHQ_add_QHP : P8 R * H4_mat R * Q8 R + Q8 R * H4_mat R * P8 R = H4_mat R := by
  ext i j
  simp only [P8, Q8, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, H4_mat,
    Matrix.of_apply]
  have := i.isLt; have := j.isLt
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- Block matrix `P ⊗ 1 + Q ⊗ X`. -/
def DK (X : Matrix (Fin r) (Fin r) R) : Matrix (Fin 8 × Fin r) (Fin 8 × Fin r) R :=
  P8 R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R) + Q8 R ⊗ₖ X

theorem DK_mul (X Y : Matrix (Fin r) (Fin r) R) : DK X * DK Y = DK (X * Y) := by
  simp only [DK, add_mul, mul_add, ← Matrix.mul_kronecker_mul, P8_mul_P8, P8_mul_Q8, Q8_mul_P8,
    Q8_mul_Q8, Matrix.zero_kronecker, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

theorem DK_one : DK (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  rw [DK, ← Matrix.add_kronecker, P8_add_Q8, Matrix.one_kronecker_one]

theorem DK_conj (X Y Z : Matrix (Fin r) (Fin r) R) :
    DK X * ((1 : Matrix (Fin 8) (Fin 8) R) ⊗ₖ Y) * DK Z = P8 R ⊗ₖ Y + Q8 R ⊗ₖ (X * Y * Z) := by
  simp only [DK, add_mul, mul_add, ← Matrix.mul_kronecker_mul, P8_mul_P8, P8_mul_Q8, Q8_mul_P8,
    Q8_mul_Q8, Matrix.zero_kronecker, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

theorem DK_transpose (X : Matrix (Fin r) (Fin r) R) : (DK X)ᵀ = DK Xᵀ := by
  simp only [DK, Matrix.transpose_add, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    P8, Q8, Matrix.diagonal_transpose]

theorem DK_gram (X Gr : Matrix (Fin r) (Fin r) R) (hX : Xᵀ = X) (hGX : Gr * X = 1)
    (hXG : X * Gr = 1) : (DK X)ᵀ * (H4_mat R ⊗ₖ Gr) * DK X = H4_mat R ⊗ₖ 1 := by
  rw [DK_transpose, hX]
  simp only [DK, add_mul, mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    hGX, hXG, P8_H_P8, Q8_H_Q8, Matrix.zero_kronecker, add_zero, zero_add]
  rw [← Matrix.add_kronecker, add_comm (Q8 R * H4_mat R * P8 R), PHQ_add_QHP]

theorem rx_H (R : Type*) [CommRing R] :
    rx R r (H4_mat R ⊗ₖ (1 : Matrix (Fin r) (Fin r) R)) = H_mat (4 * r) R := by
  ext u w
  obtain ⟨⟨a, i⟩, rfl⟩ := (kidx r).surjective u
  obtain ⟨⟨b, j⟩, rfl⟩ := (kidx r).surjective w
  rw [rx_apply_kidx, Matrix.kroneckerMap_apply, show H4_mat R = H_mat 4 R from rfl]
  rcases fin8_cases a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases fin8_cases b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    simp only [kidx_castAdd, kidx_natAdd, H_mat_cc, H_mat_nn, H_mat_cn, H_mat_nc, zero_mul,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_and, ite_mul, one_mul]

theorem one_kron_pow (Y : Matrix (Fin r) (Fin r) R) (n : ℕ) :
    ((1 : Matrix (Fin 8) (Fin 8) R) ⊗ₖ Y) ^ n = (1 : Matrix (Fin 8) (Fin 8) R) ⊗ₖ (Y ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.one_mul, pow_succ]

theorem fpf_one_kron (Y : Matrix (Fin r) (Fin r) ℚ) (hY : ∀ x, Y.mulVec x = x → x = 0)
    (z : Fin 8 × Fin r → ℚ) (hz : ((1 : Matrix (Fin 8) (Fin 8) ℚ) ⊗ₖ Y).mulVec z = z) : z = 0 := by
  funext ⟨a, i⟩
  have ha : Y.mulVec (fun j ↦ z (a, j)) = fun j ↦ z (a, j) := by
    funext j
    have := congrFun hz (a, j)
    rw [← this]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  exact congrFun (hY _ ha) i

theorem rx_block (Y Z : Matrix (Fin r) (Fin r) R) (i j : Fin (4 * r)) :
    rx R r (P8 R ⊗ₖ Y + Q8 R ⊗ₖ Z) (Fin.castAdd (4 * r) i) (Fin.natAdd (4 * r) j) = 0 ∧
      rx R r (P8 R ⊗ₖ Y + Q8 R ⊗ₖ Z) (Fin.natAdd (4 * r) i) (Fin.castAdd (4 * r) j) = 0 := by
  obtain ⟨⟨a, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [← kidx_castAdd, ← kidx_natAdd, rx_apply_kidx]
  have ha := a.isLt; have hb := b.isLt
  have h1 : (Fin.castAdd 4 a : Fin 8) ≠ Fin.natAdd 4 b := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
  have h2 : (Fin.natAdd 4 a : Fin 8) ≠ Fin.castAdd 4 b := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
  refine ⟨?_, ?_⟩
  · simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, P8, Q8,
      Matrix.diagonal_apply_ne _ h1, zero_mul, add_zero]
  · simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, P8, Q8,
      Matrix.diagonal_apply_ne _ h2, zero_mul, add_zero]

/-! ### Assembly of `ThetaLatticeData (4 r) p F` -/

variable {p : ℕ} (D : DeltaData p r)

theorem adj_mul_G : D.G.adjugate * D.G = 1 := by rw [Matrix.adjugate_mul, D.hG_det, one_smul]
theorem G_mul_adj : D.G * D.G.adjugate = 1 := by rw [Matrix.mul_adjugate, D.hG_det, one_smul]

variable {F : Type} [Field F] [NumberField F]

/-- `U' = (U ⊗ 1) · DK (G⁻¹)` in Kronecker coordinates. -/
def UK (v : HeightOneSpectrum (𝓞 F)) :
    Matrix (Fin 8 × Fin r) (Fin 8 × Fin r) (v.adicCompletionIntegers F) :=
  ((localU v : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F)) ⊗ₖ 1) *
    DK (D.G.adjugate.map (Int.castRingHom _))

/-- `U'⁻¹ = DK G · (U⁻¹ ⊗ 1)`. -/
def UKinv (v : HeightOneSpectrum (𝓞 F)) :
    Matrix (Fin 8 × Fin r) (Fin 8 × Fin r) (v.adicCompletionIntegers F) :=
  DK (D.G.map (Int.castRingHom _)) * (((localU v)⁻¹ : GL (Fin 8) _).val ⊗ₖ 1)

theorem UK_mul_UKinv (v : HeightOneSpectrum (𝓞 F)) : UK D v * UKinv D v = 1 := by
  simp only [UK, UKinv, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (DK _), DK_mul, ← Matrix.map_mul, adj_mul_G,
    Matrix.map_one _ (map_zero _) (map_one _), DK_one, Matrix.one_mul,
    ← Matrix.mul_kronecker_mul, Units.mul_inv, Matrix.one_mul, Matrix.one_kronecker_one]

theorem UKinv_mul_UK (v : HeightOneSpectrum (𝓞 F)) : UKinv D v * UK D v = 1 := by
  simp only [UK, UKinv, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (_ ⊗ₖ 1), ← Matrix.mul_kronecker_mul, Units.inv_mul, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.one_mul, DK_mul, ← Matrix.map_mul, G_mul_adj,
    Matrix.map_one _ (map_zero _) (map_one _), DK_one]

theorem UK_gram (v : HeightOneSpectrum (𝓞 F)) :
    (UK D v)ᵀ * (G_E8 ⊗ₖ D.G).map (Int.castRingHom _) * UK D v =
      H4_mat (v.adicCompletionIntegers F) ⊗ₖ 1 := by
  have hX : (D.G.adjugate.map (Int.castRingHom (v.adicCompletionIntegers F)))ᵀ =
      D.G.adjugate.map (Int.castRingHom (v.adicCompletionIntegers F)) := by
    rw [← Matrix.transpose_map, Matrix.adjugate_transpose, D.hG_symm.eq]
  set U := (localU v : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F))
  set X := D.G.adjugate.map (Int.castRingHom (v.adicCompletionIntegers F))
  set GR := D.G.map (Int.castRingHom (v.adicCompletionIntegers F))
  have hmid : (U ⊗ₖ (1 : Matrix (Fin r) (Fin r) _))ᵀ * (G_E8 ⊗ₖ D.G).map (Int.castRingHom _) *
      (U ⊗ₖ 1) = H4_mat _ ⊗ₖ GR := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, kron_map,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, localU_gram, Matrix.one_mul,
      Matrix.mul_one]
  calc (UK D v)ᵀ * (G_E8 ⊗ₖ D.G).map (Int.castRingHom _) * UK D v
      = (DK X)ᵀ * ((U ⊗ₖ 1)ᵀ * (G_E8 ⊗ₖ D.G).map (Int.castRingHom _) * (U ⊗ₖ 1)) * DK X := by
        simp only [UK, Matrix.transpose_mul, Matrix.mul_assoc]; rfl
    _ = H4_mat _ ⊗ₖ 1 := by
        rw [hmid, DK_gram X GR hX (by rw [← Matrix.map_mul, G_mul_adj,
          Matrix.map_one _ (map_zero _) (map_one _)]) (by rw [← Matrix.map_mul, adj_mul_G,
          Matrix.map_one _ (map_zero _) (map_one _)])]

theorem UK_conj (v : HeightOneSpectrum (𝓞 F)) :
    UKinv D v * ((1 : Matrix (Fin 8) (Fin 8) ℤ) ⊗ₖ D.σ).map (Int.castRingHom _) * UK D v =
      P8 _ ⊗ₖ D.σ.map (Int.castRingHom _) + Q8 _ ⊗ₖ (D.G.map (Int.castRingHom _) *
        D.σ.map (Int.castRingHom _) * D.G.adjugate.map (Int.castRingHom _)) := by
  rw [kron_map, Matrix.map_one _ (map_zero _) (map_one _), ← DK_conj]
  set U := localU v
  set S := (1 : Matrix (Fin 8) (Fin 8) (v.adicCompletionIntegers F)) ⊗ₖ
    D.σ.map (Int.castRingHom (v.adicCompletionIntegers F))
  have hm : ((U⁻¹ : GL (Fin 8) _).val ⊗ₖ (1 : Matrix (Fin r) (Fin r) _)) * S *
      ((U : Matrix (Fin 8) (Fin 8) _) ⊗ₖ 1) = S := by
    simp only [S, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Units.inv_mul]
  calc UKinv D v * S * UK D v
      = DK (D.G.map (Int.castRingHom _)) * (((U⁻¹ : GL (Fin 8) _).val ⊗ₖ 1) * S *
          ((U : Matrix (Fin 8) (Fin 8) _) ⊗ₖ 1)) * DK (D.G.adjugate.map (Int.castRingHom _)) := by
        simp only [UK, UKinv, Matrix.mul_assoc]; rfl
    _ = _ := by rw [hm]

/-- The local splitting `U'_v ∈ GL_{4r+4r}(𝒪_v)`. -/
def Uloc (v : HeightOneSpectrum (𝓞 F)) : GL (Fin (4 * r + 4 * r)) (v.adicCompletionIntegers F) :=
  ⟨rx _ r (UK D v), rx _ r (UKinv D v), by rw [← map_mul, UK_mul_UKinv, map_one],
    by rw [← map_mul, UKinv_mul_UK, map_one]⟩

theorem A_det_sq : D.A.det * D.A.det = 1 := by
  have h := congrArg Matrix.det D.hA_gram
  rw [Matrix.det_mul, Matrix.det_transpose,
    show (D.G.map (Int.castRingHom ℝ)).det = ((D.G.det : ℤ) : ℝ) from
      ((Int.castRingHom ℝ).map_det _).symm, D.hG_det, Int.cast_one] at h
  exact h

end Kron

open Kron in
/-- **`E_8 ⊗ Δ` lattice data** of rank `8 r` from `D : DeltaData p r`. -/
def DeltaData.thetaData {p r : ℕ} (D : DeltaData p r) (F : Type) [Field F] [NumberField F] :
    ThetaLatticeData (4 * r) p F where
  hm_pos := by have := D.hr; omega
  hm_even := ⟨2 * r, by ring⟩
  G := rx ℤ r (G_E8 ⊗ₖ D.G)
  hG_even i := by
    obtain ⟨⟨a, k⟩, rfl⟩ := (kidx r).surjective i
    rw [rx_apply_kidx, Matrix.kroneckerMap_apply]
    exact (G_E8_even_diag a).mul_right _
  A := rx ℝ r (A_E8 ⊗ₖ D.A)
  hA_gram := by
    rw [rx_transpose, ← map_mul, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
      A_E8_transpose_mul, D.hA_gram, rx_map, kron_map]
  hA_det := by
    rw [rx, Matrix.coe_reindexAlgEquiv, Matrix.det_reindex_self, Matrix.det_kronecker, A_E8_det,
      one_pow, one_mul, Fintype.card_fin,
      show D.A.det ^ 8 = (D.A.det * D.A.det) ^ 4 by ring, A_det_sq, one_pow]
  U_local v := Uloc D v
  hU_gram v := by
    change (rx _ r (UK D v))ᵀ * (rx ℤ r (G_E8 ⊗ₖ D.G)).map _ * rx _ r (UK D v) = _
    rw [rx_transpose, rx_map, ← map_mul, ← map_mul, UK_gram, rx_H]
  σ := rx ℤ r (1 ⊗ₖ D.σ)
  hσ_gram := by
    rw [rx_transpose, ← map_mul, ← map_mul, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      D.hσ_gram]
  hσ_pow := by rw [← map_pow, one_kron_pow, D.hσ_pow, Matrix.one_kronecker_one, map_one]
  hσ_fpf x hx := by
    rw [rx_map, kron_map, Matrix.map_one _ (map_zero _) (map_one _), rx,
      Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv] at hx
    have hx' : ((1 : Matrix (Fin 8) (Fin 8) ℚ) ⊗ₖ D.σ.map (Int.castRingHom ℚ)).mulVec
        (x ∘ kidx r) = x ∘ kidx r := by
      funext y
      have := congrFun hx (kidx r y)
      simpa using this
    have h0 := fpf_one_kron _ D.hσ_fpf _ hx'
    funext u
    obtain ⟨y, rfl⟩ := (kidx r).surjective u
    exact congrFun h0 y
  hσ_block v i j := by
    change (rx _ r (UKinv D v) * (rx ℤ r (1 ⊗ₖ D.σ)).map (Int.castRingHom _) *
        rx _ r (UK D v) : Matrix (Fin (4 * r + 4 * r)) (Fin (4 * r + 4 * r)) _)
          (Fin.castAdd _ i) (Fin.natAdd _ j) = 0 ∧
      (rx _ r (UKinv D v) * (rx ℤ r (1 ⊗ₖ D.σ)).map (Int.castRingHom _) *
        rx _ r (UK D v) : Matrix (Fin (4 * r + 4 * r)) (Fin (4 * r + 4 * r)) _)
          (Fin.natAdd _ i) (Fin.castAdd _ j) = 0
    rw [rx_map, ← map_mul, ← map_mul, UK_conj]
    exact rx_block _ _ i j

end Lib.HilbertModularForms.Silliman.ThetaGeneric
