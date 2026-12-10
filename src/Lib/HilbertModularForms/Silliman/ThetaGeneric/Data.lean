module

public import Lib.HilbertModularForms.Silliman.Theta.UnimodularLattice
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.MvPolynomial.Basic
import Lib.HilbertModularForms.Silliman.Theta.E8AdelicSplitting
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Dimension-Generic Lattice Data for the Theta Construction

Generic `n = m + m` quadratic-lattice data for even unimodular lattices:

* `H_mat m R`: the hyperbolic Gram matrix `[[0, I_m], [I_m, 0]]`;
* `Q_mat G`, `B_mat G`: the integral quadratic / bilinear forms of an even integral Gram matrix
  `G`, defined over every commutative ring without dividing by `2`;
* `Q_mat_mulVec`: `Q_G(Mx) = Q_{MᵀGM}(x)` over every commutative ring (characteristic `2`
  included), proved through the universal ring `MvPolynomial ι ℤ`;
* `ThetaLatticeData m p F`: an even unimodular positive-definite lattice of rank `m + m`, a real
  Gram factor, local hyperbolic splittings at every finite place of `F`, and an isometry `σ` of
  order dividing `p`, fixed-point free and block-diagonal in every local splitting;
* derived facts (`G` symmetric, `det G = 1`, positivity, `σ` an isometry over any ring, `σ`
  fixed-point free over every ring where `det (σ - 1)` is a unit) and the adelic splitting
  matrix `U_adelic`, `U_adelic_GL_A`, `U_res`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  NumberField
open scoped Matrix nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (piToIntegralAdeles
  piToIntegralAdeles_apply_val resMap)

/-! ### The hyperbolic matrix -/

/-- Gram matrix of the split hyperbolic lattice `H^m`: `[[0, I_m], [I_m, 0]]`. -/
def H_mat (m : ℕ) (R : Type*) [CommRing R] : Matrix (Fin (m + m)) (Fin (m + m)) R :=
  Matrix.of fun i j ↦ if (i.1 + m = j.1) ∨ (j.1 + m = i.1) then 1 else 0

section HMat

variable {m : ℕ} {R : Type*} [CommRing R]

@[simp] theorem H_mat_cc (i j : Fin m) : H_mat m R (Fin.castAdd m i) (Fin.castAdd m j) = 0 := by
  have := i.isLt; have := j.isLt
  simp only [H_mat, Matrix.of_apply, Fin.val_castAdd]; split_ifs <;> first | rfl | omega

@[simp] theorem H_mat_nn (i j : Fin m) : H_mat m R (Fin.natAdd m i) (Fin.natAdd m j) = 0 := by
  have := i.isLt; have := j.isLt
  simp only [H_mat, Matrix.of_apply, Fin.val_natAdd]; split_ifs <;> first | rfl | omega

@[simp] theorem H_mat_cn (i j : Fin m) :
    H_mat m R (Fin.castAdd m i) (Fin.natAdd m j) = if i = j then 1 else 0 := by
  have := i.isLt; have := j.isLt
  simp only [H_mat, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

@[simp] theorem H_mat_nc (i j : Fin m) :
    H_mat m R (Fin.natAdd m i) (Fin.castAdd m j) = if i = j then 1 else 0 := by
  have := i.isLt; have := j.isLt
  simp only [H_mat, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem dotProduct_H_mat_mulVec (x : Fin (m + m) → R) :
    x ⬝ᵥ (H_mat m R).mulVec x = 2 * ∑ j : Fin m, x (Fin.castAdd m j) * x (Fin.natAdd m j) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_add, H_mat_cc, H_mat_nn, H_mat_cn,
    H_mat_nc, zero_mul, zero_add, add_zero, ite_mul, one_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  ring

theorem mulVec_castAdd_of_block (τ : Matrix (Fin (m + m)) (Fin (m + m)) R)
    (hτ : ∀ i j : Fin m, τ (Fin.castAdd m i) (Fin.natAdd m j) = 0) (y : Fin (m + m) → R)
    (i : Fin m) :
    τ.mulVec y (Fin.castAdd m i) = ∑ j, τ (Fin.castAdd m i) (Fin.castAdd m j) * y (Fin.castAdd m j) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, hτ, zero_mul, Finset.sum_const_zero,
    add_zero]

theorem mulVec_natAdd_of_block (τ : Matrix (Fin (m + m)) (Fin (m + m)) R)
    (hτ : ∀ i j : Fin m, τ (Fin.natAdd m i) (Fin.castAdd m j) = 0) (y : Fin (m + m) → R)
    (i : Fin m) :
    τ.mulVec y (Fin.natAdd m i) = ∑ j, τ (Fin.natAdd m i) (Fin.natAdd m j) * y (Fin.natAdd m j) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, hτ, zero_mul, Finset.sum_const_zero,
    zero_add]

end HMat

/-! ### Generic integral quadratic and bilinear forms -/

section Forms

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Integral quadratic form `Q_G(x) = ∑ᵢ (Gᵢᵢ/2) xᵢ² + ∑_{i<j} Gᵢⱼ xᵢ xⱼ` (no division in `R`). -/
def Q_mat (G : Matrix ι ι ℤ) {R : Type*} [CommRing R] (x : ι → R) : R :=
  ∑ i, ((G i i / 2 : ℤ) : R) * x i ^ 2 + ∑ i, ∑ j, if i < j then (G i j : R) * x i * x j else 0

/-- Bilinear form `B_G(x, y) = xᵀ G y`. -/
def B_mat (G : Matrix ι ι ℤ) {R : Type*} [CommRing R] (x y : ι → R) : R :=
  ∑ i, ∑ j, (G i j : R) * x i * y j

variable (G : Matrix ι ι ℤ) {R : Type*} [CommRing R]

/-- Splitting a double sum into diagonal and strictly-upper parts. -/
theorem sum_sum_eq_diag_add_upper {M : Type*} [AddCommMonoid M] (f : ι → ι → M) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have h : ∀ i j, f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  simp_rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun i j ↦ if j < i then f i j else 0), add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

omit [LinearOrder ι] in
theorem B_mat_eq_dot (x y : ι → R) : B_mat G x y = x ⬝ᵥ (G.map (Int.castRingHom R)).mulVec y := by
  simp only [B_mat, dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [LinearOrder ι] in
theorem B_mat_add_left (x₁ x₂ y : ι → R) : B_mat G (x₁ + x₂) y = B_mat G x₁ y + B_mat G x₂ y := by
  simp only [B_mat, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

omit [LinearOrder ι] in
theorem B_mat_add_right (x y₁ y₂ : ι → R) : B_mat G x (y₁ + y₂) = B_mat G x y₁ + B_mat G x y₂ := by
  simp only [B_mat, Pi.add_apply, mul_add, Finset.sum_add_distrib]

omit [LinearOrder ι] in
theorem B_mat_smul_left (c : R) (x y : ι → R) : B_mat G (c • x) y = c * B_mat G x y := by
  simp only [B_mat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [LinearOrder ι] in
theorem B_mat_smul_right (c : R) (x y : ι → R) : B_mat G x (c • y) = c * B_mat G x y := by
  simp only [B_mat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

omit [LinearOrder ι] in
theorem B_mat_symm (hG : G.IsSymm) (x y : ι → R) : B_mat G x y = B_mat G y x := by
  dsimp [B_mat]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show G j i = G i j from hG.apply i j]; ring

theorem Q_mat_smul (c : R) (x : ι → R) : Q_mat G (c • x) = c ^ 2 * Q_mat G x := by
  simp only [Q_mat, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_ite, mul_zero]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring

/-- `Q_G` commutes with ring homomorphisms. -/
theorem map_Q_mat {S : Type*} [CommRing S] (f : R →+* S) (x : ι → R) :
    f (Q_mat G x) = Q_mat G (fun i ↦ f (x i)) := by
  simp [Q_mat, map_add, map_sum, map_mul, map_pow, apply_ite f]

theorem Q_mat_add (hG : G.IsSymm) (hev : ∀ i, Even (G i i)) (x y : ι → R) :
    Q_mat G (x + y) = Q_mat G x + Q_mat G y + B_mat G x y := by
  rw [B_mat, sum_sum_eq_diag_add_upper]
  simp only [Q_mat, Pi.add_apply]
  have hd : ∀ i, ((G i i / 2 : ℤ) : R) * 2 = (G i i : R) := fun i ↦ by
    have h2 : G i i / 2 * 2 = G i i := Int.ediv_mul_cancel (even_iff_two_dvd.mp (hev i))
    calc ((G i i / 2 : ℤ) : R) * 2 = ((G i i / 2 * 2 : ℤ) : R) := by push_cast; ring
      _ = (G i i : R) := by rw [h2]
  have key : ∀ i j, (if i < j then (G i j : R) * (x i + y i) * (x j + y j) else 0) =
      (if i < j then (G i j : R) * x i * x j else 0) + (if i < j then (G i j : R) * y i * y j
        else 0) + (if i < j then (G i j : R) * x i * y j + (G j i : R) * x j * y i else 0) := by
    intro i j; split_ifs
    · rw [show G j i = G i j from hG.apply i j]; ring
    · simp
  simp_rw [key, Finset.sum_add_distrib]
  have hd' : ∀ i, ((G i i / 2 : ℤ) : R) * (x i + y i) ^ 2 = ((G i i / 2 : ℤ) : R) * x i ^ 2 +
      ((G i i / 2 : ℤ) : R) * y i ^ 2 + (G i i : R) * x i * y i := fun i ↦ by
    rw [← hd i]; ring
  simp_rw [hd', Finset.sum_add_distrib]; ring

theorem two_mul_Q_mat (hG : G.IsSymm) (hev : ∀ i, Even (G i i)) (x : ι → R) :
    2 * Q_mat G x = B_mat G x x := by
  have h := Q_mat_add G hG hev x x
  rw [← two_smul R x, Q_mat_smul] at h
  linear_combination h

omit [LinearOrder ι] in
theorem B_mat_mulVec (M : Matrix ι ι ℤ) (x y : ι → R) :
    B_mat G ((M.map (Int.castRingHom R)).mulVec x) ((M.map (Int.castRingHom R)).mulVec y) =
      B_mat (Mᵀ * G * M) x y := by
  rw [B_mat_eq_dot, B_mat_eq_dot, Matrix.mulVec_mulVec,
    ← Matrix.vecMul_transpose (M.map (Int.castRingHom R)) x,
    ← Matrix.dotProduct_mulVec x, Matrix.mulVec_mulVec, Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, Matrix.mul_assoc]

/-- **Change of variables** `Q_G(Mx) = Q_{MᵀGM}(x)`, valid over every commutative ring
(including characteristic `2`). -/
theorem Q_mat_mulVec (hG : G.IsSymm) (hev : ∀ i, Even (G i i)) (M : Matrix ι ι ℤ)
    (x : ι → R) :
    Q_mat G ((M.map (Int.castRingHom R)).mulVec x) = Q_mat (Mᵀ * G * M) x := by
  set G' := Mᵀ * G * M
  have hG' : G'.IsSymm := by
    simp only [G', Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hG.eq,
      Matrix.mul_assoc]
  have hev' : ∀ i, Even (G' i i) := by
    intro i
    have h := B_mat_mulVec G M (Pi.single i (1 : ℤ)) (Pi.single i 1)
    rw [← two_mul_Q_mat G hG hev] at h
    have h2 : B_mat G' (Pi.single i (1 : ℤ)) (Pi.single i 1) = G' i i := by
      simp [B_mat, Pi.single_apply]
    exact ⟨_, (h.trans h2).symm.trans (two_mul _)⟩
  -- Universal identity in `MvPolynomial ι ℤ`.
  let X : ι → MvPolynomial ι ℤ := MvPolynomial.X
  have huniv : Q_mat G ((M.map (Int.castRingHom _)).mulVec X) = Q_mat G' X := by
    refine mul_left_cancel₀ (two_ne_zero (α := MvPolynomial ι ℤ)) ?_
    rw [two_mul_Q_mat G hG hev, two_mul_Q_mat G' hG' hev', B_mat_mulVec]
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) huniv
  rw [map_Q_mat, map_Q_mat] at h
  have hx : (fun i ↦ MvPolynomial.eval₂Hom (Int.castRingHom R) x (X i)) = x :=
    funext fun i ↦ MvPolynomial.eval₂Hom_X' _ _ _
  have hMx : (fun i ↦ MvPolynomial.eval₂Hom (Int.castRingHom R) x
      ((M.map (Int.castRingHom _)).mulVec X i)) = (M.map (Int.castRingHom R)).mulVec x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_intCast, Matrix.map_apply,
      eq_intCast, X, MvPolynomial.eval₂Hom_X']
  rwa [hx, hMx] at h

end Forms

/-! ### The lattice data -/

/-- Data of an even unimodular positive-definite lattice `ℤ^{m+m}` with Gram matrix `G`, its
local hyperbolic splittings at every finite place of `F`, and a fixed-point-free isometry `σ` of
order dividing `p`, block-diagonal in each local splitting. -/
structure ThetaLatticeData (m p : ℕ) (F : Type) [Field F] [NumberField F] where
  hm_pos : 0 < m
  hm_even : Even m
  /-- Integral Gram matrix. -/
  G : Matrix (Fin (m + m)) (Fin (m + m)) ℤ
  hG_even : ∀ i, Even (G i i)
  /-- Real Gram factor. -/
  A : Matrix (Fin (m + m)) (Fin (m + m)) ℝ
  hA_gram : Aᵀ * A = G.map (Int.castRingHom ℝ)
  hA_det : A.det = 1
  /-- Local hyperbolic splitting at each finite place. -/
  U_local : ∀ v : HeightOneSpectrum (𝓞 F), GL (Fin (m + m)) (v.adicCompletionIntegers F)
  hU_gram : ∀ v : HeightOneSpectrum (𝓞 F),
    (U_local v : Matrix (Fin (m + m)) (Fin (m + m)) (v.adicCompletionIntegers F))ᵀ *
      G.map (Int.castRingHom (v.adicCompletionIntegers F)) *
      (U_local v : Matrix (Fin (m + m)) (Fin (m + m)) (v.adicCompletionIntegers F)) =
    H_mat m (v.adicCompletionIntegers F)
  /-- The isometry of order dividing `p`. -/
  σ : Matrix (Fin (m + m)) (Fin (m + m)) ℤ
  hσ_gram : σᵀ * G * σ = G
  hσ_pow : σ ^ p = 1
  hσ_fpf : ∀ x : Fin (m + m) → ℚ, (σ.map (Int.castRingHom ℚ)).mulVec x = x → x = 0
  /-- `U_v⁻¹ σ U_v` is block-diagonal. -/
  hσ_block : ∀ (v : HeightOneSpectrum (𝓞 F)) (i j : Fin m),
    (((U_local v)⁻¹ : GL (Fin (m + m)) (v.adicCompletionIntegers F)) *
        σ.map (Int.castRingHom (v.adicCompletionIntegers F)) *
        (U_local v : Matrix (Fin (m + m)) (Fin (m + m)) (v.adicCompletionIntegers F)))
      (Fin.castAdd m i) (Fin.natAdd m j) = 0 ∧
    (((U_local v)⁻¹ : GL (Fin (m + m)) (v.adicCompletionIntegers F)) *
        σ.map (Int.castRingHom (v.adicCompletionIntegers F)) *
        (U_local v : Matrix (Fin (m + m)) (Fin (m + m)) (v.adicCompletionIntegers F)))
      (Fin.natAdd m i) (Fin.castAdd m j) = 0

namespace ThetaLatticeData

variable {m p : ℕ} {F : Type} [Field F] [NumberField F] (D : ThetaLatticeData m p F)

/-! ### Derived properties of `G`, `A`, `σ` -/

theorem hG_symm : D.G.IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  have h := congrFun (congrFun (congrArg Matrix.transpose D.hA_gram) i) j
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, D.hA_gram] at h
  have h' : (D.G j i : ℝ) = D.G i j := by simpa using h.symm
  exact_mod_cast h'

theorem hG_det : D.G.det = 1 := by
  have h : ((D.G.det : ℤ) : ℝ) = 1 := by
    rw [show ((D.G.det : ℤ) : ℝ) = (D.G.map (Int.castRingHom ℝ)).det from
      (Int.castRingHom ℝ).map_det D.G, ← D.hA_gram, Matrix.det_mul, Matrix.det_transpose,
      D.hA_det, one_mul]
  exact_mod_cast h

/-- `G` as an element of `GL (Fin (m + m)) ℤ`. -/
def G_GL : GL (Fin (m + m)) ℤ :=
  have hu : IsUnit D.G.det := by rw [D.hG_det]; exact isUnit_one
  ⟨D.G, D.G⁻¹, Matrix.mul_nonsing_inv D.G hu, Matrix.nonsing_inv_mul D.G hu⟩

theorem B_real_eq_dot (x y : Fin (m + m) → ℝ) :
    B_mat D.G x y = (D.A.mulVec x) ⬝ᵥ (D.A.mulVec y) := by
  rw [B_mat_eq_dot, ← D.hA_gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem two_mul_Q_real (x : Fin (m + m) → ℝ) :
    2 * Q_mat D.G x = (D.A.mulVec x) ⬝ᵥ (D.A.mulVec x) := by
  rw [two_mul_Q_mat D.G D.hG_symm D.hG_even, B_real_eq_dot]

theorem Q_nonneg (x : Fin (m + m) → ℝ) : 0 ≤ Q_mat D.G x := by
  have h := D.two_mul_Q_real x
  have : 0 ≤ (D.A.mulVec x) ⬝ᵥ (D.A.mulVec x) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  linarith

theorem Q_eq_zero_iff (x : Fin (m + m) → ℝ) : Q_mat D.G x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simpa using Q_mat_smul D.G (0 : ℝ) 0⟩
  have hdot : (D.A.mulVec x) ⬝ᵥ (D.A.mulVec x) = 0 := by rw [← D.two_mul_Q_real, h, mul_zero]
  have hAx : D.A.mulVec x = 0 := funext fun i ↦ mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg _).mp hdot i (Finset.mem_univ i)
  have hunit : IsUnit D.A.det := by rw [D.hA_det]; exact isUnit_one
  have hx := congrArg (D.A⁻¹.mulVec) hAx
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hx

theorem Q_pos {x : Fin (m + m) → ℝ} (hx : x ≠ 0) : 0 < Q_mat D.G x :=
  lt_of_le_of_ne (D.Q_nonneg x) (Ne.symm fun h ↦ hx ((D.Q_eq_zero_iff x).mp h))

/-- `σ` is an isometry of `Q_G` over every commutative ring (characteristic `2` included). -/
theorem Q_σ {R : Type*} [CommRing R] (x : Fin (m + m) → R) :
    Q_mat D.G ((D.σ.map (Int.castRingHom R)).mulVec x) = Q_mat D.G x := by
  rw [Q_mat_mulVec _ D.hG_symm D.hG_even, D.hσ_gram]

theorem B_σ {R : Type*} [CommRing R] (x y : Fin (m + m) → R) :
    B_mat D.G ((D.σ.map (Int.castRingHom R)).mulVec x) ((D.σ.map (Int.castRingHom R)).mulVec y) =
      B_mat D.G x y := by
  rw [B_mat_mulVec, D.hσ_gram]

/-- `σ` as an element of `GL (Fin (m + m)) ℤ`. -/
def σ_GL : GL (Fin (m + m)) ℤ :=
  have hu : IsUnit D.σ.det := by
    have h := congrArg Matrix.det D.hσ_gram
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, D.hG_det, mul_one] at h
    exact ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩
  ⟨D.σ, D.σ⁻¹, Matrix.mul_nonsing_inv D.σ hu, Matrix.nonsing_inv_mul D.σ hu⟩

theorem det_σ_sub_one_ne_zero : (D.σ - 1).det ≠ 0 := by
  intro h0
  have hQ : ((D.σ - 1).map (Int.castRingHom ℚ)).det = 0 := by
    rw [show ((D.σ - 1).map (Int.castRingHom ℚ)).det = ((D.σ - 1).det : ℚ) from
      ((Int.castRingHom ℚ).map_det _).symm, h0, Int.cast_zero]
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hQ
  refine hv (D.hσ_fpf v ?_)
  have hmap : (D.σ - 1).map (Int.castRingHom ℚ) = D.σ.map (Int.castRingHom ℚ) - 1 := by
    change (Int.castRingHom ℚ).mapMatrix (D.σ - 1) = _
    rw [map_sub, map_one]; rfl
  rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
  exact hv0

/-- `σ` is fixed-point free over every ring in which `det (σ - 1)` is a unit. -/
theorem σ_fpf_of_isUnit {R : Type*} [CommRing R] (hu : IsUnit (((D.σ - 1).det : ℤ) : R))
    (x : Fin (m + m) → R) (hx : (D.σ.map (Int.castRingHom R)).mulVec x = x) : x = 0 := by
  set N := (D.σ - 1).map (Int.castRingHom R)
  have hN : N.mulVec x = 0 := by
    have hmap : N = D.σ.map (Int.castRingHom R) - 1 := by
      change (Int.castRingHom R).mapMatrix (D.σ - 1) = _
      rw [map_sub, map_one]; rfl
    rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_self]
  have hu' : IsUnit N.det := by
    rw [show N.det = (((D.σ - 1).det : ℤ) : R) from ((Int.castRingHom R).map_det _).symm]
    exact hu
  have h := congrArg (N⁻¹.mulVec) hN
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu', Matrix.one_mulVec,
    Matrix.mulVec_zero] at h

theorem σ_fpf_of_charZero {K : Type*} [Field K] [CharZero K] (x : Fin (m + m) → K)
    (hx : (D.σ.map (Int.castRingHom K)).mulVec x = x) : x = 0 :=
  D.σ_fpf_of_isUnit (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr D.det_σ_sub_one_ne_zero)) x hx

/-! ### Local quadratic splitting (valid at `v ∣ 2`) -/

theorem U_local_quad (v : HeightOneSpectrum (𝓞 F)) (x : Fin (m + m) → v.adicCompletionIntegers F) :
    Q_mat D.G ((D.U_local v : Matrix (Fin (m + m)) (Fin (m + m)) _).mulVec x) =
      ∑ j : Fin m, x (Fin.castAdd m j) * x (Fin.natAdd m j) := by
  have h2 : (2 : v.adicCompletionIntegers F) ≠ 0 := by
    intro h
    have h' : (2 : v.adicCompletion F) = 0 := by simpa using congrArg Subtype.val h
    rw [← map_ofNat (algebraMap F (v.adicCompletion F)) 2] at h'
    exact two_ne_zero ((map_eq_zero_iff _ (algebraMap F _).injective).mp h')
  refine mul_left_cancel₀ h2 ?_
  rw [two_mul_Q_mat D.G D.hG_symm D.hG_even, B_mat_eq_dot, Matrix.mulVec_mulVec,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, D.hU_gram v, dotProduct_H_mat_mulVec]

end ThetaLatticeData

end Lib.HilbertModularForms.Silliman.ThetaGeneric
