module

public import Lib.HilbertModularForms.Silliman.Theta.E8OddAndAdelic
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.DeltaLattice
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Localization.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.TypeStar

/-!
# `DeltaData p r`: a unimodular positive-definite lattice with a fixed-point-free `σ`, `σ^p = 1`

From the glued lattice `lat p a b` (`DeltaLattice`), choose a `ℤ`-basis and form the integral
Gram matrix `gram` and the matrix `sig` of the cyclic shift. Then:

* `gram` is symmetric and `gram.det = 1` (self-duality + adjugate argument);
* there is a real `A` with `Aᵀ A = gram` (positive semidefiniteness + `CFC` square root);
* `sigᵀ gram sig = gram`, `sig ^ p = 1`, and `sig` has no nonzero rational fixed vector.

`exists_deltaData p` packages this for every prime `p`.
-/

@[expose] public section

noncomputable section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

/-- A positive-definite unimodular integral lattice of rank `r` (Gram matrix `G`, real factor `A`)
with an isometry `σ` of order dividing `p` and no nonzero rational fixed vector. -/
structure DeltaData (p r : ℕ) where
  hr : 0 < r
  G : Matrix (Fin r) (Fin r) ℤ
  hG_symm : G.IsSymm
  hG_det : G.det = 1
  A : Matrix (Fin r) (Fin r) ℝ
  hA_gram : Aᵀ * A = G.map (Int.castRingHom ℝ)
  σ : Matrix (Fin r) (Fin r) ℤ
  hσ_gram : σᵀ * G * σ = G
  hσ_pow : σ ^ p = 1
  hσ_fpf : ∀ x : Fin r → ℚ, (σ.map (Int.castRingHom ℚ)).mulVec x = x → x = 0

namespace DeltaP

variable (p : ℕ) [NeZero p] (a b : ℤ)

/-- A chosen `ℤ`-basis of `lat p a b`. -/
def basis : Σ n, Module.Basis (Fin n) ℤ (lat p a b) :=
  Submodule.basisOfPid (Pi.basisFun ℤ (Idx p)) (lat p a b)

/-- Rank of `lat p a b`. -/
abbrev rk : ℕ := (basis p a b).1

/-- The basis. -/
def bas : Module.Basis (Fin (rk p a b)) ℤ (lat p a b) := (basis p a b).2

/-- Basis vectors in `ℤ^{4p}`. -/
def ev (j : Fin (rk p a b)) : Idx p → ℤ := (bas p a b j : Idx p → ℤ)

/-- Matrix with columns `ev j`. -/
def E : Matrix (Idx p) (Fin (rk p a b)) ℤ := Matrix.of fun x j ↦ ev p a b j x

/-- Integral Gram matrix `form (ev i) (ev j)`. -/
def gram : Matrix (Fin (rk p a b)) (Fin (rk p a b)) ℤ :=
  Matrix.of fun i j ↦ form (ev p a b i) (ev p a b j)

/-- The shift restricted to `lat p a b`. -/
def σL : lat p a b →ₗ[ℤ] lat p a b := (shift ℤ).restrict (fun _ hy ↦ shift_mem hy)

/-- Matrix of the shift in the basis `bas`. -/
def sig : Matrix (Fin (rk p a b)) (Fin (rk p a b)) ℤ :=
  LinearMap.toMatrixAlgEquiv (bas p a b) (σL p a b)

variable {p a b}

omit [NeZero p] in
theorem ev_mem (j : Fin (rk p a b)) : ev p a b j ∈ lat p a b := (bas p a b j).2

omit [NeZero p] in
theorem coe_sum_smul_bas (α : Fin (rk p a b) → ℤ) :
    ((∑ i, α i • bas p a b i : lat p a b) : Idx p → ℤ) = (E p a b).mulVec α := by
  funext x
  simp [Matrix.mulVec, dotProduct, E, ev, Finset.sum_apply, mul_comm]

omit [NeZero p] in
theorem eq_E_mulVec_repr (y : lat p a b) :
    (y : Idx p → ℤ) = (E p a b).mulVec ((bas p a b).repr y) := by
  conv_lhs => rw [← (bas p a b).sum_repr y]
  exact coe_sum_smul_bas _

section Gram

variable (hab : (p : ℤ) ∣ 1 + a ^ 2 + b ^ 2)
include hab

theorem sq_smul_gram : (p : ℤ) ^ 2 • gram p a b = (E p a b)ᵀ * E p a b := by
  ext i j
  simp only [Matrix.smul_apply, gram, Matrix.of_apply, smul_eq_mul]
  rw [sq_mul_form hab (NeZero.ne p) (ev_mem i) (ev_mem j)]; rfl

theorem sq_smul_gram_map (R : Type*) [CommRing R] :
    (p : R) ^ 2 • (gram p a b).map (Int.castRingHom R) =
      ((E p a b).map (Int.castRingHom R))ᵀ * (E p a b).map (Int.castRingHom R) := by
  ext i j
  have h := congrFun (congrFun (sq_smul_gram hab) i) j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Matrix.map_apply, eq_intCast] at h ⊢
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h' ⊢
  linear_combination h'

theorem dot_E_mulVec (α c : Fin (rk p a b) → ℤ) :
    dot p ((E p a b).mulVec α) ((E p a b).mulVec c) =
      (p : ℤ) ^ 2 * (α ⬝ᵥ (gram p a b).mulVec c) := by
  change (E p a b).mulVec α ⬝ᵥ (E p a b).mulVec c = _
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← sq_smul_gram hab, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

end Gram

omit [NeZero p] in
theorem gram_symm : (gram p a b).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by simp only [gram, Matrix.of_apply, form, dot_comm]

theorem shift_ev (j : Fin (rk p a b)) :
    shift ℤ (ev p a b j) = ∑ l, sig p a b l j • ev p a b l := by
  have h := congrArg Subtype.val ((bas p a b).sum_repr (σL p a b (bas p a b j)))
  rw [Submodule.coe_sum] at h
  rw [show shift ℤ (ev p a b j) = ((σL p a b (bas p a b j) : lat p a b) : Idx p → ℤ) from rfl,
    ← h]
  simp only [Submodule.coe_smul, sig, LinearMap.toMatrixAlgEquiv_apply, ev]

theorem E_mul_sig : E p a b * sig p a b = Matrix.of fun x j ↦ shift ℤ (ev p a b j) x := by
  ext x j
  rw [Matrix.of_apply, shift_ev]
  simp [E, Matrix.mul_apply, Finset.sum_apply, mul_comm]

theorem sig_gram (hab : (p : ℤ) ∣ 1 + a ^ 2 + b ^ 2) :
    (sig p a b)ᵀ * gram p a b * sig p a b = gram p a b := by
  have h2 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast NeZero.ne p)
  refine smul_right_injective _ h2 ?_
  change (p : ℤ) ^ 2 • _ = (p : ℤ) ^ 2 • _
  have hS : (Matrix.of fun x j ↦ shift ℤ (ev p a b j) x)ᵀ *
      (Matrix.of fun x j ↦ shift ℤ (ev p a b j) x) = (E p a b)ᵀ * E p a b := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, E]
    exact dot_shift (ev p a b i) (ev p a b j)
  calc (p : ℤ) ^ 2 • ((sig p a b)ᵀ * gram p a b * sig p a b)
      = (sig p a b)ᵀ * ((p : ℤ) ^ 2 • gram p a b) * sig p a b := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (sig p a b)ᵀ * ((E p a b)ᵀ * E p a b) * sig p a b := by rw [sq_smul_gram hab]
    _ = (E p a b * sig p a b)ᵀ * (E p a b * sig p a b) := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (E p a b)ᵀ * E p a b := by rw [E_mul_sig, hS]
    _ = (p : ℤ) ^ 2 • gram p a b := (sq_smul_gram hab).symm

theorem σL_pow_apply (j : ℕ) (y : lat p a b) :
    (((σL p a b) ^ j) y : Idx p → ℤ) = (shift ℤ ^ j) y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]; rfl

theorem sig_pow : sig p a b ^ p = 1 := by
  have h : σL p a b ^ p = 1 :=
    LinearMap.ext fun y ↦ Subtype.ext (by rw [σL_pow_apply, shift_pow_p]; rfl)
  rw [sig, ← map_pow, h, map_one]

/-! ### Rational linear independence and fixed points -/

omit [NeZero p] in
theorem linIndep_ℚ : LinearIndependent ℚ (fun j x ↦ (ev p a b j x : ℚ)) := by
  have h1 : LinearIndependent ℤ (ev p a b) :=
    (bas p a b).linearIndependent.map' (lat p a b).subtype (Submodule.ker_subtype _)
  let castL : (Idx p → ℤ) →ₗ[ℤ] (Idx p → ℚ) :=
    LinearMap.compLeft (Int.castAddHom ℚ).toIntLinearMap (Idx p)
  have h2 : LinearIndependent ℤ (castL ∘ ev p a b) :=
    h1.map' castL (LinearMap.ker_eq_bot.mpr fun u v huv ↦ funext fun x ↦
      Int.cast_injective (α := ℚ) (congrFun huv x))
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp h2

omit [NeZero p] in
theorem E_map_mulVec_eq_zero {q : Fin (rk p a b) → ℚ}
    (h : ((E p a b).map (Int.castRingHom ℚ)).mulVec q = 0) : q = 0 := by
  have hs : ∑ j, q j • (fun x ↦ (ev p a b j x : ℚ)) = 0 := by
    funext x
    have := congrFun h x
    simpa [Matrix.mulVec, dotProduct, E, mul_comm, Finset.sum_apply] using this
  funext j
  exact Fintype.linearIndependent_iff.mp linIndep_ℚ q hs j

theorem sig_fpf (q : Fin (rk p a b) → ℚ)
    (hq : ((sig p a b).map (Int.castRingHom ℚ)).mulVec q = q) : q = 0 := by
  apply E_map_mulVec_eq_zero
  set w := ((E p a b).map (Int.castRingHom ℚ)).mulVec q
  have hshift : shift ℚ w = w := by
    have h : shift ℚ w = ((E p a b * sig p a b).map (Int.castRingHom ℚ)).mulVec q := by
      funext x
      rw [E_mul_sig]
      simp [w, Matrix.mulVec, dotProduct, shift_apply, E]
    rw [h, Matrix.map_mul, ← Matrix.mulVec_mulVec, hq]
  have hsum : ∀ k, ∑ i, w (k, i) = 0 := by
    intro k
    simp only [w, Matrix.mulVec, dotProduct, Matrix.map_apply, E, Matrix.of_apply, eq_intCast]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_mul]
    have := (ev_mem j).1 k
    simp [← Int.cast_sum, this]
  exact shift_fpf w hsum hshift

/-! ### Determinant -/

section Det

variable (hab : (p : ℤ) ∣ 1 + a ^ 2 + b ^ 2)
include hab

theorem gram_det_ne_zero : (gram p a b).det ≠ 0 := by
  intro h0
  have hQ : ((gram p a b).map (Int.castRingHom ℚ)).det = 0 := by
    rw [show ((gram p a b).map (Int.castRingHom ℚ)).det = (((gram p a b).det : ℤ) : ℚ) from
      ((Int.castRingHom ℚ).map_det _).symm, h0, Int.cast_zero]
  obtain ⟨q, hq, hq0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hQ
  refine hq (E_map_mulVec_eq_zero ?_)
  set u := ((E p a b).map (Int.castRingHom ℚ)).mulVec q
  have hu : u ⬝ᵥ u = 0 := by
    have h1 : q ⬝ᵥ ((p : ℚ) ^ 2 • (gram p a b).map (Int.castRingHom ℚ)).mulVec q = 0 := by
      rw [Matrix.smul_mulVec, hq0, smul_zero, dotProduct_zero]
    rwa [sq_smul_gram_map hab, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose] at h1
  funext x
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg _).mp
    hu x (Finset.mem_univ _))

theorem exists_real_factor :
    ∃ A : Matrix (Fin (rk p a b)) (Fin (rk p a b)) ℝ,
      Aᵀ * A = (gram p a b).map (Int.castRingHom ℝ) := by
  have hherm : ((gram p a b).map (Int.castRingHom ℝ)).IsHermitian :=
    Matrix.IsHermitian.ext fun i j ↦ by
      simp [gram_symm.apply i j]
  have hpsd : ((gram p a b).map (Int.castRingHom ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
    rw [star_trivial]
    have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
      positivity
    refine (mul_nonneg_iff_of_pos_left hp2).mp ?_
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, sq_smul_gram_map hab,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
  exact ⟨B, by simpa [Matrix.star_eq_conjTranspose] using hB.symm⟩

theorem gram_det (hp : 1 < p) : (gram p a b).det = 1 := by
  set G := gram p a b
  set d := G.det
  have hd : d ≠ 0 := gram_det_ne_zero hab
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have key : ∀ j, ∃ m : Fin (rk p a b) → ℤ, ∀ i, G.adjugate i j = d * m i := by
    intro j
    let α : Fin (rk p a b) → ℤ := fun i ↦ G.adjugate i j
    let yL : lat p a b := ∑ i, α i • bas p a b i
    have hyL : (yL : Idx p → ℤ) = (E p a b).mulVec α := coe_sum_smul_bas α
    have hvec : Matrix.vecMul α G = d • Pi.single j 1 := by
      funext l
      have := congrFun (congrFun (Matrix.mul_adjugate G) l) j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
      simp only [Matrix.vecMul, dotProduct, α, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [← this]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show G l i = G i l from gram_symm.apply i l]; ring
    let z : Idx p → ℚ := fun x ↦ ((yL : Idx p → ℤ) x : ℚ) / d
    have hz_sum : ∀ k, ∑ i, z (k, i) = 0 := by
      intro k
      simp only [z, ← Finset.sum_div, ← Int.cast_sum, yL.2.1 k, Int.cast_zero, zero_div]
    have hz : ∀ y ∈ lat p a b, ∃ n : ℤ, ∑ x, z x * (y x : ℚ) = (p : ℚ) ^ 2 * n := by
      intro y hy
      set c := (bas p a b).repr ⟨y, hy⟩
      have hy' : y = (E p a b).mulVec c := eq_E_mulVec_repr ⟨y, hy⟩
      clear_value c
      refine ⟨c j, ?_⟩
      have hdot : dot p (yL : Idx p → ℤ) y = (p : ℤ) ^ 2 * (d * c j) := by
        rw [hyL, hy', dot_E_mulVec hab, Matrix.dotProduct_mulVec, hvec, smul_dotProduct,
          single_one_dotProduct, smul_eq_mul]
      have hcast : ∑ x, z x * (y x : ℚ) = ((dot p (yL : Idx p → ℤ) y : ℤ) : ℚ) / d := by
        simp only [z, dot, Int.cast_sum, Int.cast_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hcast, hdot]; push_cast; field_simp
    obtain ⟨w, hw, hzw⟩ := self_dual hab hp z hz_sum hz
    have hyw : yL = d • (⟨w, hw⟩ : lat p a b) := by
      refine Subtype.ext (funext fun x ↦ ?_)
      have h := hzw x
      simp only [z] at h
      rw [div_eq_iff hdQ] at h
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h.trans (mul_comm _ _)
    refine ⟨fun i ↦ (bas p a b).repr ⟨w, hw⟩ i, fun i ↦ ?_⟩
    have h := congrArg (fun y ↦ (bas p a b).repr y i) hyw
    simp only [yL, map_sum, map_smul, Module.Basis.repr_self] at h
    simpa [α, Finsupp.single_apply] using h
  choose m hm using key
  let M : Matrix (Fin (rk p a b)) (Fin (rk p a b)) ℤ := Matrix.of fun i j ↦ m j i
  have hadj : G.adjugate = d • M := by ext i j; simp [M, hm j i]
  have hGM : G * M = 1 := by
    refine smul_right_injective _ hd ?_
    change d • (G * M) = d • 1
    rw [← Matrix.mul_smul, ← hadj, Matrix.mul_adjugate]
  have hdM : d * M.det = 1 := by rw [← Matrix.det_mul, hGM, Matrix.det_one]
  have hunit : IsUnit d := ⟨⟨d, M.det, hdM, by rw [mul_comm]; exact hdM⟩, rfl⟩
  obtain ⟨A, hA⟩ := exists_real_factor hab
  have hnonneg : (0 : ℝ) ≤ (d : ℝ) := by
    rw [show (d : ℝ) = ((gram p a b).map (Int.castRingHom ℝ)).det from
      (Int.castRingHom ℝ).map_det _, ← hA, Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_nonneg _
  rcases Int.isUnit_iff.mp hunit with h | h
  · exact h
  · rw [h] at hnonneg; norm_num at hnonneg

end Det

/-! ### Assembly -/

theorem rk_pos (hp : 1 < p) : 0 < rk p a b := by
  by_contra h0
  have hr : rk p a b = 0 := by omega
  let i₀ : Fin p := ⟨0, by omega⟩
  let i₁ : Fin p := ⟨1, hp⟩
  let y : Idx p → ℤ := Pi.single (0, i₁) (p : ℤ) - Pi.single (0, i₀) (p : ℤ)
  have hy : y ∈ lat p a b := by
    refine ⟨fun k' ↦ ?_, 0, 0, fun k' i' ↦ ?_⟩
    · simp only [y, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Prod.mk.injEq]
      by_cases hk : k' = 0 <;> simp [hk]
    · simp only [y, glue, Pi.sub_apply, Pi.single_apply, zero_mul, add_zero, sub_zero]
      split_ifs <;> simp
  have h0 : (⟨y, hy⟩ : lat p a b) = 0 := by
    rw [← (bas p a b).sum_repr ⟨y, hy⟩]
    have : IsEmpty (Fin (rk p a b)) := by rw [hr]; infer_instance
    simp
  have := congrFun (congrArg Subtype.val h0) (0, i₁)
  have hne : (0, i₁) ≠ ((0 : Fin 4), i₀) := by simp [i₀, i₁, Fin.ext_iff]
  simp [y, hne, NeZero.ne p] at this

/-- The data `DeltaData p (rk p a b)` from integers `a, b` with `p ∣ 1 + a² + b²`. -/
def deltaDataOf (hp : 1 < p) (hab : (p : ℤ) ∣ 1 + a ^ 2 + b ^ 2) : DeltaData p (rk p a b) where
  hr := rk_pos hp
  G := gram p a b
  hG_symm := gram_symm
  hG_det := gram_det hab hp
  A := (exists_real_factor hab).choose
  hA_gram := (exists_real_factor hab).choose_spec
  σ := sig p a b
  hσ_gram := sig_gram hab
  hσ_pow := sig_pow
  hσ_fpf := sig_fpf

end DeltaP

/-- For every prime `p` there is a `DeltaData p r` (rank `r = 4(p - 1)`). -/
theorem exists_deltaData (p : ℕ) [hp : Fact p.Prime] : ∃ r, Nonempty (DeltaData p r) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨a, b, hab, -⟩ := Theta.exists_sq_add_sq_add_one_finiteField (ZMod p)
  refine ⟨_, ⟨DeltaP.deltaDataOf (p := p) (a := (a.val : ℤ)) (b := (b.val : ℤ))
    hp.out.one_lt ?_⟩⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ZMod.natCast_val, ZMod.cast_id', id]
  linear_combination hab

end Lib.HilbertModularForms.Silliman.ThetaGeneric
