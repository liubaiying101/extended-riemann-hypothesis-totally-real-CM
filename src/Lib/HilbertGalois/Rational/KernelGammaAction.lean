module

public import Lib.HilbertGalois.Rational.DLevel
public import Lib.HilbertGalois.Rational.KernelLatticeDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelGammaCoords
import Lib.HilbertGalois.Rational.KernelPolyProps
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero

/-!
# Integral action of `Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1` on `KernelVec d`

* `kernelGammaAct`: concrete right action characterized by
  `kernelMatrix d N f' (kernelGammaAct d N f' γ X) = γᵀ · kernelMatrix d N f' X · γ^σ`.
* `kernelGammaAct_coords`: explicit integral coordinate formulas `(a', y', c')` in terms of
  `(α, δ, w, v)` from `exists_gamma0_coords`.
* `kernelMatrix_gammaAct`, `kernelQuadLat_gammaAct`, `kernelGammaAct_one`, `kernelGammaAct_mul`,
  `kernelGammaAct_bijective_fiber`: exact matrix compatibility, quadratic-form preservation, group
  action laws, and bijectivity on every fiber `{X : q_lat(X) = m}`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Right action of `γ ∈ GL₂(K_d)` on `KernelVec d`, uniquely characterized on `Γ₀(N d 𝓞_K)_1` by
`M(γ · X) = γᵀ M(X) γ^σ`. -/
def kernelGammaAct (d N f' : ℕ) (γ : GL (Fin 2) (realQuadField d)) (X : KernelVec d) :
    KernelVec d :=
  Classical.epsilon fun X' : KernelVec d ↦
    kernelMatrix d N f' X' =
      (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))ᵀ *
        kernelMatrix d N f' X *
        (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))

/-- Explicit integral coordinate formulas for `X' = kernelGammaAct d N f' γ X` given
`γ = [[α, w / √d], [N d √d v, δ]]` and `f' · N₁' = N`. -/
theorem kernelGammaAct_coords {d N f' N₁' : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hN : f' * N₁' = N) (hf' : f' ≠ 0) (hN₁' : N₁' ≠ 0)
    (γ : GL (Fin 2) (realQuadField d)) (α δ w v : 𝓞 (realQuadField d))
    (h00 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 0 0 = (α : realQuadField d))
    (h01 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 0 1 =
      (w : realQuadField d) / realQuadSqrtMem d)
    (h10 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 0 =
      (N : realQuadField d) * (d : realQuadField d) * realQuadSqrtMem d * (v : realQuadField d))
    (h11 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 = (δ : realQuadField d))
    (X : KernelVec d) :
    let X' := kernelGammaAct d N f' γ X
    kernelMatrix d N f' X' =
      (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))ᵀ *
        kernelMatrix d N f' X *
        (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) ∧
    X'.a = X.a * realQuadNorm d α - (d : ℤ) * realQuadTrace d (α * realQuadConj d v * X.y) -
      (N₁' : ℤ) * (d : ℤ) ^ 2 * X.c * realQuadNorm d v ∧
    X'.y = -((N : ℤ) * X.a : 𝓞 (realQuadField d)) * α * realQuadConj d w +
      α * realQuadConj d δ * X.y +
      ((N : ℤ) * (d : ℤ) : 𝓞 (realQuadField d)) * v * realQuadConj d w * realQuadConj d X.y +
      ((N₁' : ℤ) * (d : ℤ) * X.c : 𝓞 (realQuadField d)) * v * realQuadConj d δ ∧
    X'.c = -((N : ℤ) * (f' : ℤ)) * X.a * realQuadNorm d w +
      (f' : ℤ) * realQuadTrace d (w * realQuadConj d δ * X.y) +
      X.c * realQuadNorm d δ := by
  let K := realQuadField d
  have hs_sq : (realQuadSqrtMem d) ^ 2 = (d : K) := Subtype.ext (realQuadSqrt_sq d)
  have hs_ne : realQuadSqrtMem d ≠ 0 := by
    intro h
    have hd0 : (d : K) = (0 : ℕ) := by rw [← hs_sq, h, zero_pow two_ne_zero]; simp
    exact hd.ne_zero (Nat.cast_injective hd0)
  have hN_ne : N ≠ 0 := by rw [← hN]; exact mul_ne_zero hf' hN₁'
  let a₀ : ℤ := X.a * realQuadNorm d α - (d : ℤ) * realQuadTrace d (α * realQuadConj d v * X.y) -
    (N₁' : ℤ) * (d : ℤ) ^ 2 * X.c * realQuadNorm d v
  let y₀ : 𝓞 K := -((N : ℤ) * X.a : 𝓞 K) * α * realQuadConj d w +
    α * realQuadConj d δ * X.y +
    ((N : ℤ) * (d : ℤ) : 𝓞 K) * v * realQuadConj d w * realQuadConj d X.y +
    ((N₁' : ℤ) * (d : ℤ) * X.c : 𝓞 K) * v * realQuadConj d δ
  let c₀ : ℤ := -((N : ℤ) * (f' : ℤ)) * X.a * realQuadNorm d w +
    (f' : ℤ) * realQuadTrace d (w * realQuadConj d δ * X.y) +
    X.c * realQuadNorm d δ
  let X₀ : KernelVec d := ⟨a₀, y₀, c₀⟩
  have hs00 : (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) 0 0 = (realQuadConj d α : K) := by
    change quadGalAut d ((γ : Matrix (Fin 2) (Fin 2) K) 0 0) = _
    rw [h00]; rfl
  have hs01 : (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) 0 1 =
      -(realQuadConj d w : K) / realQuadSqrtMem d := by
    change quadGalAut d ((γ : Matrix (Fin 2) (Fin 2) K) 0 1) = _
    rw [h01, map_div₀, quadGalAut_sqrt hd, div_neg, neg_div]; rfl
  have hs10 : (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) 1 0 =
      -((N : K) * (d : K) * realQuadSqrtMem d * (realQuadConj d v : K)) := by
    change quadGalAut d ((γ : Matrix (Fin 2) (Fin 2) K) 1 0) = _
    rw [h10, map_mul, map_mul, map_mul, map_natCast, map_natCast, quadGalAut_sqrt hd]
    change _ = -((N : K) * (d : K) * realQuadSqrtMem d * quadGalAut d (v : K))
    ring
  have hs11 : (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) 1 1 = (realQuadConj d δ : K) := by
    change quadGalAut d ((γ : Matrix (Fin 2) (Fin 2) K) 1 1) = _
    rw [h11]; rfl
  have hconj_coe : ∀ x : 𝓞 K, quadGalAut d (x : K) = (realQuadConj d x : K) := fun _ ↦ rfl
  have hnorm_coe : ∀ x : 𝓞 K, (realQuadNorm d x : K) = (x : K) * (realQuadConj d x : K) :=
    fun x ↦ by
      have h := congrArg (algebraMap (𝓞 K) K) (realQuadConj_mul_self hd hd8 x)
      simpa only [map_mul, map_intCast] using h.symm
  have htrace_coe : ∀ x : 𝓞 K, (realQuadTrace d x : K) = (x : K) + (realQuadConj d x : K) :=
    fun x ↦ by
      have h := congrArg (algebraMap (𝓞 K) K) (realQuadConj_add_self hd hd8 x)
      simpa only [map_add, map_intCast] using h.symm
  have hy₀_coe : (y₀ : K) =
      -((N : K) * (X.a : K)) * (α : K) * (realQuadConj d w : K) +
      (α : K) * (realQuadConj d δ : K) * (X.y : K) +
      ((N : K) * (d : K)) * (v : K) * (realQuadConj d w : K) * (realQuadConj d X.y : K) +
      ((N₁' : K) * (d : K) * (X.c : K)) * (v : K) * (realQuadConj d δ : K) := by
    have h' : algebraMap (𝓞 K) K y₀ = algebraMap (𝓞 K) K (
        -((N : ℤ) * X.a : 𝓞 K) * α * realQuadConj d w +
        α * realQuadConj d δ * X.y +
        ((N : ℤ) * (d : ℤ) : 𝓞 K) * v * realQuadConj d w * realQuadConj d X.y +
        ((N₁' : ℤ) * (d : ℤ) * X.c : 𝓞 K) * v * realQuadConj d δ) := rfl
    simp only [map_add, map_neg, map_mul, map_intCast] at h'
    push_cast at h'
    exact h'
  have hy₀_conj : (realQuadConj d y₀ : K) =
      -((N : K) * (X.a : K)) * (realQuadConj d α : K) * (w : K) +
      (realQuadConj d α : K) * (δ : K) * (realQuadConj d X.y : K) +
      ((N : K) * (d : K)) * (realQuadConj d v : K) * (w : K) * (X.y : K) +
      ((N₁' : K) * (d : K) * (X.c : K)) * (realQuadConj d v : K) * (δ : K) := by
    have h : realQuadConj d y₀ =
        -((N : ℤ) * X.a : 𝓞 K) * realQuadConj d α * w +
        realQuadConj d α * δ * realQuadConj d X.y +
        ((N : ℤ) * (d : ℤ) : 𝓞 K) * realQuadConj d v * w * X.y +
        ((N₁' : ℤ) * (d : ℤ) * X.c : 𝓞 K) * realQuadConj d v * δ := by
      simp only [y₀, map_add, map_neg, map_mul, map_intCast, realQuadConj_involutive hd]
    have h' := congrArg (algebraMap (𝓞 K) K) h
    simp only [map_add, map_neg, map_mul, map_intCast] at h'
    push_cast at h'
    exact h'
  have hM₀ : kernelMatrix d N f' X₀ =
      (γ : Matrix (Fin 2) (Fin 2) K)ᵀ *
        kernelMatrix d N f' X *
        (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K) := by
    refine Matrix.ext fun
      | 0, 0 => ?_
      | 0, 1 => ?_
      | 1, 0 => ?_
      | 1, 1 => ?_
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        kernelMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      dsimp only [X₀, a₀]
      rw [h00, h10, hs00, hs10, hconj_coe]
      push_cast
      rw [hnorm_coe, hnorm_coe, htrace_coe, map_mul, map_mul, realQuadConj_involutive hd]
      push_cast
      rw [← hN]
      push_cast
      rw [← hs_sq]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        kernelMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      dsimp only [X₀]
      rw [h00, h10, hs01, hs11, hconj_coe, hy₀_coe]
      rw [← hN]
      push_cast
      rw [← hs_sq]
      field_simp [hs_ne]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        kernelMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      dsimp only [X₀]
      rw [h01, h11, hs00, hs10, hconj_coe, hconj_coe, hy₀_conj]
      rw [← hN]
      push_cast
      rw [← hs_sq]
      field_simp [hs_ne]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        kernelMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      dsimp only [X₀, c₀]
      rw [h01, h11, hs01, hs11, hconj_coe]
      push_cast
      rw [hnorm_coe, hnorm_coe, htrace_coe, map_mul, map_mul, realQuadConj_involutive hd]
      push_cast
      rw [← hN]
      push_cast
      rw [← hs_sq]
      field_simp [hs_ne]
      ring
  have hspec : kernelMatrix d N f' (kernelGammaAct d N f' γ X) =
      (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))ᵀ *
        kernelMatrix d N f' X *
        (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) :=
    Classical.epsilon_spec (p := fun X' : KernelVec d ↦
      kernelMatrix d N f' X' =
        (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))ᵀ *
          kernelMatrix d N f' X *
          (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d))) ⟨X₀, hM₀⟩
  have hXeq : kernelGammaAct d N f' γ X = X₀ :=
    kernelMatrix_injective hd.ne_zero hN_ne hf' (hspec.trans hM₀.symm)
  refine ⟨hspec, ?_, ?_, ?_⟩ <;> simp [hXeq, X₀, a₀, y₀, c₀]

/-- Matrix compatibility and quadratic-form preservation on `Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1`. -/
theorem kernelGammaAct_matrix_and_quad {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1)
    (X : KernelVec d) :
    kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ)
        (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) =
      (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))ᵀ *
        kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X *
        (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) ∧
    kernelQuadLat d (kernelCofactor 𝔫 ψ)
        (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) =
      kernelQuadLat d (kernelCofactor 𝔫 ψ) X := by
  obtain ⟨hN, hf', hN₁', -⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  obtain ⟨α, δ, w, v, h00, h01, h10, h11, hnorm, -⟩ :=
    exists_gamma0_coords hd hd8 𝔫 P' ht1 hγ
  have hmat : kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ)
      (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) =
    (γ : Matrix (Fin 2) (Fin 2) (realQuadField d))ᵀ *
      kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X *
      (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) :=
    (kernelGammaAct_coords hd hd8 hN hf' hN₁' γ α δ w v h00 h01 h10 h11 X).1
  refine ⟨hmat, ?_⟩
  let K := realQuadField d
  have hdet_mat := congrArg Matrix.det hmat
  rw [kernelMatrix_det hd hd8 hN, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    kernelMatrix_det hd hd8 hN] at hdet_mat
  have hσ_det : (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K).det =
      quadGalAut d ((γ : Matrix (Fin 2) (Fin 2) K).det) := by
    change ((quadGalAut d).toRingHom.mapMatrix (γ : Matrix (Fin 2) (Fin 2) K)).det = _
    rw [← RingHom.map_det]; rfl
  have hdet_mul : (γ : Matrix (Fin 2) (Fin 2) K).det *
      (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [hσ_det]
    apply (realEmb (realQuadPosPlace d)).injective
    rw [map_mul, ← realEmb_negPlace_eq_posPlace_conj hd, ← realQuad_norm_eq_mul_embs hd]
    change (Algebra.norm ℚ (γ.det : K) : ℝ) = _
    rw [hnorm, Rat.cast_one, map_one]
  have hdet_eq : -(((kernelModulus 𝔫 ψ : K) ^ 2 * (d : K)) *
      (kernelQuadLat d (kernelCofactor 𝔫 ψ)
        (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) : K)) =
      -(((kernelModulus 𝔫 ψ : K) ^ 2 * (d : K)) *
        (kernelQuadLat d (kernelCofactor 𝔫 ψ) X : K)) := by
    calc -(((kernelModulus 𝔫 ψ : K) ^ 2 * (d : K)) *
          (kernelQuadLat d (kernelCofactor 𝔫 ψ)
            (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) : K))
        = (γ : Matrix (Fin 2) (Fin 2) K).det *
            (-(((kernelModulus 𝔫 ψ : K) ^ 2 * (d : K)) *
              (kernelQuadLat d (kernelCofactor 𝔫 ψ) X : K))) *
            (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K).det := hdet_mat
      _ = ((γ : Matrix (Fin 2) (Fin 2) K).det *
            (sigmaGL2 d γ : Matrix (Fin 2) (Fin 2) K).det) *
            (-(((kernelModulus 𝔫 ψ : K) ^ 2 * (d : K)) *
              (kernelQuadLat d (kernelCofactor 𝔫 ψ) X : K))) := by ring
      _ = -(((kernelModulus 𝔫 ψ : K) ^ 2 * (d : K)) *
            (kernelQuadLat d (kernelCofactor 𝔫 ψ) X : K)) := by rw [hdet_mul, one_mul]
  have hcoeff_ne : -((kernelModulus 𝔫 ψ : K) ^ 2 * (d : K)) ≠ 0 := by
    have hf'_ne : (kernelModulus 𝔫 ψ : K) ≠ 0 := Nat.cast_ne_zero.mpr hf'
    have hd_ne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne_zero
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hf'_ne) hd_ne)
  have hcast_eq : (kernelQuadLat d (kernelCofactor 𝔫 ψ)
      (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) : K) =
      (kernelQuadLat d (kernelCofactor 𝔫 ψ) X : K) := by
    apply mul_left_cancel₀ hcoeff_ne
    linear_combination hdet_eq
  exact Int.cast_injective hcast_eq

/-- Right group action laws and bijectivity on every quadratic fiber `{X : q_lat(X) = m}`. -/
theorem kernelGammaAct_group_and_bijective {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) :
    (∀ X : KernelVec d,
      kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) 1 X = X) ∧
    (∀ {γ₁ γ₂ : GL (Fin 2) (realQuadField d)},
      γ₁ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1 →
      γ₂ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1 →
      ∀ X : KernelVec d,
        kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (γ₁ * γ₂) X =
          kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ₂
            (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ₁ X)) ∧
    (∀ {γ : GL (Fin 2) (realQuadField d)},
      γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1 →
      ∀ m : ℤ, Set.BijOn (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ)
        {X : KernelVec d | kernelQuadLat d (kernelCofactor 𝔫 ψ) X = m}
        {X : KernelVec d | kernelQuadLat d (kernelCofactor 𝔫 ψ) X = m}) := by
  let N := Ideal.absNorm 𝔫.1
  let f' := kernelModulus 𝔫 ψ
  let N₁' := kernelCofactor 𝔫 ψ
  let Γ := Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1
  obtain ⟨_, hf', _, -⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  have hinj : Function.Injective (kernelMatrix d N f') :=
    kernelMatrix_injective hd.ne_zero (absNorm_ne_zero_of_mem 𝔫) hf'
  have hone : ∀ X : KernelVec d, kernelGammaAct d N f' 1 X = X := fun X ↦ by
    have hmat : kernelMatrix d N f' (kernelGammaAct d N f' 1 X) = kernelMatrix d N f' X := by
      have hspec := (kernelGammaAct_matrix_and_quad hd hd8 𝔫 ψ P' ht1 Γ.one_mem X).1
      simpa [map_one] using hspec
    exact hinj hmat
  have hmul : ∀ {γ₁ γ₂ : GL (Fin 2) (realQuadField d)},
      γ₁ ∈ Γ → γ₂ ∈ Γ → ∀ X : KernelVec d,
        kernelGammaAct d N f' (γ₁ * γ₂) X =
          kernelGammaAct d N f' γ₂ (kernelGammaAct d N f' γ₁ X) := by
    intro γ₁ γ₂ hγ₁ hγ₂ X
    apply hinj
    have h12 := (kernelGammaAct_matrix_and_quad hd hd8 𝔫 ψ P' ht1 (Γ.mul_mem hγ₁ hγ₂) X).1
    have h1 := (kernelGammaAct_matrix_and_quad hd hd8 𝔫 ψ P' ht1 hγ₁ X).1
    have h2 := (kernelGammaAct_matrix_and_quad hd hd8 𝔫 ψ P' ht1 hγ₂
      (kernelGammaAct d N f' γ₁ X)).1
    rw [h12, h2, h1]
    simp only [Units.val_mul, Matrix.transpose_mul, map_mul]
    simp only [mul_assoc]
  refine ⟨hone, hmul, fun {γ} hγ m ↦ ?_⟩
  let S : Set (KernelVec d) := {X : KernelVec d | kernelQuadLat d N₁' X = m}
  have hmaps : Set.MapsTo (kernelGammaAct d N f' γ) S S := fun X hX ↦ by
    change kernelQuadLat d N₁' (kernelGammaAct d N f' γ X) = m
    rw [(kernelGammaAct_matrix_and_quad hd hd8 𝔫 ψ P' ht1 hγ X).2]
    exact hX
  have hmaps_inv : Set.MapsTo (kernelGammaAct d N f' γ⁻¹) S S := fun X hX ↦ by
    change kernelQuadLat d N₁' (kernelGammaAct d N f' γ⁻¹ X) = m
    rw [(kernelGammaAct_matrix_and_quad hd hd8 𝔫 ψ P' ht1 (Γ.inv_mem hγ) X).2]
    exact hX
  have hleft : Set.LeftInvOn (kernelGammaAct d N f' γ⁻¹) (kernelGammaAct d N f' γ) S :=
    fun X _ ↦ by rw [← hmul hγ (Γ.inv_mem hγ) X, mul_inv_cancel, hone]
  have hright : Set.RightInvOn (kernelGammaAct d N f' γ⁻¹) (kernelGammaAct d N f' γ) S :=
    fun X _ ↦ by rw [← hmul (Γ.inv_mem hγ) hγ X, inv_mul_cancel, hone]
  exact Set.InvOn.bijOn ⟨hleft, hright⟩ hmaps hmaps_inv

end Lib.HilbertGalois.Rational
