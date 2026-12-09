module

public import Lib.General.LinearAlgebra.MatrixPolynomials
public import Lib.HilbertGalois.Carayol.HeckeCorrespondence
import Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.TypeStar

/-!
# Matsushima 2D eigenspace isolation, Poincaré duality determinant pinning, and semisimplification

* `CarayolSymplecticPairing`: models the Poincaré-duality alternating nondegenerate pairing on
  the 2-dimensional Matsushima Hecke eigenspace `H¹(M_{D, E_d}(ℂ), ℒ_w)[f_D]` with Galois
  similitude character `similitude` (equal to `ιℓ(v.q * a_S v)` on geometric Frobenius).
* `det_eq_similitude_of_finrank_two`: on any 2-dimensional space with a `Γ`-equivariant
  alternating nondegenerate bilinear form, `det(rep g) = similitude g`.
* `trace_and_charpoly_of_det_and_aeval_quadratic`: for any `M : GL (Fin 2) K` with `M.det = d`
  and `M² - aT M + d I = 0`, Cayley–Hamilton forces `M.trace = aT` and
  `M.charpoly = X² - C aT * X + C d`.
* `exists_semisimplification_fin2`: over `PadicAlgCl ℓ`, every continuous 2D representation
  admits a continuous `New.IsTraceNondeg` semisimplification with identical `trace`, `det`,
  `charpoly`, and `ker ρ ≤ ker ρ^{ss}`.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial LinearMap
open scoped Matrix

namespace Lib.HilbertGalois.Carayol

/-- A `Γ`-representation on a `K`-vector space `V` equipped with a nondegenerate alternating
bilinear pairing `form` with Galois similitude character `similitude : Γ →* Kˣ` (modeling
Poincaré duality on the 2-dimensional Matsushima summand `H¹(M_{D, E_d}, ℒ_w)[f_D]`). -/
structure CarayolSymplecticPairing (K : Type*) [Field K] (Γ : Type*) [Group Γ]
    (V : Type*) [AddCommGroup V] [Module K V] where
  rep : Representation K Γ V
  similitude : Γ →* Kˣ
  form : LinearMap.BilinForm K V
  isAlt : form.IsAlt
  nondegenerate : form.Nondegenerate
  equivariant : ∀ (g : Γ) (x y : V), form (rep g x) (rep g y) = (similitude g : K) * form x y

/-- The `GL₂(K)` matrix representation induced by a `CarayolSymplecticPairing` on a 2-dimensional
vector space with chosen basis `b : Module.Basis (Fin 2) K V`. -/
def CarayolSymplecticPairing.toGL2 {K : Type*} [Field K] {Γ : Type*} [Group Γ]
    {V : Type*} [AddCommGroup V] [Module K V]
    (P : CarayolSymplecticPairing K Γ V) (b : Module.Basis (Fin 2) K V) :
    Γ →* GL (Fin 2) K where
  toFun g :=
    { val := LinearMap.toMatrix b b (P.rep g)
      inv := LinearMap.toMatrix b b (P.rep g⁻¹)
      val_inv := by rw [← LinearMap.toMatrix_mul, ← map_mul, mul_inv_cancel, map_one,
        Module.End.one_eq_id, LinearMap.toMatrix_id]
      inv_val := by rw [← LinearMap.toMatrix_mul, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_eq_id, LinearMap.toMatrix_id] }
  map_one' := by
    apply Units.ext
    simp [Module.End.one_eq_id]
  map_mul' g₁ g₂ := by
    apply Units.ext
    simp [map_mul, LinearMap.toMatrix_mul]

section PoincareDetAndCayleyHamilton

variable {K : Type*} [Field K]

/-- On a 2-dimensional vector space equipped with a `Γ`-equivariant nondegenerate alternating
pairing `P`, the determinant of `P.rep g` equals the similitude multiplier `P.similitude g`. -/
theorem CarayolSymplecticPairing.det_eq_similitude {Γ : Type*} [Group Γ]
    {V : Type*} [AddCommGroup V] [Module K V]
    (P : CarayolSymplecticPairing K Γ V) (b : Module.Basis (Fin 2) K V) (g : Γ) :
    ((P.toGL2 b g : Matrix (Fin 2) (Fin 2) K)).det = (P.similitude g : K) := by
  let M : Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrix b b (P.rep g)
  have hM_col (j : Fin 2) : P.rep g (b j) = M 0 j • b 0 + M 1 j • b 1 := by
    rw [← b.sum_repr (P.rep g (b j)), Fin.sum_univ_two]
    simp [M, LinearMap.toMatrix_apply]
  have h00 : P.form (b 0) (b 0) = 0 := P.isAlt (b 0)
  have h11 : P.form (b 1) (b 1) = 0 := P.isAlt (b 1)
  have h10 : P.form (b 1) (b 0) = -P.form (b 0) (b 1) := by
    have h := P.isAlt (b 0 + b 1)
    simp only [map_add, LinearMap.add_apply, h00, h11, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have h01_ne : P.form (b 0) (b 1) ≠ 0 := by
    intro h01
    have hzero : ∀ v : V, P.form (b 0) v = 0 := by
      intro v
      rw [← b.sum_repr v, Fin.sum_univ_two]
      simp [map_add, map_smul, h00, h01]
    exact b.ne_zero 0 (P.nondegenerate.1 (b 0) hzero)
  have heq := P.equivariant g (b 0) (b 1)
  rw [hM_col 0, hM_col 1] at heq
  have hexp : P.form (M 0 0 • b 0 + M 1 0 • b 1) (M 0 1 • b 0 + M 1 1 • b 1) =
      M.det * P.form (b 0) (b 1) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h00, h11, h10, Matrix.det_fin_two]
    ring
  rw [hexp] at heq
  exact mul_right_cancel₀ h01_ne heq

/-- Explicit Cayley–Hamilton identity for any `2 × 2` matrix over a field `K`:
`M² - tr(M) · M + det(M) · 1 = 0`. -/
theorem matrix_fin2_cayley_hamilton (M : Matrix (Fin 2) (Fin 2) K) :
    M ^ 2 - M.trace • M + M.det • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- Explicit characteristic polynomial of any `2 × 2` matrix over a field `K`:
`charpoly M = X² - C (tr M) * X + C (det M)`. -/
theorem matrix_fin2_charpoly_eq (M : Matrix (Fin 2) (Fin 2) K) :
    M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X + Polynomial.C M.det := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

/-- For any invertible `2 × 2` matrix `M : GL (Fin 2) K` with `det M = d` killed by
`X² - aT · X + d`, we unconditionally have `tr M = aT` and `charpoly M = X² - C aT * X + C d`
(even when `M` is scalar!). -/
theorem trace_and_charpoly_of_det_and_aeval_quadratic (M : GL (Fin 2) K) (aT d : K)
    (hdet : (M : Matrix (Fin 2) (Fin 2) K).det = d)
    (hkill : Polynomial.aeval (M : Matrix (Fin 2) (Fin 2) K)
      (Polynomial.X ^ 2 - Polynomial.C aT * Polynomial.X + Polynomial.C d) = 0) :
    (M : Matrix (Fin 2) (Fin 2) K).trace = aT ∧
    (M : Matrix (Fin 2) (Fin 2) K).charpoly =
      Polynomial.X ^ 2 - Polynomial.C aT * Polynomial.X + Polynomial.C d := by
  have hch := matrix_fin2_cayley_hamilton (M : Matrix (Fin 2) (Fin 2) K)
  rw [hdet] at hch
  simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hkill
  have hdiff : (aT - (M : Matrix (Fin 2) (Fin 2) K).trace) • (M : Matrix (Fin 2) (Fin 2) K) = 0 := by
    have hsub := congrArg₂ (· - ·) hch hkill
    simp only [sub_self, Algebra.smul_def] at hsub
    rw [sub_smul]
    simpa [Algebra.smul_def] using hsub
  have hmul : (aT - (M : Matrix (Fin 2) (Fin 2) K).trace) •
      (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    have h0 := congrArg (· * M.inv) hdiff
    simpa [smul_mul_assoc, M.val_inv] using h0
  have h00 : aT - (M : Matrix (Fin 2) (Fin 2) K).trace = 0 := by
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) K ↦ A 0 0) hmul
  have htrace : (M : Matrix (Fin 2) (Fin 2) K).trace = aT := (sub_eq_zero.mp h00).symm
  refine ⟨htrace, ?_⟩
  rw [matrix_fin2_charpoly_eq, htrace, hdet]

/-- Combined Matsushima + Poincaré duality + Eichler–Shimura pinning: if `P` is a 2-dimensional
symplectic representation with `P.similitude s = q * aS` and `carayolHeckePoly q aT aS` kills
`P.rep s`, then `P.toGL2 b s` has exact trace `aT`, determinant `q * aS`, and characteristic
polynomial `carayolHeckePoly q aT aS`. -/
theorem CarayolSymplecticPairing.trace_det_charpoly_of_heckePoly {Γ : Type*} [Group Γ]
    {V : Type*} [AddCommGroup V] [Module K V]
    (P : CarayolSymplecticPairing K Γ V) (b : Module.Basis (Fin 2) K V)
    (g : Γ) (q : ℕ) (aT aS : K)
    (hsim : (P.similitude g : K) = (q : K) * aS)
    (hkill : Polynomial.aeval (P.rep g) (carayolHeckePoly q aT aS) = 0) :
    ((P.toGL2 b g : Matrix (Fin 2) (Fin 2) K)).trace = aT ∧
    ((P.toGL2 b g : Matrix (Fin 2) (Fin 2) K)).det = (q : K) * aS ∧
    ((P.toGL2 b g : Matrix (Fin 2) (Fin 2) K)).charpoly = carayolHeckePoly q aT aS := by
  have hdet : ((P.toGL2 b g : Matrix (Fin 2) (Fin 2) K)).det = (q : K) * aS :=
    (P.det_eq_similitude b g).trans hsim
  have hkillM : Polynomial.aeval ((P.toGL2 b g : Matrix (Fin 2) (Fin 2) K))
      (Polynomial.X ^ 2 - Polynomial.C aT * Polynomial.X + Polynomial.C ((q : K) * aS)) = 0 := by
    have hmat : ((P.toGL2 b g : Matrix (Fin 2) (Fin 2) K)) =
        (LinearMap.toMatrixAlgEquiv b).toAlgHom (P.rep g) := rfl
    rw [hmat, Polynomial.aeval_algHom_apply]
    simpa [carayolHeckePoly] using congrArg (LinearMap.toMatrixAlgEquiv b) hkill
  obtain ⟨htr, hcp⟩ :=
    trace_and_charpoly_of_det_and_aeval_quadratic (P.toGL2 b g) aT ((q : K) * aS) hdet hkillM
  exact ⟨htr, hdet, hcp⟩

/-- In characteristic zero, the determinant of a `2 × 2` matrix is determined by `tr M` and
`tr (M²)` via `2 * det M = (tr M)² - tr (M²)`. -/
theorem two_mul_det_eq_trace_sq_sub_trace_sq (M : Matrix (Fin 2) (Fin 2) K) :
    2 * M.det = M.trace ^ 2 - (M ^ 2).trace := by
  simp [sq, Matrix.det_fin_two, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end PoincareDetAndCayleyHamilton

section Semisimplification

/-- Over `PadicAlgCl ℓ`, every continuous 2-dimensional representation `ρ : Γ →* GL (Fin 2) (PadicAlgCl ℓ)`
admits a continuous semisimplification `ρss` (`New.IsTraceNondeg ρss`) with identical `trace`,
`det`, and `charpoly` everywhere, and `∀ g, ρ g = 1 → ρss g = 1`. -/
theorem exists_semisimplification_fin2 {ℓ : ℕ} [New.ThePrime ℓ]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (ρ : Γ →* GL (Fin 2) (PadicAlgCl ℓ)) (hρ : Continuous ρ) :
    ∃ ρss : Γ →* GL (Fin 2) (PadicAlgCl ℓ),
      Continuous ρss ∧
      New.IsTraceNondeg ρss ∧
      (∀ g : Γ, (ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace =
        (ρ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace) ∧
      (∀ g : Γ, (ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
        (ρ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det) ∧
      (∀ g : Γ, (ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).charpoly =
        (ρ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).charpoly) ∧
      (∀ g : Γ, ρ g = 1 → ρss g = 1) := by
  obtain ⟨ρss, hnondeg, htr⟩ :=
    New.exists_rep_of_trace_identities (n := Fin 2) (k := PadicAlgCl ℓ)
      (T := fun g ↦ (ρ g).val.trace) fun B hB ↦ hB ρ
  have htr_cont : Continuous fun g : Γ ↦ (ρss g).val.trace := by
    have hfun : (fun g : Γ ↦ (ρss g).val.trace) = fun g : Γ ↦ (ρ g).val.trace := funext htr
    rw [hfun]
    have hval : Continuous fun g : Γ ↦ (ρ g).val := Units.continuous_val.comp hρ
    fun_prop
  have hdet (g : Γ) : (ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
      (ρ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : PadicAlgCl ℓ) ≠ 0)
    rw [two_mul_det_eq_trace_sq_sub_trace_sq, two_mul_det_eq_trace_sq_sub_trace_sq, htr g]
    have hsq : ((ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) ^ 2).trace =
        ((ρ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) ^ 2).trace := by
      have h1 : ((ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) ^ 2) =
          (ρss (g ^ 2) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := by
        simp [sq, ← Units.val_mul, ← map_mul]
      have h2 : ((ρ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) ^ 2) =
          (ρ (g ^ 2) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := by
        simp [sq, ← Units.val_mul, ← map_mul]
      rw [h1, h2, htr (g ^ 2)]
    rw [hsq]
  have hcp (g : Γ) : (ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).charpoly =
      (ρ g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).charpoly := by
    rw [matrix_fin2_charpoly_eq, matrix_fin2_charpoly_eq, htr g, hdet g]
  refine ⟨ρss, hnondeg.continuous_of_trace htr_cont, hnondeg, htr, hdet, hcp, fun g hg ↦ ?_⟩
  have hmem : (ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) - 1 ∈
      Submodule.span (PadicAlgCl ℓ)
        (Set.range fun h : Γ ↦ (ρss h : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) :=
    Submodule.sub_mem _ (Submodule.subset_span ⟨g, rfl⟩) (Submodule.subset_span ⟨1, by simp⟩)
  have hzero : ((ρss g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) - 1) = 0 := by
    refine hnondeg _ hmem fun h ↦ ?_
    rw [sub_mul, one_mul, Matrix.trace_sub, ← Units.val_mul, ← map_mul, htr (g * h), htr h,
      map_mul, hg, one_mul, sub_self]
  exact Units.ext (sub_eq_zero.mp hzero)

end Semisimplification

end Lib.HilbertGalois.Carayol
