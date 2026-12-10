module

public import Lib.HilbertGalois.Carayol.CarayolPELDatum
public import Lib.HilbertGalois.Carayol.ImaginaryQuadSplit
import Lib.HilbertGalois.Carayol.CarayolHermitianVPlusAux
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Orthogonal `F`-Basis and Gram Determinant on `V⁺ ⊆ B`

Using the orthogonal `F`-basis `(e₀, e₁, e₂, e₃)` of `V⁺` from `carayol_hermitian_vplus_basis`,
proves that the Gram determinant `∏ d_i` is a square in `E = cmCompositum F d`.
-/

@[expose] public section

noncomputable section

open NumberField Matrix
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section VPlusGram

theorem carayol_hermitian_vplus_gram {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)]
    {β : (carayolAlg D (cmCompositum F d))ˣ} {u₀ : (cmCompositum F d)ˣ}
    (hu₀ : u₀.val * star u₀.val = quatNrd β.val)
    (hβ : carayolStar β.val = β.val) :
    ∃ (e : Fin 4 → carayolAlg D (cmCompositum F d)) (d_c : Fin 4 → Fˣ) (tE : (cmCompositum F d)ˣ),
      (∀ (x₀ x₁ x₂ x₃ : F),
        let x : carayolAlg D (cmCompositum F d) :=
          algebraMap F (cmCompositum F d) x₀ • e 0 +
          algebraMap F (cmCompositum F d) x₁ • e 1 +
          algebraMap F (cmCompositum F d) x₂ • e 2 +
          algebraMap F (cmCompositum F d) x₃ • e 3
        x * carayolStar x =
          algebraMap F (cmCompositum F d)
            (d_c 0 * x₀ ^ 2 + d_c 1 * x₁ ^ 2 + d_c 2 * x₂ ^ 2 + d_c 3 * x₃ ^ 2) • β.val) ∧
      (algebraMap F (cmCompositum F d) (d_c 0 * d_c 1 * d_c 2 * d_c 3) = tE.val ^ 2) := by
  classical
  obtain ⟨e, d_c, hlinE, hmul, -, hBE⟩ := carayol_hermitian_vplus_basis d hu₀ hβ
  let b_E : Module.Basis (Fin 4) (cmCompositum F d) (carayolAlg D (cmCompositum F d)) :=
    Module.Basis.mk hlinE (hlinE.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, carayolAlg_finrank_over_E])).ge
  let v_std : Fin 4 → carayolAlg D (cmCompositum F d) :=
    ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have hlin_std : LinearIndependent (cmCompositum F d) v_std :=
    Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
      have hsum : ∑ j : Fin 4, c j • v_std j = ⟨c 0, c 1, c 2, c 3⟩ := by
        rw [Fin.sum_univ_four]
        exact QuaternionAlgebra.ext (by simp [v_std]) (by simp [v_std])
          (by simp [v_std]) (by simp [v_std])
      rw [hsum] at hc
      fin_cases i <;> [exact congrArg QuaternionAlgebra.re hc; exact congrArg QuaternionAlgebra.imI hc;
        exact congrArg QuaternionAlgebra.imJ hc; exact congrArg QuaternionAlgebra.imK hc]
  let b_std : Module.Basis (Fin 4) (cmCompositum F d) (carayolAlg D (cmCompositum F d)) :=
    Module.Basis.mk hlin_std (hlin_std.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, carayolAlg_finrank_over_E])).ge
  have hstar_smul (c : cmCompositum F d) (x : carayolAlg D (cmCompositum F d)) :
      star (c • x) = c • star x := by
    rcases x with ⟨_, _, _, _⟩; exact QuaternionAlgebra.ext (by simp) (by simp) (by simp) (by simp)
  let G₀ : carayolAlg D (cmCompositum F d) →ₗ[cmCompositum F d]
      carayolAlg D (cmCompositum F d) →ₗ[cmCompositum F d] cmCompositum F d :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (star u₀.val)⁻¹ * quatTrd (x * star y) / 2
          map_add' := fun y₁ y₂ ↦ by rw [star_add, mul_add, map_add]; ring
          map_smul' := fun c y ↦ by rw [hstar_smul, mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun x₁ x₂ ↦ by
        ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul, map_add]; ring_nf
      map_smul' := fun c x ↦ by
        ext y; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_mul_assoc,
          map_smul, smul_eq_mul, RingHom.id_apply]; ring_nf }
  let M₀ : Matrix (Fin 4) (Fin 4) (cmCompositum F d) := Matrix.of fun i j ↦ G₀ (b_std i) (b_std j)
  let M₁ : Matrix (Fin 4) (Fin 4) (cmCompositum F d) := Matrix.of fun i j ↦ G₀ (b_E i) (b_E j)
  let C : Matrix (Fin 4) (Fin 4) (cmCompositum F d) := Matrix.of fun i j ↦ b_std.repr (b_E j) i
  have hC_ne : C.det ≠ 0 := by
    let P : Matrix (Fin 4) (Fin 4) (cmCompositum F d) := Matrix.of fun i j ↦ b_E.repr (b_std j) i
    have hCP : C * P = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [C, P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hrepr : b_std.repr (∑ k : Fin 4, b_E.repr (b_std j) k • b_E k) i = b_std.repr (b_std j) i :=
        congrArg (fun z ↦ b_std.repr z i) (b_E.sum_repr (b_std j))
      rw [map_sum] at hrepr
      have hsum : ∑ k : Fin 4, b_E.repr (b_std j) k * b_std.repr (b_E k) i = b_std.repr (b_std j) i := by
        simpa [map_smul, smul_eq_mul] using hrepr
      rw [b_std.repr_self, Finsupp.single_apply] at hsum
      rw [Finset.sum_congr rfl (fun k _ ↦ mul_comm (b_std.repr (b_E k) i) (b_E.repr (b_std j) k)), hsum]
      simp [eq_comm]
    intro h0; have h1 := congrArg Matrix.det hCP
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; exact zero_ne_one h1
  have hM_eq : M₁ = Cᵀ * M₀ * C := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [M₁, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    calc G₀ (b_E i) (b_E j)
        = G₀ (∑ k : Fin 4, C k i • b_std k) (∑ l : Fin 4, C l j • b_std l) :=
          congrArg₂ (fun x y ↦ G₀ x y) (b_std.sum_repr (b_E i)).symm (b_std.sum_repr (b_E j)).symm
      _ = ∑ l : Fin 4, C l j * ∑ k : Fin 4, C k i * M₀ k l := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, M₀, Matrix.of_apply]
      _ = ∑ l : Fin 4, (∑ k : Fin 4, C k i * M₀ k l) * C l j :=
          Finset.sum_congr rfl fun l _ ↦ mul_comm (C l j) _
  have hb_std (i : Fin 4) : b_std i = v_std i := by simp [b_std]
  have hb_E (i : Fin 4) : b_E i = e i := by simp [b_E]
  have hM0_diag : M₀ = Matrix.diagonal (fun i ↦ (star u₀.val)⁻¹ *
      ![1, -algebraMap F (cmCompositum F d) D.a, -algebraMap F (cmCompositum F d) D.b,
        algebraMap F (cmCompositum F d) (D.a * D.b)] i) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [M₀, G₀, hb_std, v_std, quatTrd] <;> field_simp [star_ne_zero.mpr u₀.ne_zero]
  have hM1_diag : M₁ = Matrix.diagonal (fun i ↦ algebraMap F (cmCompositum F d) (d_c i)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [M₁, Matrix.of_apply, Matrix.diagonal_apply, hb_E]; exact hBE i j
  let tE_val : cmCompositum F d := C.det * ((star u₀.val)⁻¹) ^ 2 * algebraMap F (cmCompositum F d) (D.a * D.b)
  have htE_ne : tE_val ≠ 0 := mul_ne_zero (mul_ne_zero hC_ne (pow_ne_zero 2 (inv_ne_zero (star_ne_zero.mpr u₀.ne_zero))))
    ((map_ne_zero_iff _ (algebraMap F (cmCompositum F d)).injective).mpr (mul_ne_zero D.ha D.hb))
  refine ⟨e, d_c, Units.mk0 tE_val htE_ne, hmul, ?_⟩
  have h1 := congrArg Matrix.det hM_eq
  rw [hM1_diag, hM0_diag, Matrix.det_diagonal, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, Fin.prod_univ_four, Fin.prod_univ_four] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul] at h1
  change algebraMap F (cmCompositum F d) (d_c 0 * d_c 1 * d_c 2 * d_c 3) = tE_val ^ 2
  dsimp [tE_val]; simp only [map_mul] at h1 ⊢; linear_combination h1

end VPlusGram

end Lib.HilbertGalois.Carayol
