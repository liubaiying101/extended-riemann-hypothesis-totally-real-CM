module

public import Lib.HilbertModularForms.Silliman.Theta.DiamondModOne
public import Lib.HilbertModularForms.Silliman.Theta.DiamondThetaDecomp
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaDecomp
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaUnitProduct
import Lib.Adelic.Adeles.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Diamond Operator Decomposition on `thetaForm D P`

For `ThetaLatticeData` of rank `n = m + m`, defines `scaledL D x t`, proves `σ_mem_scaledL`
(invariance of `scaledL D x t` under `D.σ`), and decomposes `component P cl (diamondAct1 a (thetaForm D P))`
via the global/adelic factorization `componentRep P cl * scalarGL x = diagEmb γ * componentRep P cl' * k`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn UPlusQuot toFUnit cosetRep diagEmbSL
  slDiag slPart distribHaarChar_finite_eq_inv_absNorm diagEmb_det_eq componentRep_val_eq
  componentRep_inv_val_eq diagGL_one_val diagEmb_diagGLF_one_val scalarGL_val diamond_det_relation
  diamond_det_ideal rep1 diamondAct1)

section DiamondDecomp

variable {F : Type} [Field F] [NumberField F]

/-- Multiplication by a finite idele `x` as an `Ô`-linear equivalence on `(Fin (m + m) → 𝔸ᶠ)`. -/
def mulAdelicMap (m : ℕ) (x : 𝔸ᶠ[𝓞 F, F]ˣ) :
    (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) ≃ₗ[integralAdeles (𝓞 F) F] (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) where
  toFun := fun v ↦ (x : 𝔸ᶠ[𝓞 F, F]) • v
  invFun := fun v ↦ ((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • v
  map_add' := fun _ _ ↦ smul_add _ _ _
  map_smul' := fun r v ↦ funext fun j ↦
    mul_left_comm (x : 𝔸ᶠ[𝓞 F, F]) (r : 𝔸ᶠ[𝓞 F, F]) (v j)
  left_inv := fun v ↦ by
    change (x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 • ((x : 𝔸ᶠ[𝓞 F, F]) • v) = v
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  right_inv := fun v ↦ by
    change (x : 𝔸ᶠ[𝓞 F, F]) • ((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 • v) = v
    rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- The shifted `Ô`-lattice `x • L_adelic D t`. -/
def scaledL {m p : ℕ} (D : ThetaLatticeData m p F) (x : 𝔸ᶠ[𝓞 F, F]ˣ)
    (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Submodule (integralAdeles (𝓞 F) F) (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) :=
  (L_adelic D t).map (mulAdelicMap m x).toLinearMap

lemma mem_scaledL_iff {m p : ℕ} (D : ThetaLatticeData m p F) (x : 𝔸ᶠ[𝓞 F, F]ˣ)
    (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (v : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) :
    v ∈ scaledL D x t ↔ ((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • v ∈ L_adelic D t :=
  ⟨fun ⟨w, hw, hweq⟩ ↦ by
    rw [← hweq]; change ((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • ((x : 𝔸ᶠ[𝓞 F, F]) • w) ∈ L_adelic D t
    rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul],
   fun hw ↦ ⟨((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • v, hw, by
    change (x : 𝔸ᶠ[𝓞 F, F]) • (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • v) = v
    rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]⟩⟩

/-- `D.σ` preserves `scaledL D x t` for every idele `x` and fractional ideal `t`. -/
theorem σ_mem_scaledL {m p : ℕ} (D : ThetaLatticeData m p F) (x : 𝔸ᶠ[𝓞 F, F]ˣ)
    (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {v : Fin (m + m) → 𝔸ᶠ[𝓞 F, F]}
    (hv : v ∈ scaledL D x t) :
    (D.σ.map (Int.castRingHom 𝔸ᶠ[𝓞 F, F])).mulVec v ∈ scaledL D x t := by
  rw [mem_scaledL_iff] at hv ⊢
  rw [← Matrix.mulVec_smul]
  exact σ_mem_L_adelic D t hv

lemma scaledL_indicator_eq {m p : ℕ} (D : ThetaLatticeData m p F) (x : 𝔸ᶠ[𝓞 F, F]ˣ)
    (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (scaledL D x t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator
        (1 : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) =
      fun v ↦ ((L_adelic D t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)
        (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • v) := by
  ext v
  by_cases hv : v ∈ scaledL D x t
  · simp [Set.indicator_of_mem hv, Set.indicator_of_mem ((mem_scaledL_iff D x t v).mp hv)]
  · simp [Set.indicator_of_notMem hv, Set.indicator_of_notMem (mt (mem_scaledL_iff D x t v).mpr hv)]

lemma scaledL_indicator_mem_TestFn {m p : ℕ} (D : ThetaLatticeData m p F) (x : 𝔸ᶠ[𝓞 F, F]ˣ)
    (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (scaledL D x t : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator
        (1 : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ) ∈ TestFn F (m + m) := by
  have hw := weilFinite_mem_TestFn D (slDiag x) (L_adelic_indicator_mem_TestFn D t)
  rw [weilFinite_slDiag D x (L_adelic_indicator_mem_TestFn D t)] at hw
  set cX : ℝ := (distribHaarChar 𝔸ᶠ[𝓞 F, F] x : ℝ)⁻¹ ^ m
  have hcX_pos : 0 < cX := pow_pos (inv_pos.mpr (distribHaarChar_pos (A := 𝔸ᶠ[𝓞 F, F]))) m
  have hcX0 : (cX : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcX_pos.ne'
  have hsm := (TestFn F (m + m)).smul_mem (cX : ℂ)⁻¹ hw
  convert hsm using 1
  ext v; rw [scaledL_indicator_eq]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcX0, one_mul, cX]

section TotallyReal

variable [NumberField.IsTotallyReal F]

theorem diamondAct1_thetaForm_component {m p : ℕ} (D : ThetaLatticeData m p F)
    (P : PolarizationData F) (a : NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰))
    (cl cl' : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hk : k ∈ K1 1)
    (hg : componentRep P cl * scalarGL (primeToIdele (1 : (Ideal (𝓞 F))⁰) (rep1 a)) =
      diagEmb γ * componentRep P cl' * k) :
    component P cl (diamondAct1 a (thetaForm D P)) =
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) •
        fun z ↦ ∏ i : UPlusQuot F,
          thetaAdelic D
            ((scaledL D (primeToIdele 1 (rep1 a)) (P.t cl') :
              Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)
            (diagGLF ((toFUnit (cosetRep i)) * γ.det⁻¹) 1 • z) := by
  let x := primeToIdele (1 : (Ideal (𝓞 F))⁰) (rep1 a)
  have hdet_rel := diamond_det_relation P hg
  have hdet_id := diamond_det_ideal P hk hg
  ext z
  change thetaForm D P z (componentRep P cl * scalarGL x) = _
  rw [thetaForm_apply_decomp D P hγ hk hg z]
  have hterm (i : UPlusQuot F) :
      ((|(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ (m / 2 : ℕ) : ℝ) : ℂ) *
        thetaAdelic D
          (weilFinite D (diagEmbSL (slPart (toFUnit (cosetRep i)) γ))
            ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1))
          (diagGLF (diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det 1 • z) =
      ((((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ m *
          |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ (m / 2 : ℕ) : ℝ) : ℂ) *
        thetaAdelic D ((scaledL D x (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)
          (diagGLF ((toFUnit (cosetRep i)) * γ.det⁻¹) 1 • z) := by
    let u_i := toFUnit (cosetRep i)
    let d_i : Fˣ := (diagGLF u_i 1 * γ⁻¹).det
    have hd_eq : d_i = u_i * γ.det⁻¹ := by
      dsimp only [d_i]; rw [map_mul, map_inv]
      congr 1; apply Units.ext
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGLF]
    let s_i := slPart u_i γ
    let u_sl : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
      ⟨(diagEmb (diagGLF u_i 1) * k *
          diagGL (unitEmbedding (𝓞 F) F u_i⁻¹ * k.det⁻¹) 1).1, by
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
          Matrix.det_mul, Matrix.det_mul, ← Matrix.GeneralLinearGroup.val_det_apply,
          ← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply]
        have hd1 : (diagEmb (diagGLF u_i 1)).det = unitEmbedding (𝓞 F) F u_i := by
          rw [diagEmb_det_eq]; congr 1; apply Units.ext
          rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGLF]
        have hd2 : (diagGL (unitEmbedding (𝓞 F) F u_i⁻¹ * k.det⁻¹) (1 : 𝔸ᶠ[𝓞 F, F]ˣ)).det =
            unitEmbedding (𝓞 F) F u_i⁻¹ * k.det⁻¹ := by
          apply Units.ext; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
          simp [diagGL]
        rw [hd1, hd2, ← Units.val_mul, ← Units.val_mul, map_inv,
          mul_assoc (unitEmbedding (𝓞 F) F u_i), mul_left_comm k.det,
          mul_inv_cancel, mul_one, mul_inv_cancel, Units.val_one]⟩
    have hu_int : ∀ r c, u_sl.1 r c ∈ integralAdeles (𝓞 F) F := by
      have hk_int := (mem_level1_iff.mp hk).1
      have hdet_inv_int : ((k.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
        have hk_inv := (mem_level1_iff.mp (inv_mem hk)).1
        rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
        exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hk_inv 0 0) (hk_inv 1 1))
          (Subalgebra.mul_mem _ (hk_inv 0 1) (hk_inv 1 0))
      have hu_i_int : (unitEmbedding (𝓞 F) F u_i : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
        change algebraMap F 𝔸ᶠ[𝓞 F, F] (u_i : F) ∈ integralAdeles (𝓞 F) F
        rw [algebraMap_mem_integralAdeles_iff]; exact ⟨(cosetRep i).1.1, rfl⟩
      have hu_i_inv_int : (unitEmbedding (𝓞 F) F u_i⁻¹ : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
        change algebraMap F 𝔸ᶠ[𝓞 F, F] (u_i⁻¹ : Fˣ) ∈ integralAdeles (𝓞 F) F
        rw [algebraMap_mem_integralAdeles_iff]; exact ⟨((cosetRep i).1⁻¹ : (𝓞 F)ˣ), rfl⟩
      intro r c
      change (diagEmb (diagGLF u_i (1 : Fˣ)) * k *
        diagGL (unitEmbedding (𝓞 F) F u_i⁻¹ * k.det⁻¹) 1).1 r c ∈ _
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
        diagEmb_diagGLF_one_val, diagGL_one_val]
      match r, c with
      | 0, 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, zero_mul, mul_zero, add_zero]
        simpa only [Units.val_mul] using Subalgebra.mul_mem _
          (Subalgebra.mul_mem _ hu_i_int (hk_int 0 0)) (Subalgebra.mul_mem _ hu_i_inv_int hdet_inv_int)
      | 0, 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_one, zero_mul, mul_zero, zero_add, add_zero]
        exact Subalgebra.mul_mem _ hu_i_int (hk_int 0 1)
      | 1, 0 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul, mul_zero, zero_mul, zero_add, add_zero]
        simpa only [Units.val_mul] using Subalgebra.mul_mem _ (hk_int 1 0)
          (Subalgebra.mul_mem _ hu_i_inv_int hdet_inv_int)
      | 1, 1 =>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_mul, mul_one, mul_zero, zero_mul, zero_add]
        exact hk_int 1 1
    let g_stab : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
      ⟨(componentRep P cl').1 * u_sl.1 * (componentRep P cl')⁻¹.1, by
        rw [Matrix.det_mul, Matrix.det_mul, u_sl.2, mul_one, ← Matrix.det_mul,
          ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]⟩
    have hs_decomp : diagEmbSL s_i = g_stab * slDiag x := by
      apply Subtype.ext
      have hinvγ : diagEmb γ⁻¹ =
          componentRep P cl' * k * (scalarGL x)⁻¹ * (componentRep P cl)⁻¹ := by
        rw [map_inv]; apply inv_eq_of_mul_eq_one_right
        calc diagEmb γ * (componentRep P cl' * k * (scalarGL x)⁻¹ * (componentRep P cl)⁻¹)
            = (diagEmb γ * componentRep P cl' * k) * (scalarGL x)⁻¹ * (componentRep P cl)⁻¹ := by
              simp only [mul_assoc]
          _ = (componentRep P cl * scalarGL x) * (scalarGL x)⁻¹ * (componentRep P cl)⁻¹ := by rw [← hg]
          _ = 1 := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      have h00_rel : ((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * ((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) *
          unitEmbedding (𝓞 F) F d_i⁻¹ * (P.ϖ cl' : 𝔸ᶠ[𝓞 F, F]) =
          unitEmbedding (𝓞 F) F u_i⁻¹ * ((k.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (x : 𝔸ᶠ[𝓞 F, F]) := by
        have h1 : unitEmbedding (𝓞 F) F u_i * unitEmbedding (𝓞 F) F d_i⁻¹ *
            P.ϖ cl' * k.det = P.ϖ cl * x ^ 2 := by
          rw [← map_mul, show u_i * d_i⁻¹ = γ.det from by
            rw [hd_eq, mul_inv_rev, inv_inv, mul_left_comm, mul_inv_cancel, mul_one]]
          exact hdet_rel.symm
        have h1v := congrArg Units.val h1
        simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h1v
        have hinv_all : (((unitEmbedding (𝓞 F) F u_i⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
              unitEmbedding (𝓞 F) F u_i) *
            (((k.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * k.det) = 1 := by
          rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mul,
            ← Units.val_mul, inv_mul_cancel, Units.val_one]
        have hinv_xp : (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * x) *
            (((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * P.ϖ cl) = 1 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
            ← Units.val_mul, inv_mul_cancel, Units.val_one]
        set u' := ((unitEmbedding (𝓞 F) F u_i⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])
        set k' := ((k.det⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])
        set x' := ((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])
        set p' := ((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ)
        calc x' * p' * unitEmbedding (𝓞 F) F d_i⁻¹ * (P.ϖ cl' : 𝔸ᶠ[𝓞 F, F])
            = (x' * p' * unitEmbedding (𝓞 F) F d_i⁻¹ * (P.ϖ cl' : 𝔸ᶠ[𝓞 F, F])) *
                ((u' * unitEmbedding (𝓞 F) F u_i) * (k' * k.det)) := by rw [hinv_all, mul_one]
          _ = (x' * p' * u' * k') * (unitEmbedding (𝓞 F) F u_i * unitEmbedding (𝓞 F) F d_i⁻¹ * P.ϖ cl' * k.det) := by ring
          _ = (x' * p' * u' * k') * (P.ϖ cl * (x * x)) := by rw [h1v]; ring
          _ = (u' * k' * x) * ((x' * x) * (p' * P.ϖ cl)) := by ring
          _ = u' * k' * x := by rw [hinv_xp, mul_one]
      have hmid : ((scalarGL x)⁻¹ * (componentRep P cl)⁻¹ *
          diagEmb (diagGLF d_i 1)⁻¹ * componentRep P cl').1 =
          (diagGL (unitEmbedding (𝓞 F) F u_i⁻¹ * k.det⁻¹) 1).1 * (slDiag x).1 := by
        have h_sc_inv : ((scalarGL x)⁻¹).1 =
            !![((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), 0; 0, ((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])] := by
          have hsc : (scalarGL x)⁻¹ = scalarGL x⁻¹ := by
            apply inv_eq_of_mul_eq_one_right; apply Units.ext
            rw [Matrix.GeneralLinearGroup.coe_mul, scalarGL_val, scalarGL_val]
            refine Matrix.ext fun i1 j1 ↦ ?_; fin_cases i1 <;> fin_cases j1 <;> simp [← Units.val_mul]
          rw [hsc, scalarGL_val]
        have h_d_inv : (diagEmb (diagGLF d_i (1 : Fˣ))⁻¹).1 =
            !![(unitEmbedding (𝓞 F) F d_i⁻¹ : 𝔸ᶠ[𝓞 F, F]), 0; 0, 1] := by
          have hd : (diagGLF d_i (1 : Fˣ))⁻¹ = diagGLF d_i⁻¹ 1 := by
            apply inv_eq_of_mul_eq_one_right; apply Units.ext
            refine Matrix.ext fun i1 j1 ↦ ?_; fin_cases i1 <;> fin_cases j1 <;> simp [diagGLF]
          rw [← map_inv, hd]; exact diagEmb_diagGLF_one_val d_i⁻¹
        have h_sl : (slDiag x).1 =
            !![(x : 𝔸ᶠ[𝓞 F, F]), 0; 0, ((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])] := by
          refine Matrix.ext fun i1 j1 ↦ ?_; fin_cases i1 <;> fin_cases j1 <;> simp [slDiag]
        refine Matrix.ext fun i1 j1 ↦ ?_
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
          Matrix.GeneralLinearGroup.coe_mul, h_sc_inv, componentRep_inv_val_eq, h_d_inv,
          componentRep_val_eq, diagGL_one_val, h_sl]
        match i1, j1 with
        | 0, 0 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, zero_mul, mul_zero, add_zero]
          simpa only [Units.val_mul] using h00_rel
        | 0, 1 | 1, 0 | 1, 1 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
      have hc1 : diagEmb (diagGLF u_i 1) * componentRep P cl' =
          componentRep P cl' * diagEmb (diagGLF u_i 1) := by
        apply Units.ext; refine Matrix.ext fun i1 j1 ↦ ?_
        fin_cases i1 <;> fin_cases j1 <;> simp [diagEmb, diagGLF, componentRep, diagGL, mul_comm]
      have hcomp_sl : ((componentRep P cl')⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).1 * (slDiag x).1 =
          (slDiag x).1 * ((componentRep P cl')⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).1 := by
        refine Matrix.ext fun i1 j1 ↦ ?_
        rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
          componentRep_inv_val_eq]
        fin_cases i1 <;> fin_cases j1 <;> simp [slDiag, mul_comm]
      have hs_eq : (diagEmbSL s_i).1 =
          (diagEmb (diagGLF u_i 1) * diagEmb γ⁻¹ * diagEmb (diagGLF d_i 1)⁻¹).1 := by
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
        change (s_i.1.map (algebraMap F 𝔸ᶠ[𝓞 F, F])) = _
        have hs1 : s_i.1 = (diagGLF u_i 1).1 * (γ⁻¹).1 * ((diagGLF d_i 1)⁻¹).1 := rfl
        rw [hs1, Matrix.map_mul, Matrix.map_mul]; rfl
      rw [hs_eq, hinvγ]
      calc (diagEmb (diagGLF u_i 1) * (componentRep P cl' * k * (scalarGL x)⁻¹ * (componentRep P cl)⁻¹) *
            diagEmb (diagGLF d_i 1)⁻¹).1
          = (diagEmb (diagGLF u_i 1) * componentRep P cl' * k).1 *
              ((scalarGL x)⁻¹ * (componentRep P cl)⁻¹ * diagEmb (diagGLF d_i 1)⁻¹ * componentRep P cl').1 *
              (componentRep P cl')⁻¹.1 := by
              simp only [← Matrix.GeneralLinearGroup.coe_mul, mul_assoc, mul_inv_cancel, mul_one]
        _ = (componentRep P cl').1 * ((diagEmb (diagGLF u_i 1) * k).1 *
              ((diagGL (unitEmbedding (𝓞 F) F u_i⁻¹ * k.det⁻¹) 1).1 * (slDiag x).1)) *
              (componentRep P cl')⁻¹.1 := by
              rw [hc1, hmid]; simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc]
        _ = (componentRep P cl').1 * u_sl.1 * ((slDiag x).1 * (componentRep P cl')⁻¹.1) := by
              simp only [u_sl, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc]
        _ = ((componentRep P cl').1 * u_sl.1 * (componentRep P cl')⁻¹.1) * (slDiag x).1 := by
              rw [← hcomp_sl]; simp only [Matrix.mul_assoc]
    rw [hs_decomp, weilFinite_mul D _ _ (L_adelic_indicator_mem_TestFn D (P.t cl')),
      stabilizer_conj_L_adelic D P cl' u_sl hu_int,
      weilFinite_slDiag D x (L_adelic_indicator_mem_TestFn D (P.t cl'))]
    have hchar : (distribHaarChar 𝔸ᶠ[𝓞 F, F] x : ℝ)⁻¹ ^ m =
        ((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ m := by
      rw [distribHaarChar_finite_eq_inv_absNorm, inv_inv]
    have hth : thetaAdelic D (fun v ↦
          (((distribHaarChar 𝔸ᶠ[𝓞 F, F] x : ℝ)⁻¹ ^ m : ℝ) : ℂ) *
            ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)
              (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • v)) (diagGLF d_i 1 • z) =
        ((((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^ m :
            ℝ) : ℂ) *
          thetaAdelic D ((scaledL D x (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1)
            (diagGLF d_i 1 • z) := by
      simp only [thetaAdelic, hchar]; simp_rw [← mul_assoc, mul_comm (eF _ _), mul_assoc]
      rw [tsum_mul_left]; congr 1
      exact tsum_congr fun y ↦ by rw [mul_comm, ← congrFun (scaledL_indicator_eq D x (P.t cl'))]
    rw [hth, hd_eq, Complex.ofReal_mul]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul]
  dsimp only [Pi.smul_apply, smul_eq_mul]; congr 2
  have habs : (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
        |(Algebra.norm ℚ (γ.det : F) : ℝ)| =
      (FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ 2 *
        (FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
    have hm := congrArg (fun I : FractionalIdeal (𝓞 F)⁰ F ↦ (FractionalIdeal.absNorm I : ℝ)) hdet_id
    simpa [map_mul, map_pow, coe_toPrincipalIdeal, FractionalIdeal.absNorm_span_singleton] using hm
  have hg_pos : (0 : ℝ) < |(Algebra.norm ℚ (γ.det : F) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero))
  obtain ⟨r, hr⟩ := D.hm_even
  have hr2 : m / 2 = r := by omega
  have hm2r : m = 2 * r := by omega
  have hk_half : (thetaWeight D : ℝ) / 2 = ((r * Fintype.card (UPlusQuot F) : ℕ) : ℝ) := by
    rw [thetaWeight, Nat.card_eq_fintype_card, hm2r]; push_cast; ring
  have hbase : (FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
        ((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ 2 *
          |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹) =
      FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← mul_assoc, mul_comm (FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℝ),
      ← habs, mul_assoc, mul_inv_cancel₀ hg_pos.ne', mul_one]
  have hpow_eq := congrArg (· ^ (r * Fintype.card (UPlusQuot F))) hbase
  rw [mul_pow, mul_pow, ← pow_mul] at hpow_eq
  rw [hk_half, Real.rpow_natCast, Real.rpow_natCast, hr2, hm2r]
  calc ((FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (r * Fintype.card (UPlusQuot F)) *
        (((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            (2 * r) *
          |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ r) ^ Fintype.card (UPlusQuot F)
      = (FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
          (r * Fintype.card (UPlusQuot F)) *
        ((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
            (2 * (r * Fintype.card (UPlusQuot F))) *
          |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ (r * Fintype.card (UPlusQuot F))) := by
          congr 1; rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
    _ = (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^
          (r * Fintype.card (UPlusQuot F)) := hpow_eq

end TotallyReal

end DiamondDecomp

end Lib.HilbertModularForms.Silliman.ThetaGeneric
