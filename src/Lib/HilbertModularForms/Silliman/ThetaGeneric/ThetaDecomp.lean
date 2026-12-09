module

public import Lib.HilbertModularForms.Silliman.Theta.DiamondModOne
public import Lib.HilbertModularForms.Silliman.Theta.ThetaDecomp
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaUnitProduct
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.WeilFinite
import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesTransform
import Lib.HilbertModularForms.Silliman.ThetaGeneric.WeilFiniteStabilizer
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Adelic Theta Decomposition and `componentRep`-Conjugated Stabilizers for `ThetaLatticeData`

1. `slash_m_diagGLF`: diagonal slash scaling with `|(norm d : ℝ)|^(m / 2)`.
2. `thetaForm_apply_decomp`: global adelic decomposition of `thetaForm D P z g`.
3. `stabilizer_conj_L_adelic`: `(componentRep P cl') * SL₂(Ô) * (componentRep P cl')⁻¹` fixes
   `1_{L_adelic D (P.t cl')}`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (UPlusQuot toFUnit cosetRep norm_toFUnit
  diag_toFUnit_mem_GL2Plus diagEmbSL slPart componentRep_val_eq
  componentRep_inv_val_eq)

section Decomposition

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma slash_m_diagGLF {m p : ℕ} (D : ThetaLatticeData m p F) (d : Fˣ)
    (_hd : NumberField.IsTotallyPositive (d : F)) (f : HilbertHalfSpace F → ℂ)
    (z : HilbertHalfSpace F) :
    slash (m : ℤ) (diagGLF d 1) f z =
      ((|(Algebra.norm ℚ (d : F) : ℝ)| ^ (m / 2 : ℕ) : ℝ) : ℂ) * f (diagGLF d 1 • z) := by
  have hd_det : ((diagGLF d (1 : Fˣ)).det : F) = (d : F) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGLF]
  have hden : ∀ w : InfinitePlace F,
      UpperHalfPlane.denom (toGLReal w (diagGLF d 1)) (z w) = 1 := fun w ↦ by
    rw [UpperHalfPlane.denom]; simp [toGLReal, diagGLF]
  simp only [slash, automorphyFactor, detNormFactor, hd_det, hden, one_zpow, Finset.prod_const_one,
    mul_one]
  congr 1
  have hm2 : ((m : ℤ) : ℝ) / (2 : ℝ) = ((m / 2 : ℕ) : ℝ) := by
    obtain ⟨r, hr⟩ := D.hm_even
    have hr2 : m / 2 = r := by omega
    rw [hr2, Int.cast_natCast, show m = 2 * r by omega]
    push_cast; ring
  rw [hm2, Real.rpow_natCast]

private lemma slash_prod_weight {ι : Type*} (s : Finset ι) (k : ι → ℤ) (γ : GL (Fin 2) F)
    (f : ι → HilbertHalfSpace F → ℂ) :
    slash (∑ i ∈ s, k i) γ (fun z ↦ ∏ i ∈ s, f i z) =
      fun z ↦ ∏ i ∈ s, slash (k i) γ (f i) z := by
  induction s using Finset.induction_on with
  | empty => ext z; simp [slash, automorphyFactor, detNormFactor]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rw [slash_add_weight (k a) (∑ i ∈ s, k i) γ (f a) (fun z ↦ ∏ i ∈ s, f i z), ih]

/-- Global adelic decomposition of `thetaForm D P z g` given `g = diagEmb γ * componentRep P cl' * k`. -/
theorem thetaForm_apply_decomp {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    {cl' : NarrowClassGroup F} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hk : k ∈ K1 1) {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hg : g = diagEmb γ * componentRep P cl' * k) (z : HilbertHalfSpace F) :
    thetaForm D P z g =
      ((((FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) *
        ∏ i : UPlusQuot F,
          ((|(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ (m / 2 : ℕ) : ℝ) : ℂ) *
            thetaAdelic D
              (weilFinite D (diagEmbSL (slPart (toFUnit (cosetRep i)) γ))
                ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1))
              (diagGLF (diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det 1 • z) := by
  have h1 := apply_eq_slash_inv_component P (thetaForm_mem_ModularForms D P) hγ hk hg z
  rw [h1, component_thetaForm]
  have hk0 : (thetaWeight D : ℤ) = ∑ _i : UPlusQuot F, (m : ℤ) := by
    rw [thetaWeight, Nat.card_eq_fintype_card]; simp [mul_comm]
  have hsc : slash (thetaWeight D) γ⁻¹ (thetaScaled D P cl') z =
      ((((FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          ((thetaWeight D : ℝ) / 2) : ℝ) : ℂ) *
        slash (thetaWeight D) γ⁻¹ (thetaUnscaled D P cl') z := by
    simp [thetaScaled, slash]; ring
  rw [hsc]; congr 1
  have hprod : slash (thetaWeight D) γ⁻¹ (thetaUnscaled D P cl') z =
      ∏ i : UPlusQuot F, slash (m : ℤ) γ⁻¹ (thetaTwist D P cl' (cosetRep i)) z := by
    have hun : thetaUnscaled D P cl' =
        fun w ↦ ∏ i : UPlusQuot F, thetaTwist D P cl' (cosetRep i) w := rfl
    rw [hk0, hun, slash_prod_weight Finset.univ (fun _ ↦ (m : ℤ)) γ⁻¹]
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let u_i := toFUnit (cosetRep i)
  let γ_i := diagGLF u_i 1 * γ⁻¹
  have hγ_i_pos : γ_i ∈ GL2Plus F := mul_mem (diag_toFUnit_mem_GL2Plus _) (inv_mem hγ)
  let d_i : Fˣ := γ_i.det
  have hd_i_pos : NumberField.IsTotallyPositive (d_i : F) := by rwa [← mem_GL2Plus_iff]
  have hD_pos : diagGLF d_i 1 ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    simpa [diagGLF] using hd_i_pos
  let s_i := slPart u_i γ
  have hs_i_pos : (s_i : GL (Fin 2) F) ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]; convert NumberField.isTotallyPositive_one; exact s_i.2
  have hrel : diagGLF u_i 1 * γ⁻¹ = (s_i : GL (Fin 2) F) * diagGLF d_i 1 := by
    apply Units.ext; change γ_i.1 = (γ_i * (diagGLF d_i 1)⁻¹).1 * (diagGLF d_i 1).1
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [thetaTwist, ← slash_mul (m : ℤ) (diag_toFUnit_mem_GL2Plus _) (inv_mem hγ), hrel,
    slash_mul (m : ℤ) hs_i_pos hD_pos, thetaComponent,
    slash_m_thetaAdelic D (L_adelic_indicator_mem_TestFn D (P.t cl')) s_i,
    slash_m_diagGLF D d_i hd_i_pos]
  have hnorm_d : |(Algebra.norm ℚ (d_i : F) : ℝ)| = |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ := by
    have hd_val : (d_i : F) = (u_i : F) * (γ.det⁻¹ : Fˣ) := by
      dsimp only [d_i, γ_i]; rw [map_mul, Units.val_mul]; congr 1
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGLF]
    rw [hd_val, map_mul, Rat.cast_mul, abs_mul, norm_toFUnit (cosetRep i), Rat.cast_one,
      abs_one, one_mul]
    have hinv : Algebra.norm ℚ ((γ.det⁻¹ : Fˣ) : F) = (Algebra.norm ℚ (γ.det : F))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [← map_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ γ.det.ne_zero, map_one])
    rw [hinv, Rat.cast_inv, abs_inv]
  have hdet_eq : (Matrix.SpecialLinearGroup.toGL s_i * diagGLF d_i 1).det = d_i := by
    rw [← hrel]
  rw [hnorm_d, hdet_eq]

omit [NumberField.IsTotallyReal F] in
lemma stabilizer_conj_L_adelic {m p : ℕ} (D : ThetaLatticeData m p F) (P : PolarizationData F)
    (cl' : NarrowClassGroup F) (u : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hu : ∀ i j, u.1 i j ∈ integralAdeles (𝓞 F) F) :
    weilFinite D
        (⟨(componentRep P cl').1 * u.1 * (componentRep P cl')⁻¹.1, by
          rw [Matrix.det_mul, Matrix.det_mul, u.2, mul_one, ← Matrix.det_mul,
            ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]⟩ :
          Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
        ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1) =
      ((L_adelic D (P.t cl') : Set (Fin (m + m) → 𝔸ᶠ[𝓞 F, F])).indicator 1) := by
  let g : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F] :=
    ⟨(componentRep P cl').1 * u.1 * (componentRep P cl')⁻¹.1, by
      rw [Matrix.det_mul, Matrix.det_mul, u.2, mul_one, ← Matrix.det_mul,
        ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]⟩
  have hper_eq : toFractionalIdeal (P.ϖ cl') =
      (Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
        (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) * (P.t cl')⁻¹ := by
    apply Units.ext
    rw [P.toFractionalIdeal_ϖ, Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val,
      TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, mul_comm]
  refine weilFinite_stabilize_L_adelic D (P.t cl') g ?_ ?_ ?_ ?_
  · have h00 : g.1 0 0 = u.1 0 0 := by
      change ((componentRep P cl').1 * u.1 * (componentRep P cl')⁻¹.1) 0 0 = u.1 0 0
      rw [componentRep_val_eq, componentRep_inv_val_eq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp [mul_comm _ (u.1 0 0)]
    rw [h00]; exact hu 0 0
  · have h01 : g.1 0 1 = (P.ϖ cl' : 𝔸ᶠ[𝓞 F, F]) * u.1 0 1 := by
      change ((componentRep P cl').1 * u.1 * (componentRep P cl')⁻¹.1) 0 1 = _
      rw [componentRep_val_eq, componentRep_inv_val_eq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp
    rw [h01, ← hper_eq, ← mul_one (toFractionalIdeal (P.ϖ cl'))]
    exact mul_mem_finiteAdelicIdeal (coe_mem_finiteAdelicIdeal (P.ϖ cl'))
      (mem_finiteAdelicIdeal_one.mpr (hu 0 1))
  · have h10 : g.1 1 0 = (((P.ϖ cl')⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * u.1 1 0 := by
      change ((componentRep P cl').1 * u.1 * (componentRep P cl')⁻¹.1) 1 0 = _
      rw [componentRep_val_eq, componentRep_inv_val_eq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp [mul_comm]
    rw [h10, ← hper_eq, ← map_inv, ← mul_one (toFractionalIdeal (P.ϖ cl')⁻¹)]
    exact mul_mem_finiteAdelicIdeal (coe_mem_finiteAdelicIdeal (P.ϖ cl')⁻¹)
      (mem_finiteAdelicIdeal_one.mpr (hu 1 0))
  · have h11 : g.1 1 1 = u.1 1 1 := by
      change ((componentRep P cl').1 * u.1 * (componentRep P cl')⁻¹.1) 1 1 = u.1 1 1
      rw [componentRep_val_eq, componentRep_inv_val_eq, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
      simp
    rw [h11]; exact hu 1 1

end Decomposition

end Lib.HilbertModularForms.Silliman.ThetaGeneric
