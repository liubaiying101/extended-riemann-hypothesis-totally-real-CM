module

public import Lib.HilbertModularForms.Silliman.Theta.DiamondModOne
public import Lib.HilbertModularForms.Silliman.Theta.ThetaFourierCoeff
public import Lib.TateThesis.Adele.Topology
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
import Lib.HilbertModularForms.Silliman.Theta.WeilFiniteStabilizer
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Adelic Theta Decomposition and `componentRep`-Conjugated Stabilizers

Shared infrastructure for `DiamondThetaQExp` and `IwasawaAndCusps`:
1. Determinant/ideal/Haar helpers (`toFractionalIdeal_det_K1`, `distribHaarChar_finite_eq_inv_absNorm`,
   `Q_E8_mem_finiteAdelicIdeal_of_mem_L_adelic`, `slash_4_diagGLF`).
2. `thetaForm_apply_decomp`: global adelic decomposition of `thetaForm P z g`.
3. `stabilizer_conj_L_adelic`: `(componentRep P cl') * SL₂(Ô) * (componentRep P cl')⁻¹` fixes
   `1_{L_{t_{cl'}}}`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Theta

section Helpers

variable {F : Type} [Field F] [NumberField F]

lemma toFractionalIdeal_det_K1 {𝔫 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : u ∈ K1 𝔫) : toFractionalIdeal u.det = 1 := by
  rw [← MonoidHom.mem_ker, ker_toFractionalIdeal, mem_integralUnits_iff_val_mem_and_inv_mem]
  have h1 : ∀ M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      (∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F) →
      (M.det : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := fun M hM ↦ by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hM 0 0) (hM 1 1))
      (Subalgebra.mul_mem _ (hM 0 1) (hM 1 0))
  exact ⟨h1 u (mem_level1_iff.mp hu).1,
    by simpa using h1 u⁻¹ (mem_level1_iff.mp (inv_mem hu)).1⟩

lemma coe_mem_finiteAdelicIdeal (x : 𝔸ᶠ[𝓞 F, F]ˣ) :
    (x : 𝔸ᶠ[𝓞 F, F]) ∈ finiteAdelicIdeal (toFractionalIdeal x) := by
  rw [mem_finiteAdelicIdeal_iff x rfl, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact Subalgebra.one_mem _

lemma absNorm_toFractionalIdeal_pos (x : 𝔸ᶠ[𝓞 F, F]ˣ) :
    (0 : ℝ) < FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) := by
  exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))

lemma distribHaarChar_finite_eq_inv_absNorm (x : 𝔸ᶠ[𝓞 F, F]ˣ) :
    (distribHaarChar 𝔸ᶠ[𝓞 F, F] x : ℝ) =
      ((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ)⁻¹ := by
  have h2 := finiteAdeleHaar_real_finiteAdelicIdeal (K := F) (toFractionalIdeal x)
  rw [MeasureTheory.measureReal_def, finiteAdeleHaar_finiteAdelicIdeal x, ENNReal.coe_toReal] at h2
  exact h2

lemma diagEmb_det_eq (γ : GL (Fin 2) F) :
    (diagEmb γ).det = unitEmbedding (𝓞 F) F γ.det := by
  apply Units.ext
  change ((Matrix.GeneralLinearGroup.map (algebraMap F 𝔸ᶠ[𝓞 F, F]) γ :
    Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])).det = algebraMap F 𝔸ᶠ[𝓞 F, F] γ.det
  exact (RingHom.map_det (algebraMap F 𝔸ᶠ[𝓞 F, F]) γ.1).symm

lemma componentRep_det_eq (P : PolarizationData F) (cl : NarrowClassGroup F) :
    (componentRep P cl).det = P.ϖ cl := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  simp [componentRep, diagGL]

lemma scalarGL_det_eq (x : 𝔸ᶠ[𝓞 F, F]ˣ) : (scalarGL x).det = x ^ 2 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Units.val_pow_eq_pow_val, sq]
  simp [scalarGL, Matrix.GeneralLinearGroup.scalar]

lemma absNorm_principal_eq (a : Fˣ) :
    (FractionalIdeal.absNorm (toPrincipalIdeal (𝓞 F) F a : FractionalIdeal (𝓞 F)⁰ F) : ℝ) =
      |(Algebra.norm ℚ (a : F) : ℝ)| := by
  rw [coe_toPrincipalIdeal, FractionalIdeal.absNorm_span_singleton]
  simp

lemma Q_E8_smul_adele (a : 𝔸ᶠ[𝓞 F, F]) (x : Fin 8 → 𝔸ᶠ[𝓞 F, F]) :
    Q_E8 (a • x) = a ^ 2 * Q_E8 x := by
  simp only [Q_E8, Pi.smul_apply, smul_eq_mul]
  have hs : ∑ i : Fin 8, (a * x i) ^ 2 = a ^ 2 * ∑ i : Fin 8, x i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]; ring

lemma Q_E8_diag8_eq (x : Fin 8 → F) :
    Q_E8 (diag8 x) = algebraMap F 𝔸ᶠ[𝓞 F, F] (Q_E8 x) := by
  simp only [Q_E8, diag8, map_sub, map_sum, map_pow, map_add, map_mul]

lemma Q_E8_mem_finiteAdelicIdeal_of_mem_L_adelic (t : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {z : Fin 8 → 𝔸ᶠ[𝓞 F, F]} (hz : z ∈ L_adelic t) :
    Q_E8 z ∈ finiteAdelicIdeal t := by
  let a := splitA t
  let b := splitB t
  have hsplit : a * (a * b) = t := by
    have hs := split_eq t
    calc a * (a * b) = a ^ 2 * b := by rw [sq, mul_assoc]
      _ = t := hs
  let y := (U_adelic_GL_A (F := F))⁻¹.val.mulVec z
  have hyz : (U_adelic_GL_A (F := F)).val.mulVec y = z := by
    dsimp [y]; rw [Matrix.mulVec_mulVec, (U_adelic_GL_A (F := F)).mul_inv, Matrix.one_mulVec]
  have hy1 : ∀ j : Fin 4, (split8 y).1 j ∈ finiteAdelicIdeal a := fun j ↦ by
    simpa [split8, y, a] using hz.1 j
  have hy2 : ∀ j : Fin 4, (split8 y).2 j ∈ finiteAdelicIdeal (a * b) := fun j ↦ by
    have h4 : ¬ (Fin.natAdd 4 j).1 < 4 := by simp [Fin.natAdd]
    simpa [split8, h4, y, a, b] using hz.2 j
  have hQ : Q_E8 z = dot4 (split8 y).1 (split8 y).2 := by
    rw [← hyz, ← join8_split8 y, Q_E8_mulVec_U_join8]; simp [join8_split8]
  rw [hQ, ← hsplit]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact mul_mem_finiteAdelicIdeal (hy1 j) (hy2 j)

lemma slash_4_diagGLF {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (d : Fˣ) (_hd : NumberField.IsTotallyPositive (d : F))
    (f : HilbertHalfSpace F → ℂ) (z : HilbertHalfSpace F) :
    slash 4 (diagGLF d 1) f z =
      ((|(Algebra.norm ℚ (d : F) : ℝ)| ^ (2 : ℕ) : ℝ) : ℂ) * f (diagGLF d 1 • z) := by
  have hd_det : ((diagGLF d (1 : Fˣ)).det : F) = (d : F) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGLF]
  have hden : ∀ w : InfinitePlace F,
      UpperHalfPlane.denom (toGLReal w (diagGLF d 1)) (z w) = 1 := fun w ↦ by
    rw [UpperHalfPlane.denom]; simp [toGLReal, diagGLF]
  simp only [slash, automorphyFactor, detNormFactor, hd_det, hden, one_zpow, Finset.prod_const_one,
    mul_one]
  congr 1
  rw [← Real.rpow_natCast, show (4 : ℤ) / (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]

lemma componentRep_val_eq (P : PolarizationData F) (cl : NarrowClassGroup F) :
    ((componentRep P cl : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![(P.ϖ cl : 𝔸ᶠ[𝓞 F, F]), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [componentRep, diagGL]

lemma componentRep_inv_val_eq (P : PolarizationData F) (cl : NarrowClassGroup F) :
    (((componentRep P cl)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![(((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), 0; 0, 1] := by
  have hinv : (componentRep P cl)⁻¹ = diagGL (P.ϖ cl)⁻¹ 1 := by
    apply inv_eq_of_mul_eq_one_right
    simp only [componentRep, diagGL, ← map_mul]
    convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2))
    ext i; fin_cases i <;> simp
  rw [hinv]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL]

end Helpers

section Decomposition

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Canonical `SL₂(F)` factor `γ₁ * diagGLF γ₁.det⁻¹ 1` for `γ₁ = diagGLF u 1 * γ⁻¹`. -/
def slPart (u : Fˣ) (γ : GL (Fin 2) F) : Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨((diagGLF u 1 * γ⁻¹) * (diagGLF (diagGLF u 1 * γ⁻¹).det 1)⁻¹).1, by
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul,
      ← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply,
      ← Units.val_mul, map_inv]
    have hdetD : (diagGLF (diagGLF u 1 * γ⁻¹).det (1 : Fˣ)).det = (diagGLF u 1 * γ⁻¹).det := by
      apply Units.ext; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGLF]
    rw [hdetD, mul_inv_cancel, Units.val_one]⟩

private lemma slash_prod_weight {ι : Type*} (s : Finset ι) (k : ι → ℤ) (γ : GL (Fin 2) F)
    (f : ι → HilbertHalfSpace F → ℂ) :
    slash (∑ i ∈ s, k i) γ (fun z ↦ ∏ i ∈ s, f i z) =
      fun z ↦ ∏ i ∈ s, slash (k i) γ (f i) z := by
  induction s using Finset.induction_on with
  | empty => ext z; simp [slash, automorphyFactor, detNormFactor]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rw [slash_add_weight (k a) (∑ i ∈ s, k i) γ (f a) (fun z ↦ ∏ i ∈ s, f i z), ih]

/-- Global adelic decomposition of `thetaForm P z g` given `g = diagEmb γ * componentRep P cl' * k`. -/
theorem thetaForm_apply_decomp (P : PolarizationData F) {cl' : NarrowClassGroup F}
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hk : k ∈ K1 1)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : g = diagEmb γ * componentRep P cl' * k)
    (z : HilbertHalfSpace F) :
    thetaForm P z g =
      ((((FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          ((thetaWeight F : ℝ) / 2) : ℝ) : ℂ) *
        ∏ i : UPlusQuot F,
          ((|(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ ^ (2 : ℕ) : ℝ) : ℂ) *
            thetaAdelic
              (weilFinite (diagEmbSL (slPart (toFUnit (cosetRep i)) γ))
                ((L_adelic (P.t cl') : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1))
              (diagGLF (diagGLF (toFUnit (cosetRep i)) 1 * γ⁻¹).det 1 • z) := by
  have h1 := apply_eq_slash_inv_component P (thetaForm_mem_ModularForms P) hγ hk hg z
  rw [h1, component_thetaForm]
  have hk0 : (thetaWeight F : ℤ) = ∑ _i : UPlusQuot F, (4 : ℤ) := by
    rw [thetaWeight, Nat.card_eq_fintype_card]; simp [mul_comm]
  have hsc : slash (thetaWeight F) γ⁻¹ (thetaScaled P cl') z =
      ((((FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          ((thetaWeight F : ℝ) / 2) : ℝ) : ℂ) *
        slash (thetaWeight F) γ⁻¹ (thetaUnscaled P cl') z := by
    simp [thetaScaled, slash]; ring
  rw [hsc]; congr 1
  have hprod : slash (thetaWeight F) γ⁻¹ (thetaUnscaled P cl') z =
      ∏ i : UPlusQuot F, slash 4 γ⁻¹ (thetaTwist P cl' (cosetRep i)) z := by
    have hun : thetaUnscaled P cl' = fun w ↦ ∏ i : UPlusQuot F, thetaTwist P cl' (cosetRep i) w := rfl
    rw [hk0, hun, slash_prod_weight Finset.univ (fun _ ↦ 4) γ⁻¹]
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
  rw [thetaTwist, ← slash_mul 4 (diag_toFUnit_mem_GL2Plus _) (inv_mem hγ), hrel,
    slash_mul 4 hs_i_pos hD_pos, thetaComponent,
    slash_4_thetaAdelic (L_adelic_indicator_mem_TestFn (P.t cl')) s_i,
    slash_4_diagGLF d_i hd_i_pos]
  have hnorm_d : |(Algebra.norm ℚ (d_i : F) : ℝ)| = |(Algebra.norm ℚ (γ.det : F) : ℝ)|⁻¹ := by
    have hd_val : (d_i : F) = (u_i : F) * (γ.det⁻¹ : Fˣ) := by
      dsimp only [d_i, γ_i]; rw [map_mul, Units.val_mul]; congr 1
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; simp [diagGLF]
    rw [hd_val, map_mul, Rat.cast_mul, abs_mul, norm_toFUnit (cosetRep i), Rat.cast_one,
      abs_one, one_mul]
    have hinv : Algebra.norm ℚ ((γ.det⁻¹ : Fˣ) : F) = (Algebra.norm ℚ (γ.det : F))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ γ.det.ne_zero, map_one])
    rw [hinv, Rat.cast_inv, abs_inv]
  have hdet_eq : (Matrix.SpecialLinearGroup.toGL s_i * diagGLF d_i 1).det = d_i := by
    rw [← hrel]
  rw [hnorm_d, hdet_eq]

omit [NumberField.IsTotallyReal F] in
lemma stabilizer_conj_L_adelic (P : PolarizationData F) (cl' : NarrowClassGroup F)
    (u : Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hu : ∀ i j, u.1 i j ∈ integralAdeles (𝓞 F) F) :
    weilFinite
        (⟨(componentRep P cl').1 * u.1 * (componentRep P cl')⁻¹.1, by
          rw [Matrix.det_mul, Matrix.det_mul, u.2, mul_one, ← Matrix.det_mul,
            ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]⟩ :
          Matrix.SpecialLinearGroup (Fin 2) 𝔸ᶠ[𝓞 F, F])
        ((L_adelic (P.t cl') : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1) =
      ((L_adelic (P.t cl') : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1) := by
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
  refine weilFinite_stabilize_L_adelic (P.t cl') g ?_ ?_ ?_ ?_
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

end Lib.HilbertModularForms.Silliman.Theta
