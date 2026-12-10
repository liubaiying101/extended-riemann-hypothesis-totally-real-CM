module

public import Lib.HilbertModularForms.Analytic.PolarizationData
public import Lib.HilbertModularForms.Silliman.Theta.ThetaSeriesTransform
public import Lib.HilbertModularForms.Silliman.Theta.ThetaUnitGroup
import Lib.HilbertModularForms.Silliman.Theta.ThetaSeriesLimit
import Lib.HilbertModularForms.Silliman.Theta.WeilFiniteStabilizer
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `U⁺ / U²` Coset Product of `E_8` Theta Series

Defines `thetaComponent P cl`, `thetaTwist P cl ε`, `thetaUnscaled P cl`, and `thetaScaled P cl`,
and proves `Gamma P 1 cl`-invariance, holomorphy, and cusp boundedness for all `γ ∈ GL₂⁺(F)`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Theta

section ThetaProduct

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Unscaled `E_8` theta series `Θ_{L_{t_cl}}(z)` for polarization component `cl`. -/
def thetaComponent (P : PolarizationData F) (cl : NarrowClassGroup F) : HilbertHalfSpace F → ℂ :=
  thetaAdelic ((L_adelic (P.t cl) : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1)

/-- Unit-twisted `E_8` theta series `θ_cl_ε(z) = Θ_{L_{t_cl}} ∣_4 diag(ε, 1) (z)`. -/
def thetaTwist (P : PolarizationData F) (cl : NarrowClassGroup F)
    (ε : NumberField.totallyPositiveIntegerUnits (K := F)) : HilbertHalfSpace F → ℂ :=
  slash 4 (diagGLF (toFUnit ε) 1) (thetaComponent P cl)

omit [NumberField.IsTotallyReal F] in
lemma toFUnit_totallyPositive (ε : NumberField.totallyPositiveIntegerUnits (K := F)) :
    NumberField.IsTotallyPositive (toFUnit ε : F) :=
  NumberField.mem_totallyPositiveIntegerUnits.mp ε.2

omit [NumberField.IsTotallyReal F] in
lemma diag_toFUnit_mem_GL2Plus (ε : NumberField.totallyPositiveIntegerUnits (K := F)) :
    diagGLF (toFUnit ε) 1 ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]
  simpa [diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two] using toFUnit_totallyPositive ε

omit [NumberField.IsTotallyReal F] in
lemma norm_toFUnit (ε : NumberField.totallyPositiveIntegerUnits (K := F)) :
    Algebra.norm ℚ (toFUnit ε : F) = 1 := by
  have h := Units.norm_eq_one_of_isTotallyPositive ε.1 (toFUnit_totallyPositive ε)
  simpa [toFUnit, ← Algebra.coe_norm_int] using h

lemma thetaTwist_apply (P : PolarizationData F) (cl : NarrowClassGroup F)
    (ε : NumberField.totallyPositiveIntegerUnits (K := F)) (z : HilbertHalfSpace F) :
    thetaTwist P cl ε z = thetaComponent P cl (diagGLF (toFUnit ε) 1 • z) := by
  have hdet : (diagGLF (toFUnit ε) 1).det = toFUnit ε := Units.ext <| by simp [diagGLF]
  have hnorm : detNormFactor 4 (diagGLF (toFUnit ε) 1) = 1 := by
    simp [detNormFactor, hdet, norm_toFUnit]
  have hdenom (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w (diagGLF (toFUnit ε) 1)) (z w) = 1 := by
    simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]
  simp [thetaTwist, slash, automorphyFactor, hnorm, hdenom]

omit [NumberField.IsTotallyReal F] in
lemma diagGLF_toFUnit_mul (ε₁ ε₂ : NumberField.totallyPositiveIntegerUnits (K := F)) :
    diagGLF (toFUnit (ε₁ * ε₂)) 1 = diagGLF (toFUnit ε₁) 1 * diagGLF (toFUnit ε₂) 1 := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [diagGLF, toFUnit, Matrix.mul_apply, Fin.sum_univ_two]

lemma thetaComponent_diag_sq (P : PolarizationData F) (cl : NarrowClassGroup F)
    (η : (𝓞 F)ˣ) (w : HilbertHalfSpace F) :
    thetaComponent P cl
        (diagGLF (toFUnit ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩) 1 • w) =
      thetaComponent P cl w := by
  let ηF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom η
  let e : (Fin 8 → F) ≃ (Fin 8 → F) :=
    { toFun := fun x ↦ ((ηF⁻¹ : Fˣ) : F) • x
      invFun := fun x ↦ (ηF : F) • x
      left_inv := fun x ↦ by simp [smul_smul]
      right_inv := fun x ↦ by simp [smul_smul] }
  have hsm (v : InfinitePlace F) :
      (((diagGLF (toFUnit ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩) 1 • w) v : ℂ)) =
        ((realEmb v (ηF : F) : ℂ) ^ 2) * (w v : ℂ) := by
    rw [Lib.HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos]
    · rw [UpperHalfPlane.num, UpperHalfPlane.denom]
      change (↑((toGLReal v _).1 0 0) * (w v : ℂ) + ↑((toGLReal v _).1 0 1)) /
        (↑((toGLReal v _).1 1 0) * (w v : ℂ) + ↑((toGLReal v _).1 1 1)) = _
      simp [toGLReal, diagGLF, toFUnit, ηF, sq]
    · change 0 < ((realEmb v).mapMatrix _).det
      rw [← RingHom.map_det]
      simpa [diagGLF, toFUnit, ηF] using
        sq_pos_of_ne_zero (R := ℝ) ((map_ne_zero (realEmb v)).mpr ηF.ne_zero)
  rw [thetaComponent, thetaAdelic, thetaAdelic, ← e.tsum_eq]
  refine tsum_congr fun y ↦ ?_
  have heF : eF (Q_E8 (e y))
      (diagGLF (toFUnit ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩) 1 • w) =
      eF (Q_E8 y) w := by
    simp only [eF, hsm]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hq : Q_E8 (((ηF⁻¹ : Fˣ) : F) • y) = (ηF : F)⁻¹ ^ 2 * Q_E8 y := by
      simpa using Q_E8_smul ((ηF⁻¹ : Fˣ) : F) y
    simp only [e, Equiv.coe_fn_mk]
    rw [hq, map_mul, map_pow, map_inv₀, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    have hne : (realEmb v (ηF : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb v)).mpr ηF.ne_zero)
    field_simp [hne]
  have hmem : diag8 (e y) ∈ L_adelic (P.t cl) ↔ diag8 y ∈ L_adelic (P.t cl) := by
    have hsm_ad : diag8 (e y) =
        ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((η⁻¹ : (𝓞 F)ˣ) : 𝓞 F) :
          integralAdeles (𝓞 F) F)) • diag8 y := by
      ext i
      simp only [e, Equiv.coe_fn_mk, diag8, Pi.smul_apply, smul_eq_mul, map_mul]
      have hcoe : ((ηF⁻¹ : Fˣ) : F) = (algebraMap (𝓞 F) F) ((η⁻¹ : (𝓞 F)ˣ) : 𝓞 F) := rfl
      rw [hcoe, ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      rfl
    have hsm_back : diag8 y =
        ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (η : 𝓞 F) :
          integralAdeles (𝓞 F) F)) • diag8 (e y) := by
      rw [hsm_ad, smul_smul, ← map_mul, Units.mul_inv, map_one, one_smul]
    exact ⟨fun h ↦ hsm_back ▸ (L_adelic (P.t cl)).smul_mem _ h,
      fun h ↦ hsm_ad ▸ (L_adelic (P.t cl)).smul_mem _ h⟩
  change eF (Q_E8 (e y)) _ * (L_adelic (P.t cl) : Set _).indicator 1 (diag8 (e y)) =
    eF (Q_E8 y) w * (L_adelic (P.t cl) : Set _).indicator 1 (diag8 y)
  rw [heF, Set.indicator_apply, Set.indicator_apply]
  simp only [SetLike.mem_coe, Pi.one_apply, hmem]

lemma thetaTwist_mul_sq (P : PolarizationData F) (cl : NarrowClassGroup F)
    (ε : NumberField.totallyPositiveIntegerUnits (K := F)) (η : (𝓞 F)ˣ) :
    thetaTwist P cl (ε * ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩) =
      thetaTwist P cl ε := by
  ext z
  rw [thetaTwist_apply, thetaTwist_apply, mul_comm ε _, diagGLF_toFUnit_mul, mul_smul]
  exact thetaComponent_diag_sq P cl η (diagGLF (toFUnit ε) 1 • z)

lemma thetaTwist_eq_of_mk_eq (P : PolarizationData F) (cl : NarrowClassGroup F)
    {ε₁ ε₂ : NumberField.totallyPositiveIntegerUnits (K := F)}
    (h : (QuotientGroup.mk ε₁ : UPlusQuot F) = QuotientGroup.mk ε₂) :
    thetaTwist P cl ε₁ = thetaTwist P cl ε₂ := by
  rw [QuotientGroup.eq] at h
  obtain ⟨η, hη⟩ := h
  have hε₂ : ε₂ = ε₁ * ⟨η ^ 2, NumberField.sq_mem_totallyPositiveIntegerUnits η⟩ := by
    apply Subtype.ext
    have h1 : (ε₁.1)⁻¹ * ε₂.1 = η ^ 2 := by simpa using hη.symm
    have h2 := congrArg (ε₁.1 * ·) h1
    simpa [mul_assoc] using h2
  rw [hε₂, thetaTwist_mul_sq]

omit [NumberField.IsTotallyReal F] in
private lemma sl_mem_GL2Plus' (s : Matrix.SpecialLinearGroup (Fin 2) F) :
    (s : GL (Fin 2) F) ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff]
  have hdet : ((s : GL (Fin 2) F).det : F) = 1 := by change s.1.det = 1; exact s.2
  rw [hdet]; exact NumberField.isTotallyPositive_one

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma diagGLF_one_inv (x : Fˣ) :
    ((diagGLF x 1)⁻¹).1 = !![(x⁻¹ : Fˣ).val, 0; 0, 1] := by
  have h : (diagGLF x 1)⁻¹ = diagGLF x⁻¹ 1 := by
    apply inv_eq_of_mul_eq_one_right; apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGLF]
  rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF]

lemma thetaTwist_slash_gamma (P : PolarizationData F) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 1 cl)
    {u₀ : NumberField.totallyPositiveIntegerUnits (K := F)} (hu₀ : toFUnit u₀ = γ.det)
    (ε : NumberField.totallyPositiveIntegerUnits (K := F)) :
    slash 4 γ (thetaTwist P cl ε) = thetaTwist P cl (ε * u₀) := by
  obtain ⟨hγGL, h00, h01, h10, h11, _, _⟩ := (mem_Gamma_iff P 1 cl).mp hγ
  let uF : Fˣ := toFUnit u₀
  let d : GL (Fin 2) F := diagGLF uF 1
  let sGL : GL (Fin 2) F := d⁻¹ * γ
  have hs_det : sGL.1.det = 1 := by
    have h1 : sGL.det = 1 := by simp [sGL, d, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two, hu₀.symm, uF]
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val h1
  let s : Matrix.SpecialLinearGroup (Fin 2) F := ⟨sGL.1, hs_det⟩
  have hsGL_eq : (s : GL (Fin 2) F) = sGL := Units.ext rfl
  let εu := ε * u₀
  let D : GL (Fin 2) F := diagGLF (toFUnit εu) 1
  have hD_mem : D ∈ GL2Plus F := diag_toFUnit_mem_GL2Plus εu
  let s'GL : GL (Fin 2) F := D * (s : GL (Fin 2) F) * D⁻¹
  have hs'_det : s'GL.1.det = 1 := by
    have h1 : s'GL.det = 1 := by simp [s'GL, hsGL_eq, sGL, d, diagGLF, hu₀.symm, uF]
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val h1
  let s' : Matrix.SpecialLinearGroup (Fin 2) F := ⟨s'GL.1, hs'_det⟩
  have hs'GL_eq : (s' : GL (Fin 2) F) = s'GL := Units.ext rfl
  have hs'_mem : (s' : GL (Fin 2) F) ∈ GL2Plus F := sl_mem_GL2Plus' s'
  have hstab : weilFinite (diagEmbSL s')
      ((L_adelic (P.t cl) : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1) =
      (L_adelic (P.t cl) : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1 := by
    let εF : F := (toFUnit εu : F)
    let εFinv : F := ((toFUnit εu)⁻¹ : Fˣ)
    have hε_int : εF ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_one_iff]; exact ⟨εu.1, rfl⟩
    have hεinv_int : εFinv ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_one_iff]; exact ⟨((εu.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F), rfl⟩
    have huinv_int : ((uF⁻¹ : Fˣ) : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_one_iff]; exact ⟨((u₀.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F), rfl⟩
    have hε_mul : εF * εFinv = 1 := Units.mul_inv (toFUnit εu)
    have hD_val : D.1 = !![εF, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, diagGLF, εF]
    have hD_inv : (D⁻¹).1 = !![εFinv, 0; 0, 1] := diagGLF_one_inv (toFUnit εu)
    have hd_inv : (d⁻¹).1 = !![(uF⁻¹ : Fˣ).val, 0; 0, 1] := diagGLF_one_inv uF
    have hmat_s : ∀ i j : Fin 2, s.1 i j = (d⁻¹).1 i 0 * γ.1 0 j + (d⁻¹).1 i 1 * γ.1 1 j :=
      fun i j ↦ by simp [s, sGL, Matrix.mul_apply, Fin.sum_univ_two]
    have hs'_entry : ∀ i j : Fin 2, s'.1 i j =
        ∑ k : Fin 2, (∑ l : Fin 2, D.1 i l * s.1 l k) * (D⁻¹).1 k j := fun i j ↦ by
      change (D * (s : GL (Fin 2) F) * D⁻¹).1 i j = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hs00 : s'.1 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : s'.1 0 0 = (uF⁻¹ : Fˣ).val * γ.1 0 0 := by
        rw [hs'_entry 0 0, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [hD_val, hD_inv, hmat_s, hd_inv, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero, zero_mul, one_mul, zero_add]
        calc εF * ((uF⁻¹ : Fˣ).val * γ.1 0 0) * εFinv
            = (εF * εFinv) * ((uF⁻¹ : Fˣ).val * γ.1 0 0) := by ring
          _ = (uF⁻¹ : Fˣ).val * γ.1 0 0 := by rw [hε_mul, one_mul]
      rw [heq]; simpa using FractionalIdeal.mul_mem_mul huinv_int h00
    have hs01 : s'.1 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : s'.1 0 1 = εF * ((uF⁻¹ : Fˣ).val * γ.1 0 1) := by
        rw [hs'_entry 0 1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [hD_val, hD_inv, hmat_s, hd_inv]
      rw [heq]
      have h1 : (uF⁻¹ : Fˣ).val * γ.1 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa using FractionalIdeal.mul_mem_mul huinv_int h01
      simpa using FractionalIdeal.mul_mem_mul hε_int h1
    have hs10 : s'.1 1 0 ∈ ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : s'.1 1 0 = εFinv * γ.1 1 0 := by
        rw [hs'_entry 1 0, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [hD_val, hD_inv, hmat_s, hd_inv, mul_comm]
      rw [heq]
      have h10' : γ.1 1 0 ∈ ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
        have hm := mul_le_mul_right (FractionalIdeal.coeIdeal_le_one (I := (1 : (Ideal (𝓞 F))⁰).1))
          ((periodIdeal P cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) h10
        simpa using hm
      simpa using FractionalIdeal.mul_mem_mul hεinv_int h10'
    have hs11 : s'.1 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : s'.1 1 1 = γ.1 1 1 := by
        rw [hs'_entry 1 1, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [hD_val, hD_inv, hmat_s, hd_inv]
      rw [heq]; exact h11
    refine weilFinite_stabilize_L_adelic (P.t cl) (diagEmbSL s') ?_ ?_ ?_ ?_
    · simpa [diagEmbSL, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff] using hs00
    · simpa [diagEmbSL, algebraMap_mem_finiteAdelicIdeal_iff, periodIdeal,
        TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, mul_comm] using hs01
    · simpa [diagEmbSL, algebraMap_mem_finiteAdelicIdeal_iff, periodIdeal,
        TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, mul_comm] using hs10
    · simpa [diagEmbSL, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff] using hs11
  have hrel : diagGLF (toFUnit ε) 1 * γ = (s' : GL (Fin 2) F) * D := by
    rw [hs'GL_eq]; simp [s'GL, hsGL_eq, sGL, D, d, uF, εu, diagGLF_toFUnit_mul, mul_assoc]
  rw [thetaTwist, ← slash_mul 4 (diag_toFUnit_mem_GL2Plus ε) hγGL, hrel,
    slash_mul 4 hs'_mem hD_mem, thetaComponent,
    slash_4_thetaAdelic (L_adelic_indicator_mem_TestFn (P.t cl)) s', hstab]
  rfl

private lemma slash_prod_weight {ι : Type*} (s : Finset ι) (k : ι → ℤ) (γ : GL (Fin 2) F)
    (f : ι → HilbertHalfSpace F → ℂ) :
    slash (∑ i ∈ s, k i) γ (fun z ↦ ∏ i ∈ s, f i z) =
      fun z ↦ ∏ i ∈ s, slash (k i) γ (f i) z := by
  induction s using Finset.induction_on with
  | empty => ext z; simp [slash, automorphyFactor, detNormFactor]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rw [slash_add_weight (k a) (∑ i ∈ s, k i) γ (f a) (fun z ↦ ∏ i ∈ s, f i z), ih]

/-- Unscaled `U⁺ / U²` coset product of `thetaTwist P cl`. -/
def thetaUnscaled (P : PolarizationData F) (cl : NarrowClassGroup F) (z : HilbertHalfSpace F) : ℂ :=
  ∏ g : UPlusQuot F, thetaTwist P cl (cosetRep g) z

/-- Properly normalized classical `E_8` theta product on polarization component `cl`. -/
def thetaScaled (P : PolarizationData F) (cl : NarrowClassGroup F) : HilbertHalfSpace F → ℂ :=
  ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
    ((thetaWeight F : ℝ) / 2) : ℝ) : ℂ) • thetaUnscaled P cl

theorem thetaScaled_slash_gamma (P : PolarizationData F) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ Gamma P 1 cl) :
    slash (thetaWeight F) γ (thetaScaled P cl) = thetaScaled P cl := by
  have hun : slash (thetaWeight F) γ (thetaUnscaled P cl) = thetaUnscaled P cl := by
    have hk : thetaWeight F = ∑ _g : UPlusQuot F, (4 : ℤ) := by
      rw [thetaWeight, Nat.card_eq_fintype_card]; simp [mul_comm]
    rw [hk, show thetaUnscaled P cl = fun z ↦ ∏ g : UPlusQuot F, thetaTwist P cl (cosetRep g) z from rfl,
      slash_prod_weight]
    ext z
    obtain ⟨hγGL, _, _, _, _, _, u₀, hu₀⟩ := (mem_Gamma_iff P 1 cl).mp hγ
    have hu₀_tp : u₀ ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
      rw [NumberField.mem_totallyPositiveIntegerUnits]
      rw [mem_GL2Plus_iff] at hγGL; rwa [← hu₀] at hγGL
    let u : NumberField.totallyPositiveIntegerUnits (K := F) := ⟨u₀, hu₀_tp⟩
    have hu : toFUnit u = γ.det := hu₀
    have hact : ∀ g : UPlusQuot F,
        slash 4 γ (thetaTwist P cl (cosetRep g)) z =
          thetaTwist P cl (cosetRep (QuotientGroup.mk u * g)) z := fun g ↦ by
      rw [thetaTwist_slash_gamma P cl hγ hu (cosetRep g)]
      refine congrFun (thetaTwist_eq_of_mk_eq P cl ?_) z
      rw [QuotientGroup.mk_mul, mk_cosetRep, mk_cosetRep, mul_comm]
    simp_rw [hact]
    exact Fintype.prod_equiv (Equiv.mulLeft (QuotientGroup.mk u)) _ _ fun _ ↦ rfl
  ext z
  have hsc : slash (thetaWeight F) γ (thetaScaled P cl) z =
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        ((thetaWeight F : ℝ) / 2) : ℝ) : ℂ) * slash (thetaWeight F) γ (thetaUnscaled P cl) z := by
    simp [thetaScaled, slash]; ring
  rw [hsc, hun]; rfl

theorem thetaScaled_isHolomorphic (P : PolarizationData F) (cl : NarrowClassGroup F) :
    IsHolomorphic (thetaScaled P cl) := by
  refine IsHolomorphic.smul _ ?_
  have hprod : ∀ s : Finset (UPlusQuot F),
      IsHolomorphic (fun z ↦ ∏ g ∈ s, thetaTwist P cl (cosetRep g) z) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using isHolomorphic_const (1 : ℂ)
    | @insert g s hg ih =>
      simp_rw [Finset.prod_insert hg]
      exact IsHolomorphic.mul ((isHolomorphic_thetaAdelic
        (L_adelic_indicator_mem_TestFn (P.t cl))).slash 4 (diag_toFUnit_mem_GL2Plus (cosetRep g))) ih
  exact hprod Finset.univ

theorem thetaScaled_bounded (P : PolarizationData F) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    slash (thetaWeight F) γ (thetaScaled P cl) =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  have hfac_bdd : ∀ g : UPlusQuot F,
      slash 4 γ (thetaTwist P cl (cosetRep g)) =O[atImInfty] fun _ ↦ (1 : ℂ) := fun g ↦ by
    let γ₁ : GL (Fin 2) F := diagGLF (toFUnit (cosetRep g)) 1 * γ
    have hγ₁ : γ₁ ∈ GL2Plus F := mul_mem (diag_toFUnit_mem_GL2Plus (cosetRep g)) hγ
    let d : Fˣ := γ₁.det
    have hd_pos : NumberField.IsTotallyPositive (d : F) := mem_GL2Plus_iff.mp hγ₁
    let dGL : GL (Fin 2) F := diagGLF d 1
    have hdGL_mem : dGL ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff]; simpa [dGL, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two] using hd_pos
    let sGL : GL (Fin 2) F := γ₁ * dGL⁻¹
    have hs_det : sGL.1.det = 1 := by
      have h1 : sGL.det = 1 := by simp [sGL, dGL, diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two, d]
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val h1
    let s : Matrix.SpecialLinearGroup (Fin 2) F := ⟨sGL.1, hs_det⟩
    have hsGL_eq : (s : GL (Fin 2) F) = sGL := Units.ext rfl
    have hs_mem : (s : GL (Fin 2) F) ∈ GL2Plus F := sl_mem_GL2Plus' s
    have hγ₁_eq : γ₁ = (s : GL (Fin 2) F) * dGL := by rw [hsGL_eq]; simp [sGL]
    let Ψ := weilFinite (diagEmbSL s) ((L_adelic (P.t cl) : Set (Fin 8 → 𝔸ᶠ[𝓞 F, F])).indicator 1)
    have hΨ : Ψ ∈ TestFn F 8 := weilFinite_mem_TestFn _ (L_adelic_indicator_mem_TestFn (P.t cl))
    have hslash_eq : slash 4 γ (thetaTwist P cl (cosetRep g)) = slash 4 dGL (thetaAdelic Ψ) := by
      rw [thetaTwist, ← slash_mul 4 (diag_toFUnit_mem_GL2Plus (cosetRep g)) hγ]
      change slash 4 γ₁ (thetaComponent P cl) = _
      rw [hγ₁_eq, slash_mul 4 hs_mem hdGL_mem, thetaComponent,
        slash_4_thetaAdelic (L_adelic_indicator_mem_TestFn (P.t cl)) s]
    have htend_smul : Tendsto (fun z : HilbertHalfSpace F ↦ dGL • z) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]
      intro w
      have hpos_w : 0 < realEmb w (d : F) :=
        NumberField.isTotallyPositive_iff.mp hd_pos w (IsTotallyReal.isReal w)
      have him : ∀ z : HilbertHalfSpace F, ((dGL • z) w).im = realEmb w (d : F) * (z w).im := by
        intro z
        change ((toGLReal w dGL • z w : UpperHalfPlane) : ℂ).im = _
        rw [UpperHalfPlane.coe_smul_of_det_pos]
        · rw [UpperHalfPlane.num, UpperHalfPlane.denom]
          change (((realEmb w (dGL.1 0 0) : ℂ) * (z w : ℂ) + (realEmb w (dGL.1 0 1) : ℂ)) /
            ((realEmb w (dGL.1 1 0) : ℂ) * (z w : ℂ) + (realEmb w (dGL.1 1 1) : ℂ))).im = _
          simp [dGL, diagGLF, Complex.mul_im]
        · change 0 < ((realEmb w).mapMatrix dGL.1).det
          rw [← RingHom.map_det]; simpa [dGL, diagGLF] using hpos_w
      have ht_w : Tendsto (fun z : HilbertHalfSpace F ↦ (z w).im) atImInfty Filter.atTop :=
        (Filter.tendsto_pi.mp (Filter.tendsto_id
          (x := Filter.pi fun _ : InfinitePlace F ↦ (Filter.atTop : Filter ℝ))) w).comp
          Filter.tendsto_comap
      change Tendsto (fun z : HilbertHalfSpace F ↦ (toGLReal w dGL • z w).im)
          atImInfty Filter.atTop
      simp_rw [show ∀ z : HilbertHalfSpace F,
          (toGLReal w dGL • z w).im = realEmb w (d : F) * (z w).im from him]
      exact Filter.Tendsto.const_mul_atTop hpos_w ht_w
    have hc : slash 4 dGL (thetaAdelic Ψ) = fun z ↦ detNormFactor 4 dGL * thetaAdelic Ψ (dGL • z) := by
      ext z
      have hdenom (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w dGL) (z w) = 1 := by
        simp [UpperHalfPlane.denom, toGLReal, dGL, diagGLF, TauCeti.diagGL_apply]
      simp [slash, automorphyFactor, hdenom]
    rw [hslash_eq, hc]
    exact (((tendsto_atImInfty_thetaAdelic hΨ).comp htend_smul).const_mul _).isBigO_one ℂ
  have hk : thetaWeight F = ∑ _g : UPlusQuot F, (4 : ℤ) := by
    rw [thetaWeight, Nat.card_eq_fintype_card]; simp [mul_comm]
  have hsc : slash (thetaWeight F) γ (thetaScaled P cl) =
      ((((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        ((thetaWeight F : ℝ) / 2) : ℝ) : ℂ) • slash (thetaWeight F) γ (thetaUnscaled P cl) := by
    ext z; simp [thetaScaled, slash]; ring
  rw [hsc]
  refine Asymptotics.IsBigO.const_smul_left ?_ _
  rw [hk, show thetaUnscaled P cl = fun z ↦ ∏ g : UPlusQuot F, thetaTwist P cl (cosetRep g) z from rfl,
    slash_prod_weight]
  have hprod : ∀ s : Finset (UPlusQuot F),
      (fun z ↦ ∏ g ∈ s, slash 4 γ (thetaTwist P cl (cosetRep g)) z) =O[atImInfty] fun _ ↦ (1 : ℂ) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [Asymptotics.isBigO_refl]
    | @insert g s hg ih => simp_rw [Finset.prod_insert hg]; simpa using (hfac_bdd g).mul ih
  exact hprod Finset.univ

end ThetaProduct

end Lib.HilbertModularForms.Silliman.Theta
