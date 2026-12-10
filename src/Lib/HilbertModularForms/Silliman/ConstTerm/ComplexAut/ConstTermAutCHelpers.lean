module

public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CuspK1Conj
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.DiamondAutC
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.GeneralABruhatGal
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.ShiftFormChar
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AutCRightTranslate
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Helpers for `Aut(ℂ)` Transport of Constant Terms (`ConstTermAutCHelpers`)

1. `exists_joint_principal_lattice`: common periodic ideal `I` and finite-index unit subgroup `U`
   making `z ↦ f z h₁` and `z ↦ f z h₂` both `I`-periodic and `U^2`-invariant for any weight `W`
   and `f ∈ ModularForms W (K1 𝔫')`.
2. `slash_A1_component_eq`: identifies `slash W A₁ (component P cl f)` with `fun z ↦ f z (cuspRepToGL P 𝒜)`.
3. `diffNorm_mul_adelicConstWeight_even_fix`: nonzero rationality / `Aut(ℂ)`-invariance of the
   constant-term prefactor at any even weight `W`.
4. `modularFormsChar_autC_of_qExp`: `qExp` `τ`-conjugation preserves `ModularFormsChar` eigenvalues.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section Helpers

variable {F : Type} [Field F] [NumberField F]

section Lattice

variable [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma norm_sq_unit_eq_one' (u : (𝓞 F)ˣ) :
    |Algebra.norm ℚ (((u : 𝓞 F) : F) ^ 2)| = 1 := by
  have hu : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) := u.isUnit.map (Algebra.norm ℤ)
  have hsq : Algebra.norm ℤ ((u : 𝓞 F) ^ 2) = 1 := by rw [map_pow]; exact Int.isUnit_sq hu
  have hq : Algebra.norm ℚ (((u : 𝓞 F) : F) ^ 2) = 1 := by
    rw [← map_pow (algebraMap (𝓞 F) F), ← Algebra.coe_norm_int]; exact_mod_cast hsq
  rw [hq, abs_one]

private lemma slash_diagGLF_unitSq' (W : ℤ) (u : (𝓞 F)ˣ) (ψ : HilbertHalfSpace F → ℂ)
    (z : HilbertHalfSpace F) :
    slash W (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1) ψ z =
      ψ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) := by
  let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)
  have hdet : ((diagGLF α 1).det : F) = ((u : 𝓞 F) : F) ^ 2 := by
    simp [diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two, α]
  have hdn : detNormFactor W (diagGLF α 1) = 1 := by
    have hnorm : |(Algebra.norm ℚ ((diagGLF α 1).det : F) : ℝ)| = 1 := by
      rw [hdet]; exact_mod_cast norm_sq_unit_eq_one' u
    rw [detNormFactor, hnorm]; simp
  have haf : automorphyFactor W (diagGLF α 1) z = 1 := by
    rw [automorphyFactor, hdn, one_mul]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hdiag : toGLReal w (diagGLF α 1) =
        TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, diagGLF]
    rw [hdiag]; simp [UpperHalfPlane.denom]
  rw [slash, haf, one_mul]

private lemma slash_eq_self_of_principalLevel {W : ℤ} {𝔫' : (Ideal (𝓞 F))⁰} {f : AdelicFn F}
    (hf : f ∈ ModularForms W (K1 𝔫')) {h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {M : Ideal (𝓞 F)}
    (hconj : ∀ x ∈ principalLevel F (Fin 2) M, h⁻¹ * x * h ∈ principalLevel F (Fin 2) 𝔫'.1)
    {δ : GL (Fin 2) F} (hδ_pos : δ ∈ GL2Plus F) (hδ_M : diagEmb δ ∈ principalLevel F (Fin 2) M) :
    slash W δ (fun z ↦ f z h) = fun z ↦ f z h := by
  have hu : h⁻¹ * diagEmb δ⁻¹ * h ∈ K1 𝔫' :=
    principalLevel_le_level1 F 𝔫'.1 (hconj _ (by rw [map_inv]; exact inv_mem hδ_M))
  ext z
  have hauto := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 δ hδ_pos (diagEmb δ⁻¹ * h)) z
  have hmul : diagEmb δ * (diagEmb δ⁻¹ * h) = h := by rw [map_inv, mul_inv_cancel_left]
  rw [hmul] at hauto
  have hinv := mem_invariantSubmodule_iff.mp hf.1.1.2 (h⁻¹ * diagEmb δ⁻¹ * h) hu z h
  rw [show h * (h⁻¹ * diagEmb δ⁻¹ * h) = diagEmb δ⁻¹ * h by group] at hinv
  exact hauto.trans hinv

private lemma per_unit_of_principalConj {𝔫' : (Ideal (𝓞 F))⁰} {M_conj M : Ideal (𝓞 F)}
    (hM0 : M ≠ ⊥) (hle : M ≤ M_conj) {h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hconj : Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj h⁻¹))
      (principalLevel F (Fin 2) M_conj) ≤ principalLevel F (Fin 2) 𝔫'.1) :
    let M₀ : (Ideal (𝓞 F))⁰ := ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM0)⟩
    let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F M₀
    let U : Subgroup (𝓞 F)ˣ := (Units.map (Ideal.Quotient.mk M).toMonoidHom).ker
    ∀ {W : ℤ} {f : AdelicFn F}, f ∈ ModularForms W (K1 𝔫') →
      IsPeriodic I (fun z ↦ f z h) ∧
      ∀ u ∈ U, ∀ z,
        f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) h = f z h := by
  intro M₀ I U W f hf
  have hconjM : ∀ x ∈ principalLevel F (Fin 2) M, h⁻¹ * x * h ∈ principalLevel F (Fin 2) 𝔫'.1 :=
    fun x hx ↦ hconj ⟨x, principalLevel_mono F (Fin 2) hle hx, rfl⟩
  refine ⟨fun β hβ z ↦ ?_, fun u hu z ↦ ?_⟩
  · rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ
    obtain ⟨r, hrM, rfl⟩ := hβ
    let δ : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F r)
    have hδ_pos : δ ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, show (δ.det : F) = 1 by
        simp [δ, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]]
      exact NumberField.isTotallyPositive_one
    have hδ_M : diagEmb δ ∈ principalLevel F (Fin 2) M := by
      have heq : diagEmb δ =
          Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] r) := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [δ, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      exact heq ▸ (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr hrM
    have hs := congrFun (slash_eq_self_of_principalLevel hf hconjM hδ_pos hδ_M) z
    rwa [slash_upperRightHom] at hs
  · let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)
    let δ : GL (Fin 2) F := diagGLF α 1
    have hδ_pos : δ ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, show (δ.det : F) = (α : F) by simp [δ, diagGLF, TauCeti.det_diagGL]]
      exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
        change 0 < InfinitePlace.embedding_of_isReal hw (((u : 𝓞 F) : F) ^ 2)
        rw [map_pow]
        exact sq_pos_of_ne_zero ((map_ne_zero (InfinitePlace.embedding_of_isReal hw)).mpr
          ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne_iff.mpr u.ne_zero))
    have hsubM : (u : 𝓞 F) ^ 2 - 1 ∈ M := by
      have hmk : Ideal.Quotient.mk M (u : 𝓞 F) = 1 := Units.ext_iff.mp (MonoidHom.mem_ker.mp hu)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hmk, one_pow, sub_self]
    have had_mem (x : 𝓞 F) :
        algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F x) ∈ integralAdeles (𝓞 F) F := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; exact (integralAdeles (𝓞 F) F).algebraMap_mem x
    have hδ_M : diagEmb δ ∈ principalLevel F (Fin 2) M := by
      rw [mem_principalLevel_iff]
      have h_int (i j : Fin 2) : (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
        match i, j with
        | 0, 0 =>
          have heq : (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) := by
            simp [δ, diagEmb, diagGLF, α]
          exact heq ▸ had_mem _
        | 0, 1 => simp [δ, diagEmb, diagGLF, zero_mem]
        | 1, 0 => simp [δ, diagEmb, diagGLF, zero_mem]
        | 1, 1 => simp [δ, diagEmb, diagGLF, one_mem]
      have hδ_inv : δ⁻¹ = diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1 :=
        (eq_inv_of_mul_eq_one_left <| Units.ext <| Matrix.ext fun a b ↦ by
          fin_cases a <;> fin_cases b <;> simp [δ, diagGLF, α, Matrix.mul_apply, Fin.sum_univ_two, inv_pow]).symm
      have h_inv (i j : Fin 2) : ((diagEmb δ)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).val i j ∈ integralAdeles (𝓞 F) F := by
        rw [← map_inv, hδ_inv]
        match i, j with
        | 0, 0 =>
          have heq : ((diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ^ 2)) := by
            simp [diagEmb, diagGLF, ← map_pow (algebraMap F 𝔸ᶠ[𝓞 F, F]), inv_pow]
          exact heq ▸ had_mem _
        | 0, 1 => simp [diagEmb, diagGLF, zero_mem]
        | 1, 0 => simp [diagEmb, diagGLF, zero_mem]
        | 1, 1 => simp [diagEmb, diagGLF, one_mem]
      refine ⟨h_int, h_inv, fun i j ↦ ?_⟩
      match i, j with
      | 0, 0 =>
        have h00 : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ :
              integralAdeles (𝓞 F) F) - 1 =
            algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((u : 𝓞 F) ^ 2 - 1) := by
          apply Subtype.ext
          change (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1 =
            algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) ^ 2 - 1)
          rw [show (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) by simp [δ, diagEmb, diagGLF, α],
            ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], map_sub, map_one]
        change (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ : integralAdeles (𝓞 F) F) - 1 ∈ _
        rw [h00]; exact algebraMap_mem_completedIdeal (K := F) hsubM
      | 0, 1 =>
        have h01' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
        change (⟨_, _⟩ : integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h01']
      | 1, 0 =>
        have h10' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
        change (⟨_, _⟩ : integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h10']
      | 1, 1 =>
        have h11' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ :
            integralAdeles (𝓞 F) F) = 1 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
        change (⟨_, _⟩ : integralAdeles (𝓞 F) F) - 1 ∈ _; simp [h11']
    rw [← slash_diagGLF_unitSq' W u (fun w ↦ f w h) z]
    exact congrFun (slash_eq_self_of_principalLevel hf hconjM hδ_pos hδ_M) z

/-- Common periodic ideal `I` and finite-index congruence unit subgroup `U` for any pair of
adelic elements `h₁, h₂ : GL₂(𝔸ᶠ)`. -/
theorem exists_joint_principal_lattice (𝔫' : (Ideal (𝓞 F))⁰) (h₁ h₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    ∃ (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ), U.index ≠ 0 ∧
      (∀ {W : ℤ} {f : AdelicFn F}, f ∈ ModularForms W (K1 𝔫') →
        IsPeriodic I (fun z ↦ f z h₁) ∧
        ∀ u ∈ U, ∀ z, f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) h₁ = f z h₁) ∧
      (∀ {W : ℤ} {f : AdelicFn F}, f ∈ ModularForms W (K1 𝔫') →
        IsPeriodic I (fun z ↦ f z h₂) ∧
        ∀ u ∈ U, ∀ z, f (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) h₂ = f z h₂) := by
  have h𝔫'0 : 𝔫'.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫'.2
  obtain ⟨M₁, hM₁0, hconj₁⟩ := exists_map_conj_principalLevel_le F h₁ h𝔫'0
  obtain ⟨M₂, hM₂0, hconj₂⟩ := exists_map_conj_principalLevel_le F h₂ h𝔫'0
  let M : Ideal (𝓞 F) := M₁ * M₂
  have hM0 : M ≠ ⊥ := mul_ne_zero hM₁0 hM₂0
  let qHom : (𝓞 F)ˣ →* (𝓞 F ⧸ M)ˣ := Units.map (Ideal.Quotient.mk M).toMonoidHom
  have : Finite (𝓞 F ⧸ M) := Ideal.finiteQuotientOfFreeOfNeBot M hM0
  have : qHom.ker.FiniteIndex := Subgroup.finiteIndex_ker qHom
  exact ⟨_, qHom.ker, Subgroup.FiniteIndex.index_ne_zero,
    per_unit_of_principalConj hM0 Ideal.mul_le_left hconj₁,
    per_unit_of_principalConj hM0 Ideal.mul_le_right hconj₂⟩

/-- Identifies `slash W A₁ (component P cl f)` with `fun z ↦ f z (cuspRepToGL P 𝒜)`. -/
theorem slash_A1_component_eq (P : PolarizationData F) {W : ℤ} {𝔫' : (Ideal (𝓞 F))⁰}
    {f : AdelicFn F} (hf : f ∈ ModularForms W (K1 𝔫')) (𝒜 : CuspRep F)
    {s r : F} (hs : s ∈ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F))
    (hr : r ∈ (periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫'.1 : FractionalIdeal (𝓞 F)⁰ F))
    (hA₁ : E21 r * (E12 s * 𝒜.mat) ∈ GL2Plus F) :
    slash W (E21 r * (E12 s * 𝒜.mat)) (component P 𝒜.cl f) = fun z ↦ f z (cuspRepToGL P 𝒜) := by
  obtain ⟨u_L, hu_L, hu_eq⟩ := (Subgroup.mem_inf.mp ((Gamma P 𝔫' 𝒜.cl).mul_mem
    (E21_mem_gamma P 𝔫' 𝒜.cl hr) (E12_mem_gamma P 𝔫' 𝒜.cl hs))).2
  have hu_conj : componentRep P 𝒜.cl * u_L * (componentRep P 𝒜.cl)⁻¹ =
      diagEmb (E21 r) * diagEmb (E12 s) := by simpa [map_mul] using hu_eq
  have hfac : cuspRepToGL P 𝒜 =
      diagEmb (E21 r * (E12 s * 𝒜.mat))⁻¹ * componentRep P 𝒜.cl * u_L := by
    rw [mul_inv_rev, mul_inv_rev, map_mul, map_mul,
      show diagEmb 𝒜.mat⁻¹ * diagEmb (E12 s)⁻¹ * diagEmb (E21 r)⁻¹ =
        diagEmb 𝒜.mat⁻¹ * (diagEmb (E21 r) * diagEmb (E12 s))⁻¹ from by simp [mul_inv_rev, mul_assoc],
      ← hu_conj]
    simp only [cuspRepToGL, mul_inv_rev, inv_inv, mul_assoc]; group
  ext z; exact (apply_eq_slash_inv_component P hf (inv_mem hA₁) hu_L hfac z).symm

end Lattice

/-- At any even weight `W`, `diffNormFactor F W * (adelicConstWeight W g : ℂ)` is a nonzero
rational number in `ℂ`, hence fixed by every `τ : ℂ ≃+* ℂ`. -/
theorem diffNorm_mul_adelicConstWeight_even_fix {W : ℤ} (hW : Even W)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    diffNormFactor F W * (adelicConstWeight W g : ℂ) ≠ 0 ∧
      ∀ τ : ℂ ≃+* ℂ,
        τ (diffNormFactor F W * (adelicConstWeight W g : ℂ)) =
          diffNormFactor F W * (adelicConstWeight W g : ℂ) := by
  obtain ⟨m, rfl⟩ := hW
  have hD : (0 : ℝ) < FractionalIdeal.absNorm
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)))
  have hne : diffNormFactor F (m + m) * (adelicConstWeight (m + m) g : ℂ) ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (adelicConstWeight_pos (m + m) g).ne')
    exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hD _).ne'
  refine ⟨hne, fun τ ↦ ?_⟩
  let qD : ℚ := (FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))) ^ (-m)
  let qC : ℚ := (FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) ^ (m + m)
  let qG : ℚ := (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F)) ^ (-m)
  have hD_eq : diffNormFactor F (m + m) = ((qD : ℚ) : ℂ) := by
    rw [diffNormFactor, show -((m + m : ℤ) : ℝ) / 2 = ((-m : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]; push_cast [qD]; rfl
  have hW_eq : (adelicConstWeight (m + m) g : ℂ) = (((qC * qG : ℚ) : ℝ) : ℂ) := by
    unfold adelicConstWeight
    rw [show -((m + m : ℤ) : ℝ) / 2 = ((-m : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast]; push_cast [qC, qG]; rfl
  rw [hD_eq, hW_eq, Complex.ofReal_ratCast, ← Rat.cast_mul, map_ratCast]

/-- If `qExp P k f_τ = QExpansion.map τ.toRingHom (qExp P k f)` and `f ∈ ModularFormsChar k 𝔫 χ`,
then `f_τ ∈ ModularFormsChar k 𝔫 ((Units.map τ.toMonoidHom).comp χ)` (`g ≥ 2`, `k ≥ 2`). -/
theorem modularFormsChar_autC_of_qExp [NumberField.IsTotallyReal F]
    (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {f f_τ : AdelicFn F} (hf : f ∈ ModularFormsChar k 𝔫 χ) (hf_τ : f_τ ∈ ModularForms k (K1 𝔫))
    (τ : ℂ ≃+* ℂ) (hq : qExp P k f_τ = QExpansion.map τ.toRingHom (qExp P k f)) :
    f_τ ∈ ModularFormsChar k 𝔫 ((Units.map τ.toMonoidHom).comp χ) := by
  refine ⟨hf_τ, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  have hdia := (Submodule.mem_iInf _).1 hf.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hdia ⊢
  let c : ℂ := (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ)
  have hdia_mem : diamond 𝔫 𝔞 f_τ ∈ ModularForms k (K1 𝔫) := by
    simpa [diamond] using rightTranslate_scalarGL_mem_ModularForms (primeToIdele 𝔫 𝔞) hf_τ
  have hq_dia : qExp P k (diamond 𝔫 𝔞 f_τ) = qExp P k ((τ c) • f_τ) := by
    rw [qExp_diamond_autC_geTwo hF P hk 𝔫 𝔞 hf.1 hf_τ τ hq, hdia, qExp_smul', qexp_map_smul, ← hq, ← qExp_smul']
    rfl
  exact qExp_injOn P k 𝔫 hdia_mem ((ModularForms k (K1 𝔫)).smul_mem (τ c) hf_τ) hq_dia

end Helpers

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
