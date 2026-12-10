module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherFourier
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Analytic Koecher Principle for Congruence Subgroups `GammaPrincipal` and `Gamma`

Applies `RMKoecherFourier.isBigO_atImInfty_of_unitInv` at every cusp `γ ∈ GL₂⁺(F)` to deduce that
for `2 ≤ Module.finrank ℚ F`, any holomorphic function on `ℍ^F` invariant under
`GammaPrincipal P 𝔪 c` (or `Gamma P 𝔫 c`) is automatically `=O[atImInfty] 1` at all cusps, hence
belongs to `ClassicalPrincipalForms P k 𝔪 c`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Compactification
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private theorem norm_sq_unit_eq_one (u : (𝓞 F)ˣ) :
    |Algebra.norm ℚ (((u : 𝓞 F) : F) ^ 2)| = 1 := by
  have hu : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) := u.isUnit.map (Algebra.norm ℤ)
  have hsq : Algebra.norm ℤ ((u : 𝓞 F) ^ 2) = 1 := by
    rw [map_pow]; exact Int.isUnit_sq hu
  have hq : Algebra.norm ℚ (((u : 𝓞 F) : F) ^ 2) = 1 := by
    rw [← map_pow (algebraMap (𝓞 F) F), ← Algebra.coe_norm_int]
    exact_mod_cast hsq
  rw [hq, abs_one]

private theorem slash_diagGLF_unitSq (k : ℤ) (u : (𝓞 F)ˣ) (ψ : HilbertHalfSpace F → ℂ)
    (z : HilbertHalfSpace F) :
    slash k (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1) ψ z =
      ψ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) := by
  let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)
  have hdet : ((diagGLF α 1).det : F) = ((u : 𝓞 F) : F) ^ 2 := by
    simp [diagGLF, TauCeti.det_diagGL, Fin.prod_univ_two, α]
  have hdn : detNormFactor k (diagGLF α 1) = 1 := by
    have hnorm : |(Algebra.norm ℚ ((diagGLF α 1).det : F) : ℝ)| = 1 := by
      rw [hdet]; exact_mod_cast norm_sq_unit_eq_one u
    rw [detNormFactor, hnorm]
    simp
  have haf : automorphyFactor k (diagGLF α 1) z = 1 := by
    rw [automorphyFactor, hdn, one_mul]
    refine Finset.prod_eq_one fun w _ ↦ ?_
    have hdiag : toGLReal w (diagGLF α 1) =
        TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, diagGLF]
    rw [hdiag]; simp [UpperHalfPlane.denom]
  rw [slash, haf, one_mul]

/-- **Analytic Koecher Principle for `GammaPrincipal`:** when `2 ≤ [F : ℚ]`, every holomorphic
`GammaPrincipal P 𝔪 c`-invariant function automatically satisfies `slash k γ φ =O[atImInfty] 1`
for every `γ ∈ GL₂⁺(F)`. -/
theorem koecher_isBigO_slash_of_GammaPrincipal (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (hinv : ∀ γ ∈ GammaPrincipal P 𝔪 c, slash k γ φ = φ) :
    ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ) := by
  intro γ hγ
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, map_inv, Units.val_inv_eq_inv_val]
    exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
      rw [map_inv₀]
      exact inv_pos.mpr (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw)
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagEmb γ)⁻¹ * componentRep P c
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F h h𝔪0
  let M₀ : (Ideal (𝓞 F))⁰ :=
    ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM0)⟩
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F M₀
  have hconj_mem : ∀ δ ∈ GL2Plus F, diagEmb δ ∈ principalLevel F (Fin 2) M →
      γ * δ * γ⁻¹ ∈ GammaPrincipal P 𝔪 c := fun δ hδ_pos hδ_M ↦ by
    refine ⟨mul_mem (mul_mem hγ hδ_pos) hγ_inv, ?_⟩
    have hu : h⁻¹ * diagEmb δ * h ∈ KPrincipal 𝔪 := hconj ⟨diagEmb δ, hδ_M, rfl⟩
    have hconj_eq : h⁻¹ * diagEmb δ * h =
        (componentRep P c)⁻¹ * diagEmb (γ * δ * γ⁻¹) * componentRep P c := by
      simp [h, map_mul, map_inv, mul_assoc]
    refine ⟨h⁻¹ * diagEmb δ * h, hu, ?_⟩
    change componentRep P c * (h⁻¹ * diagEmb δ * h) * (componentRep P c)⁻¹ = _
    rw [hconj_eq]; group
  have hslash_delta : ∀ δ ∈ GL2Plus F, diagEmb δ ∈ principalLevel F (Fin 2) M →
      slash k δ (slash k γ φ) = slash k γ φ := fun δ hδ_pos hδ_M ↦ by
    have hmem := hconj_mem δ hδ_pos hδ_M
    rw [← slash_mul k hγ hδ_pos,
      show γ * δ = (γ * δ * γ⁻¹) * γ by group,
      slash_mul k (mul_mem (mul_mem hγ hδ_pos) hγ_inv) hγ, hinv _ hmem]
  have hper : IsPeriodic I (slash k γ φ) := fun β hβ z ↦ by
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hβ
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
    have hs := congr_fun (hslash_delta δ hδ_pos hδ_M) z
    rwa [slash_upperRightHom] at hs
  let qHom : (𝓞 F)ˣ →* (𝓞 F ⧸ M)ˣ := Units.map (Ideal.Quotient.mk M).toMonoidHom
  let U : Subgroup (𝓞 F)ˣ := qHom.ker
  have : Finite (𝓞 F ⧸ M) := Ideal.finiteQuotientOfFreeOfNeBot M hM0
  have : U.FiniteIndex := Subgroup.finiteIndex_ker qHom
  have hunit : ∀ u ∈ U, ∀ z,
      slash k γ φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) =
        slash k γ φ z := fun u hu z ↦ by
    let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)
    let δ : GL (Fin 2) F := diagGLF α 1
    have hδ_pos : δ ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, show (δ.det : F) = (α : F) by simp [δ, diagGLF, TauCeti.det_diagGL]]
      exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
        change 0 < InfinitePlace.embedding_of_isReal hw (((u : 𝓞 F) : F) ^ 2)
        rw [map_pow]
        exact sq_pos_of_ne_zero ((map_ne_zero (InfinitePlace.embedding_of_isReal hw)).mpr
          ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne_iff.mpr u.ne_zero))
    have hsubM : (u : 𝓞 F) ^ 2 - 1 ∈ M := by
      have hmk : Ideal.Quotient.mk M (u : 𝓞 F) = 1 :=
        Units.ext_iff.mp (MonoidHom.mem_ker.mp hu)
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hmk, one_pow, sub_self]
    have had_mem : ∀ x : 𝓞 F,
        algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F x) ∈ integralAdeles (𝓞 F) F := fun x ↦ by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      exact (integralAdeles (𝓞 F) F).algebraMap_mem x
    have hδ_M : diagEmb δ ∈ principalLevel F (Fin 2) M := by
      rw [mem_principalLevel_iff]
      have h_int (i j) :
          (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
        fin_cases i <;> fin_cases j <;> dsimp
        · have heq : (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) := by
            simp [δ, diagEmb, diagGLF, α]
          rw [heq]; exact had_mem ((u : 𝓞 F) ^ 2)
        · simp [δ, diagEmb, diagGLF, zero_mem]
        · simp [δ, diagEmb, diagGLF, zero_mem]
        · simp [δ, diagEmb, diagGLF, one_mem]
      have hδ_inv_eq : δ⁻¹ = diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1 := by
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;>
          simp [δ, diagGLF, α, Matrix.mul_apply, Fin.sum_univ_two, inv_pow]
      have h_inv (i j) :
          ((diagEmb δ)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).val i j ∈ integralAdeles (𝓞 F) F := by
        rw [← map_inv, hδ_inv_eq]
        fin_cases i <;> fin_cases j <;> dsimp
        · have heq : ((diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1) :
              Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ^ 2)) := by
            simp [diagEmb, diagGLF]
            rw [← map_pow (algebraMap F 𝔸ᶠ[𝓞 F, F]), inv_pow]
          exact heq ▸ had_mem _
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, zero_mem]
        · simp [diagEmb, diagGLF, one_mem]
      refine ⟨h_int, h_inv, fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> dsimp
      · change (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ :
            integralAdeles (𝓞 F) F) - 1 ∈ completedIdeal F M
        have h00 : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0, h_int 0 0⟩ :
              integralAdeles (𝓞 F) F) - 1 =
            algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((u : 𝓞 F) ^ 2 - 1) := by
          apply Subtype.ext
          change (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1 =
            algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) ^ 2 - 1)
          rw [show (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
              algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) by
            simp [δ, diagEmb, diagGLF, α]]
          rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], map_sub, map_one]
        rw [h00]; exact algebraMap_mem_completedIdeal (K := F) hsubM
      · have h01' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
        change (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ :
          integralAdeles (𝓞 F) F) - 0 ∈ _
        simp [h01']
      · have h10' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ :
            integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
        change (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ :
          integralAdeles (𝓞 F) F) - 0 ∈ _
        simp [h10']
      · have h11' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ :
            integralAdeles (𝓞 F) F) = 1 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
        change (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ :
          integralAdeles (𝓞 F) F) - 1 ∈ _
        simp [h11']
    rw [← slash_diagGLF_unitSq k u (slash k γ φ) z]
    exact congr_fun (hslash_delta δ hδ_pos hδ_M) z
  exact isBigO_atImInfty_of_unitInv hF Subgroup.FiniteIndex.index_ne_zero (hhol.slash k hγ) hper hunit

/-- Every holomorphic `GammaPrincipal P 𝔪 c`-invariant function automatically lies in
`ClassicalPrincipalForms P k 𝔪 c` when `2 ≤ [F : ℚ]`. -/
theorem koecher_mem_classicalPrincipalForms (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (hinv : ∀ γ ∈ GammaPrincipal P 𝔪 c, slash k γ φ = φ) :
    φ ∈ ClassicalPrincipalForms P k 𝔪 c := by
  refine ⟨⟨?_, hhol⟩, koecher_isBigO_slash_of_GammaPrincipal hF P hhol hinv⟩
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, slashLinear_apply, sub_eq_zero]
  exact hinv

omit [IsTotallyReal F] in
/-- `GammaPrincipal P 𝔪 c ≤ Gamma P 𝔫 c` whenever `𝔪 ≤ 𝔫`. -/
theorem GammaPrincipal_le_Gamma (P : PolarizationData F) {𝔪 𝔫 : (Ideal (𝓞 F))⁰}
    (h : 𝔪.1 ≤ 𝔫.1) (c : NarrowClassGroup F) :
    GammaPrincipal P 𝔪 c ≤ Gamma P 𝔫 c :=
  inf_le_inf_left _ (Subgroup.comap_mono (Subgroup.map_mono
    ((principalLevel_mono F (Fin 2) h).trans (principalLevel_le_level1 F 𝔫.1))))

/-- Analytic Koecher principle for `Gamma P 𝔫 c` when `2 ≤ [F : ℚ]`. -/
theorem koecher_isBigO_slash_of_Gamma (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (hinv : ∀ γ ∈ Gamma P 𝔫 c, slash k γ φ = φ) :
    ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ) :=
  koecher_isBigO_slash_of_GammaPrincipal hF P hhol fun γ hγ ↦
    hinv γ (GammaPrincipal_le_Gamma P le_rfl c hγ)

end Lib.HilbertModularForms.Geometry.Engine
