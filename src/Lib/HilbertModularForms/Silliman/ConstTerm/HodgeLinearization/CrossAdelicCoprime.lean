module

public import Lib.HilbertModularForms.Analytic.PolarizationData
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ComplexIdealIsog
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CoprimeRep
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.AdelicCoords
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitLattice
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Cross-Component Adelic Ideal Relation and 2-Polarization Coprime Rescaling

1. `exists_twoPol_ideal_rel_of_adelic`: converts an adelic decomposition
   `diagEmb γ₀ * componentRep P c₁ = componentRep P c₂ * u' * (scalarGL s')⁻¹` (`u' ∈ K1 𝔫`)
   into `γ ∈ GL₂⁺(F)` (`∀ τ, γ • τ = γ₀ • τ`) and a nonzero integral ideal `𝔞` with
   `v ∈ polarizationLattice (P.t c₁) ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • polarizationLattice (P.t c₂)`.
2. `exists_coprime_ideal_rep_cross`: 2-polarization coprime ideal rescaling via `NarrowRayClassGroup`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst

section TwoPolAdelicAndCoprime

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma vecMul_mem_integralAdeles_iff {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hu : ∀ i j, (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (hu_inv : ∀ i j, (u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F)
    (x : Fin 2 → 𝔸ᶠ[𝓞 F, F]) :
    (∀ j, (x ᵥ* (u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) j ∈ integralAdeles (𝓞 F) F) ↔
      (∀ i, x i ∈ integralAdeles (𝓞 F) F) := by
  constructor
  · intro hx i
    have hinv : (x ᵥ* (u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) ᵥ*
        (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = x := by
      rw [Matrix.vecMul_vecMul, ← Matrix.coe_units_inv, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.vecMul_one]
    have hx' : ∀ j, x 0 * (u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 j +
        x 1 * (u⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 j ∈ integralAdeles (𝓞 F) F := fun j ↦ by
      simpa only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hx j
    rw [← hinv]; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact add_mem (mul_mem (hx' 0) (hu 0 i)) (mul_mem (hx' 1) (hu 1 i))
  · intro hx j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    exact add_mem (mul_mem (hx 0) (hu_inv 0 j)) (mul_mem (hx 1) (hu_inv 1 j))

/-- Given `diagEmb γ₀ * componentRep P c₁ = componentRep P c₂ * u' * (scalarGL s')⁻¹` with
`γ₀ ∈ GL2Plus F` and `u' ∈ K1 𝔫`, rescales `γ₀` by `m ≠ 0` to get `γ ∈ GL2Plus F`
(`∀ τ, γ • τ = γ₀ • τ`) and a nonzero integral ideal `𝔞` with
`v ∈ polarizationLattice (P.t c₁) ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • polarizationLattice (P.t c₂)`. -/
theorem exists_twoPol_ideal_rel_of_adelic
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₁ c₂ : NarrowClassGroup F)
    {γ₀ : GL (Fin 2) F} (hγ₀ : γ₀ ∈ GL2Plus F)
    {u' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu' : u' ∈ K1 𝔫) {s' : 𝔸ᶠ[𝓞 F, F]ˣ}
    (hdecomp : diagEmb γ₀ * componentRep P c₁ = componentRep P c₂ * u' * (scalarGL s')⁻¹) :
    ∃ (m : ℕ) (γ : GL (Fin 2) F) (𝔞 : Ideal (𝓞 F)),
      m ≠ 0 ∧ γ ∈ GL2Plus F ∧ 𝔞 ≠ ⊥ ∧ (∀ τ : HilbertHalfSpace F, γ • τ = γ₀ • τ) ∧
      (∀ v : Fin 2 → F,
        v ∈ polarizationLattice ((P.t c₁) : FractionalIdeal (𝓞 F)⁰ F) ↔
          v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
            𝔞 • polarizationLattice ((P.t c₂) : FractionalIdeal (𝓞 F)⁰ F)) := by
  let c_j : 𝔸ᶠ[𝓞 F, F]ˣ := P.ϖ c₁ * (P.ϖ c₂)⁻¹ * s'
  let J : FractionalIdeal (𝓞 F)⁰ F := (toFractionalIdeal c_j : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
  obtain ⟨c, hc_nzd, hcj⟩ := J.isFractional
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc_nzd
  let m : ℕ := Ideal.absNorm (Ideal.span {c})
  have hm0 : m ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp (by simp [hc0])
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {c}))
  have hmJ_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (m : F) * J ≤ 1 := by
    rw [FractionalIdeal.mul_le]; intro y hy z hz
    obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hy
    obtain ⟨b, hb⟩ := hcj z hz; rw [FractionalIdeal.mem_one_iff]; refine ⟨s * r * b, ?_⟩
    have hm_eq : (m : F) = (c : F) * (r : F) := by exact_mod_cast hr
    simp only [Algebra.smul_def, map_mul]; rw [hm_eq, hb, Algebra.smul_def]; ring
  obtain ⟨𝔞, h𝔞_eq⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hmJ_le
  have hmF0 : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have h𝔞_ne : 𝔞 ≠ ⊥ := fun hbot ↦
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hmF0)
      (Units.ne_zero (toFractionalIdeal c_j)) (by rw [← h𝔞_eq, hbot, FractionalIdeal.coeIdeal_bot])
  let mu : Fˣ := Units.mk0 (m : F) hmF0
  let γ : GL (Fin 2) F := (Matrix.GeneralLinearGroup.scalar (Fin 2) mu)⁻¹ * γ₀
  have hγ : γ ∈ GL2Plus F := mul_mem (inv_mem (scalarGLF_mem_GL2Plus mu)) hγ₀
  have hsmul : ∀ τ : HilbertHalfSpace F, γ • τ = γ₀ • τ := fun τ ↦ by
    rw [show γ = Matrix.GeneralLinearGroup.scalar (Fin 2) mu⁻¹ * γ₀ by simp [γ, map_inv]]
    exact scalarGLF_mul_smul mu⁻¹ γ₀ τ
  have hγ_inv : (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) = ((m : F)) • (γ₀⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
    have h1 : γ⁻¹ = γ₀⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) mu := by simp [γ]
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) mu : Matrix (Fin 2) (Fin 2) F) =
        (m : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      change algebraMap F (Matrix (Fin 2) (Fin 2) F) (mu : F) = _
      rw [Algebra.algebraMap_eq_smul_one]; simp [mu]
    rw [← Matrix.coe_units_inv, h1, Units.val_mul, hsc, Matrix.mul_smul, Matrix.mul_one, Matrix.coe_units_inv]
  let t : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F mu * c_j
  let 𝔞_u : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞_ne⟩
  have ht_id : (toFractionalIdeal t : FractionalIdeal (𝓞 F)⁰ F) = (𝔞 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmu : (toFractionalIdeal (unitEmbedding (𝓞 F) F mu) : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (m : F) := by
      rw [toFractionalIdeal_unitEmbedding, coe_toPrincipalIdeal]; simp [mu]
    dsimp only [t]; rw [map_mul, Units.val_mul, hmu]; exact h𝔞_eq.symm
  have ht_id_u : toFractionalIdeal t = 𝔞_u := Units.ext (by simpa [𝔞_u] using ht_id)
  obtain ⟨hu_int, -, -, -⟩ := mem_level1_iff.mp hu'
  obtain ⟨hu_inv_int, -, -, -⟩ := mem_level1_iff.mp ((K1 𝔫).inv_mem hu')
  refine ⟨m, γ, 𝔞, hm0, hγ, h𝔞_ne, hsmul, fun v ↦ ?_⟩
  have hto := toAdel_moebius_eq P c₁ c₂ hdecomp hm0 v
  have hv_eq : toAdel P c₂ (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) =
      (t : 𝔸ᶠ[𝓞 F, F]) • (toAdel P c₁ v ᵥ*
        ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
    rw [hγ_inv, Matrix.vecMul_smul, ← Matrix.coe_units_inv γ₀, hto]; congr 1
    exact congrArg Units.val (by dsimp only [t, c_j]; rw [← mul_assoc, ← mul_assoc])
  rw [mem_polarizationLattice_iff_toAdel,
    ← vecMul_mem_integralAdeles_iff (fun i j ↦ hu_int i j) (fun i j ↦ by
      rw [← Matrix.coe_units_inv]; exact hu_inv_int i j), mem_ideal_smul_polarizationLattice_iff]
  have h_inv_smul : (toAdel P c₁ v ᵥ*
        ((u'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) =
      ((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) • toAdel P c₂ (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) := by
    rw [hv_eq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [← Matrix.coe_units_inv, h_inv_smul, Fin.forall_fin_two]; refine and_congr ?_ ?_
  · rw [Pi.smul_apply, smul_eq_mul, toAdel, Matrix.cons_val_zero,
      ← mem_finiteAdelicIdeal_iff t ht_id_u, algebraMap_mem_finiteAdelicIdeal_iff]; rfl
  · have htp : toFractionalIdeal (t * P.ϖ c₂) = 𝔞_u * polarizationCoordinateIdeal (P.t c₂) := by
      rw [map_mul, ht_id_u, P.toFractionalIdeal_ϖ c₂]
    have hinv_tp : (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          (((P.ϖ c₂)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) =
        (((t * P.ϖ c₂)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
      rw [← Units.val_mul, mul_comm t⁻¹ (P.ϖ c₂)⁻¹, ← mul_inv_rev]
    rw [Pi.smul_apply, smul_eq_mul, toAdel, Matrix.cons_val_one, Matrix.cons_val_zero,
      ← mul_assoc, hinv_tp, ← mem_finiteAdelicIdeal_iff (t * P.ϖ c₂) htp,
      algebraMap_mem_finiteAdelicIdeal_iff]
    simp [𝔞_u, coe_polarizationCoordinateIdeal]

/-- 2-polarization coprime ideal rescaling (`CoprimeRep.exists_coprime_ideal_rep` for `P₁, P₂`). -/
theorem exists_coprime_ideal_rep_cross
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F))
    {M : ℕ} (hM : M ≠ 0) :
    ∃ (𝔟 : Ideal (𝓞 F)) (b : ℕ) (α : 𝓞 F) (γ' : GL (Fin 2) F),
      𝔟 ≠ ⊥ ∧ (Ideal.absNorm 𝔟).Coprime M ∧ b ≠ 0 ∧ NumberField.IsTotallyPositive (α : F) ∧
      𝔞 * Ideal.span {(b : 𝓞 F)} = 𝔟 * Ideal.span {α} ∧
      γ' ∈ GL2Plus F ∧ (∀ τ : HilbertHalfSpace F, γ' • τ = γ • τ) ∧
      (∀ v : Fin 2 → F,
        v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
          v ᵥ* (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
            𝔟 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∀ (τ : HilbertHalfSpace F) (z : RMComplexSpace F),
        rmIntAction (b : 𝓞 F) (rmMoebiusMap 1 γ τ z) = rmIntAction α (rmMoebiusMap 1 γ' τ z)) := by
  obtain ⟨𝔟, b, α, h𝔟_ne, hcop, hb0, hα_pos, hideal⟩ := exists_coprime_narrowEquiv_ideal h𝔞 hM
  have hbF : (b : F) ≠ 0 := Nat.cast_ne_zero.mpr hb0
  have hαF : (α : F) ≠ 0 := fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hα_pos
      (Classical.arbitrary (InfinitePlace F)) (IsTotallyReal.isReal _)
    simp [h] at this
  let c : Fˣ := Units.mk0 ((α : F) / (b : F)) (div_ne_zero hαF hbF)
  let γ' : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) c * γ
  have hγ'_inv : (γ'⁻¹ : Matrix (Fin 2) (Fin 2) F) =
      ((b : F) / (α : F)) • (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) := by
    have h1 : γ'⁻¹ = γ⁻¹ * Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ := by simp [γ', map_inv]
    have hsc : (Matrix.GeneralLinearGroup.scalar (Fin 2) c⁻¹ : Matrix (Fin 2) (Fin 2) F) =
        ((b : F) / (α : F)) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      change Matrix.scalar (Fin 2) ((c⁻¹ : Fˣ) : F) = _
      ext i j; fin_cases i <;> fin_cases j <;> simp [c, Matrix.scalar_apply]
    rw [← Matrix.coe_units_inv, h1, Units.val_mul, hsc, Matrix.mul_smul, Matrix.mul_one, Matrix.coe_units_inv]
  have hfrac : (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) =
      (𝔟 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) := by
    simpa only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
      map_natCast] using congrArg (fun I : Ideal (𝓞 F) ↦ (I : FractionalIdeal (𝓞 F)⁰ F)) hideal
  refine ⟨𝔟, b, α, γ', h𝔟_ne, hcop, hb0, hα_pos, hideal, mul_mem (scalarGLF_mem_GL2Plus c) hγ,
    fun τ ↦ scalarGLF_mul_smul c γ τ, fun v ↦ ?_, fun τ z ↦ ?_⟩
  · rw [hlat v, mem_ideal_smul_polarizationLattice_iff, mem_ideal_smul_polarizationLattice_iff,
      hγ'_inv, Matrix.vecMul_smul]
    have hscale (J : FractionalIdeal (𝓞 F)⁰ F) (x : F) :
        x ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * J ↔
          ((b : F) / (α : F)) * x ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F) * J := by
      have h1 : x ∈ (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * J ↔
          (b : F) * x ∈ ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F)) * J := by
        rw [show (𝔞 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) * J =
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (b : F) * ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) * J)
            by ring, FractionalIdeal.mem_singleton_mul]
        exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by rwa [mul_left_cancel₀ hbF hyx]⟩
      have h2 : ((b : F) / (α : F)) * x ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F) * J ↔
          (b : F) * x ∈ ((𝔟 : FractionalIdeal (𝓞 F)⁰ F) *
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F)) * J := by
        rw [show (𝔟 : FractionalIdeal (𝓞 F)⁰ F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * J =
            FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * ((𝔟 : FractionalIdeal (𝓞 F)⁰ F) * J)
            by ring, FractionalIdeal.mem_singleton_mul]
        refine ⟨fun hx ↦ ⟨((b : F) / (α : F)) * x, hx, by field_simp [hαF]⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
        have : y = ((b : F) / (α : F)) * x := by
          apply mul_left_cancel₀ hαF; rw [← hyx]; field_simp [hαF]
        rwa [← this]
      rw [h1, h2, hfrac]
    refine and_congr ?_ (by simpa only [Pi.smul_apply, smul_eq_mul] using hscale _ _)
    simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using hscale 1 ((v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) 0)
  · ext w
    simp only [rmIntAction, rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one, Complex.ofReal_one, one_div]
    have hden : UpperHalfPlane.denom (toGLReal w γ') (τ w) =
        (realEmb w (c : F) : ℂ) * UpperHalfPlane.denom (toGLReal w γ) (τ w) := by
      have h1 : toGLReal w γ' =
          toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c) * toGLReal w γ := by simp [γ']
      have hsc : (toGLReal w (Matrix.GeneralLinearGroup.scalar (Fin 2) c) : Matrix (Fin 2) (Fin 2) ℝ) =
          (realEmb w (c : F)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [toGLReal, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
      have hmul : (toGLReal w γ' : Matrix (Fin 2) (Fin 2) ℝ) =
          (realEmb w (c : F)) • (toGLReal w γ : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [h1, Units.val_mul, hsc, Matrix.smul_mul, Matrix.one_mul]
      simp only [UpperHalfPlane.denom, hmul, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have hden0 := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
    have hα_w0 : (realEmb w (α : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((map_ne_zero (realEmb w)).mpr hαF)
    have hb_c0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    rw [hden, show (realEmb w (c : F) : ℂ) = (realEmb w (α : F) : ℂ) / (b : ℂ) by simp [c, map_div₀]]
    simp only [map_natCast, Complex.ofReal_natCast]; field_simp [hden0, hα_w0, hb_c0]

end TwoPolAdelicAndCoprime

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
