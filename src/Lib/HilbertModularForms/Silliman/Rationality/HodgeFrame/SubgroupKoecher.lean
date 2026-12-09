module

public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupForms
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherFourier
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.Henselian.Basic

/-!
# Koecher Boundedness for Arbitrary Finite-Index Congruence Subgroups (`SubgroupKoecher`)

For `2 ≤ [F : ℚ]` and ANY finite-index subgroup `Γ ≤ GammaPrincipal P 1 cl`, every holomorphic
weight-`k` function invariant under `Γ` is bounded at every cusp `γ ∈ GL₂⁺(F)`, hence lies in
`ClassicalSubgroupForms Γ k`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.InfinitePlace Submodule TauCeti TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [IsTotallyReal F] in
private lemma upperRightHom_nsmul (t : F) (d : ℕ) :
    Matrix.GeneralLinearGroup.upperRightHom ((d : F) * t) =
      (Matrix.GeneralLinearGroup.upperRightHom t) ^ d := by
  induction d with
  | zero =>
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom]
  | succ d ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_succ, ← ih]
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.upperRightHom, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

omit [NumberField F] [IsTotallyReal F] in
private lemma diagGLF_unit_sq_det {u : (𝓞 F)ˣ} :
    ((diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1).det : F) =
      algebraMap (𝓞 F) F u ^ 2 := by
  simp [diagGLF, TauCeti.det_diagGL]

omit [IsTotallyReal F] in
private lemma diagGLF_unit_sq_pos (u : (𝓞 F)ˣ) :
    diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, diagGLF_unit_sq_det]
  exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
    rw [map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero (InfinitePlace.embedding_of_isReal hw)).mpr
      ((FaithfulSMul.algebraMap_injective (𝓞 F) F).ne_iff.mpr u.ne_zero))

omit [NumberField F] [IsTotallyReal F] in
private lemma diagGLF_unit_sq_mul (u₁ u₂ : (𝓞 F)ˣ) :
    diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ((u₁ * u₂) ^ 2)) 1 =
      diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u₁ ^ 2)) 1 *
        diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u₂ ^ 2)) 1 := by
  apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [diagGLF, Matrix.mul_apply, Fin.sum_univ_two, mul_pow]

omit [IsTotallyReal F] in
private lemma diagGLF_unit_sq_mem_principalLevel {M : Ideal (𝓞 F)} (_hM0 : M ≠ ⊥)
    {u : (𝓞 F)ˣ} (hu : (u : 𝓞 F) - 1 ∈ M) :
    diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1) ∈
      principalLevel F (Fin 2) M := by
  rw [mem_principalLevel_iff]
  let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)
  let δ : GL (Fin 2) F := diagGLF α 1
  have had_mem (x : 𝓞 F) : algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F x) ∈ integralAdeles (𝓞 F) F := by
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
    exact (integralAdeles (𝓞 F) F).algebraMap_mem x
  have h_int (i j) : (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    fin_cases i <;> fin_cases j <;> dsimp
    · exact (show (diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
          algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F ((u : 𝓞 F) ^ 2)) by
        simp [δ, diagEmb, diagGLF, α]) ▸ had_mem ((u : 𝓞 F) ^ 2)
    · simp [δ, diagEmb, diagGLF, zero_mem]
    · simp [δ, diagEmb, diagGLF, zero_mem]
    · simp [δ, diagEmb, diagGLF, one_mem]
  have hδ_inv_eq : δ⁻¹ = diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1 := by
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;>
      simp [δ, diagGLF, α, Matrix.mul_apply, Fin.sum_univ_two, inv_pow]
  have h_inv (i j) : ((diagEmb δ)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).val i j ∈ integralAdeles (𝓞 F) F := by
    rw [← map_inv, hδ_inv_eq]; fin_cases i <;> fin_cases j <;> dsimp
    · exact (show ((diagEmb (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u⁻¹ ^ 2)) 1) :
          Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0) =
          algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ^ 2)) by
        simp [diagEmb, diagGLF]; rw [← map_pow (algebraMap F 𝔸ᶠ[𝓞 F, F]), inv_pow]) ▸ had_mem _
    · simp [diagEmb, diagGLF, zero_mem]
    · simp [diagEmb, diagGLF, zero_mem]
    · simp [diagEmb, diagGLF, one_mem]
  have hsubM : (u : 𝓞 F) ^ 2 - 1 ∈ M := by
    rw [show (u : 𝓞 F) ^ 2 - 1 = ((u : 𝓞 F) + 1) * ((u : 𝓞 F) - 1) by ring]
    exact M.mul_mem_left _ hu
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
        simp [δ, diagEmb, diagGLF, α],
        ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], map_sub, map_one]
    rw [h00]; exact algebraMap_mem_completedIdeal (K := F) hsubM
  · have h01' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1, h_int 0 1⟩ :
        integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
    change (⟨_, h_int 0 1⟩ : integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h01']
  · have h10' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, h_int 1 0⟩ :
        integralAdeles (𝓞 F) F) = 0 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
    change (⟨_, h_int 1 0⟩ : integralAdeles (𝓞 F) F) - 0 ∈ _; simp [h10']
  · have h11' : (⟨(diagEmb δ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1, h_int 1 1⟩ :
        integralAdeles (𝓞 F) F) = 1 := Subtype.ext (by simp [δ, diagEmb, diagGLF])
    change (⟨_, h_int 1 1⟩ : integralAdeles (𝓞 F) F) - 1 ∈ _; simp [h11']

/-- **General finite-index Koecher principle:** for `2 ≤ [F : ℚ]` and any subgroup
`Γ ≤ GammaPrincipal P 1 cl` of finite index in `GammaPrincipal P 1 cl`, every holomorphic
`Γ`-invariant function of weight `k` lies in `ClassicalSubgroupForms Γ k`. -/
theorem koecher_mem_classicalSubgroupForms_of_finiteIndex (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (cl : NarrowClassGroup F) {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ_le : Γ ≤ GammaPrincipal P 1 cl)
    (hΓ_fin : (Γ.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex)
    {k : ℤ} {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (hinv : ∀ γ ∈ Γ, slash k γ φ = φ) :
    φ ∈ ClassicalSubgroupForms Γ k := by
  refine mem_classicalSubgroupForms_iff.mpr ⟨hinv, hhol, fun γ hγ ↦ ?_⟩
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, map_inv, Units.val_inv_eq_inv_val]
    exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
      rw [map_inv₀]; exact inv_pos.mpr (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw)
  let 𝔪₁ : (Ideal (𝓞 F))⁰ := 1
  have h𝔪₁0 : 𝔪₁.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪₁.2
  let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagEmb γ)⁻¹ * componentRep P cl
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F h h𝔪₁0
  let M₀ : (Ideal (𝓞 F))⁰ :=
    ⟨M, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM0)⟩
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F M₀
  have hconj_mem {δ : GL (Fin 2) F} (hδ_pos : δ ∈ GL2Plus F)
      (hδ_M : diagEmb δ ∈ principalLevel F (Fin 2) M) :
      γ * δ * γ⁻¹ ∈ GammaPrincipal P 1 cl := by
    refine ⟨mul_mem (mul_mem hγ hδ_pos) hγ_inv, h⁻¹ * diagEmb δ * h, hconj ⟨diagEmb δ, hδ_M, rfl⟩, ?_⟩
    change componentRep P cl * (h⁻¹ * diagEmb δ * h) * (componentRep P cl)⁻¹ = _
    simp [h, map_mul, map_inv, mul_assoc]
  have _ : (Γ.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex := hΓ_fin
  let N : Subgroup (GammaPrincipal P 1 cl) := (Γ.subgroupOf (GammaPrincipal P 1 cl)).normalCore
  have _ : N.FiniteIndex := inferInstance
  let d : ℕ := N.index
  have hd_pos : 0 < d := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hd_pow (g : GammaPrincipal P 1 cl) : (g : GL (Fin 2) F) ^ d ∈ Γ := by
    have _ : Fintype (GammaPrincipal P 1 cl ⧸ N) := Subgroup.fintypeQuotientOfFiniteIndex
    have hq : (QuotientGroup.mk g : GammaPrincipal P 1 cl ⧸ N) ^ d = 1 := by
      rw [show d = Fintype.card (GammaPrincipal P 1 cl ⧸ N) from by
        dsimp only [d]; rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]]
      exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    exact (Γ.subgroupOf (GammaPrincipal P 1 cl)).normalCore_le hq
  have hd_ne0 : ((d : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let uD : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hd_ne0)
  let I_d : (FractionalIdeal (𝓞 F)⁰ F)ˣ := uD * I
  have hslash_conj {δ : GL (Fin 2) F} (hδ_pos : δ ∈ GL2Plus F)
      (hmem : γ * δ * γ⁻¹ ∈ Γ) : slash k δ (slash k γ φ) = slash k γ φ := by
    rw [← slash_mul k hγ hδ_pos, show γ * δ = (γ * δ * γ⁻¹) * γ by group,
      slash_mul k (hΓ_le hmem).1 hγ, hinv _ hmem]
  have hper : IsPeriodic I_d (slash k γ φ) := fun β hβ z ↦ by
    have hβ' : β ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) * (I : FractionalIdeal (𝓞 F)⁰ F) := hβ
    rw [FractionalIdeal.mem_singleton_mul] at hβ'
    obtain ⟨t, htI, rfl⟩ := hβ'
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at htI
    obtain ⟨t₀, ht₀M, rfl⟩ := htI
    let δ₀ : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F t₀)
    have hδ₀_det : (δ₀.det : F) = 1 := by
      simp [δ₀, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
    have hδ₀_pos : δ₀ ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, hδ₀_det]; exact NumberField.isTotallyPositive_one
    have hδ₀_M : diagEmb δ₀ ∈ principalLevel F (Fin 2) M := by
      have heq : diagEmb δ₀ =
          Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] t₀) := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [δ₀, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      exact heq ▸ (upperRightHom_algebraMap_mem_principalLevel_iff hM0).mpr ht₀M
    have hconj_pow : γ * (δ₀ ^ d) * γ⁻¹ ∈ Γ := by
      have heq : γ * (δ₀ ^ d) * γ⁻¹ = (γ * δ₀ * γ⁻¹) ^ d := by simp [conj_pow]
      rw [heq]
      exact hd_pow ⟨γ * δ₀ * γ⁻¹, hconj_mem hδ₀_pos hδ₀_M⟩
    have hδ_pow : Matrix.GeneralLinearGroup.upperRightHom ((d : F) * algebraMap (𝓞 F) F t₀) =
        δ₀ ^ d := upperRightHom_nsmul (algebraMap (𝓞 F) F t₀) d
    have hδ_pos : Matrix.GeneralLinearGroup.upperRightHom ((d : F) * algebraMap (𝓞 F) F t₀) ∈
        GL2Plus F := by
      rw [mem_GL2Plus_iff]
      simp only [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two,
        Matrix.GeneralLinearGroup.upperRightHom_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
      exact NumberField.isTotallyPositive_one
    have hs := congr_fun (hslash_conj hδ_pos (hδ_pow ▸ hconj_pow)) z
    rwa [slash_upperRightHom] at hs
  let qHom : (𝓞 F)ˣ →* (𝓞 F ⧸ M)ˣ := Units.map (Ideal.Quotient.mk M).toMonoidHom
  let U₁ : Subgroup (𝓞 F)ˣ := qHom.ker
  have : Finite (𝓞 F ⧸ M) := Ideal.finiteQuotientOfFreeOfNeBot M hM0
  have hU₁_fin : U₁.FiniteIndex := Subgroup.finiteIndex_ker qHom
  let ψ : U₁ →* GammaPrincipal P 1 cl :=
    { toFun u := ⟨γ * diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u.1 ^ 2)) 1 * γ⁻¹,
        hconj_mem (diagGLF_unit_sq_pos u.1) (diagGLF_unit_sq_mem_principalLevel hM0 (by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
          exact Units.ext_iff.mp (MonoidHom.mem_ker.mp u.2)))⟩
      map_one' := Subtype.ext (by
        have hdiag1 : diagGLF (F := F) 1 1 = 1 := by
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF]
        simp [hdiag1])
      map_mul' u₁ u₂ := Subtype.ext (by
        simp only [Subgroup.coe_mul, diagGLF_unit_sq_mul]
        group) }
  let U₂ : Subgroup U₁ := (Γ.subgroupOf (GammaPrincipal P 1 cl)).comap ψ
  have hU₂_fin : U₂.FiniteIndex := by
    let U₂N : Subgroup U₁ := N.comap ψ
    have _ : Finite (GammaPrincipal P 1 cl ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    let f : U₁ ⧸ U₂N → GammaPrincipal P 1 cl ⧸ N := QuotientGroup.map U₂N N ψ le_rfl
    have hf : Function.Injective f := fun q₁ q₂ ↦ by
      refine Quotient.inductionOn₂ q₁ q₂ fun u₁ u₂ h ↦ ?_
      change QuotientGroup.mk (ψ u₁) = QuotientGroup.mk (ψ u₂) at h
      rw [QuotientGroup.eq] at h ⊢
      change ψ (u₁⁻¹ * u₂) ∈ N
      rwa [map_mul, map_inv]
    have _ : Finite (U₁ ⧸ U₂N) := Finite.of_injective f hf
    have hU₂N_fin : U₂N.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ U₂N _
    exact @Subgroup.finiteIndex_of_le _ _ U₂N U₂ hU₂N_fin (Subgroup.comap_mono (Subgroup.normalCore_le _))
  let U : Subgroup (𝓞 F)ˣ := U₂.map U₁.subtype
  have hU_sub : U.subgroupOf U₁ = U₂ := by
    ext ⟨u, hu⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, U]
    exact ⟨fun ⟨⟨v, hv⟩, hmem, heq⟩ ↦ by obtain rfl : v = u := heq; exact hmem,
      fun h ↦ ⟨⟨u, hu⟩, h, rfl⟩⟩
  have hU_rel : (U.subgroupOf U₁).FiniteIndex := hU_sub ▸ hU₂_fin
  have hU_idx : U.index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index (Subgroup.map_subtype_le U₂)]
    exact mul_ne_zero hU_rel.index_ne_zero hU₁_fin.index_ne_zero
  have hunit : ∀ u ∈ U, ∀ z,
      slash k γ φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) =
        slash k γ φ z := fun u hu z ↦ by
    obtain ⟨⟨u', hu'⟩, hu₂, rfl⟩ := hu
    let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u' ^ 2)
    let δ : GL (Fin 2) F := diagGLF α 1
    have hmem : γ * δ * γ⁻¹ ∈ Γ := hu₂
    have hs := congr_fun (hslash_conj (diagGLF_unit_sq_pos u') hmem) z
    have hnorm1 : |(Algebra.norm ℚ (δ.det : F) : ℝ)| = 1 := by
      have hsq : Algebra.norm ℤ ((u' : 𝓞 F) ^ 2) = 1 := by
        rw [map_pow]; exact Int.isUnit_sq (u'.isUnit.map _)
      have hq : Algebra.norm ℚ (((u' : 𝓞 F) : F) ^ 2) = 1 := by
        rw [← map_pow (algebraMap (𝓞 F) F), ← Algebra.coe_norm_int]; exact_mod_cast hsq
      rw [diagGLF_unit_sq_det]; exact_mod_cast (by rw [hq, abs_one] : |Algebra.norm ℚ (algebraMap (𝓞 F) F u' ^ 2)| = 1)
    have haf : automorphyFactor k δ z = 1 := by
      rw [automorphyFactor, show detNormFactor k δ = 1 by rw [detNormFactor, hnorm1]; simp, one_mul]
      refine Finset.prod_eq_one fun w _ ↦ ?_
      have hdiag : toGLReal w δ = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, δ, diagGLF]
      rw [hdiag]; simp [UpperHalfPlane.denom]
    rwa [slash, haf, one_mul] at hs
  exact isBigO_atImInfty_of_unitInv hF hU_idx (hhol.slash k hγ) hper hunit

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
