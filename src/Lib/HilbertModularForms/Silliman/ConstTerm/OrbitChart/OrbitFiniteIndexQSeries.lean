module

public import Lib.HilbertModularForms.FiniteDim.FourierTail
public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFormAlgebraicity
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Convergent `q`-Series for Finite-Index Hilbert Modular Forms (`OrbitFiniteIndexQSeries`)

Proves `exists_isConvergentQSeries_of_finiteIndex`: for `2 ≤ [F : ℚ]` and finite-index
`Γ ≤ GammaPrincipal P 1 cl`, `slash k g φ` admits an `IsConvergentQSeries` at every `g ∈ GL₂⁺(F)`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Every holomorphic `Γ`-invariant weight-`k` function (`Γ ≤ GammaPrincipal P 1 cl` finite index,
`2 ≤ [F : ℚ]`) has a convergent `q`-expansion at every cusp `g ∈ GL₂⁺(F)`. -/
theorem exists_isConvergentQSeries_of_finiteIndex (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (cl : NarrowClassGroup F) {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ_le : Γ ≤ GammaPrincipal P 1 cl)
    (hΓ_fin : (Γ.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex)
    {k : ℤ} {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (hinv : ∀ γ ∈ Γ, slash k γ φ = φ) {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) :
    ∃ (M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (Q : FormalQSeries F M_q ℂ),
      IsConvergentQSeries Q (slash k g φ) := by
  have hform := koecher_mem_classicalSubgroupForms_of_finiteIndex hF P cl hΓ_le hΓ_fin hhol hinv
  have hbdd := (mem_classicalSubgroupForms_iff.mp hform).2.2 g hg
  let 𝔪₁ : (Ideal (𝓞 F))⁰ := 1
  have h𝔪₁0 : 𝔪₁.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪₁.2
  let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (diagEmb g)⁻¹ * componentRep P cl
  obtain ⟨I0, hI0, hconj⟩ := exists_map_conj_principalLevel_le F h h𝔪₁0
  let I0' : (Ideal (𝓞 F))⁰ :=
    ⟨I0, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hI0)⟩
  let I : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F I0'
  let N : Subgroup (GammaPrincipal P 1 cl) := (Γ.subgroupOf (GammaPrincipal P 1 cl)).normalCore
  have : (Γ.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex := hΓ_fin
  let d : ℕ := N.index
  have hd_pos : 0 < d := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  let uD : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F))
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hd_pos.ne'))
  let I_d : (FractionalIdeal (𝓞 F)⁰ F)ˣ := uD * I
  have hper : IsPeriodic I_d (slash k g φ) := fun β hβ z ↦ by
    have hβ' : β ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) * (I : FractionalIdeal (𝓞 F)⁰ F) := hβ
    rw [FractionalIdeal.mem_singleton_mul] at hβ'
    obtain ⟨t, htI, rfl⟩ := hβ'
    rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at htI
    obtain ⟨t₀, ht₀, rfl⟩ := htI
    let δ₀ : GL (Fin 2) F := Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) F t₀)
    have hδ₀_pos : δ₀ ∈ GL2Plus F := by
      rw [mem_GL2Plus_iff, show (δ₀.det : F) = 1 by
        simp [δ₀, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]]
      exact NumberField.isTotallyPositive_one
    have hδ₀_I0 : diagEmb δ₀ ∈ principalLevel F (Fin 2) I0 := by
      have heq : diagEmb δ₀ =
          Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] t₀) := by
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [δ₀, diagEmb, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
      exact heq ▸ (upperRightHom_algebraMap_mem_principalLevel_iff hI0).mpr ht₀
    have hc1 : g * δ₀ * g⁻¹ ∈ GammaPrincipal P 1 cl := by
      refine ⟨(GL2Plus F).mul_mem ((GL2Plus F).mul_mem hg hδ₀_pos) ((GL2Plus F).inv_mem hg),
        h⁻¹ * diagEmb δ₀ * h, hconj ⟨diagEmb δ₀, hδ₀_I0, rfl⟩, ?_⟩
      change componentRep P cl * (h⁻¹ * diagEmb δ₀ * h) * (componentRep P cl)⁻¹ = _
      simp [h, map_mul, map_inv, mul_assoc]
    have hmem : g * (δ₀ ^ d) * g⁻¹ ∈ Γ := by
      have hp : (⟨g * δ₀ * g⁻¹, hc1⟩ : GammaPrincipal P 1 cl) ^ d ∈ N := Subgroup.pow_index_mem N _
      have h1 : (g * δ₀ * g⁻¹) ^ d ∈ Γ := (Γ.subgroupOf (GammaPrincipal P 1 cl)).normalCore_le hp
      rwa [conj_pow] at h1
    have hδ_pow : ∀ n : ℕ, Matrix.GeneralLinearGroup.upperRightHom ((n : F) * algebraMap (𝓞 F) F t₀) = δ₀ ^ n := by
      intro n; induction n with
      | zero => apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
      | succ n ih =>
        rw [pow_succ, ← ih, Nat.cast_succ, add_mul, one_mul]
        apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [δ₀, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
    have hδ_pos : δ₀ ^ d ∈ GL2Plus F := (GL2Plus F).pow_mem hδ₀_pos d
    have hsl : slash k (δ₀ ^ d) (slash k g φ) = slash k g φ := by
      rw [← slash_mul k hg hδ_pos, show g * δ₀ ^ d = (g * δ₀ ^ d * g⁻¹) * g by group,
        slash_mul k (hΓ_le hmem).1 hg, hinv _ hmem]
    have hs := congrFun hsl z; rw [← hδ_pow d, slash_upperRightHom] at hs; exact hs
  let M_dual : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.dual ℤ ℚ (I_d : FractionalIdeal (𝓞 F)⁰ F)
  have hM_ne : M_dual ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ I_d.ne_zero
  let M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 M_dual hM_ne
  let Q : FormalQSeries F M_q ℂ := ⟨fun ν ↦ fourierCoeff I_d (slash k g φ) ν.1⟩
  refine ⟨M_q, Q, fun τ ↦ ?_⟩
  have hhs := hasSum_fourier_of_isBigO (hhol.slash k hg) hper hbdd τ
  let incl : PosSupport M_q → {x : F // x ∈ M_dual} := fun ν ↦ ⟨ν.1, ν.2.1⟩
  have hinj : Function.Injective incl :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : {x : F // x ∈ M_dual} ↦ z.1) h)
  have hsupp : ∀ b : {x : F // x ∈ M_dual}, b ∉ Set.range incl →
      fourierCoeff I_d (slash k g φ) b.1 * eF b.1 τ = 0 := by
    intro b hb
    have h0 : fourierCoeff I_d (slash k g φ) b.1 = 0 := by
      by_contra hne
      exact hb ⟨⟨b.1, b.2, fourierCoeff_support_totallyPositive_of_isBigO (hhol.slash k hg) hper hbdd hne⟩, rfl⟩
    rw [h0, zero_mul]
  have hhs_pos : HasSum (fun ν : PosSupport M_q ↦ Q.coeff ν * eF ν.1 τ) (slash k g φ τ) :=
    (hinj.hasSum_iff hsupp).mpr hhs
  exact ⟨hhs_pos.summable.norm, hhs_pos⟩

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
