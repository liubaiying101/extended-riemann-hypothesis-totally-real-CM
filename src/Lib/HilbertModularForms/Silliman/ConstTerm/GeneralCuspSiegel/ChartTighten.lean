module

public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.LatticeRefinementIntegral
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Tightening a `FormalCuspChartData` (`ChartTighten`)

Tightens `D : FormalCuspChartData O toBase` from `(D.L, D.U)` to `(L₀, U₀)` with `L₀ ≤ D.L` and
`D.U ≤ U₀` (same `M_hi, W, c, section_`), relates `formalRingQ0LatAdicLiftHom`, and transfers
augmentation-locus prime containment via `isIntegral_formalRingQ0LatOfLeUnitLe` + going-up.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section AdicLiftCompat

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- When `M_hi₀ = M_hi₁`, `formalRingQ0LatOfLeUnitLe` preserves the underlying `FormalQSeries`. -/
theorem formalRingQ0LatOfLeUnitLe_val_self
    {L₀ L₁ : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (O : Type*) [CommRing O] (x : FormalRingQ0Lat L₀ M_hi hL₀ U₀ hU₀ hUL₀ O) :
    (formalRingQ0LatOfLeUnitLe hL_le (le_refl (M_hi : FractionalIdeal (𝓞 F)⁰ F)) hU_le
      (hL₀ := hL₀) (hL₁ := hL₁) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁) O x).1.1 = x.1.1 := by
  classical
  apply FormalQSeries.ext; funext ν
  change (if h : ν.1 ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F) then x.1.1.coeff ⟨ν.1, h, ν.2.2⟩ else 0) =
    x.1.1.coeff ν
  exact dite_eq_left ν.2.1

/-- Two local homs into `FormalRingQ0Lat` with the same `M_hi` and the same underlying
`FormalQSeries` induce adic-completion lifts with the same underlying `FormalQSeries`. -/
theorem formalRingQ0LatAdicLiftHom_val_eq
    {L₀ L₁ : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U₀ U₁ : Subgroup (𝓞 F)ˣ}
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {R O : Type*} [CommRing R] [IsLocalRing R]
    [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
    (ψ₀ : R →+* FormalRingQ0Lat L₀ M_hi hL₀ U₀ hU₀ hUL₀ O) [IsLocalHom ψ₀]
    (ψ₁ : R →+* FormalRingQ0Lat L₁ M_hi hL₁ U₁ hU₁ hUL₁ O) [IsLocalHom ψ₁]
    (hψ : ∀ r : R, (ψ₀ r).1.1 = (ψ₁ r).1.1)
    (x : AdicCompletion (maximalIdeal R) R) :
    (formalRingQ0LatAdicLiftHom ψ₀ x).1.1 = (formalRingQ0LatAdicLiftHom ψ₁ x).1.1 := by
  let := isAdicComplete_maximalIdeal_mvPowerSeries
    (σ := Fin (Fintype.card (InfinitePlace F))) (O := O)
  let B : DualPosBasis M_hi := (exists_dualPosBasis M_hi).some
  let emb₀ : FormalRingQ0Lat L₀ M_hi hL₀ U₀ hU₀ hUL₀ O →+* _ :=
    B.embedSeriesHom.comp ((FormalRingQ0 M_hi U₀ hU₀ O).subtype.comp
      (FormalRingQ0Lat L₀ M_hi hL₀ U₀ hU₀ hUL₀ O).subtype)
  let emb₁ : FormalRingQ0Lat L₁ M_hi hL₁ U₁ hU₁ hUL₁ O →+* _ :=
    B.embedSeriesHom.comp ((FormalRingQ0 M_hi U₁ hU₁ O).subtype.comp
      (FormalRingQ0Lat L₁ M_hi hL₁ U₁ hU₁ hUL₁ O).subtype)
  have hcomp : emb₀.comp ψ₀ = emb₁.comp ψ₁ := RingHom.ext fun r ↦
    congrArg B.embedSeriesHom (hψ r)
  have hlift : ∀ (f₀ f₁ : R →+* MvPowerSeries (Fin (Fintype.card (InfinitePlace F))) O)
      (hf₀ : (maximalIdeal R).map f₀ ≤ maximalIdeal _)
      (hf₁ : (maximalIdeal R).map f₁ ≤ maximalIdeal _), f₀ = f₁ →
      adicCompletionLiftHom (maximalIdeal R) (maximalIdeal _) f₀ hf₀ =
        adicCompletionLiftHom (maximalIdeal R) (maximalIdeal _) f₁ hf₁ := by
    rintro f _ hf₀ _ rfl; rfl
  apply FormalQSeries.ext; funext ν
  change MvPowerSeries.coeff (B.natCoord ν.1)
      (adicCompletionLiftHom (maximalIdeal R) (maximalIdeal _) (emb₀.comp ψ₀) _ x) =
    MvPowerSeries.coeff (B.natCoord ν.1)
      (adicCompletionLiftHom (maximalIdeal R) (maximalIdeal _) (emb₁.comp ψ₁) _ x)
  exact congrArg (fun g ↦ MvPowerSeries.coeff (B.natCoord ν.1) (g x)) (hlift _ _ _ _ hcomp)

/-- Finite index of `U₁` in `G` implies finite index of `U₁.subgroupOf U₀` in `U₀`. -/
lemma finiteIndex_subgroupOf_of_finiteIndex {G : Type*} [Group G]
    {U₀ U₁ : Subgroup G} [U₁.FiniteIndex] : (U₁.subgroupOf U₀).FiniteIndex := by
  have _ : Finite (G ⧸ U₁) := Subgroup.finite_quotient_of_finiteIndex
  let f : U₀ ⧸ U₁.subgroupOf U₀ → G ⧸ U₁ :=
    Quotient.lift (fun u : U₀ ↦ (u.1 : G ⧸ U₁)) fun a b hab ↦
      QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp
        ((QuotientGroup.leftRel_apply (s := U₁.subgroupOf U₀)).mp hab))
  have hf : Function.Injective f := fun q₁ q₂ hq ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hmem : a.1⁻¹ * b.1 ∈ U₁ := QuotientGroup.eq.mp hq
    exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr hmem)
  have _ : Finite (U₀ ⧸ U₁.subgroupOf U₀) := Finite.of_injective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

end AdicLiftCompat

section TightenChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}

/-- Tightened section homomorphism `Γ(Y, D.W) →+* FormalRingQ0Lat L₀ D.M_hi ... U₀ ... O`. -/
def tightenPhi (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0) :
    Γ(Y, D.W) →+* FormalRingQ0Lat L₀ D.M_hi (hL_le.trans D.hL) U₀ hU₀ hUL₀ O where
  toFun a := ⟨⟨(D.φ a).1.1, hφ_inv a⟩, hφ_supp a⟩
  map_one' := Subtype.ext <| Subtype.ext <| congrArg (fun x : D.T ↦ x.1.1) (map_one D.φ)
  map_zero' := Subtype.ext <| Subtype.ext <| congrArg (fun x : D.T ↦ x.1.1) (map_zero D.φ)
  map_mul' a b := Subtype.ext <| Subtype.ext <| congrArg (fun x : D.T ↦ x.1.1) (map_mul D.φ a b)
  map_add' a b := Subtype.ext <| Subtype.ext <| congrArg (fun x : D.T ↦ x.1.1) (map_add D.φ a b)

/-- Tightened stalk homomorphism `𝒪_{Y, D.c} →+* FormalRingQ0Lat L₀ D.M_hi ... U₀ ... O`. -/
def tightenPsi (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0) :
    Y.presheaf.stalk D.c →+* FormalRingQ0Lat L₀ D.M_hi (hL_le.trans D.hL) U₀ hU₀ hUL₀ O :=
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨D.c, D.hc_mem⟩
  letI := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
  IsLocalization.lift (S := Y.presheaf.stalk D.c)
    (g := tightenPhi D hL_le hU₀ hUL₀ hφ_inv hφ_supp)
    fun s : (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl ↦ by
      have hus : IsUnit (D.φ s.1) := by
        rw [← D.hψ_germ s.1]
        have hgs : Y.presheaf.germ D.W D.c D.hc_mem s.1 =
            algebraMap Γ(Y, D.W) (Y.presheaf.stalk D.c) s.1 := by
          rw [TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨D.c, D.hc_mem⟩]
        rw [hgs]
        exact (IsLocalization.map_units (Y.presheaf.stalk D.c) s).map D.ψ
      rw [isUnit_iff_constCoeff_formalRingQ0Lat] at hus ⊢
      exact hus

lemma tightenPsi_germ (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0) (a : Γ(Y, D.W)) :
    tightenPsi D hL_le hU₀ hUL₀ hφ_inv hφ_supp (Y.presheaf.germ D.W D.c D.hc_mem a) =
      tightenPhi D hL_le hU₀ hUL₀ hφ_inv hφ_supp a := by
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨D.c, D.hc_mem⟩
  let _ := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
  have hga : Y.presheaf.germ D.W D.c D.hc_mem a =
      algebraMap Γ(Y, D.W) (Y.presheaf.stalk D.c) a := by
    rw [TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨D.c, D.hc_mem⟩]
  rw [hga]; exact IsLocalization.lift_eq _ a

lemma tightenPsi_comp (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU_le : D.U ≤ U₀)
    (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0) :
    (formalRingQ0LatOfLeUnitLe hL_le (le_refl (D.M_hi : FractionalIdeal (𝓞 F)⁰ F)) hU_le
      (hL₀ := hL_le.trans D.hL) (hL₁ := D.hL) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := D.hUL) O).comp
        (tightenPsi D hL_le hU₀ hUL₀ hφ_inv hφ_supp) = D.ψ := by
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨D.c, D.hc_mem⟩
  let _ := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
  refine IsLocalization.ringHom_ext
    (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
  have hga : algebraMap Γ(Y, D.W) (Y.presheaf.stalk D.c) a =
      Y.presheaf.germ D.W D.c D.hc_mem a := by
    rw [TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨D.c, D.hc_mem⟩]
  simp only [RingHom.comp_apply, hga, tightenPsi_germ, D.hψ_germ]
  exact Subtype.ext <| Subtype.ext <| formalRingQ0LatOfLeUnitLe_val_self hL_le hU_le O _

lemma tightenPsi_val (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU_le : D.U ≤ U₀)
    (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0) (r : Y.presheaf.stalk D.c) :
    (tightenPsi D hL_le hU₀ hUL₀ hφ_inv hφ_supp r).1.1 = (D.ψ r).1.1 := by
  rw [← formalRingQ0LatOfLeUnitLe_val_self hL_le hU_le O
    (hL₁ := D.hL) (hUL₁ := D.hUL) (tightenPsi D hL_le hU₀ hUL₀ hφ_inv hφ_supp r)]
  exact congrArg (fun z : D.T ↦ z.1.1)
    (RingHom.congr_fun (tightenPsi_comp D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp) r)

lemma tightenPsi_isLocalHom (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU_le : D.U ≤ U₀)
    (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0) :
    IsLocalHom (tightenPsi D hL_le hU₀ hUL₀ hφ_inv hφ_supp) := ⟨fun r hr ↦ by
  have hr' := hr.map (formalRingQ0LatOfLeUnitLe hL_le (le_refl _) hU_le
    (hL₀ := hL_le.trans D.hL) (hL₁ := D.hL) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := D.hUL) O)
  rw [← RingHom.comp_apply, tightenPsi_comp D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp] at hr'
  exact isUnit_of_map_unit D.ψ r hr'⟩

/-- Tighten `D : FormalCuspChartData O toBase` from `(D.L, D.U)` to `(L₀, U₀)` with `L₀ ≤ D.L` and
`D.U ≤ U₀`, keeping `M_hi, W, c, section_` unchanged. -/
def tightenChart (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU_le : D.U ≤ U₀)
    (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0) :
    FormalCuspChartData (F := F) O toBase where
  L := L₀
  M_hi := D.M_hi
  hL := hL_le.trans D.hL
  U := U₀
  hU := hU₀
  hUL := hUL₀
  W := D.W
  hW := D.hW
  φ := tightenPhi D hL_le hU₀ hUL₀ hφ_inv hφ_supp
  hφ_inj a b hab := D.hφ_inj <| Subtype.ext <| Subtype.ext <| congrArg (fun x ↦ x.1.1) hab
  hφ_base o := OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le (le_refl _) hU_le
    (hL₀ := hL_le.trans D.hL) (hL₁ := D.hL) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := D.hUL) O <| by
      rw [formalRingQ0LatOfLeUnitLe_constHom hL_le (le_refl _) hU_le O o, ← D.hφ_base o]
      exact Subtype.ext <| Subtype.ext <| formalRingQ0LatOfLeUnitLe_val_self hL_le hU_le O _
  c := D.c
  hc_mem := D.hc_mem
  ψ := tightenPsi D hL_le hU₀ hUL₀ hφ_inv hφ_supp
  instLocal := tightenPsi_isLocalHom D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp
  hψ_inj r₁ r₂ h := D.hψ_inj <| Subtype.ext <| Subtype.ext <|
    (tightenPsi_val D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp r₁).symm.trans
      ((congrArg (fun x ↦ x.1.1) h).trans (tightenPsi_val D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp r₂))
  hψ_germ := tightenPsi_germ D hL_le hU₀ hUL₀ hφ_inv hφ_supp
  hϖ_compat o := OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le (le_refl _) hU_le
    (hL₀ := hL_le.trans D.hL) (hL₁ := D.hL) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := D.hUL) O <| by
      rw [← RingHom.comp_apply, tightenPsi_comp D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp, D.hϖ_compat,
        formalRingQ0LatOfLeUnitLe_constHom hL_le (le_refl _) hU_le O o]
  hint t := by
    let _ := tightenPsi_isLocalHom D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp
    let ι_T : FormalRingQ0Lat L₀ D.M_hi (hL_le.trans D.hL) U₀ hU₀ hUL₀ O →+* D.T :=
      formalRingQ0LatOfLeUnitLe hL_le (le_refl (D.M_hi : FractionalIdeal (𝓞 F)⁰ F)) hU_le
        (hL₀ := hL_le.trans D.hL) (hL₁ := D.hL) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := D.hUL) O
    have hι_inj : Function.Injective ι_T :=
      OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le (le_refl _) hU_le
        (hL₀ := hL_le.trans D.hL) (hL₁ := D.hL) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := D.hUL) O
    have hι_Φ : ι_T.comp (formalRingQ0LatAdicLiftHom
        (tightenPsi D hL_le hU₀ hUL₀ hφ_inv hφ_supp)) = formalRingQ0LatAdicLiftHom D.ψ :=
      RingHom.ext fun x ↦ Subtype.ext <| Subtype.ext <|
        (formalRingQ0LatOfLeUnitLe_val_self hL_le hU_le O _).trans
          (formalRingQ0LatAdicLiftHom_val_eq _ D.ψ
            (tightenPsi_val D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp) x)
    obtain ⟨P, hP_mon, hP_ev⟩ := D.hint (ι_T t)
    exact ⟨P, hP_mon, hι_inj (by rw [Polynomial.hom_eval₂, map_zero, hι_Φ, hP_ev])⟩
  hinj x y hxy := by
    let _ := tightenPsi_isLocalHom D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp
    have hval (z) := formalRingQ0LatAdicLiftHom_val_eq
      (tightenPsi D hL_le hU₀ hUL₀ hφ_inv hφ_supp) D.ψ
      (tightenPsi_val D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp) z
    exact D.hinj <| Subtype.ext <| Subtype.ext <|
      (hval x).symm.trans ((congrArg (fun w ↦ w.1.1) hxy).trans (hval y))

/-- Canonical inclusion `(tightenChart D ...).T →+* D.T`. -/
def tightenChartIncl (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU_le : D.U ≤ U₀)
    (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0) :
    (tightenChart D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp).T →+* D.T :=
  formalRingQ0LatOfLeUnitLe hL_le (le_refl (D.M_hi : FractionalIdeal (𝓞 F)⁰ F)) hU_le
    (hL₀ := hL_le.trans D.hL) (hL₁ := D.hL) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := D.hUL) O

theorem tightenChartIncl_comp_adicLiftHom (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU_le : D.U ≤ U₀)
    (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0) :
    (tightenChartIncl D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp).comp
        (formalRingQ0LatAdicLiftHom (tightenChart D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp).ψ) =
      formalRingQ0LatAdicLiftHom D.ψ := by
  let _ := tightenPsi_isLocalHom D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp
  refine RingHom.ext fun x ↦ Subtype.ext <| Subtype.ext ?_
  exact (formalRingQ0LatOfLeUnitLe_val_self hL_le hU_le O _).trans
    (formalRingQ0LatAdicLiftHom_val_eq (tightenPsi D hL_le hU₀ hUL₀ hφ_inv hφ_supp) D.ψ
      (tightenPsi_val D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp) x)

/-- Augmentation-ideal prime containment transfers from `D` to `tightenChart D` by going-up along
the injective integral extension `tightenChartIncl`. -/
theorem tightenChart_aug_prime (D : FormalCuspChartData (F := F) O toBase)
    {L₀ : Submodule ℤ F} (hL_le : L₀ ≤ D.L)
    {U₀ : Subgroup (𝓞 F)ˣ} (hU_le : D.U ≤ U₀)
    (hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀)
    (hφ_inv : ∀ (a : Γ(Y, D.W)) (u : U₀),
      FormalQSeries.smulUnit u.1 (hU₀ u.2) (D.φ a).1.1 = (D.φ a).1.1)
    (hφ_supp : ∀ (a : Γ(Y, D.W)) (ν : PosSupport D.M_hi),
      ν.1 ∉ L₀ → (D.φ a).1.1.coeff ν = 0)
    [CharZero O] [D.U.FiniteIndex]
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ D.L, (d_lat : ℤ) • ν ∈ L₀)
    {K : Ideal (AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c))}
    (haug : ∀ Q : Ideal D.T, Q.IsPrime →
      Q.comap (formalRingQ0LatAdicLiftHom D.ψ) = K → FormalRingQ0Lat.augIdeal O ≤ Q)
    (Q₀ : Ideal (tightenChart D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp).T) (hQ₀ : Q₀.IsPrime)
    (hQ₀_comap : Q₀.comap (formalRingQ0LatAdicLiftHom
      (tightenChart D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp).ψ) = K) :
    FormalRingQ0Lat.augIdeal O ≤ Q₀ := by
  let D₀ := tightenChart D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp
  let ι_T : D₀.T →+* D.T := tightenChartIncl D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp
  have _ : (D.U.subgroupOf U₀).FiniteIndex := finiteIndex_subgroupOf_of_finiteIndex
  have hι_int : ι_T.IsIntegral :=
    isIntegral_formalRingQ0LatOfLeUnitLe hL_le (le_refl _) hd hd_mem hU_le O
  have hι_inj : Function.Injective ι_T :=
    OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le (le_refl _) hU_le O
  let _ : Algebra D₀.T D.T := ι_T.toAlgebra
  have _ : Algebra.IsIntegral D₀.T D.T := ⟨hι_int⟩
  have hdisj : (⊥ : Ideal D.T).comap (algebraMap D₀.T D.T) ≤ Q₀ := fun x hx ↦ by
    have : x = 0 := hι_inj ((Ideal.mem_bot.mp hx).trans (map_zero ι_T).symm)
    rw [this]; exact Q₀.zero_mem
  obtain ⟨Q₁, -, hQ₁_prime, hQ₁_comap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (S := D.T) Q₀ ⊥ hdisj
  have hQ₁_K : Q₁.comap (formalRingQ0LatAdicLiftHom D.ψ) = K := by
    ext z
    have hcomp := RingHom.congr_fun
      (tightenChartIncl_comp_adicLiftHom D hL_le hU_le hU₀ hUL₀ hφ_inv hφ_supp) z
    rw [← hQ₀_comap, ← hQ₁_comap]
    exact (Iff.of_eq (congrArg (· ∈ Q₁) hcomp)).symm
  intro x hx
  rw [← hQ₁_comap]
  refine haug Q₁ hQ₁_prime hQ₁_K ?_
  have hval := formalRingQ0LatOfLeUnitLe_val_self hL_le hU_le O
    (hL₀ := hL_le.trans D.hL) (hL₁ := D.hL) (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := D.hUL) x
  exact (congrArg (fun q : FormalQSeries F D.M_hi O ↦ q.coeff (PosSupport.zero D.M_hi)) hval).trans hx

end TightenChart

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
