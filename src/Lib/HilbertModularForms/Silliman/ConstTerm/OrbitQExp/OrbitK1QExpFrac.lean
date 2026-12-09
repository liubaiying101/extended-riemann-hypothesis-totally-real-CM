module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BorelQSeries
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Nagata

/-!
# Unit Action on `Frac(FormalQSeries)` and Analytic Uniqueness (`OrbitK1QExpFrac`)

1. `smulUnit_injective`, `smulUnitFrac`, `smulUnitFrac_algebraMap`, `unitSq_mem_totallyPositive`,
   `isConvergentQSeries_smulUnit`, `mapFormalQSeries_smulUnit`.
2. `formalQSeries_eq_zero_of_analytic_nhd`: analytic uniqueness on `halfSpaceSet F`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section SmulUnitFrac

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma smulUnit_injective (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {R : Type*} [CommRing R]
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    Function.Injective (FormalQSeries.smulUnit (M := M) (R := R) u hu) := by
  intro f g hfg
  ext ν
  have h1 := congrArg (fun s : FormalQSeries F M R ↦ s.coeff (PosSupport.smulUnit u hu ν)) hfg
  change f.coeff (PosSupport.smulUnit u⁻¹ (inv_mem hu) (PosSupport.smulUnit u hu ν)) =
    g.coeff (PosSupport.smulUnit u⁻¹ (inv_mem hu) (PosSupport.smulUnit u hu ν)) at h1
  have hcan : PosSupport.smulUnit u⁻¹ (inv_mem hu) (PosSupport.smulUnit u hu ν) = ν := Subtype.ext <| by
    change (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * (((u : 𝓞 F) : F) * ν.1) = ν.1
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  rwa [hcan] at h1

/-- Induced automorphism of `FractionRing (FormalQSeries F M R)` from `FormalQSeries.smulUnit`. -/
def smulUnitFrac (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {R : Type*} [CommRing R] [IsDomain R]
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
    FractionRing (FormalQSeries F M R) →+* FractionRing (FormalQSeries F M R) :=
  letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
  IsFractionRing.lift
    (g := (algebraMap (FormalQSeries F M R) (FractionRing (FormalQSeries F M R))).comp
      (FormalQSeries.smulUnit u hu))
    ((IsFractionRing.injective (FormalQSeries F M R) (FractionRing (FormalQSeries F M R))).comp
      (smulUnit_injective M u hu))

lemma smulUnitFrac_algebraMap (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {R : Type*} [CommRing R] [IsDomain R]
    (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (f : FormalQSeries F M R) :
    letI : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
    smulUnitFrac M u hu (algebraMap (FormalQSeries F M R) (FractionRing (FormalQSeries F M R)) f) =
      algebraMap (FormalQSeries F M R) (FractionRing (FormalQSeries F M R))
        (FormalQSeries.smulUnit u hu f) := by
  let : IsDomain (FormalQSeries F M R) := isDomain_formalQSeries
  dsimp only [smulUnitFrac]
  exact IsFractionRing.lift_algebraMap _ f

omit [NumberField.IsTotallyReal F] in
lemma unitSq_mem_totallyPositive (u : (𝓞 F)ˣ) :
    u ^ 2 ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
  rw [NumberField.mem_totallyPositiveIntegerUnits, NumberField.isTotallyPositive_iff]
  intro w hw
  have hcast : ((u ^ 2 : (𝓞 F)ˣ) : F) = ((u : 𝓞 F) : F) ^ 2 := by
    rw [Units.val_pow_eq_pow_val, map_pow]
  rw [hcast, map_pow]
  have hu0 : InfinitePlace.embedding_of_isReal hw ((u : 𝓞 F) : F) ≠ 0 := by
    intro h0
    have h1 : ((u : 𝓞 F) : F) = 0 := (InfinitePlace.embedding_of_isReal hw).injective (by simp [h0])
    have h2 : (u : 𝓞 F) = 0 := IsFractionRing.injective (𝓞 F) F (by simp [h1])
    exact u.ne_zero h2
  exact sq_pos_of_ne_zero hu0

lemma isConvergentQSeries_smulUnit {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    {f : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (hf : IsConvergentQSeries f Ffn) :
    let uF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
    IsConvergentQSeries (FormalQSeries.smulUnit u hu f) (fun τ ↦ Ffn (diagGLF uF 1 • τ)) := by
  intro uF
  have hpos : NumberField.IsTotallyPositive (uF : F) := NumberField.mem_totallyPositiveIntegerUnits.mp hu
  have hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), (uF : F) * ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F) :=
    fun ν hν ↦ by simpa [uF, Algebra.smul_def] using Submodule.smul_mem _ (u : 𝓞 F) hν
  have heq_mat : diagGLF uF 1 = borelMat (uF : F) 0 uF.ne_zero := by
    apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF, borelMat_coe]
  have heq_ser : FormalQSeries.smulUnit u hu f = borelQSeriesHom hpos 0 hMs f := by
    ext ν
    have hmem : (uF : F)⁻¹ * ν.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
      have huinv : (uF : F)⁻¹ = (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) := by
        rw [← Units.val_inv_eq_inv_val]; rfl
      rw [huinv]; simpa [Algebra.smul_def] using Submodule.smul_mem _ ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ν.2.1
    change f.coeff (PosSupport.smulUnit u⁻¹ (inv_mem hu) ν) =
      if h : (uF : F)⁻¹ * ν.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then
        f.coeff (posSupportInv hpos ν h) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((uF : F)⁻¹ * ν.1 * 0) : ℂ))
      else 0
    rw [dite_eq_left hmem]
    have hsub : posSupportInv hpos ν hmem = PosSupport.smulUnit u⁻¹ (inv_mem hu) ν := Subtype.ext <| by
      change (uF : F)⁻¹ * ν.1 = (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1
      rw [← Units.val_inv_eq_inv_val]; rfl
    simp [hsub]
  rw [heq_ser, heq_mat]
  exact isConvergentQSeries_borelQSeriesHom hpos 0 hMs hf

lemma mapFormalQSeries_smulUnit {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (u : (𝓞 F)ˣ)
    (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (f : FormalQSeries F M R) :
    TateCuspData.mapFormalQSeries φ (FormalQSeries.smulUnit u hu f) =
      FormalQSeries.smulUnit u hu (TateCuspData.mapFormalQSeries φ f) :=
  FormalQSeries.ext (funext fun _ ↦ rfl)

lemma formalQSeries_eq_zero_of_analytic_nhd {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {K : Type*} [CommRing K] {φ : K →+* ℂ} (hφ : Function.Injective φ)
    {S : FormalQSeries F M K} {fS : HilbertHalfSpace F → ℂ}
    (hconv : IsConvergentQSeries (TateCuspData.mapFormalQSeries φ S) fS)
    (han : AnalyticOnNhd ℂ (fun z ↦ fS (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F))
    {τ₀ : HilbertHalfSpace F}
    (hev : ∀ᶠ z in 𝓝 (fun w ↦ (τ₀ w : ℂ)), fS (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0) :
    S = 0 := by
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isConnected_halfSpaceSet.isPreconnected (fun w ↦ (τ₀ w).im_pos) hev
  have hfn0 : fS = 0 := funext fun τ ↦ by
    have hτ : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    simpa only [hτ, Pi.zero_apply] using hzero (fun w ↦ (τ w).im_pos)
  rw [hfn0] at hconv
  exact FormalQSeries.ext (funext fun ν ↦ hφ ((congrArg (fun q : FormalQSeries F M ℂ ↦ q.coeff ν)
    (formalQSeries_eq_zero_of_isConvergentQSeries_zero hconv)).trans (map_zero φ).symm))

end SmulUnitFrac

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
