module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericPointData
public import Lib.HilbertModularForms.Silliman.ConstTerm.PullbackAffineSections
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ComplexChartRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Complex Chart Maps and Ideal Generation (`ComplexChartRingHom`)

Provides abstract complex chart homomorphisms over any `FormalCuspChartData O' toBase`:
`complexBaseHom`, `chartToB`, `chartQExpℂ`, `chartQExpℂ_algebraMap`, `chartQExpℂ_compat`, and
`chartQExpℂ_maxGen`, together with `FormalRingQ0Lat` constant-term coefficient helpers.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing NumberField TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ComplexChartHom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma constCoeffHom_constHom_gen {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type*) [CommRing R] (r : R) :
    FormalRingQ0Lat.constCoeffHom (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U_sub) (hU := hU)
      (hUL := hUL) R (FormalRingQ0Lat.constHom R r) = r := by
  classical
  change (if PosSupport.zero M_hi = PosSupport.zero M_hi then r else 0) = r
  split_ifs with h
  · rfl
  · exact absurd rfl h

lemma formalRingQ0LatMap_constHom_gen {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    formalRingQ0LatMap L M_hi hL U_sub hU hUL f (FormalRingQ0Lat.constHom R r) =
      FormalRingQ0Lat.constHom S (f r) := by
  classical
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  change f (if ν = PosSupport.zero M_hi then r else 0) = if ν = PosSupport.zero M_hi then f r else 0
  split_ifs
  · rfl
  · exact map_zero f

lemma constCoeffHom_iotaT_gen {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase) (a : Γ(Y, D.W)) :
    FormalRingQ0Lat.constCoeffHom (FractionRing O') (D.genericChartHom a) =
      algebraMap O' (FractionRing O') (D.evalHom a) := rfl

private lemma chartQExpℂ_maxGen_abstract {R B T : Type*} [CommRing R] [CommRing B] [CommRing T]
    [Algebra R ℂ] [Algebra R B] (Q : ℂ ⊗[R] B →+* T) (π : T →+* ℂ) (ev : B →+* R)
    (ι : B →+* ℂ ⊗[R] B) (hι : ∀ a : B, ι a = (1 : ℂ) ⊗ₜ[R] a)
    (hQ_left : ∀ c : ℂ, π (Q (algebraMap ℂ (ℂ ⊗[R] B) c)) = c)
    (hπ_right : ∀ a : B, π (Q (ι a)) = algebraMap R ℂ (ev a))
    (hev_base : ∀ r : R, ev (algebraMap R B r) = r) :
    (RingHom.ker π).comap Q ≤ (RingHom.ker ev).map ι := by
  let π₀ : ℂ ⊗[R] B →+* ℂ := π.comp Q
  have hsub (x : ℂ ⊗[R] B) :
      x - algebraMap ℂ (ℂ ⊗[R] B) (π₀ x) ∈ (RingHom.ker ev).map ι := by
    induction x using TensorProduct.inductionOn with
    | add u v hu hv =>
      rw [π₀.map_add, map_add, show u + v - (algebraMap ℂ _ (π₀ u) + algebraMap ℂ _ (π₀ v)) =
        (u - algebraMap ℂ _ (π₀ u)) + (v - algebraMap ℂ _ (π₀ v)) by abel]
      exact Ideal.add_mem _ hu hv
    | tmul c a =>
      have hc1 : c ⊗ₜ[R] a = algebraMap ℂ (ℂ ⊗[R] B) c * ι a := by
        rw [hι a]; change c ⊗ₜ[R] a = (c ⊗ₜ[R] (1 : B)) * ((1 : ℂ) ⊗ₜ[R] a)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have hπ_tmul : π₀ (c ⊗ₜ[R] a) = c * algebraMap R ℂ (ev a) := by
        change π (Q (c ⊗ₜ[R] a)) = _; rw [hc1, Q.map_mul, π.map_mul, hQ_left c, hπ_right a]
      have hrew : c ⊗ₜ[R] a - algebraMap ℂ (ℂ ⊗[R] B) (π₀ (c ⊗ₜ[R] a)) =
          algebraMap ℂ (ℂ ⊗[R] B) c * ι (a - algebraMap R B (ev a)) := by
        rw [hπ_tmul, hι]
        change c ⊗ₜ[R] a - (c * algebraMap R ℂ (ev a)) ⊗ₜ[R] (1 : B) =
          (c ⊗ₜ[R] (1 : B)) * ((1 : ℂ) ⊗ₜ[R] (a - algebraMap R B (ev a)))
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub]
        rw [mul_comm c, ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rw [hrew]
      refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
      rw [RingHom.mem_ker, ev.map_sub, hev_base, sub_self]
  intro b hb
  have h1 := hsub b
  have hb0 : π₀ b = 0 := hb
  rwa [hb0, map_zero, sub_zero] at h1

variable {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

/-- Base-ring restriction `O' →+* ℂ` from `φ : FractionRing O' →+* ℂ`. -/
abbrev complexBaseHom (O' : Type) [CommRing O'] (φ : FractionRing O' →+* ℂ) : O' →+* ℂ :=
  φ.comp (algebraMap O' (FractionRing O'))

/-- Canonical map `toB : Γ(Y, D.W) →+* ℂ ⊗[O'] Γ(Y, D.W)` (`a ↦ 1 ⊗ₜ a`). -/
def chartToB (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ) :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    Γ(Y, D.W) →+* ℂ ⊗[O'] Γ(Y, D.W) :=
  letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  Algebra.TensorProduct.includeRight.toRingHom

/-- Complex `q`-expansion homomorphism `qExp_ℂ : ℂ ⊗[O'] Γ(Y, D.W) →+* FormalRingQ0Lat ... ℂ`. -/
def chartQExpℂ (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ) :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    ℂ ⊗[O'] Γ(Y, D.W) →+* FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ :=
  letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  letI : Algebra O' (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ) :=
    ((FormalRingQ0Lat.constHom ℂ).comp (complexBaseHom O' φ)).toAlgebra
  let fL : ℂ →ₐ[O'] FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ :=
    { toRingHom := FormalRingQ0Lat.constHom ℂ, commutes' := fun _ ↦ rfl }
  let fR : Γ(Y, D.W) →ₐ[O'] FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ :=
    { toRingHom := (formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ).comp D.genericChartHom
      commutes' := fun r ↦ by
        change formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ
            (D.genericChartHom (openBaseRingHom toBase D.W r)) =
          FormalRingQ0Lat.constHom ℂ (complexBaseHom O' φ r)
        rw [D.genericChartHom_base, formalRingQ0LatMap_constHom_gen]
        rfl }
  (Algebra.TensorProduct.lift fL fR fun _ _ ↦ Commute.all _ _).toRingHom

lemma chartQExpℂ_algebraMap (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ)
    (c : ℂ) :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    chartQExpℂ D φ (algebraMap ℂ (ℂ ⊗[O'] Γ(Y, D.W)) c) =
      FormalRingQ0Lat.constHom (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL) (U := D.U)
        (hU := D.hU) (hUL := D.hUL) ℂ c := by
  let _ : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  let _ : Algebra O' (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ) :=
    ((FormalRingQ0Lat.constHom ℂ).comp (complexBaseHom O' φ)).toAlgebra
  change chartQExpℂ D φ (c ⊗ₜ[O'] 1) = _
  dsimp only [chartQExpℂ]
  change (Algebra.TensorProduct.lift _ _ _) (c ⊗ₜ[O'] 1) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

lemma chartQExpℂ_compat (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ)
    (a : Γ(Y, D.W)) :
    chartQExpℂ D φ (chartToB D φ a) =
      formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ (D.genericChartHom a) := by
  let _ : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  let _ : Algebra O' (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ) :=
    ((FormalRingQ0Lat.constHom ℂ).comp (complexBaseHom O' φ)).toAlgebra
  change chartQExpℂ D φ (1 ⊗ₜ[O'] a) = _
  dsimp only [chartQExpℂ]
  change (Algebra.TensorProduct.lift _ _ _) (1 ⊗ₜ[O'] a) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl

lemma chartQExpℂ_maxGen (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ) :
    letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
    letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
    (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL) (U := D.U)
      (hU := D.hU) (hUL := D.hUL) ℂ).comap (chartQExpℂ D φ) ≤
      (RingHom.ker D.evalHom).map (chartToB D φ) := by
  let _ : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  let _ : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  refine chartQExpℂ_maxGen_abstract (chartQExpℂ D φ) (FormalRingQ0Lat.constCoeffHom ℂ) D.evalHom
    (chartToB D φ) (fun _ ↦ rfl) (fun c ↦ ?_) (fun a ↦ ?_) D.evalHom_base
  · rw [chartQExpℂ_algebraMap, constCoeffHom_constHom_gen]
  · rw [chartQExpℂ_compat]
    change φ (FormalRingQ0Lat.constCoeffHom (FractionRing O') (D.genericChartHom a)) = _
    rw [constCoeffHom_iotaT_gen]; rfl

end ComplexChartHom

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
