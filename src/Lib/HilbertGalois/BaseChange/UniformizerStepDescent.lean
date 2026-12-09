module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.BaseChange.CyclicBaseChangeStep
public import Lib.HilbertGalois.BaseChange.TotallyRealCyclicStep
public import Lib.HilbertGalois.BaseChange.UniformizerStepLine
public import Lib.HilbertGalois.BaseChange.UniformizerTower
public import Lib.HilbertGalois.BaseChange.UnramifiedOrdinarity
public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura
import Lib.ClassField.Local.ArtinMap
import Lib.HilbertGalois.BaseChange.UniformizerStepInduction
import Lib.HilbertGalois.Carayol.UniquePlaceBaseChangeGlue
import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Cyclic Galois descent of the unique ordinary eigenline `V_x`

Descends the unique 1-dimensional `D_x`-line one Galois cyclic prime-degree step at a time (where
`IsGalois F L₁` gives `D_{L₁} ⊴ D_F` directly, avoiding non-Galois towers):
1. `descend_unique_line_one_cyclic_step`: descends `∃! V₁` over `D_{L₁}` to `∃! V_x` over `D_F`
   (`IsUniformizerOrdinaryLine.conj_restrict` + uniqueness give `D_F`-stability, then
   `IsUniformizerOrdinaryLine.descend` / `.restrict` from `UniformizerStepLine`).
2. `exists_unique_decomp_invariant_line_at_uniformizer`: strong induction on
   `Nat.card (localUnitChar Q.ω v).range` combining `UnramifiedOrdinarity` (base case `card = 1`,
   via `isUniformizerOrdinaryLine_iff_of_unramified`), `exists_cyclic_step_quatOrdinaryData`
   (`UniformizerStepInduction`), and `descend_unique_line_one_cyclic_step`.
Re-exports `IsUniformizerOrdinaryLine` from `UniformizerStepLine`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Lib.BrumerStark Lib.HilbertGalois.Carayol
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section UniformizerStepDescent

/-- **One-step Galois cyclic descent**: across a single Galois extension `L₁ / F` totally ramified
at `v` (`w₁ ∣ v`, `w₁.q = v.q`, `localNormAt hw₁ x₁ = x`, `ker(localUnitChar ω v) ≤ range N`),
`D_{L₁} ⊴ D_F` and uniqueness of `V₁` over `D_{L₁}` descend `∃! V₁` directly to `∃! V_x` over
`D_F`. -/
theorem descend_unique_line_one_cyclic_step {F L₁ : Type}
    [Field F] [NumberField F] [Algebra F New.Ω]
    [Field L₁] [NumberField L₁] [Algebra F L₁] [Algebra L₁ New.Ω]
    [IsScalarTower F L₁ New.Ω] [IsGalois F L₁]
    {O' : Type} [CommRing O'] [IsDomain O']
    {v : New.FinPlace F} {w₁ : New.FinPlace L₁} (hw₁ : w₁.below F = v) (hw₁_q : w₁.q = v.q)
    (ω : (New.𝔸f F)ˣ →* ℂˣ) (α_v : O')
    (hker_norm : ∀ u : (New.LocInt v)ˣ, localUnitChar ω v u = 1 →
      Units.map (New.LocInt v).subtype.toMonoidHom u ∈ (localNormAt hw₁).range)
    (x : (New.LocField v)ˣ) (x₁ : (New.LocField w₁)ˣ) (hx₁ : localNormAt hw₁ x₁ = x)
    (A : New.ClosurePlace) (hAw₁ : New.IsPlaceOver A w₁) (hAv : New.IsPlaceOver A v)
    (ρ : Gal(New.Ω/F) →* GL (Fin 2) O')
    (hL₁ : ∃! V₁ : Submodule (FractionRing O') (Fin 2 → FractionRing O'),
      IsUniformizerOrdinaryLine
        (ρ.comp ((quadFixingSubgroup F L₁).subtype.comp (quadFixingEquiv F L₁).toMonoidHom))
        (ω.comp (Units.map (New.adeleNorm F L₁))) α_v (v := w₁) A x₁ V₁) :
    ∃! V_x : Submodule (FractionRing O') (Fin 2 → FractionRing O'),
      IsUniformizerOrdinaryLine ρ ω α_v (v := v) A x V_x := by
  let _ := hAv
  obtain ⟨V₁, hV₁, hV₁_uniq⟩ := hL₁
  have hstab : ∀ g : New.decompGroup Gal(New.Ω/F) A, ∀ y ∈ V₁,
      (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O')) *ᵥ y ∈ V₁ := by
    intro g y hy
    have heq : V₁.map (Matrix.mulVecLin
        (dualDecompRepK ρ A g : Matrix (Fin 2) (Fin 2) (FractionRing O'))) = V₁ :=
      hV₁_uniq _ (hV₁.conj_restrict hw₁ hw₁_q hAw₁ g)
    exact heq ▸ Submodule.mem_map_of_mem hy
  exact ⟨V₁, hV₁.descend hw₁ hw₁_q hker_norm hx₁ hAw₁ hstab,
    fun W hW ↦ hV₁_uniq W (hW.restrict hw₁ hw₁_q hx₁ hAw₁)⟩

private lemma exists_unique_decomp_invariant_line_aux
    (hJL : QuaternionJLProp) (hCar : Carayol.CarayolSplitPrimeShimuraProp)
    {ℓ k : ℕ} [Fact ℓ.Prime] (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    (A : New.ClosurePlace) :
    ∀ (n : ℕ) {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      [Algebra F New.Ω], 2 ≤ Module.finrank ℚ F → Even (Module.finrank ℚ F) →
      ∀ {v v₀ : New.FinPlace F}, (ℓ : 𝓞 F) ∈ v.asIdeal → (ℓ : 𝓞 F) ∈ v₀.asIdeal → v ≠ v₀ →
      ∀ (Q : QuatOrdinaryData ℓ F k O' ι v) {S_bad : Finset (New.FinPlace F)}, Q.S ⊆ S_bad →
      ∀ {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'}, IsAdicContinuousRep ρ → IsSemisimpleGalRep ρ →
      (∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
        ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
          ∀ τ : Gal(New.Ω/F), New.IsFrob B u.q τ →
            ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u ∧
            ι ((ρ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q.a_S u) →
      New.IsPlaceOver A v →
      ∀ (x : (New.LocField v)ˣ), Valued.v x.val = WithZero.exp (-1) →
      Nat.card (localUnitChar Q.ω v).range = n →
      ∃! V_x : Submodule (FractionRing O') (Fin 2 → FractionRing O'),
        IsUniformizerOrdinaryLine ρ Q.ω Q.α_v (v := v) A x V_x := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro F _ _ _ _ hdeg heven v v₀ hv hv₀ hvv₀ Q S_bad hS_le ρ hρ_cont hρ_ss hmatch hA x hx hn
  obtain ⟨_, _⟩ := finite_range_localUnitChar Q.ω_open v
  have hcard_pos : 0 < Nat.card (localUnitChar Q.ω v).range := Nat.card_pos
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · omega
  · have hω_unram : localUnitChar Q.ω v = 1 := MonoidHom.ext fun u ↦ by
      have hu : localUnitChar Q.ω v u ∈ (localUnitChar Q.ω v).range := ⟨u, rfl⟩
      rw [Subgroup.card_eq_one.mp hn] at hu
      exact Subgroup.mem_bot.mp hu
    obtain ⟨W, hW_prop, hW_uniq⟩ := exists_unique_unramified_line_of_unramified_quat
      hJL hCar hdeg heven hk_odd hk3 hι hv hv₀ hvv₀ Q hω_unram hS_le hρ_cont hρ_ss hmatch A hA
    have hiff := isUniformizerOrdinaryLine_iff_of_unramified ρ Q.α_v hω_unram hA hx
    exact ⟨W, (hiff W).mpr hW_prop, fun V hV ↦ hW_uniq V ((hiff V).mp hV)⟩
  · have hcard_gt : 1 < Nat.card (localUnitChar Q.ω v).range := hn ▸ hn1
    obtain ⟨L₁, _, _, _, _, _, _, _, w₁, w₀, hw₁, Q₁, x₁,
        hdeg₁, heven₁, hw₁_q, huniq₁, hw₁_ell, hw₀_ell, hw₁w₀,
        hx₁_norm, hx₁_val, hα₁, hω₁, hker_norm, hcard₁, hρ₁_cont, hρ₁_ss, hmatch₁⟩ :=
      exists_cyclic_step_quatOrdinaryData hdeg heven hk3 hι hv hv₀ hvv₀ Q hS_le
        hρ_cont hρ_ss hmatch x hx hcard_gt
    obtain ⟨w, hAw, hw_below⟩ := hA.exists_above (L := L₁)
    have hAw₁ : New.IsPlaceOver A w₁ := huniq₁ w hw_below ▸ hAw
    have hL₁ := ih _ (hn ▸ hcard₁) hdeg₁ heven₁ hw₁_ell hw₀_ell hw₁w₀ Q₁ (fun _ h ↦ h)
      hρ₁_cont hρ₁_ss hmatch₁ hAw₁ x₁ hx₁_val rfl
    rw [hα₁, hω₁] at hL₁
    exact descend_unique_line_one_cyclic_step hw₁ hw₁_q Q.ω Q.α_v hker_norm x x₁ hx₁_norm
      A hAw₁ hA ρ hL₁

/-- **Unique uniformizer-indexed `D_F`-invariant eigenline `V_x`**: strong induction on
`Nat.card (localUnitChar Q.ω v).range`, descending one Galois cyclic prime-degree step at a time
to the unramified base case `UnramifiedOrdinarity.exists_unique_unramified_line_of_unramified_quat`. -/
theorem exists_unique_decomp_invariant_line_at_uniformizer {F : Type}
    [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
    (hJL : QuaternionJLProp) (hCar : Carayol.CarayolSplitPrimeShimuraProp)
    {ℓ : ℕ} [Fact ℓ.Prime] (hdeg : 2 ≤ Module.finrank ℚ F) (heven : Even (Module.finrank ℚ F))
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {v v₀ : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    (hvv₀ : v ≠ v₀) (Q : QuatOrdinaryData ℓ F k O' ι v)
    {S_bad : Finset (New.FinPlace F)} (hS_le : Q.S ⊆ S_bad)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ)
    (hρ_ss : IsSemisimpleGalRep ρ)
    (hmatch : ∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob B u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u ∧
          ι ((ρ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q.a_S u)
    (A : New.ClosurePlace) (hA : New.IsPlaceOver A v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1)) :
    ∃! V_x : Submodule (FractionRing O') (Fin 2 → FractionRing O'),
      IsUniformizerOrdinaryLine ρ Q.ω Q.α_v (v := v) A x V_x :=
  exists_unique_decomp_invariant_line_aux hJL hCar hk_odd hk3 hι A
    (Nat.card (localUnitChar Q.ω v).range) hdeg heven hv hv₀ hvv₀ Q hS_le
    hρ_cont hρ_ss hmatch hA x hx rfl

end UniformizerStepDescent

end Lib.HilbertGalois.BaseChange
