module

public import Lib.HilbertGalois.Carayol.CarayolComplexCurve
public import Lib.HilbertGalois.Carayol.CarayolQuatUHPCompact
import Lib.HilbertGalois.Carayol.CarayolQuatCongruenceStab

/-!
# Compactness of the components `Γ_g \ ℍ` of the Carayol Shimura curve

For `[F : ℚ] ≥ 2`, an indefinite Shimura-curve quaternion algebra `D`, an open level
`K ≤ D.adelicOrderUnits 𝒪` and `g ∈ Dˣ(𝔸_F^f)`, the arithmetic group `Γ_g = Dˣ⁺ ∩ g K g⁻¹`
(`gammaStab`) has a compact fundamental set in `ℍ`. This combines `exists_isCompact_uhp_quatLatticeStab`
for `L_g` with the finite index statement `exists_quatLattice_gammaStab_finiteIndex`: a finite union of
translates of a compact set is compact.

* `nrd_one_mem_plusGroup`: elements of reduced norm `1` lie in `Dˣ⁺`.
* `exists_isCompact_uhp_gammaStab`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion

namespace Lib.HilbertGalois.Carayol

section QuatGammaCompact

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Units of reduced norm `1` lie in `Dˣ⁺`. -/
theorem nrd_one_mem_plusGroup {D : QuatAlg F} (τ₀ : InfinitePlace F) {γ : D.Carrier}
    (hγ : D.nrd γ = 1) : quatUnitOfNrdOne D γ hγ ∈ D.plusGroup τ₀ := by
  show 0 < realEmb τ₀ (D.nrd γ)
  rw [hγ, map_one]
  exact zero_lt_one

/-- **Compact components.** Some compact `Kc ⊆ ℍ` meets every orbit of `Γ_g = Dˣ⁺ ∩ g K g⁻¹`. -/
theorem exists_isCompact_uhp_gammaStab {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {K : Subgroup D.QuatAdelic}
    (hKo : IsOpen (K : Set D.QuatAdelic)) (hK : K ≤ D.adelicOrderUnits 𝒪) (g : D.QuatAdelic) :
    ∃ Kc : Set UpperHalfPlane, IsCompact Kc ∧ ∀ z : UpperHalfPlane,
      ∃ γ : gammaStab D τ₀ K g, D.toGL2Real τ₀ hsplit γ.1.1 • z ∈ Kc := by
  obtain ⟨L, hL, s, hs, hfin⟩ := exists_quatLattice_gammaStab_finiteIndex 𝒪 hKo hK g
  obtain ⟨K₀, hK₀, hcov⟩ := exists_isCompact_uhp_quatLatticeStab hF hindef hsplit hL
  refine ⟨⋃ δ : s, (fun w : UpperHalfPlane ↦
      D.toGL2Real τ₀ hsplit (quatUnitOfNrdOne D δ.1 (hs δ.1 δ.2).1)⁻¹ • w) '' K₀, ?_, ?_⟩
  · exact isCompact_iUnion fun δ ↦
      hK₀.image (continuous_const_smul (D.toGL2Real τ₀ hsplit (quatUnitOfNrdOne D δ.1 (hs δ.1 δ.2).1)⁻¹))
  · intro z
    obtain ⟨γ, hγ, hz⟩ := hcov z
    obtain ⟨δ, hδ, h_sγδ, hgK⟩ := hfin (star γ) (star_mem_quatLatticeStab hγ)
    let u : D.plusGroup τ₀ :=
      ⟨quatUnitOfNrdOne D (star γ * δ) h_sγδ.1, nrd_one_mem_plusGroup τ₀ h_sγδ.1⟩
    have hu_mem : u ∈ gammaStab D τ₀ K g := hgK
    refine ⟨⟨u⁻¹, (gammaStab D τ₀ K g).inv_mem hu_mem⟩, ?_⟩
    have h_eq : (u⁻¹ : D.plusGroup τ₀).1 =
        (quatUnitOfNrdOne D δ (hs δ hδ).1)⁻¹ * quatUnitOfNrdOne D γ hγ.1 := by
      apply Units.ext
      change star (star γ * δ) = star δ * γ
      rw [star_mul, star_star]
    rw [h_eq, map_mul, mul_smul]
    exact Set.mem_iUnion.mpr ⟨⟨δ, hδ⟩, _, hz, rfl⟩

end QuatGammaCompact

end Lib.HilbertGalois.Carayol
