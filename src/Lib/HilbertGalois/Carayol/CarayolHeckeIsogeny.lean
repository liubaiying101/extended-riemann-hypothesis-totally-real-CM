module

public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Shimura.CongruenceRelation.KernelReduction
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower

/-!
# Local Carayol Hecke isogenies & Morita `e₁₁ A[wE]` kernel properties

Packages `CarayolPolarizedIsogeny` between `CarayolThetaObject`s over a valuative arc `V ⊆ ℂ`
and proves three kernel/multiplier building blocks for the degree-2 congruence relation:
* `carayol_heckeIsogeny_ker_card_on_morita`: under a Morita identification of `e₁₁ A[wE](ℂ)` with
  `(ResField wE)²`, a kernel matching subspace `A` has cardinality `wE.q ^ (finrank A)`,
* `carayol_heckeIsogeny_ker_annihilator_of_dual`: a dual isogeny `ψ ≫ ψ' = μ • 𝟙` forces `μ` to
  kill every `T`-point of `ker ψ`,
* `carayol_heckeIsogeny_ker_factors_of_complex_points`: Cartier density on `ker ψ` over a
  `New.ValuativeArc V` (Carayol wrapper of `New.Variety.ker_factors_of_points`).
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Submodule
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

section HeckeIsogeny

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- An `𝓞 E_d`-linear polarized isogeny between two `CarayolThetaObject`s over a base scheme `T`,
with polarization multiplier `mult : ℕ`. -/
structure CarayolPolarizedIsogeny {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] {H : Type} [AddCommGroup H] [Finite H]
    {Lg : AddSubgroup H} {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev]
    {inclH : H →+ Lev} {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ} {T : Scheme}
    (y y' : CarayolThetaObject X T) where
  hom : y.groupScheme ⟶ y'.groupScheme
  [isLinear : New.IsLinear (R := 𝓞 (cmCompositum F d)) hom]
  [isIsogeny : New.IsIsogeny hom]
  mult : ℕ
  pull_picClass : New.Pic.pull hom.left y'.lineBundle.picClass = mult • y.lineBundle.picClass

attribute [instance] CarayolPolarizedIsogeny.isLinear CarayolPolarizedIsogeny.isIsogeny

/-- On the Morita `wE`-torsion summand identified via `e : (Fin 2 → ResField wE) ≃+ M`, if an
isogeny `ψ` cuts out the subspace `A ≤ (ResField wE)²`, then the kernel inside `M` has exact
cardinality `wE.q ^ Module.finrank (ResField wE) A`. -/
theorem carayol_heckeIsogeny_ker_card_on_morita {E : Type} [Field E] [NumberField E]
    (wE : New.FinPlace E) {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (e : (Fin 2 → New.ResField wE) ≃+ M) (ψ : M →+ N)
    (A : Submodule (New.ResField wE) (Fin 2 → New.ResField wE))
    (hker : ∀ x : Fin 2 → New.ResField wE, ψ (e x) = 0 ↔ x ∈ A) :
    Nat.card {m : M // ψ m = 0} = wE.q ^ Module.finrank (New.ResField wE) A := by
  let equiv : {m : M // ψ m = 0} ≃ A :=
    { toFun := fun m ↦ ⟨e.symm m.1, (hker (e.symm m.1)).mp (by simpa using m.2)⟩
      invFun := fun x ↦ ⟨e x.1, (hker x.1).mpr x.2⟩
      left_inv := fun m ↦ Subtype.ext (e.apply_symm_apply m.1)
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1) }
  rw [Nat.card_congr equiv, Module.natCard_eq_pow_finrank (K := New.ResField wE),
    New.card_ResField wE]

/-- If `ψ : A ⟶ A'` and `ψ_dual : A' ⟶ A` are additive morphisms of group schemes over `T` with
`ψ ≫ ψ_dual = μ • 𝟙 A`, then `μ` kills every `S`-point of `ker ψ`, and if `ψ`, `ψ_dual` pull back
Picard classes by `r`, `r'`, then `(r' * r) • c = pull (μ • 𝟙 A).left c`. -/
theorem carayol_heckeIsogeny_ker_annihilator_of_dual {T : Scheme}
    {A A' : Over T} [New.AddObj A] [New.AddObj A']
    (ψ : A ⟶ A') (ψ_dual : A' ⟶ A) [New.IsAdditive ψ] [New.IsAdditive ψ_dual]
    {μ : ℕ} (hdual : ψ ≫ ψ_dual = μ • 𝟙 A) :
    (∀ ⦃S : Over T⦄ (a : S ⟶ A), a ≫ ψ = 0 → a ≫ (μ • 𝟙 A) = 0) ∧
    ∀ {c : New.Pic A.left} {c' : New.Pic A'.left} {r r' : ℕ},
      New.Pic.pull ψ.left c' = r • c →
      New.Pic.pull ψ_dual.left c = r' • c' →
      New.Pic.pull (μ • 𝟙 A).left c = (r' * r) • c := by
  refine ⟨fun S a ha ↦ ?_, fun hψ hψ' ↦ ?_⟩
  · rw [← hdual, ← Category.assoc, ha, AddMonObj.zero_comp]
  · rw [← hdual, Over.comp_left, New.Pic.pull_comp, hψ', map_nsmul, hψ, smul_smul]

/-- **Cartier kernel density over a valuative arc**: over `V` (`New.ValuativeArc V`), if
`ψ : A ⟶ A'` is a finite flat additive morphism between separated commutative group schemes and
an additive morphism `φ : A ⟶ B` (with `B` separated) kills every finite-order `ℂ`-point of
`ker ψ`, then `φ` kills every `T`-point of `ker ψ`. -/
theorem carayol_heckeIsogeny_ker_factors_of_complex_points {V : Type} [CommRing V]
    [New.ValuativeArc V] {A A' B : Over (Spec (CommRingCat.of V))}
    [New.AddObj A] [New.AddObj A'] [New.AddObj B]
    [IsSeparated A'.hom] [IsSeparated B.hom]
    (ψ : A ⟶ A') [New.IsAdditive ψ] [IsFinite ψ.left] [Flat ψ.left]
    (φ : A ⟶ B) [New.IsAdditive φ]
    (h_pts : ∀ s : New.specOver V ℂ ⟶ A, IsOfFinAddOrder s → s ≫ ψ = 0 → s ≫ φ = 0)
    {T : Over (Spec (CommRingCat.of V))} (z : T ⟶ A) (hz : z ≫ ψ = 0) :
    z ≫ φ = 0 := by
  rw [New.Variety.eq_zero_iff_factors_zero_section]
  refine New.Variety.ker_factors_of_points ψ φ.left (fun s hs_tors hs ↦ ?_) z hz
  exact New.Variety.eq_zero_iff_factors_zero_section.mp (h_pts s hs_tors hs)

end HeckeIsogeny

end Lib.HilbertGalois.Carayol
