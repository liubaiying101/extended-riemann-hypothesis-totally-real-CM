module

public import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.PrimitiveForm
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Mathlib.Tactic.HaveI

/-!
# Sheet Lifts for a Finite Cover (`SchemeModel.CoverSheetLifts`)

Items (b), (c), (d) of the scheme-side inputs for an arbitrary finite cover `Y' → Y₀`, in form
language. The cover is represented by a finite-index subgroup `Γ₁` (its uniformising group) and a
finite family `h` of weight-`w` `Γ₁`-forms (homogeneous coordinates on `Y'`), over the **same**
Noether coordinates `x = f_basis / f₀` as `Y₀`.

* `exists_cover_sheet_lifts_le`: if the family ratios `h_a / f₀` (together with `x`) separate
  `G`-orbits (`hsep_fam`), `x` is a local biholomorphism off `V(B_imm)` and the cusps escape off
  `V(B_cusp)`, then there are a primitive coordinate `α = A / f₀^m` (`A` a weight-`m w`
  `Γ₁`-form), its monic irreducible polynomial `R` (annihilating `α` at **every** point of
  `{f₀ ≠ 0}`), and a bad locus `B`, such that all sheet lifts exist for the exact invariance
  group `Γ₀` of `(x, α)`, with `Γ₁ ≤ Γ₀ ≤ G`.
* `exists_cover_sheet_lifts_gamma`: the instance `G = Gamma P 𝔫 cl` for every nonzero integral
  ideal `𝔫`: `Γ₀ ≤ Gamma P 𝔫 cl`.

The only cover-specific input is `hsep_fam`; for the `A_U[M]`-torsion cover it is supplied by the
torsion-cover orbit refinement `exists_gamma_smul_eq_of_rmExpPt_eq` /
`exists_gammaPrincipal_smul_eq_of_rmExpPt_eq` (`SchemeModel.TorsionUniformisation`) once equal
coordinates give equal complex points of the cover.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Sheet lifts for a finite cover inside an intermediate group `G`** (items (b), (c), (d)):
primitive element, point separation and local biholomorphy for the cover with coordinate family
`h`, assembled into the sheet package for the exact invariance group `Γ₁ ≤ Γ₀ ≤ G`. -/
theorem exists_cover_sheet_lifts_le (P : PolarizationData F) (cl : NarrowClassGroup F)
    {Γ₁ G : Subgroup (GL (Fin 2) F)} (hgrowth : HasSubpolyGrowth Γ₁)
    (hΓ₁G : Γ₁ ≤ G) (hG : G ≤ GammaPrincipal P 1 cl)
    [(Γ₁.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex]
    (hnorm : ∀ g ∈ G, ∀ γ ∈ Γ₁, g * γ * g⁻¹ ∈ Γ₁)
    {w : ℕ} (hw : 0 < w) {f₀ : HolomorphicHalfSpaceRing F}
    (hf₀ : f₀ ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ)) (hf₀_ne : f₀ ≠ 0)
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hf : ∀ k, f_basis k ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ))
    (hno_common : ∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0)
    (hx_indep :
      letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      Function.Injective (MvPolynomial.eval₂Hom
        (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀)))
    {ι : Type} [Finite ι] (h : ι → HolomorphicHalfSpaceRing F)
    (hh : ∀ a, h a ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ))
    (hsep_fam : ∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
      (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
      (∀ a, (h a).1 τ₁ / f₀.1 τ₁ = (h a).1 τ₂ / f₀.1 τ₂) → ∃ γ ∈ G, γ • τ₁ = τ₂)
    {B_imm : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ} (hB_imm : B_imm ≠ 0)
    (himm : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) B_imm ≠ 0 →
      AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
          (finOfHalfSpace τ) ∧
        ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ] (Fin (Fintype.card (InfinitePlace F)) → ℂ),
          HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
            (D : _ →L[ℂ] _) (finOfHalfSpace τ))
    {B_cusp : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ} (hB_cusp : B_cusp ≠ 0)
    (hcusp : ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F, Tendsto z atTop (atImInfty (F := F)) →
      ∀ x, MvPolynomial.eval x B_cusp ≠ 0 →
        ¬ ((∀ n, f₀.1 (δ⁻¹ • z n) ≠ 0) ∧
          Tendsto (fun n k ↦ (f_basis k).1 (δ⁻¹ • z n) / f₀.1 (δ⁻¹ • z n)) atTop (𝓝 x))) :
    ∃ (m : ℕ) (A : HolomorphicHalfSpaceRing F) (e : ℕ)
      (R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X])
      (B : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ) (Γ₀ : Subgroup (GL (Fin 2) F)),
      0 < m ∧ A ∈ classicalSubgroupSubmodule Γ₁ ((m * w : ℕ) : ℤ) ∧ 0 < e ∧
      R.Monic ∧ R.natDegree = e ∧
      Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
        (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)))) ∧
      (∀ τ, f₀.1 τ ≠ 0 →
        (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval
          (A.1 τ / f₀.1 τ ^ m) = 0) ∧
      Γ₁ ≤ Γ₀ ∧ Γ₀ ≤ G ∧
      (∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → f₀.1 (γ • τ) ≠ 0 ∧
        (∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ) ∧
        A.1 (γ • τ) / f₀.1 (γ • τ) ^ m = A.1 τ / f₀.1 τ ^ m) ∧
      HasSheetLifts Γ₀ f₀ f_basis (fun τ ↦ A.1 τ / f₀.1 τ ^ m) e R B := by
  obtain ⟨m, A, e, R, B_prim, hm, hA, he_pos, hR_monic, hR_deg, hR_irred, hR_ann, hB_prim,
    hprim⟩ := exists_primitive_form hgrowth hw hf₀ hf₀_ne hf hx_indep h hh
  have hsplit {x : Fin (Fintype.card (InfinitePlace F)) → ℂ}
      (hx : MvPolynomial.eval x (monicDiscriminant R e * (B_imm * B_prim * B_cusp)) ≠ 0) :
      MvPolynomial.eval x B_imm ≠ 0 ∧ MvPolynomial.eval x B_prim ≠ 0 ∧
        MvPolynomial.eval x B_cusp ≠ 0 := by
    simp only [map_mul, mul_ne_zero_iff] at hx
    exact ⟨hx.2.1.1, hx.2.1.2, hx.2.2⟩
  obtain ⟨Γ₀, B_orb, hΓ₁Γ₀, hΓ₀G, -, hinv, hlifts⟩ := exists_ratioStabilizer_sheet_lifts_le P cl
    hgrowth hΓ₁G hG hnorm hw hm hf₀ hf₀_ne hf hno_common hx_indep hA he_pos R hR_monic hR_deg
    hR_irred (B_imm * B_prim * B_cusp) (mul_ne_zero (mul_ne_zero hB_imm hB_prim) hB_cusp)
    (fun τ hτ _ ↦ hR_ann τ hτ) (fun τ hτ hg ↦ himm τ hτ (hsplit hg).1)
    (fun τ₁ τ₂ h₁ h₂ hg hx hα ↦ hsep_fam τ₁ τ₂ h₁ h₂ hx
      (hprim τ₁ τ₂ h₁ h₂ (hsplit hg).2.1 hx hα))
    (fun δ hδ z hz x hx ↦ hcusp δ hδ z hz x (hsplit hx).2.2)
  exact ⟨m, A, e, R, B_imm * B_prim * B_cusp * B_orb, Γ₀, hm, hA, he_pos, hR_monic, hR_deg,
    hR_irred, hR_ann, hΓ₁Γ₀, hΓ₀G, hinv, hlifts⟩

/-- **Sheet lifts for a finite cover with `Γ₀ ≤ Gamma P 𝔫 cl`**, for every nonzero integral ideal
`𝔫` (no parity assumption): the instance `G = Gamma P 𝔫 cl` of `exists_cover_sheet_lifts_le`. -/
theorem exists_cover_sheet_lifts_gamma (P : PolarizationData F) (cl : NarrowClassGroup F)
    (𝔫 : (Ideal (𝓞 F))⁰) {Γ₁ : Subgroup (GL (Fin 2) F)} (hgrowth : HasSubpolyGrowth Γ₁)
    (hΓ₁G : Γ₁ ≤ Gamma P 𝔫 cl)
    [(Γ₁.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex]
    (hnorm : ∀ g ∈ Gamma P 𝔫 cl, ∀ γ ∈ Γ₁, g * γ * g⁻¹ ∈ Γ₁)
    {w : ℕ} (hw : 0 < w) {f₀ : HolomorphicHalfSpaceRing F}
    (hf₀ : f₀ ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ)) (hf₀_ne : f₀ ≠ 0)
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hf : ∀ k, f_basis k ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ))
    (hno_common : ∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0)
    (hx_indep :
      letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      Function.Injective (MvPolynomial.eval₂Hom
        (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀)))
    {ι : Type} [Finite ι] (h : ι → HolomorphicHalfSpaceRing F)
    (hh : ∀ a, h a ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ))
    (hsep_fam : ∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
      (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
      (∀ a, (h a).1 τ₁ / f₀.1 τ₁ = (h a).1 τ₂ / f₀.1 τ₂) → ∃ γ ∈ Gamma P 𝔫 cl, γ • τ₁ = τ₂)
    {B_imm : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ} (hB_imm : B_imm ≠ 0)
    (himm : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) B_imm ≠ 0 →
      AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
          (finOfHalfSpace τ) ∧
        ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ] (Fin (Fintype.card (InfinitePlace F)) → ℂ),
          HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
            (D : _ →L[ℂ] _) (finOfHalfSpace τ))
    {B_cusp : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ} (hB_cusp : B_cusp ≠ 0)
    (hcusp : ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F, Tendsto z atTop (atImInfty (F := F)) →
      ∀ x, MvPolynomial.eval x B_cusp ≠ 0 →
        ¬ ((∀ n, f₀.1 (δ⁻¹ • z n) ≠ 0) ∧
          Tendsto (fun n k ↦ (f_basis k).1 (δ⁻¹ • z n) / f₀.1 (δ⁻¹ • z n)) atTop (𝓝 x))) :
    ∃ (m : ℕ) (A : HolomorphicHalfSpaceRing F) (e : ℕ)
      (R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X])
      (B : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ) (Γ₀ : Subgroup (GL (Fin 2) F)),
      0 < m ∧ A ∈ classicalSubgroupSubmodule Γ₁ ((m * w : ℕ) : ℤ) ∧ 0 < e ∧
      R.Monic ∧ R.natDegree = e ∧
      Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
        (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)))) ∧
      (∀ τ, f₀.1 τ ≠ 0 →
        (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval
          (A.1 τ / f₀.1 τ ^ m) = 0) ∧
      Γ₁ ≤ Γ₀ ∧ Γ₀ ≤ Gamma P 𝔫 cl ∧
      (∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → f₀.1 (γ • τ) ≠ 0 ∧
        (∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ) ∧
        A.1 (γ • τ) / f₀.1 (γ • τ) ^ m = A.1 τ / f₀.1 τ ^ m) ∧
      HasSheetLifts Γ₀ f₀ f_basis (fun τ ↦ A.1 τ / f₀.1 τ ^ m) e R B :=
  exists_cover_sheet_lifts_le P cl hgrowth hΓ₁G (gamma_le_gammaPrincipal_one P 𝔫 cl) hnorm hw
    hf₀ hf₀_ne hf hno_common hx_indep h hh hsep_fam hB_imm himm hB_cusp hcusp

end Lib.HilbertModularForms.Silliman.Rationality
