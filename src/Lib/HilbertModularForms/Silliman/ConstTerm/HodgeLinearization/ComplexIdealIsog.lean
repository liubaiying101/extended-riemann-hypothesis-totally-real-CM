module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernelLevel
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.MoebiusKernel

/-!
# Complex Ideal-Quotient Isomorphism `A(τ)/A(τ)[𝔞] ≅ A(γ • τ)`

`exists_complex_idealQuotient_iso`: for an RM concrete family `X` (polarization `P₀`), `γ ∈ GL₂⁺(F)`
and a nonzero integral ideal `𝔞` with `v ∈ L ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • L` (`L = polarizationLattice P₀`;
e.g. `γ ∈ diamondOrbitSubgroup` with integral `diamondOrbitIdeal γ = 𝔞`, see `OrbitLattice.lean`),
and any `𝔞`-quotient `Q₀` of `rmAbelianScheme X` over `U_ab`, constructs:
* the Möbius isogeny `φ : A(τ) ⟶ A(γ • τ)` realizing `rmMoebiusMap 1 γ τ`, `𝓞_F`-linear, with kernel
  exactly `A(τ)[𝔞]` and explicit `τ`-independent action `rmLevelIndexMapOfMatrix … γ⁻¹` on level
  sections;
* an isomorphism of abelian schemes `e : Q₀|_{ηU τ} ≅ A(γ • τ)` with `π ≫ e = φ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame New TauCeti.HilbertModular
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Stage 1: exact complex ideal-quotient isomorphism.** -/
theorem exists_complex_idealQuotient_iso
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) {i : ℕ}
    [Fintype (RMLevelIndex P₀ e (r * r * n))]
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P₀ e (r * r * n)) : O))
    {C : RMLevelClosure P₀ he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P₀ he hn hr (by omega) i ιO C)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    {g : ℕ} {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(X.U_ab.toScheme, ⊤))}
    (Q₀ : QuotientAbelianData g
      (idealTorsion (rmAbelianScheme X) (rmActionOfConcreteFamily X) 𝔞 h𝔞 hN)
      (rmAbelianScheme X)
      (idealTorsionι (rmAbelianScheme X) (rmActionOfConcreteFamily X) 𝔞 h𝔞 hN))
    (τ : HilbertHalfSpace F) :
    ∃ (φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ)))
      (eQ : Q₀.quotient.baseChange (X.ηU τ) ≅ (rmAbelianScheme X).baseChange (X.ηU (γ • τ)))
      (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)),
      IsAdditive φ ∧
      (∀ d : 𝓞 F, (d • 𝟙 (X.fiber (X.ηU τ))) ≫ φ = φ ≫ (d • 𝟙 (X.fiber (X.ηU (γ • τ))))) ∧
      (∀ z : RMComplexSpace F,
        (X.u τ).expMap z ≫ φ = (X.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ z)) ∧
      (∀ x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X.fiber (X.ηU τ), x ≫ φ = 0 ↔ ∀ a ∈ 𝔞, a • x = 0) ∧
      (∀ ω : RMLevelIndex P₀ e (r ^ i * (r * r * n)),
        X.fiberSections (X.ηU τ) ω ≫ φ = X.fiberSections (X.ηU (γ • τ))
          (rmLevelIndexMapOfMatrix P₀ e (r ^ i * (r * r * n)) (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)
            hM ω)) ∧
      AbelianScheme.toOverHom (baseChangeMap (X.ηU τ) Q₀.π ≫ eQ.hom) = φ := by
  obtain ⟨φ, φd, hM0, hadd, -, hlin, -, hexp, -, hl, hr', hker⟩ :=
    exists_rm_moebius_ideal_isogeny (hr3 := hr3) hpad hT X hγ h𝔞 hlat τ
  have hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) :=
    fun v hv ↦ Submodule.smul_le_right ((hlat v).mp hv)
  obtain ⟨eQ, heQ⟩ := exists_abelianIso_rmConcreteFamily_baseChange_idealQuotient_complex X τ
    (γ • τ) Q₀ φ φd (hφ := hadd) hM0 hl hr' hker
  exact ⟨φ, eQ, hM, hadd, hlin, hexp, hker,
    fun ω ↦ fiberSections_comp_rm_moebius_isogeny X hγ hM τ φ hexp ω, heQ⟩

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
