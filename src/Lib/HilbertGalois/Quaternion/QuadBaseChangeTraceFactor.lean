module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorClassSum
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOps
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceTestFn
public import Lib.HilbertGalois.Quaternion.QuadTwistedConj

/-!
# Global base-change orbital matching for `QuadBaseChangeTrace`

* `quadBC_ellipticSum_match`: there is a nonzero constant `c_bc`, independent of the word `L`,
  such that the `gl2EllOrbitalTerm` sum of `trace_qbcOpDown_word_eq_ellipticSum` equals `c_bc`
  times the `quadTwistedEllOrbitalTerm` sum of `trace_qbcOpUp_word_eq_twistedEllipticSum`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- **Global base-change orbital matching**: the elliptic orbital sum of the base-field word test
function equals `c_bc ≠ 0` times the twisted elliptic orbital sum of the `F₀`-side word test
function, with `c_bc` independent of the word `L`. -/
theorem quadBC_ellipticSum_match [NumberField.IsTotallyReal F]
    (hg : 2 ≤ Module.finrank ℚ F) {d ℓ k : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (hk_odd : Odd k) (hk3 : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hZ : ∀ ε : (𝓞 F)ˣ, scalarGL (Units.map (algebraMap (𝓞 F) (New.𝔸f F)).toMonoidHom ε) ∈ K1 𝔫 →
      0 < Algebra.norm ℚ ((ε : 𝓞 F) : F) ∨ Even k)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (rep₀ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →
      idealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
    (hrep₀ : ∀ c, rayClassMk (narrowRayModulus (quadExtLevel F d 𝔫)) (rep₀ c) = c)
    {v₀ : New.FinPlace F} (hv₀_dvd : v₀.asIdeal ∣ 𝔫.1) (hv₀ : (ℓ : 𝓞 F) ∈ v₀.asIdeal)
    {w₁ w₂ : New.FinPlace (quadExtField F d)}
    (hg₀ : (QBCGen.splitUMul (F := F) (d := d) (ℓ := ℓ) (𝔫 := 𝔫) v₀ hv₀ w₁ w₂).IsValid) :
    ∃ c_bc : ℂ, c_bc ≠ 0 ∧ ∀ L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid},
      ((quadRamCore F d 𝔫).relIndex (quadRamBaseSubgroup F d 𝔫) : ℂ)⁻¹ *
        ∑' c' : ConjClasses (GL (Fin 2) F ⧸ gl2CenterUnitsIn (quadRamModulus F d 𝔫)),
          gl2EllOrbitalTerm k (quadRamModulus F d 𝔫)
            (quadRamConjAvg F d 𝔫 (gl2Conv (quadRamBaseSubgroup F d 𝔫)
              (qbcProjTestFn F h2 hσ 𝔫 χ rep₀)
              (qbcWordTestFnDown F d ℓ k 𝔫 ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩ L))) c' =
      c_bc * ∑' c : Quotient (quadTwistedConjSetoid F d 𝔫),
        quadTwistedEllOrbitalTerm F d k 𝔫
          (gl2Conv (K1 (quadExtLevel F d 𝔫))
            (charProjTestFn (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) rep₀)
            (qbcWordTestFnUp F d ℓ k 𝔫 ⟨.splitUMul v₀ hv₀ w₁ w₂, hg₀⟩ L)) c := by
  have _ := hg
  have _ := hrep₀
  exact quadBC_ellipticSum_match_proved F hd hd8 h2 hσ hk_odd hk3 𝔫 hZ hsq hsplit_n χ rep₀
    hv₀_dvd hv₀ hg₀

end Lib.HilbertGalois
