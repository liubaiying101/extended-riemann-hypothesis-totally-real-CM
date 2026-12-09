module

public import Lib.HilbertGalois.Carayol.CarayolSplitPrimeShimura

/-! # Split-Prime `u ∉ S` Congruence Bridge Contracts -/
@[expose] public section
noncomputable section
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
  Lib.HilbertModularForms
open scoped NumberField nonZeroDivisors Matrix Classical
namespace Lib.HilbertGalois.Carayol

/-- Spherical-at-`u` definite-to-indefinite congruence contract (under the `(-1)_u` parity guard),
to be discharged via `bs-p2-jl`'s `QuatWeightCongruence`. -/
def SphericalAtUQuatCongruenceProp : Prop :=
  ∀ (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    2 ≤ Module.finrank ℚ F →
    Even (Module.finrank ℚ F) →
    ∀ (k : ℕ), Odd k → 3 ≤ k →
    ∀ (D_inf : QuatAlg F), D_inf.IsDefiniteQuat →
    ∀ (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (𝒪_inf : D_inf.QuatOrder) (K : Subgroup D_inf.QuatAdelic),
    IsOpen (K : Set D_inf.QuatAdelic) →
    K ≤ D_inf.adelicOrderUnits 𝒪_inf →
    ∀ (S : Finset (New.FinPlace F)),
    (∀ w : New.FinPlace F, w ∉ S → IsMaximalCompactAt D_inf K w (φ_inf w)) →
    ∀ (u v₀ : New.FinPlace F),
    (ℓ : 𝓞 F) ∈ u.asIdeal → (ℓ : 𝓞 F) ∈ v₀.asIdeal → u ≠ v₀ →
    ∀ (τ₀ : InfinitePlace F),
    New.inducedPrime (p := ℓ) τ₀.embedding = u →
    ∀ (f_D : DefiniteQuatFn D_inf (QuatWeight.parallel k)),
    f_D ∈ DefiniteQuatForms D_inf (QuatWeight.parallel k) K →
    f_D ≠ 0 →
    (¬ Even (u.asIdeal.ramificationIdx ℤ * u.asIdeal.inertiaDeg ℤ) ∨
      quatRightTranslate (D_inf.diagAtPlace u (φ_inf u) (-1) (-1)) f_D = f_D) →
    ∀ (a_T a_S : New.FinPlace F → ℂ),
    (∀ w : New.FinPlace F, w ∉ S → quatHeckeT D_inf w (φ_inf w) K f_D = a_T w • f_D) →
    (∀ w : New.FinPlace F, w ∉ S →
      quatRightTranslate (D_inf.diagAtPlace w (φ_inf w) (New.uniformizer w) (New.uniformizer w)) f_D =
        a_S w • f_D) →
    ∃ (D_v₀ : QuatAlg F) (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
      (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
        D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
      (s : Set.Ioi (0 : ℝ) → ℕ)
      (c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → PadicAlgCl ℓ)
      (N : Submonoid (PadicAlgCl ℓ × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → PadicAlgCl ℓ)))
      (k_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → ℕ)
      (w_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → QuatWeight F)
      (𝒪_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → D_v₀.QuatOrder)
      (K_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → Subgroup D_v₀.QuatAdelic)
      (f_i : ∀ i : Σ η : Set.Ioi (0 : ℝ), Fin (s η), IndefQuatFn D_v₀ τ₀ (w_i i))
      (a_T_i a_S_i : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → New.FinPlace F → ℂ),
      D_v₀.IsIndefiniteCurveQuat τ₀ ∧
      D_v₀.ramFinPlaces = {v₀} ∧
      New.IsApproximatingMonoid s c N ∧
      (∀ z : PadicAlgCl ℓ, ‖z‖ ≤ 1 → (z, fun _ ↦ z) ∈ N) ∧
      (∀ i : Σ η : Set.Ioi (0 : ℝ), Fin (s η),
        2 ≤ k_i i ∧
        (∀ τ : InfinitePlace F, 2 ≤ (w_i i).k τ) ∧
        3 ≤ (w_i i).k τ₀ ∧
        (∀ τ : InfinitePlace F, (2 : ℤ) * (w_i i).detPow τ + ((w_i i).k τ : ℤ) = (k_i i : ℤ)) ∧
        (w_i i).k τ₀ = k_i i ∧
        IsOpen (K_i i : Set D_v₀.QuatAdelic) ∧
        K_i i ≤ D_v₀.adelicOrderUnits (𝒪_i i) ∧
        (∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S.erase u →
          IsMaximalCompactAt D_v₀ (K_i i) w (φ_indef w hw)) ∧
        f_i i ∈ IndefQuatForms D_v₀ τ₀ hsplit₀ (w_i i) (K_i i) ∧
        f_i i ≠ 0 ∧
        (∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S.erase u →
          indefQuatHeckeT D_v₀ w (φ_indef w hw) (K_i i) (f_i i) = a_T_i i w • f_i i) ∧
        (∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S.erase u → ∀ z : UpperHalfPlane,
          quatRightTranslate
            (D_v₀.diagAtPlace w (φ_indef w hw) (New.uniformizer w) (New.uniformizer w))
            (f_i i z) = a_S_i i w • f_i i z)) ∧
      (∀ w : New.FinPlace F, w ∉ S → (ℓ : 𝓞 F) ∉ w.asIdeal →
        (New.ιℓ (a_T w), fun i ↦ New.ιℓ (a_T_i i w)) ∈ N ∧
        (New.ιℓ (a_S w), fun i ↦ New.ιℓ (a_S_i i w)) ∈ N)

/-- Temporary placeholder `Prop` for the biquadratic inert-at-`u` quadratic step eliminating the
`(-1)_u` parity obstruction (to be discharged once `bs-p2-jl` merges). -/
def SplitPrimeBiquadraticBridgeProp : Prop :=
  QuaternionJLProp → CarayolSplitPrimeShimuraProp → SphericalAtUQuatCongruenceProp →
    ∀ {ℓ : ℕ} [New.ThePrime ℓ] {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
      2 ≤ Module.finrank ℚ F → Even (Module.finrank ℚ F) →
      ∀ {u v₀ : New.FinPlace F}, (ℓ : 𝓞 F) ∈ u.asIdeal → (ℓ : 𝓞 F) ∈ v₀.asIdeal → u ≠ v₀ →
      ∀ {k : ℕ}, Odd k → 3 ≤ k →
      ∀ {𝔫 : (Ideal (𝓞 F))⁰}, (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1) →
      ∀ {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
        {ι : O' →+* ℂ}, Function.Injective ι →
      ∀ (j : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) {ψ : NarrowRayClassGroup 𝔫 →* O'ˣ} {f : AdelicFn F},
        f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ) → f ≠ 0 →
        ∀ {a α : HeightOneSpectrum (𝓞 F) → O'},
        (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f) →
        (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f) →
        (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) →
        ∃ R : New.GalRep ℓ F (Fin 2), Continuous R ∧ New.IsTraceNondeg R ∧
          ∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal → HasSiblingPlace v →
            ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
              (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, R g = 1) ∧ ∀ σ : Gal(New.Ω/F), New.IsFrob A v.q σ⁻¹ →
                (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).trace = j (a v) ∧
                (R σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det = j (charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1))

end Lib.HilbertGalois.Carayol
