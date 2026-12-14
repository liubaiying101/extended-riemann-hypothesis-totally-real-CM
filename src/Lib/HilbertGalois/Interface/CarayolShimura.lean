module

public import Lib.BrumerStark.Statement.GoodBase
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.HilbertGalois.Interface.QuaternionJL
public import Lib.HilbertGalois.Interface.WildOrdinarity

/-!
# Carayol Shimura-curve Galois representations and Hilbert Galois representation existence

* `CarayolShimuraProp`: attaches a continuous semisimple 2-dimensional `ℓ`-adic Galois
  representation `ρ^{geom} : Gal(New.Ω/F) →* GL (Fin 2) (PadicAlgCl ℓ)` to any nonzero indefinite
  Shimura-curve eigenform `f_D ∈ IndefQuatForms D τ₀ hsplit w K` (in geometric Frobenius conventions,
  with crystallinity, Hodge–Tate jumps `{0, k - 1}`, and `PolyKillsAt` at every spherical place
  `u ∣ ℓ` induced by `τ₀` where `w` has parallel weight `(k, 0)`).
* `HilbertGalRepExistenceProp`: produces an integral, continuous, semisimple, odd 2-dimensional
  Galois representation `ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` (in arithmetic Frobenius conventions)
  attached to any `ℓ`-ordinary Hilbert cuspidal eigenform over a totally real field `F`
  satisfying `Lib.BrumerStark.GoodBase F`, for all primes `ℓ` (including `ℓ = 2`).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms Lib.BrumerStark
open scoped NumberField nonZeroDivisors Matrix Lib.HilbertGalois

namespace Lib.HilbertGalois

/-- **Seam `G-#3a` (`CarayolShimuraProp`)**: direct output of Track `T-SHIM2`.

For any prime `ℓ` (including `ℓ = 2`), totally real field `F ⊆ New.Ω` with `[F : ℚ] ≥ 2`,
indefinite Shimura-curve quaternion algebra `D` split at `τ₀` with `D.ramFinPlaces = ∅` or
`D.ramFinPlaces = {v₀}` (`v₀ ∣ ℓ`), weight `w` satisfying `2 ≤ w.k τ` and constant central weight
`2 w.detPow τ + w.k τ = k` (`2 ≤ k`), compact open subgroup `K ≤ D.adelicOrderUnits 𝒪` spherical
outside a finite set `S`, and nonzero eigenform `f_D ∈ IndefQuatForms D τ₀ hsplit w K` with
eigenvalues `a_T v` (of `indefQuatHeckeT`) and `a_S v` (of `diag(ϖ_v, ϖ_v)`) outside `S`:

produces a continuous, trace-nondegenerate (semisimple) 2-dimensional Galois representation
`ρ : New.GalRep ℓ F (Fin 2)` (in geometric Frobenius conventions) such that:
1. Outside `S ∪ D.ramFinPlaces ∪ {v ∣ ℓ}`, `ρ` is unramified and every geometric Frobenius `s`
   (`New.IsFrob A v.q s⁻¹`) has `trace(ρ s) = ιℓ(a_T v)` and `det(ρ s) = ιℓ(v.q * a_S v)`.
2. At `u ∣ ℓ` induced by `τ₀` (`New.inducedPrime τ₀.embedding = u`), if `D` is split at `u`,
   `u ∉ S`, and `w` is parallel `(k, 0)` at all real places inducing `u`, then at every place `A`
   of `New.Ω` over `u`, `ρ` is crystalline (`IsGoodAt`), has Hodge–Tate jumps `{0, k - 1}`
   (`HasJumpsAt`), and `X² - ιℓ(a_T u) X + ιℓ(u.q * a_S u)` kills every geometric Frobenius
   (`PolyKillsAt`). -/
def CarayolShimuraProp : Prop :=
  ∀ (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    2 ≤ Module.finrank ℚ F →
    ∀ (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀),
    D.IsIndefiniteCurveQuat τ₀ →
    (D.ramFinPlaces = ∅ ∨
      ∃ v₀ : New.FinPlace F, (ℓ : 𝓞 F) ∈ v₀.asIdeal ∧ D.ramFinPlaces = {v₀}) →
    ∀ (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (k : ℕ), 2 ≤ k →
    ∀ (w : QuatWeight F),
    (∀ τ : InfinitePlace F, 2 ≤ w.k τ) →
    (∀ τ : InfinitePlace F, (2 : ℤ) * w.detPow τ + (w.k τ : ℤ) = (k : ℤ)) →
    ∀ (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic),
    IsOpen (K : Set D.QuatAdelic) →
    K ≤ D.adelicOrderUnits 𝒪 →
    ∀ (S : Finset (New.FinPlace F)),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      IsMaximalCompactAt D K v (φ v hv)) →
    ∀ (f_D : IndefQuatFn D τ₀ w),
    f_D ∈ IndefQuatForms D τ₀ hsplit w K →
    f_D ≠ 0 →
    ∀ (a_T a_S : New.FinPlace F → ℂ),
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
      indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D) →
    (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S → ∀ z : UpperHalfPlane,
      quatRightTranslate (D.diagAtPlace v (φ v hv) (New.uniformizer v) (New.uniformizer v))
        (f_D z) = a_S v • f_D z) →
    ∃ ρ : New.GalRep ℓ F (Fin 2),
      Continuous ρ ∧
      New.IsTraceNondeg ρ ∧
      (∀ v : New.FinPlace F, D.IsSplitAtFinPlace v → v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
          (∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) ∧
          (∀ s : Gal(New.Ω/F), New.IsFrob A v.q s⁻¹ →
            Matrix.trace (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) = New.ιℓ (a_T v) ∧
            (ρ s : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)).det =
              New.ιℓ ((v.q : ℂ) * a_S v))) ∧
      (∀ u : New.FinPlace F, (ℓ : 𝓞 F) ∈ u.asIdeal →
        New.inducedPrime (p := ℓ) τ₀.embedding = u →
        D.IsSplitAtFinPlace u → u ∉ S →
        (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
          w.k τ = k ∧ w.detPow τ = 0) →
        ∀ A : New.ClosurePlace, New.IsPlaceOver A u →
          New.GaloisRep.IsGoodAt ρ A ∧
          New.GaloisRep.HasJumpsAt ρ A (fun _ ↦ ({0, (k : ℤ) - 1} : Multiset ℤ)) ∧
          ∀ s : Gal(New.Ω/F), New.IsFrob A u.q s⁻¹ →
            New.GaloisRep.PolyKillsAt ρ A s
              (Polynomial.X ^ 2 - Polynomial.C (New.ιℓ (a_T u)) * Polynomial.X +
                Polynomial.C (New.ιℓ ((u.q : ℂ) * a_S u))))

/-- **Seam `G-#3b` (`HilbertGalRepExistenceProp`)**: clean downstream bridge seam matching the
exact hypotheses of `WildOrdinarityProp` (`G-#4`) and consumed by Track `T-IRRED`.

For any prime `ℓ` (including `ℓ = 2`), totally real good base field `F ⊆ New.Ω`
(`Lib.BrumerStark.GoodBase F`: `[F : ℚ]` is even and every rational prime has at least two places
in `F`), odd parallel weight `k ≥ 3`, level `𝔫` divisible by all `v ∣ ℓ`, finite DVR `O'` over
`ℤ_[ℓ]` with injective `ι : O' →+* ℂ`, nebentypus `ψ : NarrowRayClassGroup 𝔫 →* O'ˣ`, and nonzero
`ℓ`-ordinary Hilbert cuspidal simultaneous eigenform `f ∈ CuspFormsChar k 𝔫 ψ_ℂ`:

produces an integral, `𝔪_{O'}`-adically continuous, semisimple, odd 2-dimensional Galois
representation `ρ : Gal(New.Ω/F) →* GL (Fin 2) O'` (in arithmetic Frobenius conventions) unramified
outside `𝔫ℓ` with `trace(ρ(Frob_v)) = a v`, `det(ρ(Frob_v)) = charOnIdeal ψ v * (Nv)^{k-1}`, and
`det(ρ c) = -1` for every complex conjugation `c`. (Over `FractionRing O'` in characteristic `0`,
`det(ρ c) = -1` forces `ρ` to descend to `GL₂(O')` for both irreducible and reducible `ρ`.) -/
def HilbertGalRepExistenceProp : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime]
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
    Lib.BrumerStark.GoodBase F →
    ∀ (k : ℕ), Odd k → 3 ≤ k →
    ∀ (𝔫 : (Ideal (𝓞 F))⁰),
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1) →
    ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    (ι : O' →+* ℂ), Function.Injective ι →
    ∀ (ψ : NarrowRayClassGroup 𝔫 →* O'ˣ)
    (f : AdelicFn F),
    f ∈ CuspFormsChar (k : ℤ) 𝔫 ((Units.map ι.toMonoidHom).comp ψ) →
    f ≠ 0 →
    ∀ (a α : HeightOneSpectrum (𝓞 F) → O'),
    (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 →
      heckeT (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (a v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
      heckeU (k : ℤ) 𝔫 (primeIdeal0 v) f = ι (α v) • f) →
    (∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → IsUnit (α v)) →
    ∃ ρ : Gal(New.Ω/F) →* GL (Fin 2) O',
      IsAdicContinuousRep ρ ∧
      IsSemisimpleGalRep ρ ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ g ∈ New.inertiaGroup Gal(New.Ω/F) A, ρ g = 1) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = a v) ∧
      (∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → (ℓ : 𝓞 F) ∉ v.asIdeal →
        ∀ A : ValuationSubring New.Ω, New.IsPlaceOver A v →
          ∀ σ : Gal(New.Ω/F), New.IsFrob A (Ideal.absNorm v.asIdeal) σ →
            (ρ σ : Matrix (Fin 2) (Fin 2) O').det =
              charOnIdeal ψ v.asIdeal * (Ideal.absNorm v.asIdeal : O') ^ (k - 1)) ∧
      (∀ c : Gal(New.Ω/F), New.IsComplexConj c →
        (ρ c : Matrix (Fin 2) (Fin 2) O').det = -1)

end Lib.HilbertGalois
