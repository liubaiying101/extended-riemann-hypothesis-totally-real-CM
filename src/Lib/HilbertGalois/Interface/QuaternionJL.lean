module

public import Lib.ClassField.Places.ValuationSubrings
public import Lib.GaloisRep.Pseudocharacter.Pseudorepresentations
public import Lib.HilbertGalois.Interface.QuaternionDefs
public import Lib.HilbertModularForms.Eisenstein.QExpData
public import Lib.HilbertModularForms.Hecke.Operators
import Mathlib.Tactic.TypeStar

/-!
# Quaternionic Jacquet–Langlands, `v₀ ∣ ℓ` congruences, and split quadratic base change

Defines `QuaternionJLProp`, packaging the Shimizu–Bergman `v_𝔭(det) = 1` Jacquet–Langlands transfer,
`WeightCongruence` + `CuspidalTypes` `v₀ ∣ ℓ` definite-to-indefinite approximation, and split
totally real quadratic base change. Covers all primes `ℓ` (including `ℓ = 2`), all totally real
fields `F` with `[F : ℚ] ≥ 2`, all odd parallel weights `k ≥ 3`, and arbitrary (possibly wildly
ramified) nebentypus characters `ψ`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms
open scoped NumberField nonZeroDivisors Matrix Lib.HilbertGalois

namespace Lib.HilbertGalois

/-- Central embedding `(New.𝔸f F)ˣ →* D.QuatAdelic` sending a finite idele `x` to the scalar
quaternionic idele `x · 1`. -/
def QuatAlg.scalarAdelic {F : Type*} [Field F] [NumberField F] (D : QuatAlg F) :
    (New.𝔸f F)ˣ →* D.QuatAdelic :=
  Units.map (algebraMap (New.𝔸f F) D.AdelicRing).toMonoidHom

/-- A local splitting `φ_v : D_v ≃ₐ M₂(F_v)` aligns a subgroup `K ≤ Dˣ(𝔸_F^f)` with the maximal
compact subgroup `GL₂(𝓞_v)` at `v` (so `K` splits off `φ_v⁻¹(GL₂(𝓞_v))` as its `v`-factor). -/
def IsMaximalCompactAt {F : Type*} [Field F] [NumberField F] (D : QuatAlg F)
    (K : Subgroup D.QuatAdelic) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) : Prop :=
  (∀ g : GL (Fin 2) (New.LocInt v),
    D.singleQuatUnit v
      (Units.map φ_v.symm.toMonoidHom
        (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) g)) ∈ K) ∧
  (∀ k ∈ K, ∃ g : GL (Fin 2) (New.LocInt v),
    Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) g =
      Units.map φ_v.toMonoidHom (D.evalAt v k))

/-- For a quaternion algebra `D` split at every finite place via `φ`, `K` is the exact `K₁(𝔫)`
level subgroup inside `D.adelicOrderUnits 𝒪`: `φ v` aligns `D.localOrder 𝒪 v` with the local
Eichler order of level `𝔫`, and `K` consists of all elements of `D.adelicOrderUnits 𝒪` whose
`(1, 1)` entry is `≡ 1 (mod 𝔫)` at every finite place `v`. -/
def IsExactQuatLevelK1 {F : Type*} [Field F] [NumberField F] (D : QuatAlg F)
    (𝒪 : D.QuatOrder) (𝔫 : (Ideal (𝓞 F))⁰)
    (φ : ∀ v : New.FinPlace F,
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (K : Subgroup D.QuatAdelic) : Prop :=
  K ≤ D.adelicOrderUnits 𝒪 ∧
  (∀ v : New.FinPlace F, ∀ x : D.atFinPlace v,
    x ∈ D.localOrder 𝒪 v ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v),
        M.map (algebraMap (New.LocInt v) (New.LocField v)) = φ v x ∧
        M 1 0 ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1) ∧
  (∀ g : D.QuatAdelic, g ∈ K ↔
    g ∈ D.adelicOrderUnits 𝒪 ∧
    ∀ v : New.FinPlace F, ∃ M : GL (Fin 2) (New.LocInt v),
      Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt v) (New.LocField v)) M =
        Units.map (φ v).toMonoidHom (D.evalAt v g) ∧
      (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) 1 0 ∈
        Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1 ∧
      (M : Matrix (Fin 2) (Fin 2) (New.LocInt v)) 1 1 - 1 ∈
        Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1)

/-- **Seam `G-#2` (`QuaternionJLProp`)**: the three exact outputs of Track `T-JL`:
1. `shimizu_bergman_jl_even` / `shimizu_bergman_jl_odd`: Shimizu–Bergman `v_𝔭(det) = 1`
   Jacquet–Langlands transfer from an `ℓ`-ordinary Hilbert cuspidal eigenform `f ∈ CuspFormsChar k 𝔫 ψ`
   (`[F : ℚ] ≥ 2`, odd `k ≥ 3`, `v ∣ 𝔫` for all `v ∣ ℓ`) to a nonzero quaternionic eigenform `f_D`
   on a totally definite (even `[F : ℚ]`) or Shimura-curve indefinite (odd `[F : ℚ]`) quaternion
   algebra `D` split at all finite places, matching all `T_v` (`v ∤ 𝔫`), all `U_v` (`v ∣ ℓ`), and
   central character `ψ` (with weight-`(k - 2)` algebraic norm scaling `(N 𝔞)^{k - 2}`).
2. `definite_to_indefinite_congruence` (Audit B B1 `SplitCase` + `IsApproximatingMonoid` pattern):
   for even `[F : ℚ] ≥ 2`, definite `D_∞` split at all finite places, two distinct places
   `u ≠ v₀` above `ℓ`, and `τ₀` inducing `u`, approximates the Hecke/central eigensystem of any
   nonzero `f_D ∈ DefiniteQuatForms D_∞ (QuatWeight.parallel k) K` via an `IsApproximatingMonoid`
   of nonzero eigenforms `f_i ∈ IndefQuatForms D_{v₀} τ₀ w_i K_i` on indefinite `D_{v₀}` ramified
   precisely at `{v₀}` (and all real places `≠ τ₀`), with weight `w_i` fixed equal to `(k, 0)` at
   all real places inducing `u` and central weight `2 w_i.detPow τ + w_i.k τ = k` everywhere.
3. `split_quadratic_baseChange` (Audit B B3 + B1 unique-`u ∣ ℓ` case): for any `[F : ℚ] ≥ 2`,
   odd `k ≥ 3`, `ℓ`-ordinary eigenform `f`, and finite set `S` of finite places of `F`, produces a
   totally real quadratic extension `F₀ / F` inside `New.Ω` in which every `v ∣ ℓ` and every
   `v ∈ S` splits completely, some prime `q₀ ∉ S` (`q₀ ∤ 𝔫 ℓ`) ramifies in `F₀ / F`, and there is
   a nonzero `ℓ`-ordinary eigenform `f₀` over `F₀` of parallel weight `k` whose `T_w` (`w` split
   over `v ∤ 𝔫`), `ψ₀(w)`, and `U_w` (`w ∣ v ∣ ℓ`) eigenvalues match `f`. -/
structure QuaternionJLProp : Prop where
  /-- Shimizu–Bergman Jacquet–Langlands transfer in even degree `[F : ℚ] ≥ 2` to a totally
  definite quaternion algebra `D` split at all finite places. -/
  shimizu_bergman_jl_even :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime]
      (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      2 ≤ Module.finrank ℚ F →
      Even (Module.finrank ℚ F) →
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
      ∃ (D : QuatAlg F) (𝒪 : D.QuatOrder)
        (φ : ∀ v : New.FinPlace F,
          D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
        (K : Subgroup D.QuatAdelic)
        (f_D : DefiniteQuatFn D (QuatWeight.parallel k)),
        D.IsDefiniteQuat ∧
        D.IsEichlerOrder 𝔫 𝒪 ∧
        IsExactQuatLevelK1 D 𝒪 𝔫 φ K ∧
        IsOpen (K : Set D.QuatAdelic) ∧
        f_D ∈ DefiniteQuatForms D (QuatWeight.parallel k) K ∧
        f_D ≠ 0 ∧
        (∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 →
          quatHeckeT D v (φ v) K f_D = ι (a v) • f_D) ∧
        (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal →
          quatHeckeU D v (φ v) K f_D = ι (α v) • f_D) ∧
        (∀ (𝔞 : (Ideal (𝓞 F))⁰) (x : (New.𝔸f F)ˣ),
          (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔞.1) →
          IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal x = FractionalIdeal.mk0 F 𝔞 →
          (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → (x : New.𝔸f F) v = 1) →
          quatRightTranslate (D.scalarAdelic x) f_D =
            (ι (charOnIdeal ψ 𝔞.1) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2)) • f_D)
  /-- Shimizu–Bergman Jacquet–Langlands transfer in odd degree `[F : ℚ] ≥ 3` to an indefinite
  Shimura-curve quaternion algebra `D` split at a chosen real place `τ₀` and at all finite places. -/
  shimizu_bergman_jl_odd :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime]
      (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      2 ≤ Module.finrank ℚ F →
      Odd (Module.finrank ℚ F) →
      ∀ (τ₀ : InfinitePlace F) (k : ℕ), Odd k → 3 ≤ k →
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
      ∃ (D : QuatAlg F) (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder)
        (φ : ∀ v : New.FinPlace F,
          D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
        (K : Subgroup D.QuatAdelic)
        (f_D : IndefQuatFn D τ₀ (QuatWeight.parallel k)),
        D.IsIndefiniteCurveQuat τ₀ ∧
        D.IsEichlerOrder 𝔫 𝒪 ∧
        IsExactQuatLevelK1 D 𝒪 𝔫 φ K ∧
        IsOpen (K : Set D.QuatAdelic) ∧
        f_D ∈ IndefQuatForms D τ₀ hsplit (QuatWeight.parallel k) K ∧
        f_D ≠ 0 ∧
        (∀ v : New.FinPlace F, ¬ v.asIdeal ∣ 𝔫.1 →
          indefQuatHeckeT D v (φ v) K f_D = ι (a v) • f_D) ∧
        (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal →
          indefQuatHeckeU D v (φ v) K f_D = ι (α v) • f_D) ∧
        (∀ (𝔞 : (Ideal (𝓞 F))⁰) (x : (New.𝔸f F)ˣ),
          (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → ¬ v.asIdeal ∣ 𝔞.1) →
          IsDedekindDomain.FiniteAdeleRing.toFractionalIdeal x = FractionalIdeal.mk0 F 𝔞 →
          (∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 → (x : New.𝔸f F) v = 1) →
          ∀ z : UpperHalfPlane,
            quatRightTranslate (D.scalarAdelic x) (f_D z) =
              (ι (charOnIdeal ψ 𝔞.1) * (Ideal.absNorm 𝔞.1 : ℂ) ^ (k - 2)) • f_D z)
  /-- Definite-to-indefinite `ℓ`-adic approximation via a supercuspidal type at `v₀ ∣ ℓ`
  (`v₀ ≠ u`, Audit B B1 / `SplitCase` `IsApproximatingMonoid` pattern). -/
  definite_to_indefinite_congruence :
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
      (ℓ : 𝓞 F) ∈ u.asIdeal →
      (ℓ : 𝓞 F) ∈ v₀.asIdeal →
      u ≠ v₀ →
      ∀ (τ₀ : InfinitePlace F),
      New.inducedPrime (p := ℓ) τ₀.embedding = u →
      ∀ (f_D : DefiniteQuatFn D_inf (QuatWeight.parallel k)),
      f_D ∈ DefiniteQuatForms D_inf (QuatWeight.parallel k) K →
      f_D ≠ 0 →
      ∀ (a_T a_S : New.FinPlace F → ℂ),
      (∀ w : New.FinPlace F, w ∉ S →
        quatHeckeT D_inf w (φ_inf w) K f_D = a_T w • f_D) →
      (∀ w : New.FinPlace F, w ∉ S →
        quatRightTranslate
          (D_inf.diagAtPlace w (φ_inf w) (New.uniformizer w) (New.uniformizer w)) f_D =
          a_S w • f_D) →
      ∃ (D_v₀ : QuatAlg F) (hsplit₀ : D_v₀.IsSplitAtInfPlace τ₀)
        (φ_indef : ∀ w : New.FinPlace F, w ≠ v₀ →
          D_v₀.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w))
        (s : Set.Ioi (0 : ℝ) → ℕ)
        (c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → PadicAlgCl ℓ)
        (N : Submonoid (PadicAlgCl ℓ ×
          ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → PadicAlgCl ℓ)))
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
          (∀ τ : InfinitePlace F, 2 ≤ (w_i i).k τ) ∧
          (∀ τ : InfinitePlace F,
            (2 : ℤ) * (w_i i).detPow τ + ((w_i i).k τ : ℤ) = (k : ℤ)) ∧
          (∀ τ : InfinitePlace F, New.inducedPrime (p := ℓ) τ.embedding = u →
            (w_i i).k τ = k ∧ (w_i i).detPow τ = 0) ∧
          IsOpen (K_i i : Set D_v₀.QuatAdelic) ∧
          K_i i ≤ D_v₀.adelicOrderUnits (𝒪_i i) ∧
          (∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S →
            IsMaximalCompactAt D_v₀ (K_i i) w (φ_indef w hw)) ∧
          f_i i ∈ IndefQuatForms D_v₀ τ₀ hsplit₀ (w_i i) (K_i i) ∧
          f_i i ≠ 0 ∧
          (∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S →
            indefQuatHeckeT D_v₀ w (φ_indef w hw) (K_i i) (f_i i) = a_T_i i w • f_i i) ∧
          (∀ w : New.FinPlace F, (hw : w ≠ v₀) → w ∉ S → ∀ z : UpperHalfPlane,
            quatRightTranslate
              (D_v₀.diagAtPlace w (φ_indef w hw) (New.uniformizer w) (New.uniformizer w))
              (f_i i z) = a_S_i i w • f_i i z)) ∧
        (∀ w : New.FinPlace F, w ∉ S → (ℓ : 𝓞 F) ∉ w.asIdeal →
          (New.ιℓ (a_T w), fun i ↦ New.ιℓ (a_T_i i w)) ∈ N ∧
          (New.ιℓ (a_S w), fun i ↦ New.ιℓ (a_S_i i w)) ∈ N) ∧
        (u ∉ S →
          (∃ b_T : PadicAlgCl ℓ, b_T ≠ 0 ∧
            (b_T * New.ιℓ (a_T u), fun i ↦ b_T * New.ιℓ (a_T_i i u)) ∈ N) ∧
          (∃ b_S : PadicAlgCl ℓ, b_S ≠ 0 ∧
            (b_S * New.ιℓ (a_S u), fun i ↦ b_S * New.ιℓ (a_S_i i u)) ∈ N))
  /-- Split totally real quadratic base change for `[F : ℚ] ≥ 2` (covers both odd degree `[F : ℚ]`
  for `T-BC2` and unique-`u ∣ ℓ` even degree for `T-SHIM2` / `OddRank` gluing). -/
  split_quadratic_baseChange :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime]
      (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω],
      2 ≤ Module.finrank ℚ F →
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
      ∀ (S : Finset (New.FinPlace F)),
      ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀) (_ : NumberField.IsTotallyReal F₀)
        (_ : Algebra F F₀) (_ : Algebra F₀ New.Ω) (_ : IsScalarTower F F₀ New.Ω)
        (𝔫₀ : (Ideal (𝓞 F₀))⁰)
        (ψ₀ : NarrowRayClassGroup 𝔫₀ →* O'ˣ)
        (f₀ : AdelicFn F₀)
        (a₀ α₀ : HeightOneSpectrum (𝓞 F₀) → O'),
        Module.finrank F F₀ = 2 ∧
        (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal ∨ v ∈ S →
          (∃ w₁ w₂ : New.FinPlace F₀, w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v) ∧
          (∀ w : New.FinPlace F₀, w.below F = v → w.q = v.q)) ∧
        (∃ (q₀ : New.FinPlace F) (A : New.ClosurePlace),
          q₀ ∉ S ∧ (ℓ : 𝓞 F) ∉ q₀.asIdeal ∧ ¬ q₀.asIdeal ∣ 𝔫.1 ∧
          New.IsPlaceOver A q₀ ∧
          ∃ s ∈ New.inertiaGroup Gal(New.Ω/F) A,
            ∃ x : F₀, s (algebraMap F₀ New.Ω x) ≠ algebraMap F₀ New.Ω x) ∧
        (∀ w : HeightOneSpectrum (𝓞 F₀), (ℓ : 𝓞 F₀) ∈ w.asIdeal → w.asIdeal ∣ 𝔫₀.1) ∧
        (∀ w : New.FinPlace F₀, ¬ (w.below F).asIdeal ∣ 𝔫.1 → w.q = (w.below F).q →
          ¬ w.asIdeal ∣ 𝔫₀.1) ∧
        f₀ ∈ CuspFormsChar (k : ℤ) 𝔫₀ ((Units.map ι.toMonoidHom).comp ψ₀) ∧
        f₀ ≠ 0 ∧
        (∀ w : HeightOneSpectrum (𝓞 F₀), ¬ w.asIdeal ∣ 𝔫₀.1 →
          heckeT (k : ℤ) 𝔫₀ (primeIdeal0 w) f₀ = ι (a₀ w) • f₀) ∧
        (∀ w : HeightOneSpectrum (𝓞 F₀), (ℓ : 𝓞 F₀) ∈ w.asIdeal →
          heckeU (k : ℤ) 𝔫₀ (primeIdeal0 w) f₀ = ι (α₀ w) • f₀) ∧
        (∀ w : New.FinPlace F₀, (ℓ : 𝓞 F₀) ∈ w.asIdeal → α₀ w = α (w.below F)) ∧
        (∀ w : New.FinPlace F₀, ¬ w.asIdeal ∣ 𝔫₀.1 → ¬ (w.below F).asIdeal ∣ 𝔫.1 →
          w.q = (w.below F).q →
          a₀ w = a (w.below F) ∧
          charOnIdeal ψ₀ w.asIdeal = charOnIdeal ψ (w.below F).asIdeal)

end Lib.HilbertGalois
