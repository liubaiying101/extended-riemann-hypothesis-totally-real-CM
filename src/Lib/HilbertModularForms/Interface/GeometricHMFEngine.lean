module

public import Lib.HilbertModularForms.Eisenstein.GroupRingW
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.IsotypicSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import Mathlib.Tactic.TypeStar

/-!
# Geometric Hilbert Modular Form Engine

Defines `GeometricHMFEngineProp` via a stack-free projective minimal-compactification model
(without toroidal compactifications for `g ≥ 2` or Deligne–Mumford stacks, valid at all primes `p`
including `p = 2` and `p ∣ d_F`, and all `[F : ℚ] ≥ 1`):
1. Shimura rationality and diamond integrality.
2. Algebraic Hilbert modular forms (`AlgHMF`) with `G_𝔫⁺`-action, multiplication, level-`1` pullback,
   `q`-expansion principle (Silliman 2024, Theorem 6.9 and Corollary 6.11), and `p`-unramified
   constant terms `constAlg`.
3. Flat base-change compatibility (Silliman 2024, Theorem 7.8) and the Cartier Hasse invariant `H`
   over `PadicResidue p = ℤ_[p] / (p)`.
4. Projective minimal-compactification geometry (`Sil24Prop82Geom` & `AuxFullLevelGeom`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum MonoidalCategory NumberField TauCeti TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

/-- Canonical residue field `𝔽_p = ℤ_[p] ⧸ 𝔪_{ℤ_[p]}` equipped with its `ℤ_[p]`-algebra structure. -/
abbrev PadicResidue (p : ℕ) [Fact p.Prime] : Type :=
  ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]

section Preliminaries

variable {F : Type} [Field F] [NumberField F]

/-- Prime-to-`p` order `m_p` of roots of unity defining all `p`-unramified cusps of level `𝔫`
(`Sil24 §6.2`, `silliman_2020_grvhmf.tex:1375`). Equal to `1` at level `𝔫 = 1`. -/
def cuspRootOrder (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  Ideal.absNorm 𝔫.1 / p ^ (Ideal.absNorm 𝔫.1).factorization p

theorem cuspRootOrder_pos (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : 0 < cuspRootOrder p 𝔫 :=
  Nat.ordCompl_pos p fun h0 ↦ nonZeroDivisors.ne_zero 𝔫.2 (Ideal.absNorm_eq_zero_iff.mp h0)

theorem cuspRootOrder_coprime (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    Nat.Coprime (cuspRootOrder p 𝔫) p :=
  (Nat.coprime_ordCompl (Fact.out : p.Prime) fun h0 ↦
    nonZeroDivisors.ne_zero 𝔫.2 (Ideal.absNorm_eq_zero_iff.mp h0)).symm

@[simp]
theorem cuspRootOrder_one (p : ℕ) : cuspRootOrder p (1 : (Ideal (𝓞 F))⁰) = 1 := by
  simp [cuspRootOrder]

theorem isPrimitiveRoot_one_cuspRootOrder_one (p : ℕ) (R : Type*) [CommRing R] :
    IsPrimitiveRoot (1 : R) (cuspRootOrder p (1 : (Ideal (𝓞 F))⁰)) := by
  rw [cuspRootOrder_one]; exact IsPrimitiveRoot.one

/-- Admissibility of parallel weight `k` at level `𝔫` over `B` (`Sil24 §6.1`, `BS2 L391`). -/
def IsAdmissibleWeight (p : ℕ) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type) [AddCommGroup B] : Prop :=
  Even k ∨ (∀ b : B, (2 : ℤ) • b = 0) ∨
    ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)

/-- Auxiliary `ℤ_[p]`-linear `q`-expansion pushforward (definitionally `QExpansion.mapLinear`). -/
def qExpPush {p : ℕ} [Fact p.Prime] {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁]
    [AddCommGroup B₂] [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) :
    QExpansion F B₁ →ₗ[ℤ_[p]] QExpansion F B₂ where
  toFun q := (fun 𝔪 ↦ f (q.1 𝔪), fun c ↦ f (q.2 c))
  map_add' _ _ := Prod.ext (funext fun _ ↦ map_add f _ _) (funext fun _ ↦ map_add f _ _)
  map_smul' _ _ := Prod.ext (funext fun _ ↦ map_smul f _ _) (funext fun _ ↦ map_smul f _ _)

/-- Canonical projection `NarrowRayClassGroup 𝔫 →* NarrowRayClassGroup 1`. -/
def narrowRayToOne (𝔫 : (Ideal (𝓞 F))⁰) :
    NarrowRayClassGroup 𝔫 →* NarrowRayClassGroup (1 : (Ideal (𝓞 F))⁰) :=
  TauCeti.GlobalNumberFields.classMap
    ((Modulus.dvd_iff (K := F) (𝔪 := narrowRayModulus (1 : (Ideal (𝓞 F))⁰))
      (𝔫 := narrowRayModulus 𝔫)).mpr ⟨one_dvd 𝔫.1, Finset.Subset.refl _⟩)

end Preliminaries

/-! ### Core Algebraic HMF Data -/

/-- Bundled algebraic Hilbert modular forms (`AlgHMF`), `q`-expansions, `p`-unramified constant
terms, Flat Bridge, and Cartier Hasse invariant for fixed `(p, F, P)`. -/
structure AlgHMFData (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) : Type 1 where
  AlgHMF : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → (B : Type) → [AddCommGroup B] → [Module ℤ_[p] B] → Type
  [instAddCommGroup : ∀ k 𝔫 B [AddCommGroup B] [Module ℤ_[p] B], AddCommGroup (AlgHMF k 𝔫 B)]
  [instModule : ∀ k 𝔫 B [AddCommGroup B] [Module ℤ_[p] B], Module ℤ_[p] (AlgHMF k 𝔫 B)]
  mapAlg : ∀ {k 𝔫} {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂]
    [Module ℤ_[p] B₂], (B₁ →ₗ[ℤ_[p]] B₂) →ₗ[ℤ_[p]] (AlgHMF k 𝔫 B₁ →ₗ[ℤ_[p]] AlgHMF k 𝔫 B₂)
  mapAlg_id : ∀ {k 𝔫} {B : Type} [AddCommGroup B] [Module ℤ_[p] B],
    mapAlg (k := k) (𝔫 := 𝔫) (LinearMap.id : B →ₗ[ℤ_[p]] B) = LinearMap.id
  mapAlg_comp : ∀ {k 𝔫} {B₁ B₂ B₃ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂]
    [Module ℤ_[p] B₂] [AddCommGroup B₃] [Module ℤ_[p] B₃]
    (g : B₂ →ₗ[ℤ_[p]] B₃) (f : B₁ →ₗ[ℤ_[p]] B₂),
    mapAlg (k := k) (𝔫 := 𝔫) (g ∘ₗ f) = mapAlg g ∘ₗ mapAlg f
  diamondAlg : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type) [AddCommGroup B] [Module ℤ_[p] B],
    NarrowRayClassGroup 𝔫 →* Module.End ℤ_[p] (AlgHMF k 𝔫 B)
  mapAlg_diamondAlg : ∀ {k 𝔫} {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂]
    [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (a : NarrowRayClassGroup 𝔫) (x : AlgHMF k 𝔫 B₁),
    mapAlg f (diamondAlg k 𝔫 B₁ a x) = diamondAlg k 𝔫 B₂ a (mapAlg f x)
  mulAlg : ∀ {k₁ k₂ 𝔫} {A : Type} [CommRing A] [Algebra ℤ_[p] A],
    AlgHMF k₁ 𝔫 A → AlgHMF k₂ 𝔫 A → AlgHMF (k₁ + k₂) 𝔫 A
  diamondAlg_mulAlg : ∀ {k₁ k₂ 𝔫} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (a : NarrowRayClassGroup 𝔫) (x : AlgHMF k₁ 𝔫 A) (y : AlgHMF k₂ 𝔫 A),
    diamondAlg (k₁ + k₂) 𝔫 A a (mulAlg x y) = mulAlg (diamondAlg k₁ 𝔫 A a x) (diamondAlg k₂ 𝔫 A a y)
  pullbackLevel : ∀ {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) {B : Type} [AddCommGroup B] [Module ℤ_[p] B],
    AlgHMF k 1 B →ₗ[ℤ_[p]] AlgHMF k 𝔫 B
  mapAlg_pullbackLevel : ∀ {k} (𝔫 : (Ideal (𝓞 F))⁰) {B₁ B₂ : Type} [AddCommGroup B₁]
    [Module ℤ_[p] B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂)
    (x : AlgHMF k 1 B₁), mapAlg f (pullbackLevel 𝔫 x) = pullbackLevel 𝔫 (mapAlg f x)
  diamondAlg_pullbackLevel : ∀ {k} (𝔫 : (Ideal (𝓞 F))⁰) {B : Type} [AddCommGroup B]
    [Module ℤ_[p] B] (a : NarrowRayClassGroup 𝔫) (x : AlgHMF k 1 B),
    diamondAlg k 𝔫 B a (pullbackLevel 𝔫 x) =
      pullbackLevel 𝔫 (diamondAlg k 1 B (narrowRayToOne 𝔫 a) x)
  qexpAlg : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type) [AddCommGroup B] [Module ℤ_[p] B],
    AlgHMF k 𝔫 B →ₗ[ℤ_[p]] QExpansion F B
  qexpAlg_mapAlg : ∀ {k 𝔫} {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂]
    [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (x : AlgHMF k 𝔫 B₁),
    qexpAlg k 𝔫 B₂ (mapAlg f x) = qExpPush f (qexpAlg k 𝔫 B₁ x)
  qexpAlg_mulAlg : ∀ {k₁ k₂ 𝔫} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (x : AlgHMF k₁ 𝔫 A) (y : AlgHMF k₂ 𝔫 A),
    qexpAlg (k₁ + k₂) 𝔫 A (mulAlg x y) = QExpansion.mul P (qexpAlg k₁ 𝔫 A x) (qexpAlg k₂ 𝔫 A y)
  qexpAlg_pullbackLevel : ∀ {k} (𝔫 : (Ideal (𝓞 F))⁰) {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
    (x : AlgHMF k 1 B), qexpAlg k 𝔫 B (pullbackLevel 𝔫 x) = qexpAlg k 1 B x
  qexpAlg_injective : ∀ (k : ℕ), 1 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰) (B : Type) [AddCommGroup B]
    [Module ℤ_[p] B], IsAdmissibleWeight p k 𝔫 B → Function.Injective (qexpAlg k 𝔫 B)
  qexpAlg_descent : ∀ (k : ℕ), 1 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰) {B₁ B₂ : Type} [AddCommGroup B₁]
    [Module ℤ_[p] B₁] [AddCommGroup B₂] [Module ℤ_[p] B₂], IsAdmissibleWeight p k 𝔫 B₁ →
    IsAdmissibleWeight p k 𝔫 B₂ → ∀ (f : B₁ →ₗ[ℤ_[p]] B₂), Function.Injective f →
    ∀ (x : AlgHMF k 𝔫 B₂) (q : QExpansion F B₁),
    qexpAlg k 𝔫 B₂ x = qExpPush f q → ∃ x₁ : AlgHMF k 𝔫 B₁, mapAlg f x₁ = x
  constAlg : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (ζ : O) (_hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    (B : Type) [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B],
    AlgHMF k 𝔫 B →ₗ[ℤ_[p]] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B)
  constAlg_mapAlg : ∀ {k 𝔫} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [Module O B₁] [IsScalarTower ℤ_[p] O B₁]
    [AddCommGroup B₂] [Module ℤ_[p] B₂] [Module O B₂] [IsScalarTower ℤ_[p] O B₂]
    (f : B₁ →ₗ[O] B₂) (x : AlgHMF k 𝔫 B₁) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    constAlg k 𝔫 O ζ hζ B₂ (mapAlg (f.restrictScalars ℤ_[p]) x) g = f (constAlg k 𝔫 O ζ hζ B₁ x g)
  constAlg_mem_C_pkSpace : ∀ {k 𝔫} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A]
    (x : AlgHMF k 𝔫 A), constAlg k 𝔫 O ζ hζ A x ∈ C_pkSpace p k 𝔫 A
  constAlg_diamondAlg : ∀ {k 𝔫} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A]
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : AlgHMF k 𝔫 A),
    constAlg k 𝔫 O ζ hζ A (diamondAlg k 𝔫 A (rayClassMk (narrowRayModulus 𝔫) 𝔞) x) =
      diamondCusp 𝔫 𝔞 A (constAlg k 𝔫 O ζ hζ A x)
  constAlg_mulAlg : ∀ {k₁ k₂ 𝔫} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A]
    (x : AlgHMF k₁ 𝔫 A) (y : AlgHMF k₂ 𝔫 A) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    constAlg (k₁ + k₂) 𝔫 O ζ hζ A (mulAlg x y) g =
      constAlg k₁ 𝔫 O ζ hζ A x g * constAlg k₂ 𝔫 O ζ hζ A y g
  constAlg_pullbackLevel : ∀ {k} (𝔫 : (Ideal (𝓞 F))⁰) {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {B : Type} [AddCommGroup B] [Module ℤ_[p] B] [Module O B] [IsScalarTower ℤ_[p] O B]
    (x : AlgHMF k 1 B) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    constAlg k 𝔫 O ζ hζ B (pullbackLevel 𝔫 x) g = (open Classical in
      if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then
        constAlg k 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O) B x g else 0)
  constAlg_levelOne_map : ∀ {k} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
    [Module O B] [IsScalarTower ℤ_[p] O B] (f : ℤ_[p] →ₗ[ℤ_[p]] B) (x : AlgHMF k 1 ℤ_[p])
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    constAlg k 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O) B (mapAlg f x) g =
      f (constAlg k 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p]) ℤ_[p] x g)
  flatBridge_to_formsOverChar : ∀ (k : ℕ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰) (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A]
    [Module.Finite ℤ_[p] A] [Module.IsTorsionFree ℤ_[p] A], IsAdmissibleWeight p k 𝔫 A →
    ∀ (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (x : AlgHMF k 𝔫 A),
    (∀ a, diamondAlg k 𝔫 A a x = mapAlg (Algebra.lmul ℤ_[p] A (ψ a : A)) x) →
    qexpAlg k 𝔫 A x ∈ formsOverChar P k 𝔫 A ψ ∧
      (constAlg k 𝔫 O ζ hζ A x = 0 → ∀ (φ : A →+* ℂ) (f : AdelicFn F),
        f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
        qExp P k f = QExpansion.map φ (qexpAlg k 𝔫 A x) →
        ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0)
  flatBridge_of_complex : ∀ (k : ℕ), 1 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰) (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) (ιK : FractionRing O →+* ℂ),
    ιK (algebraMap O (FractionRing O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder p 𝔫 : ℂ)) →
    IsAdmissibleWeight p k 𝔫 (FractionRing O) →
    ∀ (ψ : NarrowRayClassGroup 𝔫 →* (FractionRing O)ˣ) (f : AdelicFn F),
    f ∈ ModularFormsChar k 𝔫 ((Units.map ιK.toMonoidHom).comp ψ) →
    ∀ (q : QExpansion F (FractionRing O)), qExp P k f = QExpansion.map ιK q →
    ∃ x : AlgHMF k 𝔫 (FractionRing O), qexpAlg k 𝔫 (FractionRing O) x = q ∧
      (∀ a, diamondAlg k 𝔫 (FractionRing O) a x =
        mapAlg (Algebra.lmul ℤ_[p] (FractionRing O) (ψ a : FractionRing O)) x) ∧
      ∀ g, ιK (constAlg k 𝔫 O ζ hζ (FractionRing O) x g) = constTermMap P p k 𝔫 f g
  hasseInv : AlgHMF (p - 1) 1 (PadicResidue p)
  qexpAlg_hasseInv : qexpAlg (p - 1) 1 (PadicResidue p) hasseInv = (0, fun _ ↦ 1)
  constAlg_hasseInv : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (B : Type) [AddCommGroup B] [Module ℤ_[p] B]
    [Module O B] [IsScalarTower ℤ_[p] O B] (f : PadicResidue p →ₗ[ℤ_[p]] B)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    constAlg (p - 1) 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O) B (mapAlg f hasseInv) g = f 1

attribute [instance] AlgHMFData.instAddCommGroup AlgHMFData.instModule

/-! ### Projective Minimal-Compactification Geometry (Silliman 2024, Theorems 8.4 and 8.5) -/

/-- Projective minimal-compactification `G_𝔫⁺`-equivariant cusp-restriction geometry on
`M̃_1(𝔫)^{min}_R` directly feeding `AbstractEquivSurj.exists_surjective_isotypic_restriction_twist`
to prove `Sil24 Thm 8.4` without inverting `|G_𝔫⁺|` or `2` (zero `M^{tor}` for `g ≥ 2`). -/
structure Sil24Prop82Geom {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (D : AlgHMFData p F P)
    (𝔫 : (Ideal (𝓞 F))⁰) (ε : Fin 2)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Algebra O R]
    [IsScalarTower ℤ_[p] O R] : Type 1 where
  M : Type
  [instAddCommMonoidM : AddCommMonoid M]
  [instModuleM : Module R M]
  [instFiniteM : Module.Finite R M]
  Y : Scheme.{0}
  j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
  [instClosed : IsClosedImmersion j]
  eR : R →+* Γ(Y, ⊤)
  ℒ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y
  d : ℕ
  hd : 0 < d
  hℒ : Nonempty ((TauCeti.tensorPow ℒ d).obj ≅ (Scheme.Modules.pullback j).obj
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) 1))
  m : ℕ
  hm : 0 < m
  A : ℕ → Type
  B : ℕ → Type
  [instAddA : ∀ k, AddCommGroup (A k)]
  [instModA : ∀ k, Module Γ(Y, ⊤) (A k)]
  [instAddB : ∀ k, AddCommGroup (B k)]
  [instModB : ∀ k, Module Γ(Y, ⊤) (B k)]
  ρA : ∀ k, NarrowRayClassGroup 𝔫 →* Module.End Γ(Y, ⊤) (A k)
  ρB : ∀ k, NarrowRayClassGroup 𝔫 →* Module.End Γ(Y, ⊤) (B k)
  res : ∀ k, A k →ₗ[Γ(Y, ⊤)] B k
  hres : ∀ k, Silliman.IsEquivariant (ρA k) (ρB k) (res k)
  ℰ : Fin m → Y.Modules
  𝒬 : Fin m → Y.Modules
  [instQcohℰ : ∀ r, (ℰ r).IsQuasicoherent]
  [instFTℰ : ∀ r, (ℰ r).IsFiniteType]
  [instQcoh𝒬 : ∀ r, (𝒬 r).IsQuasicoherent]
  [instFT𝒬 : ∀ r, (𝒬 r).IsFiniteType]
  ρℰ : ∀ r, NarrowRayClassGroup 𝔫 →* End (ℰ r)
  ρ𝒬 : ∀ r, NarrowRayClassGroup 𝔫 →* End (𝒬 r)
  φ : ∀ r, ℰ r ⟶ 𝒬 r
  hφ : ∀ r, Silliman.SheafEquivariant (ρℰ r) (ρ𝒬 r) (φ r)
  hsplit : ∀ (r : Fin m) (y : Y), ∃ s :
    AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ((𝒬 r).presheaf.stalk y) →+
    AdicCompletion (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) ((ℰ r).presheaf.stalk y),
    (∀ (a : Γ(Y, ⊤)) x, s (Silliman.globalToCompletedStalk Y y a • x) =
      Silliman.globalToCompletedStalk Y y a • s x) ∧
    (∀ g x, s (Silliman.adicCompletionAction _ (Silliman.stalkAction y (ρ𝒬 r)) g x) =
      Silliman.adicCompletionAction _ (Silliman.stalkAction y (ρℰ r)) g (s x)) ∧
    ∀ x, AdicCompletion.map _ ((φ r).stalkₗ y) (s x) = x
  eA : ∀ (q : ℕ) (r : Fin m), A (m * q + r.1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ ℰ r, ⊤)
  eB : ∀ (q : ℕ) (r : Fin m), B (m * q + r.1) ≃ₗ[Γ(Y, ⊤)] Γ((TauCeti.tensorPow ℒ q).obj ⊗ 𝒬 r, ⊤)
  heA : ∀ (q : ℕ) (r : Fin m), Silliman.IsEquivariant (ρA (m * q + r.1))
    (Silliman.sectionsAction ⊤ (Silliman.tensorLeftAction _ (ρℰ r))) (eA q r).toLinearMap
  heB : ∀ (q : ℕ) (r : Fin m), Silliman.IsEquivariant (ρB (m * q + r.1))
    (Silliman.sectionsAction ⊤ (Silliman.tensorLeftAction _ (ρ𝒬 r))) (eB q r).toLinearMap
  hcomm : ∀ (q : ℕ) (r : Fin m), (eB q r).toLinearMap ∘ₗ res (m * q + r.1) =
    ((Scheme.Modules.sectionsFunctor ⊤).map
      ((tensorLeft (TauCeti.tensorPow ℒ q).obj).map (φ r))).hom ∘ₗ (eA q r).toLinearMap
  ιA : ∀ k, A k → D.AlgHMF (2 * k + ε.1) 𝔫 R
  ιA_smul : ∀ k (r : R) (a : A k), ιA k (eR r • a) = D.mapAlg (Algebra.lmul ℤ_[p] R r) (ιA k a)
  ιA_diamond : ∀ k (g : NarrowRayClassGroup 𝔫) (a : A k),
    ιA k (ρA k g a) = D.diamondAlg (2 * k + ε.1) 𝔫 R g (ιA k a)
  eB_cusp : ∀ k, B k ≃ C_pkSpace p (2 * k + ε.1) 𝔫 R
  eB_smul : ∀ k (r : R) (b : B k), eB_cusp k (eR r • b) = r • eB_cusp k b
  eB_diamond : ∀ k (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (b : B k),
    (eB_cusp k (ρB k (rayClassMk (narrowRayModulus 𝔫) 𝔞) b)).1 = diamondCusp 𝔫 𝔞 R (eB_cusp k b).1
  hcompat : ∀ k (a : A k), D.constAlg (2 * k + ε.1) 𝔫 O ζ hζ R (ιA k a) = (eB_cusp k (res k a)).1

attribute [instance] Sil24Prop82Geom.instAddCommMonoidM Sil24Prop82Geom.instModuleM
  Sil24Prop82Geom.instFiniteM Sil24Prop82Geom.instClosed Sil24Prop82Geom.instAddA
  Sil24Prop82Geom.instModA Sil24Prop82Geom.instAddB Sil24Prop82Geom.instModB
  Sil24Prop82Geom.instQcohℰ Sil24Prop82Geom.instFTℰ Sil24Prop82Geom.instQcoh𝒬
  Sil24Prop82Geom.instFT𝒬

/-- Auxiliary prime-to-`2p` full-level projective minimal compactification `Y_N = M(N)^{min}` over
`O_N = ℤ_[p][ζ_N]` with locally free `ℒ'_k` (Audit A Blocker 1, zero `M^{tor}` for `g ≥ 2`),
feeding `Sil24 Thm 8.5` (via Serre vanishing) and repaired `BS2 Lemma 5.1`. -/
structure AuxFullLevelGeom {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (D : AlgHMFData p F P) : Type 1 where
  O_N : Type
  [instCommRingON : CommRing O_N]
  [instIsDomainON : IsDomain O_N]
  [instIsDVRON : IsDiscreteValuationRing O_N]
  [instAlgON : Algebra ℤ_[p] O_N]
  [instFinON : Module.Finite ℤ_[p] O_N]
  M_N : Type
  [instAddMN : AddCommMonoid M_N]
  [instModMN : Module O_N M_N]
  [instFinMN : Module.Finite O_N M_N]
  Y_N : Scheme.{0}
  j_N : Y_N ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O_N M_N)
  [instClosedN : IsClosedImmersion j_N]
  ℒ_N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y_N
  d_N : ℕ
  hd_N : 0 < d_N
  hℒ_N : Nonempty ((TauCeti.tensorPow ℒ_N d_N).obj ≅ (Scheme.Modules.pullback j_N).obj
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O_N M_N) 1))
  m_N : ℕ
  hm_N : 0 < m_N
  ℒ' : ℕ → TauCeti.AlgebraicGeometry.InvertibleSheaf Y_N
  eTwist : ∀ (q : ℕ) (r : Fin m_N),
    (ℒ' (m_N * q + r.1)).obj ≅ (TauCeti.tensorPow ℒ_N q).obj ⊗ (ℒ' r.1).obj
  𝒬' : ℕ → Y_N.Modules
  [instQcoh𝒬' : ∀ k, (𝒬' k).IsQuasicoherent]
  [instFT𝒬' : ∀ k, (𝒬' k).IsFiniteType]
  π_p : ∀ k, (ℒ' k).obj ⟶ 𝒬' k
  hSE : ∀ k, ∃ (f : (ℒ' k).obj ⟶ (ℒ' k).obj) (hz : f ≫ π_p k = 0),
    (ShortComplex.mk f (π_p k) hz).ShortExact
  mulFull : ∀ {k₁ k₂ : ℕ}, Γ((ℒ' k₁).obj, ⊤) → Γ((ℒ' k₂).obj, ⊤) → Γ((ℒ' (k₁ + k₂)).obj, ⊤)
  hasseFullPow : ∀ n : ℕ, Γ(𝒬' (n * (p - 1)), ⊤)
  qexpFull : ∀ k : ℕ, Γ((ℒ' k).obj, ⊤) →ₗ[ℤ] QExpansion F O_N
  constFull : ∀ k : ℕ, Γ((ℒ' k).obj, ⊤) →ₗ[ℤ] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → O_N)
  qexpFull_mulFull : ∀ {k₁ k₂ : ℕ} (x : Γ((ℒ' k₁).obj, ⊤)) (y : Γ((ℒ' k₂).obj, ⊤)),
    qexpFull (k₁ + k₂) (mulFull x y) = QExpansion.mul P (qexpFull k₁ x) (qexpFull k₂ y)
  constFull_mulFull : ∀ {k₁ k₂ : ℕ} (x : Γ((ℒ' k₁).obj, ⊤)) (y : Γ((ℒ' k₂).obj, ⊤))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    constFull (k₁ + k₂) (mulFull x y) g = constFull k₁ x g * constFull k₂ y g
  lift_hasseFullPow_mod_p : ∀ (n : ℕ) (A₀ : Γ((ℒ' (n * (p - 1))).obj, ⊤)),
    (π_p (n * (p - 1))).app ⊤ A₀ = hasseFullPow n →
    (∀ 𝔪 : (Ideal (𝓞 F))⁰, (p : O_N) ∣ (qexpFull _ A₀).coeff 𝔪) ∧
    (∀ c : NarrowClassGroup F, (p : O_N) ∣ (qexpFull _ A₀).const c - 1) ∧
    (∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], (p : O_N) ∣ constFull _ A₀ g - 1)
  Δ : Type
  [instGroupΔ : Group Δ]
  [instFiniteΔ : Finite Δ]
  act : ∀ k : ℕ, Δ →* Module.End ℤ (Γ((ℒ' k).obj, ⊤))
  act_preserves_one_mod : ∀ (k : ℕ), Even k → ∀ (r : ℕ) (δ : Δ) (A : Γ((ℒ' k).obj, ⊤)),
    (∀ 𝔪, (p : O_N) ^ r ∣ (qexpFull k A).coeff 𝔪) →
    (∀ c, (p : O_N) ^ r ∣ (qexpFull k A).const c - 1) →
    (∀ g, (p : O_N) ^ r ∣ constFull k A g - 1) →
    (∀ 𝔪, (p : O_N) ^ r ∣ (qexpFull k (act k δ A)).coeff 𝔪) ∧
    (∀ c, (p : O_N) ^ r ∣ (qexpFull k (act k δ A)).const c - 1) ∧
    (∀ g, (p : O_N) ^ r ∣ constFull k (act k δ A) g - 1)
  descend_invariants : ∀ (k : ℕ), Even k → 1 ≤ k → ∀ (S : Γ((ℒ' k).obj, ⊤)),
    (∀ δ : Δ, act k δ S = S) → ∃ S₁ : D.AlgHMF k 1 ℤ_[p],
      (∀ a : NarrowRayClassGroup 1, D.diamondAlg k 1 ℤ_[p] a S₁ = S₁) ∧
      QExpansion.map (algebraMap ℤ_[p] O_N) (D.qexpAlg k 1 ℤ_[p] S₁) = qexpFull k S ∧
      ∀ g, algebraMap ℤ_[p] O_N
        (D.constAlg k 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p]) ℤ_[p] S₁ g) =
        constFull k S g

attribute [instance] AuxFullLevelGeom.instCommRingON AuxFullLevelGeom.instIsDomainON
  AuxFullLevelGeom.instIsDVRON AuxFullLevelGeom.instAlgON AuxFullLevelGeom.instFinON
  AuxFullLevelGeom.instAddMN AuxFullLevelGeom.instModMN AuxFullLevelGeom.instFinMN
  AuxFullLevelGeom.instClosedN AuxFullLevelGeom.instQcoh𝒬' AuxFullLevelGeom.instFT𝒬'
  AuxFullLevelGeom.instGroupΔ AuxFullLevelGeom.instFiniteΔ

/-- **Frozen seam `S-#4`** (`T-HBM-A` + `T-HBM-B`, Phase II Wave 0): unified geometric Hilbert
modular form engine discharging Contract `#7(a1)`, `Trap 1`, algebraic HMFs, Flat Bridge, Cartier
Hasse invariant `H`, and projective minimal-compactification geometry (zero `M^{tor}` for `g ≥ 2`). -/
structure GeometricHMFEngineProp : Prop where
  integralLatticeFull :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] (P : PolarizationData F)
      (k : ℤ), 2 ≤ k → ∀ 𝔫 : (Ideal (𝓞 F))⁰,
      IntegralLatticeFull P k 𝔫 ∧ qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ
  diamondIntegralCuspStable :
    ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] (P : PolarizationData F)
      (k : ℤ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      {f : AdelicFn F}, f ∈ CuspForms k (K1 𝔫) →
      (∃ c : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c = qExp P k f) →
      ∃ c' : QExpansion F ℤ, QExpansion.map (Int.castRingHom ℂ) c' = qExp P k (diamond 𝔫 𝔞 f)
  geometricPackage :
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
      (P : PolarizationData F),
      ∃ D : AlgHMFData p F P, Nonempty (AuxFullLevelGeom D) ∧
        ∀ (𝔫 : (Ideal (𝓞 F))⁰) (ε : Fin 2)
          (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]
          [Module.Finite ℤ_[p] O] (ζ : O) (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
          (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra ℤ_[p] R] [Algebra O R]
          [IsScalarTower ℤ_[p] O R],
          IsAdmissibleWeight p ε.1 𝔫 R → Nonempty (Sil24Prop82Geom D 𝔫 ε O ζ hζ R)

end Lib.HilbertModularForms
