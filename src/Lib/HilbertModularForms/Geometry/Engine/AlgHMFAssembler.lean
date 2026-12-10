module

public import Lib.HilbertModularForms.Geometry.Engine.LeftExactCechBaseChange
public import Lib.HilbertModularForms.Interface.GeometricHMFEngine
import Mathlib.Tactic.Lemma

/-!
# Direct Assembler for `AlgHMFData` from Flat Čech Presentations (`LeftExactCechBaseChange`)

Builds `AlgHMFData p F P` directly from a compact `GeometricHMFModelData p F P` (a
`FlatCechDatum ℤ_[p]` per `(k, 𝔫)` with `qexp` injective on `ℤ_[p]` and on `PadicResidue p`, each
only under the corresponding `IsAdmissibleWeight` guard), discharging `qexpAlg_injective` and
`qexpAlg_descent` on every admissible coefficient module. The guard is necessary: for odd `k` and a
unit of norm `-1` congruent to `1` modulo the `p`-part of `𝔫`, nonzero forms can have vanishing
ideal-indexed `q`-expansion in characteristic `≠ 2`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

abbrev QExpIndex (F : Type) [Field F] [NumberField F] : Type :=
  (Ideal (𝓞 F))⁰ ⊕ NarrowClassGroup F

def qExpEquivFun {F : Type} [Field F] [NumberField F] (R B : Type) [CommRing R]
    [AddCommGroup B] [Module R B] : QExpansion F B ≃ₗ[R] (QExpIndex F → B) where
  toFun q := Sum.elim q.1 q.2
  invFun φ := (fun 𝔪 ↦ φ (Sum.inl 𝔪), fun c ↦ φ (Sum.inr c))
  left_inv _ := rfl
  right_inv φ := funext fun i ↦ by cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by cases i <;> rfl

/-- Compact geometric model input generating `AlgHMFData p F P` via `LeftExactCechBaseChange`. -/
structure GeometricHMFModelData (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : PolarizationData F) : Type 1 where
  cech : (k : ℕ) → (𝔫 : (Ideal (𝓞 F))⁰) → FlatCechDatum ℤ_[p]
  diamond : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type) [AddCommGroup B] [Module ℤ_[p] B],
    NarrowRayClassGroup 𝔫 →* Module.End ℤ_[p] (cechSections (cech k 𝔫) B)
  map_diamond : ∀ {k 𝔫} {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂]
    [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (a : NarrowRayClassGroup 𝔫)
    (x : cechSections (cech k 𝔫) B₁),
    cechMap (cech k 𝔫) f (diamond k 𝔫 B₁ a x) = diamond k 𝔫 B₂ a (cechMap (cech k 𝔫) f x)
  mul : ∀ {k₁ k₂ 𝔫} {A : Type} [CommRing A] [Algebra ℤ_[p] A],
    cechSections (cech k₁ 𝔫) A → cechSections (cech k₂ 𝔫) A → cechSections (cech (k₁ + k₂) 𝔫) A
  diamond_mul : ∀ {k₁ k₂ 𝔫} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (a : NarrowRayClassGroup 𝔫) (x : cechSections (cech k₁ 𝔫) A) (y : cechSections (cech k₂ 𝔫) A),
    diamond (k₁ + k₂) 𝔫 A a (mul x y) = mul (diamond k₁ 𝔫 A a x) (diamond k₂ 𝔫 A a y)
  pullback : ∀ {k : ℕ} (𝔫 : (Ideal (𝓞 F))⁰) {B : Type} [AddCommGroup B] [Module ℤ_[p] B],
    cechSections (cech k 1) B →ₗ[ℤ_[p]] cechSections (cech k 𝔫) B
  map_pullback : ∀ {k} (𝔫 : (Ideal (𝓞 F))⁰) {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁]
    [AddCommGroup B₂] [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (x : cechSections (cech k 1) B₁),
    cechMap (cech k 𝔫) f (pullback 𝔫 x) = pullback 𝔫 (cechMap (cech k 1) f x)
  diamond_pullback : ∀ {k} (𝔫 : (Ideal (𝓞 F))⁰) {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
    (a : NarrowRayClassGroup 𝔫) (x : cechSections (cech k 1) B),
    diamond k 𝔫 B a (pullback 𝔫 x) = pullback 𝔫 (diamond k 1 B (narrowRayToOne 𝔫 a) x)
  qexp : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type) [AddCommGroup B] [Module ℤ_[p] B],
    cechSections (cech k 𝔫) B →ₗ[ℤ_[p]] QExpansion F B
  qexp_map : ∀ {k 𝔫} {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [AddCommGroup B₂]
    [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂) (x : cechSections (cech k 𝔫) B₁),
    qexp k 𝔫 B₂ (cechMap (cech k 𝔫) f x) = qExpPush f (qexp k 𝔫 B₁ x)
  qexp_mul : ∀ {k₁ k₂ 𝔫} {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (x : cechSections (cech k₁ 𝔫) A) (y : cechSections (cech k₂ 𝔫) A),
    qexp (k₁ + k₂) 𝔫 A (mul x y) = QExpansion.mul P (qexp k₁ 𝔫 A x) (qexp k₂ 𝔫 A y)
  qexp_pullback : ∀ {k} (𝔫 : (Ideal (𝓞 F))⁰) {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
    (x : cechSections (cech k 1) B), qexp k 𝔫 B (pullback 𝔫 x) = qexp k 1 B x
  qexp_inj_padic : ∀ (k : ℕ), 1 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰), IsAdmissibleWeight p k 𝔫 ℤ_[p] →
    Function.Injective (qexp k 𝔫 ℤ_[p])
  qexp_inj_residue : ∀ (k : ℕ), 1 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰),
    IsAdmissibleWeight p k 𝔫 (PadicResidue p) → Function.Injective (qexp k 𝔫 (PadicResidue p))
  const : ∀ (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O)
    (_hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) (B : Type) [AddCommGroup B] [Module ℤ_[p] B]
    [Module O B] [IsScalarTower ℤ_[p] O B], cechSections (cech k 𝔫) B →ₗ[ℤ_[p]] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B)
  const_map : ∀ {k 𝔫} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁] [Module O B₁] [IsScalarTower ℤ_[p] O B₁]
    [AddCommGroup B₂] [Module ℤ_[p] B₂] [Module O B₂] [IsScalarTower ℤ_[p] O B₂] (f : B₁ →ₗ[O] B₂)
    (x : cechSections (cech k 𝔫) B₁) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    const k 𝔫 O ζ hζ B₂ (cechMap (cech k 𝔫) (f.restrictScalars ℤ_[p]) x) g = f (const k 𝔫 O ζ hζ B₁ x g)
  const_mem_C_pkSpace : ∀ {k 𝔫} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A]
    (x : cechSections (cech k 𝔫) A), const k 𝔫 O ζ hζ A x ∈ C_pkSpace p k 𝔫 A
  const_diamond : ∀ {k 𝔫} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A]
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : cechSections (cech k 𝔫) A),
    const k 𝔫 O ζ hζ A (diamond k 𝔫 A (rayClassMk (narrowRayModulus 𝔫) 𝔞) x) =
      diamondCusp 𝔫 𝔞 A (const k 𝔫 O ζ hζ A x)
  const_mul : ∀ {k₁ k₂ 𝔫} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O} (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫))
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra O A] [IsScalarTower ℤ_[p] O A]
    (x : cechSections (cech k₁ 𝔫) A) (y : cechSections (cech k₂ 𝔫) A) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    const (k₁ + k₂) 𝔫 O ζ hζ A (mul x y) g = const k₁ 𝔫 O ζ hζ A x g * const k₂ 𝔫 O ζ hζ A y g
  const_pullback : ∀ {k} (𝔫 : (Ideal (𝓞 F))⁰) {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {ζ : O}
    (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
    [Module O B] [IsScalarTower ℤ_[p] O B] (x : cechSections (cech k 1) B) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    const k 𝔫 O ζ hζ B (pullback 𝔫 x) g = (open Classical in
      if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then
        const k 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O) B x g else 0)
  const_levelOne_map : ∀ {k} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
    [Module O B] [IsScalarTower ℤ_[p] O B] (f : ℤ_[p] →ₗ[ℤ_[p]] B)
    (x : cechSections (cech k 1) ℤ_[p]) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    const k 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O) B (cechMap (cech k 1) f x) g =
      f (const k 1 ℤ_[p] 1 (isPrimitiveRoot_one_cuspRootOrder_one p ℤ_[p]) ℤ_[p] x g)
  flatBridge_to : ∀ (k : ℕ), 2 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O)
    (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) (A : Type) [CommRing A] [Algebra ℤ_[p] A]
    [Algebra O A] [IsScalarTower ℤ_[p] O A] [Module.Finite ℤ_[p] A] [Module.IsTorsionFree ℤ_[p] A],
    IsAdmissibleWeight p k 𝔫 A → ∀ (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (x : cechSections (cech k 𝔫) A),
    (∀ a, diamond k 𝔫 A a x = cechMap (cech k 𝔫) (Algebra.lmul ℤ_[p] A (ψ a : A)) x) →
    qexp k 𝔫 A x ∈ formsOverChar P k 𝔫 A ψ ∧ (const k 𝔫 O ζ hζ A x = 0 → ∀ (φ : A →+* ℂ)
      (f : AdelicFn F), f ∈ ModularFormsChar k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) →
      qExp P k f = QExpansion.map φ (qexp k 𝔫 A x) →
      ∀ 𝒜 : CuspRep F, 𝒜.toCusp P 𝔫 ∈ CuspPUnram p 𝔫 → normConstTerm P k 𝔫 f 𝒜 = 0)
  flatBridge_of : ∀ (k : ℕ), 1 ≤ k → ∀ (𝔫 : (Ideal (𝓞 F))⁰) (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (ζ : O)
    (hζ : IsPrimitiveRoot ζ (cuspRootOrder p 𝔫)) (ιK : FractionRing O →+* ℂ),
    ιK (algebraMap O (FractionRing O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / (cuspRootOrder p 𝔫 : ℂ)) →
    IsAdmissibleWeight p k 𝔫 (FractionRing O) → ∀ (ψ : NarrowRayClassGroup 𝔫 →* (FractionRing O)ˣ)
    (f : AdelicFn F), f ∈ ModularFormsChar k 𝔫 ((Units.map ιK.toMonoidHom).comp ψ) →
    ∀ (q : QExpansion F (FractionRing O)), qExp P k f = QExpansion.map ιK q →
    ∃ x : cechSections (cech k 𝔫) (FractionRing O), qexp k 𝔫 (FractionRing O) x = q ∧
      (∀ a, diamond k 𝔫 (FractionRing O) a x =
        cechMap (cech k 𝔫) (Algebra.lmul ℤ_[p] (FractionRing O) (ψ a : FractionRing O)) x) ∧
      ∀ g, ιK (const k 𝔫 O ζ hζ (FractionRing O) x g) = constTermMap P p k 𝔫 f g
  hasseInv : cechSections (cech (p - 1) 1) (PadicResidue p)
  qexp_hasseInv : qexp (p - 1) 1 (PadicResidue p) hasseInv = (0, fun _ ↦ 1)
  const_hasseInv : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (B : Type) [AddCommGroup B] [Module ℤ_[p] B]
    [Module O B] [IsScalarTower ℤ_[p] O B] (f : PadicResidue p →ₗ[ℤ_[p]] B)
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
    const (p - 1) 1 O 1 (isPrimitiveRoot_one_cuspRootOrder_one p O) B
      (cechMap (cech (p - 1) 1) f hasseInv) g = f 1

def qexpFun {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (M : GeometricHMFModelData p F P)
    (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type) [AddCommGroup B] [Module ℤ_[p] B] :
    cechSections (M.cech k 𝔫) B →ₗ[ℤ_[p]] (QExpIndex F → B) :=
  (qExpEquivFun ℤ_[p] B).toLinearMap.comp (M.qexp k 𝔫 B)

lemma qexpFun_nat {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (M : GeometricHMFModelData p F P)
    {k : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {B₁ B₂ : Type} [AddCommGroup B₁] [Module ℤ_[p] B₁]
    [AddCommGroup B₂] [Module ℤ_[p] B₂] (f : B₁ →ₗ[ℤ_[p]] B₂)
    (x : cechSections (M.cech k 𝔫) B₁) (idx : QExpIndex F) :
    qexpFun M k 𝔫 B₂ (cechMap (M.cech k 𝔫) f x) idx = f (qexpFun M k 𝔫 B₁ x idx) := by
  simp only [qexpFun, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, M.qexp_map]
  cases idx <;> rfl

lemma qexpFun_inj_padic {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (M : GeometricHMFModelData p F P)
    {k : ℕ} (hk : 1 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (hadm : IsAdmissibleWeight p k 𝔫 ℤ_[p]) :
    Function.Injective (qexpFun M k 𝔫 ℤ_[p]) :=
  (qExpEquivFun ℤ_[p] ℤ_[p]).injective.comp (M.qexp_inj_padic k hk 𝔫 hadm)

lemma qexpFun_inj_quot {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (M : GeometricHMFModelData p F P)
    {k : ℕ} (hk : 1 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (hadm : IsAdmissibleWeight p k 𝔫 (PadicResidue p)) :
    Function.Injective (qexpFun M k 𝔫 (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) := by
  let eRing := Ideal.quotEquivOfEq (PadicInt.maximalIdeal_eq_span_p (p := p)).symm
  let e : (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) ≃ₗ[ℤ_[p]] PadicResidue p :=
    { eRing with
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        rfl }
  refine (qExpEquivFun ℤ_[p] _).injective.comp ?_
  intro x y hxy
  apply cechMap_injective_of_injective (M.cech k 𝔫) e.injective
  apply M.qexp_inj_residue k hk 𝔫 hadm
  rw [M.qexp_map, M.qexp_map, hxy]

/-- `PadicResidue 2` is `2`-torsion, hence admissible in every weight. -/
lemma two_zsmul_padicResidue_eq_zero {p : ℕ} [Fact p.Prime] (hp : p = 2)
    (b : PadicResidue p) : (2 : ℤ) • b = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_zsmul, Ideal.Quotient.eq_zero_iff_mem, zsmul_eq_mul,
    PadicInt.maximalIdeal_eq_span_p]
  have h2 : ((2 : ℤ) : ℤ_[p]) = (p : ℤ_[p]) := by
    rw [show (2 : ℤ) = ((p : ℕ) : ℤ) from by exact_mod_cast hp.symm, Int.cast_natCast]
  rw [h2]
  exact Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self _)

/-- `q`-expansion injectivity on every coefficient module `B` admissible for `(p, k, 𝔫)`, from the
two admissibility-guarded inputs `qexp_inj_padic` and `qexp_inj_residue`. In the pure `2`-torsion
branch only the residue-field input is available (`p = 2`), or `B = 0` (`p ≠ 2`). -/
lemma qexpFun_inj_of_adm {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {P : PolarizationData F} (M : GeometricHMFModelData p F P)
    {k : ℕ} (hk : 1 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) (B : Type) [AddCommGroup B] [Module ℤ_[p] B]
    (hadm : IsAdmissibleWeight p k 𝔫 B) : Function.Injective (qexpFun M k 𝔫 B) := by
  have hall : IsAdmissibleWeight p k 𝔫 ℤ_[p] → IsAdmissibleWeight p k 𝔫 (PadicResidue p) →
      Function.Injective (qexpFun M k 𝔫 B) := fun hP hK ↦
    cechSections_qexp_injective_all_of_dvr (M.cech k 𝔫) (PadicInt.irreducible_p (p := p))
      (QExpIndex F) (qexpFun M k 𝔫) (qexpFun_nat M) (qexpFun_inj_padic M hk 𝔫 hP)
      (qexpFun_inj_quot M hk 𝔫 hK) B
  rcases hadm with he | h2 | hU
  · exact hall (Or.inl he) (Or.inl he)
  · by_cases hp : p = 2
    · refine cechSections_qexp_injective_of_pow_smul_eq_zero (M.cech k 𝔫)
        (PadicInt.irreducible_p (p := p)) (QExpIndex F) (qexpFun M k 𝔫) (qexpFun_nat M)
        (qexpFun_inj_quot M hk 𝔫 (Or.inr (Or.inl (two_zsmul_padicResidue_eq_zero hp)))) 1 B
        fun b ↦ ?_
      rw [pow_one, Nat.cast_smul_eq_nsmul, ← natCast_zsmul,
        show ((p : ℕ) : ℤ) = 2 from by exact_mod_cast hp, h2 b]
    · have hcop : p.Coprime 2 := (Nat.coprime_primes Fact.out Nat.prime_two).mpr hp
      obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
      have hz : ∀ b : B, b = 0 := fun b ↦ by
        have h : ((2 : ℕ) : ℤ_[p]) • b = 0 := by
          rw [Nat.cast_smul_eq_nsmul, ← natCast_zsmul]
          exact_mod_cast h2 b
        calc b = (↑u⁻¹ : ℤ_[p]) • ((u : ℤ_[p]) • b) := by rw [smul_smul, Units.inv_mul, one_smul]
          _ = 0 := by rw [hu, h, smul_zero]
      have : Subsingleton B := ⟨fun a b ↦ by rw [hz a, hz b]⟩
      have := cechSections_subsingleton (M.cech k 𝔫) B
      exact Function.injective_of_subsingleton _
  · exact hall (Or.inr (Or.inr hU)) (Or.inr (Or.inr hU))

def algHMFData_of_modelData {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F}
    (M : GeometricHMFModelData p F P) : AlgHMFData p F P :=
  {
    AlgHMF := fun k 𝔫 B _ _ ↦ cechSections (M.cech k 𝔫) B
    mapAlg := fun {k 𝔫 B₁ B₂ _ _ _ _} ↦
      { toFun := cechMap (M.cech k 𝔫)
        map_add' := fun f g ↦ LinearMap.ext fun x ↦ Subtype.ext <| funext fun i ↦ by
          simp [cechMap, LinearMap.rTensor_add]
        map_smul' := fun r f ↦ LinearMap.ext fun x ↦ Subtype.ext <| funext fun i ↦ by
          simp [cechMap, LinearMap.rTensor_smul] }
    mapAlg_id := fun {k 𝔫 B _ _} ↦ cechMap_id (M.cech k 𝔫) B
    mapAlg_comp := fun {k 𝔫 B₁ B₂ B₃ _ _ _ _ _ _} g f ↦ cechMap_comp (M.cech k 𝔫) g f
    diamondAlg := M.diamond
    mapAlg_diamondAlg := M.map_diamond
    mulAlg := M.mul
    diamondAlg_mulAlg := M.diamond_mul
    pullbackLevel := M.pullback
    mapAlg_pullbackLevel := M.map_pullback
    diamondAlg_pullbackLevel := M.diamond_pullback
    qexpAlg := M.qexp
    qexpAlg_mapAlg := M.qexp_map
    qexpAlg_mulAlg := M.qexp_mul
    qexpAlg_pullbackLevel := M.qexp_pullback
    qexpAlg_injective := fun k hk 𝔫 B _ _ hadm x y hxy ↦
      qexpFun_inj_of_adm M hk 𝔫 B hadm (congrArg (qExpEquivFun ℤ_[p] B) hxy)
    qexpAlg_descent := fun k hk 𝔫 {B₁ B₂ _ _ _ _} _ hadm₂ f hf x q hxq ↦ by
      have hadmQ : IsAdmissibleWeight p k 𝔫 (B₂ ⧸ LinearMap.range f) :=
        Or.imp id (Or.imp (fun h c ↦ by
          obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ c
          rw [← map_zsmul (LinearMap.range f).mkQ, h b, map_zero]) id) hadm₂
      refine cechSections_qexp_descent_of_injective_coker (M.cech k 𝔫) (QExpIndex F)
        (qexpFun M k 𝔫) (qexpFun_nat M) f hf (qexpFun_inj_of_adm M hk 𝔫 _ hadmQ) x
        (qExpEquivFun ℤ_[p] B₁ q) ?_
      rw [qexpFun, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hxq]
      funext idx
      cases idx <;> rfl
    constAlg := M.const
    constAlg_mapAlg := M.const_map
    constAlg_mem_C_pkSpace := M.const_mem_C_pkSpace
    constAlg_diamondAlg := M.const_diamond
    constAlg_mulAlg := M.const_mul
    constAlg_pullbackLevel := M.const_pullback
    constAlg_levelOne_map := M.const_levelOne_map
    flatBridge_to_formsOverChar := M.flatBridge_to
    flatBridge_of_complex := M.flatBridge_of
    hasseInv := M.hasseInv
    qexpAlg_hasseInv := M.qexp_hasseInv
    constAlg_hasseInv := M.const_hasseInv
  }

theorem nonempty_algHMFData_of_modelData {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [NumberField F] [NumberField.IsTotallyReal F] {P : PolarizationData F}
    (M : GeometricHMFModelData p F P) : Nonempty (AlgHMFData p F P) :=
  ⟨algHMFData_of_modelData M⟩

end Lib.HilbertModularForms.Geometry.Engine
