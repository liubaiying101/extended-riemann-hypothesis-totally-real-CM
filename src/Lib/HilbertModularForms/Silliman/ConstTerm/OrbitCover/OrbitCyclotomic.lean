module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionReciprocity
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# General-`m_aux` Cyclotomic Field `OrbitEcyc` and Reciprocity Character

Generalizes `NormModel.MuTorsionReciprocity`'s cyclotomic setup from `m_aux = primeToPNorm`
to any `m_aux` with `¬ p ∣ m_aux` (in particular `mAuxTrue`):
- `orbitDGlob M := M.M_glob * m_aux`, `orbitMBig M 𝔫 := M.M_glob * m_aux * pPartNorm p 𝔫`;
- `OrbitEcyc M 𝔫 := CyclotomicField (orbitMBig M 𝔫) ℚ`, with `M.KGlob →+* OrbitEcyc M 𝔫` and
  compatible complex embedding `orbitEcycToComplex : OrbitEcyc M 𝔫 →+* ℂ`;
- `isGalois_orbitEcyc`, `finiteDimensional_orbitEcyc`;
- `orbitCycChar : Gal(OrbitEcyc M 𝔫 / M.KGlob) →* (ZMod (pPartNorm p 𝔫))ˣ`, sending `σ` with
  `σ(ζ) = ζ^{c_σ}` (`orbitDGlob M ∣ c_σ - 1`) to `(c_σ : (ZMod (pPartNorm p 𝔫))ˣ)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitCyclotomic

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Base cyclotomic modulus `orbitDGlob M := M.M_glob * m_aux` of `M.OGlob`. -/
abbrev orbitDGlob (M : S7CommonGlobalModels P p m_aux hpm) : ℕ :=
  M.M_glob * m_aux

/-- Full cyclotomic modulus `orbitMBig M 𝔫 := M.M_glob * m_aux * pPartNorm p 𝔫`. -/
abbrev orbitMBig (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  orbitDGlob M * pPartNorm p 𝔫

theorem orbitMBig_ne_zero (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    orbitMBig M 𝔫 ≠ 0 :=
  mul_ne_zero (NeZero.ne (orbitDGlob M)) (pPartNorm_ne_zero p 𝔫)

instance instNeZero_orbitMBig (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    NeZero (orbitMBig M 𝔫) :=
  ⟨orbitMBig_ne_zero M 𝔫⟩

/-- Cyclotomic field `OrbitEcyc M 𝔫 := CyclotomicField (orbitMBig M 𝔫) ℚ`. -/
abbrev OrbitEcyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) : Type :=
  CyclotomicField (orbitMBig M 𝔫) ℚ

/-- Canonical field embedding `M.KGlob →+* CyclotomicField (orbitDGlob M) ℚ`. -/
def kGlobToOrbitCycD (M : S7CommonGlobalModels P p m_aux hpm) :
    M.KGlob →+* CyclotomicField (orbitDGlob M) ℚ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  IsFractionRing.lift (A := M.OGlob)
    (g := awayLift (m := orbitDGlob M) (orbitDGlob M) (NeZero.ne (orbitDGlob M)))
    (awayLift_injective (orbitDGlob M) (NeZero.ne (orbitDGlob M)))

theorem splits_X_pow_sub_one_orbitEcyc (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    Polynomial.Splits
      ((Polynomial.X ^ orbitDGlob M - 1 : Polynomial ℚ).map (algebraMap ℚ (OrbitEcyc M 𝔫))) := by
  have : IsCyclotomicExtension {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫) :=
    CyclotomicField.isCyclotomicExtension (orbitMBig M 𝔫) ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (OrbitEcyc M 𝔫)
    (Set.mem_singleton (orbitMBig M 𝔫)) (orbitMBig_ne_zero M 𝔫)
  have hζ' : IsPrimitiveRoot ζ (pPartNorm p 𝔫 * orbitDGlob M) := by
    rw [mul_comm]; exact hζ
  have hζD : IsPrimitiveRoot (ζ ^ pPartNorm p 𝔫) (orbitDGlob M) :=
    hζ'.pow (mul_pos (Nat.pos_of_ne_zero (pPartNorm_ne_zero p 𝔫))
      (Nat.pos_of_ne_zero (NeZero.ne _))) rfl
  rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
  exact Polynomial.X_pow_sub_one_splits hζD

/-- Chosen `ℚ`-algebra embedding `CyclotomicField (orbitDGlob M) ℚ →ₐ[ℚ] OrbitEcyc M 𝔫`. -/
def orbitCycDToEcyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    CyclotomicField (orbitDGlob M) ℚ →ₐ[ℚ] OrbitEcyc M 𝔫 :=
  letI : IsCyclotomicExtension {orbitDGlob M} ℚ (CyclotomicField (orbitDGlob M) ℚ) :=
    CyclotomicField.isCyclotomicExtension (orbitDGlob M) ℚ
  letI : Polynomial.IsSplittingField ℚ (CyclotomicField (orbitDGlob M) ℚ)
      (Polynomial.X ^ orbitDGlob M - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one (orbitDGlob M) ℚ _
  Polynomial.IsSplittingField.lift (CyclotomicField (orbitDGlob M) ℚ)
    (Polynomial.X ^ orbitDGlob M - 1) (splits_X_pow_sub_one_orbitEcyc M 𝔫)

/-- Field embedding `M.KGlob →+* OrbitEcyc M 𝔫`. -/
def kGlobToOrbitEcyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    M.KGlob →+* OrbitEcyc M 𝔫 :=
  (orbitCycDToEcyc M 𝔫).toRingHom.comp (kGlobToOrbitCycD M)

/-- `M.KGlob`-algebra structure on `OrbitEcyc M 𝔫` via `kGlobToOrbitEcyc M 𝔫`. -/
@[instance_reducible]
def kGlobAlgOrbitEcyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    Algebra M.KGlob (OrbitEcyc M 𝔫) :=
  (kGlobToOrbitEcyc M 𝔫).toAlgebra

/-- Complex embedding `M.KGlob →+* ℂ` extending `M.ιO`. -/
def orbitKGlobToComplex (M : S7CommonGlobalModels P p m_aux hpm) : M.KGlob →+* ℂ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  IsFractionRing.lift (A := M.OGlob) (g := M.ιO) M.hιO

/-- Complex embedding `OrbitEcyc M 𝔫 →+* ℂ` extending `M.ιO : M.OGlob →+* ℂ`. -/
def orbitEcycToComplex (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    OrbitEcyc M 𝔫 →+* ℂ :=
  letI : Algebra (CyclotomicField (orbitDGlob M) ℚ) ℂ :=
    (cyclotomicComplexAlgHom (orbitDGlob M)).toRingHom.toAlgebra
  letI : Algebra (CyclotomicField (orbitDGlob M) ℚ) (OrbitEcyc M 𝔫) :=
    (orbitCycDToEcyc M 𝔫).toRingHom.toAlgebra
  letI : IsScalarTower ℚ (CyclotomicField (orbitDGlob M) ℚ) (OrbitEcyc M 𝔫) :=
    IsScalarTower.of_algebraMap_eq' ((orbitCycDToEcyc M 𝔫).comp_algebraMap.symm)
  letI : IsCyclotomicExtension {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫) :=
    CyclotomicField.isCyclotomicExtension (orbitMBig M 𝔫) ℚ
  letI : FiniteDimensional ℚ (OrbitEcyc M 𝔫) :=
    IsCyclotomicExtension.finiteDimensional {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫)
  letI : Algebra.IsAlgebraic (CyclotomicField (orbitDGlob M) ℚ) (OrbitEcyc M 𝔫) :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top _⟩
  (IsAlgClosed.lift : OrbitEcyc M 𝔫 →ₐ[CyclotomicField (orbitDGlob M) ℚ] ℂ).toRingHom

theorem orbitEcycToComplex_comp_kGlobToOrbitEcyc (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    (orbitEcycToComplex M 𝔫).comp (kGlobToOrbitEcyc M 𝔫) = orbitKGlobToComplex M := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  refine IsFractionRing.ringHom_ext (A := M.OGlob) fun o ↦ ?_
  change orbitEcycToComplex M 𝔫
      (orbitCycDToEcyc M 𝔫 (kGlobToOrbitCycD M (algebraMap M.OGlob M.KGlob o))) =
    orbitKGlobToComplex M (algebraMap M.OGlob M.KGlob o)
  dsimp only [kGlobToOrbitCycD, orbitKGlobToComplex]
  rw [IsFractionRing.lift_algebraMap (A := M.OGlob),
    IsFractionRing.lift_algebraMap (A := M.OGlob), M.hιO_eq, cycAwayComplexHom,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  let : Algebra (CyclotomicField (orbitDGlob M) ℚ) ℂ :=
    (cyclotomicComplexAlgHom (orbitDGlob M)).toRingHom.toAlgebra
  let : Algebra (CyclotomicField (orbitDGlob M) ℚ) (OrbitEcyc M 𝔫) :=
    (orbitCycDToEcyc M 𝔫).toRingHom.toAlgebra
  let : IsScalarTower ℚ (CyclotomicField (orbitDGlob M) ℚ) (OrbitEcyc M 𝔫) :=
    IsScalarTower.of_algebraMap_eq' ((orbitCycDToEcyc M 𝔫).comp_algebraMap.symm)
  let : IsCyclotomicExtension {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫) :=
    CyclotomicField.isCyclotomicExtension (orbitMBig M 𝔫) ℚ
  let : FiniteDimensional ℚ (OrbitEcyc M 𝔫) :=
    IsCyclotomicExtension.finiteDimensional {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫)
  let : Algebra.IsAlgebraic (CyclotomicField (orbitDGlob M) ℚ) (OrbitEcyc M 𝔫) :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top _⟩
  exact AlgHom.commutes (IsAlgClosed.lift : OrbitEcyc M 𝔫 →ₐ[CyclotomicField (orbitDGlob M) ℚ] ℂ) _

/-- Primitive `orbitMBig M 𝔫`-th root of unity in `(OrbitEcyc M 𝔫)ˣ` mapping to
`zetaBigComplex (orbitMBig M 𝔫)` under `orbitEcycToComplex`. -/
def orbitZetaBig (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    (OrbitEcyc M 𝔫)ˣ :=
  letI : IsCyclotomicExtension {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫) :=
    CyclotomicField.isCyclotomicExtension (orbitMBig M 𝔫) ℚ
  let ex := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (OrbitEcyc M 𝔫)
    (Set.mem_singleton (orbitMBig M 𝔫)) (orbitMBig_ne_zero M 𝔫)
  let ζ := ex.choose
  let hζ : IsPrimitiveRoot ζ (orbitMBig M 𝔫) := ex.choose_spec
  let hζC : IsPrimitiveRoot (orbitEcycToComplex M 𝔫 ζ) (orbitMBig M 𝔫) :=
    hζ.map_of_injective (orbitEcycToComplex M 𝔫).injective
  let hpow : (zetaBigComplex (orbitMBig M 𝔫) : ℂ) ^ orbitMBig M 𝔫 = 1 :=
    (isPrimitiveRoot_zetaBigComplex (orbitMBig M 𝔫) (orbitMBig_ne_zero M 𝔫)).pow_eq_one
  let a := (hζC.eq_pow_of_pow_eq_one hpow).choose
  Units.mk0 (ζ ^ a) (pow_ne_zero a (hζ.ne_zero (orbitMBig_ne_zero M 𝔫)))

theorem orbitEcycToComplex_orbitZetaBig (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    orbitEcycToComplex M 𝔫 (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) =
      zetaBigComplex (orbitMBig M 𝔫) := by
  let : IsCyclotomicExtension {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫) :=
    CyclotomicField.isCyclotomicExtension (orbitMBig M 𝔫) ℚ
  dsimp only [orbitZetaBig, Units.val_mk0]
  rw [map_pow]
  exact ((IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (OrbitEcyc M 𝔫)
    (Set.mem_singleton (orbitMBig M 𝔫)) (orbitMBig_ne_zero M 𝔫)).choose_spec.map_of_injective
      (orbitEcycToComplex M 𝔫).injective).eq_pow_of_pow_eq_one
        (isPrimitiveRoot_zetaBigComplex (orbitMBig M 𝔫)
          (orbitMBig_ne_zero M 𝔫)).pow_eq_one |>.choose_spec.2

theorem isPrimitiveRoot_orbitZetaBig (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    IsPrimitiveRoot (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) (orbitMBig M 𝔫) := by
  have h1 : IsPrimitiveRoot (orbitEcycToComplex M 𝔫 (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫))
      (orbitMBig M 𝔫) := by
    rw [orbitEcycToComplex_orbitZetaBig]
    exact isPrimitiveRoot_zetaBigComplex (orbitMBig M 𝔫) (orbitMBig_ne_zero M 𝔫)
  exact h1.of_map_of_injective (orbitEcycToComplex M 𝔫).injective

lemma isCyclotomicExtension_kGlob_orbitEcyc (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    IsCyclotomicExtension {orbitMBig M 𝔫} M.KGlob (OrbitEcyc M 𝔫) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : NeZero ((orbitMBig M 𝔫 : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (orbitMBig_ne_zero M 𝔫)⟩
  let : IsCyclotomicExtension {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫) :=
    CyclotomicField.isCyclotomicExtension (orbitMBig M 𝔫) ℚ
  let : CharZero M.OGlob := M.charZero_OGlob
  let : CharZero M.KGlob := IsFractionRing.charZero M.OGlob
  let : Algebra ℚ M.KGlob := RingHom.toAlgebra (Rat.castHom M.KGlob)
  let : IsScalarTower ℚ M.KGlob (OrbitEcyc M 𝔫) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ by
      change (q : OrbitEcyc M 𝔫) = kGlobToOrbitEcyc M 𝔫 (q : M.KGlob)
      exact (map_ratCast (kGlobToOrbitEcyc M 𝔫) q).symm
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · rintro n hn _; rw [Set.mem_singleton_iff.mp hn]
    exact ⟨orbitZetaBig M 𝔫, isPrimitiveRoot_orbitZetaBig M 𝔫⟩
  · have hx := IsCyclotomicExtension.adjoin_roots (S := {orbitMBig M 𝔫}) (A := ℚ)
      (B := OrbitEcyc M 𝔫) x
    have hle : Algebra.adjoin ℚ {b : OrbitEcyc M 𝔫 | ∃ n ∈ ({orbitMBig M 𝔫} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} ≤
        (Algebra.adjoin M.KGlob {b : OrbitEcyc M 𝔫 | ∃ n ∈ ({orbitMBig M 𝔫} : Set ℕ), n ≠ 0 ∧ b ^ n = 1}).restrictScalars ℚ :=
      Algebra.adjoin_le fun _ hb ↦ Algebra.subset_adjoin hb
    exact hle hx

lemma isGalois_orbitEcyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    IsGalois M.KGlob (OrbitEcyc M 𝔫) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  have : IsCyclotomicExtension {orbitMBig M 𝔫} M.KGlob (OrbitEcyc M 𝔫) :=
    isCyclotomicExtension_kGlob_orbitEcyc M 𝔫
  exact IsCyclotomicExtension.isGalois {orbitMBig M 𝔫} M.KGlob (OrbitEcyc M 𝔫)

lemma finiteDimensional_orbitEcyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    FiniteDimensional M.KGlob (OrbitEcyc M 𝔫) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  have : IsCyclotomicExtension {orbitMBig M 𝔫} M.KGlob (OrbitEcyc M 𝔫) :=
    isCyclotomicExtension_kGlob_orbitEcyc M 𝔫
  exact IsCyclotomicExtension.finiteDimensional {orbitMBig M 𝔫} M.KGlob (OrbitEcyc M 𝔫)

/-- Every `σ ∈ Gal(OrbitEcyc M 𝔫 / M.KGlob)` acts on `orbitZetaBig M 𝔫` by `ζ ↦ ζ ^ c_σ`
with `Nat.Coprime c_σ (orbitMBig M 𝔫)` and `(orbitDGlob M : ℤ) ∣ (c_σ : ℤ) - 1`. -/
theorem exists_orbitCycExp (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (σ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫) :
    ∃ c_σ : ℕ, Nat.Coprime c_σ (orbitMBig M 𝔫) ∧ (orbitDGlob M : ℤ) ∣ (c_σ : ℤ) - 1 ∧
      σ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) = (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c_σ := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  have hprim := isPrimitiveRoot_orbitZetaBig M 𝔫
  have hσ_pow : (σ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫)) ^ orbitMBig M 𝔫 = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨c_σ, -, hc_σ⟩ := hprim.eq_pow_of_pow_eq_one hσ_pow
  have hprim_c : IsPrimitiveRoot ((orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c_σ) (orbitMBig M 𝔫) := by
    rw [hc_σ]; exact hprim.map_of_injective σ.injective
  have hcop : Nat.Coprime c_σ (orbitMBig M 𝔫) :=
    (hprim.pow_iff_coprime (Nat.pos_of_ne_zero (orbitMBig_ne_zero M 𝔫)) c_σ).mp hprim_c
  have hζD_fix : σ ((orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ pPartNorm p 𝔫) =
      (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ pPartNorm p 𝔫 := by
    have hpowD : ((orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ pPartNorm p 𝔫) ^ orbitDGlob M = 1 := by
      rw [← pow_mul, mul_comm]; exact hprim.pow_eq_one
    let K := CyclotomicField (orbitDGlob M) ℚ
    have : IsCyclotomicExtension {orbitDGlob M} ℚ K :=
      CyclotomicField.isCyclotomicExtension (orbitDGlob M) ℚ
    obtain ⟨ζD, hζD⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ
      K (Set.mem_singleton (orbitDGlob M)) (NeZero.ne (orbitDGlob M))
    have hζD_E : IsPrimitiveRoot (orbitCycDToEcyc M 𝔫 ζD) (orbitDGlob M) :=
      hζD.map_of_injective (orbitCycDToEcyc M 𝔫).toRingHom.injective
    obtain ⟨k, -, hk⟩ := hζD_E.eq_pow_of_pow_eq_one hpowD
    have hζD_int : IsIntegral ℤ ζD :=
      ⟨Polynomial.X ^ orbitDGlob M - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne _),
        by simp [hζD.pow_eq_one]⟩
    let ζDO : 𝓞 K := ⟨ζD, hζD_int⟩
    have hcoe : ((ζDO ^ k : 𝓞 K) : K) = ζD ^ k := map_pow (algebraMap (𝓞 K) K) ζDO k
    have hk_glob : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ pPartNorm p 𝔫 =
        kGlobToOrbitEcyc M 𝔫 (algebraMap M.OGlob M.KGlob (algebraMap (𝓞 K) M.OGlob (ζDO ^ k))) := by
      rw [kGlobToOrbitEcyc, RingHom.comp_apply, kGlobToOrbitCycD,
        IsFractionRing.lift_algebraMap (A := M.OGlob),
        show (algebraMap (𝓞 K) M.OGlob (ζDO ^ k)) =
          algebraMap (𝓞 (CyclotomicField (orbitDGlob M) ℚ))
            (CycAway (orbitDGlob M) (orbitDGlob M)) _ from rfl,
        awayLift_algebraMap (m := orbitDGlob M) (orbitDGlob M) (NeZero.ne _), hcoe,
        AlgHom.toRingHom_eq_coe, map_pow, AlgHom.coe_toRingHom, ← hk]
    rw [hk_glob]; exact σ.commutes _
  have hcongr : (orbitDGlob M : ℤ) ∣ (c_σ : ℤ) - 1 := by
    have hzpow : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^
        (((c_σ : ℤ) - 1) * (pPartNorm p 𝔫 : ℤ)) = 1 := by
      rw [mul_comm, zpow_mul, zpow_natCast,
        zpow_sub_one₀ (pow_ne_zero _ (hprim.ne_zero (orbitMBig_ne_zero M 𝔫))),
        zpow_natCast, ← pow_mul, mul_comm (pPartNorm p 𝔫) c_σ, pow_mul, hc_σ, ← map_pow,
        hζD_fix, mul_inv_cancel₀ (pow_ne_zero _ (hprim.ne_zero (orbitMBig_ne_zero M 𝔫)))]
    have hdvd_int := (hprim.zpow_eq_one_iff_dvd _).mp hzpow
    rw [orbitMBig, Nat.cast_mul] at hdvd_int
    exact (mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr (pPartNorm_ne_zero p 𝔫))).mp hdvd_int
  exact ⟨c_σ, hcop, hcongr, hc_σ.symm⟩

private lemma orbitZetaBig_pow_eq_imp_zmod (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {a b : ℕ}
    (h : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ a = (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ b) :
    (a : ZMod (pPartNorm p 𝔫)) = (b : ZMod (pPartNorm p 𝔫)) := by
  have hprim := isPrimitiveRoot_orbitZetaBig M 𝔫
  have hz0 : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ≠ 0 := hprim.ne_zero (orbitMBig_ne_zero M 𝔫)
  have hz1 : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ ((a : ℤ) - (b : ℤ)) = 1 := by
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, h, div_self (pow_ne_zero b hz0)]
  have hdvd : (pPartNorm p 𝔫 : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
    (Int.ofNat_dvd.mpr (dvd_mul_left (pPartNorm p 𝔫) (orbitDGlob M))).trans
      ((hprim.zpow_eq_one_iff_dvd _).mp hz1)
  have hzeq : ((a : ℤ) : ZMod (pPartNorm p 𝔫)) = ((b : ℤ) : ZMod (pPartNorm p 𝔫)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub b a (pPartNorm p 𝔫)).mpr hdvd |>.symm
  simpa using hzeq

/-- Cyclotomic reciprocity character `Gal(OrbitEcyc M 𝔫 / M.KGlob) →* (ZMod (pPartNorm p 𝔫))ˣ`,
sending `σ` (with `σ(ζ) = ζ^{c_σ}`) to `(c_σ : (ZMod (pPartNorm p 𝔫))ˣ)`. -/
def orbitCycChar (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    (OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫) →* (ZMod (pPartNorm p 𝔫))ˣ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  { toFun := fun σ ↦
      let h := exists_orbitCycExp M 𝔫 σ
      ZMod.unitOfCoprime h.choose (h.choose_spec.1.coprime_dvd_right (dvd_mul_left _ _))
    map_one' := by
      apply Units.ext
      dsimp only [ZMod.coe_unitOfCoprime, Units.val_one]
      set c₁ := (exists_orbitCycExp M 𝔫 1).choose
      have h1 : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c₁ = (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ 1 := by
        rw [pow_one, ← (exists_orbitCycExp M 𝔫 1).choose_spec.2.2]; rfl
      simpa using orbitZetaBig_pow_eq_imp_zmod M 𝔫 h1
    map_mul' := fun σ₁ σ₂ ↦ by
      apply Units.ext
      dsimp only [ZMod.coe_unitOfCoprime, Units.val_mul]
      set c₁₂ := (exists_orbitCycExp M 𝔫 (σ₁ * σ₂)).choose
      set c₁ := (exists_orbitCycExp M 𝔫 σ₁).choose
      set c₂ := (exists_orbitCycExp M 𝔫 σ₂).choose
      have h12 : (σ₁ * σ₂) (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) =
          (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c₁₂ := (exists_orbitCycExp M 𝔫 (σ₁ * σ₂)).choose_spec.2.2
      have h1 : σ₁ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) =
          (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c₁ := (exists_orbitCycExp M 𝔫 σ₁).choose_spec.2.2
      have h2 : σ₂ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) =
          (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c₂ := (exists_orbitCycExp M 𝔫 σ₂).choose_spec.2.2
      have hcomp : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c₁₂ =
          (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ (c₁ * c₂) := by
        calc (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c₁₂
            = (σ₁ * σ₂) (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) := h12.symm
          _ = σ₁ (σ₂ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫)) := rfl
          _ = σ₁ ((orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c₂) := by rw [h2]
          _ = (σ₁ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫)) ^ c₂ := map_pow σ₁ _ c₂
          _ = ((orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c₁) ^ c₂ := by rw [h1]
          _ = (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ (c₁ * c₂) := (pow_mul _ c₁ c₂).symm
      simpa using orbitZetaBig_pow_eq_imp_zmod M 𝔫 hcomp }

end OrbitCyclotomic

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
