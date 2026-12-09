module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.OrbitCyclotomic
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionReciprocity
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Galois Tower `M.KGlob ↪ OrbitEcyc M 𝔫 ↪ CyclotomicField D ℚ ↪ ℂ` (`BigCycTower`)

For any positive `D` with `orbitMBig M 𝔫 ∣ D`:
- `orbitEcycToBigCyc`, `kGlobToBigCyc`, `bigCycToComplex`, `bigCycZeta`;
- `isGalois_bigCyc`, `finiteDimensional_bigCyc`, and restriction `restrictBigCycGal`;
- `exists_bigCycGal_params`: lifts every `σ ∈ Gal(CyclotomicField D ℚ / M.KGlob)` to
  `σ_ℂ : ℂ ≃+* ℂ` and cyclotomic exponents `(c_σ, d_σ, q₀)` with `orbitDGlob M ∣ c_σ - 1, d_σ - 1`
  and `(c_σ : ZMod (pPartNorm p 𝔫)) = orbitCycChar (restrictBigCycGal σ)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section BigCycTower

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `ℚ`-algebra embedding `OrbitEcyc M 𝔫 →ₐ[ℚ] CyclotomicField D ℚ` for `orbitMBig M 𝔫 ∣ D`. -/
def orbitEcycToBigCyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    OrbitEcyc M 𝔫 →ₐ[ℚ] CyclotomicField D ℚ :=
  letI : IsCyclotomicExtension {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫) :=
    CyclotomicField.isCyclotomicExtension (orbitMBig M 𝔫) ℚ
  letI : Polynomial.IsSplittingField ℚ (OrbitEcyc M 𝔫) (Polynomial.X ^ orbitMBig M 𝔫 - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one (orbitMBig M 𝔫) ℚ _
  Polynomial.IsSplittingField.lift (OrbitEcyc M 𝔫) (Polynomial.X ^ orbitMBig M 𝔫 - 1) (by
    have : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
      CyclotomicField.isCyclotomicExtension D ℚ
    obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField D ℚ)
      (Set.mem_singleton D) (NeZero.ne D)
    obtain ⟨q, hq⟩ := hdiv
    have hζ' : IsPrimitiveRoot ζ (q * orbitMBig M 𝔫) := by rw [mul_comm, ← hq]; exact hζ
    have hζM : IsPrimitiveRoot (ζ ^ q) (orbitMBig M 𝔫) :=
      hζ'.pow (by rw [mul_comm, ← hq]; exact Nat.pos_of_ne_zero (NeZero.ne D)) rfl
    rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
    exact Polynomial.X_pow_sub_one_splits hζM)

/-- Field embedding `M.KGlob →+* CyclotomicField D ℚ` factoring through `OrbitEcyc M 𝔫`. -/
def kGlobToBigCyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    M.KGlob →+* CyclotomicField D ℚ :=
  (orbitEcycToBigCyc M 𝔫 D hdiv).toRingHom.comp (kGlobToOrbitEcyc M 𝔫)

/-- Complex embedding `CyclotomicField D ℚ →+* ℂ` extending `orbitEcycToComplex M 𝔫`. -/
def bigCycToComplex (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    CyclotomicField D ℚ →+* ℂ :=
  let : Algebra (OrbitEcyc M 𝔫) ℂ := (orbitEcycToComplex M 𝔫).toAlgebra
  let : Algebra (OrbitEcyc M 𝔫) (CyclotomicField D ℚ) := (orbitEcycToBigCyc M 𝔫 D hdiv).toRingHom.toAlgebra
  let : IsScalarTower ℚ (OrbitEcyc M 𝔫) (CyclotomicField D ℚ) :=
    IsScalarTower.of_algebraMap_eq' ((orbitEcycToBigCyc M 𝔫 D hdiv).comp_algebraMap.symm)
  let : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) := CyclotomicField.isCyclotomicExtension D ℚ
  let : FiniteDimensional ℚ (CyclotomicField D ℚ) := IsCyclotomicExtension.finiteDimensional {D} ℚ _
  let : Algebra.IsAlgebraic (OrbitEcyc M 𝔫) (CyclotomicField D ℚ) :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top _⟩
  (IsAlgClosed.lift : CyclotomicField D ℚ →ₐ[OrbitEcyc M 𝔫] ℂ).toRingHom

theorem bigCycToComplex_comp_orbitEcycToBigCyc (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    (bigCycToComplex M 𝔫 D hdiv).comp (orbitEcycToBigCyc M 𝔫 D hdiv).toRingHom =
      orbitEcycToComplex M 𝔫 := by
  ext x
  let : Algebra (OrbitEcyc M 𝔫) ℂ := (orbitEcycToComplex M 𝔫).toAlgebra
  let : Algebra (OrbitEcyc M 𝔫) (CyclotomicField D ℚ) := (orbitEcycToBigCyc M 𝔫 D hdiv).toRingHom.toAlgebra
  let : IsScalarTower ℚ (OrbitEcyc M 𝔫) (CyclotomicField D ℚ) :=
    IsScalarTower.of_algebraMap_eq' ((orbitEcycToBigCyc M 𝔫 D hdiv).comp_algebraMap.symm)
  let : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) := CyclotomicField.isCyclotomicExtension D ℚ
  let : FiniteDimensional ℚ (CyclotomicField D ℚ) := IsCyclotomicExtension.finiteDimensional {D} ℚ _
  let : Algebra.IsAlgebraic (OrbitEcyc M 𝔫) (CyclotomicField D ℚ) :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top _⟩
  exact AlgHom.commutes (IsAlgClosed.lift : CyclotomicField D ℚ →ₐ[OrbitEcyc M 𝔫] ℂ) x

theorem bigCycToComplex_comp_kGlobToBigCyc (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    (bigCycToComplex M 𝔫 D hdiv).comp (kGlobToBigCyc M 𝔫 D hdiv) = orbitKGlobToComplex M := by
  rw [kGlobToBigCyc, ← RingHom.comp_assoc, bigCycToComplex_comp_orbitEcycToBigCyc,
    orbitEcycToComplex_comp_kGlobToOrbitEcyc]

/-- Primitive `D`-th root of unity in `CyclotomicField D ℚ` mapping to `exp (2πi / D)` under
`bigCycToComplex`. -/
def bigCycZeta (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) : (CyclotomicField D ℚ)ˣ :=
  letI : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  let ex := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField D ℚ)
    (Set.mem_singleton D) (NeZero.ne D)
  let ζ := ex.choose
  let hζ : IsPrimitiveRoot ζ D := ex.choose_spec
  let hζC : IsPrimitiveRoot (bigCycToComplex M 𝔫 D hdiv ζ) D :=
    hζ.map_of_injective (bigCycToComplex M 𝔫 D hdiv).injective
  let hpow : (zetaBigComplex D : ℂ) ^ D = 1 :=
    (isPrimitiveRoot_zetaBigComplex D (NeZero.ne D)).pow_eq_one
  let a := (hζC.eq_pow_of_pow_eq_one hpow).choose
  Units.mk0 (ζ ^ a) (pow_ne_zero a (hζ.ne_zero (NeZero.ne D)))

theorem bigCycToComplex_bigCycZeta (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    bigCycToComplex M 𝔫 D hdiv (bigCycZeta M 𝔫 D hdiv : CyclotomicField D ℚ) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) := by
  let : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  dsimp only [bigCycZeta, Units.val_mk0]
  rw [map_pow]
  exact ((IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField D ℚ)
    (Set.mem_singleton D) (NeZero.ne D)).choose_spec.map_of_injective
      (bigCycToComplex M 𝔫 D hdiv).injective).eq_pow_of_pow_eq_one
        (isPrimitiveRoot_zetaBigComplex D (NeZero.ne D)).pow_eq_one |>.choose_spec.2

theorem isPrimitiveRoot_bigCycZeta (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    IsPrimitiveRoot (bigCycZeta M 𝔫 D hdiv : CyclotomicField D ℚ) D := by
  have h1 : IsPrimitiveRoot
      (bigCycToComplex M 𝔫 D hdiv (bigCycZeta M 𝔫 D hdiv : CyclotomicField D ℚ)) D := by
    rw [bigCycToComplex_bigCycZeta]
    exact isPrimitiveRoot_zetaBigComplex D (NeZero.ne D)
  exact h1.of_map_of_injective (bigCycToComplex M 𝔫 D hdiv).injective

lemma isCyclotomicExtension_kGlob_bigCyc (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
    IsCyclotomicExtension {D} M.KGlob (CyclotomicField D ℚ) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  let : NeZero ((D : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne D)⟩
  let : IsCyclotomicExtension {D} ℚ (CyclotomicField D ℚ) :=
    CyclotomicField.isCyclotomicExtension D ℚ
  let : CharZero M.OGlob := M.charZero_OGlob
  let : CharZero M.KGlob := IsFractionRing.charZero M.OGlob
  let : Algebra ℚ M.KGlob := RingHom.toAlgebra (Rat.castHom M.KGlob)
  let : IsScalarTower ℚ M.KGlob (CyclotomicField D ℚ) :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (map_ratCast (kGlobToBigCyc M 𝔫 D hdiv) q).symm
  rw [IsCyclotomicExtension.iff_adjoin_eq_top]
  refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · rintro n hn _; rw [Set.mem_singleton_iff.mp hn]
    exact ⟨bigCycZeta M 𝔫 D hdiv, isPrimitiveRoot_bigCycZeta M 𝔫 D hdiv⟩
  · have hx := IsCyclotomicExtension.adjoin_roots (S := {D}) (A := ℚ) (B := CyclotomicField D ℚ) x
    exact (Algebra.adjoin_le fun _ hb ↦ Algebra.subset_adjoin hb :
      Algebra.adjoin ℚ _ ≤ (Algebra.adjoin M.KGlob _).restrictScalars ℚ) hx

lemma isGalois_bigCyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
    IsGalois M.KGlob (CyclotomicField D ℚ) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  have : IsCyclotomicExtension {D} M.KGlob (CyclotomicField D ℚ) :=
    isCyclotomicExtension_kGlob_bigCyc M 𝔫 D hdiv
  exact IsCyclotomicExtension.isGalois {D} M.KGlob (CyclotomicField D ℚ)

lemma finiteDimensional_bigCyc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
    FiniteDimensional M.KGlob (CyclotomicField D ℚ) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  have : IsCyclotomicExtension {D} M.KGlob (CyclotomicField D ℚ) :=
    isCyclotomicExtension_kGlob_bigCyc M 𝔫 D hdiv
  exact IsCyclotomicExtension.finiteDimensional {D} M.KGlob (CyclotomicField D ℚ)

lemma orbitEcycToBigCyc_orbitZetaBig (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    orbitEcycToBigCyc M 𝔫 D hdiv (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) =
      (bigCycZeta M 𝔫 D hdiv : CyclotomicField D ℚ) ^ (D / orbitMBig M 𝔫) := by
  apply (bigCycToComplex M 𝔫 D hdiv).injective
  have hcomp := RingHom.congr_fun (bigCycToComplex_comp_orbitEcycToBigCyc M 𝔫 D hdiv)
    (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hcomp
  rw [hcomp, orbitEcycToComplex_orbitZetaBig, map_pow, bigCycToComplex_bigCycZeta]
  dsimp only [zetaBigComplex, Units.val_mk0]
  rw [← Complex.exp_natCast_mul]; congr 1
  have hk : D = orbitMBig M 𝔫 * (D / orbitMBig M 𝔫) := (Nat.mul_div_cancel' hdiv).symm
  have hkC : (D : ℂ) = (orbitMBig M 𝔫 : ℂ) * ((D / orbitMBig M 𝔫 : ℕ) : ℂ) := by exact_mod_cast hk
  have hk0 : ((D / orbitMBig M 𝔫 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h0 ↦ NeZero.ne D (by rw [hk, h0, mul_zero]))
  rw [hkC]; field_simp

private lemma exists_bigCyc_exp (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D)
    (σ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
      CyclotomicField D ℚ ≃ₐ[M.KGlob] CyclotomicField D ℚ) :
    ∃ c_σ : ℕ, 1 ≤ c_σ ∧ Nat.Coprime c_σ D ∧
      σ (bigCycZeta M 𝔫 D hdiv : CyclotomicField D ℚ) =
        (bigCycZeta M 𝔫 D hdiv : CyclotomicField D ℚ) ^ c_σ := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  have hprimD := isPrimitiveRoot_bigCycZeta M 𝔫 D hdiv
  have hDpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  obtain ⟨c₀, -, hc₀⟩ := hprimD.eq_pow_of_pow_eq_one
    (show (σ (bigCycZeta M 𝔫 D hdiv : CyclotomicField D ℚ)) ^ D = 1 by
      rw [← map_pow, hprimD.pow_eq_one, map_one])
  refine ⟨c₀ + D, Nat.le_add_left_of_le hDpos, ?_, by rw [pow_add, hprimD.pow_eq_one, mul_one, hc₀]⟩
  have hprim_c : IsPrimitiveRoot ((bigCycZeta M 𝔫 D hdiv : CyclotomicField D ℚ) ^ (c₀ + D)) D := by
    rw [pow_add, hprimD.pow_eq_one, mul_one, hc₀]; exact hprimD.map_of_injective σ.injective
  exact (hprimD.pow_iff_coprime hDpos (c₀ + D)).mp hprim_c

theorem exists_restrictBigCycGal (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D)
    (σ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
      CyclotomicField D ℚ ≃ₐ[M.KGlob] CyclotomicField D ℚ) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    ∃ σ_E : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫,
      ∀ x : OrbitEcyc M 𝔫, orbitEcycToBigCyc M 𝔫 D hdiv (σ_E x) = σ (orbitEcycToBigCyc M 𝔫 D hdiv x) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  have : IsCyclotomicExtension {orbitMBig M 𝔫} ℚ (OrbitEcyc M 𝔫) :=
    CyclotomicField.isCyclotomicExtension (orbitMBig M 𝔫) ℚ
  have hpos : 0 < orbitMBig M 𝔫 := Nat.pos_of_ne_zero (orbitMBig_ne_zero M 𝔫)
  obtain ⟨c_σ, -, hc_cop, hc_pow⟩ := exists_bigCyc_exp M 𝔫 D hdiv σ
  let uM : (ZMod (orbitMBig M 𝔫))ˣ := ZMod.unitOfCoprime c_σ (hc_cop.coprime_dvd_right hdiv)
  let σQ : OrbitEcyc M 𝔫 ≃ₐ[ℚ] OrbitEcyc M 𝔫 :=
    (IsCyclotomicExtension.autEquivPow (OrbitEcyc M 𝔫)
      (Polynomial.cyclotomic.irreducible_rat hpos)).symm uM
  let f₁ : OrbitEcyc M 𝔫 →ₐ[ℚ] CyclotomicField D ℚ := (orbitEcycToBigCyc M 𝔫 D hdiv).comp σQ.toAlgHom
  let f₂ : OrbitEcyc M 𝔫 →ₐ[ℚ] CyclotomicField D ℚ :=
    { (σ.toRingHom.comp (orbitEcycToBigCyc M 𝔫 D hdiv).toRingHom) with
      commutes' := fun q ↦ by
        change σ (orbitEcycToBigCyc M 𝔫 D hdiv (algebraMap ℚ (OrbitEcyc M 𝔫) q)) = _
        rw [AlgHom.commutes]; exact map_ratCast σ.toRingHom q }
  have hprimM := isPrimitiveRoot_orbitZetaBig M 𝔫
  have hζ_eq : f₁ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) = f₂ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) := by
    have hσQ_ζ : σQ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) = (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c_σ := by
      rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (OrbitEcyc M 𝔫)
        (Polynomial.cyclotomic.irreducible_rat hpos) σQ hprimM.pow_eq_one, MulEquiv.apply_symm_apply]
      change (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ (c_σ : ZMod (orbitMBig M 𝔫)).val = _
      rw [ZMod.val_natCast]
      conv_rhs => rw [← Nat.div_add_mod c_σ (orbitMBig M 𝔫), pow_add, pow_mul, hprimM.pow_eq_one, one_pow, one_mul]
    change orbitEcycToBigCyc M 𝔫 D hdiv (σQ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫)) =
      σ (orbitEcycToBigCyc M 𝔫 D hdiv (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫))
    rw [hσQ_ζ, map_pow, orbitEcycToBigCyc_orbitZetaBig M 𝔫 D hdiv, map_pow, hc_pow,
      ← pow_mul, ← pow_mul, mul_comm]
  have hcomm (x : OrbitEcyc M 𝔫) :
      orbitEcycToBigCyc M 𝔫 D hdiv (σQ x) = σ (orbitEcycToBigCyc M 𝔫 D hdiv x) :=
    AlgHom.congr_fun ((hprimM.powerBasis ℚ).algHom_ext (by
      change f₁ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) = f₂ (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫); exact hζ_eq)) x
  refine ⟨{ σQ.toRingEquiv with commutes' := fun a ↦ (orbitEcycToBigCyc M 𝔫 D hdiv).injective ?_ }, hcomm⟩
  change orbitEcycToBigCyc M 𝔫 D hdiv (σQ (kGlobToOrbitEcyc M 𝔫 a)) =
    orbitEcycToBigCyc M 𝔫 D hdiv (kGlobToOrbitEcyc M 𝔫 a)
  rw [hcomm]; exact σ.commutes a

/-- Restriction `Gal(CyclotomicField D ℚ / M.KGlob) →* Gal(OrbitEcyc M 𝔫 / M.KGlob)`. -/
def restrictBigCycGal (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
    (CyclotomicField D ℚ ≃ₐ[M.KGlob] CyclotomicField D ℚ) →*
      (OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  { toFun := fun σ ↦ (exists_restrictBigCycGal M 𝔫 D hdiv σ).choose
    map_one' := AlgEquiv.ext fun x ↦ (orbitEcycToBigCyc M 𝔫 D hdiv).injective (by
      change orbitEcycToBigCyc M 𝔫 D hdiv ((exists_restrictBigCycGal M 𝔫 D hdiv 1).choose x) =
        orbitEcycToBigCyc M 𝔫 D hdiv x
      rw [(exists_restrictBigCycGal M 𝔫 D hdiv 1).choose_spec]; rfl)
    map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun x ↦ (orbitEcycToBigCyc M 𝔫 D hdiv).injective (by
      change orbitEcycToBigCyc M 𝔫 D hdiv ((exists_restrictBigCycGal M 𝔫 D hdiv (σ₁ * σ₂)).choose x) =
        orbitEcycToBigCyc M 𝔫 D hdiv ((exists_restrictBigCycGal M 𝔫 D hdiv σ₁).choose
          ((exists_restrictBigCycGal M 𝔫 D hdiv σ₂).choose x))
      rw [(exists_restrictBigCycGal M 𝔫 D hdiv (σ₁ * σ₂)).choose_spec,
        (exists_restrictBigCycGal M 𝔫 D hdiv σ₁).choose_spec,
        (exists_restrictBigCycGal M 𝔫 D hdiv σ₂).choose_spec]; rfl) }

lemma restrictBigCycGal_commutes (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D)
    (σ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
      CyclotomicField D ℚ ≃ₐ[M.KGlob] CyclotomicField D ℚ)
    (x : OrbitEcyc M 𝔫) :
    orbitEcycToBigCyc M 𝔫 D hdiv (restrictBigCycGal M 𝔫 D hdiv σ x) =
      σ (orbitEcycToBigCyc M 𝔫 D hdiv x) :=
  (exists_restrictBigCycGal M 𝔫 D hdiv σ).choose_spec x

/-- Every `σ ∈ Gal(CyclotomicField D ℚ / M.KGlob)` lifts to `σ_ℂ : ℂ ≃+* ℂ` with cyclotomic
exponents `(c_σ, d_σ, q₀)` compatible with `orbitCycChar (restrictBigCycGal σ)` and
`orbitDGlob M ∣ c_σ - 1, d_σ - 1`. -/
theorem exists_bigCycGal_params (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D)
    (σ : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
      CyclotomicField D ℚ ≃ₐ[M.KGlob] CyclotomicField D ℚ) :
    ∃ (σ_ℂ : ℂ ≃+* ℂ) (c_σ d_σ q₀ : ℕ),
      σ_ℂ.toRingHom.comp (bigCycToComplex M 𝔫 D hdiv) =
        (bigCycToComplex M 𝔫 D hdiv).comp σ.toRingHom ∧
      1 ≤ c_σ ∧ 1 ≤ d_σ ∧ Nat.Coprime c_σ D ∧ c_σ * d_σ = 1 + q₀ * D ∧
      σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ ∧
      orbitDGlob M ∣ (c_σ - 1) ∧ orbitDGlob M ∣ (d_σ - 1) ∧
      (c_σ : ZMod (pPartNorm p 𝔫)) =
        (orbitCycChar M 𝔫 (restrictBigCycGal M 𝔫 D hdiv σ) : ZMod (pPartNorm p 𝔫)) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob (CyclotomicField D ℚ) := (kGlobToBigCyc M 𝔫 D hdiv).toAlgebra
  obtain ⟨σ_ℂ, hσ_ℂ⟩ : ∃ σ_ℂ : ℂ ≃+* ℂ,
      σ_ℂ.toRingHom.comp (bigCycToComplex M 𝔫 D hdiv) =
        (bigCycToComplex M 𝔫 D hdiv).comp σ.toRingHom := by
    let : Algebra (CyclotomicField D ℚ) ℂ := (bigCycToComplex M 𝔫 D hdiv).toAlgebra
    exact exists_ringEquiv_complex_of_ringEquiv (K := CyclotomicField D ℚ) σ.toRingEquiv
  obtain ⟨c_σ, hc1, hcop, hc_pow⟩ := exists_bigCyc_exp M 𝔫 D hdiv σ
  have hDpos : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  let uD : (ZMod D)ˣ := ZMod.unitOfCoprime c_σ hcop
  let d_σ : ℕ := ((uD⁻¹ : (ZMod D)ˣ) : ZMod D).val + D
  have hd1 : 1 ≤ d_σ := Nat.le_add_left_of_le hDpos
  have hmod1 : (c_σ * d_σ : ZMod D) = 1 := by
    change (c_σ : ZMod D) * ((((uD⁻¹ : (ZMod D)ˣ) : ZMod D).val + D : ℕ) : ZMod D) = 1
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    exact congrArg Units.val (mul_inv_cancel uD)
  have hcd_ge : 1 ≤ c_σ * d_σ := Nat.mul_pos hc1 hd1
  have hD_dvd : D ∣ c_σ * d_σ - 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub hcd_ge, Nat.cast_one, Nat.cast_mul, hmod1, sub_self])
  obtain ⟨q₀, hq₀⟩ := hD_dvd
  have hcd : c_σ * d_σ = 1 + q₀ * D := by
    rw [Nat.mul_comm q₀ D, ← hq₀, Nat.add_sub_cancel' hcd_ge]
  have hζ_σ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ := by
    rw [← bigCycToComplex_bigCycZeta M 𝔫 D hdiv]
    have h1 := RingHom.congr_fun hσ_ℂ (bigCycZeta M 𝔫 D hdiv : CyclotomicField D ℚ)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      AlgEquiv.coe_toRingEquiv] at h1
    change σ_ℂ (bigCycToComplex M 𝔫 D hdiv _) = bigCycToComplex M 𝔫 D hdiv (σ _) at h1
    rw [h1, hc_pow, map_pow]
  set σ_E := restrictBigCycGal M 𝔫 D hdiv σ
  obtain ⟨c_E, -, hD_cE, hc_E⟩ := exists_orbitCycExp M 𝔫 σ_E
  have hpow_eq : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c_σ =
      (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c_E := by
    apply (orbitEcycToBigCyc M 𝔫 D hdiv).injective
    change orbitEcycToBigCyc M 𝔫 D hdiv ((orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c_σ) =
      orbitEcycToBigCyc M 𝔫 D hdiv ((orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c_E)
    rw [← hc_E, restrictBigCycGal_commutes, map_pow,
      orbitEcycToBigCyc_orbitZetaBig M 𝔫 D hdiv, map_pow, hc_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hprimM := isPrimitiveRoot_orbitZetaBig M 𝔫
  have hz0 : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ≠ 0 := hprimM.ne_zero (orbitMBig_ne_zero M 𝔫)
  have hdiff_dvd : (orbitMBig M 𝔫 : ℤ) ∣ (c_σ : ℤ) - (c_E : ℤ) :=
    (hprimM.zpow_eq_one_iff_dvd _).mp (by
      rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, hpow_eq, div_self (pow_ne_zero _ hz0)])
  have hD_cσ : orbitDGlob M ∣ (c_σ - 1) := by
    have h1 : (orbitDGlob M : ℤ) ∣ (c_σ : ℤ) - 1 := by
      have hsub : (c_σ : ℤ) - 1 = ((c_σ : ℤ) - (c_E : ℤ)) + ((c_E : ℤ) - 1) := by ring
      rw [hsub]
      exact dvd_add ((Int.ofNat_dvd.mpr (dvd_mul_right _ _)).trans hdiff_dvd) hD_cE
    exact Int.ofNat_dvd.mp (by rw [Int.ofNat_sub hc1, Int.ofNat_one]; exact h1)
  have hD_dσ : orbitDGlob M ∣ (d_σ - 1) := by
    have hD_D : orbitDGlob M ∣ D := (dvd_mul_right _ _).trans hdiv
    have h1 : (orbitDGlob M : ℤ) ∣ (c_σ : ℤ) * ((d_σ : ℤ) - 1) := by
      have heq : (c_σ : ℤ) * ((d_σ : ℤ) - 1) = (q₀ : ℤ) * (D : ℤ) - ((c_σ : ℤ) - 1) := by
        have hcdZ : (c_σ : ℤ) * (d_σ : ℤ) = 1 + (q₀ : ℤ) * (D : ℤ) := by exact_mod_cast hcd
        linear_combination hcdZ
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hD_D) _)
        (by rw [← Int.ofNat_one, ← Int.ofNat_sub hc1]; exact Int.ofNat_dvd.mpr hD_cσ)
    have hcop_D : IsCoprime (orbitDGlob M : ℤ) (c_σ : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (hcop.coprime_dvd_right hD_D).symm
    exact Int.ofNat_dvd.mp (by rw [Int.ofNat_sub hd1, Int.ofNat_one]; exact hcop_D.dvd_of_dvd_mul_left h1)
  have hchar : (c_σ : ZMod (pPartNorm p 𝔫)) = (orbitCycChar M 𝔫 σ_E : ZMod (pPartNorm p 𝔫)) := by
    dsimp only [orbitCycChar, MonoidHom.coe_mk, OneHom.coe_mk, ZMod.coe_unitOfCoprime]
    set c_ch := (exists_orbitCycExp M 𝔫 σ_E).choose
    have hch_eq : (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c_σ = (orbitZetaBig M 𝔫 : OrbitEcyc M 𝔫) ^ c_ch :=
      hpow_eq.trans (hc_E.symm.trans (exists_orbitCycExp M 𝔫 σ_E).choose_spec.2.2)
    have hdvdP : (pPartNorm p 𝔫 : ℤ) ∣ (c_σ : ℤ) - (c_ch : ℤ) :=
      (Int.ofNat_dvd.mpr (dvd_mul_left _ _)).trans ((hprimM.zpow_eq_one_iff_dvd _).mp (by
        rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, hch_eq, div_self (pow_ne_zero _ hz0)]))
    have hz := (ZMod.intCast_eq_intCast_iff_dvd_sub c_ch c_σ (pPartNorm p 𝔫)).mpr hdvdP
    simpa using hz.symm
  exact ⟨σ_ℂ, c_σ, d_σ, q₀, hσ_ℂ, hc1, hd1, hcop, hcd, hζ_σ, hD_cσ, hD_dσ, hchar⟩

end BigCycTower

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
