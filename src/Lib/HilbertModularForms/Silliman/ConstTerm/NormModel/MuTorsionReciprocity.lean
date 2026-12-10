module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionQSeriesConv
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Reciprocity for `muTorsThetaQSeries` (`MuTorsionReciprocity`)

Embeds `M.KGlob →+* E_cyc := CyclotomicField (M.M_glob * torsNorm 𝔫) ℚ` compatibly with
`M.ιO : M.OGlob →+* ℂ` via `eCycToComplex : E_cyc →+* ℂ` and `zetaBigEcyc : E_cycˣ` mapping to
`exp(2π i / M_big)`, and proves the exact `Gal(E_cyc / M.KGlob)` reciprocity law:
every `σ : E_cyc ≃ₐ[M.KGlob] E_cyc` sends `zetaBigEcyc ↦ zetaBigEcyc ^ c_σ` with
`D_glob ∣ (c_σ : ℤ) - 1` (`D_glob := M.M_glob * primeToPNorm p 𝔫`) and transforms
`muTorsThetaQSeries t s ↦ muTorsThetaQSeries (c_σ • t) s`.
-/

@[expose] public section

noncomputable section

open Complex NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section CyclotomicReciprocity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Base cyclotomic modulus `D_glob := M.M_glob * primeToPNorm p 𝔫` of `M.OGlob`. -/
abbrev D_glob (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) : ℕ :=
  M.M_glob * primeToPNorm p 𝔫

/-- Full cyclotomic modulus `M_big := M.M_glob * torsNorm 𝔫 = D_glob * pPartNorm p 𝔫`. -/
abbrev M_big (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) : ℕ :=
  M.M_glob * torsNorm 𝔫

theorem M_big_ne_zero
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    M_big M ≠ 0 :=
  mul_ne_zero (NeZero.ne M.M_glob) (torsNorm_ne_zero 𝔫)

instance instNeZero_M_big
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    NeZero (M_big M) :=
  ⟨M_big_ne_zero M⟩

theorem M_big_eq_D_glob_mul_pPartNorm
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    M_big M = D_glob M * pPartNorm p 𝔫 := by
  dsimp only [M_big, D_glob]
  rw [← pPartNorm_mul_primeToPNorm p 𝔫]; ring

theorem card_rmLevelIndex_dvd_D_glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    Nat.card (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) ∣ D_glob M :=
  (M.hM_dvd_base c).trans (dvd_mul_right _ _)

theorem odd_card_rmLevelIndex_base
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    Odd (Nat.card (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))) := by
  have hN0 : M.r c * M.r c * 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (M.hr c).pos.ne' (M.hr c).pos.ne') one_ne_zero
  rw [card_rmLevelIndex (P.t c) (M.he c) hN0]
  exact (((((M.hr c).mul (M.hr c)).mul odd_one).pow).mul
    (odd_polDegree_of_isOddPolChoice (M.he c))).pow

theorem r_dvd_D_glob
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) : M.r c ∣ D_glob M := by
  have hN0 : M.r c * M.r c * 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (M.hr c).pos.ne' (M.hr c).pos.ne') one_ne_zero
  have hrN : M.r c ∣ M.r c * M.r c * 1 := ⟨M.r c * 1, by ring⟩
  have hN_pow : M.r c * M.r c * 1 ∣ (M.r c * M.r c * 1) ^ Module.finrank ℚ F :=
    dvd_pow_self _ Module.finrank_pos.ne'
  have hpow2 : (M.r c * M.r c * 1) ^ Module.finrank ℚ F ∣
      ((M.r c * M.r c * 1) ^ Module.finrank ℚ F * polDegree (P.t c) (M.e c)) ^ 2 :=
    (dvd_mul_right _ _).trans (dvd_pow_self _ two_ne_zero)
  rw [← card_rmLevelIndex (P.t c) (M.he c) hN0] at hpow2
  exact (hrN.trans (hN_pow.trans hpow2)).trans (card_rmLevelIndex_dvd_D_glob M c)

/-- Full cyclotomic field `E_cyc := CyclotomicField (M_big M) ℚ`. -/
abbrev E_cyc (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    Type :=
  CyclotomicField (M_big M) ℚ

/-- Canonical field embedding `M.KGlob →+* CyclotomicField (D_glob M) ℚ`. -/
def kGlobToCycD
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    M.KGlob →+* CyclotomicField (D_glob M) ℚ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  IsFractionRing.lift (A := M.OGlob)
    (g := awayLift (m := D_glob M) (D_glob M) (NeZero.ne (D_glob M)))
    (awayLift_injective (D_glob M) (NeZero.ne (D_glob M)))

theorem splits_X_pow_sub_one_E_cyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    Polynomial.Splits
      ((Polynomial.X ^ D_glob M - 1 : Polynomial ℚ).map (algebraMap ℚ (E_cyc M))) := by
  have : IsCyclotomicExtension {M_big M} ℚ (E_cyc M) :=
    CyclotomicField.isCyclotomicExtension (M_big M) ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (E_cyc M)
    (Set.mem_singleton (M_big M)) (M_big_ne_zero M)
  have hζ' : IsPrimitiveRoot ζ (pPartNorm p 𝔫 * D_glob M) := by
    rw [← mul_comm (D_glob M), ← M_big_eq_D_glob_mul_pPartNorm]; exact hζ
  have hζD : IsPrimitiveRoot (ζ ^ pPartNorm p 𝔫) (D_glob M) :=
    hζ'.pow (mul_pos (Nat.pos_of_ne_zero (pPartNorm_ne_zero p 𝔫)) (Nat.pos_of_ne_zero (NeZero.ne _))) rfl
  rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X]
  exact Polynomial.X_pow_sub_one_splits hζD

/-- Chosen `ℚ`-algebra embedding `CyclotomicField (D_glob M) ℚ →ₐ[ℚ] E_cyc M`. -/
def cycDToEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    CyclotomicField (D_glob M) ℚ →ₐ[ℚ] E_cyc M :=
  letI : IsCyclotomicExtension {D_glob M} ℚ (CyclotomicField (D_glob M) ℚ) :=
    CyclotomicField.isCyclotomicExtension (D_glob M) ℚ
  letI : Polynomial.IsSplittingField ℚ (CyclotomicField (D_glob M) ℚ)
      (Polynomial.X ^ D_glob M - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one (D_glob M) ℚ _
  Polynomial.IsSplittingField.lift (CyclotomicField (D_glob M) ℚ)
    (Polynomial.X ^ D_glob M - 1) (splits_X_pow_sub_one_E_cyc M)

/-- Field embedding `M.KGlob →+* E_cyc M`. -/
def kGlobToEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    M.KGlob →+* E_cyc M :=
  (cycDToEcyc M).toRingHom.comp (kGlobToCycD M)

theorem kGlobToEcyc_injective
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    Function.Injective (kGlobToEcyc M) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  (cycDToEcyc M).toRingHom.injective.comp (kGlobToCycD M).injective

/-- Complex embedding `M.KGlob →+* ℂ` extending `M.ιO`. -/
def kGlobToComplex
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    M.KGlob →+* ℂ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  IsFractionRing.lift (A := M.OGlob) (g := M.ιO) M.hιO

/-- `CyclotomicField (D_glob M) ℚ`-compatible complex embedding `E_cyc M →+* ℂ`
(extending `M.ιO : M.OGlob →+* ℂ`). -/
def eCycToComplex
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    E_cyc M →+* ℂ :=
  letI : Algebra (CyclotomicField (D_glob M) ℚ) ℂ :=
    (cyclotomicComplexAlgHom (D_glob M)).toRingHom.toAlgebra
  letI : Algebra (CyclotomicField (D_glob M) ℚ) (E_cyc M) := (cycDToEcyc M).toRingHom.toAlgebra
  letI : IsScalarTower ℚ (CyclotomicField (D_glob M) ℚ) (E_cyc M) :=
    IsScalarTower.of_algebraMap_eq' ((cycDToEcyc M).comp_algebraMap.symm)
  letI : IsCyclotomicExtension {M_big M} ℚ (E_cyc M) :=
    CyclotomicField.isCyclotomicExtension (M_big M) ℚ
  letI : FiniteDimensional ℚ (E_cyc M) :=
    IsCyclotomicExtension.finiteDimensional {M_big M} ℚ (E_cyc M)
  letI : Algebra.IsAlgebraic (CyclotomicField (D_glob M) ℚ) (E_cyc M) :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top _⟩
  (IsAlgClosed.lift : E_cyc M →ₐ[CyclotomicField (D_glob M) ℚ] ℂ).toRingHom

theorem eCycToComplex_comp_kGlobToEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    (eCycToComplex M).comp (kGlobToEcyc M) = kGlobToComplex M := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  refine IsFractionRing.ringHom_ext (A := M.OGlob) fun o ↦ ?_
  change eCycToComplex M (cycDToEcyc M (kGlobToCycD M (algebraMap M.OGlob M.KGlob o))) =
    kGlobToComplex M (algebraMap M.OGlob M.KGlob o)
  dsimp only [kGlobToCycD, kGlobToComplex]
  rw [IsFractionRing.lift_algebraMap (A := M.OGlob),
    IsFractionRing.lift_algebraMap (A := M.OGlob), M.hιO_eq, cycAwayComplexHom,
    RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  let : Algebra (CyclotomicField (D_glob M) ℚ) ℂ :=
    (cyclotomicComplexAlgHom (D_glob M)).toRingHom.toAlgebra
  let : Algebra (CyclotomicField (D_glob M) ℚ) (E_cyc M) := (cycDToEcyc M).toRingHom.toAlgebra
  let : IsScalarTower ℚ (CyclotomicField (D_glob M) ℚ) (E_cyc M) :=
    IsScalarTower.of_algebraMap_eq' ((cycDToEcyc M).comp_algebraMap.symm)
  let : IsCyclotomicExtension {M_big M} ℚ (E_cyc M) :=
    CyclotomicField.isCyclotomicExtension (M_big M) ℚ
  let : FiniteDimensional ℚ (E_cyc M) :=
    IsCyclotomicExtension.finiteDimensional {M_big M} ℚ (E_cyc M)
  let : Algebra.IsAlgebraic (CyclotomicField (D_glob M) ℚ) (E_cyc M) :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top _⟩
  exact AlgHom.commutes (IsAlgClosed.lift : E_cyc M →ₐ[CyclotomicField (D_glob M) ℚ] ℂ) _

lemma isPrimitiveRoot_zetaBigComplex (N : ℕ) (hN : N ≠ 0) :
    IsPrimitiveRoot (zetaBigComplex N : ℂ) N := by
  simpa [zetaBigComplex] using Complex.isPrimitiveRoot_exp N hN

/-- Unit `zetaBigEcyc M : (E_cyc M)ˣ` mapping to `zetaBigComplex (M_big M)` under
`eCycToComplex M`. -/
def zetaBigEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    (E_cyc M)ˣ :=
  letI : IsCyclotomicExtension {M_big M} ℚ (E_cyc M) :=
    CyclotomicField.isCyclotomicExtension (M_big M) ℚ
  let ex := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (E_cyc M)
    (Set.mem_singleton (M_big M)) (M_big_ne_zero M)
  let ζ := ex.choose
  let hζ : IsPrimitiveRoot ζ (M_big M) := ex.choose_spec
  let hζC : IsPrimitiveRoot (eCycToComplex M ζ) (M_big M) :=
    hζ.map_of_injective (eCycToComplex M).injective
  let hpow : (zetaBigComplex (M_big M) : ℂ) ^ M_big M = 1 :=
    (isPrimitiveRoot_zetaBigComplex (M_big M) (M_big_ne_zero M)).pow_eq_one
  let a := (hζC.eq_pow_of_pow_eq_one hpow).choose
  Units.mk0 (ζ ^ a) (pow_ne_zero a (hζ.ne_zero (M_big_ne_zero M)))

theorem eCycToComplex_zetaBigEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    eCycToComplex M (zetaBigEcyc M : E_cyc M) = zetaBigComplex (M_big M) := by
  let : IsCyclotomicExtension {M_big M} ℚ (E_cyc M) :=
    CyclotomicField.isCyclotomicExtension (M_big M) ℚ
  dsimp only [zetaBigEcyc, Units.val_mk0]
  rw [map_pow]
  exact ((IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (E_cyc M)
    (Set.mem_singleton (M_big M)) (M_big_ne_zero M)).choose_spec.map_of_injective
      (eCycToComplex M).injective).eq_pow_of_pow_eq_one
        (isPrimitiveRoot_zetaBigComplex (M_big M) (M_big_ne_zero M)).pow_eq_one |>.choose_spec.2

theorem isPrimitiveRoot_zetaBigEcyc
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)) :
    IsPrimitiveRoot (zetaBigEcyc M : E_cyc M) (M_big M) := by
  have h1 : IsPrimitiveRoot (eCycToComplex M (zetaBigEcyc M : E_cyc M)) (M_big M) := by
    rw [eCycToComplex_zetaBigEcyc]; exact isPrimitiveRoot_zetaBigComplex (M_big M) (M_big_ne_zero M)
  exact h1.of_map_of_injective (eCycToComplex M).injective

omit [IsTotallyReal F] in
private lemma trace_num_smul_torsNorm (P : PolarizationData F) (c : NarrowClassGroup F)
    (𝔫 : (Ideal (𝓞 F))⁰) {a u₁ : F} (c_σ : ℕ)
    (ha : a ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F))
    (hu₁ : (torsNorm 𝔫 : F) * u₁ ∈ muTorsDualIdeal P c) :
    (Algebra.trace ℚ F (a * ((torsNorm 𝔫 : F) * ((c_σ : F) * u₁)))).num =
      (c_σ : ℤ) * (Algebra.trace ℚ F (a * ((torsNorm 𝔫 : F) * u₁))).num := by
  have hmem : (torsNorm 𝔫 : F) * ((c_σ : F) * u₁) ∈ muTorsDualIdeal P c := by
    rw [show (torsNorm 𝔫 : F) * ((c_σ : F) * u₁) = (c_σ : ℤ) • ((torsNorm 𝔫 : F) * u₁) by
      rw [zsmul_eq_mul, Int.cast_natCast]; ring]
    exact (muTorsDualIdeal P c).smul_mem c_σ hu₁
  have hq : ((Algebra.trace ℚ F (a * ((torsNorm 𝔫 : F) * ((c_σ : F) * u₁)))).num : ℚ) =
      ((c_σ : ℤ) * (Algebra.trace ℚ F (a * ((torsNorm 𝔫 : F) * u₁))).num : ℤ) := by
    rw [trace_mem_int_num P c ha hmem, Int.cast_mul, Int.cast_natCast,
      trace_mem_int_num P c ha hu₁,
      show a * ((torsNorm 𝔫 : F) * ((c_σ : F) * u₁)) =
        (c_σ : ℚ) • (a * ((torsNorm 𝔫 : F) * u₁)) by rw [Algebra.smul_def, map_natCast]; ring,
      LinearMap.map_smul, smul_eq_mul]
  exact_mod_cast hq

/-- Exact `Gal(E_cyc / M.KGlob)` reciprocity: any `M.KGlob`-automorphism `σ` of `E_cyc M`
sends `zetaBigEcyc M ↦ (zetaBigEcyc M) ^ c_σ` with `(D_glob M : ℤ) ∣ (c_σ : ℤ) - 1`, and
permutes `muTorsThetaQSeries t s ↦ muTorsThetaQSeries (c_σ • t) s`. -/
theorem sigma_muTorsThetaQSeries
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F)
    (σ : letI : Algebra M.KGlob (E_cyc M) := (kGlobToEcyc M).toAlgebra
      E_cyc M ≃ₐ[M.KGlob] E_cyc M) :
    letI : Algebra M.KGlob (E_cyc M) := (kGlobToEcyc M).toAlgebra
    ∃ c_σ : ℕ, (D_glob M : ℤ) ∣ (c_σ : ℤ) - 1 ∧
      Units.map σ.toRingHom.toMonoidHom (zetaBigEcyc M) = zetaBigEcyc M ^ c_σ ∧
      ∀ (t : MuTorsIdx P 𝔫 c)
        (s : RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)),
        TateCuspData.mapFormalQSeries σ.toRingHom
            (muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M) t s (zetaBigEcyc M)) =
          muTorsThetaQSeries P c 𝔫 (M.he c) (M.hr c) (M.i c) (M_big M)
            (c_σ • t) s (zetaBigEcyc M) := by
  let : Algebra M.KGlob (E_cyc M) := (kGlobToEcyc M).toAlgebra
  have hprim := isPrimitiveRoot_zetaBigEcyc M
  have hσ_pow : (σ (zetaBigEcyc M : E_cyc M)) ^ M_big M = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨c_σ, -, hc_σ⟩ := hprim.eq_pow_of_pow_eq_one hσ_pow
  have hζD_fix : σ ((zetaBigEcyc M : E_cyc M) ^ pPartNorm p 𝔫) =
      (zetaBigEcyc M : E_cyc M) ^ pPartNorm p 𝔫 := by
    have hpowD : ((zetaBigEcyc M : E_cyc M) ^ pPartNorm p 𝔫) ^ D_glob M = 1 := by
      rw [← pow_mul, mul_comm, ← M_big_eq_D_glob_mul_pPartNorm, hprim.pow_eq_one]
    let K := CyclotomicField (D_glob M) ℚ
    have : IsCyclotomicExtension {D_glob M} ℚ K :=
      CyclotomicField.isCyclotomicExtension (D_glob M) ℚ
    obtain ⟨ζD, hζD⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ
      K (Set.mem_singleton (D_glob M)) (NeZero.ne (D_glob M))
    have hζD_E : IsPrimitiveRoot (cycDToEcyc M ζD) (D_glob M) :=
      hζD.map_of_injective (cycDToEcyc M).toRingHom.injective
    obtain ⟨k, -, hk⟩ := hζD_E.eq_pow_of_pow_eq_one hpowD
    have hζD_int : IsIntegral ℤ ζD :=
      ⟨Polynomial.X ^ D_glob M - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne _),
        by simp [hζD.pow_eq_one]⟩
    let ζDO : 𝓞 K := ⟨ζD, hζD_int⟩
    have hcoe : ((ζDO ^ k : 𝓞 K) : K) = ζD ^ k :=
      map_pow (algebraMap (𝓞 K) K) ζDO k
    have hk_glob : (zetaBigEcyc M : E_cyc M) ^ pPartNorm p 𝔫 =
        kGlobToEcyc M (algebraMap M.OGlob M.KGlob
          (algebraMap (𝓞 K) M.OGlob (ζDO ^ k))) := by
      let : IsDomain M.OGlob := M.isDomain_OGlob
      rw [kGlobToEcyc, RingHom.comp_apply, kGlobToCycD,
        IsFractionRing.lift_algebraMap (A := M.OGlob),
        show (algebraMap (𝓞 K) M.OGlob (ζDO ^ k)) =
          algebraMap (𝓞 (CyclotomicField (D_glob M) ℚ)) (CycAway (D_glob M) (D_glob M)) _
          from rfl,
        awayLift_algebraMap (m := D_glob M) (D_glob M) (NeZero.ne _), hcoe,
        AlgHom.toRingHom_eq_coe, map_pow, AlgHom.coe_toRingHom, ← hk]
    rw [hk_glob]; exact σ.commutes _
  have hcongr : (D_glob M : ℤ) ∣ (c_σ : ℤ) - 1 := by
    have hzpow : (zetaBigEcyc M : E_cyc M) ^ (((c_σ : ℤ) - 1) * (pPartNorm p 𝔫 : ℤ)) = 1 := by
      rw [mul_comm, zpow_mul, zpow_natCast,
        zpow_sub_one₀ (pow_ne_zero _ (hprim.ne_zero (M_big_ne_zero M))),
        zpow_natCast, ← pow_mul, mul_comm (pPartNorm p 𝔫) c_σ,
        pow_mul, hc_σ, ← map_pow, hζD_fix,
        mul_inv_cancel₀ (pow_ne_zero _ (hprim.ne_zero (M_big_ne_zero M)))]
    have hdvd_int := (hprim.zpow_eq_one_iff_dvd _).mp hzpow
    rw [M_big_eq_D_glob_mul_pPartNorm, Nat.cast_mul] at hdvd_int
    exact Int.dvd_of_mul_dvd_mul_right (Nat.cast_ne_zero.mpr (pPartNorm_ne_zero p 𝔫)) hdvd_int
  have hunit : Units.map σ.toRingHom.toMonoidHom (zetaBigEcyc M) = zetaBigEcyc M ^ c_σ :=
    Units.ext (hc_σ.symm)
  refine ⟨c_σ, hcongr, hunit, fun t s ↦ ?_⟩
  rw [muTorsThetaQSeries_map, hunit]
  ext ν
  change ∑ x ∈ _, (((zetaBigEcyc M ^ c_σ) ^ muTorsPhaseInt P c 𝔫 (M.e c) (M.r c) (M_big M)
        (muTorsRep t) s x : (E_cyc M)ˣ) : E_cyc M) =
    ∑ x ∈ _, ((zetaBigEcyc M ^ muTorsPhaseInt P c 𝔫 (M.e c) (M.r c) (M_big M)
        (muTorsRep (c_σ • t)) s x : (E_cyc M)ˣ) : E_cyc M)
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpowM : zetaBigEcyc M ^ M_big M = 1 := Units.ext (by push_cast; exact hprim.pow_eq_one)
  have hrep := zpow_phaseInt_eq_of_sub_mem P c 𝔫 (M.he c) (M.r c) (M_big M) (M.hr c).pos.ne'
    (dvd_mul_left (torsNorm 𝔫) M.M_glob)
    (by
      rw [show (torsNorm 𝔫 : F) * ((c_σ : F) * muTorsRep t) =
        (c_σ : ℤ) • ((torsNorm 𝔫 : F) * muTorsRep t) by rw [zsmul_eq_mul, Int.cast_natCast]; ring]
      exact (muTorsDualIdeal P c).smul_mem c_σ (muTorsRep_torsNorm_mem P 𝔫 c t))
    (by
      have hact := muTorsRep_smul_sub_mem (c_σ : 𝓞 F) t
      rw [muTorsAct_natCast] at hact
      simpa only [map_natCast, neg_sub] using (muTorsDualIdeal P c).neg_mem hact)
    s x (zetaBigEcyc M) hpowM
  rw [← hrep]; congr 1; rw [← zpow_natCast, ← zpow_mul]
  obtain ⟨q, hq⟩ := hcongr
  obtain ⟨qMT, hqMT⟩ := card_rmLevelIndex_dvd_D_glob M c
  obtain ⟨qr, hqr⟩ := r_dvd_D_glob M c
  set M_T := Nat.card (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1))
  have hdivMT : ((M_big M / M_T : ℕ) : ℤ) = ((qMT * pPartNorm p 𝔫 : ℕ) : ℤ) := by
    have h1 : M_big M = M_T * (qMT * pPartNorm p 𝔫) := by
      rw [M_big_eq_D_glob_mul_pPartNorm, hqMT, mul_assoc]
    rw [h1, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (odd_card_rmLevelIndex_base M c).pos.ne')]
  have hdivr : ((M_big M / M.r c : ℕ) : ℤ) = ((qr * pPartNorm p 𝔫 : ℕ) : ℤ) := by
    have h1 : M_big M = M.r c * (qr * pPartNorm p 𝔫) := by
      rw [M_big_eq_D_glob_mul_pPartNorm, hqr, mul_assoc]
    rw [h1, Nat.mul_div_cancel_left _ (M.hr c).pos]
  set k_diff : ℤ :=
    -(q * qMT * (M_T / 2 : ℕ) *
        (Algebra.trace ℚ F (((M_T : F) * rmLevelU0 (P.t c) (M.e c) (M.r c * M.r c * 1) s) *
          (((M.r c * M.r c * 1 : ℕ) : F) * M.e c *
            rmLevelU1 (P.t c) (M.e c) (M.r c * M.r c * 1) s))).num) +
      q * qr * (Algebra.trace ℚ F ((x : F) *
        (((M.r c * M.r c * 1 : ℕ) : F) * M.e c *
          rmLevelU1 (P.t c) (M.e c) (M.r c * M.r c * 1) s))).num
  have hN0 : M.r c * M.r c * 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (M.hr c).pos.ne' (M.hr c).pos.ne') one_ne_zero
  have hv0 := mul_rmLevelU0_mem_P (P.t c) (ne_zero_of_isTotallyPositive (M.he c).2.1) hN0 s
  have hxe : (x : F) * M.e c ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (x : F) * M.e c = x • M.e c by rw [Algebra.smul_def]]
    exact Submodule.smul_mem _ x (M.he c).1
  have htr2 := trace_num_smul_torsNorm P c 𝔫 c_σ hv0 (muTorsRep_torsNorm_mem P 𝔫 c t)
  have htr3 := trace_num_smul_torsNorm P c 𝔫 c_σ hxe (muTorsRep_torsNorm_mem P 𝔫 c t)
  have hexp : (c_σ : ℤ) * muTorsPhaseInt P c 𝔫 (M.e c) (M.r c) (M_big M) (muTorsRep t) s x =
      muTorsPhaseInt P c 𝔫 (M.e c) (M.r c) (M_big M) ((c_σ : F) * muTorsRep t) s x +
        (M_big M : ℤ) * k_diff := by
    dsimp only [muTorsPhaseInt, k_diff]
    rw [htr2, htr3, Nat.cast_mul (M_big M / _) (_ / 2), hdivMT, hdivr, eq_add_of_sub_eq' hq,
      M_big_eq_D_glob_mul_pPartNorm]
    push_cast; ring
  rw [hexp, zpow_add, zpow_mul, zpow_natCast, hpowM, one_zpow, mul_one]

end CyclotomicReciprocity

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
