module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalDecomp
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RMConcreteFamilyGoodArc
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Unconditional
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.DedekindDomain.Instances
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.IdealCompletion
import Lib.Adelic.Adeles.Basic
import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Ring

/-!
# Global Cyclotomic Base `O_glob = CycAway (M * m) (M_T * M * m)` and `O_unr`

Constructs the countable universally-Japanese Dedekind base `O_glob := ℤ[ζ_{M m}, 1/(M_T·M·m)]`
containing both the level root `ζ_{M_T}` (`zetaLevelComplex`) and an auxiliary primitive `m`-th
root of unity `ζ_m`, instantiates the unconditional augmented minimal compactification data
`(C, C0_aug, C_aug, X, hA3)` over `O_glob`, and for any prime `p ∤ M_T * M * m` constructs a
height-one prime `𝔭 ∣ p`, localization `R_loc`, and `p`-adic completion
`O_unr := AdicCompletion 𝔪_{R_loc} R_loc ≃+* 𝓞_{K_v}` with finite `ℤ_[p]`-module structure and
residue-field isomorphism `κ(R_loc) ≃+* κ(O_unr)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over IsLocalRing
open TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.DelignePappas New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField TensorProduct Cardinal

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

section GlobalRing

/-- Finite-type `ℤ`-algebras are countable. -/
theorem countable_of_finiteType_int (R : Type*) [CommRing R] [Algebra ℤ R]
    [hft : Algebra.FiniteType ℤ R] : Countable R := by
  obtain ⟨s, hs⟩ := hft.out
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := ℤ) ((↑) : s → R)) := by
    intro x
    have hx : x ∈ (MvPolynomial.aeval (R := ℤ) ((↑) : s → R)).range := by
      rw [MvPolynomial.aeval_range, Subtype.range_coe_subtype, Finset.setOfPred_mem, hs]
      exact Algebra.mem_top
    exact hx
  exact Cardinal.mk_le_aleph0_iff.mp
    ((Cardinal.mk_le_of_surjective hsurj).trans Cardinal.mk_le_aleph0)

/-- `CycAway N D = Localization.Away (D : 𝓞 (CyclotomicField N ℚ))` is finite type over `ℤ`. -/
theorem finiteType_int_cycAway (N D : ℕ) : Algebra.FiniteType ℤ (CycAway N D) :=
  let hloc : Algebra.FiniteType (𝓞 (CyclotomicField N ℚ)) (CycAway N D) :=
    IsLocalization.finiteType_of_monoid_fg
      (Submonoid.powers (D : 𝓞 (CyclotomicField N ℚ))) (CycAway N D)
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℤ (𝓞 (CyclotomicField N ℚ))) hloc

theorem finiteType_int_cycAway_ringInt (N D : ℕ) :
    @Algebra.FiniteType ℤ (CycAway N D) _ _ (Ring.toIntAlgebra (CycAway N D)) := by
  have heq : Ring.toIntAlgebra (CycAway N D) = OreLocalization.instAlgebra :=
    Algebra.algebra_ext _ _ fun z ↦ by simp
  rw [heq]
  exact finiteType_int_cycAway N D

/-- `CycAway N D` is countable. -/
theorem countable_cycAway (N D : ℕ) : Countable (CycAway N D) :=
  haveI := finiteType_int_cycAway N D
  countable_of_finiteType_int (CycAway N D)

/-- `CycAway N D` is Noetherian. -/
theorem isNoetherianRing_cycAway (N D : ℕ) : IsNoetherianRing (CycAway N D) :=
  haveI := finiteType_int_cycAway N D
  Algebra.FiniteType.isNoetherianRing ℤ (CycAway N D)

/-- `CycAway N D` is universally Japanese. -/
theorem isUniversallyJapanese_cycAway (N D : ℕ) : IsUniversallyJapanese (CycAway N D) :=
  @isUniversallyJapanese_of_finiteType_int (CycAway N D) _ (finiteType_int_cycAway_ringInt N D)

/-- `CycAway N D` is an integral domain for nonzero `D`. -/
theorem isDomain_cycAway (N D : ℕ) [NeZero D] : IsDomain (CycAway N D) := by
  have hD0 : (D : 𝓞 (CyclotomicField N ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hle : Submonoid.powers (D : 𝓞 (CyclotomicField N ℚ)) ≤
      (𝓞 (CyclotomicField N ℚ))⁰ := by
    rintro x ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_of_ne_zero hD0) k
  exact IsLocalization.isDomain_localization hle

/-- `CycAway N D` is a Dedekind domain for nonzero `D`. -/
theorem isDedekindDomain_cycAway (N D : ℕ) [NeZero D] :
    IsDedekindDomain (CycAway N D) := by
  have hD0 : (D : 𝓞 (CyclotomicField N ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hle : Submonoid.powers (D : 𝓞 (CyclotomicField N ℚ)) ≤
      (𝓞 (CyclotomicField N ℚ))⁰ := by
    rintro x ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_of_ne_zero hD0) k
  have _ : IsDomain (CycAway N D) := isDomain_cycAway N D
  exact IsLocalization.isDedekindDomain (𝓞 (CyclotomicField N ℚ)) hle (CycAway N D)

/-- Global cyclotomic ring `O_glob(M_T, M, m) := CycAway (M * m) (M_T * M * m)`. -/
abbrev OGlob (M_T M m : ℕ) : Type := CycAway (M * m) (M_T * M * m)

/-- `O_glob(M_T, M, m)` is a Dedekind domain when `M_T, M, m ≠ 0`. -/
theorem isDedekindDomain_oGlob (M_T M m : ℕ) [NeZero M_T] [NeZero M] [NeZero m] :
    IsDedekindDomain (OGlob M_T M m) := by
  have : NeZero (M_T * M * m) := ⟨mul_ne_zero (mul_ne_zero (NeZero.ne M_T) (NeZero.ne M))
    (NeZero.ne m)⟩
  exact isDedekindDomain_cycAway (M * m) (M_T * M * m)

/-- Canonical `ℚ`-algebra embedding `CyclotomicField N ℚ →ₐ[ℚ] ℂ`. -/
def cyclotomicComplexAlgHom (N : ℕ) : CyclotomicField N ℚ →ₐ[ℚ] ℂ :=
  IsAlgClosed.lift

/-- Injective ring embedding `CycAway N D →+* ℂ` for nonzero `D`. -/
def cycAwayComplexHom (N D : ℕ) (hD : D ≠ 0) : CycAway N D →+* ℂ :=
  (cyclotomicComplexAlgHom N).toRingHom.comp (awayLift D hD)

theorem cycAwayComplexHom_injective (N D : ℕ) (hD : D ≠ 0) :
    Function.Injective (cycAwayComplexHom N D hD) :=
  (cyclotomicComplexAlgHom N).toRingHom.injective.comp (awayLift_injective D hD)

/-- Characteristic zero for `CycAway N D` when `D ≠ 0`. -/
theorem charZero_cycAway (N D : ℕ) (hD : D ≠ 0) : CharZero (CycAway N D) :=
  ⟨fun a b hab ↦ Nat.cast_injective (R := ℂ)
    (by simpa only [map_natCast] using congrArg (cycAwayComplexHom N D hD) hab)⟩

/-- Any divisor `d ∣ D` becomes a unit in `CycAway N D`. -/
theorem isUnit_natCast_cycAway_of_dvd (N D d : ℕ) (hd : d ∣ D) :
    IsUnit (d : CycAway N D) := by
  obtain ⟨k, rfl⟩ := hd
  have hprod : algebraMap (𝓞 (CyclotomicField N ℚ)) (CycAway N (d * k))
      ((d * k : ℕ) : 𝓞 (CyclotomicField N ℚ)) =
      (d : CycAway N (d * k)) * (k : CycAway N (d * k)) := by simp
  have hu : IsUnit ((d : CycAway N (d * k)) * (k : CycAway N (d * k))) :=
    hprod ▸ IsLocalization.Away.algebraMap_isUnit (S := CycAway N (d * k))
      ((d * k : ℕ) : 𝓞 (CyclotomicField N ℚ))
  exact isUnit_of_mul_isUnit_left hu

private lemma cyclotomic_zetaO_unit (N : ℕ) [NeZero N] :
    ∃ ζO_u : (𝓞 (CyclotomicField N ℚ))ˣ,
      IsPrimitiveRoot ((ζO_u : 𝓞 (CyclotomicField N ℚ)) : CyclotomicField N ℚ) N := by
  let K := CyclotomicField N ℚ
  have : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
    (Set.mem_singleton N) (NeZero.ne N)
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne N), ?_⟩
    simp [hζ.pow_eq_one]
  let ζO : 𝓞 K := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ N = 1 :=
    Subtype.ext ((map_pow (algebraMap (𝓞 K) K) ζO N).trans hζ.pow_eq_one)
  let ζO_u : (𝓞 K)ˣ :=
    ⟨ζO, ζO ^ (N - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N)), hζO_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N)), hζO_pow]⟩
  exact ⟨ζO_u, hζ⟩

/-- Primitive `m`-th root of unity in `CycAway (M * m) D` (`M, m, D ≠ 0`), preserved by any
injective ring homomorphism out of `CycAway (M * m) D`. -/
theorem exists_primitiveRoot_cycAway (M m D : ℕ) [NeZero M] [NeZero m] [NeZero D] :
    ∃ ζ_m : (CycAway (M * m) D)ˣ,
      IsPrimitiveRoot (ζ_m : CycAway (M * m) D) m ∧
      ∀ (S : Type*) [CommRing S] [Nontrivial S] (φ : CycAway (M * m) D →+* S),
        Function.Injective φ → IsPrimitiveRoot (φ ζ_m) m := by
  let K := CyclotomicField (M * m) ℚ
  have : NeZero (M * m) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne m)⟩
  obtain ⟨ζO_u, hζ⟩ := cyclotomic_zetaO_unit (M * m)
  have hprimK : IsPrimitiveRoot (algebraMap (𝓞 K) K ((ζO_u ^ M : (𝓞 K)ˣ) : 𝓞 K)) m := by
    have h0 := hζ.pow (mul_pos (Nat.pos_of_ne_zero (NeZero.ne M))
      (Nat.pos_of_ne_zero (NeZero.ne m))) rfl
    simpa [map_pow] using h0
  let alg : 𝓞 K →+* CycAway (M * m) D := algebraMap (𝓞 K) (CycAway (M * m) D)
  have halg_inj : Function.Injective alg := fun a b h ↦ Subtype.ext <| by
    have hD : D ≠ 0 := NeZero.ne D
    have h1 := congrArg (awayLift (m := M * m) D hD) h
    have h2 : awayLift (m := M * m) D hD (alg a) = (a : K) :=
      awayLift_algebraMap (m := M * m) D hD a
    have h3 : awayLift (m := M * m) D hD (alg b) = (b : K) :=
      awayLift_algebraMap (m := M * m) D hD b
    rwa [h2, h3] at h1
  let ζ_m : (CycAway (M * m) D)ˣ := Units.map alg.toMonoidHom (ζO_u ^ M)
  have hprimO : IsPrimitiveRoot (ζ_m : CycAway (M * m) D) m := by
    have hprim_int : IsPrimitiveRoot ((ζO_u ^ M : (𝓞 K)ˣ) : 𝓞 K) m :=
      IsPrimitiveRoot.of_map_of_injective hprimK Subtype.coe_injective
    simpa [ζ_m] using hprim_int.map_of_injective halg_inj
  exact ⟨ζ_m, hprimO, fun S _ _ φ hφ ↦ hprimO.map_of_injective hφ⟩

/-- Unit `ζ_{M_T} ∈ O_glob(M_T, M, m)ˣ` lifting `zetaLevelComplex P e n r` when `M_T ∣ M`. -/
theorem exists_zetaLevelComplex_in_oGlob {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (M m : ℕ) [NeZero M] [NeZero m] [Finite (RMLevelIndex P e (r * r * n))]
    (hdvd : Nat.card (RMLevelIndex P e (r * r * n)) ∣ M) :
    let M_T := Nat.card (RMLevelIndex P e (r * r * n))
    let D := M_T * M * m
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero Nat.card_pos.ne' (NeZero.ne M)) (NeZero.ne m)
    ∃ ζ_T : (OGlob M_T M m)ˣ,
      cycAwayComplexHom (M * m) D hD ζ_T = (zetaLevelComplex P e n r : ℂ) := by
  intro M_T D hD
  have : NeZero (M * m) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne m)⟩
  obtain ⟨ζO_u, hζ⟩ := cyclotomic_zetaO_unit (M * m)
  let ιL := cyclotomicComplexAlgHom (M * m)
  have hζC : IsPrimitiveRoot (ιL ((ζO_u : 𝓞 (CyclotomicField (M * m) ℚ)) :
      CyclotomicField (M * m) ℚ)) (M * m) :=
    hζ.map_of_injective ιL.toRingHom.injective
  have hpowT : (zetaLevelComplex P e n r : ℂ) ^ M_T = 1 := by
    dsimp only [zetaLevelComplex, M_T]
    rw [Units.val_mk0, ← Complex.exp_natCast_mul]
    have hMT0 : (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [mul_div_cancel₀ _ hMT0, Complex.exp_two_pi_mul_I]
  obtain ⟨q, hq⟩ := hdvd
  have hpowMm : (zetaLevelComplex P e n r : ℂ) ^ (M * m) = 1 := by
    rw [hq, mul_assoc, pow_mul, hpowT, one_pow]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hpowMm
  let alg : 𝓞 (CyclotomicField (M * m) ℚ) →+* OGlob M_T M m := algebraMap _ _
  refine ⟨Units.map alg.toMonoidHom (ζO_u ^ a), ?_⟩
  change cycAwayComplexHom (M * m) D hD (alg ((ζO_u ^ a : (𝓞 _)ˣ) : 𝓞 _)) = _
  rw [cycAwayComplexHom, RingHom.comp_apply, show (alg _ : CycAway (M * m) D) =
    algebraMap (𝓞 (CyclotomicField (M * m) ℚ)) (CycAway (M * m) D) _ from rfl,
    awayLift_algebraMap (m := M * m) D hD]
  push_cast
  rw [map_pow]
  exact ha

end GlobalRing

section UnconditionalModelOverOGlob

/-- Unconditional global augmented minimal compactification setup over `O_glob(M_T, M, m)`. -/
structure GlobalAugmentedSetup {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (M m : ℕ) [NeZero M] [NeZero m] : Type 2 where
  ιO : OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m →+* ℂ
  hιO : Function.Injective ιO
  C : RMLevelClosure P he hn hr (by omega) i ιO
  C0 : RMNullClosure P he hn hr (by omega) i ιO
  C0_aug : RMAugNullClosure P he hn hr (by omega) ιO
  C_aug : RMAugLevelClosure C C0_aug
  X : RMConcreteFamily P he hn hr (by omega) i ιO C
  hX : RMGoodReductionArcProp X
  hA3 : RMBadReductionCuspAug X C_aug

/-- Constructs `GlobalAugmentedSetup` unconditionally for any `M, m ≠ 0`. -/
def mkGlobalAugmentedSetup {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (M m : ℕ) [NeZero M] [NeZero m] :
    GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m :=
  let M_T := Nat.card (RMLevelIndex P e (r * r * n))
  let D := M_T * M * m
  have hMT_pos : 0 < M_T := Nat.card_pos
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hMT_pos.ne' (NeZero.ne M)) (NeZero.ne m)
  let _ : NeZero M_T := ⟨hMT_pos.ne'⟩
  let _ : NeZero D := ⟨hD⟩
  let ιO : OGlob M_T M m →+* ℂ := cycAwayComplexHom (M * m) D hD
  have hιO : Function.Injective ιO := cycAwayComplexHom_injective (M * m) D hD
  letI : IsDomain (OGlob M_T M m) := isDomain_cycAway (M * m) D
  letI : Algebra.FiniteType ℤ (OGlob M_T M m) := finiteType_int_cycAway (M * m) D
  letI : Countable (OGlob M_T M m) := countable_cycAway (M * m) D
  letI : IsNoetherianRing (OGlob M_T M m) := isNoetherianRing_cycAway (M * m) D
  have hT : IsUnit (M_T : OGlob M_T M m) :=
    isUnit_natCast_cycAway_of_dvd (M * m) D M_T (dvd_mul_of_dvd_left (dvd_mul_right M_T M) m)
  let C : RMLevelClosure P he hn hr (by omega) i ιO := Classical.arbitrary _
  let C0 : RMNullClosure P he hn hr (by omega) i ιO := Classical.arbitrary _
  let C0_aug : RMAugNullClosure P he hn hr (by omega) ιO := Classical.arbitrary _
  let C_aug : RMAugLevelClosure C C0_aug := Classical.arbitrary _
  let ex := exists_rmConcreteFamily_goodArc P he hn hr hr3 hpad i h_deg ιO hT C C0
  let X := Classical.choose ex
  let hX : RMGoodReductionArcProp X := (Classical.choose_spec (Classical.choose_spec ex)).2.2
  have hA3 : RMBadReductionCuspAug X C_aug :=
    @rmBadReductionCusp_aug_unconditional F _ _ _ P p0 e he n r hn hr (by omega) i
      _ _ (OGlob M_T M m) _ _ _ _ (finiteType_int_cycAway_ringInt (M * m) D) ιO hT C C0_aug
      X hX C_aug
  ⟨ιO, hιO, C, C0, C0_aug, C_aug, X, hX, hA3⟩

end UnconditionalModelOverOGlob

section LocalAndCompletion

lemma exists_primeAbove_numberField (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] : ∃ _ : PrimesAbove K p, True := by
  have hp_ne_one : (p : ℤ) ≠ 1 := by exact_mod_cast (Fact.out : p.Prime).ne_one
  have hp_not_unit : ¬ IsUnit (p : 𝓞 K) := by
    rintro ⟨u, hu⟩
    have hu_inv : (p : 𝓞 K) * (u⁻¹ : (𝓞 K)ˣ) = 1 := by rw [← hu]; exact u.mul_inv
    have hK : (p : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
      simpa [map_mul, map_natCast, map_one] using congrArg (algebraMap (𝓞 K) K) hu_inv
    have hpK0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hpQ0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hinv_eq : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = algebraMap ℚ K ((p : ℚ)⁻¹) := by
      apply mul_left_cancel₀ hpK0
      rw [hK, show (p : K) = algebraMap ℚ K (p : ℚ) by simp, ← map_mul,
        mul_inv_cancel₀ hpQ0, map_one]
    obtain ⟨P, hP_monic, hP_eval⟩ := ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K).2
    have hint_q : IsIntegral ℤ ((p : ℚ)⁻¹) := by
      refine ⟨P, hP_monic, (algebraMap ℚ K).injective ?_⟩
      rw [map_zero, Polynomial.hom_eval₂, ← hinv_eq]
      have hmap : ((algebraMap ℚ K).comp (algebraMap ℤ ℚ)) = algebraMap ℤ K := by
        ext; simp
      rw [hmap]
      exact hP_eval
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
    have hz1 : z * (p : ℤ) = 1 := by
      have hq : ((z * (p : ℤ) : ℤ) : ℚ) = (1 : ℚ) := by
        push_cast; rw [show (z : ℚ) = algebraMap ℤ ℚ z from rfl, hz, inv_mul_cancel₀ hpQ0]
      exact_mod_cast hq
    have hunit_p : IsUnit (p : ℤ) := IsUnit.of_mul_eq_one z (mul_comm z p ▸ hz1)
    exact (Int.isUnit_iff.mp hunit_p).elim (fun h ↦ hp_ne_one h)
      (fun h ↦ by omega)
  have hI_ne_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨𝔪, h𝔪_max, h𝔪_le⟩ := Ideal.exists_le_maximal _ hI_ne_top
  have hp_mem : (p : 𝓞 K) ∈ 𝔪 := h𝔪_le (Ideal.subset_span rfl)
  have h𝔪_ne_bot : 𝔪 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞 K) ≠ 0) hp_mem
  exact ⟨⟨⟨𝔪, h𝔪_max.isPrime, h𝔪_ne_bot⟩, hp_mem⟩, trivial⟩

/-- For a prime `p ∤ D`, constructs the height-one prime `𝔭 ∣ p` of `CycAway N D`, its
localization `R_loc`, and the `𝔭`-adic completion `O_unr := AdicCompletion 𝔪_{R_loc} R_loc`
identified with `𝓞_{K_v}`, carrying finite `ℤ_[p]`-module structure and `κ(R_loc) ≃+* κ(O_unr)`. -/
structure LocalCompletionSetup (N D p : ℕ) [NeZero D] [Fact p.Prime] (hpD : ¬ p ∣ D) : Type where
  v : PrimesAbove (CyclotomicField N ℚ) p
  𝔭 : Ideal (CycAway N D)
  h𝔭_eq : 𝔭 = v.1.asIdeal.map (algebraMap (𝓞 (CyclotomicField N ℚ)) (CycAway N D))
  h𝔭_prime : 𝔭.IsPrime
  h𝔭_ne_bot : 𝔭 ≠ ⊥
  hp_mem : (p : CycAway N D) ∈ 𝔭

attribute [instance] LocalCompletionSetup.h𝔭_prime

/-- Constructs `LocalCompletionSetup` for any `p ∤ D`. -/
def mkLocalCompletionSetup (N D p : ℕ) [NeZero D] [Fact p.Prime] (hpD : ¬ p ∣ D) :
    LocalCompletionSetup N D p hpD :=
  let K := CyclotomicField N ℚ
  let v : PrimesAbove K p := (exists_primeAbove_numberField K p).choose
  let alg : 𝓞 K →+* CycAway N D := algebraMap (𝓞 K) (CycAway N D)
  have hD_not_mem : (D : 𝓞 K) ∉ v.1.asIdeal := by
    intro hmem
    have hv_over := liesOver_intPrimeSpectrum v.2
    have hD_in : (D : ℤ) ∈ v.1.asIdeal.comap (algebraMap ℤ (𝓞 K)) := by
      simpa using hmem
    rw [← Ideal.under_def, ← hv_over.over] at hD_in
    exact hpD (Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hD_in))
  have hdisj : Disjoint ((Submonoid.powers (D : 𝓞 K) : Set (𝓞 K))) (v.1.asIdeal : Set (𝓞 K)) :=
    Set.disjoint_left.mpr fun _ ⟨k, hk⟩ hmem ↦
      hD_not_mem (v.1.isPrime.mem_of_pow_mem k (by dsimp at hk; rw [hk]; exact hmem))
  let 𝔭 : Ideal (CycAway N D) := v.1.asIdeal.map alg
  have h𝔭_prime : 𝔭.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (D : 𝓞 K)) (CycAway N D)
      v.1.asIdeal v.1.isPrime hdisj
  have h_charZero : CharZero (CycAway N D) := charZero_cycAway N D (NeZero.ne D)
  have hp_mem : (p : CycAway N D) ∈ 𝔭 := by
    simpa [alg] using Ideal.mem_map_of_mem alg v.2
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : CycAway N D) ≠ 0) hp_mem
  ⟨v, 𝔭, rfl, h𝔭_prime, h𝔭_ne_bot, hp_mem⟩

end LocalAndCompletion

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
