module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
public import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitTorsionPoints
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality
import Lib.HilbertModularForms.Silliman.ConstTerm.GeometricallyConnected
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.HaveI

/-!
# Unramified Setup and Base-Changed Tame Model `Y_tame_unr`

Sets up the `O_unr` base layer for normalized covers (`Y(c) := Norm(M.Y c × O_unr, L₁(c))`):
1. `primeToPNorm p 𝔫` (prime-to-`p` part of `Ideal.absNorm 𝔫.1`), `pPartNorm p 𝔫`, and
   `Design2Setup P p 𝔫`.
2. `Y_tame_unr U c := pullback (U.G.sY c) (gUnr U)` over `Spec U.S.OUnr`:
   `IsNormalScheme`, `IsProper`, `IsLocallyNoetherian`, `IsUniversallyJapanese U.S.OUnr`,
   `Flat (sY_tame_unr U c)`, `Flat (prY_tame_unr U c)`, and `AlgebraicGeometry.IsIntegral`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section PrimeToPNormSetup

variable {F : Type} [Field F] [NumberField F]

/-- Prime-to-`p` part of `Ideal.absNorm 𝔫.1`, used as `m_aux` so `M.OGlob` and `O_unr` contain all
prime-to-`p` `𝔫`-torsion roots of unity. -/
def primeToPNorm (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  Ideal.absNorm 𝔫.1 / p ^ (Ideal.absNorm 𝔫.1).factorization p

theorem primeToPNorm_ne_zero (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : primeToPNorm p 𝔫 ≠ 0 :=
  (Nat.ordCompl_pos p (torsNorm_ne_zero 𝔫)).ne'

instance instNeZero_primeToPNorm (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : NeZero (primeToPNorm p 𝔫) :=
  ⟨primeToPNorm_ne_zero p 𝔫⟩

theorem not_dvd_primeToPNorm (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    ¬ p ∣ primeToPNorm p 𝔫 :=
  Nat.not_dvd_ordCompl Fact.out (torsNorm_ne_zero 𝔫)

/-- `p`-part of `Ideal.absNorm 𝔫.1` (`p ^ v_p(absNorm 𝔫)`). -/
def pPartNorm (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  p ^ (Ideal.absNorm 𝔫.1).factorization p

theorem pPartNorm_ne_zero (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : pPartNorm p 𝔫 ≠ 0 :=
  (Nat.ordProj_pos (Ideal.absNorm 𝔫.1) p).ne'

instance instNeZero_pPartNorm (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : NeZero (pPartNorm p 𝔫) :=
  ⟨pPartNorm_ne_zero p 𝔫⟩

theorem pPartNorm_mul_primeToPNorm (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    pPartNorm p 𝔫 * primeToPNorm p 𝔫 = torsNorm 𝔫 :=
  Nat.ordProj_mul_ordCompl_eq_self (Ideal.absNorm 𝔫.1) p

/-- Design 2 unramified setup over `O_unr` with `m_aux = primeToPNorm p 𝔫`. -/
abbrev Design2Setup [NumberField.IsTotallyReal F] (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) : Type 2 :=
  S7CommonUnramifiedSetup P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)

/-- Unconditional constructor for `Design2Setup P p 𝔫`. -/
def mkDesign2Setup [NumberField.IsTotallyReal F] (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) : Design2Setup P p 𝔫 :=
  mkS7CommonUnramifiedSetup P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫)

end PrimeToPNormSetup

section TameBaseModel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Base-change morphism `Spec U.S.OUnr ⟶ Spec U.G.OGlob`. -/
abbrev gUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    Spec (.of U.S.OUnr) ⟶ Spec (.of U.G.OGlob) :=
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob U.S.OUnr))

/-- Base-changed tame minimal compactification `Y_tame_unr c := M.Y c ×_{Spec M.OGlob} Spec O_unr`. -/
abbrev Y_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    Scheme.{0} :=
  pullback (U.G.sY c) (gUnr U)

/-- Structure morphism `Y_tame_unr c ⟶ Spec U.S.OUnr`. -/
abbrev sY_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    Y_tame_unr U c ⟶ Spec (.of U.S.OUnr) :=
  pullback.snd (U.G.sY c) (gUnr U)

/-- Projection `Y_tame_unr c ⟶ M.Y c`. -/
abbrev prY_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    Y_tame_unr U c ⟶ U.G.Y c :=
  pullback.fst (U.G.sY c) (gUnr U)

/-- Common `q`-lattice `M_lev` for component `c`. -/
abbrev M_lev (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  rmLevelLiftQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)

/-- Fraction field `K_unr := FractionRing U.S.OUnr` (wrapped so `CommRing` matches `Field.toCommRing`). -/
structure KUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) : Type where
  val : FractionRing U.S.OUnr

def kUnrEquiv (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    KUnr U ≃ FractionRing U.S.OUnr :=
  ⟨KUnr.val, KUnr.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

instance (U : S7CommonUnramifiedSetup P p m_aux hpm) : Field (KUnr U) :=
  (kUnrEquiv U).field

def kUnrRingEquiv (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    KUnr U ≃+* FractionRing U.S.OUnr :=
  (kUnrEquiv U).ringEquiv

instance (U : S7CommonUnramifiedSetup P p m_aux hpm) : Algebra U.S.OUnr (KUnr U) :=
  ((kUnrRingEquiv U).symm.toRingHom.comp (algebraMap U.S.OUnr (FractionRing U.S.OUnr))).toAlgebra

instance (U : S7CommonUnramifiedSetup P p m_aux hpm) : IsFractionRing U.S.OUnr (KUnr U) :=
  let e_alg : FractionRing U.S.OUnr ≃ₐ[U.S.OUnr] KUnr U :=
    AlgEquiv.ofRingEquiv (f := (kUnrRingEquiv U).symm) fun _ ↦ rfl
  IsLocalization.isLocalization_of_algEquiv U.S.OUnr⁰ e_alg

instance (U : S7CommonUnramifiedSetup P p m_aux hpm) : FaithfulSMul U.S.OUnr (KUnr U) :=
  ⟨fun {a b} h ↦ by
    have hinj : Function.Injective (algebraMap U.S.OUnr (KUnr U)) :=
      (kUnrRingEquiv U).symm.injective.comp
        (IsFractionRing.injective U.S.OUnr (FractionRing U.S.OUnr))
    have h1 := h 1
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h1
    exact hinj h1⟩

/-- Induced field embedding `M.KGlob →+* K_unr`. -/
def toKUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) : U.G.KGlob →+* KUnr U :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  IsFractionRing.lift (g := (algebraMap U.S.OUnr (KUnr U)).comp U.S.toUnr)
    ((IsFractionRing.injective U.S.OUnr (KUnr U)).comp U.S.toUnr_injective)

theorem isUniversallyJapanese_OUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    TauCeti.Ring.IsUniversallyJapanese U.S.OUnr := by
  have : CharZero U.S.OUnr := U.S.charZero_oUnr
  exact isUniversallyJapanese_of_pid_charZero U.S.OUnr

theorem isNormalScheme_Y_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsNormalScheme (Y_tame_unr U c) := by
  let M := U.G
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  let : CharZero M.OGlob := M.charZero_OGlob
  let : Algebra M.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  have : U.S.𝔭.IsPrime := U.S.h𝔭_prime
  have : IsNormalScheme (M.Y c) := isNormalScheme_rmMinCompactAug (M.X c) (M.C_aug c)
  have : IsProper (M.sY c) :=
    let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    (isFinite_and_isProper_rmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c)).2
  have : LocallyOfFiniteType (M.sY c) := inferInstance
  exact isNormalScheme_pullback_dedekind_to_adicCompletion U.S.𝔭 U.S.h𝔭_ne_bot (M.sY c)

theorem isProper_sY_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsProper (sY_tame_unr U c) := by
  let M := U.G
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  exact isProper_baseChange_rmMinCompactAug U.S.toUnr (M.X c) (M.C_aug c) (M.hA3 c)

theorem isLocallyNoetherian_Y_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsLocallyNoetherian (Y_tame_unr U c) := by
  have : IsProper (sY_tame_unr U c) := isProper_sY_tame_unr U c
  exact LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)

theorem flat_sY_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : Flat (sY_tame_unr U c) := by
  let M := U.G
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : Countable M.OGlob := M.countable_OGlob
  exact flat_baseChange_rmMinCompactAug U.S.toUnr M.hιO (M.X c) (M.C_aug c)

theorem flat_prY_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : Flat (prY_tame_unr U c) := by
  let M := U.G
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  exact flat_fst_baseChange_rmMinCompactAug U.S.toUnr (M.X c) (M.C_aug c) U.S.flat_toUnr

/-- Lift of `zetaLevelComplex'` into `M.OGlobˣ`. -/
theorem exists_zetaLevel_in_OGlob (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    ∃ ζ' : M.OGlobˣ,
      M.ιO ζ' = (zetaLevelComplex' (P.t c) (M.e c) 1 (M.r c) (M.i c) : ℂ) := by
  let D := M.M_glob * m_aux
  let K := CyclotomicField D ℚ
  have : NeZero (D : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne D)⟩
  have : IsCyclotomicExtension {D} ℚ K := CyclotomicField.isCyclotomicExtension D ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
    (Set.mem_singleton D) (NeZero.ne D)
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ D - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne D), by simp [hζ.pow_eq_one]⟩
  let ζO : 𝓞 K := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ D = 1 :=
    Subtype.ext ((map_pow (algebraMap (𝓞 K) K) ζO D).trans hζ.pow_eq_one)
  let ζO_u : (𝓞 K)ˣ :=
    ⟨ζO, ζO ^ (D - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne D)), hζO_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne D)), hζO_pow]⟩
  let ιL := cyclotomicComplexAlgHom D
  have hζC : IsPrimitiveRoot (ιL ((ζO_u : 𝓞 K) : K)) D :=
    hζ.map_of_injective ιL.toRingHom.injective
  let M' := Nat.card (RMLevelIndex (P.t c) (M.e c) (M.r c ^ M.i c * (M.r c * M.r c * 1)))
  have hpow' : (zetaLevelComplex' (P.t c) (M.e c) 1 (M.r c) (M.i c) : ℂ) ^ M' = 1 := by
    dsimp only [zetaLevelComplex', M']
    rw [Units.val_mk0, ← Complex.exp_natCast_mul]
    have hM'0 : (M' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [mul_div_cancel₀ _ hM'0, Complex.exp_two_pi_mul_I]
  obtain ⟨q, hq⟩ := (M.hM_dvd_lev c).trans (dvd_mul_right M.M_glob m_aux)
  have hpowD : (zetaLevelComplex' (P.t c) (M.e c) 1 (M.r c) (M.i c) : ℂ) ^ D = 1 := by
    dsimp only [D]; rw [hq, pow_mul, hpow', one_pow]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hpowD
  let alg : 𝓞 K →+* M.OGlob := algebraMap _ _
  refine ⟨Units.map alg.toMonoidHom (ζO_u ^ a), ?_⟩
  rw [M.hιO_eq]
  change cycAwayComplexHom D D (NeZero.ne D) (alg ((ζO_u ^ a : (𝓞 K)ˣ) : 𝓞 K)) = _
  rw [cycAwayComplexHom, RingHom.comp_apply,
    show (alg _ : CycAway D D) = algebraMap (𝓞 K) (CycAway D D) _ from rfl,
    awayLift_algebraMap (m := D) D (NeZero.ne D)]
  push_cast; rw [map_pow]; exact ha

/-- Unconditional geometric connectedness of `(M.Y c)_{M.KGlob}` for ANY `U`. -/
theorem geometricallyConnected_Y_glob (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    let M := U.G
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    GeometricallyConnected (pullback.snd (M.sY c)
      (Spec.map (CommRingCat.ofHom (algebraMap M.OGlob M.KGlob)))) := by
  let M := U.G
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : Countable M.OGlob := M.countable_OGlob
  have : CharZero M.OGlob := M.charZero_OGlob
  obtain ⟨ζ', hζ'⟩ := exists_zetaLevel_in_OGlob M c
  exact geometricallyConnected_rmMinCompactAug_genericFiber_general M.hιO ζ' hζ' (M.X c) (M.C_aug c)

/-- Unconditional integrality of `Y_tame_unr U c` over `Spec U.S.OUnr`. -/
theorem isIntegral_Y_tame_unr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := by
  let M := U.G
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  have : CharZero M.OGlob := M.charZero_OGlob
  have : IsNormalScheme (M.Y c) := isNormalScheme_rmMinCompactAug (M.X c) (M.C_aug c)
  have : IsProper (M.sY c) := (isFinite_and_isProper_rmMinCompactAug (M.X c) (M.C_aug c) (M.hA3 c)).2
  have : LocallyOfFiniteType (M.sY c) := inferInstance
  have : IsNormalScheme (Y_tame_unr U c) := isNormalScheme_Y_tame_unr U c
  have : Flat (sY_tame_unr U c) := flat_sY_tame_unr U c
  exact isIntegral_pullback_of_geometricallyConnected_genericFiber U.S.toUnr U.S.toUnr_injective
    (M.sY c) (geometricallyConnected_Y_glob U c)

end TameBaseModel

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
