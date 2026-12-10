module

public import Lib.HilbertModularForms.Analytic.PolarizationData
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComponentSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeometricallyConnected
public import Lib.HilbertModularForms.Silliman.ConstTerm.UnramifiedSetup
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
import Lib.HilbertModularForms.Geometry.Engine.Compactification.Unconditional
import Mathlib.Tactic.HaveI

/-!
# Common Global Cyclotomic Base `O_glob` and Unramified `O_unr` Across All Components

Constructs one common global cyclotomic Dedekind base `O_glob := CycAway (M_glob * m_aux) (M_glob * m_aux)`
(`p ∤ M_glob * m_aux`) hosting the augmented minimal compactification data
`(C c, C0 c, C0_aug c, C_aug c, X c, hX c, hA3 c)` and `Y c := rmMinCompactAug (X c) (C_aug c)`
simultaneously for every narrow class `c : NarrowClassGroup F`:
1. `S7CommonGlobalModels` & `mkS7CommonGlobalModels`: pure `O_glob = CycAway` layer (with no
   `O_unr` dependency), with unconditional `geometricallyConnected_genericFiber` for every
   component `c`.
2. `S7CommonUnramifiedSetup` & `mkS7CommonUnramifiedSetup`: attaches one common
   `LocalCompletionSetup` and `UnramifiedPadicExt p` (`E.O' = S.OUnr`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.RMModuli New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section CommonGlobalModels

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Single common global cyclotomic Dedekind base `O_glob := CycAway (M_glob * m_aux) (M_glob * m_aux)`
hosting the universal RM abelian family `X c` and augmented minimal compactification
`rmMinCompactAug (X c) (C_aug c)` for ALL narrow ideal classes `c : NarrowClassGroup F`.
Independent of `O_unr` so Track `S3` and Track `S7` share the exact same `O_glob` layer. -/
structure S7CommonGlobalModels (P : PolarizationData F) (p m_aux : ℕ) [Fact p.Prime]
    [NeZero m_aux] (hpm : ¬ p ∣ m_aux) : Type 2 where
  M_glob : ℕ
  [instNeZeroM : NeZero M_glob]
  hpM : ¬ p ∣ M_glob
  hpD : ¬ p ∣ (M_glob * m_aux)
  [instNeZeroD : NeZero (M_glob * m_aux)]
  hcopM : Nat.Coprime (M_glob * m_aux) p
  ιO : CycAway (M_glob * m_aux) (M_glob * m_aux) →+* ℂ
  hιO_eq : ιO = cycAwayComplexHom (M_glob * m_aux) (M_glob * m_aux) (NeZero.ne _)
  hιO : Function.Injective ιO
  e : NarrowClassGroup F → F
  he : ∀ c, IsOddPolChoice (P.t c) p (e c)
  r : NarrowClassGroup F → ℕ
  hr : ∀ c, Odd (r c)
  hr3 : ∀ c, 3 ≤ r c
  hrcop : ∀ c, Nat.Coprime (r c) (2 * p)
  hpad : ∀ c, RMHasPadding F (r c) 1
  i : NarrowClassGroup F → ℕ
  h_deg : ∀ c, IsCutDegree (RMLevelIndex (P.t c) (e c) (r c * r c * 1)) (i c) (r c)
    (rmThetaRank (P.t c) (e c) 1 (r c))
  [instFin1 : ∀ c, Fintype (RMLevelIndex (P.t c) (e c) (r c * r c * 1))]
  [instFin2 : ∀ c, Fintype (RMLevelIndex (P.t c) (e c) (r c ^ i c * (r c * r c * 1)))]
  hM_dvd_lev : ∀ c, Nat.card (RMLevelIndex (P.t c) (e c) (r c ^ i c * (r c * r c * 1))) ∣ M_glob
  hM_dvd_base : ∀ c, Nat.card (RMLevelIndex (P.t c) (e c) (r c * r c * 1)) ∣ M_glob
  C : ∀ c, RMLevelClosure (P.t c) (he c) odd_one (hr c) (by have := hr3 c; omega) (i c) ιO
  C0 : ∀ c, RMNullClosure (P.t c) (he c) odd_one (hr c) (by have := hr3 c; omega) (i c) ιO
  C0_aug : ∀ c, RMAugNullClosure (P.t c) (he c) odd_one (hr c) (by have := hr3 c; omega) ιO
  C_aug : ∀ c, RMAugLevelClosure (C c) (C0_aug c)
  X : ∀ c, RMConcreteFamily (P.t c) (he c) odd_one (hr c) (by have := hr3 c; omega) (i c) ιO (C c)
  hX : ∀ c, RMGoodReductionArcProp (X c)
  hA3 : ∀ c, RMBadReductionCuspAug (X c) (C_aug c)

attribute [instance] S7CommonGlobalModels.instNeZeroM S7CommonGlobalModels.instNeZeroD
  S7CommonGlobalModels.instFin1 S7CommonGlobalModels.instFin2

namespace S7CommonGlobalModels

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm)

/-- Common global Dedekind ring `O_glob = CycAway (M.M_glob * m_aux) (M.M_glob * m_aux)`. -/
abbrev OGlob : Type := CycAway (M.M_glob * m_aux) (M.M_glob * m_aux)

/-- Common global fraction field `K_0 = FractionRing M.OGlob`. -/
abbrev KGlob : Type := FractionRing M.OGlob

/-- Minimal augmented compactification scheme `Y_c = rmMinCompactAug (M.X c) (M.C_aug c)` over
`M.OGlob`. -/
abbrev Y (c : NarrowClassGroup F) : Scheme.{0} := rmMinCompactAug (M.X c) (M.C_aug c)

/-- Structure morphism `Y_c ⟶ Spec M.OGlob`. -/
abbrev sY (c : NarrowClassGroup F) : M.Y c ⟶ Spec (.of M.OGlob) :=
  rmMinCompactAugBase (M.X c) (M.C_aug c)

theorem isDomain_OGlob : IsDomain M.OGlob :=
  isDomain_cycAway (M.M_glob * m_aux) (M.M_glob * m_aux)

theorem isDedekindDomain_OGlob : IsDedekindDomain M.OGlob :=
  isDedekindDomain_cycAway (M.M_glob * m_aux) (M.M_glob * m_aux)

theorem isNoetherianRing_OGlob : IsNoetherianRing M.OGlob :=
  isNoetherianRing_cycAway (M.M_glob * m_aux) (M.M_glob * m_aux)

theorem countable_OGlob : Countable M.OGlob :=
  countable_cycAway (M.M_glob * m_aux) (M.M_glob * m_aux)

theorem isUniversallyJapanese_OGlob : TauCeti.Ring.IsUniversallyJapanese M.OGlob :=
  isUniversallyJapanese_cycAway (M.M_glob * m_aux) (M.M_glob * m_aux)

theorem charZero_OGlob : CharZero M.OGlob :=
  charZero_cycAway (M.M_glob * m_aux) (M.M_glob * m_aux) (NeZero.ne _)

theorem isUnit_card_base (c : NarrowClassGroup F) :
    IsUnit (Nat.card (RMLevelIndex (P.t c) (M.e c) (M.r c * M.r c * 1)) : M.OGlob) :=
  isUnit_natCast_cycAway_of_dvd (M.M_glob * m_aux) (M.M_glob * m_aux) _
    ((M.hM_dvd_base c).trans (dvd_mul_right M.M_glob m_aux))

end S7CommonGlobalModels

omit [IsTotallyReal F] in
private theorem exists_zetaLevelComplex'_in_cycAway (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (e : F) (n r i : ℕ) (M D : ℕ) [NeZero M] [NeZero D]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (hdvd : Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) ∣ M) :
    ∃ ζ' : (CycAway M D)ˣ,
      cycAwayComplexHom M D (NeZero.ne D) ζ' = (zetaLevelComplex' P e n r i : ℂ) := by
  let K := CyclotomicField M ℚ
  have : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne M)⟩
  have : IsCyclotomicExtension {M} ℚ K := CyclotomicField.isCyclotomicExtension M ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
    (Set.mem_singleton M) (NeZero.ne M)
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ M - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne M), by simp [hζ.pow_eq_one]⟩
  let ζO : 𝓞 K := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ M = 1 :=
    Subtype.ext ((map_pow (algebraMap (𝓞 K) K) ζO M).trans hζ.pow_eq_one)
  let ζO_u : (𝓞 K)ˣ :=
    ⟨ζO, ζO ^ (M - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne M)), hζO_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne M)), hζO_pow]⟩
  let ιL := cyclotomicComplexAlgHom M
  have hζC : IsPrimitiveRoot (ιL ((ζO_u : 𝓞 K) : K)) M :=
    hζ.map_of_injective ιL.toRingHom.injective
  let M' := Nat.card (RMLevelIndex P e (r ^ i * (r * r * n)))
  have hpow' : (zetaLevelComplex' P e n r i : ℂ) ^ M' = 1 := by
    dsimp only [zetaLevelComplex', M']
    rw [Units.val_mk0, ← Complex.exp_natCast_mul]
    have hM'0 : (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [mul_div_cancel₀ _ hM'0, Complex.exp_two_pi_mul_I]
  obtain ⟨q, hq⟩ := hdvd
  have hpowM : (zetaLevelComplex' P e n r i : ℂ) ^ M = 1 := by
    rw [hq, pow_mul, hpow', one_pow]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hpowM
  let alg : 𝓞 K →+* CycAway M D := algebraMap _ _
  refine ⟨Units.map alg.toMonoidHom (ζO_u ^ a), ?_⟩
  change cycAwayComplexHom M D (NeZero.ne D) (alg ((ζO_u ^ a : (𝓞 K)ˣ) : 𝓞 K)) = _
  rw [cycAwayComplexHom, RingHom.comp_apply,
    show (alg _ : CycAway M D) = algebraMap (𝓞 K) (CycAway M D) _ from rfl,
    awayLift_algebraMap (m := M) D (NeZero.ne D)]
  push_cast; rw [map_pow]; exact ha

/-- Unconditional constructor for `S7CommonGlobalModels P p m_aux hpm`. -/
def mkS7CommonGlobalModels (P : PolarizationData F) (p m_aux : ℕ) [Fact p.Prime]
    [NeZero m_aux] (hpm : ¬ p ∣ m_aux) : S7CommonGlobalModels P p m_aux hpm := by
  classical
  have hp : p.Prime := Fact.out
  letI : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  let comp (c : NarrowClassGroup F) : S7ComponentGlobalLocal (P.t c) p m_aux hpm :=
    mkS7ComponentGlobalLocal (P.t c) p m_aux hpm
  let M_glob : ℕ := ∏ c : NarrowClassGroup F, (comp c).M
  have hM_ne : M_glob ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ NeZero.ne (comp c).M
  letI : NeZero M_glob := ⟨hM_ne⟩
  have hcop_glob : Nat.Coprime M_glob p :=
    Nat.Coprime.prod_left fun c _ ↦ (comp c).hcopMm.coprime_dvd_left (dvd_mul_right _ _)
  have hpM : ¬ p ∣ M_glob := fun h ↦
    hp.not_dvd_one (hcop_glob.gcd_eq_one ▸ Nat.dvd_gcd h dvd_rfl)
  have hpD : ¬ p ∣ (M_glob * m_aux) := fun h ↦ (hp.dvd_mul.mp h).elim hpM hpm
  letI : NeZero (M_glob * m_aux) := ⟨mul_ne_zero hM_ne (NeZero.ne m_aux)⟩
  have hcopM : Nat.Coprime (M_glob * m_aux) p := (hp.coprime_iff_not_dvd.mpr hpD).symm
  let D := M_glob * m_aux
  let ιO : CycAway D D →+* ℂ := cycAwayComplexHom D D (NeZero.ne D)
  have hιO : Function.Injective ιO := cycAwayComplexHom_injective D D (NeZero.ne D)
  letI : IsDomain (CycAway D D) := isDomain_cycAway D D
  letI : Algebra.FiniteType ℤ (CycAway D D) := finiteType_int_cycAway D D
  letI : Countable (CycAway D D) := countable_cycAway D D
  letI : IsNoetherianRing (CycAway D D) := isNoetherianRing_cycAway D D
  have hM_dvd_c (c : NarrowClassGroup F) : (comp c).M ∣ M_glob :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
  have hM_dvd_lev (c : NarrowClassGroup F) :
      Nat.card (RMLevelIndex (P.t c) (comp c).e ((comp c).r ^ (comp c).i *
        ((comp c).r * (comp c).r * 1))) ∣ M_glob :=
    (comp c).hM_dvd_lev.trans (hM_dvd_c c)
  have hM_dvd_base (c : NarrowClassGroup F) :
      Nat.card (RMLevelIndex (P.t c) (comp c).e ((comp c).r * (comp c).r * 1)) ∣ M_glob :=
    (comp c).hM_dvd_base.trans (hM_dvd_c c)
  have hT (c : NarrowClassGroup F) :
      IsUnit (Nat.card (RMLevelIndex (P.t c) (comp c).e ((comp c).r * (comp c).r * 1)) :
        CycAway D D) :=
    isUnit_natCast_cycAway_of_dvd D D _ ((hM_dvd_base c).trans (dvd_mul_right M_glob m_aux))
  let C_fn (c : NarrowClassGroup F) :
      RMLevelClosure (P.t c) (comp c).he odd_one (comp c).hr (by have := (comp c).hr3; omega)
        (comp c).i ιO := Classical.arbitrary _
  let C0_fn (c : NarrowClassGroup F) :
      RMNullClosure (P.t c) (comp c).he odd_one (comp c).hr (by have := (comp c).hr3; omega)
        (comp c).i ιO := Classical.arbitrary _
  let C0_aug_fn (c : NarrowClassGroup F) :
      RMAugNullClosure (P.t c) (comp c).he odd_one (comp c).hr (by have := (comp c).hr3; omega)
        ιO := Classical.arbitrary _
  let C_aug_fn (c : NarrowClassGroup F) : RMAugLevelClosure (C_fn c) (C0_aug_fn c) :=
    Classical.arbitrary _
  let exX (c : NarrowClassGroup F) :=
    exists_rmConcreteFamily_goodArc (P.t c) (comp c).he odd_one (comp c).hr (comp c).hr3
      (comp c).hpad (comp c).i (comp c).h_deg ιO (hT c) (C_fn c) (C0_fn c)
  let X_fn (c : NarrowClassGroup F) := Classical.choose (exX c)
  have hX_fn (c : NarrowClassGroup F) : RMGoodReductionArcProp (X_fn c) :=
    (Classical.choose_spec (Classical.choose_spec (exX c))).2.2
  have hA3_fn (c : NarrowClassGroup F) : RMBadReductionCuspAug (X_fn c) (C_aug_fn c) :=
    @rmBadReductionCusp_aug_unconditional F _ _ _ (P.t c) p (comp c).e (comp c).he 1 (comp c).r
      odd_one (comp c).hr (by have := (comp c).hr3; omega) (comp c).i _ _ (CycAway D D) _ _ _ _
      (finiteType_int_cycAway_ringInt D D) ιO (hT c) (C_fn c) (C0_aug_fn c) (X_fn c) (hX_fn c)
      (C_aug_fn c)
  exact
    { M_glob := M_glob
      hpM := hpM
      hpD := hpD
      hcopM := hcopM
      ιO := ιO
      hιO_eq := rfl
      hιO := hιO
      e := fun c ↦ (comp c).e
      he := fun c ↦ (comp c).he
      r := fun c ↦ (comp c).r
      hr := fun c ↦ (comp c).hr
      hr3 := fun c ↦ (comp c).hr3
      hrcop := fun c ↦ (comp c).hrcop
      hpad := fun c ↦ (comp c).hpad
      i := fun c ↦ (comp c).i
      h_deg := fun c ↦ (comp c).h_deg
      hM_dvd_lev := hM_dvd_lev
      hM_dvd_base := hM_dvd_base
      C := C_fn
      C0 := C0_fn
      C0_aug := C0_aug_fn
      C_aug := C_aug_fn
      X := X_fn
      hX := hX_fn
      hA3 := hA3_fn }

/-- Every component `Y_c` of `mkS7CommonGlobalModels` has geometrically connected generic fiber
over `FractionRing M.OGlob` (via M6). -/
theorem S7CommonGlobalModels.geometricallyConnected_genericFiber
    (P : PolarizationData F) (p m_aux : ℕ) [Fact p.Prime] [NeZero m_aux] (hpm : ¬ p ∣ m_aux)
    (c : NarrowClassGroup F) :
    let M := mkS7CommonGlobalModels P p m_aux hpm
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    GeometricallyConnected (pullback.snd (M.sY c)
      (Spec.map (CommRingCat.ofHom (algebraMap M.OGlob M.KGlob)))) := by
  let M := mkS7CommonGlobalModels P p m_aux hpm
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : Countable M.OGlob := M.countable_OGlob
  have : CharZero M.OGlob := M.charZero_OGlob
  have hdiv : Nat.card (RMLevelIndex (P.t c) (M.e c)
      (M.r c ^ M.i c * (M.r c * M.r c * 1))) ∣ (M.M_glob * m_aux) :=
    (M.hM_dvd_lev c).trans (dvd_mul_right M.M_glob m_aux)
  obtain ⟨ζ', hζ'⟩ := exists_zetaLevelComplex'_in_cycAway (P.t c) (M.e c) 1 (M.r c) (M.i c)
    (M.M_glob * m_aux) (M.M_glob * m_aux) hdiv
  rw [← M.hιO_eq] at hζ'
  exact geometricallyConnected_rmMinCompactAug_genericFiber_general M.hιO ζ' hζ' (M.X c) (M.C_aug c)

end CommonGlobalModels

/-! ### 2. Single Common Unramified Completion `O_unr` / `UnramifiedPadicExt p` -/

section CommonUnramifiedSetup

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Single common global + unramified `p`-adic completion package across all narrow classes `c`. -/
structure S7CommonUnramifiedSetup (P : PolarizationData F) (p m_aux : ℕ) [Fact p.Prime]
    [NeZero m_aux] (hpm : ¬ p ∣ m_aux) : Type 2 where
  G : S7CommonGlobalModels P p m_aux hpm
  S : LocalCompletionSetup (G.M_glob * m_aux) (G.M_glob * m_aux) p G.hpD

/-- Unconditional constructor for `S7CommonUnramifiedSetup`. -/
def mkS7CommonUnramifiedSetup (P : PolarizationData F) (p m_aux : ℕ) [Fact p.Prime]
    [NeZero m_aux] (hpm : ¬ p ∣ m_aux) : S7CommonUnramifiedSetup P p m_aux hpm :=
  let G := mkS7CommonGlobalModels P p m_aux hpm
  ⟨G, mkLocalCompletionSetup (G.M_glob * m_aux) (G.M_glob * m_aux) p G.hpD⟩

/-- The single common `UnramifiedPadicExt p` whose `.O'` is definitionally `U.S.OUnr`. -/
def S7CommonUnramifiedSetup.E {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (U : S7CommonUnramifiedSetup P p m_aux hpm) :
    UnramifiedPadicExt p :=
  unramifiedPadicExtOfLocalCompletion U.G.hcopM U.S

end CommonUnramifiedSetup

end Lib.HilbertModularForms.Silliman.ConstTerm
