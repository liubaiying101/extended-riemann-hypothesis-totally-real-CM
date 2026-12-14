module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.BaseChangeProperties
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.IntegralityGeneric
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.LocalCompletionComparison
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality
public import TauCeti.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
public import TauCeti.AlgebraicGeometry.Scheme.Normal.TranscendentalSeparable
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SerreNormalityGlue
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Normality, Integrality, and `S2BaseChangePackage` on `Y_{O_unr}`

Combines `SchemeBaseChangeNormality`, `GlobalCyclotomicSetup`, `LocalCompletionComparison`,
`BaseChangeProperties`, and the integrality criteria of `IntegralityGeneric` to prove:
- `flat_toUnr`: `S.toUnr : O_glob →+* S.OUnr` is flat;
- `isNormalScheme_rmMinCompactAugBaseChange`: `Y_{O_unr}` is a normal scheme;
- `S2BaseChangePackage`: packages flatness, normality, and integrality on `Y_{O_unr}`, the
  last from geometric connectedness of the generic fiber
  (`isIntegral_pullback_of_geometricallyConnected_genericFiber`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Order Over
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

section FlatAndNormal

variable {N D p : ℕ} [NeZero D] [Fact p.Prime] {hpD : ¬ p ∣ D}
  (S : LocalCompletionSetup N D p hpD)

/-- `S.toUnr : CycAway N D →+* S.OUnr` is flat as the composite of localization and
Noetherian completion. -/
theorem LocalCompletionSetup.flat_toUnr : S.toUnr.Flat := by
  have h1 : (algebraMap (CycAway N D) S.RLoc).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S.RLoc S.𝔭.primeCompl)
  have h2 : (algebraMap S.RLoc S.OUnr).Flat :=
    RingHom.flat_algebraMap_iff.mpr (AdicCompletion.flat_of_isNoetherian (maximalIdeal S.RLoc))
  exact h1.comp h2

/-- `Y_{O_unr} := rmMinCompactAugBaseChange S.toUnr X C_aug` is a normal scheme. -/
theorem isNormalScheme_rmMinCompactAugBaseChange
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {C : RMLevelClosure P he hn hr hr1 i (cycAwayComplexHom N D (NeZero.ne D))}
    {C0 : RMAugNullClosure P he hn hr hr1 (cycAwayComplexHom N D (NeZero.ne D))}
    (X : RMConcreteFamily P he hn hr hr1 i (cycAwayComplexHom N D (NeZero.ne D)) C)
    (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    letI : IsDedekindDomain (CycAway N D) := isDedekindDomain_cycAway N D
    IsNormalScheme (rmMinCompactAugBaseChange (O_glob := CycAway N D) S.toUnr X C_aug) := by
  let : IsDomain (CycAway N D) := isDomain_cycAway N D
  let : IsDedekindDomain (CycAway N D) := isDedekindDomain_cycAway N D
  have : CharZero (CycAway N D) := charZero_cycAway N D (NeZero.ne D)
  have : IsUniversallyJapanese (CycAway N D) := isUniversallyJapanese_cycAway N D
  let : IsNoetherianRing (CycAway N D) := isNoetherianRing_cycAway N D
  let : Countable (CycAway N D) := countable_cycAway N D
  have hprop : IsProper (rmMinBase X C_aug) := (isFinite_and_isProper_rmMinCompactAug X C_aug hA3).2
  have : LocallyOfFiniteType (rmMinBase X C_aug) := inferInstance
  have : IsNormalScheme (rmMinCompactAug X C_aug) := isNormalScheme_rmMinCompactAug X C_aug
  exact isNormalScheme_pullback_dedekind_to_adicCompletion S.𝔭 S.h𝔭_ne_bot (rmMinBase X C_aug)

end FlatAndNormal

section PackagedS2

/-- Complete `S2` base-change package on `Y_{O_unr} := rmMinCompactAug ×_{Spec O_glob} Spec O_unr`
for `G : GlobalAugmentedSetup ... M m` and `S : LocalCompletionSetup (M * m) (M_T * M * m) p hpD`
(`p ∤ M_T * M * m`, `2 ≤ [F : ℚ]`), bundling `(a)`–`(c)` with zero `[IsNormalScheme X.U_ab]`. -/
structure S2BaseChangePackage {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    (G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m)
    {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    (S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD) :
    Type 2 where
  Y_unr : Scheme.{0}
  toBase_unr : Y_unr ⟶ Spec (.of S.OUnr)
  p_unr : Y_unr ⟶ rmMinCompactAug G.X G.C_aug
  U_unr : Y_unr.Opens
  L_Y_unr : InvertibleSheaf Y_unr
  hY_eq :
    letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
      isDomain_cycAway (M * m) _
    letI : IsDedekindDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
      isDedekindDomain_cycAway (M * m) _
    Y_unr = rmMinCompactAugBaseChange S.toUnr G.X G.C_aug
  h_proper : IsProper toBase_unr
  h_flat : Flat toBase_unr
  h_flat_fst : Flat p_unr
  h_ample : (LineBundleClass.mk L_Y_unr).IsAmple
  h_normal : IsNormalScheme Y_unr
  h_integral : AlgebraicGeometry.IsIntegral Y_unr
  h_codim : ∀ x ∉ U_unr, 2 ≤ Order.coheight x
  q_ab : U_unr.toScheme ⟶
    pullback (G.X.U_ab.ι ≫ G.C.scheme.hom) (Spec.map (CommRingCat.ofHom S.toUnr))
  hq_finite : IsFinite q_ab
  h_gring : ∀ x : Y_unr, IsGRing (Y_unr.presheaf.stalk x)

/-- Constructs `S2BaseChangePackage` unconditionally once geometric connectedness of the generic
fiber `Y_{Frac(O_glob)}` holds (or from any `K_glob`-rational point on `Y_{K_glob}`). -/
def mkS2BaseChangePackage {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (hr3 : 3 ≤ r) (hpad : RMHasPadding F r 1) (i : ℕ)
    (h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r))
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (hg : 2 ≤ Module.finrank ℚ F)
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    (G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m)
    {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    (S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD)
    (hgc :
      let O := OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m
      letI : IsDomain O := isDomain_cycAway (M * m) _
      letI : IsNoetherianRing O := isNoetherianRing_cycAway (M * m) _
      GeometricallyConnected (pullback.snd (rmMinCompactAugBase G.X G.C_aug)
        (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))) :
    S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S :=
  let M_T := Nat.card (RMLevelIndex P e (r * r * n))
  let D := M_T * M * m
  have hD : D ≠ 0 := NeZero.ne D
  letI : IsDomain (OGlob M_T M m) := isDomain_cycAway (M * m) D
  letI : IsDedekindDomain (OGlob M_T M m) := isDedekindDomain_cycAway (M * m) D
  have : CharZero (OGlob M_T M m) := charZero_cycAway (M * m) D hD
  have : IsUniversallyJapanese (OGlob M_T M m) := isUniversallyJapanese_cycAway (M * m) D
  letI : IsNoetherianRing (OGlob M_T M m) := isNoetherianRing_cycAway (M * m) D
  letI : Countable (OGlob M_T M m) := countable_cycAway (M * m) D
  have : IsDomain S.OUnr := inferInstance
  have : IsAdicComplete (maximalIdeal S.OUnr) S.OUnr := S.isAdicComplete_oUnr
  letI : Algebra ℤ_[p] S.OUnr := S.algebraPadicInt
  have : Module.Finite ℤ_[p] S.OUnr := S.moduleFinite_padicInt
  let Y_unr := rmMinCompactAugBaseChange S.toUnr G.X G.C_aug
  let toBase_unr := pullback.snd (rmMinBase G.X G.C_aug) (Spec.map (CommRingCat.ofHom S.toUnr))
  let p_unr := pullback.fst (rmMinBase G.X G.C_aug) (Spec.map (CommRingCat.ofHom S.toUnr))
  let U_unr := p_unr ⁻¹ᵁ rmMinOpen G.X G.C_aug
  let L_Y_unr := (InvertibleSheaf.pullback p_unr).obj (rmMinThetaLine G.X G.C_aug)
  have hprop : IsProper toBase_unr := isProper_baseChange_rmMinCompactAug S.toUnr G.X G.C_aug G.hA3
  have hflat : Flat toBase_unr := flat_baseChange_rmMinCompactAug S.toUnr G.hιO G.X G.C_aug
  have hflat_fst : Flat p_unr :=
    flat_fst_baseChange_rmMinCompactAug S.toUnr G.X G.C_aug S.flat_toUnr
  have hample : (LineBundleClass.mk L_Y_unr).IsAmple :=
    isAmple_baseChange_rmMinCompactAugThetaLine S.toUnr G.X G.C_aug G.hA3
  have hnorm : IsNormalScheme Y_unr := by
    have : LocallyOfFiniteType (rmMinBase G.X G.C_aug) :=
      have := (isFinite_and_isProper_rmMinCompactAug G.X G.C_aug G.hA3).2; inferInstance
    have : IsNormalScheme (rmMinCompactAug G.X G.C_aug) := isNormalScheme_rmMinCompactAug G.X G.C_aug
    exact isNormalScheme_pullback_dedekind_to_adicCompletion S.𝔭 S.h𝔭_ne_bot (rmMinBase G.X G.C_aug)
  have hint : AlgebraicGeometry.IsIntegral Y_unr :=
    have : LocallyOfFiniteType (rmMinBase G.X G.C_aug) :=
      have := (isFinite_and_isProper_rmMinCompactAug G.X G.C_aug G.hA3).2; inferInstance
    have : IsNormalScheme (rmMinCompactAug G.X G.C_aug) := isNormalScheme_rmMinCompactAug G.X G.C_aug
    isIntegral_pullback_of_geometricallyConnected_genericFiber S.toUnr S.toUnr_injective
      (rmMinBase G.X G.C_aug) hgc
  have hcodim : ∀ x ∉ U_unr, 2 ≤ Order.coheight x :=
    two_le_coheight_baseChange_rmMinCompactAug_boundary S.toUnr G.hιO hg G.X G.C_aug G.hA3
      S.flat_toUnr
  let ex_q := exists_finite_to_abelian_baseChange S.toUnr G.X G.C_aug G.hA3
  have hgring : ∀ x : Y_unr, IsGRing (Y_unr.presheaf.stalk x) :=
    isGRing_stalk_baseChange_padic S.toUnr p G.X G.C_aug G.hA3
  ⟨Y_unr, toBase_unr, p_unr, U_unr, L_Y_unr, rfl, hprop, hflat, hflat_fst, hample, hnorm, hint,
    hcodim, ex_q.choose, ex_q.choose_spec, hgring⟩

end PackagedS2

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
