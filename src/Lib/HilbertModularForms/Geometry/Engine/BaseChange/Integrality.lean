module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.BaseChangeProperties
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

Combines `SchemeBaseChangeNormality`, `GlobalCyclotomicSetup`, `LocalCompletionComparison`, and
`BaseChangeProperties` to prove:
- `flat_toUnr`: `S.toUnr : O_glob →+* S.OUnr` is flat;
- `isNormalScheme_rmMinCompactAugBaseChange`: `Y_{O_unr}` is a normal scheme;
- `isIntegral_of_flat_of_isNormalScheme_of_irreducible_genericFiber`: flatness + normality +
  irreducible generic fiber over a domain implies `AlgebraicGeometry.IsIntegral`;
- `isIntegral_pullback_of_geometricallyConnected_genericFiber` & `of_section_genericFiber`:
  geometric connectedness (or a `K_glob`-rational point) of the generic fiber yields
  `IsIntegral Y_{O_unr}`;
- `S2BaseChangePackage`: packages flatness, normality, and integrality on `Y_{O_unr}`.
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

section GeneralIntegrality

private lemma range_specFractionRing {O : Type} [CommRing O] [IsDomain O] :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) =
      {genericPoint (Spec (.of O))} := by
  ext y
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨q, rfl⟩
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap O (FractionRing O)) q.asIdeal = ⊥
    rw [eq_bot_iff]
    intro a ha
    have h0 : algebraMap O (FractionRing O) a = 0 := by
      have hq0 : q.asIdeal = ⊥ := (Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top
      change algebraMap O (FractionRing O) a ∈ q.asIdeal at ha
      rwa [hq0, Ideal.mem_bot] at ha
    exact (IsFractionRing.injective O (FractionRing O)) (h0.trans (map_zero _).symm)
  · intro hy
    subst hy
    refine ⟨genericPoint (Spec (.of (FractionRing O))), ?_⟩
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap O (FractionRing O)) ⊥ = ⊥
    rw [eq_bot_iff]
    intro a ha
    exact (IsFractionRing.injective O (FractionRing O)) ((Ideal.mem_bot.mp ha).trans (map_zero _).symm)

/-- A flat normal scheme over an integral domain with irreducible generic fiber is integral. -/
theorem isIntegral_of_flat_of_isNormalScheme_of_irreducible_genericFiber
    {Y : Scheme.{0}} {O : Type} [CommRing O] [IsDomain O]
    (toBase : Y ⟶ Spec (.of O)) [Flat toBase] [IsNormalScheme Y]
    (hgen : IrreducibleSpace
      ((pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :
        Scheme.{0}))) :
    AlgebraicGeometry.IsIntegral Y := by
  let ιK := Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))
  let pK := pullback.fst toBase ιK
  have hdense : Dense (Set.range pK) := by
    rw [dense_iff_inter_open]
    intro U hU_open hU_ne
    obtain ⟨x, hxU⟩ := hU_ne
    have hgen_map : GeneralizingMap toBase := Flat.generalizingMap toBase
    have hspec : genericPoint (Spec (.of O)) ⤳ toBase x := genericPoint_specializes (toBase x)
    obtain ⟨y, hyx, hy_eq⟩ := hgen_map hspec
    have hyU : y ∈ U := hyx.mem_open hU_open hxU
    have hy_rng : y ∈ Set.range pK := by
      rw [Scheme.Pullback.range_fst, range_specFractionRing]
      exact hy_eq
    exact ⟨y, hyU, hy_rng⟩
  have h_irred : IrreducibleSpace Y := by
    have hirr_rng : IsIrreducible (Set.range pK) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image pK pK.continuous.continuousOn
    have hirr_univ : IsIrreducible (Set.univ : Set Y) :=
      hdense.closure_eq ▸ hirr_rng.closure
    exact @IrreducibleSpace.mk Y _ ⟨hirr_univ.isPreirreducible⟩ ⟨hirr_univ.nonempty.some⟩
  have h_red : IsReduced Y := IsNormalScheme.isReduced Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

/-- Geometric connectedness of the generic fiber `Y_K` over `K = FractionRing O` (`CharZero K`)
yields `AlgebraicGeometry.IsIntegral` on any flat normal base change `Y_{O_unr}`. -/
theorem isIntegral_pullback_of_geometricallyConnected_genericFiber
    {O O_unr : Type} [CommRing O] [IsDomain O] [CharZero O]
    [CommRing O_unr] [IsDomain O_unr] (φ : O →+* O_unr) (hφ : Function.Injective φ)
    {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O))
    [Flat (pullback.snd toBase (Spec.map (CommRingCat.ofHom φ)))]
    [IsNormalScheme Y] [IsNormalScheme (pullback toBase (Spec.map (CommRingCat.ofHom φ)))]
    [LocallyOfFiniteType toBase]
    (hgc : GeometricallyConnected
      (pullback.snd toBase (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))) :
    AlgebraicGeometry.IsIntegral (pullback toBase (Spec.map (CommRingCat.ofHom φ))) := by
  let Y_unr : Scheme.{0} := pullback toBase (Spec.map (CommRingCat.ofHom φ))
  let toBase_unr : Y_unr ⟶ Spec (.of O_unr) := pullback.snd toBase (Spec.map (CommRingCat.ofHom φ))
  let K := FractionRing O
  let K_unr := FractionRing O_unr
  let hinj_comp : Function.Injective ((algebraMap O_unr K_unr).comp φ) :=
    (IsFractionRing.injective O_unr K_unr).comp hφ
  let φK : K →+* K_unr := IsFractionRing.lift hinj_comp
  let fK := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let fK_unr := Spec.map (CommRingCat.ofHom (algebraMap O_unr K_unr))
  let gK := Spec.map (CommRingCat.ofHom φK)
  let Y_K := pullback toBase fK
  let Y_K_unr := pullback toBase_unr fK_unr
  let Y_K_unr' := pullback (pullback.snd toBase fK) gK
  have hfac : fK_unr ≫ Spec.map (CommRingCat.ofHom φ) = gK ≫ fK := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext x
    change algebraMap O_unr K_unr (φ x) = φK (algebraMap O K x)
    exact (IsFractionRing.lift_algebraMap hinj_comp x).symm
  let e1 : Y_K_unr ≅ pullback toBase (fK_unr ≫ Spec.map (CommRingCat.ofHom φ)) :=
    pullbackLeftPullbackSndIso toBase (Spec.map (CommRingCat.ofHom φ)) fK_unr
  let e2 : pullback toBase (fK_unr ≫ Spec.map (CommRingCat.ofHom φ)) ≅ pullback toBase (gK ≫ fK) :=
    pullback.congrHom rfl hfac
  let e3 : pullback toBase (gK ≫ fK) ≅ Y_K_unr' :=
    (pullbackLeftPullbackSndIso toBase fK gK).symm
  let e : Y_K_unr ≅ Y_K_unr' := e1 ≪≫ e2 ≪≫ e3
  let _ : Algebra K K_unr := φK.toAlgebra
  have _ : CharZero K := IsFractionRing.charZero O
  have _ : PerfectField K := @PerfectField.ofCharZero K _ inferInstance
  have _ : Algebra.IsTranscendentalSeparable K K_unr := inferInstance
  have hnorm_K : IsNormalScheme Y_K := isNormalScheme_pullback_localization O⁰ toBase
  have hnorm_unr' : IsNormalScheme Y_K_unr' :=
    isNormalScheme_pullback_of_isTranscendentalSeparable (pullback.snd toBase fK)
  have hconn_unr' : ConnectedSpace Y_K_unr' :=
    hgc.geometrically_connectedSpace gK (pullback.fst _ _) (pullback.snd _ _)
      (IsPullback.of_hasPullback (pullback.snd toBase fK) gK)
  have _ : LocallyOfFiniteType (pullback.snd (pullback.snd toBase fK) gK) := inferInstance
  have _ : IsLocallyNoetherian Y_K_unr' :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd (pullback.snd toBase fK) gK)
  have hirr_unr' : IrreducibleSpace Y_K_unr' :=
    irreducibleSpace_of_connected_of_isDomain_stalk Y_K_unr' fun x ↦
      (isNormalScheme_iff_forall_stalk.mp hnorm_unr' x).1
  have hirr_unr : IrreducibleSpace Y_K_unr := by
    have h_univ : IsIrreducible (Set.univ : Set Y_K_unr) := by
      have him := (IrreducibleSpace.isIrreducible_univ Y_K_unr').image
        (e.inv : Y_K_unr' → Y_K_unr) e.inv.continuous.continuousOn
      have hrng : e.inv '' Set.univ = (Set.univ : Set Y_K_unr) := by
        ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.hom x, trivial, ?_⟩⟩
        change (e.hom ≫ e.inv) x = x; simp
      exact hrng ▸ him
    exact @IrreducibleSpace.mk Y_K_unr _ ⟨h_univ.isPreirreducible⟩ ⟨h_univ.nonempty.some⟩
  exact isIntegral_of_flat_of_isNormalScheme_of_irreducible_genericFiber toBase_unr hirr_unr

/-- A `FractionRing O`-rational point on the connected generic fiber `Y_K` gives
`AlgebraicGeometry.IsIntegral Y_{O_unr}`. -/
theorem isIntegral_pullback_of_section_genericFiber
    {O O_unr : Type} [CommRing O] [IsDomain O] [CharZero O]
    [CommRing O_unr] [IsDomain O_unr] (φ : O →+* O_unr) (hφ : Function.Injective φ)
    {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O))
    [Flat (pullback.snd toBase (Spec.map (CommRingCat.ofHom φ)))]
    [IsNormalScheme Y] [IsNormalScheme (pullback toBase (Spec.map (CommRingCat.ofHom φ)))]
    [LocallyOfFiniteType toBase]
    (hconn : ConnectedSpace
      ((pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))) :
        Scheme.{0})))
    {s : Spec (.of (FractionRing O)) ⟶
      pullback toBase (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))}
    (hs : s ≫ pullback.snd toBase _ = 𝟙 _) :
    AlgebraicGeometry.IsIntegral (pullback toBase (Spec.map (CommRingCat.ofHom φ))) :=
  isIntegral_pullback_of_geometricallyConnected_genericFiber φ hφ toBase
    (TauCeti.geometricallyConnected_of_section hs)

end GeneralIntegrality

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
