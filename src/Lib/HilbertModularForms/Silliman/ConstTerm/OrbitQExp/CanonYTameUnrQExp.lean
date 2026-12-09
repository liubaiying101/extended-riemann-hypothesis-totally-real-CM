module

public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonTameCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameGlobalIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalChartQExpHelpers
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Function-Field `q`-Expansion Identity for `canonYTameUnrChart` (`CanonYTameUnrQExp`)

Proves `canonYTameUnrChart_qExp_Y_glob`: links `chartFuncFieldQExp (canonYTameUnrChart U hg c)` on
`prY_tame_unr U c` directly to `(canonYTamePkgCuspData U hg c).dQ.qExpK`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  New.Variety New.Variety.ThetaNull
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section CanonYTameUnrQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Abstract base-ring transport of `rmLevelTorsionFracToLat` along a ring equivalence `e : O₁ ≃+* O₂`. -/
private lemma eTFrac_comp_rmLevelTorsionFracToLat
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e0 : F}
    {he : IsOddPolChoice P p0 e0} {n r : ℕ} {hn : Odd n} {hr : Odd r} {i : ℕ}
    {R O₁ O₂ : Type} [CommRing R] [IsDomain R] [CommRing O₁] [IsDomain O₁]
    [CommRing O₂] [IsDomain O₂]
    (ι₁ : R →+* O₁) (hι₁ : Function.Injective ι₁) (e : O₁ ≃+* O₂) :
    letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i R) := isDomain_formalRingQ0
    letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i O₁) := isDomain_formalRingQ0Lat
    letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i O₂) := isDomain_formalRingQ0Lat
    let eT : RMLevelTorsionQ0LatRing P he hn hr i O₁ ≃+* RMLevelTorsionQ0LatRing P he hn hr i O₂ :=
      formalRingQ0LatRingEquiv e
    let eTFrac : FractionRing (RMLevelTorsionQ0LatRing P he hn hr i O₁) →+*
        FractionRing (RMLevelTorsionQ0LatRing P he hn hr i O₂) :=
      IsFractionRing.lift (A := RMLevelTorsionQ0LatRing P he hn hr i O₁)
        (g := (algebraMap (RMLevelTorsionQ0LatRing P he hn hr i O₂) _).comp eT.toRingHom)
        ((IsFractionRing.injective (RMLevelTorsionQ0LatRing P he hn hr i O₂) _).comp eT.injective)
    ∀ x : FractionRing (RMLevelTorsionQ0Ring P he hn hr i R),
      eTFrac (rmLevelTorsionFracToLat he hn hr i hι₁ x) =
        rmLevelTorsionFracToLat he hn hr i (fun _ _ hab ↦ hι₁ (e.injective hab) :
          Function.Injective (e.toRingHom.comp ι₁)) x := by
  intro eT eTFrac
  let _ : IsDomain (RMLevelTorsionQ0Ring P he hn hr i R) := isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i O₁) := isDomain_formalRingQ0Lat
  let _ : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i O₂) := isDomain_formalRingQ0Lat
  have hcomp_inj : Function.Injective (e.toRingHom.comp ι₁) := fun a b hab ↦ hι₁ (e.injective hab)
  have heT_val (f : RMLevelTorsionQ0Ring P he hn hr i R) :
      eT (rmLevelTorsionQ0ToLat he hn hr i ι₁ f) =
        rmLevelTorsionQ0ToLat he hn hr i (e.toRingHom.comp ι₁) f := by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν; rfl
  exact RingHom.congr_fun <| IsFractionRing.ringHom_ext
    (A := RMLevelTorsionQ0Ring P he hn hr i R)
    (f1 := eTFrac.comp (rmLevelTorsionFracToLat he hn hr i hι₁))
    (f2 := rmLevelTorsionFracToLat he hn hr i hcomp_inj) fun f ↦ by
    dsimp only [RingHom.comp_apply, rmLevelTorsionFracToLat, eTFrac]
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, IsFractionRing.lift_algebraMap,
      RingHom.comp_apply, IsFractionRing.lift_algebraMap, RingHom.comp_apply]
    exact congrArg (algebraMap (RMLevelTorsionQ0LatRing P he hn hr i O₂) _) (heT_val f)

/-- Abstract function-field `q`-expansion identity for `canonPkgChart pkg hpb cd`. -/
private lemma canonPkgChart_qExp_eq
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e0 : F}
    {he : IsOddPolChoice P p0 e0} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e0 (r * r * n)) i r (rmThetaRank P e0 n r)}
    [Fintype (RMLevelIndex P e0 (r * r * n))]
    [Fintype (RMLevelIndex P e0 (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e0 (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e0 (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e0 (r * r * n)) * M * m) p hpD}
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m) := isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug) (Spec.map (CommRingCat.ofHom S.toUnr)))
    {ζ₁ : (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m)ˣ}
    {hζ₁ : G.ιO ζ₁ = zetaLevelTorsionComplex P e0 n r i}
    {ζ_T : (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m)ˣ}
    {hζ_T : G.ιO ζ_T = zetaLevelComplex P e0 n r}
    (cd : CanonPkgStandardCuspData pkg ζ₁ hζ₁ ζ_T hζ_T)
    [IsDominant pkg.p_unr]
    (ψ₂ :
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
      letI := isIntegral_rmMinCompactAug G.X G.C_aug
      letI := isIntegral_rmAugLevelClosure G.X G.C_aug
      (rmMinCompactAug G.X G.C_aug).functionField ⟶ G.C_aug.scheme.left.functionField)
    (hψ₂ :
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
      letI := isIntegral_rmMinCompactAug G.X G.C_aug
      letI := isIntegral_rmAugLevelClosure G.X G.C_aug
      Spec.map ψ₂ ≫ (rmMinCompactAug G.X G.C_aug).fromSpecStalk (genericPoint _) =
        (rmAugMinCompactData G.X G.C_aug).genMap.toNormalization) :
    letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m) := isDomain_cycAway (M * m) _
    letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
    letI : IsAdicComplete (maximalIdeal S.OUnr) S.OUnr := S.isAdicComplete_oUnr
    letI : AlgebraicGeometry.IsIntegral pkg.Y_unr := pkg.h_integral
    letI : IsLocallyNoetherian pkg.Y_unr :=
      have : IsProper pkg.toBase_unr := pkg.h_proper
      LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
    letI := isIntegral_rmMinCompactAug G.X G.C_aug
    letI := isIntegral_rmAugLevelClosure G.X G.C_aug
    letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m)) :=
      isDomain_formalRingQ0
    letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) := isDomain_formalRingQ0Lat
    ∀ z : (rmMinCompactAug G.X G.C_aug).functionField,
      chartFuncFieldQExp (canonPkgChart pkg hpb cd) ((dominantFunctionFieldMap pkg.p_unr).hom z) =
        rmLevelTorsionFracToLat he hn hr i S.toUnr_injective (cd.dQ.qExpK (ψ₂.hom z)) := by
  let _ : IsDomain (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m) := isDomain_cycAway (M * m) _
  let _ : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
  let _ : TauCeti.Ring.IsUniversallyJapanese (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m) :=
    isUniversallyJapanese_cycAway (M * m) _
  let _ : IsAdicComplete (maximalIdeal S.OUnr) S.OUnr := S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral pkg.Y_unr := pkg.h_integral
  have _ : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let _ : AlgebraicGeometry.IsIntegral (rmMinCompactAug G.X G.C_aug) := isIntegral_rmMinCompactAug G.X G.C_aug
  let _ : AlgebraicGeometry.IsIntegral G.C_aug.scheme.left := isIntegral_rmAugLevelClosure G.X G.C_aug
  let _ : IsDomain (RMLevelTorsionQ0Ring P he hn hr i (OGlob (Nat.card (RMLevelIndex P e0 (r * r * n))) M m)) :=
    isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) := isDomain_formalRingQ0Lat
  have hfin : IsFinite (rmMinCompactAugToNull G.X G.C_aug) := (isFinite_and_isProper_rmMinCompactAug G.X G.C_aug G.hA3).1
  let V₀ := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
  have hV₀ : IsAffineOpen V₀ := Classical.choose ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
  let W₀ := (rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ V₀
  have hW₀ : IsAffineOpen W₀ := hV₀.preimage _
  let _ : Nonempty W₀ := ⟨⟨pkg.p_unr cd.d.c, cd.d.hc_mem⟩⟩
  let _ : Nonempty (canonPkgChart pkg hpb cd).W := ⟨⟨cd.d.c, cd.d.hc_mem⟩⟩
  let _ : Algebra Γ(rmMinCompactAug G.X G.C_aug, W₀) (rmMinCompactAug G.X G.C_aug).functionField :=
    ((rmMinCompactAug G.X G.C_aug).germToFunctionField W₀).hom.toAlgebra
  have _ : IsFractionRing Γ(rmMinCompactAug G.X G.C_aug, W₀) (rmMinCompactAug G.X G.C_aug).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ W₀ hW₀
  let L : (rmMinCompactAug G.X G.C_aug).functionField →+* FractionRing (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) :=
    (chartFuncFieldQExp (canonPkgChart pkg hpb cd)).comp (dominantFunctionFieldMap pkg.p_unr).hom
  let R : (rmMinCompactAug G.X G.C_aug).functionField →+* FractionRing (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) :=
    (rmLevelTorsionFracToLat he hn hr i S.toUnr_injective).comp (cd.dQ.qExpK.comp ψ₂.hom)
  exact RingHom.congr_fun <| IsFractionRing.ringHom_ext (A := Γ(rmMinCompactAug G.X G.C_aug, W₀))
    (f1 := L) (f2 := R) fun x₀ ↦ by
    dsimp only [L, R, RingHom.comp_apply]
    have hgerm : (dominantFunctionFieldMap pkg.p_unr).hom
          (((rmMinCompactAug G.X G.C_aug).germToFunctionField W₀).hom x₀) =
        (pkg.Y_unr.germToFunctionField (canonPkgChart pkg hpb cd).W).hom (pkg.p_unr.app W₀ x₀) :=
      ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap pkg.p_unr W₀) x₀
    change chartFuncFieldQExp (canonPkgChart pkg hpb cd)
        ((dominantFunctionFieldMap pkg.p_unr).hom (((rmMinCompactAug G.X G.C_aug).germToFunctionField W₀).hom x₀)) =
      rmLevelTorsionFracToLat he hn hr i S.toUnr_injective
        (cd.dQ.qExpK (ψ₂.hom (((rmMinCompactAug G.X G.C_aug).germToFunctionField W₀).hom x₀)))
    rw [hgerm, chartFuncFieldQExp_germ (canonPkgChart pkg hpb cd) (pkg.p_unr.app W₀ x₀),
      ← genMapAppPreimageEquivAny_eq_germ G.X G.C_aug hfin ψ₂ hψ₂ x₀, ← cd.hφ_qExpK x₀]; rfl

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Main function-field `q`-expansion identity for `canonYTameUnrChart U hg c` on `prY_tame_unr`. -/
theorem canonYTameUnrChart_qExp_Y_glob (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
    letI : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
    letI : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isUniversallyJapanese_cycAway (U.G.M_glob * m_aux) (tameD U c)
    letI : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr)
        (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsLocallyNoetherian (Y_tame_unr U c) :=
      have : IsProper (sY_tame_unr U c) := isProper_sY_tame_unr U c
      LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
    letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
    letI : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
    letI : AlgebraicGeometry.IsIntegral (tameGlobalSetupOfSetup U c).C_aug.scheme.left :=
      isIntegral_rmAugLevelClosure (tameGlobalSetupOfSetup U c).X (tameGlobalSetupOfSetup U c).C_aug
    letI : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
    letI : IsDominant (canonYTameGlobalIso U c).eCaug.hom :=
      isDominant_of_iso (canonYTameGlobalIso U c).eCaug
    letI : IsDomain (RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
        (OGlob (tameMT U c) U.G.M_glob m_aux)) := isDomain_formalRingQ0
    letI : IsDomain (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr) :=
      isDomain_formalRingQ0Lat
    let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
    let ιO_to_U : OGlob (tameMT U c) U.G.M_glob m_aux →+* U.S.OUnr :=
      eUnr.symm.toRingHom.comp (tameLocalSetupOfSetup U c).toUnr
    have hι_inj : Function.Injective ιO_to_U :=
      eUnr.symm.injective.comp (tameLocalSetupOfSetup U c).toUnr_injective
    ∀ y : (U.G.Y c).functionField,
      chartFuncFieldQExp (canonYTameUnrChart U hg c)
          ((dominantFunctionFieldMap (prY_tame_unr U c)).hom y) =
        rmLevelTorsionFracToLat (U.G.he c) odd_one (U.G.hr c) (U.G.i c) hι_inj
          ((canonYTamePkgCuspData U hg c).dQ.qExpK
            ((dominantFunctionFieldMap (canonYTameGlobalIso U c).eCaug.hom).hom
              ((ψ_Y_to_C_aug U.G c).hom y))) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let Sc := tameLocalSetupOfSetup U c
  let _ : IsAdicComplete (maximalIdeal Sc.OUnr) Sc.OUnr := Sc.isAdicComplete_oUnr
  let Gc := tameGlobalSetupOfSetup U c; let pkg := tamePkgOfSetup U hg c
  let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) := isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) := isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isUniversallyJapanese_cycAway (U.G.M_glob * m_aux) (tameD U c)
  have _ : IsLocallyNoetherian pkg.Y_unr :=
    have : IsProper pkg.toBase_unr := pkg.h_proper
    LocallyOfFiniteType.isLocallyNoetherian pkg.toBase_unr
  let iso := canonYTameGlobalIso U c; let cd := canonYTamePkgCuspData U hg c
  let D_pkg := canonYTamePkgChart U hg c
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let D_pkg_U := canonYTamePkgChartU U hg c
  let eY_unr := canonYTameUnrIso U hg c iso
  let _ : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  have _ : IsLocallyNoetherian (Y_tame_unr U c) :=
    have : IsProper (sY_tame_unr U c) := isProper_sY_tame_unr U c
    LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
  let _ : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let _ : AlgebraicGeometry.IsIntegral pkg.Y_unr := pkg.h_integral
  let _ : AlgebraicGeometry.IsIntegral (rmMinCompactAug Gc.X Gc.C_aug) := isIntegral_rmMinCompactAug Gc.X Gc.C_aug
  let _ : AlgebraicGeometry.IsIntegral Gc.C_aug.scheme.left := isIntegral_rmAugLevelClosure Gc.X Gc.C_aug
  let _ : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
  have _ : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  have _ : IsDominant iso.eCaug.hom := isDominant_of_iso iso.eCaug
  have _ : IsDominant iso.eY.hom := isDominant_of_iso iso.eY
  have _ : IsDominant iso.eY.inv := isDominant_of_iso iso.eY.symm
  have _ : IsDominant eY_unr.hom := isDominant_of_iso eY_unr
  have _ : IsDominant eY_unr.inv := isDominant_of_iso eY_unr.symm
  have _ : IsDominant pkg.p_unr := by
    have hcomp : pkg.p_unr = eY_unr.hom ≫ prY_tame_unr U c ≫ iso.eY.inv := by
      rw [← Category.assoc, canonYTameUnrIso_hom_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have _ : IsDominant (prY_tame_unr U c ≫ iso.eY.inv) := inferInstance
    rw [hcomp]; infer_instance
  let _ : IsDomain (RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
      (OGlob (tameMT U c) U.G.M_glob m_aux)) := isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) Sc.OUnr) :=
    isDomain_formalRingQ0Lat
  let _ : IsDomain (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr) :=
    isDomain_formalRingQ0Lat
  let ψ₂ : (rmMinCompactAug Gc.X Gc.C_aug).functionField ⟶ Gc.C_aug.scheme.left.functionField :=
    dominantFunctionFieldMap iso.eY.inv ≫ ψ_Y_to_C_aug U.G c ≫ dominantFunctionFieldMap iso.eCaug.hom
  have hcongr : ∀ {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y]
      {f g : X ⟶ Y} [IsDominant f] [IsDominant g], f = g →
      dominantFunctionFieldMap f = dominantFunctionFieldMap g := by rintro _ _ _ _ f _ _ _ rfl; rfl
  have hψ₂_spec : Spec.map ψ₂ ≫ (rmMinCompactAug Gc.X Gc.C_aug).fromSpecStalk (genericPoint _) =
      (rmAugMinCompactData Gc.X Gc.C_aug).genMap.toNormalization := by
    have heY_gen : (rmAugMinCompactData Gc.X Gc.C_aug).genMap.toNormalization ≫ iso.eY.hom =
        Spec.map (dominantFunctionFieldMap iso.eCaug.hom) ≫
          (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).genMap.toNormalization :=
      iso.heY_gen.trans (by congr 2)
    have hstep1 : Spec.map ψ₂ ≫ (rmMinCompactAug Gc.X Gc.C_aug).fromSpecStalk (genericPoint _) =
        Spec.map (dominantFunctionFieldMap iso.eCaug.hom) ≫
          (Spec.map (ψ_Y_to_C_aug U.G c) ≫ (U.G.Y c).fromSpecStalk (genericPoint _)) ≫ iso.eY.inv := by
      dsimp only [ψ₂]
      rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
        specMap_dominantFunctionFieldMap_comp_fromSpecStalk, Category.assoc]
    have hstep2 : (Spec.map (dominantFunctionFieldMap iso.eCaug.hom) ≫
          (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).genMap.toNormalization) ≫ iso.eY.inv =
        (rmAugMinCompactData Gc.X Gc.C_aug).genMap.toNormalization :=
      (congrArg (· ≫ iso.eY.inv) heY_gen.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) iso.eY.hom_inv_id).trans (Category.comp_id _)))
    have hstep1' : Spec.map (dominantFunctionFieldMap iso.eCaug.hom) ≫
          (Spec.map (ψ_Y_to_C_aug U.G c) ≫ (U.G.Y c).fromSpecStalk (genericPoint _)) ≫ iso.eY.inv =
        (Spec.map (dominantFunctionFieldMap iso.eCaug.hom) ≫
          (rmAugMinCompactData (U.G.X c) (U.G.C_aug c)).genMap.toNormalization) ≫ iso.eY.inv :=
      (congrArg (fun f ↦ Spec.map (dominantFunctionFieldMap iso.eCaug.hom) ≫ f ≫ iso.eY.inv)
        (ψ_Y_to_C_aug_spec U.G c)).trans (Category.assoc _ _ _).symm
    exact hstep1.trans (hstep1'.trans hstep2)
  intro _ ιO_to_U hι_inj y
  have hcomp_dom : (dominantFunctionFieldMap (prY_tame_unr U c)).hom y =
      (dominantFunctionFieldMap eY_unr.inv).hom
        ((dominantFunctionFieldMap pkg.p_unr).hom ((dominantFunctionFieldMap iso.eY.hom).hom y)) := by
    have hm : eY_unr.inv ≫ pkg.p_unr ≫ iso.eY.hom = prY_tame_unr U c := by
      rw [← canonYTameUnrIso_hom_fst U hg c iso, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have _ : IsDominant (pkg.p_unr ≫ iso.eY.hom) := inferInstance
    have hcomp_eq : dominantFunctionFieldMap (prY_tame_unr U c) =
        dominantFunctionFieldMap iso.eY.hom ≫ dominantFunctionFieldMap pkg.p_unr ≫
          dominantFunctionFieldMap eY_unr.inv := by
      rw [← hcongr hm, dominantFunctionFieldMap_comp, dominantFunctionFieldMap_comp, Category.assoc]
    exact ConcreteCategory.congr_hom hcomp_eq y
  have hy_id : (dominantFunctionFieldMap iso.eY.inv).hom ((dominantFunctionFieldMap iso.eY.hom).hom y) = y := by
    rw [← ConcreteCategory.comp_apply, ← dominantFunctionFieldMap_comp, hcongr iso.eY.inv_hom_id,
      dominantFunctionFieldMap_id]; rfl
  have h1 := chartFuncFieldQExp_chartOfIso D_pkg_U eY_unr (canonYTameUnrIso_hom_snd U hg c iso)
    ((dominantFunctionFieldMap pkg.p_unr).hom ((dominantFunctionFieldMap iso.eY.hom).hom y))
  have h2 := chartFuncFieldQExp_chartMapBaseRing (canonPkgChart pkg (IsPullback.of_hasPullback _ _) cd)
    eUnr.symm (by rw [RingEquiv.symm_symm])
    ((dominantFunctionFieldMap pkg.p_unr).hom ((dominantFunctionFieldMap iso.eY.hom).hom y))
  have hpkg := canonPkgChart_qExp_eq pkg (IsPullback.of_hasPullback _ _) cd ψ₂ hψ₂_spec
    ((dominantFunctionFieldMap iso.eY.hom).hom y)
  have heT := eTFrac_comp_rmLevelTorsionFracToLat (P := P.t c) (he := U.G.he c) (hn := odd_one)
    (hr := U.G.hr c) (i := U.G.i c) Sc.toUnr Sc.toUnr_injective eUnr.symm
    (cd.dQ.qExpK (ψ₂.hom ((dominantFunctionFieldMap iso.eY.hom).hom y)))
  have h2' : chartFuncFieldQExp D_pkg_U
        ((dominantFunctionFieldMap pkg.p_unr).hom ((dominantFunctionFieldMap iso.eY.hom).hom y)) =
      rmLevelTorsionFracToLat (U.G.he c) odd_one (U.G.hr c) (U.G.i c) hι_inj
        (cd.dQ.qExpK (ψ₂.hom ((dominantFunctionFieldMap iso.eY.hom).hom y))) :=
    h2.trans ((congrArg _ hpkg).trans heT)
  exact (congrArg (chartFuncFieldQExp (canonYTameUnrChart U hg c)) hcomp_dom).trans
    (h1.trans (h2'.trans (by
      change rmLevelTorsionFracToLat _ _ _ _ hι_inj (cd.dQ.qExpK ((dominantFunctionFieldMap iso.eCaug.hom).hom
        ((ψ_Y_to_C_aug U.G c).hom ((dominantFunctionFieldMap iso.eY.inv).hom ((dominantFunctionFieldMap iso.eY.hom).hom y))))) = _
      rw [hy_id])))

end CanonYTameUnrQExp

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
