module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TameOrbitBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.UnramCuspTate
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonAugLevelQExp
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Canonical Standard-`∞` `FormalCuspChartData` on Unramified Tame Covers

Companion to `CuspBridge.standardCuspChart_Y_tame_unr`:
1. `exists_canonRmMinCompactAugSectionHom_to_dvr`: lifts `CanonRmAugLevelQExpData` to an injective
   section hom `Γ(rmMinCompactAug, ν⁻¹ V₀) →+* RMLevelTorsionQ0LatRing ... R_dvr` compatible with `q`-expansions.
2. `CanonPkgStandardCuspData`: pairs `PkgStandardCuspData pkg` with `CanonRmAugLevelQExpData` and
   `q`-expansion compatibility.
3. `canonPkgChart` and `ringKrullDim_stalk_le_canonPkgChart`: builds the standard-`∞`
   `FormalCuspChartData` on `pkg.Y_unr` and its Krull-dimension bound, linking `chart.φ` directly
   to `CanonRmAugLevelQExpData` on `(U.G.C_aug c).scheme.left`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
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
  New New.LineBundle New.ProjSpace New.Variety New.Variety.ThetaNull
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section CanonDVRSectionHom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Map `RMLevelTorsionQ0Ring ... O →+* RMLevelTorsionQ0LatRing ... R_dvr` along `ι_dvr`. -/
def rmLevelTorsionQ0ToLat {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    {O R_dvr : Type} [CommRing O] [CommRing R_dvr] (ι_dvr : O →+* R_dvr) :
    RMLevelTorsionQ0Ring P he hn hr i O →+* RMLevelTorsionQ0LatRing P he hn hr i R_dvr :=
  (rmLevelTorsionQ0EquivLat P he hn hr i R_dvr).toRingHom.comp (formalRingQ0Map _ _ _ ι_dvr)

lemma rmLevelTorsionQ0ToLat_injective {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    {O R_dvr : Type} [CommRing O] [CommRing R_dvr] {ι_dvr : O →+* R_dvr}
    (hι : Function.Injective ι_dvr) :
    Function.Injective (rmLevelTorsionQ0ToLat he hn hr i ι_dvr) := fun _ _ hab ↦ by
  apply Subtype.ext; apply FormalQSeries.ext; funext ν
  exact hι (congrArg (fun f : RMLevelTorsionQ0LatRing P he hn hr i R_dvr ↦ f.1.1.coeff ν) hab)

/-- Induced fraction-field embedding `Frac(RMLevelTorsionQ0Ring ... O) →+* Frac(RMLevelTorsionQ0LatRing ... R_dvr)`. -/
def rmLevelTorsionFracToLat {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    {O R_dvr : Type} [CommRing O] [IsDomain O] [CommRing R_dvr] [IsDomain R_dvr]
    {ι_dvr : O →+* R_dvr} (hι : Function.Injective ι_dvr) :
    letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i O) := isDomain_formalRingQ0
    letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) := isDomain_formalRingQ0Lat
    FractionRing (RMLevelTorsionQ0Ring P he hn hr i O) →+*
      FractionRing (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) :=
  letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i O) := isDomain_formalRingQ0
  letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) := isDomain_formalRingQ0Lat
  IsFractionRing.lift
    (g := (algebraMap (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) _).comp
      (rmLevelTorsionQ0ToLat he hn hr i ι_dvr))
    ((IsFractionRing.injective (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) _).comp
      (rmLevelTorsionQ0ToLat_injective he hn hr i hι))

/-- Transparent DVR section lift exposing `hφ_qExpK` against `dQ.qExpK`. -/
theorem exists_canonRmMinCompactAugSectionHom_to_dvr
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {ιO : O →+* ℂ} {hιO : Function.Injective ιO}
    {ζ₁ : Oˣ} {hζ₁ : ιO ζ₁ = zetaLevelTorsionComplex P e n r i}
    {ζ_T : Oˣ} {hζ_T : ιO ζ_T = zetaLevelComplex P e n r}
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {C_aug : RMAugLevelClosure C C0}
    (dQ : CanonRmAugLevelQExpData hιO ζ₁ hζ₁ ζ_T hζ_T X C_aug)
    {R_dvr : Type} [CommRing R_dvr] [IsDomain R_dvr] [IsDiscreteValuationRing R_dvr]
    (ι_dvr : O →+* R_dvr) (hι_dvr : Function.Injective ι_dvr) :
    letI : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
    letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i O) := isDomain_formalRingQ0
    letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) := isDomain_formalRingQ0Lat
    let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
    let hV₀ : IsAffineOpen V₀ :=
      Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
    ∃ φ : Γ(rmMinCompactAug X C_aug, (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ V₀) →+*
        RMLevelTorsionQ0LatRing P he hn hr i R_dvr,
      Function.Injective φ ∧
      (∀ b : Γ(C0.scheme.left, V₀),
        φ ((rmMinCompactAugToNull X C_aug).app V₀ b) =
          rmAugToTorsionQ0Lat P he hn hr i R_dvr
            (formalRingQ0Map _ _ _ ι_dvr (rmAugNullChartToFormalRingQ0 hιO ζ_T hζ_T C0 b))) ∧
      (∀ x : Γ(rmMinCompactAug X C_aug, (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ V₀),
        algebraMap (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) _ (φ x) =
          rmLevelTorsionFracToLat he hn hr i hι_dvr
            (dQ.qExpK (genMapAppPreimageEquivAny X C_aug
              (((rmAugMinCompactData X C_aug).genMap.normalizationObjIso hV₀).hom x).1))) := by
  let _ : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
  let _ : IsDomain (RMLevelTorsionQ0Ring P he hn hr i O) := isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) := isDomain_formalRingQ0Lat
  let _ : IsIntegrallyClosed (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let mapK := rmLevelTorsionFracToLat he hn hr i hι_dvr
  let qExpK_dvr := mapK.comp dQ.qExpK
  let D := rmAugMinCompactData X C_aug
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  let hV₀ : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0))
  let _ : IsLocallyNoetherian D.X_up.left := LocallyOfFiniteType.isLocallyNoetherian D.X_up.hom
  let _ : Algebra Γ(C0.scheme.left, V₀)
      Γ(Spec C_aug.scheme.left.functionField, D.genMap ⁻¹ᵁ V₀) := (D.genMap.app V₀).hom.toAlgebra
  let φ_C0 : Γ(C0.scheme.left, V₀) →+* RMLevelTorsionQ0LatRing P he hn hr i R_dvr :=
    (rmAugToTorsionQ0Lat P he hn hr i R_dvr).comp
      ((formalRingQ0Map _ _ _ ι_dvr).comp (rmAugNullChartToFormalRingQ0 hιO ζ_T hζ_T C0))
  have hmap_comm (f : FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
      (rmAugCuspUnitSubgroup_le_totPos P e n r) O) :
      rmLevelTorsionQ0ToLat he hn hr i ι_dvr (rmAugToTorsionQ0 P he hn hr i O f) =
        rmAugToTorsionQ0Lat P he hn hr i R_dvr (formalRingQ0Map _ _ _ ι_dvr f) := by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change ι_dvr (formalQSeriesOfLe _ O f.1 |>.coeff ν) =
      (formalQSeriesOfLe _ R_dvr (TateCuspData.mapFormalQSeries ι_dvr f.1)).coeff ν
    dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases hmem : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left hmem, dite_eq_left hmem]; rfl
    · rw [dite_eq_right hmem, dite_eq_right hmem, map_zero]
  have hcomp (b : Γ(C0.scheme.left, V₀)) :
      qExpK_dvr (genMapAppPreimageEquivAny X C_aug (D.genMap.app V₀ b)) = algebraMap _ _ (φ_C0 b) := by
    rw [genMapAppPreimageEquivAny_comp_app X C_aug b]
    change mapK (dQ.qExpK (augC0ToFuncFieldAny X C_aug b)) = _
    rw [dQ.hqExpK_C0 b]
    dsimp only [mapK, rmLevelTorsionFracToLat]
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, hmap_comm]; rfl
  let φ : Γ(rmMinCompactAug X C_aug, (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ V₀) →+*
      RMLevelTorsionQ0LatRing P he hn hr i R_dvr :=
    (liftIntegralClosureHom φ_C0 (qExpK_dvr.comp (genMapAppPreimageEquivAny X C_aug).toRingHom) hcomp).comp
      (D.genMap.normalizationObjIso hV₀).hom.hom
  have hspec (x : Γ(rmMinCompactAug X C_aug, (rmMinCompactAugToNull X C_aug) ⁻¹ᵁ V₀)) :
      algebraMap (RMLevelTorsionQ0LatRing P he hn hr i R_dvr) _ (φ x) =
        qExpK_dvr (genMapAppPreimageEquivAny X C_aug ((D.genMap.normalizationObjIso hV₀).hom x).1) :=
    liftIntegralClosureHom_spec φ_C0 (qExpK_dvr.comp (genMapAppPreimageEquivAny X C_aug).toRingHom) hcomp
      ((D.genMap.normalizationObjIso hV₀).hom x)
  refine ⟨φ, fun x y hxy ↦ ?_, fun b ↦ ?_, hspec⟩
  · have hval : ((D.genMap.normalizationObjIso hV₀).hom x).1 = ((D.genMap.normalizationObjIso hV₀).hom y).1 :=
      (genMapAppPreimageEquivAny X C_aug).injective
        (qExpK_dvr.injective ((hspec x).symm.trans ((congrArg (algebraMap _ _) hxy).trans (hspec y))))
    exact (ConcreteCategory.bijective_of_isIso (D.genMap.normalizationObjIso hV₀).hom).1 (Subtype.ext hval)
  · refine IsFractionRing.injective (RMLevelTorsionQ0LatRing P he hn hr i R_dvr)
        (FractionRing (RMLevelTorsionQ0LatRing P he hn hr i R_dvr)) ?_
    have happ := D.genMap.fromNormalization_app hV₀
    have heq : ((D.genMap.normalizationObjIso hV₀).hom ((rmMinCompactAugToNull X C_aug).app V₀ b)).1 =
        (D.genMap.app V₀).hom b := by
      have hc := congrArg (· ≫ (D.genMap.normalizationObjIso hV₀).hom) happ
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hc
      exact congrArg (fun f ↦ (f b).1) hc
    exact (hspec _).trans (by rw [heq]; exact hcomp b)

end CanonDVRSectionHom

section CanonPkgAndYTame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Transparent `PkgStandardCuspData` carrying its underlying `CanonRmAugLevelQExpData` and
exact `hφ_qExpK` compatibility on global sections. -/
structure CanonPkgStandardCuspData {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (ζ₁ : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ₁ : G.ιO ζ₁ = zetaLevelTorsionComplex P e n r i)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) : Type 1 where
  dQ :
    letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isDomain_cycAway (M * m) _
    letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
    CanonRmAugLevelQExpData G.hιO ζ₁ hζ₁ ζ_T hζ_T G.X G.C_aug
  d : PkgStandardCuspData pkg
  hφ_qExpK :
    letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isDomain_cycAway (M * m) _
    letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
    letI : AlgebraicGeometry.IsIntegral G.C_aug.scheme.left := isIntegral_rmAugLevelClosure G.X G.C_aug
    letI : IsDomain (RMLevelTorsionQ0Ring P he hn hr i (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)) := isDomain_formalRingQ0
    letI : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) := isDomain_formalRingQ0Lat
    let V₀ := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
    let hV₀ : IsAffineOpen V₀ :=
      Classical.choose ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
    ∀ x : Γ(rmMinCompactAug G.X G.C_aug, (rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ V₀),
      algebraMap (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) _
          (d.φ_unr (pkg.p_unr.app ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ V₀) x)) =
        rmLevelTorsionFracToLat he hn hr i S.toUnr_injective
          (dQ.qExpK (genMapAppPreimageEquivAny G.X G.C_aug
            (((rmAugMinCompactData G.X G.C_aug).genMap.normalizationObjIso hV₀).hom x).1))

/-- Constructs `CanonPkgStandardCuspData pkg` unconditionally. -/
theorem exists_canonPkgStandardCuspData
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug) (Spec.map (CommRingCat.ofHom S.toUnr)))
    (ζ₁ : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ₁ : G.ιO ζ₁ = zetaLevelTorsionComplex P e n r i)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    Nonempty (CanonPkgStandardCuspData pkg ζ₁ hζ₁ ζ_T hζ_T) := by
  let M_T := Nat.card (RMLevelIndex P e (r * r * n))
  let D := M_T * M * m
  have hD : D ≠ 0 := NeZero.ne D
  let _ : IsDomain (OGlob M_T M m) := isDomain_cycAway (M * m) D
  have : CharZero (OGlob M_T M m) := charZero_cycAway (M * m) D hD
  have : TauCeti.Ring.IsUniversallyJapanese (OGlob M_T M m) := isUniversallyJapanese_cycAway (M * m) D
  let _ : IsNoetherianRing (OGlob M_T M m) := isNoetherianRing_cycAway (M * m) D
  let _ : Countable (OGlob M_T M m) := countable_cycAway (M * m) D
  have _ : AlgebraicGeometry.IsIntegral pkg.Y_unr := pkg.h_integral
  have _ : IsFinite (rmMinCompactAugToNull G.X G.C_aug) := (isFinite_and_isProper_rmMinCompactAug G.X G.C_aug G.hA3).1
  obtain ⟨dQ⟩ := exists_canonRmAugLevelQExpData he hn hr i G.hιO ζ₁ hζ₁ ζ_T hζ_T G.X G.C_aug
  let V₀ := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
  have hV₀ : IsAffineOpen V₀ := Classical.choose ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
  let W₀ := (rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ V₀
  have hW₀ : IsAffineOpen W₀ := hV₀.preimage (rmMinCompactAugToNull G.X G.C_aug)
  have hW₀_unr : IsAffineOpen (pkg.p_unr ⁻¹ᵁ W₀) := isAffineOpen_preimage_of_isPullback_spec S.toUnr hpb hW₀
  have hloc_inj : Function.Injective (algebraMap (OGlob M_T M m) S.RLoc) :=
    IsLocalization.injective S.RLoc S.𝔭.primeCompl_le_nonZeroDivisors
  obtain ⟨φ_loc, hφ_loc_inj, hφ_loc_C0, hφ_loc_qExpK⟩ :=
    exists_canonRmMinCompactAugSectionHom_to_dvr dQ (algebraMap (OGlob M_T M m) S.RLoc) hloc_inj
  have hφ_loc_base (o : OGlob M_T M m) :
      φ_loc (openBaseRingHom (rmMinCompactAugBase G.X G.C_aug) W₀ o) =
        FormalRingQ0Lat.constHom S.RLoc (algebraMap (OGlob M_T M m) S.RLoc o) := by
    have h1 := openBaseRingHom_comp_app (rmMinCompactAugToNull G.X G.C_aug)
      (rmMinCompactAugBase G.X G.C_aug) G.C0_aug.scheme.hom rfl V₀ o
    exact (congrArg φ_loc h1.symm).trans ((hφ_loc_C0 _).trans ((congrArg (fun x ↦
      rmAugToTorsionQ0Lat P he hn hr i S.RLoc (formalRingQ0Map _ _ _
        (algebraMap (OGlob M_T M m) S.RLoc) x)) (rmAugNullChartToFormalRingQ0_openBaseRingHom G.hιO ζ_T hζ_T G.C0_aug o)).trans
      (rmAugToTorsionQ0Lat_map_const he hn hr i (algebraMap (OGlob M_T M m) S.RLoc) o)))
  let ι_loc : S.RLoc →+* S.OUnr := algebraMap S.RLoc S.OUnr
  have hι_loc_inj : Function.Injective ι_loc := AdicCompletion.of_injective (maximalIdeal S.RLoc) S.RLoc
  have hι_fac : ι_loc.comp (algebraMap (OGlob M_T M m) S.RLoc) = S.toUnr := rfl
  have hcompat (o : OGlob M_T M m) :
      ((CuspCharts.formalRingQ0LatMap ι_loc).comp φ_loc) (openBaseRingHom (rmMinCompactAugBase G.X G.C_aug) W₀ o) =
        FormalRingQ0Lat.constHom S.OUnr (S.toUnr o) := by
    rw [RingHom.comp_apply, hφ_loc_base o]
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    change ι_loc (if ν = PosSupport.zero _ then algebraMap _ _ o else 0) = if ν = PosSupport.zero _ then S.toUnr o else 0
    split_ifs <;> [exact RingHom.congr_fun hι_fac o; exact map_zero ι_loc]
  let φ_unr := affinePullbackChartHom S.toUnr hpb hW₀ ((CuspCharts.formalRingQ0LatMap ι_loc).comp φ_loc)
    (FormalRingQ0Lat.constHom S.OUnr) hcompat
  let c := affineChartCuspPoint hW₀_unr φ_unr
  have hc_mem : c ∈ pkg.p_unr ⁻¹ᵁ W₀ := affineChartCuspPoint_mem hW₀_unr φ_unr
  have _ : Nonempty (pkg.p_unr ⁻¹ᵁ W₀) := ⟨⟨c, hc_mem⟩⟩
  have _ : IsDomain Γ(pkg.Y_unr, pkg.p_unr ⁻¹ᵁ W₀) := (pkg.Y_unr.germToFunctionField_injective _).isDomain
  have hφ_inj := affinePullbackChartHom_injective_of_loc S.toUnr S.𝔭 ι_loc hι_loc_inj hι_fac.symm hpb hW₀
    φ_loc hφ_loc_inj hφ_loc_base hcompat
  have hφ_base := affinePullbackChartHom_comp_base S.toUnr hpb hW₀
    ((CuspCharts.formalRingQ0LatMap ι_loc).comp φ_loc) (FormalRingQ0Lat.constHom S.OUnr) hcompat
  let d_pkg : PkgStandardCuspData pkg :=
    { c := c, hc_mem := hc_mem, hW₀_unr := hW₀_unr, φ_unr := φ_unr, hφ_inj := hφ_inj, hφ_base := hφ_base
      ψ := affineChartCuspStalkHom hW₀_unr φ_unr, instLocal := isLocalHom_affineChartCuspStalkHom hW₀_unr φ_unr
      hψ_inj := affineChartCuspStalkHom_injective hW₀_unr φ_unr hφ_inj
      hψ_germ := affineChartCuspStalkHom_germ hW₀_unr φ_unr
      hϖ_compat := affineChartCuspStalkHom_germ_base pkg.toBase_unr hW₀_unr φ_unr hφ_base
      hφ_C0 := fun ζ_T' hζ_T' b ↦ by
        have hζ_eq : ζ_T' = ζ_T := Units.ext (G.hιO (hζ_T'.trans hζ_T.symm)); subst hζ_eq
        have hfst := affinePullbackChartHom_comp_fst S.toUnr hpb hW₀ ((CuspCharts.formalRingQ0LatMap ι_loc).comp φ_loc)
          (FormalRingQ0Lat.constHom S.OUnr) hcompat ((rmMinCompactAugToNull G.X G.C_aug).app V₀ b)
        rw [hfst, RingHom.comp_apply, hφ_loc_C0 b]
        apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
        change ι_loc ((formalQSeriesOfLe _ S.RLoc (TateCuspData.mapFormalQSeries (algebraMap _ S.RLoc) _)).coeff ν) =
          (formalQSeriesOfLe _ S.OUnr (TateCuspData.mapFormalQSeries S.toUnr _)).coeff ν
        dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        by_cases hmem : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F)
        · rw [dite_eq_left hmem, dite_eq_left hmem]; rfl
        · rw [dite_eq_right hmem, dite_eq_right hmem, map_zero] }
  refine ⟨⟨dQ, d_pkg, fun x ↦ ?_⟩⟩
  let _ : IsDomain (RMLevelTorsionQ0Ring P he hn hr i (OGlob M_T M m)) := isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i S.RLoc) := isDomain_formalRingQ0Lat
  let _ : IsDomain (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) := isDomain_formalRingQ0Lat
  have hfst := affinePullbackChartHom_comp_fst S.toUnr hpb hW₀ ((CuspCharts.formalRingQ0LatMap ι_loc).comp φ_loc)
    (FormalRingQ0Lat.constHom S.OUnr) hcompat x
  change algebraMap _ _ (φ_unr (pkg.p_unr.app W₀ x)) = _
  rw [hfst, RingHom.comp_apply]
  have hlat_inj : Function.Injective (CuspCharts.formalRingQ0LatMap (L := rmLevelTorsionQSubmodule P he hn hr i)
      (M_hi := rmLevelTorsionQLattice P he hn hr i) (hL_hi := le_rfl)
      (U := rmLevelTorsionUnitSubgroup P e n r i) (hU := rmLevelTorsionUnitSubgroup_le_totPos P e n r i)
      (hUL := rmLevelTorsionQSubmodule_smul P he hn hr i) ι_loc) := fun a b hab ↦ by
    apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
    exact hι_loc_inj (congrArg (fun f : RMLevelTorsionQ0LatRing P he hn hr i S.OUnr ↦ f.1.1.coeff ν) hab)
  let liftLoc : FractionRing (RMLevelTorsionQ0LatRing P he hn hr i S.RLoc) →+*
      FractionRing (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) :=
    IsFractionRing.lift (g := (algebraMap (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) _).comp
      (CuspCharts.formalRingQ0LatMap ι_loc))
      ((IsFractionRing.injective (RMLevelTorsionQ0LatRing P he hn hr i S.OUnr) _).comp hlat_inj)
  have hcomp_lift : liftLoc.comp (rmLevelTorsionFracToLat he hn hr i hloc_inj) =
      rmLevelTorsionFracToLat he hn hr i S.toUnr_injective := by
    refine IsFractionRing.ringHom_ext (A := RMLevelTorsionQ0Ring P he hn hr i (OGlob M_T M m)) fun f ↦ ?_
    change liftLoc (rmLevelTorsionFracToLat he hn hr i hloc_inj (algebraMap _ _ f)) =
      rmLevelTorsionFracToLat he hn hr i S.toUnr_injective (algebraMap _ _ f)
    dsimp only [rmLevelTorsionFracToLat, liftLoc]
    rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, IsFractionRing.lift_algebraMap,
      IsFractionRing.lift_algebraMap, RingHom.comp_apply, RingHom.comp_apply]
    congr 1
  have h1 := congrArg liftLoc (hφ_loc_qExpK x)
  exact (IsFractionRing.lift_algebraMap _ (φ_loc x)).symm.trans (h1.trans (RingHom.congr_fun hcomp_lift _))

/-- Unconditional transparent standard-`∞` `FormalCuspChartData` on `pkg.Y_unr` from
`CanonPkgStandardCuspData`. -/
def canonPkgChart {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug) (Spec.map (CommRingCat.ofHom S.toUnr)))
    {ζ₁ : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
    {hζ₁ : G.ιO ζ₁ = zetaLevelTorsionComplex P e n r i}
    {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
    {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}
    (cd : CanonPkgStandardCuspData pkg ζ₁ hζ₁ ζ_T hζ_T) :
    FormalCuspChartData (F := F) S.OUnr pkg.toBase_unr :=
  FormalCuspChartData.ofPkgStandardCuspData pkg hpb cd.d ζ_T hζ_T

theorem ringKrullDim_stalk_le_canonPkgChart {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
    {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug) (Spec.map (CommRingCat.ofHom S.toUnr)))
    {ζ₁ : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
    {hζ₁ : G.ιO ζ₁ = zetaLevelTorsionComplex P e n r i}
    {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
    {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}
    (cd : CanonPkgStandardCuspData pkg ζ₁ hζ₁ ζ_T hζ_T) :
    ringKrullDim (pkg.Y_unr.presheaf.stalk (canonPkgChart pkg hpb cd).c) ≤
      ringKrullDim (canonPkgChart pkg hpb cd).T :=
  FormalCuspChartData.ringKrullDim_stalk_le_ofPkgStandardCuspData pkg hpb cd.d ζ_T hζ_T

end CanonPkgAndYTame

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
