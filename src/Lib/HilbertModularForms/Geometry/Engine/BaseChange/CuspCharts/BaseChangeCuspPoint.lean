module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AffinePullbackChart
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FiniteCoverCuspLift
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.GlobalMinCompactSectionHom
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspStalks
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Concrete Standard Cusp Point `c_∞` and Local Injective Stalk Hom `ψ` on `pkg.Y_unr` (`M2b`)

Combines `GlobalMinCompactSectionHom`, `AffinePullbackChart`, and `FiniteCoverCuspLift` to build
unconditionally on `pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S` (equipped with
`IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug) (Spec.map S.toUnr)`):
1. `pkgStandardCuspSectionHom`: injective chart hom
   `Γ(pkg.Y_unr, W₀_unr) →+* RMLevelTorsionQ0LatRing P he hn hr i S.OUnr`.
2. `pkgStandardCuspPoint : pkg.Y_unr` lying in `W₀_unr`.
3. `pkgStandardCuspStalkHom`: local injective stalk hom
   `𝒪_{pkg.Y_unr, c_∞} →+* RMLevelTorsionQ0LatRing P he hn hr i S.OUnr` satisfying `hϖ_compat`
   and compatibility with `rmAugNullBaseChangeChartHom` on `C0_unr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over New New.Variety.ThetaNull
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section BaseChangeCuspPoint

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `rmAugNullChartToFormalRingQ0` preserves `O`-constants via `openBaseRingHom`. -/
theorem rmAugNullChartToFormalRingQ0_openBaseRingHom
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ_T : Oˣ) (hζ_T : ιO ζ_T = zetaLevelComplex P e n r)
    (C0 : RMAugNullClosure P he hn hr hr1 ιO) (o : O) :
    rmAugNullChartToFormalRingQ0 hιO ζ_T hζ_T C0
        (openBaseRingHom C0.scheme.hom ((rmAugC0Bundle C0).opens (Sum.inl 0)) o) =
      formalRingQ0ConstRingHom (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
        (rmAugCuspUnitSubgroup_le_totPos P e n r) O o := by
  let _ : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  let V₀ := (rmAugC0Bundle C0).opens (Sum.inl 0)
  have hex := (isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)
  let hV₀ : IsAffineOpen V₀ := Classical.choose hex
  let π₀ := Classical.choose (Classical.choose_spec hex)
  have hπ₀ := Classical.choose_spec (Classical.choose_spec hex)
  have hbase_eq : π₀.comp MvPolynomial.C = openBaseRingHom C0.scheme.hom V₀ := by
    have hsp : Spec.map (CommRingCat.ofHom (π₀.comp MvPolynomial.C)) =
        Spec.map (CommRingCat.ofHom (openBaseRingHom C0.scheme.hom V₀)) :=
      hπ₀.2.1.trans (specMap_openBaseRingHom C0.scheme.hom hV₀).symm
    exact congrArg (fun f ↦ CommRingCat.Hom.hom f.unop) (Scheme.Spec.map_injective hsp)
  rw [← hbase_eq, RingHom.comp_apply]
  apply Subtype.ext
  change affineChartQSeriesHom π₀ hπ₀.1 _ _ (π₀ (MvPolynomial.C o)) = FormalQSeries.constHom o
  rw [affineChartQSeriesHom_apply, MvPolynomial.eval₂_C]

/-- `openBaseRingHom` commutes with morphisms over `Spec O`. -/
theorem openBaseRingHom_comp_app {O : Type} [CommRing O] {X Y : Scheme.{0}}
    (f : X ⟶ Y) (toO_X : X ⟶ Spec (.of O)) (toO_Y : Y ⟶ Spec (.of O))
    (hf : f ≫ toO_Y = toO_X) (U : Y.Opens) (o : O) :
    f.app U (openBaseRingHom toO_Y U o) = openBaseRingHom toO_X (f ⁻¹ᵁ U) o := by
  subst hf
  have h1 : ((Scheme.ΓSpecIso (.of O)).inv ≫ toO_Y.appTop ≫
      Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) ≫ f.app U =
      (Scheme.ΓSpecIso (.of O)).inv ≫ (f ≫ toO_Y).appTop ≫
      X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op := by
    rw [Category.assoc, Category.assoc, Scheme.Hom.comp_appTop, Category.assoc]
    congr 2
    rw [← Scheme.Hom.appLE_eq_app, Scheme.Hom.map_appLE]
    rfl
  exact ConcreteCategory.congr_hom h1 o

private lemma constHom_coeff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (r : R) (ν : PosSupport M) :
    (FormalQSeries.constHom (F := F) (M := M) r).coeff ν =
      if ν = PosSupport.zero M then r else 0 := rfl

private lemma formalRingQ0LatMap_constHom
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (ι : R₁ →+* R₂) (r : R₁) :
    formalRingQ0LatMap (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL)
        ι (FormalRingQ0Lat.constHom R₁ r) =
      FormalRingQ0Lat.constHom R₂ (ι r) := by
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  change ι ((FormalQSeries.constHom (F := F) (M := M_hi) r).coeff ν) =
    (FormalQSeries.constHom (F := F) (M := M_hi) (ι r)).coeff ν
  rw [constHom_coeff, constHom_coeff]
  by_cases hν : ν = PosSupport.zero M_hi
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hν h, ite_eq_left_iff.mpr fun h ↦ absurd hν h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hν, ite_eq_right_iff.mpr fun h ↦ absurd h hν, map_zero]

private lemma formalRingQ0LatMap_rmAugToTorsionQ0Lat
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    {O R₁ R₂ : Type*} [CommRing O] [CommRing R₁] [CommRing R₂]
    (ι₁ : O →+* R₁) (ι₂ : R₁ →+* R₂)
    (x : FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
      (rmAugCuspUnitSubgroup_le_totPos P e n r) O) :
    formalRingQ0LatMap ι₂
        (rmAugToTorsionQ0Lat P he hn hr i R₁
          (formalRingQ0Map (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
            (rmAugCuspUnitSubgroup_le_totPos P e n r) ι₁ x)) =
      rmAugToTorsionQ0Lat P he hn hr i R₂
        (formalRingQ0Map (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
          (rmAugCuspUnitSubgroup_le_totPos P e n r) (ι₂.comp ι₁) x) := by
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  change ι₂ ((formalQSeriesOfLe (rmAugQLattice_le_rmLevelTorsionQLattice P he hn hr i) R₁
    (TateCuspData.mapFormalQSeries ι₁ x.1)).coeff ν) =
    (formalQSeriesOfLe (rmAugQLattice_le_rmLevelTorsionQLattice P he hn hr i) R₂
    (TateCuspData.mapFormalQSeries (ι₂.comp ι₁) x.1)).coeff ν
  dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  by_cases hmem : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F)
  · rw [dite_eq_left hmem, dite_eq_left hmem]; rfl
  · rw [dite_eq_right hmem, dite_eq_right hmem, map_zero]

/-- `rmAugToTorsionQ0Lat` maps `formalRingQ0Map ι (formalRingQ0ConstRingHom ... o)` to
`FormalRingQ0Lat.constHom R (ι o)`. -/
theorem rmAugToTorsionQ0Lat_map_const
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    {O R : Type*} [CommRing O] [CommRing R] (ι : O →+* R) (o : O) :
    rmAugToTorsionQ0Lat P he hn hr i R
        (formalRingQ0Map _ _ _ ι
          (formalRingQ0ConstRingHom (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
            (rmAugCuspUnitSubgroup_le_totPos P e n r) O o)) =
      FormalRingQ0Lat.constHom R (ι o) := by
  apply Subtype.ext; apply Subtype.ext; apply FormalQSeries.ext; funext ν
  change (formalQSeriesOfLe (rmAugQLattice_le_rmLevelTorsionQLattice P he hn hr i) R
    (TateCuspData.mapFormalQSeries ι (FormalQSeries.constHom o))).coeff ν =
    (FormalQSeries.constHom (ι o)).coeff ν
  dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [constHom_coeff]
  by_cases h0 : ν.1 = 0
  · have hνz : ν = PosSupport.zero _ := Subtype.ext h0
    have hmem : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [h0]; exact FractionalIdeal.zero_mem _
    have hνz' : (⟨ν.1, hmem, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) =
        PosSupport.zero _ := Subtype.ext h0
    rw [dite_eq_left hmem, hνz', hνz]
    change ι ((FormalQSeries.constHom o).coeff (PosSupport.zero _)) = _
    rw [constHom_coeff, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · have hne2 : ν ≠ PosSupport.zero _ := fun h ↦ h0 (congrArg Subtype.val h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
    by_cases hmem : ν.1 ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F)
    · rw [dite_eq_left hmem]
      have hne1 : (⟨ν.1, hmem, ν.2.2⟩ : PosSupport (rmAugQLattice P he hn hr)) ≠
          PosSupport.zero _ := fun h ↦ h0 (congrArg Subtype.val h)
      change ι ((FormalQSeries.constHom o).coeff _) = 0
      rw [constHom_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h hne1, map_zero]
    · rw [dite_eq_right hmem]

section PackageStandardCusp

variable {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
  {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
  {hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
  {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}

/-- Bundles the standard cusp point `c_∞ : pkg.Y_unr`, its affine chart `W₀_unr`, its injective
chart hom `φ_unr`, and its local injective stalk hom `ψ_unr` with `hϖ_compat` and compatibility
with `rmAugNullBaseChangeChartHom` on `C0_unr`. -/
structure PkgStandardCuspData (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S) :
    Type 1 where
  c : pkg.Y_unr
  hc_mem : c ∈ pkg.p_unr ⁻¹ᵁ ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ
    ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)))
  hW₀_unr : IsAffineOpen (pkg.p_unr ⁻¹ᵁ ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ
    ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0))))
  φ_unr : Γ(pkg.Y_unr, pkg.p_unr ⁻¹ᵁ ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ
      ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)))) →+*
    RMLevelTorsionQ0LatRing P he hn hr i S.OUnr
  hφ_inj : Function.Injective φ_unr
  hφ_base : ∀ r : S.OUnr, φ_unr (openBaseRingHom pkg.toBase_unr _ r) =
    FormalRingQ0Lat.constHom S.OUnr r
  ψ : pkg.Y_unr.presheaf.stalk c →+* RMLevelTorsionQ0LatRing P he hn hr i S.OUnr
  [instLocal : IsLocalHom ψ]
  hψ_inj : Function.Injective ψ
  hψ_germ : ∀ a, ψ (pkg.Y_unr.presheaf.germ _ c hc_mem a) = φ_unr a
  hϖ_compat : ∀ ϖ : S.OUnr,
    ψ (pkg.Y_unr.presheaf.germ ⊤ c trivial
        (pkg.toBase_unr.appTop ((Scheme.ΓSpecIso (.of S.OUnr)).inv ϖ))) =
      FormalRingQ0Lat.constHom S.OUnr ϖ
  hφ_C0 : ∀ (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
      (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r)
      (b : Γ(G.C0_aug.scheme.left, (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0))),
    φ_unr (pkg.p_unr.app ((rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ
        ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)))
        ((rmMinCompactAugToNull G.X G.C_aug).app ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)) b)) =
      rmAugToTorsionQ0Lat P he hn hr i S.OUnr
        (formalRingQ0Map (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
          (rmAugCuspUnitSubgroup_le_totPos P e n r) S.toUnr
          (rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug b))

attribute [instance] PkgStandardCuspData.instLocal

/-- **Main M2b standard-cusp construction:** given `ζ₁, ζ_T ∈ O_globˣ` and the pullback square
identifying `pkg.Y_unr` with `rmMinCompactAug ×_{Spec O_glob} Spec S.OUnr`, produces
`PkgStandardCuspData pkg` unconditionally (no `hint`/`hfrac` assumptions). -/
theorem exists_pkgStandardCuspData
    (pkg : S2BaseChangePackage P he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
        isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
        isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug)
        (Spec.map (CommRingCat.ofHom S.toUnr)))
    (ζ₁ : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ₁ : G.ιO ζ₁ = zetaLevelTorsionComplex P e n r i)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    Nonempty (PkgStandardCuspData pkg) := by
  let M_T := Nat.card (RMLevelIndex P e (r * r * n))
  let D := M_T * M * m
  have hD : D ≠ 0 := NeZero.ne D
  let _ : IsDomain (OGlob M_T M m) := isDomain_cycAway (M * m) D
  have : CharZero (OGlob M_T M m) := charZero_cycAway (M * m) D hD
  have : TauCeti.Ring.IsUniversallyJapanese (OGlob M_T M m) := isUniversallyJapanese_cycAway (M * m) D
  let _ : IsNoetherianRing (OGlob M_T M m) := isNoetherianRing_cycAway (M * m) D
  let _ : Countable (OGlob M_T M m) := countable_cycAway (M * m) D
  have _ : IsDomain S.OUnr := inferInstance
  have _ : AlgebraicGeometry.IsIntegral pkg.Y_unr := pkg.h_integral
  have _ : IsFinite (rmMinCompactAugToNull G.X G.C_aug) :=
    (isFinite_and_isProper_rmMinCompactAug G.X G.C_aug G.hA3).1
  let V₀ := (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)
  have hV₀ : IsAffineOpen V₀ :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle G.C0_aug).exists_affine_chart (Sum.inl 0))
  let W₀ := (rmMinCompactAugToNull G.X G.C_aug) ⁻¹ᵁ V₀
  have hW₀ : IsAffineOpen W₀ := hV₀.preimage (rmMinCompactAugToNull G.X G.C_aug)
  have hW₀_unr : IsAffineOpen (pkg.p_unr ⁻¹ᵁ W₀) :=
    isAffineOpen_preimage_of_isPullback_spec S.toUnr hpb hW₀
  have hloc_inj : Function.Injective (algebraMap (OGlob M_T M m) S.RLoc) :=
    IsLocalization.injective S.RLoc S.𝔭.primeCompl_le_nonZeroDivisors
  obtain ⟨φ_loc, hφ_loc_inj, hφ_loc_C0⟩ :=
    exists_rmMinCompactAugSectionHom_to_dvr G.hιO ζ₁ hζ₁ ζ_T hζ_T G.X G.C_aug
      (algebraMap (OGlob M_T M m) S.RLoc) hloc_inj
  have hφ_loc_base (o : OGlob M_T M m) :
      φ_loc (openBaseRingHom (rmMinCompactAugBase G.X G.C_aug) W₀ o) =
        FormalRingQ0Lat.constHom S.RLoc (algebraMap (OGlob M_T M m) S.RLoc o) := by
    have h1 := openBaseRingHom_comp_app (rmMinCompactAugToNull G.X G.C_aug)
      (rmMinCompactAugBase G.X G.C_aug) G.C0_aug.scheme.hom rfl V₀ o
    have h2 := hφ_loc_C0 (openBaseRingHom G.C0_aug.scheme.hom V₀ o)
    have h3 := rmAugNullChartToFormalRingQ0_openBaseRingHom G.hιO ζ_T hζ_T G.C0_aug o
    have h4 := rmAugToTorsionQ0Lat_map_const (P := P) he hn hr i
      (algebraMap (OGlob M_T M m) S.RLoc) o
    exact (congrArg φ_loc h1.symm).trans (h2.trans ((congrArg (fun x ↦
      rmAugToTorsionQ0Lat P he hn hr i S.RLoc (formalRingQ0Map _ _ _
        (algebraMap (OGlob M_T M m) S.RLoc) x)) h3).trans h4))
  let ι_loc : S.RLoc →+* S.OUnr := algebraMap S.RLoc S.OUnr
  have hι_loc_inj : Function.Injective ι_loc :=
    AdicCompletion.of_injective (maximalIdeal S.RLoc) S.RLoc
  have hι_fac : ι_loc.comp (algebraMap (OGlob M_T M m) S.RLoc) = S.toUnr := rfl
  have hcompat (o : OGlob M_T M m) :
      ((formalRingQ0LatMap ι_loc).comp φ_loc)
          (openBaseRingHom (rmMinCompactAugBase G.X G.C_aug) W₀ o) =
        FormalRingQ0Lat.constHom S.OUnr (S.toUnr o) := by
    rw [RingHom.comp_apply, hφ_loc_base o, formalRingQ0LatMap_constHom]
    exact congrArg (FormalRingQ0Lat.constHom S.OUnr) (RingHom.congr_fun hι_fac o)
  let φ_unr := affinePullbackChartHom S.toUnr hpb hW₀
    ((formalRingQ0LatMap ι_loc).comp φ_loc) (FormalRingQ0Lat.constHom S.OUnr) hcompat
  let c := affineChartCuspPoint hW₀_unr φ_unr
  have hc_mem : c ∈ pkg.p_unr ⁻¹ᵁ W₀ := affineChartCuspPoint_mem hW₀_unr φ_unr
  have _ : Nonempty (pkg.p_unr ⁻¹ᵁ W₀) := ⟨⟨c, hc_mem⟩⟩
  have _ : IsDomain Γ(pkg.Y_unr, pkg.p_unr ⁻¹ᵁ W₀) :=
    (pkg.Y_unr.germToFunctionField_injective (pkg.p_unr ⁻¹ᵁ W₀)).isDomain
  have hφ_inj : Function.Injective φ_unr :=
    affinePullbackChartHom_injective_of_loc S.toUnr S.𝔭 ι_loc hι_loc_inj hι_fac.symm hpb hW₀
      φ_loc hφ_loc_inj hφ_loc_base hcompat
  have hφ_base : ∀ r : S.OUnr, φ_unr (openBaseRingHom pkg.toBase_unr (pkg.p_unr ⁻¹ᵁ W₀) r) =
      FormalRingQ0Lat.constHom S.OUnr r :=
    affinePullbackChartHom_comp_base S.toUnr hpb hW₀
      ((formalRingQ0LatMap ι_loc).comp φ_loc) (FormalRingQ0Lat.constHom S.OUnr) hcompat
  let ψ := affineChartCuspStalkHom hW₀_unr φ_unr
  have hψ_loc := isLocalHom_affineChartCuspStalkHom hW₀_unr φ_unr
  have hψ_inj : Function.Injective ψ := affineChartCuspStalkHom_injective hW₀_unr φ_unr hφ_inj
  have hψ_germ := affineChartCuspStalkHom_germ hW₀_unr φ_unr
  have hϖ : ∀ ϖ : S.OUnr,
      ψ (pkg.Y_unr.presheaf.germ ⊤ c trivial
          (pkg.toBase_unr.appTop ((Scheme.ΓSpecIso (.of S.OUnr)).inv ϖ))) =
        FormalRingQ0Lat.constHom S.OUnr ϖ :=
    affineChartCuspStalkHom_germ_base pkg.toBase_unr hW₀_unr φ_unr hφ_base
  have hφ_C0 : ∀ (ζ_T' : (OGlob M_T M m)ˣ) (hζ_T' : G.ιO ζ_T' = zetaLevelComplex P e n r)
      (b : Γ(G.C0_aug.scheme.left, V₀)),
      φ_unr (pkg.p_unr.app W₀ ((rmMinCompactAugToNull G.X G.C_aug).app V₀ b)) =
        rmAugToTorsionQ0Lat P he hn hr i S.OUnr
          (formalRingQ0Map (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r)
            (rmAugCuspUnitSubgroup_le_totPos P e n r) S.toUnr
            (rmAugNullChartToFormalRingQ0 G.hιO ζ_T' hζ_T' G.C0_aug b)) := by
    intro ζ_T' hζ_T' b
    have hζ_eq : ζ_T' = ζ_T := Units.ext (G.hιO (hζ_T'.trans hζ_T.symm))
    subst hζ_eq
    have hfst := affinePullbackChartHom_comp_fst S.toUnr hpb hW₀
      ((formalRingQ0LatMap ι_loc).comp φ_loc) (FormalRingQ0Lat.constHom S.OUnr) hcompat
      ((rmMinCompactAugToNull G.X G.C_aug).app V₀ b)
    have h1 := congrArg (formalRingQ0LatMap ι_loc) (hφ_loc_C0 b)
    have h2 := formalRingQ0LatMap_rmAugToTorsionQ0Lat he hn hr i
      (algebraMap (OGlob M_T M m) S.RLoc) ι_loc
      (rmAugNullChartToFormalRingQ0 G.hιO ζ_T' hζ_T' G.C0_aug b)
    exact hfst.trans (h1.trans (h2.trans (by rw [hι_fac])))
  exact ⟨{
    c := c
    hc_mem := hc_mem
    hW₀_unr := hW₀_unr
    φ_unr := φ_unr
    hφ_inj := hφ_inj
    hφ_base := hφ_base
    ψ := ψ
    instLocal := hψ_loc
    hψ_inj := hψ_inj
    hψ_germ := hψ_germ
    hϖ_compat := hϖ
    hφ_C0 := hφ_C0 }⟩

end PackageStandardCusp

end BaseChangeCuspPoint

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
