module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaBaseO
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.CodimTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormScheme
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CanonTameCuspLocus
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.HartogsHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.GluedMinorOverlap
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Positivity

/-!
# Standard-`∞` Tame Chart Geometry and Hartogs Extension (`TameChartGeom`)

1. `unramifiedToYTame U c : unramifiedCurve U c ⟶ Y_tame_unr U c` (open immersion onto `U_tame_unr`).
2. `tameWGlob`, `canonYTameUnrChart_W_eq`, and `unramifiedToYTame_preimage_W`: identifies `D_Z.W`
   with `prY_tame_unr ⁻¹ᵁ tameWGlob` and proves `unramifiedToYTame ⁻¹ᵁ D_Z.W = unramifiedToUab ⁻¹ᵁ rmThetaOpen 0`.
3. `unramifiedToDZEquiv`: Hartogs ring isomorphism
   `Γ(Y_tame_unr U c, D_Z.W) ≃+* Γ(unramifiedCurve U c, unramifiedToUab ⁻¹ᵁ rmThetaOpen 0)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits NumberField Over
  Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section TameChartGeometry

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Open immersion `unramifiedCurve U c ⟶ Y_tame_unr U c` with image `U_tame_unr U c`. -/
def unramifiedToYTame (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    unramifiedCurve U c ⟶ Y_tame_unr U c :=
  (isoUnramifiedCurve U c).inv ≫ (U_tame_unr U c).ι

instance isOpenImmersion_unramifiedToYTame (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) : IsOpenImmersion (unramifiedToYTame U c) := by
  dsimp only [unramifiedToYTame]; infer_instance

lemma unramifiedToYTame_opensRange (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    (unramifiedToYTame U c).opensRange = U_tame_unr U c := by
  ext x
  change x ∈ Set.range ((isoUnramifiedCurve U c).inv ≫ (U_tame_unr U c).ι) ↔ x ∈ U_tame_unr U c
  have hsurj : Function.Surjective (isoUnramifiedCurve U c).inv :=
    (isoUnramifiedCurve U c).inv.homeomorph.surjective
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ,
    Scheme.Opens.range_ι]
  rfl

lemma unramifiedToYTame_comp_prY (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    unramifiedToYTame U c ≫ prY_tame_unr U c =
      unramifiedToOpen U c ≫ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  have hinv_ι : (isoUnramifiedCurve U c).inv ≫ (U_tame_unr U c).ι =
      pullback.lift (unramifiedToOpen U c ≫ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι)
        (unramifiedToBase U c) (by rw [Category.assoc]; exact pullback.condition) :=
    IsOpenImmersion.lift_fac _ _ _
  dsimp only [unramifiedToYTame]
  rw [hinv_ι]; exact pullback.lift_fst _ _ _

lemma unramifiedToYTame_comp_sY (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    unramifiedToYTame U c ≫ sY_tame_unr U c = unramifiedToBase U c := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  have hinv_ι : (isoUnramifiedCurve U c).inv ≫ (U_tame_unr U c).ι =
      pullback.lift (unramifiedToOpen U c ≫ (augMinCompactOpen (U.G.X c) (U.G.C_aug c)).ι)
        (unramifiedToBase U c) (by rw [Category.assoc]; exact pullback.condition) :=
    IsOpenImmersion.lift_fac _ _ _
  dsimp only [unramifiedToYTame]
  rw [hinv_ι]; exact pullback.lift_snd _ _ _

lemma unramifiedToYTame_comp_prY_toNull (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
    unramifiedToYTame U c ≫ prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) =
      unramifiedToUab U c ≫ rmAugNullMapToC0 (U.G.X c) (U.G.C0_aug c) := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  rw [← Category.assoc, unramifiedToYTame_comp_prY, Category.assoc,
    ← finiteToAbelianOfRmMinCompactAug_comp (U.G.X c) (U.G.C_aug c) (U.G.hA3 c), ← Category.assoc]
  rfl

/-- Standard-`∞` affine open `W_glob := rmMinCompactAugToNull ⁻¹ᵁ D_+(θ₀)` on `U.G.Y c`. -/
def tameWGlob (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    (U.G.Y c).Opens :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ⁻¹ᵁ
    (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)

lemma isAffineOpen_tameWGlob (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    IsAffineOpen (tameWGlob U c) := by
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have : IsFinite (rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)) :=
    (isFinite_and_isProper_rmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c)).1
  have hV₀ : IsAffineOpen ((rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)) :=
    Classical.choose ((isProjEmbedding_rmAugC0Bundle (U.G.C0_aug c)).exists_affine_chart (Sum.inl 0))
  exact hV₀.preimage (rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c))

private lemma chartMapBaseRing_W {O₁ O₂ : Type} [CommRing O₁] [IsDomain O₁]
    [IsDiscreteValuationRing O₁] [IsAdicComplete (maximalIdeal O₁) O₁]
    [CommRing O₂] [IsDomain O₂] [IsDiscreteValuationRing O₂] [IsAdicComplete (maximalIdeal O₂) O₂]
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] {toBase₁ : Y ⟶ Spec (.of O₁)} {toBase₂ : Y ⟶ Spec (.of O₂)}
    (D : FormalCuspChartData (F := F) O₁ toBase₁) (e : O₁ ≃+* O₂)
    (hto : toBase₂ = toBase₁ ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom)) :
    (chartMapBaseRing D e hto).W = D.W := rfl

private lemma ofPkgStandardCuspData_W {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P₀ p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r}
    {hpad : RMHasPadding F r 1} {i : ℕ}
    {h_deg}
    [Fintype (RMLevelIndex P₀ e (r * r * n))]
    [Fintype (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {M m p₀ : ℕ} [NeZero M] [NeZero m] [Fact p₀.Prime]
    {G : GlobalAugmentedSetup P₀ he hn hr hr3 hpad i h_deg M m}
    {hpD : ¬ p₀ ∣ (Nat.card (RMLevelIndex P₀ e (r * r * n)) * M * m)}
    [NeZero (Nat.card (RMLevelIndex P₀ e (r * r * n)) * M * m)]
    {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P₀ e (r * r * n)) * M * m) p₀ hpD}
    (pkg : S2BaseChangePackage P₀ he hn hr hr3 hpad i h_deg G S)
    (hpb :
      letI : IsDomain (OGlob (Nat.card (RMLevelIndex P₀ e (r * r * n))) M m) := isDomain_cycAway (M * m) _
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P₀ e (r * r * n))) M m) := BaseChange.isNoetherianRing_cycAway (M * m) _
      IsPullback pkg.p_unr pkg.toBase_unr (rmMinCompactAugBase G.X G.C_aug) (Spec.map (CommRingCat.ofHom S.toUnr)))
    (d : PkgStandardCuspData pkg) (ζ_T : (OGlob (Nat.card (RMLevelIndex P₀ e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P₀ e n r) :
    (FormalCuspChartData.ofPkgStandardCuspData pkg hpb d ζ_T hζ_T).W =
      letI : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P₀ e (r * r * n))) M m) := BaseChange.isNoetherianRing_cycAway (M * m) _
      pkg.p_unr ⁻¹ᵁ (rmMinCompactAugToNull G.X G.C_aug ⁻¹ᵁ (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)) := rfl

/-- `(canonYTameUnrChart U hg c).W` is the exact pullback `prY_tame_unr ⁻¹ᵁ tameWGlob U c`. -/
theorem canonYTameUnrChart_W_eq (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    (canonYTameUnrChart U hg c).W = prY_tame_unr U c ⁻¹ᵁ tameWGlob U c := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let Gc := tameGlobalSetupOfSetup U c
  let pkg := tamePkgOfSetup U hg c
  let iso := canonYTameGlobalIso U c
  let eY := canonYTameUnrIso U hg c iso
  have hV0_eC0 : iso.eC0.hom ⁻¹ᵁ (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0) =
      (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0) := by
    let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
    let fO := specIsoOfRingEquiv eO
    let prodIso : ProjSpace (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) ⊕ Unit) ⨯
          Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux)) ≅
        ProjSpace (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) ⊕ Unit) ⨯
          Spec (.of U.G.OGlob) := Limits.prod.mapIso (Iso.refl _) fO
    have hprod_snd : prodIso.hom ≫ Limits.prod.snd = Limits.prod.snd ≫ fO.hom := Limits.prod.map_snd _ _
    have hprod_inv_snd : prodIso.inv ≫ Limits.prod.snd = Limits.prod.snd ≫ fO.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hprod_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hp_base : Spec.map (CommRingCat.ofHom Gc.ιO) ≫ fO.hom = Spec.map (CommRingCat.ofHom U.G.ιO) := by
      dsimp only [fO, specIsoOfRingEquiv]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, U.G.hιO_eq]
      congr 1; exact congrArg CommRingCat.ofHom (cycAwayComplexHom_comp_cycAwayIsoOfDvd
        (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c))
    have hpt_C0 (τ : HilbertHalfSpace F) :
        (rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
            Gc.ιO τ).left ≫ prodIso.hom =
          (rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
            U.G.ιO τ).left := by
      let p₁ := rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega) Gc.ιO τ
      let p₂ := rmAugNullCoordPoint (P.t c) (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega) U.G.ιO τ
      have hbase : (p₁.left ≫ prodIso.hom) ≫ Limits.prod.snd = p₂.left ≫ Limits.prod.snd :=
        (Category.assoc _ _ _).trans ((congrArg (p₁.left ≫ ·) hprod_snd).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fO.hom) p₁.w).trans (hp_base.trans p₂.w.symm))))
      have hc1 := rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
        (by have := U.G.hr3 c; omega) Gc.ιO τ
      have hc2 := rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
        (by have := U.G.hr3 c; omega) U.G.ιO τ
      have hc1' : ((ProjSpace.hyperplaneBundle _).pull Limits.prod.fst).IsHomogeneousCoords
          (p₁.left ≫ prodIso.hom) (rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) τ) := by
        rw [IsHomogeneousCoords.pull_iff, Category.assoc]
        dsimp only [prodIso]
        rw [Limits.prod.mapIso_hom, Limits.prod.map_fst, Iso.refl_hom, Category.comp_id]
        exact IsHomogeneousCoords.pull_iff.mp hc1
      exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords hbase hc1' hc2 (LineBundle.exists_landsIn _ _)
    let G : Over (Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux))) :=
      Over.mk (Limits.prod.snd :
        ProjSpace (RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1) ⊕ Unit) ⨯
          Spec (.of (OGlob (tameMT U c) U.G.M_glob m_aux)) ⟶ _)
    have _ : IsProper G.hom := isProjEmbedding_projSpace.isProper
    let lhs : Gc.C0_aug.scheme ⟶ G :=
      Over.homMk (iso.eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ prodIso.inv) <| by
        dsimp only [G, Over.mk_hom]
        rw [Category.assoc, Category.assoc, hprod_inv_snd, ← Category.assoc ((U.G.C0_aug c).proj ()).left,
          show ((U.G.C0_aug c).proj ()).left ≫ Limits.prod.snd = (U.G.C0_aug c).scheme.hom from
            Over.w ((U.G.C0_aug c).proj ()),
          ← Category.assoc, iso.heC0_base, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hlhs_eq : lhs = Gc.C0_aug.proj () :=
      New.IsSeparatingFamily.hom_ext Gc.C0_aug.isSeparatingFamily fun τ ↦ Over.OverMorphism.ext <| by
        change (Gc.C0_aug.point τ).left ≫ iso.eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ prodIso.inv =
          (Gc.C0_aug.point τ).left ≫ (Gc.C0_aug.proj ()).left
        have hpt : (Gc.C0_aug.point τ).left ≫ iso.eC0.hom = ((U.G.C0_aug c).point τ).left := by
          rw [← rmAugProjNull_comp_point Gc.C_aug τ, Over.comp_left, Category.assoc,
            ← iso.heCaug_null, ← Category.assoc,
            show ((Gc.C_aug).point τ).left = rcPointLeft Gc.C_aug τ from rfl, iso.heCaug_pt τ]
          exact congrArg Over.Hom.left (rmAugProjNull_comp_point (U.G.C_aug c) τ)
        rw [← Category.assoc, hpt, ← Category.assoc ((U.G.C0_aug c).point τ).left,
          ← Over.comp_left, (U.G.C0_aug c).point_comp_proj τ (),
          ← Over.comp_left, Gc.C0_aug.point_comp_proj τ ()]
        exact (Iso.comp_inv_eq prodIso).mpr (hpt_C0 τ).symm
    have hcomp : iso.eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ Limits.prod.fst =
        (Gc.C0_aug.proj ()).left ≫ Limits.prod.fst := by
      have h1 : (iso.eC0.hom ≫ ((U.G.C0_aug c).proj ()).left ≫ prodIso.inv) ≫
            (prodIso.hom ≫ Limits.prod.fst) =
          (Gc.C0_aug.proj ()).left ≫ (prodIso.hom ≫ Limits.prod.fst) :=
        congrArg (fun f : Gc.C0_aug.scheme ⟶ G ↦ f.left ≫ prodIso.hom ≫ Limits.prod.fst) hlhs_eq
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc] at h1
      have hfst : prodIso.hom ≫ Limits.prod.fst = Limits.prod.fst := by
        dsimp only [prodIso]; rw [Limits.prod.mapIso_hom, Limits.prod.map_fst, Iso.refl_hom, Category.comp_id]
      rw [hfst] at h1; exact h1
    ext z
    change (((U.G.C0_aug c).proj ()).left ≫ Limits.prod.fst) (iso.eC0.hom z) ∈
        (ProjSpace.hyperplaneBundle _).opens (Sum.inl 0) ↔
      ((Gc.C0_aug.proj ()).left ≫ Limits.prod.fst) z ∈
        (ProjSpace.hyperplaneBundle _).opens (Sum.inl 0)
    rw [← Scheme.Hom.comp_apply, hcomp]
  have hpre_eY : eY.hom ⁻¹ᵁ (prY_tame_unr U c ⁻¹ᵁ tameWGlob U c) =
      pkg.p_unr ⁻¹ᵁ (rmMinCompactAugToNull Gc.X Gc.C_aug ⁻¹ᵁ
        (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) := by
    ext x
    change rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) (prY_tame_unr U c (eY.hom x)) ∈
        (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0) ↔ _
    rw [← Scheme.Hom.comp_apply (f := eY.hom), canonYTameUnrIso_hom_fst, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply (f := iso.eY.hom), iso.heY_toLo, Scheme.Hom.comp_apply]
    change rmMinCompactAugToNull Gc.X Gc.C_aug (pkg.p_unr x) ∈
        iso.eC0.hom ⁻¹ᵁ (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0) ↔ _
    rw [hV0_eC0]; rfl
  have hpre_W : eY.hom ⁻¹ᵁ (canonYTameUnrChart U hg c).W =
      pkg.p_unr ⁻¹ᵁ (rmMinCompactAugToNull Gc.X Gc.C_aug ⁻¹ᵁ
        (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) := by
    let _ : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr)
        (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
    let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
    let _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      BaseChange.isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
    let _ : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
      isUniversallyJapanese_cycAway (U.G.M_glob * m_aux) (tameD U c)
    have _ : IsProper (sY_tame_unr U c) := isProper_sY_tame_unr U c
    have _ : IsLocallyNoetherian (Y_tame_unr U c) :=
      LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
    have _ : IsLocallyNoetherian pkg.Y_unr := isLocallyNoetherian_of_isOpenImmersion eY.hom
    have h1 : eY.hom ⁻¹ᵁ (canonYTameUnrChart U hg c).W = (canonYTamePkgChartU U hg c).W :=
      openImmersion_preimage_opensRange eY.hom (canonYTamePkgChartU U hg c).hW
    have h2 : (canonYTamePkgChartU U hg c).W = (canonYTamePkgChart U hg c).W :=
      chartMapBaseRing_W (canonYTamePkgChart U hg c)
        (oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S).symm _
    have h3 : (canonYTamePkgChart U hg c).W =
        pkg.p_unr ⁻¹ᵁ (rmMinCompactAugToNull Gc.X Gc.C_aug ⁻¹ᵁ
          (rmAugC0Bundle Gc.C0_aug).opens (Sum.inl 0)) :=
      ofPkgStandardCuspData_W pkg (IsPullback.of_hasPullback _ _)
        (canonYTamePkgCuspData U hg c).d (canonYTameZetaT U c).1 (canonYTameZetaT U c).2
    exact h1.trans (h2.trans h3)
  have hpre_eq : eY.hom ⁻¹ᵁ (canonYTameUnrChart U hg c).W =
      eY.hom ⁻¹ᵁ (prY_tame_unr U c ⁻¹ᵁ tameWGlob U c) := hpre_W.trans hpre_eY.symm
  ext y
  have hy_eq : eY.hom (eY.inv y) = y := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  have hmem := congrArg (fun V : pkg.Y_unr.Opens ↦ eY.inv y ∈ V) hpre_eq
  change y ∈ (canonYTameUnrChart U hg c).W ↔ prY_tame_unr U c y ∈ tameWGlob U c
  exact iff_of_eq (by simpa only [Scheme.Hom.mem_preimage, hy_eq] using hmem)

/-- On `X.U_ab`, `D_+(θ_s)` via `rmAugNullMapToC0` equals `rmThetaOpen X s`. -/
lemma mem_rmThetaOpen_iff_mem_rmAugC0Bundle_opens
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (s : RMLevelIndex (P.t c) (U.G.e c) (U.G.r c * U.G.r c * 1))
    (z : (U.G.X c).U_ab.toScheme) :
    rmAugNullMapToC0 (U.G.X c) (U.G.C0_aug c) z ∈
        (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl s) ↔
      z ∈ rmThetaOpen (U.G.X c) s := by
  classical
  let X := U.G.X c; let C := U.G.C c; let C0 := U.G.C0_aug c
  let _ := U.G.instFin1 c; let _ := U.G.instFin2 c
  let L₀ := (levelCoordBundle C 0).pull X.U_ab.ι
  let K : Type := IsLocalRing.ResidueField (X.U_ab.toScheme.presheaf.stalk z)
  let p_z : Spec (.of K) ⟶ X.U_ab.toScheme := X.U_ab.toScheme.fromSpecResidueField z
  let x₀ : Spec (.of K) := IsLocalRing.closedPoint K
  have hpz : p_z x₀ = z := Scheme.fromSpecResidueField_apply z _
  have hL₀ : L₀.IsLinearSystem :=
    (isLinearSystem_rmLevelCoordBundle (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) (U.G.i c) U.G.ιO C 0).pull _
  obtain ⟨k, hpk⟩ := L₀.exists_landsIn p_z
  have h_coords := IsHomogeneousCoords.pull_iff.1 (rmAugNullMap_isHomogeneousCoords X k (.of K) p_z hpk)
  have hL₀_coords := hL₀.isHomogeneousCoords_transition hpk
  have hpt1 : ((p_z ≫ rmAugNullMap X) ≫ prod.fst) x₀ =
      (((C0.proj ()).left ≫ prod.fst) (rmAugNullMapToC0 X C0 z)) := by
    rw [← Scheme.Hom.comp_apply, ← Category.assoc (rmAugNullMapToC0 X C0),
      rmAugNullMapToC0_comp_proj, Category.assoc, Scheme.Hom.comp_apply, hpz]
  change (((C0.proj ()).left ≫ prod.fst) (rmAugNullMapToC0 X C0 z)) ∈
      (ProjSpace.hyperplaneBundle _).opens (Sum.inl s) ↔ _
  rw [← hpt1, ← landsIn_iff_mem, h_coords.landsIn_iff_isUnit (Sum.inl s)]
  dsimp only
  rw [isUnit_iff_ne_zero, pow_ne_zero_iff (by positivity), ← isUnit_iff_ne_zero,
    ← hL₀_coords.landsIn_iff_isUnit s, landsIn_iff_mem]
  change p_z x₀ ∈ rmThetaOpen X s ↔ z ∈ rmThetaOpen X s
  rw [hpz]

lemma unramifiedToYTame_preimage_W (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    unramifiedToYTame U c ⁻¹ᵁ (canonYTameUnrChart U hg c).W =
      unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0 := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  rw [canonYTameUnrChart_W_eq]
  ext y
  change (unramifiedToYTame U c ≫ prY_tame_unr U c ≫
      rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)) y ∈
      (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0) ↔ _
  rw [unramifiedToYTame_comp_prY_toNull, Scheme.Hom.comp_apply]
  exact mem_rmThetaOpen_iff_mem_rmAugC0Bundle_opens U c 0 (unramifiedToUab U c y)

lemma unramifiedToDZ_bijective (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    Function.Bijective (((unramifiedToYTame U c).appLE (canonYTameUnrChart U hg c).W
      (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0)
      (unramifiedToYTame_preimage_W U hg c).ge).hom) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have _ : IsProper (sY_tame_unr U c) := isProper_sY_tame_unr U c
  have _ : IsLocallyNoetherian (Y_tame_unr U c) :=
    LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
  have _ : IsNormalScheme (Y_tame_unr U c) := isNormalScheme_Y_tame_unr U c
  have _ : IsLocallyNoetherian (canonYTameUnrChart U hg c).W.toScheme :=
    isLocallyNoetherian_of_isOpenImmersion (canonYTameUnrChart U hg c).W.ι
  have _ : IsNormalScheme (canonYTameUnrChart U hg c).W.toScheme :=
    IsNormalScheme.of_isOpenImmersion (canonYTameUnrChart U hg c).W.ι
  refine openImmersion_appLE_bijective_of_codim_two (unramifiedToYTame U c)
    (canonYTameUnrChart U hg c).W (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0)
    (unramifiedToYTame_preimage_W U hg c) fun x hx ↦ ?_
  have hxU : (canonYTameUnrChart U hg c).W.ι x ∉ U_tame_unr U c := by
    rwa [← unramifiedToYTame_opensRange U c]
  have h2 := two_le_coheight_baseChange_rmMinCompactAug_boundary U.S.toUnr U.G.hιO hg
    (U.G.X c) (U.G.C_aug c) (U.G.hA3 c) U.S.flat_toUnr ((canonYTameUnrChart U hg c).W.ι x) hxU
  rwa [coheight_eq_of_isOpenImmersion (canonYTameUnrChart U hg c).W.ι] at h2

/-- Hartogs ring isomorphism `Γ(Y_tame_unr U c, D_Z.W) ≃+* Γ(unramifiedCurve U c, p_u ⁻¹ᵁ D_+(θ₀))`. -/
def unramifiedToDZEquiv (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    Γ(Y_tame_unr U c, (canonYTameUnrChart U hg c).W) ≃+*
      Γ(unramifiedCurve U c, unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  RingEquiv.ofBijective
    (((unramifiedToYTame U c).appLE (canonYTameUnrChart U hg c).W
      (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0)
      (unramifiedToYTame_preimage_W U hg c).ge).hom)
    (unramifiedToDZ_bijective U hg c)

lemma unramifiedToDZEquiv_apply (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F)
    (s : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      Γ(Y_tame_unr U c, (canonYTameUnrChart U hg c).W)) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    unramifiedToDZEquiv U hg c s =
      ((unramifiedToYTame U c).appLE (canonYTameUnrChart U hg c).W
        (unramifiedToUab U c ⁻¹ᵁ rmThetaOpen (U.G.X c) 0)
        (unramifiedToYTame_preimage_W U hg c).ge).hom s := rfl

end TameChartGeometry

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
