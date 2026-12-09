module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenCuspChart
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspChartHelpers
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspModuliBase
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Mathlib.Tactic.Lemma

/-!
# Algebraic & Smoothness Prerequisites for `xOneGen O hM'4 hM'`

Establishes:
- `smooth_yOneBaseRing`, `smooth_finiteChartGen`: smoothness of `Spec (finiteChart) ⟶ Spec O`
- `cuspChartιGen`, `cuspChartιGen_over`: open cusp chart `Spec (infChartGenCuspLoc) ⟶ xOneGen`
- `module_finite_infChartGenCuspLoc`, `locallyOfFinitePresentation_infChartGenCuspLoc`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section FiniteAndCuspAlg

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M']

omit [IsDiscreteValuationRing O] [Algebra ℤ_[2] O] in
lemma smooth_yOneBaseRing (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Smooth (Spec.algebraMap O (yOneBaseRing O M')) := by
  let Y := (EllObj.yOne (Spec (.of O)) M').base
  let _ : Y.Over (Spec (.of O)) := ⟨(EllObj.yOne (Spec (.of O)) M').structureMap⟩
  have _ : IsAffine Y := isAffine_yOneBase O hM'
  have hsm : Smooth (Y ↘ Spec (.of O)) :=
    EllObj.smooth_yOne_structureMap (Spec (.of O)) M'
      (spec_residueField_ne_zero_of_isUnit hM') hM'4
  have h_app : RingHom.Smooth ((Y ↘ Spec (.of O)).appLE ⊤ ⊤ le_top).hom :=
    HasRingHomProperty.appLE @Smooth (Y ↘ Spec (.of O)) hsm
      ⟨⊤, isAffineOpen_top (Spec (.of O))⟩ ⟨⊤, isAffineOpen_top Y⟩ le_top
  have h_inv : RingHom.Smooth (Scheme.ΓSpecIso (.of O)).inv.hom :=
    RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have h_top : (Y ↘ Spec (.of O)).appLE ⊤ ⊤ le_top =
      (EllObj.yOne (Spec (.of O)) M').structureMap.appTop := by
    simp [Scheme.Hom.appTop, Scheme.Hom.appLE]; exact Category.comp_id _
  rw [h_top] at h_app
  have heq : (algebraMap O (yOneBaseRing O M') : O →+* yOneBaseRing O M') =
      ((Scheme.ΓSpecIso (.of O)).inv ≫ (EllObj.yOne (Spec (.of O)) M').structureMap.appTop).hom := rfl
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (heq ▸ RingHom.Smooth.comp h_inv h_app)

lemma smooth_finiteChartGen [IsDomain (yOneBaseRing O M')] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Smooth (Spec.algebraMap O (projectiveLineNormalization.finiteChart O
      (xOneGenCoord O hM'4 hM'))) := by
  have hsm : RingHom.Smooth (algebraMap O (yOneBaseRing O M')) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mp (smooth_yOneBaseRing O hM'4 hM')
  let e := finiteChartGenEquivYOneBase O hM'4 hM'
  have h_bij : RingHom.Smooth e.symm.toRingHom :=
    RingHom.Smooth.of_bijective e.symm.bijective
  have h_comp_sm : RingHom.Smooth (e.symm.toRingHom.comp (algebraMap O (yOneBaseRing O M'))) :=
    RingHom.Smooth.comp hsm h_bij
  have hcomp : e.symm.toRingHom.comp (algebraMap O (yOneBaseRing O M')) =
      algebraMap O (projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM')) :=
    RingHom.ext fun r ↦ e.symm.commutes r
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (Eq.mp (congrArg RingHom.Smooth hcomp) h_comp_sm)

section WithDomain

variable [IsDomain (yOneBaseRing O M')] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))

def cuspChartιGen :
    Spec (.of (infChartGenCuspLoc O hM'4 hM')) ⟶ xOneGen O hM'4 hM' :=
  Spec.map (CommRingCat.ofHom (algebraMap _ (infChartGenCuspLoc O hM'4 hM'))) ≫
    projectiveLineNormalization.ιInfinity O (xOneGenCoord O hM'4 hM')

instance isOpenImmersion_cuspChartιGen :
    IsOpenImmersion (cuspChartιGen O hM'4 hM') := by
  dsimp only [cuspChartιGen]
  have := IsOpenImmersion.of_isLocalization (S := infChartGenCuspLoc O hM'4 hM')
    (1 + 1728 * sInfGen O hM'4 hM')
  infer_instance

omit [IsDiscreteValuationRing O] in
lemma cuspChartιGen_over :
    cuspChartιGen O hM'4 hM' ≫ (xOneGen O hM'4 hM' ↘ Spec (.of O)) =
      Spec.algebraMap O (infChartGenCuspLoc O hM'4 hM') := by
  dsimp only [cuspChartιGen]
  rw [Category.assoc, projectiveLineNormalization.ιInfinity_over,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

omit [IsDiscreteValuationRing O] in
lemma cuspBaseJToInfChartGen_apply_algebraMap (p : O[X]) :
    (cuspBaseJToInfChartGen O hM'4 hM') (algebraMap O[X] (cuspBaseJ O) p) =
      algebraMap _ (infChartGenCuspLoc O hM'4 hM') (polyInvToInfChartGen O hM'4 hM' p) := by
  dsimp only [cuspBaseJToInfChartGen]
  change IsLocalization.Away.lift (1 + 1728 * Polynomial.X) (isUnit_polyInvToCuspLoc O hM'4 hM')
    (algebraMap O[X] (cuspBaseJ O) p) = _
  rw [IsLocalization.Away.lift_eq]; rfl

lemma module_finite_infChartGenCuspLoc :
    let _ : Algebra (cuspBaseJ O) (infChartGenCuspLoc O hM'4 hM') :=
      (cuspBaseJToInfChartGen O hM'4 hM').toRingHom.toAlgebra
    Module.Finite (cuspBaseJ O) (infChartGenCuspLoc O hM'4 hM') := by
  classical
  intro instAlg
  let D := projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')
  let B := infChartGenCuspLoc O hM'4 hM'
  let _ : Algebra O[X] D := (polyInvToInfChartGen O hM'4 hM').toAlgebra
  have hfin_OD : Module.Finite O[X] D := polyInvToInfChartGen_finite O hM'4 hM'
  obtain ⟨s, hs⟩ := hfin_OD.fg_top
  refine ⟨⟨s.image (algebraMap D B), eq_top_iff.mpr fun b _ ↦ ?_⟩⟩
  obtain ⟨k, d, hd⟩ := IsLocalization.Away.surj (1 + 1728 * sInfGen O hM'4 hM') b
  let invG : cuspBaseJ O :=
    IsLocalization.mk' (cuspBaseJ O) 1
      (⟨1 + 1728 * Polynomial.X, Submonoid.mem_powers _⟩ :
        Submonoid.powers (1 + 1728 * Polynomial.X : O[X]))
  have hinv : invG * algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X) = 1 := by
    dsimp only [invG]
    rw [mul_comm]
    exact (IsLocalization.mk'_spec' (cuspBaseJ O) (1 : O[X])
      ⟨1 + 1728 * Polynomial.X, Submonoid.mem_powers _⟩).trans (map_one _)
  have h1728 : (cuspBaseJToInfChartGen O hM'4 hM')
      (algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X)) =
      algebraMap D B (1 + 1728 * sInfGen O hM'4 hM') := by
    rw [cuspBaseJToInfChartGen_apply_algebraMap O hM'4 hM', map_add, map_one, map_mul, map_ofNat,
      polyInvToInfChartGen_X]
  have hpow : algebraMap D B (1 + 1728 * sInfGen O hM'4 hM') ^ k *
      (cuspBaseJToInfChartGen O hM'4 hM') (invG ^ k) = 1 := by
    rw [← h1728, ← map_pow]
    change (cuspBaseJToInfChartGen O hM'4 hM')
        ((algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X)) ^ k) *
      (cuspBaseJToInfChartGen O hM'4 hM') (invG ^ k) = 1
    rw [← map_mul]
    have h1 : (algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X)) ^ k * invG ^ k = 1 := by
      rw [← mul_pow, mul_comm _ invG, hinv, one_pow]
    rw [h1, map_one]
  have hb_eq : b = (cuspBaseJToInfChartGen O hM'4 hM') (invG ^ k) * algebraMap D B d := by
    have hmul : b * (algebraMap D B (1 + 1728 * sInfGen O hM'4 hM') ^ k *
        (cuspBaseJToInfChartGen O hM'4 hM') (invG ^ k)) =
        algebraMap D B d * (cuspBaseJToInfChartGen O hM'4 hM') (invG ^ k) := by
      rw [← mul_assoc, hd]
    calc b = b * (algebraMap D B (1 + 1728 * sInfGen O hM'4 hM') ^ k *
          (cuspBaseJToInfChartGen O hM'4 hM') (invG ^ k)) := by rw [hpow, mul_one]
      _ = algebraMap D B d * (cuspBaseJToInfChartGen O hM'4 hM') (invG ^ k) := hmul
      _ = (cuspBaseJToInfChartGen O hM'4 hM') (invG ^ k) * algebraMap D B d := mul_comm _ _
  have hsmul_mem : ∀ (c : cuspBaseJ O) {y : B},
      y ∈ Submodule.span (cuspBaseJ O) ((s.image (algebraMap D B) : Finset B) : Set B) →
      (cuspBaseJToInfChartGen O hM'4 hM') c * y ∈
        Submodule.span (cuspBaseJ O) ((s.image (algebraMap D B) : Finset B) : Set B) := by
    intro c y hy
    have hc := Submodule.smul_mem _ c hy
    rwa [@Algebra.smul_def (cuspBaseJ O) B _ _ instAlg c y] at hc
  rw [hb_eq]
  refine hsmul_mem (invG ^ k) ?_
  have hd_mem : d ∈ Submodule.span O[X] (s : Set D) := hs ▸ Submodule.mem_top
  clear hb_eq hd hpow h1728 hinv invG k
  induction hd_mem using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  | zero =>
      rw [(algebraMap D B).map_zero]
      exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
      rw [(algebraMap D B).map_add]
      exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
      have hcompat : algebraMap D B (r • x) =
          (cuspBaseJToInfChartGen O hM'4 hM') (algebraMap O[X] (cuspBaseJ O) r) *
            algebraMap D B x := by
        rw [@Algebra.smul_def O[X] D _ _ _, (algebraMap D B).map_mul]
        change algebraMap D B (polyInvToInfChartGen O hM'4 hM' r) * algebraMap D B x =
          (cuspBaseJToInfChartGen O hM'4 hM') (algebraMap O[X] (cuspBaseJ O) r) * algebraMap D B x
        rw [cuspBaseJToInfChartGen_apply_algebraMap O hM'4 hM']
      rw [hcompat]
      exact hsmul_mem (algebraMap O[X] (cuspBaseJ O) r) hx

lemma locallyOfFinitePresentation_infChartGenCuspLoc :
    LocallyOfFinitePresentation (Spec.algebraMap O (infChartGenCuspLoc O hM'4 hM')) := by
  let toB := (cuspBaseJToInfChartGen O hM'4 hM').toRingHom
  let _ : Algebra (cuspBaseJ O) (infChartGenCuspLoc O hM'4 hM') := toB.toAlgebra
  exact locallyOfFinitePresentation_of_finite_away O (1 + 1728 * Polynomial.X)
    (infChartGenCuspLoc O hM'4 hM') toB (RingHom.ext (cuspBaseJToInfChartGen O hM'4 hM').commutes)
    (module_finite_infChartGenCuspLoc O hM'4 hM')

end WithDomain

end FiniteAndCuspAlg

end Lib.HilbertModularForms.Geometry.Classical.X1
