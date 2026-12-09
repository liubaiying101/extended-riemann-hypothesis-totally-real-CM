module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldFiberDualityInput
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HigherDirectImageCech
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.IterCupGlobalAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.IterCupTwoTorsionFree
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AffineGluing
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechBaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertConstantDim
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TopDirectImageIso
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDim
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Invertible

/-!
# Affine Bijectivity of `exposedIterCupExtOfTF` over Integral Schemes with `2 ≠ 0`

Replaces `IsUnit (2 : Γ(S, U))` in `IterCupGlobalAux.exposedIterCupExt_bijective_over_affine` with
`[IsIntegral S]` and `(2 : Γ(S, ⊤)) ≠ 0`, handling characteristic-2 residue fields via
`exposedIterCupExtOfTF_baseChange_injective_field`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

attribute [local instance] unitCohModule

lemma twoTorsionFree_of_projective_of_two_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (h2 : (2 : R) ≠ 0) {M : Type*} [AddCommGroup M] [Module R M] [Module.Projective R M] :
    ∀ y : M, y + y = 0 → y = 0 := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination R (id : M → M)) LinearMap.id
    (fun m ↦ ⟨Finsupp.single m 1, by simp⟩)
  intro y hy
  have h2y : (2 : R) • y = 0 := by rwa [two_smul]
  have h2sy : (2 : R) • s y = 0 := by rw [← _root_.map_smul, h2y, map_zero]
  have hsy0 : s y = 0 := by
    ext m
    have hm : (2 : R) * (s y m) = 0 := by
      have := congrArg (fun f : M →₀ R ↦ f m) h2sy
      simpa [Finsupp.smul_apply, smul_eq_mul] using this
    exact (mul_eq_zero.mp hm).resolve_left h2
  have hid := LinearMap.congr_fun hs y
  rw [LinearMap.comp_apply, LinearMap.id_apply, hsy0, map_zero] at hid
  exact hid.symm

lemma twoTorsionFree_of_linearEquiv {R : Type*} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (htf : ∀ y : M, y + y = 0 → y = 0) : ∀ z : N, z + z = 0 → z = 0 := by
  intro z hz
  apply e.symm.injective
  rw [map_zero]
  exact htf (e.symm z) (by rw [← map_add, hz, map_zero])

lemma twoTorsionFree_of_projective_open {S : Scheme.{0}} [IsIntegral S]
    (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) {U : S.Opens} (hU : IsAffineOpen U)
    {M : Type*} [AddCommGroup M] [Module Γ(S, U) M] [Module.Projective Γ(S, U) M] :
    ∀ y : M, y + y = 0 → y = 0 := by
  by_cases hne : Nonempty U
  · have : IsDomain Γ(S, U) := IsIntegral.component_integral U
    have h2U : (2 : Γ(S, U)) ≠ 0 := fun h0 ↦
      h2_ne (map_injective_of_isIntegral S (homOfLE le_top : U ⟶ ⊤)
        (by simpa only [map_ofNat, map_zero] using h0))
    exact twoTorsionFree_of_projective_of_two_ne_zero h2U
  · have hEmpty : IsEmpty U := not_nonempty_iff.mp hne
    have hSubR : Subsingleton Γ(S, U) := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(S, U)
      let p : PrimeSpectrum Γ(S, U) := ⟨m, hm.isPrime⟩
      exact hEmpty.false (hU.isoSpec.inv p)
    intro y _
    have h10 : (1 : Γ(S, U)) = 0 := Subsingleton.elim 1 0
    calc y = (1 : Γ(S, U)) • y := (one_smul _ y).symm
      _ = (0 : Γ(S, U)) • y := by rw [h10]
      _ = 0 := zero_smul _ y

lemma twoTorsionFree_topCoh_preimage {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {M : InvertibleSheaf A.toScheme} {d : ℕ}
    {s : Fin d → Γ(M.obj, ⊤)} (hF : FieldFiberDualityInput A g M s)
    {U : S.Opens} (hU : IsAffineOpen U) :
    ∀ y : Cohomology (SheafOfModules.unit (A.toOver.hom ⁻¹ᵁ U).toScheme.ringCatSheaf) g,
      y + y = 0 → y = 0 := by
  let W := A.toOver.hom ⁻¹ᵁ U
  let _ : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
  have hproj : Module.Projective Γ(S, U) Γ((topDirectImageUnit A hF).obj, U) :=
    ((Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen _).mp
      ((InvertibleSheaf.toFiniteLocallyFree S).obj (topDirectImageUnit A hF)).property U hU).2
  have htfG : ∀ y : Γ((topDirectImageUnit A hF).obj, U), y + y = 0 → y = 0 :=
    twoTorsionFree_of_projective_open h2_ne hU
  exact twoTorsionFree_of_linearEquiv (higherDirectImageSectionsLinearEquiv A g hU) htfG

private lemma rankAtStalk_ext_of_proj' {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (n : ℕ) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) (⋀[R]^n M) p = (Module.rankAtStalk (R := R) M p).choose n :=
  exteriorPower.rankAtStalk_eq_choose n p

private lemma smooth_baseChange_loc' {S S' : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (f : S' ⟶ S) :
    SmoothOfRelativeDimension g (A.baseChange f).toOver.hom := by
  rw [AbelianScheme.smoothOfRelativeDimension_iff]; intro q; rw [AbelianScheme.relativeDimension_baseChange]
  exact (AbelianScheme.smoothOfRelativeDimension_iff (A := A) (n := g)).mp ‹_› _

private lemma finrank_fiber_unit_baseChange' {S : Scheme.{0}} (A : AbelianScheme S)
    {n r : ℕ} {U : S.Opens} (hU : IsAffineOpen U)
    (hfib : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) n) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ n
      Module.finrank K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) n) = r) :
    let AU := A.baseChange hU.fromSpec
    ∀ p : PrimeSpectrum Γ(S, U),
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of Γ(S, U)))
          (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) p.asIdeal.ResidueField))))).obj
            (SheafOfModules.unit AU.toScheme.ringCatSheaf)) n) = r := by
  intro AU p
  let K := p.asIdeal.ResidueField
  let fp : Spec (.of K) ⟶ Spec (.of Γ(S, U)) := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) K))
  let eBC : (Limits.pullback AU.toOver.hom fp) ≅ (A.baseChange (fp ≫ hU.fromSpec)).toScheme :=
    pullbackLeftPullbackSndIso A.toOver.hom hU.fromSpec fp
  let _ : (Limits.pullback AU.toOver.hom fp).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let _ : (A.baseChange (fp ≫ hU.fromSpec)).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange (fp ≫ hU.fromSpec)).toOver.hom⟩
  have : eBC.hom.IsOver (Spec (.of K)) := ⟨pullbackLeftPullbackSndIso_hom_snd A.toOver.hom hU.fromSpec fp⟩
  let _ : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst AU.toOver.hom fp)).obj
      (SheafOfModules.unit AU.toScheme.ringCatSheaf)) n) := cohomologyBaseModule K (Limits.pullback AU.toOver.hom fp) _ n
  let _ : Module K (Cohomology (SheafOfModules.unit (A.baseChange (fp ≫ hU.fromSpec)).toScheme.ringCatSheaf) n) :=
    cohomologyBaseModule K (A.baseChange (fp ≫ hU.fromSpec)).toScheme _ n
  let eMod : (Scheme.Modules.pullback (pullback.fst AU.toOver.hom fp)).obj
        (SheafOfModules.unit AU.toScheme.ringCatSheaf) ≅
      (Scheme.Modules.pullback eBC.hom).obj
        (SheafOfModules.unit (A.baseChange (fp ≫ hU.fromSpec)).toScheme.ringCatSheaf) :=
    Scheme.Modules.pullbackObjUnitIso (pullback.fst AU.toOver.hom fp) ≪≫ (Scheme.Modules.pullbackObjUnitIso eBC.hom).symm
  let e1 := cohomologyBaseLinearEquivOfIso K eMod n
  let e2 := eBC.hom.cohomologyPullbackBaseLinearEquivOfIsIso K
    (SheafOfModules.unit (A.baseChange (fp ≫ hU.fromSpec)).toScheme.ringCatSheaf) n
  exact (e1.trans e2).finrank_eq.trans (hfib K (fp ≫ hU.fromSpec))

/-- Over every affine open `U ⊆ S` of a locally Noetherian integral scheme `S` with
`(2 : Γ(S, ⊤)) ≠ 0`, `exposedIterCupExtOfTF` is bijective (including over char 2 fibers!). -/
theorem exposedIterCupExtOfTF_bijective_over_affine {S : Scheme.{0}} [IsLocallyNoetherian S]
    [IsIntegral S] (h2_ne : (2 : Γ(S, ⊤)) ≠ 0) (A : AbelianScheme S) {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] {M : InvertibleSheaf A.toScheme} {d : ℕ}
    {s : Fin d → Γ(M.obj, ⊤)} (hF : FieldFiberDualityInput A g M s) {U : S.Opens}
    (hU : IsAffineOpen U) :
    let W := A.toOver.hom ⁻¹ᵁ U
    letI : W.toScheme.Over (Spec (.of Γ(S, U))) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
    have : CompactSpace W.toScheme := compactSpace_preimage_of_affine A hU
    have : IsSeparated (W.toScheme ↘ Spec (.of Γ(S, U))) := isSeparated_preimage_of_affine A hU
    Function.Bijective (exposedIterCupExtOfTF Γ(S, U) W.toScheme g
      (twoTorsionFree_topCoh_preimage h2_ne A hF hU)) := by
  dsimp only
  let R : Type := Γ(S, U)
  let W := A.toOver.hom ⁻¹ᵁ U
  let instW : W.toScheme.Over (Spec (.of R)) := ⟨(A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom⟩
  have : CompactSpace W.toScheme := compactSpace_preimage_of_affine A hU
  have : IsSeparated (W.toScheme ↘ Spec (.of R)) := isSeparated_preimage_of_affine A hU
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : _root_.IsReduced R := IsReduced.component_reduced U
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let AU := A.baseChange hU.fromSpec
  let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
  have : CompactSpace AU.toScheme := QuasiCompact.compactSpace_of_compactSpace AU.toOver.hom
  have : IsSeparated (AU.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated AU.toOver.hom)
  have hfib1 : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) 1) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ 1
      Module.finrank K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) 1) = g := by
    intro K _ f; have := smooth_baseChange_loc' A g f; exact finrank_cohomology_one_abelian_field K (A.baseChange f) g
  have hfibg : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) g) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ g
      Module.finrank K (Cohomology (SheafOfModules.unit (A.baseChange f).toScheme.ringCatSheaf) g) = 1 :=
    fun K _ f ↦ hF.finrank_unit_top K f
  have hfp1 := finrank_fiber_unit_baseChange' A hU hfib1
  have hfpg := finrank_fiber_unit_baseChange' A hU hfibg
  let T_AU : FiniteLocallyFreeSheaf AU.toScheme :=
    (InvertibleSheaf.toFiniteLocallyFree AU.toScheme).obj (InvertibleSheaf.trivial AU.toScheme)
  let eT_AU : T_AU.obj ≅ SheafOfModules.unit AU.toScheme.ringCatSheaf :=
    eqToIso (InvertibleSheaf.trivial_obj AU.toScheme) ≪≫ TauCeti.SheafOfModules.freePUnitIsoUnit AU.toScheme.ringCatSheaf
  have hfib_flf : ∀ (n r : ℕ),
      (∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
              (SheafOfModules.unit AU.toScheme.ringCatSheaf)) n) = r) →
      ∀ p : PrimeSpectrum R, Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj T_AU.obj) n) = r := by
    intro n r hr p
    let f_p := Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))
    let _ : (Limits.pullback AU.toOver.hom f_p).Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
    let eMod := (Scheme.Modules.pullback (pullback.fst AU.toOver.hom f_p)).mapIso eT_AU
    exact (cohomologyBaseLinearEquivOfIso p.asIdeal.ResidueField eMod n).finrank_eq.trans (hr p)
  obtain ⟨hfin1T, hproj1T, hrk1T, -⟩ := grauert_constant_fiber_dim_affine AU T_AU 1 g (hfib_flf 1 g hfp1)
  obtain ⟨hfingT, hprojgT, hrkgT, -⟩ := grauert_constant_fiber_dim_affine AU T_AU g 1 (hfib_flf g 1 hfpg)
  let _ : Module R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) := cohomologyBaseModule R AU.toScheme _ 1
  let _ : Module R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) := cohomologyBaseModule R AU.toScheme _ g
  let eC1 := cohomologyBaseLinearEquivOfIso R eT_AU 1
  let eCg := cohomologyBaseLinearEquivOfIso R eT_AU g
  have hfin1 : Module.Finite R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) := Module.Finite.equiv eC1
  have hproj1 : Module.Projective R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) := Module.Projective.of_equiv eC1
  have hrk1 : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1) p = g :=
    fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv eC1.symm) p).trans (hrk1T p)
  have hfing : Module.Finite R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) := Module.Finite.equiv eCg
  have hprojg : Module.Projective R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) := Module.Projective.of_equiv eCg
  have hrkg : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) p = 1 :=
    fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv eCg.symm) p).trans (hrkgT p)
  have hrkExt : ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (R := R) (⋀[R]^g (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) 1)) p =
      Module.rankAtStalk (R := R) (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g) p := by
    intro p; rw [rankAtStalk_ext_of_proj' g p, hrk1 p, Nat.choose_self, hrkg p]
  have htfAU : ∀ y : Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) g, y + y = 0 → y = 0 :=
    twoTorsionFree_of_projective_open h2_ne hU
  have := smooth_baseChange_loc' A g hU.fromSpec
  have hAU_bij : Function.Bijective (exposedIterCupExtOfTF R AU.toScheme g htfAU) := by
    refine bijective_of_residueField_baseChange_injective_proj
      (exposedIterCupExtOfTF R AU.toScheme g htfAU) hrkExt fun p ↦ ?_
    let K := p.asIdeal.ResidueField
    let fp : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let Ap := AU.baseChange fp
    let g_p : Ap.toScheme ⟶ AU.toScheme := pullback.fst AU.toOver.hom fp
    let Hp : IsPullback g_p (Ap.toScheme ↘ Spec (.of K)) AU.toOver.hom fp := IsPullback.of_hasPullback AU.toOver.hom fp
    let _ : Ap.toScheme.Over (Spec (.of K)) := ⟨Ap.toOver.hom⟩
    have : CompactSpace Ap.toScheme := QuasiCompact.compactSpace_of_compactSpace Ap.toOver.hom
    have : IsSeparated (Ap.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated Ap.toOver.hom)
    have := smooth_baseChange_loc' AU g fp
    have hb1 : Function.Bijective (cechPullbackBaseChange R K g_p Hp 1) :=
      cechPullbackBaseChange_bijective R K AU g_p Hp 1 g hfp1
    exact exposedIterCupExtOfTF_baseChange_injective_field R K Ap g g_p Hp htfAU hb1
  have : IsAffine U.toScheme := hU
  have hpbRest := (isPullback_morphismRestrict A.toOver.hom U).flip
  let gU : AU.toScheme ⟶ W.toScheme :=
    hpbRest.lift (pullback.fst A.toOver.hom hU.fromSpec) (AU.toOver.hom ≫ hU.isoSpec.inv)
      (by rw [Category.assoc]; exact pullback.condition)
  have hgU_fst : gU ≫ (A.toOver.hom ⁻¹ᵁ U).ι = pullback.fst A.toOver.hom hU.fromSpec :=
    hpbRest.lift_fst _ _ _
  have hgU_snd : gU ≫ (A.toOver.hom ∣_ U) = AU.toOver.hom ≫ hU.isoSpec.inv :=
    hpbRest.lift_snd _ _ _
  have hpb' : IsPullback gU AU.toOver.hom (A.toOver.hom ∣_ U) hU.isoSpec.inv :=
    IsPullback.of_right (by rw [hgU_fst]; exact IsPullback.of_hasPullback _ _)
      hgU_snd hpbRest
  have : IsIso gU := MorphismProperty.of_isPullback hpb'.flip inferInstance
  let gInv : W.toScheme ⟶ AU.toScheme := inv gU
  have hsp : Spec.map (CommRingCat.ofHom (algebraMap R R)) = 𝟙 (Spec (.of R)) := by
    change Spec.map (𝟙 (.of R)) = _; exact Spec.map_id _
  have hgInv_isOver : gInv.IsOver (Spec (.of R)) := ⟨by
    have hgU_over : gU ≫ (W.toScheme ↘ Spec (.of R)) = AU.toOver.hom := by
      change gU ≫ (A.toOver.hom ∣_ U) ≫ hU.isoSpec.hom = AU.toOver.hom
      rw [← Category.assoc, hgU_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change gInv ≫ AU.toOver.hom = _
    rw [← hgU_over, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]⟩
  have hgInv_over : gInv ≫ AU.toOver.hom =
      (W.toScheme ↘ Spec (.of R)) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R)) := by
    rw [hsp, Category.comp_id]; exact hgInv_isOver.1
  have HgInv : IsPullback gInv (W.toScheme ↘ Spec (.of R)) AU.toOver.hom
      (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap R R))) := by rw [hsp]; infer_instance
    exact IsPullback.of_horiz_isIso ⟨hgInv_over⟩
  have hbij_bc (n r : ℕ)
      (hr : ∀ p : PrimeSpectrum R,
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
              (SheafOfModules.unit AU.toScheme.ringCatSheaf)) n) = r) :
      Function.Bijective (@exposedCechPullbackHom R _ W.toScheme AU.toScheme instW _ _ _ _ _
        gInv hgInv_isOver n) := by
    let _ : Module R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) n) := cohomologyBaseModule R AU.toScheme _ n
    let _ : Module R (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) n) := cohomologyBaseModule R W.toScheme _ n
    have hbc := cechPullbackBaseChange_bijective R R AU gInv HgInv n r hr
    let eLid := (TensorProduct.lid R (Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) n)).symm
    have heq : overOfBaseChange R R (Y := W.toScheme) = instW := by
      dsimp only [overOfBaseChange, instW]; congr 1; rw [hsp, Category.comp_id]; rfl
    have hbc_over : ∀ (o₁ o₂ : W.toScheme.Over (Spec (.of R))), o₁ = o₂ →
        ∀ (h1 : IsSeparated o₁.hom) (h2 : IsSeparated o₂.hom)
          (o1 : @Scheme.Hom.IsOver _ _ gInv (Spec (.of R)) o₁ _) (o2 : @Scheme.Hom.IsOver _ _ gInv (Spec (.of R)) o₂ _)
          (u : Cohomology (SheafOfModules.unit AU.toScheme.ringCatSheaf) n),
          @exposedCechPullbackHom R _ W.toScheme AU.toScheme o₁ _ _ _ h1 _ gInv o1 n u =
            @exposedCechPullbackHom R _ W.toScheme AU.toScheme o₂ _ _ _ h2 _ gInv o2 n u := by
      rintro o₁ _ rfl _ _ _ _ _; rfl
    have hfun : (⇑(@exposedCechPullbackHom R _ W.toScheme AU.toScheme instW _ _ _ _ _ gInv hgInv_isOver n)) =
        ⇑(cechPullbackBaseChange R R gInv HgInv n) ∘ ⇑eLid := by
      funext u; dsimp only [Function.comp_apply, eLid, TensorProduct.lid_symm_apply]
      exact (hbc_over instW (overOfBaseChange R R) heq.symm _ (isSeparatedOfBaseChange R R)
        hgInv_isOver (isOverOfBaseChange R R gInv HgInv) u).trans
        ((one_smul R _).symm.trans (cechPullbackBaseChange_tmul R R gInv HgInv n 1 u).symm)
    rw [hfun]; exact hbc.comp eLid.bijective
  let _ : Module R (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) 1) := cohomologyBaseModule R W.toScheme _ 1
  let _ : Module R (Cohomology (SheafOfModules.unit W.toScheme.ringCatSheaf) g) := cohomologyBaseModule R W.toScheme _ g
  have hpb1 := hbij_bc 1 g hfp1
  have hpbg := hbij_bc g 1 hfpg
  have hL_bij : Function.Bijective
      ((exposedCechPullbackHom R gInv g).comp (exposedIterCupExtOfTF R AU.toScheme g htfAU)) :=
    hpbg.comp hAU_bij
  rw [exposedCechPullbackHom_iterCupExtOfTF R gInv g
    (twoTorsionFree_topCoh_preimage h2_ne A hF hU) htfAU] at hL_bij
  exact (Function.Bijective.of_comp_iff
    (exposedIterCupExtOfTF R W.toScheme g (twoTorsionFree_topCoh_preimage h2_ne A hF hU))
    ((LinearEquiv.ofBijective _ hpb1).exteriorPower g).bijective).mp hL_bij

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
