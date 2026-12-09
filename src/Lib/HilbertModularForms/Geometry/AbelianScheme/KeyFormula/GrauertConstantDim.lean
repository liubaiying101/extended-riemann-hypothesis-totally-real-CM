module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Lib.HilbertModularForms.Geometry.Crystalline.ProperCohomologyFinite
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Grauert Constant-Fiber-Dimension Theorem for Vector Bundles on Abelian Schemes

1. `abelian_finiteLocallyFree_flat_stalk`: every finite locally free sheaf on an abelian scheme
   `A → Spec R` has `R`-flat stalks.
2. `grauert_constant_fiber_dim_affine`: affine Grauert local freeness, constant rank, and
   vanishing for `H^n(A, F)` when `dim_{κ(p)} H^n(A_p, F_p) = r` is constant.
3. `higherDirectImage_of_constant_fiber_dim`: global version for `R^n π_* F` over any reduced
   locally Noetherian base `S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Every finite locally free sheaf on an abelian scheme `A → Spec R` has `R`-flat stalks. -/
theorem abelian_finiteLocallyFree_flat_stalk {R : Type} [CommRing R]
    (A : AbelianScheme (Spec (.of R))) (F : FiniteLocallyFreeSheaf A.toScheme) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    ∀ x : A.toScheme, Module.Flat R (F.obj.presheaf.stalk x) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  intro x
  obtain ⟨_, ⟨W₀, hW, rfl⟩, hxW, -⟩ :=
    A.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : A.toScheme.Opens := W₀
  have hAffW : IsAffine W.toScheme := hW
  have hflat : Flat (W.ι ≫ A.toOver.hom) := inferInstance
  have hφFlat : ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ A.toOver.hom).appTop).hom.Flat := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)).comp
      (Scheme.Hom.flat_appTop (W.ι ≫ A.toOver.hom))
  let _ : Algebra R Γ(W.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ A.toOver.hom).appTop).hom.toAlgebra
  have hFlatW : Module.Flat R Γ(W.toScheme, ⊤) := RingHom.flat_algebraMap_iff.mp hφFlat
  let V : A.toScheme.Opens := W.ι ''ᵁ ⊤
  have hVW : V = W := W.ι.image_top_eq_opensRange.trans W.opensRange_ι
  have hVaff : IsAffineOpen V := hVW ▸ hW
  have hxV : x ∈ V := hVW ▸ hxW
  have hFqc : F.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent A.toScheme).obj F).property
  have hFproj : Module.Projective Γ(A.toScheme, V) Γ(F.obj, V) :=
    ((Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen F.obj).mp F.property V hVaff).2
  let _ : Algebra R Γ(A.toScheme, V) :=
    ((A.toScheme.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  let _ : Module R Γ(F.obj, V) := sectionsBaseModule R F.obj V
  have hTower : IsScalarTower R Γ(A.toScheme, V) Γ(F.obj, V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let eRing : Γ(A.toScheme, V) ≃ₗ[R] Γ(W.toScheme, ⊤) :=
    { toFun := fun s ↦ (W.ι.appIso ⊤).hom.hom s
      invFun := fun s ↦ (W.ι.appIso ⊤).inv.hom s
      left_inv := fun s ↦ ConcreteCategory.congr_hom (W.ι.appIso ⊤).hom_inv_id s
      right_inv := fun s ↦ ConcreteCategory.congr_hom (W.ι.appIso ⊤).inv_hom_id s
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun r s ↦ by
        rw [RingHom.id_apply]
        change (W.ι.appIso ⊤).hom.hom (((A.toScheme.baseRingToStructurePresheaf R).app (op V)).hom r * s) =
          algebraMap R Γ(W.toScheme, ⊤) r * (W.ι.appIso ⊤).hom.hom s
        rw [map_mul]
        congr 1
        rw [Scheme.baseRingToStructurePresheaf_app]
        have hbase : CommRingCat.ofHom (baseRingToGlobalSections R A.toScheme) =
            (Scheme.ΓSpecIso (.of R)).inv ≫ A.toOver.hom.appTop := by
          ext c; exact baseRingToGlobalSections_apply R A.toScheme c
        change (W.ι.appIso ⊤).hom.hom
            (A.toScheme.presheaf.map V.leTop.op (baseRingToGlobalSections R A.toScheme r)) =
          ((Scheme.ΓSpecIso (.of R)).inv ≫ (W.ι ≫ A.toOver.hom).appTop).hom r
        rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← hbase,
          CommRingCat.comp_apply, CommRingCat.ofHom_apply, Scheme.Hom.appIso_hom,
          Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE,
          ← ConcreteCategory.comp_apply]
        have hcomp : A.toScheme.presheaf.map V.leTop.op ≫
            (W.ι.appLE (W.ι ''ᵁ ⊤) (W.ι ⁻¹ᵁ (W.ι ''ᵁ ⊤)) le_rfl ≫
              W.toScheme.presheaf.map (eqToHom (by simp)).op) =
            W.ι.appLE ⊤ (W.ι ⁻¹ᵁ ⊤) le_rfl := by
          rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
        exact ConcreteCategory.congr_hom hcomp (baseRingToGlobalSections R A.toScheme r) }
  have : Module.Flat R Γ(A.toScheme, V) := Module.Flat.of_linearEquiv eRing
  have : Module.Flat R Γ(F.obj, V) := Module.Flat.trans R Γ(A.toScheme, V) Γ(F.obj, V)
  exact flat_stalk_of_flat_sections R F.obj hVaff ⟨x, hxV⟩

/-- **Affine Grauert for constant fiber cohomology dimension:** over a reduced Noetherian ring `R`,
for any abelian scheme `A → Spec R` and finite locally free `F`, if `dim_{κ(p)} H^n(A_p, F_p) = r`
for all `p : PrimeSpectrum R`, then `H^n(A, F)` is finite projective over `R` of constant rank `r`,
and subsingleton when `r = 0`. -/
theorem grauert_constant_fiber_dim_affine {R : Type} [CommRing R] [IsNoetherianRing R]
    [IsReduced R] (A : AbelianScheme (Spec (.of R))) (F : FiniteLocallyFreeSheaf A.toScheme)
    (n r : ℕ)
    (hfib : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      ∀ p : PrimeSpectrum R,
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj F.obj) n) = r) :
    letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
    letI : Module R (Cohomology F.obj n) := cohomologyBaseModule R A.toScheme F.obj n
    Module.Finite R (Cohomology F.obj n) ∧
    Module.Projective R (Cohomology F.obj n) ∧
    (∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (Cohomology F.obj n) p = r) ∧
    (r = 0 → Subsingleton (Cohomology F.obj n)) := by
  let _ : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
  have : IsProper (A.toScheme ↘ Spec (.of R)) := A.isProper
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have : A.toScheme.IsSeparated := Scheme.IsSeparated.of_isSeparated A.toOver.hom
  have : F.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent A.toScheme).obj F).property
  have : F.obj.IsFinitePresentation := F.property.2
  have : F.obj.IsFiniteType := inferInstance
  have hflat := abelian_finiteLocallyFree_flat_stalk A F
  have hfin : ∀ q : ℕ, Module.Finite R (Cohomology F.obj q) :=
    fun q ↦ finite_cohomology_of_isProper R F.obj q
  have hlc : IsLocallyConstant fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (A.toScheme ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj F.obj) n) := by
    rw [show (fun p : PrimeSpectrum R ↦ _) = fun _ ↦ r from funext hfib]
    exact IsLocallyConstant.const r
  have hproj : Module.Projective R (Cohomology F.obj n) :=
    projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber F.obj hflat hfin hlc
  have hrk : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (Cohomology F.obj n) p = r :=
    fun p ↦ (rankAtStalk_cohomology_eq_finrank_cohomology_fiber F.obj hflat hfin hlc p).trans (hfib p)
  refine ⟨hfin n, hproj, hrk, fun hr0 ↦ ?_⟩
  refine (Module.support_eq_empty_iff (R := R)).mp (Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_)
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct] at hp
  have hdim0 : Module.finrank p.asIdeal.ResidueField
      (p.asIdeal.ResidueField ⊗[R] Cohomology F.obj n) = 0 := by
    rw [← Module.rankAtStalk_eq, hrk p, hr0]
  have : Module.Finite p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] Cohomology F.obj n) :=
    Module.Finite.base_change R _ _
  exact not_nontrivial_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hdim0) hp

/-- **Global Grauert for constant fiber cohomology dimension:** over any reduced locally Noetherian
scheme `S`, if `dim_K H^n(A_K, F_K) = r` on every field fiber `f : Spec K ⟶ S`, then
`R^n π_* F` is finite locally free of constant rank `r`, and `IsZero` when `r = 0`. -/
private lemma finrank_eq_of_linearEquiv {K M₁ M₂ : Type} [Field K]
    [AddCommGroup M₁] [AddCommGroup M₂] [Module K M₁] [Module K M₂]
    (e : M₁ ≃ₗ[K] M₂) : Module.finrank K M₁ = Module.finrank K M₂ :=
  LinearEquiv.finrank_eq e

theorem higherDirectImage_of_constant_fiber_dim
    {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    (A : AbelianScheme S) (F : FiniteLocallyFreeSheaf A.toScheme) (n r : ℕ)
    (hfib : ∀ (K : Type) [Field K] (f : Spec (.of K) ⟶ S),
      letI : (A.baseChange f).toScheme.Over (Spec (.of K)) := ⟨(A.baseChange f).toOver.hom⟩
      letI : Module K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj F.obj) n) :=
        cohomologyBaseModule K (A.baseChange f).toScheme _ n
      Module.finrank K (Cohomology ((Scheme.Modules.pullback (pullback.fst A.toOver.hom f)).obj F.obj) n) = r) :
    ∃ (hflf : Scheme.Modules.isFiniteLocallyFree S ((A.toOver.hom.higherDirectImage n).obj F.obj)),
      (∀ x : S, FiniteLocallyFreeSheaf.rank ⟨_, hflf⟩ x = r) ∧
      (r = 0 → IsZero ((A.toOver.hom.higherDirectImage n).obj F.obj)) := by
  have : F.obj.IsQuasicoherent :=
    ((FiniteLocallyFreeSheaf.toQuasicoherent A.toScheme).obj F).property
  have hAff (U : S.Opens) (hU : IsAffineOpen U) :
      let R : Type := Γ(S, U)
      let AU := A.baseChange hU.fromSpec
      let FU : FiniteLocallyFreeSheaf AU.toScheme :=
        (FiniteLocallyFreeSheaf.pullback (pullback.fst A.toOver.hom hU.fromSpec)).obj F
      letI : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
      letI : Module R (Cohomology FU.obj n) := cohomologyBaseModule R AU.toScheme FU.obj n
      Module.Finite R (Cohomology FU.obj n) ∧ Module.Projective R (Cohomology FU.obj n) ∧
      (∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) (Cohomology FU.obj n) p = r) ∧
      (r = 0 → Subsingleton (Cohomology FU.obj n)) ∧
      Nonempty (tilde (ModuleCat.of (CommRingCat.of R) (Cohomology FU.obj n)) ≅
        (Scheme.Modules.pullback hU.fromSpec).obj ((A.toOver.hom.higherDirectImage n).obj F.obj)) := by
    intro R AU FU
    have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have : _root_.IsReduced R := IsReduced.component_reduced U
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
    have : QuasiCompact (AU.toScheme ↘ Spec (.of R)) := (inferInstance : QuasiCompact AU.toOver.hom)
    have : QuasiSeparated (AU.toScheme ↘ Spec (.of R)) := (inferInstance : QuasiSeparated AU.toOver.hom)
    have hfibU : ∀ p : PrimeSpectrum R,
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (AU.toScheme ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj FU.obj) n) = r := by
      intro p
      let K := p.asIdeal.ResidueField
      let fp : Spec (.of K) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R K))
      let eBC : (AU.baseChange fp).toScheme ≅ (A.baseChange (fp ≫ hU.fromSpec)).toScheme :=
        pullbackLeftPullbackSndIso A.toOver.hom hU.fromSpec fp
      have heBC_fst : eBC.hom ≫ pullback.fst A.toOver.hom (fp ≫ hU.fromSpec) =
          pullback.fst AU.toOver.hom fp ≫ pullback.fst A.toOver.hom hU.fromSpec :=
        pullbackLeftPullbackSndIso_hom_fst A.toOver.hom hU.fromSpec fp
      have heBC_snd : eBC.hom ≫ (A.baseChange (fp ≫ hU.fromSpec)).toOver.hom =
          (AU.baseChange fp).toOver.hom :=
        pullbackLeftPullbackSndIso_hom_snd A.toOver.hom hU.fromSpec fp
      let _ : (Limits.pullback AU.toOver.hom fp).Over (Spec (.of K)) :=
        ⟨pullback.snd AU.toOver.hom fp⟩
      let _ : (Limits.pullback A.toOver.hom (fp ≫ hU.fromSpec)).Over (Spec (.of K)) :=
        ⟨pullback.snd A.toOver.hom (fp ≫ hU.fromSpec)⟩
      have : eBC.hom.IsOver (Spec (.of K)) := ⟨heBC_snd⟩
      let eMod : (Scheme.Modules.pullback (pullback.fst AU.toOver.hom fp)).obj FU.obj ≅
          (Scheme.Modules.pullback eBC.hom).obj
            ((Scheme.Modules.pullback (pullback.fst A.toOver.hom (fp ≫ hU.fromSpec))).obj F.obj) :=
        (Scheme.Modules.pullback (pullback.fst AU.toOver.hom fp)).mapIso
          (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ F)) ≪≫
          (Scheme.Modules.pullbackComp (pullback.fst AU.toOver.hom fp)
            (pullback.fst A.toOver.hom hU.fromSpec)).app F.obj ≪≫
          eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj F.obj) heBC_fst.symm) ≪≫
          ((Scheme.Modules.pullbackComp eBC.hom _).app F.obj).symm
      let eCoh1 := cohomologyBaseLinearEquivOfIso K (X := Limits.pullback AU.toOver.hom fp) eMod n
      let eCoh2 := eBC.hom.cohomologyPullbackBaseLinearEquivOfIsIso K
        ((Scheme.Modules.pullback (pullback.fst A.toOver.hom (fp ≫ hU.fromSpec))).obj F.obj) n
      exact (@finrank_eq_of_linearEquiv K _ _ _ _ _
          (cohomologyBaseModule K (Limits.pullback AU.toOver.hom fp) _ n)
          (cohomologyBaseModule K (A.baseChange (fp ≫ hU.fromSpec)).toScheme _ n)
          (eCoh1.trans eCoh2)).trans (hfib K (fp ≫ hU.fromSpec))
    obtain ⟨hfin, hproj, hrk, hsub⟩ := grauert_constant_fiber_dim_affine AU FU n r hfibU
    have : FU.obj.IsQuasicoherent :=
      ((FiniteLocallyFreeSheaf.toQuasicoherent AU.toScheme).obj FU).property
    have : IsAffine U.toScheme := hU
    have hpbRest := (isPullback_morphismRestrict A.toOver.hom U).flip
    let gU : AU.toScheme ⟶ (A.toOver.hom ⁻¹ᵁ U).toScheme :=
      hpbRest.lift (pullback.fst A.toOver.hom hU.fromSpec) (AU.toOver.hom ≫ hU.isoSpec.inv)
        (by rw [Category.assoc]; exact pullback.condition)
    have hgU_fst : gU ≫ (A.toOver.hom ⁻¹ᵁ U).ι = pullback.fst A.toOver.hom hU.fromSpec :=
      hpbRest.lift_fst _ _ _
    have hgU_snd : gU ≫ (A.toOver.hom ∣_ U) = AU.toOver.hom ≫ hU.isoSpec.inv :=
      hpbRest.lift_snd _ _ _
    have hpb' : IsPullback gU AU.toOver.hom (A.toOver.hom ∣_ U) hU.isoSpec.inv :=
      IsPullback.of_right (by rw [hgU_fst]; exact IsPullback.of_hasPullback A.toOver.hom hU.fromSpec)
        hgU_snd hpbRest
    have : QuasiCompact (A.toOver.hom ∣_ U) := inferInstance
    have : QuasiSeparated (A.toOver.hom ∣_ U) := inferInstance
    have : (F.obj.restrict (A.toOver.hom ⁻¹ᵁ U).ι).IsQuasicoherent := inferInstance
    have : IsIso ((higherDirectImageBaseChange hpb'.w n).app (F.obj.restrict (A.toOver.hom ⁻¹ᵁ U).ι)) :=
      hpb'.isIso_higherDirectImageBaseChange_app n _
    let ePullF : (Scheme.Modules.pullback gU).obj (F.obj.restrict (A.toOver.hom ⁻¹ᵁ U).ι) ≅ FU.obj :=
      (Scheme.Modules.pullback gU).mapIso ((Scheme.Modules.restrictFunctorIsoPullback _).app F.obj) ≪≫
        (Scheme.Modules.pullbackComp gU _).app F.obj ≪≫
        eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj F.obj) hgU_fst) ≪≫
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ F).symm
    let eTilde : tilde (ModuleCat.of (CommRingCat.of R) (Cohomology FU.obj n)) ≅
        (Scheme.Modules.pullback hU.fromSpec).obj ((A.toOver.hom.higherDirectImage n).obj F.obj) :=
      FU.obj.tildeCohomologyIsoHigherDirectImage R n ≪≫
        (AU.toOver.hom.higherDirectImage n).mapIso ePullF.symm ≪≫
        (asIso ((higherDirectImageBaseChange hpb'.w n).app _)).symm ≪≫
        (Scheme.Modules.pullback hU.isoSpec.inv).mapIso
          (((A.toOver.hom.higherDirectImageRestrictIso U n).app F.obj).symm ≪≫
            (Scheme.Modules.restrictFunctorIsoPullback U.ι).app _) ≪≫
        (Scheme.Modules.pullbackComp hU.isoSpec.inv U.ι).app _
    exact ⟨hfin, hproj, hrk, hsub, ⟨eTilde⟩⟩
  have hflf : Scheme.Modules.isFiniteLocallyFree S ((A.toOver.hom.higherDirectImage n).obj F.obj) := by
    rw [Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen]
    intro U hU
    rw [← Scheme.Modules.isFiniteLocallyFree_pullback_fromSpec_iff _ hU]
    obtain ⟨hfin, hproj, -, -, ⟨eTilde⟩⟩ := hAff U hU
    exact (Scheme.Modules.isFiniteLocallyFree (Spec (.of Γ(S, U)))).prop_of_iso eTilde
      ((isFiniteLocallyFree_tilde_iff _).mpr ⟨hfin, hproj⟩)
  let G : FiniteLocallyFreeSheaf S := ⟨_, hflf⟩
  have hrk_all : ∀ x : S, G.rank x = r := by
    intro x
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
    have hrange : Set.range hU.fromSpec = (U : Set S) := by
      rw [← hU.fromSpec.coe_opensRange, IsAffineOpen.opensRange_fromSpec]
    obtain ⟨p, hp⟩ : ∃ p : Spec Γ(S, U), hU.fromSpec p = x :=
      Set.mem_range.mp (hrange.symm ▸ hxU : x ∈ Set.range hU.fromSpec)
    let R : Type := Γ(S, U)
    let AU := A.baseChange hU.fromSpec
    let FU : FiniteLocallyFreeSheaf AU.toScheme :=
      (FiniteLocallyFreeSheaf.pullback (pullback.fst A.toOver.hom hU.fromSpec)).obj F
    let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
    let _ : Module R (Cohomology FU.obj n) := cohomologyBaseModule R AU.toScheme FU.obj n
    obtain ⟨hfin, hproj, hrk, -, ⟨eTilde⟩⟩ := hAff U hU
    let M0 : (finiteProjectiveModules (CommRingCat.of R)).FullSubcategory :=
      ⟨ModuleCat.of (CommRingCat.of R) (Cohomology FU.obj n),
        finiteProjectiveModules_iff.mpr ⟨hfin, hproj⟩⟩
    let eSh : ((FiniteLocallyFreeSheaf.finiteProjectiveEquiv (CommRingCat.of R)).functor.obj M0).obj ≅
        ((FiniteLocallyFreeSheaf.pullback hU.fromSpec).obj G).obj :=
      eTilde ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj hU.fromSpec G).symm
    rw [← hp, ← FiniteLocallyFreeSheaf.rank_pullback_apply hU.fromSpec G p]
    have h1 := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso eSh.symm) p
    exact h1.trans ((FiniteLocallyFreeSheaf.rank_finiteProjectiveEquiv_functor_obj_apply M0 p).trans (hrk p))
  refine ⟨hflf, hrk_all, fun hr0 ↦ ?_⟩
  rw [Limits.IsZero.iff_id_eq_zero]
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext s
  apply TopCat.Presheaf.section_ext ⟨G.obj.presheaf, G.obj.isSheaf⟩ V
  intro x hxV
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let R : Type := Γ(S, U)
  let AU := A.baseChange hU.fromSpec
  let FU : FiniteLocallyFreeSheaf AU.toScheme :=
    (FiniteLocallyFreeSheaf.pullback (pullback.fst A.toOver.hom hU.fromSpec)).obj F
  let _ : AU.toScheme.Over (Spec (.of R)) := ⟨AU.toOver.hom⟩
  let _ : Module R (Cohomology FU.obj n) := cohomologyBaseModule R AU.toScheme FU.obj n
  obtain ⟨-, -, -, hsub, ⟨eTilde⟩⟩ := hAff U hU
  have : Subsingleton (Cohomology FU.obj n) := hsub hr0
  let eSec : Γ(G.obj, U) ≃ₗ[R] Cohomology FU.obj n :=
    (G.obj.fromSpecSectionsEquiv hU).trans <|
      (((moduleSpecΓFunctor (R := CommRingCat.of R)).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app G.obj ≪≫
          eTilde.symm)).trans
        ((tilde.toTildeΓNatIso (R := CommRingCat.of R)).symm.app
          (ModuleCat.of (CommRingCat.of R) (Cohomology FU.obj n)))).toLinearEquiv
  have : Subsingleton Γ(G.obj, U) := eSec.injective.subsingleton
  rw [← TopCat.Presheaf.germ_res_apply G.obj.presheaf (homOfLE hUV) x hxU,
    ← TopCat.Presheaf.germ_res_apply G.obj.presheaf (homOfLE hUV) x hxU]
  congr 1; exact Subsingleton.elim _ _

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
