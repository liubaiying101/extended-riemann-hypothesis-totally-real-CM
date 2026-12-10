module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import Lib.HilbertModularForms.Geometry.Crystalline.ProperCohomologyFiniteAux
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Quasicoherent
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Serre
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

/-!
# Finiteness of Coherent Cohomology for Proper Schemes

Proves finiteness of coherent cohomology for any proper scheme over a Noetherian affine base
(Stacks Tag 02O5 / Hartshorne III.5.2 general proper case) by reducing via
`finite_cohomology_of_isProper_of_integral` to the integral case and applying Chow's lemma,
Serre vanishing for higher direct images, and comparison with a twist.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline
universe u

private def cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage (R : Type u) [CommRing R]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (M : X.Modules) (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) (n : ℕ) :
    Cohomology ((pushforward f).obj M) n ≃ₗ[R] Cohomology M n where
  __ := (f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage M hM n).addCommGroupIsoToAddEquiv
  map_smul' r x := by
    have hr : f.appTop (baseRingToGlobalSections R Y r) = baseRingToGlobalSections R X r := by
      rw [baseRingToGlobalSections_apply, baseRingToGlobalSections_apply, ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, HomIsOver.comp_over]
    change (f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage M hM n).hom (r • x) =
      r • (f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage M hM n).hom x
    simp only [base_smul_cohomology, cohomology_smul, ← hr]
    have h := ConcreteCategory.congr_hom (f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage_naturality
      (M.globalSectionsSmul (f.appTop (baseRingToGlobalSections R Y r))) hM hM n) x
    simp only [pushforward_map_globalSectionsSmul] at h; erw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply] at h; exact h

private def affineChartBaseChange {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] (p : Y ⟶ X) [IsProper p]
    (i : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : p ≫ (X ↘ Spec (.of R)) = i ≫ TauCeti.SymmetricAlgebra.projToSpec R M) {V : X.Opens} (hV : IsAffineOpen V) :
    letI : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
    Σ' jV : (p ⁻¹ᵁ V).toScheme ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, V) (Γ(X, V) ⊗[R] M)),
      IsClosedImmersion jV ∧ jV ≫ TauCeti.SymmetricAlgebra.projToSpec Γ(X, V) (Γ(X, V) ⊗[R] M) =
        (p ∣_ V) ≫ hV.isoSpec.hom ∧ ∀ m : ℤ, Nonempty ((Scheme.Modules.pullback ((p ⁻¹ᵁ V).ι ≫ i)).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m) ≅ (Scheme.Modules.pullback jV).obj
            (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(X, V) (Γ(X, V) ⊗[R] M)) m)) := by
  letI : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  let A := Γ(X, V); let baseMap := Spec.map (CommRingCat.ofHom (algebraMap R A))
  have hVspec : V.ι ≫ (X ↘ Spec (.of R)) = hV.isoSpec.hom ≫ baseMap := by
    rw [← IsAffineOpen.isoSpec_hom_fromSpec hV, Category.assoc, hV.fromSpec_comp_eq_SpecMap, ← Scheme.baseRingToStructurePresheaf_app_eq_appLE]; rfl
  have hsq : ((p ⁻¹ᵁ V).ι ≫ i) ≫ Proj.toSpecCoeff (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) = ((p ∣_ V) ≫ hV.isoSpec.hom) ≫ baseMap := by
    rw [Proj.toSpecCoeff_homogeneousSubmodule, Category.assoc, ← hi, Category.assoc, ← (AlgebraicGeometry.isPullback_morphismRestrict p V).w_assoc, hVspec]
  let jV := pullback.lift ((p ⁻¹ᵁ V).ι ≫ i) ((p ∣_ V) ≫ hV.isoSpec.hom) hsq ≫ (Proj.symmetricAlgebraBaseChangeIso R A M).inv
  have hjV_proj : jV ≫ TauCeti.SymmetricAlgebra.projToSpec A (A ⊗[R] M) = (p ∣_ V) ≫ hV.isoSpec.hom := by
    dsimp only [jV]; rw [← Proj.toSpecCoeff_homogeneousSubmodule, Category.assoc, Proj.symmetricAlgebraBaseChangeIso_inv_toSpecCoeff, pullback.lift_snd]
  have hjV_fst : jV ≫ ((Proj.symmetricAlgebraScalarTensorIso R A M).hom ≫
      Proj.baseChangeProjection (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) A) = (p ⁻¹ᵁ V).ι ≫ i := by
    dsimp only [jV]; rw [Category.assoc, ← Proj.symmetricAlgebraBaseChangeIso_hom_fst, Iso.inv_hom_id_assoc, pullback.lift_fst]
  have : IsProper (jV ≫ TauCeti.SymmetricAlgebra.projToSpec A (A ⊗[R] M)) := by rw [hjV_proj]; infer_instance
  have : IsProper jV := IsProper.of_comp _ (TauCeti.SymmetricAlgebra.projToSpec A (A ⊗[R] M))
  have : IsImmersion (jV ≫ ((Proj.symmetricAlgebraScalarTensorIso R A M).hom ≫
      Proj.baseChangeProjection (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) A)) := by rw [hjV_fst]; infer_instance
  have : IsImmersion jV := IsImmersion.of_comp jV ((Proj.symmetricAlgebraScalarTensorIso R A M).hom ≫
    Proj.baseChangeProjection (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) A)
  refine ⟨jV, .of_isPreimmersion _ jV.isClosedMap.isClosed_range, hjV_proj, fun m ↦ ⟨?_⟩⟩
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M; let 𝒜A := TauCeti.SymmetricAlgebra.homogeneousSubmodule A (A ⊗[R] M)
  let e1 : (Scheme.Modules.pullback (Proj.baseChangeProjection 𝒜 A)).obj (Proj.twistingSheaf 𝒜 m) ≅
      Proj.twistingSheaf (fun n ↦ (𝒜 n).baseChange A) m := by rw [Proj.baseChangeProjection_def]; exact asIso (Proj.pullbackTwistingSheafMap _ _ m)
  let e2inv : (Scheme.Modules.pullback (Proj.symmetricAlgebraScalarTensorIso R A M).inv).obj (Proj.twistingSheaf 𝒜A m) ≅
      Proj.twistingSheaf (fun n ↦ (𝒜 n).baseChange A) m := by rw [Proj.symmetricAlgebraScalarTensorIso_inv]; exact asIso (Proj.pullbackTwistingSheafMap _ _ m)
  let e2 := (Scheme.Modules.pullback (Proj.symmetricAlgebraScalarTensorIso R A M).hom).mapIso e2inv.symm ≪≫
    (pullbackComp _ _).app (Proj.twistingSheaf 𝒜A m) ≪≫ (pullbackCongr (Iso.hom_inv_id _)).app _ ≪≫ (pullbackId _).app _
  exact (pullbackCongr hjV_fst.symm).app _ ≪≫ ((pullbackComp jV _).app _).symm ≪≫
    (Scheme.Modules.pullback jV).mapIso (((pullbackComp _ _).app _).symm ≪≫ (Scheme.Modules.pullback _).mapIso e1 ≪≫ e2)

private lemma isFiniteType_pushforward_twist {R M : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommMonoid M] [Module R M] [Module.Finite R M] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] (p : Y ⟶ X) [IsProper p]
    (i : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : p ≫ (X ↘ Spec (.of R)) = i ≫ TauCeti.SymmetricAlgebra.projToSpec R M) (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] (m : ℤ) : ((pushforward p).obj ((Scheme.Modules.pullback p).obj F ⊗
      (Scheme.Modules.pullback i).obj (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m))).IsFiniteType := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  let Fm := (Scheme.Modules.pullback p).obj F ⊗ (Scheme.Modules.pullback i).obj
    (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m)
  have : Fm.IsQuasicoherent := inferInstance; have : Fm.IsFiniteType := inferInstance
  refine Scheme.Modules.isFiniteType_of_finite_sections _ fun V hV ↦ ?_
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  let : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra
  obtain ⟨jV, hjV_cl, hjV_proj, -⟩ := affineChartBaseChange p i hi hV
  let : (p ⁻¹ᵁ V).toScheme.Over (Spec (.of Γ(X, V))) := ⟨(p ∣_ V) ≫ hV.isoSpec.hom⟩
  have : jV.IsOver (Spec (.of Γ(X, V))) := ⟨hjV_proj⟩
  have : (p ⁻¹ᵁ V).toScheme.IsProjectiveOver Γ(X, V) := Scheme.IsProjectiveOver.of_isClosedImmersion Γ(X, V) jV
  have hfin0 := Scheme.Modules.finite_cohomology_of_isProjectiveOver Γ(X, V) (Fm.restrict (p ⁻¹ᵁ V).ι) 0
  let j := (p ⁻¹ᵁ V).ι
  have himg : j ''ᵁ ⊤ = p ⁻¹ᵁ V := by ext x; exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  let eFm : Γ(Fm.restrict j, ⊤) ≃+ Γ(Fm, p ⁻¹ᵁ V) := (Fm.restrictAppIso j ⊤).addCommGroupIsoToAddEquiv.trans
    (Fm.presheaf.mapIso (eqToIso himg.symm).op).addCommGroupIsoToAddEquiv
  refine Module.Finite.equiv ((cohomologyZeroBaseLinearEquiv Γ(X, V) (p ⁻¹ᵁ V).toScheme (Fm.restrict j)).trans { __ := eFm, map_smul' r z := ?_ })
  have hbase : Y.presheaf.map (eqToHom himg.symm).op ((j.appIso ⊤).inv (baseRingToGlobalSections Γ(X, V) (p ⁻¹ᵁ V).toScheme r)) = p.app V r := by
    have happ : (j.appIso ⊤).hom (Y.presheaf.map (eqToHom himg).op (p.app V r)) = baseRingToGlobalSections Γ(X, V) (p ⁻¹ᵁ V).toScheme r := by
      have h1 := ConcreteCategory.congr_hom (Scheme.Hom.ΓSpecIso_inv_comp_resLE_isoSpec_appLE p hV (p ⁻¹ᵁ V) le_rfl ⊤) r
      have h2 : Y.presheaf.map (eqToHom himg).op ≫ (j.appIso ⊤).hom = j.appLE (p ⁻¹ᵁ V) ⊤ (by simp [j]) := by
        rw [Scheme.Hom.appIso_hom, j.naturality_assoc, ← Functor.map_comp, Scheme.Hom.appLE]; congr 2
      have h3 : (p.resLE V (p ⁻¹ᵁ V) le_rfl ≫ hV.isoSpec.hom).appLE ⊤ ⊤ le_top = ((p ∣_ V) ≫ hV.isoSpec.hom).appTop := by
        have hcong : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (_ : f = g) {U : B.Opens} {W : A.Opens} (hf : W ≤ f ⁻¹ᵁ U) (hg : W ≤ g ⁻¹ᵁ U),
            f.appLE U W hf = g.appLE U W hg := by rintro _ _ f _ rfl _ _ _ _; rfl
        exact (hcong (congrArg (· ≫ hV.isoSpec.hom) (Scheme.Hom.resLE_eq_morphismRestrict p))
          le_top le_rfl).trans (Scheme.Hom.appLE_eq_app ((p ∣_ V) ≫ hV.isoSpec.hom))
      rw [← CommRingCat.comp_apply, h2, ← Scheme.Hom.appLE_eq_app p, ← CommRingCat.comp_apply, ← h1, baseRingToGlobalSections_apply, CommRingCat.comp_apply, h3]; rfl
    rw [← happ, Iso.hom_inv_id_apply, ← ConcreteCategory.comp_apply, ← Y.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id, Y.presheaf.map_id]; rfl
  change eFm (baseRingToGlobalSections Γ(X, V) (p ⁻¹ᵁ V).toScheme r • z) = p.app V r • eFm z
  dsimp only [eFm]; simp only [AddEquiv.trans_apply, Iso.addCommGroupIsoToAddEquiv_apply]; erw [smul_restrictAppIso_hom_apply, Fm.map_smul, hbase]; rfl

private lemma exists_isZero_higherDirectImage_twist {R M : Type u} [CommRing R] [IsNoetherianRing R]
    [AddCommMonoid M] [Module R M] [Module.Finite R M] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsProper (X ↘ Spec (.of R))] (p : Y ⟶ X) [IsProper p]
    (i : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : p ≫ (X ↘ Spec (.of R)) = i ≫ TauCeti.SymmetricAlgebra.projToSpec R M) (F : X.Modules)
    [F.IsQuasicoherent] [F.IsFiniteType] : ∃ m₀ : ℤ, ∀ m ≥ m₀, ∀ q : ℕ, IsZero ((p.higherDirectImage (q + 1)).obj
      ((Scheme.Modules.pullback p).obj F ⊗ (Scheme.Modules.pullback i).obj (Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m))) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  obtain ⟨t, ht⟩ := (CompactSpace.isCompact_univ (X := X)).elim_finite_subcover
    (fun V : X.affineOpens ↦ (V.val : Set X)) (fun V ↦ V.val.isOpen) fun x _ ↦ by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  have hV : ∀ V : X.affineOpens, ∃ m₀ : ℤ, ∀ m ≥ m₀, ∀ q > 0, IsZero (((p ∣_ V.val).higherDirectImage q).obj
      (((Scheme.Modules.pullback p).obj F ⊗ (Scheme.Modules.pullback i).obj (Proj.twistingSheaf
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m)).restrict (p ⁻¹ᵁ V.val).ι)) := fun V ↦ by
    have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
    let : Algebra R Γ(X, V) := ((X.baseRingToStructurePresheaf R).app (op V.val)).hom.toAlgebra
    obtain ⟨jV, hjV_cl, hjV_proj, htw⟩ := affineChartBaseChange p i hi V.property
    have : Module.Finite Γ(X, V) (Γ(X, V) ⊗[R] M) := inferInstance
    obtain ⟨m₀, hm₀⟩ := jV.exists_subsingleton_cohomology_tensor_pullback_twistingSheaf
      (((Scheme.Modules.pullback p).obj F).restrict (p ⁻¹ᵁ V.val).ι)
    refine ⟨m₀, fun m hm q hq ↦ ?_⟩; obtain ⟨eTw⟩ := htw m
    have eMod : (Scheme.Modules.restrictFunctor (p ⁻¹ᵁ V.val).ι).obj ((Scheme.Modules.pullback p).obj F) ⊗
        (Scheme.Modules.pullback jV).obj (Proj.twistingSheaf _ m) ≅ (Scheme.Modules.restrictFunctor (p ⁻¹ᵁ V.val).ι).obj
          ((Scheme.Modules.pullback p).obj F ⊗ (Scheme.Modules.pullback i).obj (Proj.twistingSheaf _ m)) :=
      tensorIso ((restrictFunctorIsoPullback (p ⁻¹ᵁ V.val).ι).app _) (eTw.symm ≪≫ ((pullbackComp _ _).app _).symm) ≪≫
        (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (p ⁻¹ᵁ V.val).ι) _ _)).symm ≪≫
        ((restrictFunctorIsoPullback (p ⁻¹ᵁ V.val).ι).app _).symm
    have : Subsingleton (Cohomology ((((Scheme.Modules.pullback p).obj F ⊗ (Scheme.Modules.pullback i).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) m)).restrict (p ⁻¹ᵁ V.val).ι)) q) :=
      (Scheme.Modules.subsingleton_cohomology_congr eMod q).mp (hm₀ m hm q hq)
    have : IsAffine V.val.toScheme := V.property
    exact Scheme.Hom.isZero_higherDirectImage_of_subsingleton_cohomology (p ∣_ V.val) _ q
  choose mV hmV using hV; let m₀ : ℤ := if hne : t.Nonempty then t.sup' hne mV else 0
  have hcover : ⨆ V : t, V.1.val = ⊤ := top_unique fun x _ ↦
    let ⟨V, hVt, hxV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x)); Opens.mem_iSup.mpr ⟨⟨V, hVt⟩, hxV⟩
  refine ⟨m₀, fun m hm q ↦ (Scheme.Hom.isZero_higherDirectImage_iff_of_iSup_eq_top p
    (fun V : t ↦ V.1.val) hcover _ (q + 1)).mpr fun V ↦ hmV V.1 m (le_trans (by
      dsimp only [m₀]; split_ifs with hne; · exact Finset.le_sup' mV V.2
      · exact absurd ⟨V.1, V.2⟩ hne) hm) (q + 1) (Nat.succ_pos q)⟩

private lemma bijective_comparison_app {X Y : Scheme.{u}} (p : Y ⟶ X) (F : X.Modules)
    [F.IsQuasicoherent] (L : Y.Modules) [L.IsQuasicoherent] [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y L]
    (s : Γ(L, ⊤)) (U' : X.Opens) (hU' : p ⁻¹ᵁ U' ≤ L.nonvanishingLocus s) [IsIso (p ∣_ U')]
    {V : X.Opens} (hV : IsAffineOpen V) (hVU' : V ≤ U') :
    Function.Bijective (((pullbackPushforwardAdjunction p).unit.app F ≫ (pushforward p).map
      ((ρ_ ((Scheme.Modules.pullback p).obj F)).inv ≫ ((Scheme.Modules.pullback p).obj F ◁ L.unitHomEquivTop.symm s))).app V) := by
  have : IsIso (p ∣_ V) := ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrictOfLE p hVU')).mp inferInstance
  have : IsAffine V.toScheme := hV; have hVp : IsAffineOpen (p ⁻¹ᵁ V) := IsAffine.of_isIso (p ∣_ V)
  have hisoApp : IsIso (p.app V) := by
    have hopen : ∀ {Z : Scheme.{u}} (W : Z.Opens), IsIso (W.ι.appLE W ⊤ (by simp)) := fun {Z} W ↦ by
      rw [show W.ι.appLE W ⊤ (by simp) = W.topIso.inv from by rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl]; infer_instance
    have _ := hopen V; have _ := hopen (p ⁻¹ᵁ V)
    have hc : p.app V ≫ (p ⁻¹ᵁ V).ι.appLE (p ⁻¹ᵁ V) ⊤ (by simp) =
        V.ι.appLE V ⊤ (by simp) ≫ (p ∣_ V).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge := by
      have hcong : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (_ : f = g) {U : B.Opens} {W : A.Opens}
          (hf : W ≤ f ⁻¹ᵁ U) (hg : W ≤ g ⁻¹ᵁ U), f.appLE U W hf = g.appLE U W hg := by rintro _ _ f _ rfl _ _ _ _; rfl
      rw [← Scheme.Hom.appLE_eq_app p, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      exact hcong (AlgebraicGeometry.isPullback_morphismRestrict p V).w.symm _ _
    have : IsIso ((p ∣_ V).appLE ⊤ ⊤ (Scheme.Hom.preimage_top _).ge) := by
      change IsIso ((p ∣_ V).app ⊤ ≫ (p ⁻¹ᵁ V).toScheme.presheaf.map (homOfLE _).op)
      have : IsIso ((p ∣_ V).app ⊤) := inferInstance
      have : IsIso (homOfLE (Scheme.Hom.preimage_top (p ∣_ V)).ge).op :=
        { out := ⟨(homOfLE (Scheme.Hom.preimage_top (p ∣_ V)).le).op, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩ }
      exact IsIso.comp_isIso
    let g := (p ⁻¹ᵁ V).ι.appLE (p ⁻¹ᵁ V) ⊤ (by simp)
    have hgi : IsIso g := hopen (p ⁻¹ᵁ V)
    have hcomp : IsIso (p.app V ≫ g) := by rw [hc]; exact IsIso.comp_isIso
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (p.app V) g hgi hcomp
  have hunitBij : Function.Bijective (((pullbackPushforwardAdjunction p).unit.app F).app V) := by
    let eR : Γ(X, V) ≃+* Γ(Y, p ⁻¹ᵁ V) := (asIso (p.app V)).commRingCatIsoToRingEquiv
    let : Algebra Γ(X, V) Γ(Y, p ⁻¹ᵁ V) := (p.app V).hom.toAlgebra
    let eb : Γ(F, V) ≃+ Γ(Y, p ⁻¹ᵁ V) ⊗[Γ(X, V)] Γ(F, V) :=
      { toFun := fun x ↦ (1 : Γ(Y, p ⁻¹ᵁ V)) ⊗ₜ x
        invFun := TensorProduct.lift
          { toFun := fun r ↦
              { toFun := fun x ↦ eR.symm r • x
                map_add' := fun _ _ ↦ smul_add _ _ _
                map_smul' := fun a x ↦ smul_comm (eR.symm r) a x }
            map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [map_add, add_smul]
            map_smul' := fun a r ↦ LinearMap.ext fun x ↦ by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
              rw [RingHom.id_apply, Algebra.smul_def, map_mul, mul_smul]
              exact congrArg (· • (eR.symm r • x)) (eR.symm_apply_apply a) }
        left_inv := fun _ ↦ by simp
        right_inv := fun w ↦ TensorProduct.inductionOn w (fun r x ↦ by
          simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]
          exact congrArg (· ⊗ₜ x) (eR.apply_symm_apply r)) (fun _ _ ha hb ↦ by dsimp only at ha hb ⊢; rw [map_add, TensorProduct.tmul_add, ha, hb])
        map_add' := TensorProduct.tmul_add _ }
    have heq : ⇑(((pullbackPushforwardAdjunction p).unit.app F).app V) = ⇑(p.pullbackSectionsEquiv F hV hVp) ∘ ⇑eb :=
      funext fun x ↦ by rw [← p.pullbackSections_apply F V]; exact (p.pullbackSectionsEquiv_one_tmul F hV hVp x).symm
    rw [heq]; exact (p.pullbackSectionsEquiv F hV hVp).bijective.comp eb.bijective
  let N := (Scheme.Modules.pullback p).obj F; let ψ : N ⟶ N ⊗ L := (ρ_ N).inv ≫ (N ◁ L.unitHomEquivTop.symm s)
  have hψBij : Function.Bijective (ψ.app (p ⁻¹ᵁ V)) := by
    let eL : Γ(Y, p ⁻¹ᵁ V) ≃ₗ[Γ(Y, p ⁻¹ᵁ V)] Γ(L, p ⁻¹ᵁ V) := LinearEquiv.ofBijective
      { toFun := fun r ↦ r • L.presheaf.map (p ⁻¹ᵁ V).leTop.op s
        map_add' := fun _ _ ↦ add_smul _ _ _, map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, smul_eq_mul, mul_smul] }
      ((le_nonvanishingLocus_iff s (homOfLE le_top)).mp hU' (p ⁻¹ᵁ V) (homOfLE (p.preimage_mono hVU')))
    let eT : Γ(N, p ⁻¹ᵁ V) ≃ₗ[Γ(Y, p ⁻¹ᵁ V)] Γ(N ⊗ L, p ⁻¹ᵁ V) :=
      (TensorProduct.rid Γ(Y, p ⁻¹ᵁ V) Γ(N, p ⁻¹ᵁ V)).symm.trans ((LinearEquiv.lTensor Γ(N, p ⁻¹ᵁ V) eL).trans
        (LinearEquiv.ofBijective (Functor.LaxMonoidal.μ (sectionsFunctor (p ⁻¹ᵁ V)) N L).hom
          (bijective_μ_sectionsFunctor N L hVp)))
    have hψeq : ∀ x : Γ(N, p ⁻¹ᵁ V), ψ.app (p ⁻¹ᵁ V) x = eT x := fun x ↦ by
      let S := sectionsFunctor (p ⁻¹ᵁ V); let fL : (𝟙_ Y.Modules) ⟶ L := L.unitHomEquivTop.symm s
      have h1 : (S.obj N ◁ Functor.LaxMonoidal.ε S) ≫ Functor.LaxMonoidal.μ S N (𝟙_ Y.Modules) = (ρ_ (S.obj N)).hom ≫ S.map (ρ_ N).inv := by
        change _ = (ρ_ (S.obj N)).hom ≫ (S.mapIso (ρ_ N)).inv
        rw [Iso.eq_comp_inv, S.mapIso_hom, Category.assoc, ← Functor.LaxMonoidal.right_unitality]
      have hSψ : S.map ψ = (ρ_ (S.obj N)).inv ≫ (S.obj N ◁ (Functor.LaxMonoidal.ε S ≫ S.map fL)) ≫ Functor.LaxMonoidal.μ S N L := by
        rw [whiskerLeft_comp_assoc, Functor.LaxMonoidal.μ_natural_right S (N : SheafOfModules Y.ringCatSheaf) fL, reassoc_of% h1, Iso.inv_hom_id_assoc, ← S.map_comp]
      have hs1 : (Functor.LaxMonoidal.ε S ≫ S.map fL).hom (1 : Γ(Y, p ⁻¹ᵁ V)) = L.presheaf.map (p ⁻¹ᵁ V).leTop.op s := by
        have hε : (Functor.LaxMonoidal.ε S).hom (1 : Γ(Y, p ⁻¹ᵁ V)) = (1 : Γ(Y, p ⁻¹ᵁ V)) := by rw [sectionsFunctor_ε]; rfl
        have hs' : (S.map fL).hom (1 : Γ(Y, p ⁻¹ᵁ V)) = L.presheaf.map (p ⁻¹ᵁ V).leTop.op s := by erw [L.unitHomEquivTop_symm_val_app s (p ⁻¹ᵁ V) 1, one_smul]
        erw [ModuleCat.hom_comp, LinearMap.comp_apply, hε, hs']
      have heL1 : eL 1 = L.presheaf.map (p ⁻¹ᵁ V).leTop.op s := by simp [eL]
      have harg : (S.obj N ◁ (Functor.LaxMonoidal.ε S ≫ S.map fL)).hom (((ρ_ (S.obj N)).inv).hom x) =
          (LinearEquiv.lTensor Γ(N, p ⁻¹ᵁ V) eL) (x ⊗ₜ[Γ(Y, p ⁻¹ᵁ V)] 1) := by
        have htm : (S.obj N ◁ (Functor.LaxMonoidal.ε S ≫ S.map fL)).hom (((ρ_ (S.obj N)).inv).hom x) =
            (x : Γ(N, p ⁻¹ᵁ V)) ⊗ₜ[Γ(Y, p ⁻¹ᵁ V)] ((Functor.LaxMonoidal.ε S ≫ S.map fL).hom 1) := rfl
        rw [LinearEquiv.lTensor_tmul, heL1, htm, hs1]; rfl
      change (S.map ψ).hom x = (Functor.LaxMonoidal.μ S N L).hom ((LinearEquiv.lTensor _ eL) (x ⊗ₜ 1))
      rw [hSψ]; erw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, harg]; rfl
    simpa only [show ⇑(ψ.app (p ⁻¹ᵁ V)) = ⇑eT from funext hψeq] using eT.bijective
  change Function.Bijective (⇑(ψ.app (p ⁻¹ᵁ V)) ∘ ⇑(((pullbackPushforwardAdjunction p).unit.app F).app V))
  exact hψBij.comp hunitBij

private lemma finite_cohomology_of_bijective_on_open (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (hZlt : ∀ (Z : Closeds X), Z < ⊤ → ∀ (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType],
        (∀ x ∉ (Z : Set X), Subsingleton (M.presheaf.stalk x)) → ∀ q, Module.Finite R (Cohomology M q))
    {F G : X.Modules} [F.IsQuasicoherent] [F.IsFiniteType] [G.IsQuasicoherent] [G.IsFiniteType]
    (φ : F ⟶ G) {U' : X.Opens} (hU'lt : U'.compl < ⊤) (hGfin : ∀ n, Module.Finite R (Cohomology G n))
    (haff : ∀ x ∈ U', ∃ (V : X.Opens) (_ : IsAffineOpen V), x ∈ V ∧ Function.Bijective (φ.app V)) (q : ℕ) : Module.Finite R (Cohomology F q) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  have hKfin : ∀ n, Module.Finite R (Cohomology (kernel φ) n) := hZlt U'.compl hU'lt (kernel φ) fun x hx ↦ by
    obtain ⟨V, hV, hxV, hbij⟩ := haff x (Classical.byContradiction fun hxn ↦ hx hxn)
    have hinj : Function.Injective ((kernel.ι φ).app V) := (ModuleCat.mono_iff_injective _).mp ((sectionsFunctor V).map_mono _)
    exact subsingleton_stalk_of_subsingleton_sections _ hV (subsingleton_of_forall_eq 0 fun z ↦ hinj <| by
      rw [map_zero]; apply hbij.1; rw [map_zero]
      erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, kernel.condition]; rfl) hxV
  have hCfin : ∀ n, Module.Finite R (Cohomology (cokernel φ) n) := hZlt U'.compl hU'lt (cokernel φ) fun x hx ↦ by
    obtain ⟨V, hV, hxV, hbij⟩ := haff x (Classical.byContradiction fun hxn ↦ hx hxn)
    exact subsingleton_stalk_of_subsingleton_sections _ hV (subsingleton_of_forall_eq 0 fun z ↦ by
      obtain ⟨w, rfl⟩ := (cokernel.π φ).app_surjective_of_epi_of_isAffineOpen V hV z; obtain ⟨u, rfl⟩ := hbij.2 w
      erw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, cokernel.condition]; rfl) hxV
  let I := kernel (cokernel.π φ); let pI : F ⟶ I := kernel.lift (cokernel.π φ) φ (cokernel.condition φ)
  have hS₂ : (ShortComplex.mk (kernel.ι (cokernel.π φ)) (cokernel.π φ) (kernel.condition _)).ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)) inferInstance inferInstance
  have hIfin : ∀ n, Module.Finite R (Cohomology I n) := fun n ↦ by
    cases n with
    | zero => have := hGfin 0; exact finite_cohomology_zero_of_mono R (kernel.ι (cokernel.π φ))
    | succ n₀ => have := hCfin n₀; have := hGfin (n₀ + 1); exact finite_cohomology_X₁ R hS₂ n₀ (n₀ + 1) rfl
  have hpI_zero : kernel.ι φ ≫ pI = 0 := by rw [← cancel_mono (kernel.ι (cokernel.π φ)), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp]
  have hS₁ : (ShortComplex.mk (kernel.ι φ) pI hpI_zero).ShortExact :=
    .mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι (kernel.ι φ) hpI_zero
      (fun {W'} k hk ↦ kernel.lift φ k (by rw [← kernel.lift_ι (cokernel.π φ) φ (cokernel.condition φ), reassoc_of% hk, zero_comp]))
      (fun {W'} k hk ↦ kernel.lift_ι _ _ _) (fun {W'} k hk m hm ↦ by rw [← cancel_mono (kernel.ι φ), hm, kernel.lift_ι])))
      inferInstance (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)) (cokernelIsCokernel φ)).epi_kernelLift
  have := hKfin q; have := hIfin q; exact finite_cohomology_X₂ R hS₁ q

private lemma finite_cohomology_of_isIntegral_of_proper_lt (R : Type u) [CommRing R]
    [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    [IsIntegral X] (hZlt : ∀ (Z : Closeds X), Z < ⊤ → ∀ (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType],
        (∀ x ∉ (Z : Set X), Subsingleton (M.presheaf.stalk x)) → ∀ q, Module.Finite R (Cohomology M q))
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (q : ℕ) : Module.Finite R (Cohomology F q) := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of R))
  obtain ⟨Y, p, σ, hσ, i₀, h₀, hmod, hsurj, himm₀, -⟩ :=
    exists_chowModification_of_finite_irreducibleComponents (X ↘ Spec (.of R)) NoetherianSpace.finite_irreducibleComponents
  have : Finite σ := hσ; let M := σ →₀ R; let i := i₀ ≫ Proj.polynomialProjectiveEmbedding R σ
  have hi : p ≫ (X ↘ Spec (.of R)) = i ≫ TauCeti.SymmetricAlgebra.projToSpec R M := by
    rw [h₀, show i = i₀ ≫ Proj.polynomialProjectiveEmbedding R σ from rfl, Category.assoc, Proj.polynomialProjectiveEmbedding_projToSpec]
  have : IsProper p := hmod.toIsProper; have : IsImmersion i := inferInstance
  have : IsProper (i ≫ TauCeti.SymmetricAlgebra.projToSpec R M) := by rw [← hi]; infer_instance
  have : IsProper i := IsProper.of_comp i (TauCeti.SymmetricAlgebra.projToSpec R M)
  have : IsClosedImmersion i := .of_isPreimmersion _ i.isClosedMap.isClosed_range
  let : Y.Over (Spec (.of R)) := ⟨p ≫ (X ↘ Spec (.of R))⟩
  have : p.IsOver (Spec (.of R)) := ⟨rfl⟩; have : i.IsOver (Spec (.of R)) := ⟨hi.symm⟩
  have : Y.IsProjectiveOver R := Scheme.IsProjectiveOver.of_isClosedImmersion R i
  obtain ⟨m₀, hm₀⟩ := exists_isZero_higherDirectImage_twist p i hi F; let m : ℕ := max 1 m₀.natAbs
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R M; let L := Proj.twistingSheaf 𝒜 (m : ℤ)
  let Fm := (Scheme.Modules.pullback p).obj F ⊗ (Scheme.Modules.pullback i).obj L
  have hFt : ((pushforward p).obj Fm).IsFiniteType := isFiniteType_pushforward_twist p i hi F (m : ℤ)
  have hAc : ∀ n, IsZero ((p.higherDirectImage (n + 1)).obj Fm) :=
    hm₀ (m : ℤ) (le_trans Int.le_natAbs (Int.ofNat_le.mpr (le_max_right 1 _)))
  have hFm_fin : ∀ n, Module.Finite R (Cohomology ((pushforward p).obj Fm) n) := fun n ↦
    Module.Finite.equiv (cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage R p Fm hAc n).symm
  obtain ⟨U, hUdense, -, hUp⟩ := hmod.exists_isIso_morphismRestrict; have : IsIso (p ∣_ U) := hUp
  obtain ⟨x₀, -, hx₀U⟩ := hUdense.inter_open_nonempty Set.univ isOpen_univ ⟨Classical.arbitrary X, trivial⟩
  obtain ⟨y₀, hy₀⟩ := p.surjective x₀
  let f : σ → SymmetricAlgebra R M := fun a ↦ _root_.SymmetricAlgebra.ι R M (Finsupp.single a 1)
  have hf : ∀ a, f a ∈ 𝒜 1 := fun a ↦ TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M _
  have hcov : ⨆ a, Proj.basicOpen 𝒜 (f a) = ⊤ := by
    refine TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M _ (eq_top_iff.mpr fun g _ ↦ ?_)
    rw [← Finsupp.sum_single g, Finsupp.sum]
    exact sum_mem fun a _ ↦ by rw [← Finsupp.smul_single_one]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top (i y₀))
  have hrm : (f a) ^ m ∈ 𝒜 m := by simpa using SetLike.pow_mem_graded m (hf a)
  let s : Γ((Scheme.Modules.pullback i).obj L, ⊤) := i.pullbackSections L ⊤ (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨(f a) ^ m, hrm⟩)
  have hy₀s : y₀ ∈ ((Scheme.Modules.pullback i).obj L).nonvanishingLocus s := by
    change y₀ ∈ ((Scheme.Modules.pullback i).obj L).nonvanishingLocus
      (i.pullbackSections L ⊤ (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨(f a) ^ m, hrm⟩))
    rw [Scheme.Hom.nonvanishingLocus_pullbackSections, Scheme.Hom.mem_preimage,
      Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf f hf hcov m ⟨(f a) ^ m, hrm⟩]
    dsimp only; rw [Proj.basicOpen_pow 𝒜 (f a) m (lt_of_lt_of_le one_pos (le_max_left 1 _))]; exact ha
  let eU := asIso (p ∣_ U)
  have heU_inv : ∀ (y : Y) (hyU : y ∈ p ⁻¹ᵁ U), eU.inv.base ⟨p y, hyU⟩ = ⟨y, hyU⟩ := fun y hyU ↦ by
    have hhom : eU.hom.base ⟨y, hyU⟩ = ⟨p y, hyU⟩ := Subtype.ext
      (congrArg (fun φ : (p ⁻¹ᵁ U).toScheme ⟶ X ↦ φ.base ⟨y, hyU⟩) (AlgebraicGeometry.isPullback_morphismRestrict p U).w)
    rw [← hhom]; exact congrArg (fun φ : (p ⁻¹ᵁ U).toScheme ⟶ (p ⁻¹ᵁ U).toScheme ↦ φ.base ⟨y, hyU⟩) eU.hom_inv_id
  let U' : X.Opens := U.ι ''ᵁ (eU.inv ⁻¹ᵁ ((p ⁻¹ᵁ U).ι ⁻¹ᵁ ((Scheme.Modules.pullback i).obj L).nonvanishingLocus s))
  have hx₀U' : x₀ ∈ U' := by
    have hy₀_mem : y₀ ∈ p ⁻¹ᵁ U := by rw [Scheme.Hom.mem_preimage, hy₀]; exact hx₀U
    refine ⟨⟨x₀, hx₀U⟩, ?_, rfl⟩
    change (p ⁻¹ᵁ U).ι.base (eU.inv.base ⟨x₀, hx₀U⟩) ∈ ((Scheme.Modules.pullback i).obj L).nonvanishingLocus s
    rw [show (⟨x₀, hx₀U⟩ : U.toScheme) = ⟨p y₀, hy₀_mem⟩ from Subtype.ext hy₀.symm, heU_inv y₀ hy₀_mem]; exact hy₀s
  have hU'lt : U'.compl < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ (by rw [htop]; trivial : x₀ ∈ U'.compl) hx₀U'
  have hpU' : p ⁻¹ᵁ U' ≤ ((Scheme.Modules.pullback i).obj L).nonvanishingLocus s := fun y ⟨u, huW, huv⟩ ↦ by
    have hyU : p y ∈ U := huv ▸ u.2; rw [show u = ⟨p y, hyU⟩ from Subtype.ext huv] at huW
    change (p ⁻¹ᵁ U).ι.base (eU.inv.base ⟨p y, hyU⟩) ∈ ((Scheme.Modules.pullback i).obj L).nonvanishingLocus s at huW
    rw [heU_inv y hyU] at huW; exact show y ∈ _ from huW
  have hU'U : U' ≤ U := fun _ ⟨u, _, hx⟩ ↦ hx ▸ u.2
  have : IsIso (p ∣_ U') := ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrictOfLE p hU'U)).mp inferInstance
  let φ : F ⟶ (pushforward p).obj Fm := (pullbackPushforwardAdjunction p).unit.app F ≫
    (pushforward p).map ((ρ_ _).inv ≫ (_ ◁ ((Scheme.Modules.pullback i).obj L).unitHomEquivTop.symm s))
  exact finite_cohomology_of_bijective_on_open R hZlt φ hU'lt hFm_fin (fun x hxU' ↦ by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU'⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxU' U'.isOpen
    exact ⟨V, hV, hxV, bijective_comparison_app p F ((Scheme.Modules.pullback i).obj L) s U' hpU' hV hVU'⟩) q

/-- **Finiteness of coherent cohomology for proper schemes** (Stacks Tag 02O5 / Hartshorne
Theorem III.5.2): for any proper scheme `X` over a Noetherian affine scheme `Spec R` and any
quasi-coherent `𝒪_X`-module `F` of finite type, every cohomology group `H^q(X, F)` is a
finitely generated `R`-module. -/
theorem finite_cohomology_of_isProper (R : Type u) [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType] (q : ℕ) :
    letI : Module R (Cohomology F q) := cohomologyBaseModule R X F q
    Module.Finite R (Cohomology F q) :=
  finite_cohomology_of_isProper_of_integral R
    (fun {_Y} _ _ _ hZlt M _ _ q ↦ finite_cohomology_of_isIntegral_of_proper_lt R hZlt M q)
    ⊤ F (fun _x hx ↦ (hx trivial).elim) q

end Lib.HilbertModularForms.Geometry.Crystalline
