module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.Loci
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricBaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory Limits TopologicalSpace AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
namespace Lib.AlgebraicGeometry.AbelianVariety
universe u

private lemma finrank_cohomology_zero_eq_one {L : Type u} [Field L] (Z : Scheme.{u}) [Z.Over (Spec (.of L))]
    [IsProper (Z ↘ Spec (.of L))] [hGI : GeometricallyIntegral (Z ↘ Spec (.of L))] (M : InvertibleSheaf Z)
    (hM : LineBundleClass.mk M = 1) : Module.finrank L (Scheme.Modules.Cohomology M.obj 0) = 1 := by
  have : AlgebraicGeometry.IsIntegral Z := hGI.geometrically_isIntegral (𝟙 (Spec (.of L))) (𝟙 Z) (Z ↘ Spec (.of L)) IsPullback.of_id_fst
  obtain ⟨h1⟩ := LineBundleClass.mk_eq_one_iff.mp hM; have hbij := Z.baseRingToGlobalSections_bijective_of_geometricallyIntegral L
  rw [(Scheme.Modules.cohomologyBaseLinearEquivOfIso (R := L) h1 0).finrank_eq]
  let f := Scheme.Modules.cohomologyZeroLinearEquiv (𝟙_ Z.Modules); let x₀ : Γ(𝟙_ Z.Modules, ⊤) := (1 : Γ(Z, ⊤)); let x₁ := f.symm x₀
  have hx₁ : x₁ ≠ 0 := fun h ↦ one_ne_zero (α := Γ(Z, ⊤)) <| (by have hfx := congrArg f h; rw [LinearEquiv.apply_symm_apply, map_zero] at hfx; exact hfx)
  have hspan : Submodule.span L {x₁} = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨r, hr⟩ := hbij.2 (f y : Γ(Z, ⊤))
    have hry : r • x₁ = y := f.injective <| (by change f ((Scheme.Modules.baseRingToGlobalSections L Z r) • x₁) = f y; rw [f.map_smul, LinearEquiv.apply_symm_apply]; change (Scheme.Modules.baseRingToGlobalSections L Z r) * (1 : Γ(Z, ⊤)) = (f y : Γ(Z, ⊤)); rw [mul_one, hr])
    exact hry ▸ Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton x₁))
  rw [← finrank_top L (Scheme.Modules.Cohomology (𝟙_ Z.Modules) 0), ← hspan, finrank_span_singleton hx₁]

/-- On a proper geometrically integral scheme over a field `L`, an invertible sheaf is trivial if
and only if both `H⁰(Z, M)` and `H⁰(Z, M⁻¹)` are positive-dimensional over `L`. -/
theorem isIso_trivial_iff_finrank_pos {L : Type u} [Field L] (Z : Scheme.{u}) [Z.Over (Spec (.of L))]
    [IsProper (Z ↘ Spec (.of L))] [hGI : GeometricallyIntegral (Z ↘ Spec (.of L))] (M : InvertibleSheaf Z) :
    LineBundleClass.mk M = 1 ↔ 0 < Module.finrank L (Scheme.Modules.Cohomology M.obj 0) ∧ 0 < Module.finrank L (Scheme.Modules.Cohomology M.dual.obj 0) := by
  have : AlgebraicGeometry.IsIntegral Z := hGI.geometrically_isIntegral (𝟙 (Spec (.of L))) (𝟙 Z) (Z ↘ Spec (.of L)) IsPullback.of_id_fst
  refine ⟨fun hM ↦ ⟨by rw [finrank_cohomology_zero_eq_one (L := L) Z M hM]; exact Nat.one_pos,
    by rw [finrank_cohomology_zero_eq_one (L := L) Z M.dual (by rw [← LineBundleClass.inv_mk, hM, inv_one])]; exact Nat.one_pos⟩, fun ⟨hs, ht⟩ ↦ ?_⟩
  have pick_nz (N : InvertibleSheaf Z) (hf : 0 < Module.finrank L (Scheme.Modules.Cohomology N.obj 0)) : ∃ s : Γ(N.obj, ⊤), s ≠ 0 := by
    by_contra h; push Not at h; have : Subsingleton (Scheme.Modules.Cohomology N.obj 0) := ⟨fun _ _ ↦ (Scheme.Modules.cohomologyZeroEquiv N.obj).injective (by simp [h])⟩; rw [Module.finrank_zero_of_subsingleton] at hf; exact Nat.lt_irrefl 0 hf
  obtain ⟨s, hs'⟩ := pick_nz M hs; obtain ⟨t, ht'⟩ := pick_nz M.dual ht
  have hne_locus (N : InvertibleSheaf Z) (u : Γ(N.obj, ⊤)) (hu : u ≠ 0) : (N.obj.nonvanishingLocus u : Set Z).Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty, ← Opens.coe_bot] at hem; have hbot : N.obj.nonvanishingLocus u = ⊥ := Opens.coe_inj.mp hem
    have hres (z : Z) := Scheme.Modules.exists_mem_trivialization N.obj z; let U : Z → Z.Opens := fun z ↦ (hres z).choose
    have hcov : ⨆ z, U z = ⊤ := eq_top_iff.mpr fun z _ ↦ Opens.mem_iSup.mpr ⟨z, (hres z).choose_spec.choose_spec⟩
    have huU (z : Z) : N.obj.presheaf.map (homOfLE le_top : U z ⟶ ⊤).op u = 0 := by
      let r := N.obj.trivializationCoordinate (hres z).choose_spec.choose (𝟙 (U z)) (N.obj.presheaf.map (homOfLE le_top : U z ⟶ ⊤).op u)
      have hloc : Z.basicOpen r = ⊥ := (by rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen, Scheme.Modules.nonvanishingLocus_map, hbot, inf_bot_eq])
      exact (N.obj.trivializationCoordinate (hres z).choose_spec.choose (𝟙 (U z))).injective (((AlgebraicGeometry.basicOpen_eq_bot_iff r).mp hloc).trans (map_zero _).symm)
    let F_ab : TopCat.Sheaf AddCommGrpCat Z := ⟨N.obj.presheaf, N.obj.isSheaf⟩
    obtain ⟨_, -, huniq⟩ := F_ab.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hcov.ge (fun _ ↦ 0) (fun _ _ ↦ by simp); exact hu ((huniq u huU).trans (huniq 0 fun _ ↦ by simp).symm)
  have hst_ne : ((M.obj ⊗ M.dual.obj).nonvanishingLocus (Scheme.Modules.tmulRight M.obj t s) : Set Z).Nonempty := (by
    rw [Scheme.Modules.nonvanishingLocus_tmulRight]; dsimp only [Opens.coe_inf]; rw [← Set.univ_inter (_ ∩ _)]
    exact (PreirreducibleSpace.isPreirreducible_univ (X := Z)) _ _ (M.obj.nonvanishingLocus s).isOpen (M.dual.obj.nonvanishingLocus t).isOpen (by simpa using hne_locus M s hs') (by simpa using hne_locus M.dual t ht'))
  have hfield : IsField Γ(Z, ⊤) := (by
    have hb := Z.baseRingToGlobalSections_bijective_of_geometricallyIntegral L; refine ⟨⟨1, 0, one_ne_zero⟩, mul_comm, fun {a} ha ↦ ?_⟩; obtain ⟨r, rfl⟩ := hb.2 a
    exact ⟨Scheme.Modules.baseRingToGlobalSections L Z r⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun h ↦ ha (by subst h; exact map_zero _), map_one]⟩)
  have hMD : LineBundleClass.mk ⟨M.obj ⊗ M.dual.obj, inferInstance⟩ = 1 :=
    (LineBundleClass.mk_eq_mk_iff.mpr ⟨(InvertibleSheaf.tensorProductObjIso M M.dual).symm⟩).trans <| (by rw [LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk, mul_inv_cancel])
  have htop_st := (TauCeti.AlgebraicGeometry.InvertibleSheaf.nonvanishingLocus_eq_bot_or_eq_top_of_isField_of_mk_eq_one hfield hMD _).resolve_left fun h ↦ by obtain ⟨z, hz⟩ := hst_ne; rw [h] at hz; exact hz
  rw [Scheme.Modules.nonvanishingLocus_tmulRight, inf_eq_top_iff] at htop_st; let φ : 𝟙_ Z.Modules ⟶ M.obj := M.obj.unitHomEquivTop.symm s; let one_top : Γ(𝟙_ Z.Modules, ⊤) := (1 : Γ(Z, ⊤))
  have : Epi φ := Scheme.Modules.Hom.epi_of_forall_exists_surjective_smul φ fun _ ↦ ⟨⊤, trivial, one_top, fun W i ↦ Scheme.Modules.surjective_smul_of_le_nonvanishingLocus <| by
    have hφ1 : φ.app ⊤ one_top = s := (by change (M.obj.unitHomEquivTop.symm s).val.app (op ⊤) ((1 : Γ(Z, ⊤)) : Γ(𝟙_ Z.Modules, ⊤)) = s; rw [Scheme.Modules.unitHomEquivTop_symm_val_app, one_smul, Subsingleton.elim (⊤ : Z.Opens).leTop (𝟙 ⊤), op_id, M.obj.presheaf.map_id, ConcreteCategory.id_apply])
    rw [hφ1, Scheme.Modules.nonvanishingLocus_map, htop_st.1]; exact le_inf le_rfl le_top⟩
  have : IsIso φ := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible φ; exact LineBundleClass.mk_eq_one_iff.mpr ⟨(asIso φ).symm⟩

private lemma geometricallyIntegral_of_isPullback {K : Type u} [Field K] {L : CommRingCat.{u}} [Field L] {X Y : Scheme.{u}}
    [X.Over (Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))] [Y.Over (Spec L)] {g : Y ⟶ X} {φ : CommRingCat.of K ⟶ L}
    (H : IsPullback g (Y ↘ Spec L) (X ↘ Spec (.of K)) (Spec.map φ)) : GeometricallyIntegral (Y ↘ Spec L) :=
  ⟨fun {_F} _ g' {_Y'} f' h' H' ↦ GeometricallyIntegral.geometrically_isIntegral (f := X ↘ Spec (.of K)) (g' ≫ Spec.map φ) (f' ≫ g) h' (H'.paste_horiz H)⟩

private lemma isProjectiveOver_of_isPullback {K R : Type u} [Field K] [CommRing R] [Algebra K R] {X Z : Scheme.{u}}
    [X.Over (Spec (.of K))] [hp : X.IsProjectiveOver K] [Z.Over (Spec (.of R))] {g : Z ⟶ X}
    (H : IsPullback g (Z ↘ Spec (.of R)) (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K R)))) : Z.IsProjectiveOver R := by
  obtain ⟨M, _, _, _, f, hf_closed, hf_over⟩ := hp; let H_PR := Proj.isPullback_symmetricAlgebra_baseChange K R M
  let ι := pullback.map (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K R))) (TauCeti.SymmetricAlgebra.projToSpec K M) (Spec.map (CommRingCat.ofHom (algebraMap K R))) f (𝟙 _) (𝟙 _) (by rw [Category.comp_id]; exact hf_over.comp_over.symm) (by simp)
  have hZ_pb : IsPullback ι (pullback.fst _ _) (pullback.fst _ _) f := (by refine IsPullback.of_right ?_ (by simp [ι]) (IsPullback.of_hasPullback _ _).flip; rw [show ι ≫ pullback.snd _ _ = pullback.snd _ _ by simp [ι], show f ≫ TauCeti.SymmetricAlgebra.projToSpec K M = X ↘ Spec (.of K) from hf_over.comp_over]; exact (IsPullback.of_hasPullback (X ↘ Spec (.of K)) _).flip)
  let φ := H.isoPullback.hom ≫ ι ≫ H_PR.isoPullback.inv; have := MorphismProperty.of_isPullback hZ_pb.flip hf_closed; have : IsClosedImmersion φ := inferInstance
  exact ⟨TensorProduct K R M, inferInstance, inferInstance, inferInstance, φ, this, ⟨by change φ ≫ TauCeti.SymmetricAlgebra.projToSpec R (TensorProduct K R M) = Z ↘ Spec (.of R); simp [φ, ι, H.isoPullback_hom_snd]⟩⟩

private lemma aff_proj_props {R : Type u} [CommRing R] (Z : Scheme.{u}) [Z.Over (Spec (.of R))] [Z.IsProjectiveOver R] :
    IsProper (Z ↘ Spec (.of R)) ∧ CompactSpace Z ∧ IsSeparated (terminal.from Z) ∧ IsAffineHom (pullback.diagonal (terminal.from Z)) :=
  have hp : IsProper (Z ↘ Spec (.of R)) := Scheme.IsProjectiveOver.isProper (R := R)
  have hsep : IsSeparated (terminal.from Z) := by rw [← terminal.comp_from (Z ↘ Spec (.of R))]; infer_instance
  ⟨hp, QuasiCompact.compactSpace_of_compactSpace (Z ↘ Spec (.of R)), hsep, inferInstance⟩

private lemma flat_stalk_of_isInvertible {R : Type u} [CommRing R] {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
    [Flat (Z ↘ Spec (.of R))] (M : Z.Modules) [SheafOfModules.isInvertible Z M] (x : Z) : Module.Flat R ↑(M.presheaf.stalk x) := by
  obtain ⟨e₀⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible M x; have : IsScalarTower R ↑(Z.presheaf.stalk x) ↑(M.presheaf.stalk x) := inferInstance
  have hz_flat : Module.Flat R ↑(Z.presheaf.stalk x) := by
    let f := Z ↘ Spec (.of R); let p : PrimeSpectrum R := f x; have : p.asIdeal.IsPrime := p.isPrime; let g₁ : R →+* Localization.AtPrime p.asIdeal := algebraMap R _
    let g₂ := (Spec.stalkIso (.of R) p).inv.hom; let g₃ := (f.stalkMap x).hom
    have hg₁ : g₁.Flat := (by unfold RingHom.Flat; convert IsLocalization.flat (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl; exact Algebra.algebra_ext _ _ fun _ ↦ rfl)
    have heq : (g₃.comp g₂).comp g₁ = algebraMap R ↑(Z.presheaf.stalk x) := by
      have h1 : CommRingCat.ofHom ((g₃.comp g₂).comp g₁) = CommRingCat.ofHom (algebraMap R (Localization.AtPrime p.asIdeal)) ≫ (Spec.stalkIso (.of R) p).inv ≫ f.stalkMap x := rfl
      rw [← Category.assoc, Spec.algebraMap_stalkIso_inv (R := .of R) p] at h1
      have hbg : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop = CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections R Z) := (by ext r; exact (Scheme.Modules.baseRingToGlobalSections_apply R Z r).symm)
      have hcomp_ap := congrArg Scheme.Hom.appTop (Scheme.fromSpecStalk_comp_over R Z x); rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop] at hcomp_ap
      have h_lhs := congrArg (fun k ↦ (Scheme.ΓSpecIso (.of R)).inv ≫ k ≫ (Scheme.ΓSpecIso (Z.presheaf.stalk x)).hom) hcomp_ap
      have hid : (Spec (Z.presheaf.stalk x)).presheaf.map (homOfLE le_top).op = 𝟙 _ := (Spec (Z.presheaf.stalk x)).presheaf.map_id _
      rw [← Category.assoc, ← Category.assoc, hbg, Category.assoc, Category.assoc, Category.assoc, hid, Category.id_comp, Iso.inv_hom_id, Category.comp_id] at h_lhs
      have h_rhs : (Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom (algebraMap R ↑(Z.presheaf.stalk x)))) ≫ (Scheme.ΓSpecIso (Z.presheaf.stalk x)).hom = CommRingCat.ofHom (algebraMap R ↑(Z.presheaf.stalk x)) := (by
        change (Scheme.ΓSpecIso (.of R)).inv ≫ _ ≫ (Scheme.ΓSpecIso (.of ↑(Z.presheaf.stalk x))).hom = _; rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id])
      have h2 : CommRingCat.ofHom ((g₃.comp g₂).comp g₁) = CommRingCat.ofHom (Scheme.Modules.baseRingToGlobalSections R Z) ≫ Z.presheaf.germ ⊤ x (by trivial) := (by refine h1.trans ?_; erw [Category.assoc, f.germ_stalkMap ⊤ x (by trivial), ← Category.assoc, hbg]; rfl)
      exact congrArg CommRingCat.Hom.hom (h2.trans (h_lhs.trans h_rhs))
    change RingHom.Flat (algebraMap R ↑(Z.presheaf.stalk x)); rw [← heq, RingHom.comp_assoc]; exact hg₁.comp ((RingHom.Flat.of_bijective (Spec.stalkIso (.of R) p).symm.commRingCatIsoToRingEquiv.bijective).comp (Flat.stalkMap f x))
  exact Module.Flat.of_linearEquiv (e₀.symm.restrictScalars R)

private lemma affinePullback_props {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K] [Y.Over (Spec (.of K))]
    {U : Scheme.{u}} (fU : U ⟶ Y) (R : Type u) [CommRing R] (eU : U ≅ Spec (.of R)) :
    let f := pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)); let X_R := pullback f fU
    let _ : Algebra K R := (Spec.preimage (eU.inv ≫ fU ≫ (Y ↘ Spec (.of K)))).hom.toAlgebra; let _ : X_R.Over (Spec (.of R)) := ⟨pullback.snd f fU ≫ eU.hom⟩
    IsPullback (pullback.fst f fU ≫ pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) (X_R ↘ Spec (.of R)) (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K R))) ∧ X_R.IsProjectiveOver R ∧ Flat (X_R ↘ Spec (.of R)) := by
  intro f X_R _ _; have h1 : IsPullback (pullback.fst f fU) (X_R ↘ Spec (.of R)) f (eU.inv ≫ fU) := IsPullback.of_iso (IsPullback.of_hasPullback f fU) (Iso.refl _) (Iso.refl _) eU (Iso.refl _) (by simp) rfl (by simp) (by simp)
  have H : IsPullback (pullback.fst f fU ≫ pullback.fst (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) (X_R ↘ Spec (.of R)) (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K R))) := (by
    rw [show Spec.map (CommRingCat.ofHom (algebraMap K R)) = eU.inv ≫ fU ≫ (Y ↘ Spec (.of K)) from Spec.homEquiv.symm_apply_apply _]; exact h1.paste_horiz (IsPullback.of_hasPullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))))
  exact ⟨H, isProjectiveOver_of_isPullback H, MorphismProperty.of_isPullback H inferInstance⟩

private lemma geometricallyIntegral_affine_fiber {K R : Type u} [Field K] [CommRing R] [Algebra K R] {X X_R : Scheme.{u}}
    [X.Over (Spec (.of K))] [GeometricallyIntegral (X ↘ Spec (.of K))] [X_R.Over (Spec (.of R))] {g_X : X_R ⟶ X}
    (H_XR : IsPullback g_X (X_R ↘ Spec (.of R)) (X ↘ Spec (.of K)) (Spec.map (CommRingCat.ofHom (algebraMap K R)))) (p : PrimeSpectrum R) :
    let Y_p := pullback (X_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))
    let _ : Y_p.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩; GeometricallyIntegral (Y_p ↘ Spec (.of p.asIdeal.ResidueField)) := by
  intro Y_p _; have hcomp : Spec.map (CommRingCat.ofHom ((algebraMap R p.asIdeal.ResidueField).comp (algebraMap K R))) = Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R)) := (by rw [← Spec.map_comp]; rfl)
  exact geometricallyIntegral_of_isPullback (H := by rw [hcomp]; exact (IsPullback.of_hasPullback (X_R ↘ Spec (.of R)) _).paste_horiz H_XR)

private lemma upperSemicontinuous_fiberCohomologyFinrank_of_isProjectiveOver {K : Type u} [Field K] {X Y : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsProjectiveOver K] [GeometricallyIntegral (X ↘ Spec (.of K))] [Y.Over (Spec (.of K))] [IsLocallyNoetherian Y]
    (M : InvertibleSheaf (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))) : UpperSemicontinuous (M.obj.fiberCohomologyFinrank (pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) 0) := by
  let f := pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have hfib_prop (y : Y) : IsProper (f.fiberToSpecResidueField y) := MorphismProperty.of_isPullback ((IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).paste_horiz (IsPullback.of_hasPullback _ _)) (Scheme.IsProjectiveOver.isProper (R := K))
  have (s : Y) : CompactSpace (f.fiber s) := have := hfib_prop s; QuasiCompact.compactSpace_of_compactSpace (f.fiberToSpecResidueField s)
  have (s : Y) : QuasiSeparatedSpace (f.fiber s) := have := hfib_prop s; quasiSeparatedSpace_of_quasiSeparated (f.fiberToSpecResidueField s)
  rw [f.upperSemicontinuous_fiberCohomologyFinrank_iff_openCover M.obj Y.affineCover 0]; intro i
  let U := Y.affineCover.X i; have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion (Y.affineCover.f i); let R := Γ(U, ⊤)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U⟩; let eU : U ≅ Spec (.of R) := U.isoSpec
  let : Algebra K R := (Spec.preimage (eU.inv ≫ Y.affineCover.f i ≫ (Y ↘ Spec (.of K)))).hom.toAlgebra; let X_R := pullback f (Y.affineCover.f i); let f_U := pullback.snd f (Y.affineCover.f i); let : X_R.Over (Spec (.of R)) := ⟨f_U ≫ eU.hom⟩
  obtain ⟨_, _, _⟩ := affinePullback_props (K := K) (X := X) (Y.affineCover.f i) R eU; obtain ⟨_, _, _, _⟩ := aff_proj_props (R := R) X_R; let M_R := (InvertibleSheaf.pullback (pullback.fst f (Y.affineCover.f i))).obj M
  have hUSC_Spec := TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_fiber M_R.obj (fun x ↦ flat_stalk_of_isInvertible M_R.obj x) (fun n ↦ Scheme.Modules.finite_cohomology_of_isProjectiveOver R M_R.obj n) 0
  have heq : M_R.obj.fiberCohomologyFinrank f_U 0 = (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField (Scheme.Modules.Cohomology ((Scheme.Modules.pullback (pullback.fst (X_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M_R.obj) 0)) ∘ eU.hom.base := by
    ext u; rw [Scheme.Modules.fiberCohomologyFinrank_def]; dsimp only [Function.comp_apply]
    let p : PrimeSpectrum R := eU.hom u; let k₁ := U.residueField u; let k₂ := p.asIdeal.ResidueField; let iso_res : CommRingCat.of k₂ ≅ CommRingCat.of k₁ := (Scheme.Spec.residueFieldIso (.of R) p).symm ≪≫ asIso (eU.hom.residueFieldMap u); let : Algebra k₂ k₁ := iso_res.hom.hom.toAlgebra; let Y_p := pullback (X_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R k₂))); let : Y_p.Over (Spec (.of k₂)) := ⟨pullback.snd _ _⟩; have : CompactSpace Y_p := QuasiCompact.compactSpace_of_compactSpace (Y_p ↘ Spec (.of k₂)); have : QuasiSeparatedSpace Y_p := quasiSeparatedSpace_of_quasiSeparated (Y_p ↘ Spec (.of k₂)); let _ := f_U.fiberOverSpecResidueField u
    have hcomm : U.fromSpecResidueField u ≫ eU.hom = Spec.map iso_res.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R k₂)) := (by dsimp only [iso_res, Iso.trans_hom, Iso.symm_hom, asIso_hom]; rw [Spec.map_comp, Category.assoc, Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p]; exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField eU.hom u).symm)
    let g_p : f_U.fiber u ⟶ Y_p := pullback.lift (f_U.fiberι u) (f_U.fiberToSpecResidueField u ≫ Spec.map iso_res.hom) (by have hc : f_U.fiberι u ≫ f_U = f_U.fiberToSpecResidueField u ≫ U.fromSpecResidueField u := pullback.condition; change f_U.fiberι u ≫ f_U ≫ eU.hom = _; rw [← Category.assoc, hc, Category.assoc, hcomm, Category.assoc])
    have H_p : IsPullback g_p (f_U.fiber u ↘ Spec (CommRingCat.of k₁)) (Y_p ↘ Spec (CommRingCat.of k₂)) (Spec.map (CommRingCat.ofHom (algebraMap k₂ k₁))) := (by rw [show Spec.map (CommRingCat.ofHom (algebraMap k₂ k₁)) = Spec.map iso_res.hom from rfl]; refine IsPullback.of_right ?_ (by change g_p ≫ pullback.snd _ _ = _; simp [g_p]; rfl) (IsPullback.of_hasPullback _ _); exact IsPullback.of_iso (IsPullback.of_hasPullback f_U (U.fromSpecResidueField u)) (Iso.refl _) (Iso.refl _) (Iso.refl _) eU (by simp [g_p]; rfl) (by simp; rfl) (by simp; rfl) (by simpa using hcomm))
    have hfin := finrank_cohomology_pullback_eq_of_isPullback H_p ((Scheme.Modules.pullback (pullback.fst (X_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R k₂))))).obj M_R.obj) 0; have hiso : (Scheme.Modules.pullback g_p).obj ((Scheme.Modules.pullback (pullback.fst (X_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R k₂))))).obj M_R.obj) ≅ (Scheme.Modules.pullback (f_U.fiberι u)).obj M_R.obj := (Scheme.Modules.pullbackComp g_p _).app M_R.obj ≪≫ (Scheme.Modules.pullbackCongr (by simp [g_p])).app M_R.obj
    rw [← (Scheme.Modules.cohomologyBaseLinearEquivOfIso (R := k₁) hiso 0).finrank_eq, hfin]; rfl
  change UpperSemicontinuous (M_R.obj.fiberCohomologyFinrank f_U 0); rw [heq]; exact hUSC_Spec.comp eU.hom.continuous

/-- The locus of points `y : Y` where the fiber restriction of `L` is trivial is closed in `Y`. -/
theorem isClosed_trivialFiberLocus {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    [GeometricallyIntegral (X ↘ Spec (.of K))] {Y : Scheme.{u}} [Y.Over (Spec (.of K))] [IsLocallyNoetherian Y]
    (L : InvertibleSheaf (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))) :
    IsClosed {y : Y | LineBundleClass.pullback ((pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).fiberι y) (LineBundleClass.mk L) = 1} := by
  let f := pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))
  have hiff (y : Y) : LineBundleClass.pullback (f.fiberι y) (LineBundleClass.mk L) = 1 ↔ 1 ≤ L.obj.fiberCohomologyFinrank f 0 y ∧ 1 ≤ L.dual.obj.fiberCohomologyFinrank f 0 y := by
    let φ := Spec.preimage (Y.fromSpecResidueField y ≫ (Y ↘ Spec (.of K))); have H_fib : IsPullback (f.fiberι y ≫ pullback.fst _ _) (f.fiberToSpecResidueField y) (X ↘ Spec (.of K)) (Spec.map φ) := (by rw [Spec.map_preimage]; exact (IsPullback.of_hasPullback f (Y.fromSpecResidueField y)).paste_horiz (IsPullback.of_hasPullback _ _))
    let _ := f.fiberOverSpecResidueField y; have : IsProper (f.fiber y ↘ Spec (Y.residueField y)) := MorphismProperty.of_isPullback H_fib (Scheme.IsProjectiveOver.isProper (R := K) (X := X)); have : GeometricallyIntegral (f.fiber y ↘ Spec (Y.residueField y)) := geometricallyIntegral_of_isPullback H_fib; let Ly := (InvertibleSheaf.pullback (f.fiberι y)).obj L; have hL : LineBundleClass.pullback (f.fiberι y) (LineBundleClass.mk L) = LineBundleClass.mk Ly := LineBundleClass.pullback_mk _ _
    obtain ⟨hd⟩ : Nonempty (Ly.dual.obj ≅ (Scheme.Modules.pullback (f.fiberι y)).obj L.dual.obj) := (by change Nonempty (Ly.dual.obj ≅ ((InvertibleSheaf.pullback (f.fiberι y)).obj L.dual).obj); rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.inv_mk, ← hL, ← LineBundleClass.pullback_inv, LineBundleClass.inv_mk, LineBundleClass.pullback_mk])
    rw [hL, Scheme.Modules.fiberCohomologyFinrank_def, Scheme.Modules.fiberCohomologyFinrank_def, isIso_trivial_iff_finrank_pos (L := Y.residueField y) (f.fiber y) Ly, (Scheme.Modules.cohomologyBaseLinearEquivOfIso (R := Y.residueField y) hd 0).finrank_eq, Nat.succ_le_iff, Nat.succ_le_iff]; rfl
  have hset : {y : Y | LineBundleClass.pullback (f.fiberι y) (LineBundleClass.mk L) = 1} = {y : Y | L.obj.fiberCohomologyFinrank f 0 y < 1}ᶜ ∩ {y : Y | L.dual.obj.fiberCohomologyFinrank f 0 y < 1}ᶜ := (by ext y; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]; exact hiff y)
  have hopen (M : InvertibleSheaf (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))) : IsOpen {y : Y | M.obj.fiberCohomologyFinrank f 0 y < 1} := isOpen_iff_mem_nhds.mpr fun y hy ↦ upperSemicontinuous_fiberCohomologyFinrank_of_isProjectiveOver M y 1 hy
  rw [hset]; exact (hopen L).isClosed_compl.inter (hopen L.dual).isClosed_compl

private lemma fiber_trivial_on_affine_pullback {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    [GeometricallyIntegral (X ↘ Spec (.of K))] [Y.Over (Spec (.of K))] (L : InvertibleSheaf (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))))
    (hfib : ∀ y : Y, LineBundleClass.pullback ((pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).fiberι y) (LineBundleClass.mk L) = 1)
    {R : Type u} [CommRing R] {U : Scheme.{u}} (fU : U ⟶ Y) (eU : U ≅ Spec (.of R)) :
    let f := pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)); let X_R := pullback f fU; let _ : X_R.Over (Spec (.of R)) := ⟨pullback.snd f fU ≫ eU.hom⟩
    let M_R := (InvertibleSheaf.pullback (pullback.fst f fU)).obj L
    ∀ p : PrimeSpectrum R, LineBundleClass.pullback (pullback.fst (X_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) (LineBundleClass.mk M_R) = 1 := by
  intro f X_R _ M_R p; let u : U := eU.inv p; let y : Y := fU u; let k₂ := p.asIdeal.ResidueField
  let Y_p := pullback (X_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R k₂))); let g_p := pullback.fst (X_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R k₂)))
  let h₁ := fU.residueFieldMap u; let h₂ := eU.inv.residueFieldMap p ≫ (Scheme.Spec.residueFieldIso (.of R) p).hom
  have hcomm : Spec.map (CommRingCat.ofHom (algebraMap R k₂)) ≫ eU.inv ≫ fU = Spec.map (h₁ ≫ h₂) ≫ Y.fromSpecResidueField y := by
    have hsp : Spec.map (Scheme.Spec.residueFieldIso (.of R) p).hom ≫ (Spec (.of R)).fromSpecResidueField p = Spec.map (CommRingCat.ofHom (algebraMap R k₂)) := (by rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) p, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp])
    calc Spec.map (CommRingCat.ofHom (algebraMap R k₂)) ≫ eU.inv ≫ fU = Spec.map (Scheme.Spec.residueFieldIso (.of R) p).hom ≫ ((Spec (.of R)).fromSpecResidueField p ≫ eU.inv) ≫ fU := by rw [← hsp, Category.assoc, Category.assoc]
      _ = Spec.map (Scheme.Spec.residueFieldIso (.of R) p).hom ≫ Spec.map (eU.inv.residueFieldMap p) ≫ U.fromSpecResidueField u ≫ fU := by rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField eU.inv p, Category.assoc]
      _ = Spec.map (h₁ ≫ h₂) ≫ Y.fromSpecResidueField y := by rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField fU u]; dsimp only [h₁, h₂]; rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  let q : Y_p ⟶ f.fiber y := pullback.lift (g_p ≫ pullback.fst f fU) (pullback.snd (X_R ↘ Spec (.of R)) _ ≫ Spec.map (h₁ ≫ h₂)) (by
    have hc : g_p ≫ pullback.snd f fU ≫ eU.hom = pullback.snd (X_R ↘ Spec (.of R)) _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R k₂)) := pullback.condition; rw [Category.assoc, pullback.condition, ← Category.assoc]
    calc (g_p ≫ pullback.snd f fU) ≫ fU = (g_p ≫ pullback.snd f fU ≫ eU.hom) ≫ eU.inv ≫ fU := by simp [Category.assoc]
      _ = pullback.snd (X_R ↘ Spec (.of R)) _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R k₂)) ≫ eU.inv ≫ fU := by rw [hc, Category.assoc]
      _ = (pullback.snd (X_R ↘ Spec (.of R)) _ ≫ Spec.map (h₁ ≫ h₂)) ≫ Y.fromSpecResidueField y := by rw [hcomm, Category.assoc])
  have hq : q ≫ f.fiberι y = g_p ≫ pullback.fst f fU := pullback.lift_fst _ _ _; change LineBundleClass.pullback g_p (LineBundleClass.mk M_R) = 1; dsimp only [M_R]
  rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, ← hq, ← LineBundleClass.pullback_comp, hfib y, LineBundleClass.pullback_one]

private lemma fiber_finrank_eq_one {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (M : InvertibleSheaf X) (htriv : ∀ p : PrimeSpectrum R, LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) (LineBundleClass.mk M) = 1)
    (hgi : ∀ p : PrimeSpectrum R, GeometricallyIntegral ((pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) : Scheme.{u}) ↘ Spec (.of p.asIdeal.ResidueField)))
    (p : PrimeSpectrum R) : Module.finrank p.asIdeal.ResidueField (Scheme.Modules.Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M.obj) 0) = 1 := by
  let Y_p : Scheme.{u} := pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))); let : Y_p.Over (Spec (.of p.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
  have : IsProper (Y_p ↘ Spec (.of p.asIdeal.ResidueField)) := MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) ‹_›; have : GeometricallyIntegral (Y_p ↘ Spec (.of p.asIdeal.ResidueField)) := hgi p
  exact finrank_cohomology_zero_eq_one Y_p ((InvertibleSheaf.pullback _).obj M) ((LineBundleClass.pullback_mk _ M).symm.trans (htriv p))

private lemma isInvertible_pushforward_of_trivial_fibers {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    [GeometricallyIntegral (X ↘ Spec (.of K))] [Y.Over (Spec (.of K))] [IsLocallyNoetherian Y] [AlgebraicGeometry.IsReduced Y]
    (L : InvertibleSheaf (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))))
    (hfib : ∀ y : Y, LineBundleClass.pullback ((pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).fiberι y) (LineBundleClass.mk L) = 1) :
    SheafOfModules.isInvertible Y ((Scheme.Modules.pushforward (pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))).obj L.obj) := by
  let f := pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)); have : IsProper f := MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) (Scheme.IsProjectiveOver.isProper (R := K))
  let F := (Scheme.Modules.pushforward f).obj L.obj; have : F.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward L.obj f; let 𝒰 := Y.affineCover
  have hlocal (i : 𝒰.I₀) : ∃ (E_i : FiniteLocallyFreeSheaf (𝒰.X i)), Nonempty (E_i.obj ≅ (Scheme.Modules.pullback (𝒰.f i)).obj F) ∧ ∀ u : 𝒰.X i, E_i.rank u = 1 := by
    let U := 𝒰.X i; have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion (𝒰.f i); have : AlgebraicGeometry.IsReduced U := isReduced_of_isOpenImmersion (𝒰.f i)
    let R := Γ(U, ⊤); have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U⟩; let eU : U ≅ Spec (.of R) := U.isoSpec
    let : Algebra K R := (Spec.preimage (eU.inv ≫ 𝒰.f i ≫ (Y ↘ Spec (.of K)))).hom.toAlgebra; let X_R := pullback f (𝒰.f i); let f_U := pullback.snd f (𝒰.f i); let f_R := f_U ≫ eU.hom; let : X_R.Over (Spec (.of R)) := ⟨f_R⟩
    obtain ⟨H_XR, _, _⟩ := affinePullback_props (K := K) (X := X) (𝒰.f i) R eU; obtain ⟨_, _, _, _⟩ := aff_proj_props (R := R) X_R
    let M_R := (InvertibleSheaf.pullback (pullback.fst f (𝒰.f i))).obj L; have hfin_p := fiber_finrank_eq_one M_R (fiber_trivial_on_affine_pullback L hfib (𝒰.f i) eU) (geometricallyIntegral_affine_fiber H_XR)
    have hconst : IsLocallyConstant (fun p : PrimeSpectrum R ↦ Module.finrank p.asIdeal.ResidueField (Scheme.Modules.Cohomology ((Scheme.Modules.pullback (pullback.fst (X_R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M_R.obj) 0)) := (by
      rw [show (fun p : PrimeSpectrum R ↦ _) = fun _ ↦ 1 from funext hfin_p]; exact IsLocallyConstant.const 1)
    have hflatM (x : X_R) : Module.Flat R ↑(M_R.obj.presheaf.stalk x) := flat_stalk_of_isInvertible M_R.obj x; have hfinM (n : ℕ) : Module.Finite R (Scheme.Modules.Cohomology M_R.obj n) := Scheme.Modules.finite_cohomology_of_isProjectiveOver R M_R.obj n
    have : Module.Projective R (Scheme.Modules.Cohomology M_R.obj 0) := projective_cohomology_of_isLocallyConstant_finrank_cohomology_fiber M_R.obj hflatM hfinM hconst; have : Module.Finite R (Scheme.Modules.Cohomology M_R.obj 0) := hfinM 0
    have hrank0 (p : PrimeSpectrum R) : Module.rankAtStalk (Scheme.Modules.Cohomology M_R.obj 0) p = 1 := (rankAtStalk_cohomology_eq_finrank_cohomology_fiber M_R.obj hflatM hfinM hconst p).trans (hfin_p p)
    let G_R := (Scheme.Modules.pushforward f_R).obj M_R.obj; have : G_R.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward M_R.obj f_R
    have : IsIso (Scheme.Modules.fromTildeΓ G_R) := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent G_R; let N_R := moduleSpecΓFunctor.obj G_R
    let e_base : Scheme.Modules.Cohomology M_R.obj 0 ≃ₗ[R] N_R :=
      { toFun := fun c ↦ Scheme.Modules.cohomologyZeroLinearEquiv M_R.obj c, invFun := fun s ↦ (Scheme.Modules.cohomologyZeroLinearEquiv M_R.obj).symm s, left_inv := (Scheme.Modules.cohomologyZeroLinearEquiv M_R.obj).left_inv, right_inv := (Scheme.Modules.cohomologyZeroLinearEquiv M_R.obj).right_inv
        map_add' := fun _ _ ↦ map_add _ _ _, map_smul' := fun r c ↦ by change Scheme.Modules.cohomologyZeroLinearEquiv M_R.obj ((Scheme.Modules.baseRingToGlobalSections R X_R r) • c) = (f_R.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) • Scheme.Modules.cohomologyZeroLinearEquiv M_R.obj c; rw [LinearEquiv.map_smul, Scheme.Modules.baseRingToGlobalSections_apply]; rfl }
    have : Module.Finite R N_R := Module.Finite.equiv e_base; have : Module.Projective R N_R := Module.Projective.of_equiv e_base
    have hflf_GR : Scheme.Modules.isFiniteLocallyFree (Spec (.of R)) G_R := (Scheme.Modules.isFiniteLocallyFree (Spec (.of R))).prop_of_iso (asIso (Scheme.Modules.fromTildeΓ G_R)) (isFiniteLocallyFree_tilde N_R)
    have H1 : IsPullback (pullback.fst f (𝒰.f i)) f_U f (𝒰.f i) := IsPullback.of_hasPullback f (𝒰.f i); have H2 : IsPullback (𝟙 X_R) f_R f_U eU.inv := IsPullback.of_horiz_isIso ⟨by simp [f_R]⟩
    have : QuasiCompact f_U := MorphismProperty.of_isPullback H1 inferInstance; have : QuasiSeparated f_U := MorphismProperty.of_isPullback H1 inferInstance; have : IsIso ((Scheme.Modules.pushforwardBaseChange H1.toCommSq).app L.obj) := Scheme.Modules.isIso_pushforwardBaseChange_app H1 L.obj; have : IsIso ((Scheme.Modules.pushforwardBaseChange H2.toCommSq).app M_R.obj) := Scheme.Modules.isIso_pushforwardBaseChange_app H2 M_R.obj; let E_GR : FiniteLocallyFreeSheaf (Spec (.of R)) := ⟨G_R, hflf_GR⟩; let E_Ui : FiniteLocallyFreeSheaf U := (FiniteLocallyFreeSheaf.pullback eU.hom).obj E_GR
    refine ⟨E_Ui, ⟨eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj eU.hom E_GR) ≪≫ (Scheme.Modules.pullback eU.hom).mapIso (((Scheme.Modules.pushforward f_R).mapIso ((Scheme.Modules.pullbackId X_R).app M_R.obj)).symm ≪≫ (asIso ((Scheme.Modules.pushforwardBaseChange H2.toCommSq).app M_R.obj)).symm) ≪≫ ((Scheme.Modules.pullbackComp eU.hom eU.inv).app _ ≪≫ eqToIso (congrArg (fun g ↦ (Scheme.Modules.pullback g).obj _) eU.hom_inv_id) ≪≫ (Scheme.Modules.pullbackId U).app _) ≪≫ (asIso ((Scheme.Modules.pushforwardBaseChange H1.toCommSq).app L.obj)).symm⟩, fun u ↦ ?_⟩
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply, FiniteLocallyFreeSheaf.rank_apply_eq_rankAtStalk]; exact (congrFun (Module.rankAtStalk_eq_of_equiv e_base.symm) (eU.hom u)).trans (hrank0 (eU.hom u))
  have hflf : Scheme.Modules.isFiniteLocallyFree Y F := (Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback 𝒰 F).mpr fun i ↦ by obtain ⟨E_i, ⟨e_i⟩, _⟩ := hlocal i; exact (Scheme.Modules.isFiniteLocallyFree (𝒰.X i)).prop_of_iso e_i E_i.property
  refine (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨F, hflf⟩).mpr fun y ↦ ?_; obtain ⟨u, hu⟩ := 𝒰.covers y; obtain ⟨E_i, ⟨e_i⟩, hr_i⟩ := hlocal (𝒰.idx y)
  rw [← hu, ← FiniteLocallyFreeSheaf.rank_pullback_apply (𝒰.f (𝒰.idx y)) ⟨F, hflf⟩ u, ← FiniteLocallyFreeSheaf.rank_eq_of_iso (e_i ≪≫ eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝒰.f (𝒰.idx y)) ⟨F, hflf⟩).symm)]; exact hr_i u

private lemma cech_cycle_glues {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules) {ι : Type u} [Finite ι] (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤)
    (cz : ((cechComplexFunctor U).obj ((Scheme.Modules.sectionsBasePresheafFunctor R).obj M)).X 0) (hcz : (((cechComplexFunctor U).obj ((Scheme.Modules.sectionsBasePresheafFunctor R).obj M)).d 0 1).hom cz = 0) (i : ι) :
    ∃ s : Γ(M, ⊤), (Pi.π (fun b : Fin 1 → ι ↦ ((Scheme.Modules.sectionsBasePresheafFunctor R).obj M).obj (op (∏ᶜ fun j ↦ U (b j)))) fun _ ↦ i).hom cz = M.presheaf.map (homOfLE le_top : (∏ᶜ fun _ : Fin 1 ↦ U i) ⟶ ⊤).op s := by
  let Q := (Scheme.Modules.sectionsBasePresheafFunctor R).obj M; let C := (cechComplexFunctor U).obj Q
  have hcompat (j₁ j₂ : ι) : M.presheaf.map (homOfLE inf_le_left : U j₁ ⊓ U j₂ ⟶ U j₁).op (M.presheaf.map (Pi.lift fun _ ↦ 𝟙 (U j₁) : U j₁ ⟶ ∏ᶜ fun _ : Fin 1 ↦ U j₁).op ((Pi.π (fun c : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (c j)))) fun _ ↦ j₁).hom cz)) =
      M.presheaf.map (homOfLE inf_le_right : U j₁ ⊓ U j₂ ⟶ U j₂).op (M.presheaf.map (Pi.lift fun _ ↦ 𝟙 (U j₂) : U j₂ ⟶ ∏ᶜ fun _ : Fin 1 ↦ U j₂).op ((Pi.π (fun c : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (c j)))) fun _ ↦ j₂).hom cz)) := by
    let b : Fin 2 → ι := fun k ↦ if k = 0 then j₁ else j₂; let i_b : U j₁ ⊓ U j₂ ⟶ ∏ᶜ fun j ↦ U (b j) := Pi.lift fun k ↦ match k with | ⟨0, _⟩ => homOfLE inf_le_left | ⟨1, _⟩ => homOfLE inf_le_right
    have hdiff := congrArg (fun φ ↦ (φ ≫ Q.map i_b.op).hom cz) (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π U Q 0 b); let πb := Pi.π (fun c : Fin 2 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (c j)))) b
    have hb : ((C.d 0 1 ≫ πb) ≫ Q.map i_b.op).hom cz = 0 := (by change (Q.map i_b.op).hom (πb.hom ((C.d 0 1).hom cz)) = 0; rw [hcz]; erw [map_zero, map_zero])
    have hsum : ((Pi.π (fun c : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (c j)))) (b ∘ Fin.succAbove 0) ≫ Q.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (b j)) (Fin.succAbove 0 x)).op) ≫ Q.map i_b.op).hom cz =
        ((Pi.π (fun c : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (c j)))) (b ∘ Fin.succAbove 1) ≫ Q.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (b j)) (Fin.succAbove 1 x)).op) ≫ Q.map i_b.op).hom cz := (by
      erw [hb, Preadditive.sum_comp, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, Preadditive.zsmul_comp, ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply, neg_one_zsmul] at hdiff; rw [← sub_eq_add_neg] at hdiff; exact eq_of_sub_eq_zero hdiff.symm)
    have hterm (g : Fin 1 → ι) (j : ι) (hg : g = fun _ ↦ j) (p' : ∏ᶜ (fun k ↦ U (b k)) ⟶ ∏ᶜ (fun k ↦ U (g k))) (f_res : U j₁ ⊓ U j₂ ⟶ U j) : ((Pi.π (fun c : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun k ↦ U (c k)))) g ≫ Q.map p'.op) ≫ Q.map i_b.op).hom cz =
        M.presheaf.map f_res.op (M.presheaf.map (Pi.lift fun _ ↦ 𝟙 (U j) : U j ⟶ ∏ᶜ fun _ : Fin 1 ↦ U j).op ((Pi.π (fun c : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun k ↦ U (c k)))) fun _ ↦ j).hom cz)) := (by
      subst hg; change (Q.map p'.op ≫ Q.map i_b.op).hom _ = (Q.map (Pi.lift fun _ ↦ 𝟙 (U j)).op ≫ Q.map f_res.op).hom _; rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp, ← op_comp, Subsingleton.elim (i_b ≫ p') (f_res ≫ Pi.lift fun _ ↦ 𝟙 (U j))]; rfl)
    rw [hterm _ j₂ (by ext k; fin_cases k; simp [b]) _ (homOfLE inf_le_right), hterm _ j₁ (by ext k; fin_cases k; simp [b]) _ (homOfLE inf_le_left)] at hsum; exact hsum.symm
  let F_ab : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  obtain ⟨s, hs, -⟩ := F_ab.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hcov.ge (fun j ↦ M.presheaf.map (Pi.lift fun _ ↦ 𝟙 (U j) : U j ⟶ ∏ᶜ fun _ : Fin 1 ↦ U j).op ((Pi.π (fun c : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (c j)))) fun _ ↦ j).hom cz)) hcompat
  refine ⟨s, ?_⟩; let W := ∏ᶜ fun _ : Fin 1 ↦ U i
  have heq1 : M.presheaf.map (homOfLE (Pi.π (fun _ : Fin 1 ↦ U i) 0).le : W ⟶ U i).op (M.presheaf.map (Pi.lift fun _ ↦ 𝟙 (U i) : U i ⟶ W).op ((Pi.π (fun b : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (b j)))) fun _ ↦ i).hom cz)) = (Pi.π (fun b : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (b j)))) fun _ ↦ i).hom cz := by
    have hc := CategoryTheory.Functor.map_comp M.presheaf (Pi.lift fun _ ↦ 𝟙 (U i) : U i ⟶ W).op (homOfLE (Pi.π (fun _ : Fin 1 ↦ U i) 0).le : W ⟶ U i).op
    rw [← op_comp, Subsingleton.elim (homOfLE (Pi.π (fun _ : Fin 1 ↦ U i) 0).le ≫ Pi.lift fun _ ↦ 𝟙 (U i)) (𝟙 W), op_id, CategoryTheory.Functor.map_id] at hc; exact (ConcreteCategory.congr_hom hc _).symm
  rw [← heq1, ← hs i, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, Subsingleton.elim (homOfLE (Pi.π (fun _ : Fin 1 ↦ U i) 0).le ≫ homOfLE le_top) (homOfLE le_top : W ⟶ ⊤)]

open scoped ChangeOfRings TensorProduct in
private lemma exists_global_section_nonvanishing_at_fiber {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] [Flat (X ↘ Spec (.of R))] (M : InvertibleSheaf X)
    (htriv : ∀ p : PrimeSpectrum R, LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) (LineBundleClass.mk M) = 1)
    (hgi : ∀ p : PrimeSpectrum R, GeometricallyIntegral ((pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) : Scheme.{u}) ↘ Spec (.of p.asIdeal.ResidueField)))
    (p : PrimeSpectrum R) (x : (pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) : Scheme.{u})) :
    ∃ s : Γ(M.obj, ⊤), pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) x ∈ M.obj.nonvanishingLocus s := by
  obtain ⟨_, _, _, _⟩ := aff_proj_props (R := R) X; let 𝒰 := X.affineCover.finiteSubcover; have : Finite 𝒰.I₀ := inferInstance; let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  let U : 𝒰.I₀ → X.Opens := fun i ↦ (𝒰.f i).opensRange; have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) := IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i); have hcov : ⨆ i, U i = ⊤ := 𝒰.iSup_opensRange
  obtain ⟨P, ψ, hP_ge, _, hP_fp, _, hψ_bc, hP_coh⟩ := exists_finite_projective_complex_cohomology_pullback (R := R) U M.obj hU hcov (fun z ↦ flat_stalk_of_isInvertible M.obj z) (fun n ↦ Scheme.Modules.finite_cohomology_of_isProjectiveOver R M.obj n)
  let f₀ : P.X (-1) ⟶ P.X 0 := P.d (-1) 0; let g₀ : P.X 0 ⟶ P.X 1 := P.d 0 1
  have hf₀_zero : f₀.hom = 0 := (by ext v; exact ((P.isZero_of_isStrictlyGE 0 (-1) (by omega)).eq_of_src f₀ 0 ▸ rfl)); have hfg0 : g₀.hom ∘ₗ f₀.hom = 0 := (by rw [← ModuleCat.hom_comp, P.d_comp_d, ModuleCat.hom_zero])
  have : Module.Finite R (P.X 0) := (hP_fp 0).1; have : Module.Finite R (P.X 1) := (hP_fp 1).1; have : Module.Projective R (P.X 1) := (hP_fp 1).2
  have hP_loc0 : IsLocallyConstant (fun q : PrimeSpectrum R ↦ Module.finrank q.asIdeal.ResidueField ((((ModuleCat.extendScalars (algebraMap R q.asIdeal.ResidueField)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).homology 0)) := by
    have hfin_q (q : PrimeSpectrum R) : Module.finrank q.asIdeal.ResidueField ((((ModuleCat.extendScalars (algebraMap R q.asIdeal.ResidueField)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).homology 0) = 1 := by
      let Yq : Scheme.{u} := pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R q.asIdeal.ResidueField))); let _ : Yq.Over (Spec (.of q.asIdeal.ResidueField)) := ⟨pullback.snd _ _⟩
      obtain ⟨e_coh⟩ := hP_coh q.asIdeal.ResidueField Yq (pullback.fst _ _) (IsPullback.of_hasPullback _ _) 0; exact e_coh.finrank_eq.trans (fiber_finrank_eq_one M htriv hgi q)
    rw [show (fun q ↦ _) = fun _ ↦ 1 from funext hfin_q]; exact IsLocallyConstant.const 1
  have hP_loc' := P.isLocallyConstant_finrank_fiber_homology_of_isLocallyConstant (by simp : (ComplexShape.up ℤ).prev 0 = -1) (by simp : (ComplexShape.up ℤ).next 0 = 1) hP_loc0
  have hbc_bij := LinearMap.homologyBaseChange_bijective_of_isLocallyConstant_finrank_fiber_homology p.asIdeal.ResidueField hfg0 hP_loc'
  let kp := p.asIdeal.ResidueField; let Y_p : Scheme.{u} := pullback (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R kp))); let : Y_p.Over (Spec (.of kp)) := ⟨pullback.snd _ _⟩
  let g_p := pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R kp))); have H_p : IsPullback g_p (Y_p ↘ Spec (.of kp)) (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R kp))) := IsPullback.of_hasPullback _ _
  let F := ModuleCat.extendScalars (algebraMap R kp); let P_p := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P; let Q := (Scheme.Modules.sectionsBasePresheafFunctor R).obj M.obj
  let C := (cechComplexFunctor U).obj Q; let φ_OC := (TauCeti.CategoryTheory.fromStrictMonoCechComplex U).app Q; let η₀ := ψ ≫ HomologicalComplex.extendMap φ_OC ComplexShape.embeddingUpNat
  let N := (Scheme.Modules.pullback g_p).obj M.obj; let Q_p := (Scheme.Modules.sectionsBasePresheafFunctor kp).obj N; let C_p := (cechComplexFunctor (fun i ↦ g_p ⁻¹ᵁ U i)).obj Q_p
  let η_p : P_p ⟶ C_p.extend ComplexShape.embeddingUpNat := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map η₀ ≫ (HomologicalComplex.mapExtendIso F C ComplexShape.embeddingUpNat).hom ≫ HomologicalComplex.extendMap (cechComplexBaseChangeIso H_p U M.obj hU).hom ComplexShape.embeddingUpNat
  have hη_p_eq : η_p = (F.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ ≫ (HomologicalComplex.mapExtendIso F ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U).obj Q) ComplexShape.embeddingUpNat).hom ≫ HomologicalComplex.extendMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ_OC) ComplexShape.embeddingUpNat ≫ HomologicalComplex.extendMap (cechComplexBaseChangeIso H_p U M.obj hU).hom ComplexShape.embeddingUpNat := (by
    dsimp only [η_p, η₀]; rw [Functor.map_comp, Category.assoc]; congr 1; rw [← Category.assoc, HomologicalComplex.mapExtendIso_hom_naturality F ComplexShape.embeddingUpNat φ_OC, Category.assoc, ← HomologicalComplex.extendMap_comp])
  have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ) := hψ_bc kp (algebraMap R kp); have : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map φ_OC) := (by simpa [φ_OC] using (F.mapHomotopyEquiv (TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv U Q)).quasiIso_inv)
  have : QuasiIso η_p := (by rw [hη_p_eq]; infer_instance); have : IsIso (HomologicalComplex.homologyMap η_p 0) := inferInstance
  obtain ⟨e_triv : ((InvertibleSheaf.pullback g_p).obj M).obj ≅ 𝟙_ Y_p.Modules⟩ := LineBundleClass.mk_eq_one_iff.mp ((LineBundleClass.pullback_mk g_p M).symm.trans (htriv p))
  let t₀ : Γ(N, ⊤) := Scheme.Modules.Hom.app e_triv.inv ⊤ (1 : Γ(Y_p, ⊤)); let hT_p : IsTerminal (⊤ : Y_p.Opens) := IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top) fun _ _ ↦ rfl
  let c₀ := (TauCeti.CategoryTheory.cechAugmentation₀ (fun i ↦ g_p ⁻¹ᵁ U i) hT_p Q_p).hom (t₀ : Q_p.obj (op ⊤)); let extCp := C_p.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0); let c₀' : (C_p.extend ComplexShape.embeddingUpNat).X 0 := extCp.inv.hom c₀; let Cp_ext := C_p.extend ComplexShape.embeddingUpNat
  have hc₀'_sc : (Cp_ext.sc 0).g.hom c₀' = 0 := by
    change ((Cp_ext.d 0 ((ComplexShape.up ℤ).next 0))).hom c₀' = 0; have hj : (ComplexShape.up ℤ).next 0 = 1 := (by simp)
    rw [hj, C_p.extend_d_eq ComplexShape.embeddingUpNat (i' := (0 : ℤ)) (j' := (1 : ℤ)) (i := 0) (j := 1) (by simp [ComplexShape.embeddingUpNat_f]) (by simp [ComplexShape.embeddingUpNat_f]), ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]; dsimp only [c₀']
    rw [show (C_p.extendXIso ComplexShape.embeddingUpNat (by simp [ComplexShape.embeddingUpNat_f])).hom.hom (extCp.inv.hom c₀) = c₀ from ConcreteCategory.congr_hom extCp.inv_hom_id c₀, show (C_p.d 0 1).hom c₀ = 0 from (by change (TauCeti.CategoryTheory.cechAugmentation₀ _ hT_p Q_p ≫ C_p.d 0 1).hom t₀ = 0; rw [TauCeti.CategoryTheory.cechAugmentation₀_comp_d]; rfl), map_zero]
  have : IsIso (P_p.homologyπ 0) := ShortComplex.isIso_homologyπ _ ((F.map_isZero (hP_ge.isZero ((ComplexShape.up ℤ).prev 0) (by simp))).eq_of_src _ _); have : IsIso (Cp_ext.homologyπ 0) := ShortComplex.isIso_homologyπ _ ((C_p.isZero_extend_X _ ((ComplexShape.up ℤ).prev 0) fun i hi ↦ by rw [ComplexShape.embeddingUpNat_f, show (ComplexShape.up ℤ).prev 0 = -1 by simp] at hi; omega).eq_of_src _ _); have hcomp_iso : IsIso (HomologicalComplex.cyclesMap η_p 0 ≫ Cp_ext.homologyπ 0) := (by rw [← HomologicalComplex.homologyπ_naturality]; infer_instance); have hcyc_iso : IsIso (HomologicalComplex.cyclesMap η_p 0) := IsIso.of_isIso_comp_right (HomologicalComplex.cyclesMap η_p 0) (Cp_ext.homologyπ 0); let y₁ : P_p.X 0 := (P_p.iCycles 0).hom ((inv (HomologicalComplex.cyclesMap η_p 0)).hom ((Cp_ext.sc 0).moduleCatCyclesIso.inv.hom ⟨c₀', hc₀'_sc⟩))
  have hy₁_map : (η_p.f 0).hom y₁ = c₀' := (by change (P_p.iCycles 0 ≫ η_p.f 0).hom _ = c₀'; rw [← HomologicalComplex.cyclesMap_i η_p 0, ModuleCat.hom_comp, LinearMap.comp_apply]; change (Cp_ext.iCycles 0).hom ((inv (HomologicalComplex.cyclesMap η_p 0) ≫ HomologicalComplex.cyclesMap η_p 0).hom _) = c₀'; rw [IsIso.inv_hom_id, ModuleCat.hom_id, LinearMap.id_apply]; exact ShortComplex.moduleCatCyclesIso_inv_iCycles_apply (Cp_ext.sc 0) ⟨c₀', hc₀'_sc⟩)
  have hy₁_d : (P_p.d 0 1).hom y₁ = 0 := (by have hj : (ComplexShape.up ℤ).next 0 = 1 := (by simp); change (P_p.d 0 1).hom ((P_p.iCycles 0).hom _) = 0; rw [← hj, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, P_p.iCycles_d]; rfl)
  let eP0 := ((P.X 0).extendScalarsAlgebraMapIso (S := kp)).toLinearEquiv; let eP1 := ((P.X 1).extendScalarsAlgebraMapIso (S := kp)).toLinearEquiv
  have hy₁_ker : eP0 y₁ ∈ LinearMap.ker (g₀.hom.baseChange kp) := (by have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (S := kp) g₀)) (eP0 y₁); rw [LinearMap.mem_ker]; exact eP1.symm.injective ((h.trans ((show (F.map g₀).hom (eP0.symm (eP0 y₁)) = (P_p.d 0 1).hom y₁ by rw [eP0.symm_apply_apply]; rfl).trans hy₁_d)).trans (map_zero _).symm))
  let S : Submodule kp (P_p.X 0) := Submodule.span kp (Set.range fun z : {z : P.X 0 // g₀.hom z = 0} ↦ eP0.symm ((1 : kp) ⊗ₜ[R] z.1))
  have hy₁_S : y₁ ∈ S := by
    obtain ⟨u, hu⟩ := hbc_bij.2 ⟨(f₀.hom.baseChange kp).range.mkQ (eP0 y₁), Submodule.mem_map_of_mem hy₁_ker⟩
    have hu_ex (v : kp ⊗[R] Submodule.map f₀.hom.range.mkQ g₀.hom.ker) : ∃ w ∈ S, (LinearMap.range (f₀.hom.baseChange kp)).mkQ (eP0 w) = (LinearMap.homologyBaseChange kp f₀.hom g₀.hom v : _) := by
      induction v using TensorProduct.inductionOn with
      | tmul c w => obtain ⟨_, ⟨z, hz, rfl⟩⟩ := w; refine ⟨c • eP0.symm ((1 : kp) ⊗ₜ[R] z), S.smul_mem c (Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩), ?_⟩; rw [map_smul, eP0.apply_symm_apply, LinearMap.coe_homologyBaseChange_tmul]; change _ = f₀.hom.cokernelBaseChangeEquiv (c ⊗ₜ[R] Submodule.Quotient.mk z); rw [LinearMap.cokernelBaseChangeEquiv_tmul]; simp [TensorProduct.smul_tmul']
      | add v₁ v₂ ih₁ ih₂ => obtain ⟨w₁, hw₁, h1⟩ := ih₁; obtain ⟨w₂, hw₂, h2⟩ := ih₂; exact ⟨w₁ + w₂, S.add_mem hw₁ hw₂, by rw [map_add, map_add, h1, h2, map_add]; rfl⟩
    obtain ⟨w, hwS, hw_eq⟩ := hu_ex u; have hmkQ_inj : Function.Injective (LinearMap.range (f₀.hom.baseChange kp)).mkQ := (by rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, LinearMap.range_eq_bot, hf₀_zero, LinearMap.baseChange_zero])
    exact (eP0.injective (hmkQ_inj (hw_eq.trans (congrArg Subtype.val hu)))) ▸ hwS
  obtain ⟨i, hxi⟩ : ∃ i : 𝒰.I₀, g_p x ∈ U i := Opens.mem_iSup.mp (hcov.symm ▸ trivial); let a : Fin 1 → 𝒰.I₀ := fun _ ↦ i; let W_p := ∏ᶜ fun j ↦ g_p ⁻¹ᵁ U (a j); let W := ∏ᶜ fun j ↦ U (a j)
  have hW_p_eq : W_p = g_p ⁻¹ᵁ U i := le_antisymm (Pi.π (fun j : Fin 1 ↦ g_p ⁻¹ᵁ U (a j)) 0).le (Pi.lift (fun _ ↦ 𝟙 (g_p ⁻¹ᵁ U i)) : g_p ⁻¹ᵁ U i ⟶ W_p).le
  have hxi_Wp : x ∈ W_p := hW_p_eq.symm ▸ hxi; let iWp : W_p ⟶ g_p ⁻¹ᵁ W := homOfLE (hW_p_eq.le.trans (g_p.preimage_mono (Pi.lift (fun _ ↦ 𝟙 (U i)) : U i ⟶ W).le)); let extC := C.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)
  have hsec_z (z : P.X 0) (hz : g₀.hom z = 0) : ∃ s : Γ(M.obj, ⊤), (Pi.π (fun b : Fin 1 → 𝒰.I₀ ↦ Q.obj (op (∏ᶜ fun j ↦ U (b j)))) a).hom (extC.hom.hom ((η₀.f 0).hom z)) = Q.map (homOfLE le_top : W ⟶ ⊤).op s := by
    let cz : C.X 0 := extC.hom.hom ((η₀.f 0).hom z)
    have hcz_d : (C.d 0 1).hom cz = 0 := by
      have hz0 : ((C.extend ComplexShape.embeddingUpNat).d 0 1).hom ((η₀.f 0).hom z) = 0 := (by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, η₀.comm 0 1, ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero])
      have h1 := congrArg (fun φ ↦ ((C.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 1)).hom.hom (φ.hom ((η₀.f 0).hom z)))) (C.extend_d_eq ComplexShape.embeddingUpNat (i' := (0 : ℤ)) (j' := (1 : ℤ)) (i := 0) (j := 1) (by simp [ComplexShape.embeddingUpNat_f]) (by simp [ComplexShape.embeddingUpNat_f]))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1; rw [hz0, map_zero] at h1; change 0 = (((C.extendXIso ComplexShape.embeddingUpNat _).inv ≫ (C.extendXIso ComplexShape.embeddingUpNat _).hom).hom) ((C.d 0 1).hom cz) at h1; rw [Iso.inv_hom_id] at h1; simpa using h1.symm
    exact cech_cycle_glues M.obj U hcov cz hcz_d i
  let s_fun (z : {z : P.X 0 // g₀.hom z = 0}) : Γ(M.obj, ⊤) := (hsec_z z.1 z.2).choose; let π_p : (C_p.extend ComplexShape.embeddingUpNat).X 0 ⟶ Q_p.obj (op W_p) := extCp.hom ≫ Pi.π (fun b : Fin 1 → 𝒰.I₀ ↦ Q_p.obj (op (∏ᶜ fun j ↦ g_p ⁻¹ᵁ U (b j)))) a
  let φ := Scheme.Modules.Hom.app e_triv.hom W_p; let toR : Γ(N, W_p) →+ Γ(Y_p, W_p) := AddMonoidHom.mk' (fun s ↦ (ConcreteCategory.hom φ s : Γ(Y_p, W_p))) (fun _ _ ↦ map_add (ConcreteCategory.hom φ) _ _)
  let K : Submodule kp (P_p.X 0) :=
    { carrier := {y | Y_p.presheaf.germ W_p x hxi_Wp (toR (π_p.hom ((η_p.f 0).hom y))) ∈ IsLocalRing.maximalIdeal (Y_p.presheaf.stalk x)}
      zero_mem' := by show Y_p.presheaf.germ W_p x hxi_Wp (toR (π_p.hom ((η_p.f 0).hom 0))) ∈ IsLocalRing.maximalIdeal (Y_p.presheaf.stalk x); erw [map_zero, map_zero, map_zero, map_zero]; exact Ideal.zero_mem _
      add_mem' := fun {a b} ha hb ↦ by have ha' : Y_p.presheaf.germ W_p x hxi_Wp (toR (π_p.hom ((η_p.f 0).hom a))) ∈ IsLocalRing.maximalIdeal (Y_p.presheaf.stalk x) := ha; have hb' : Y_p.presheaf.germ W_p x hxi_Wp (toR (π_p.hom ((η_p.f 0).hom b))) ∈ IsLocalRing.maximalIdeal (Y_p.presheaf.stalk x) := hb; show Y_p.presheaf.germ W_p x hxi_Wp (toR (π_p.hom ((η_p.f 0).hom (a + b)))) ∈ IsLocalRing.maximalIdeal (Y_p.presheaf.stalk x); rw [map_add, map_add]; erw [map_add, map_add]; exact Ideal.add_mem _ ha' hb'
      smul_mem' := fun c {y} hy ↦ by
        have hy' : Y_p.presheaf.germ W_p x hxi_Wp (toR (π_p.hom ((η_p.f 0).hom y))) ∈ IsLocalRing.maximalIdeal (Y_p.presheaf.stalk x) := hy; show Y_p.presheaf.germ W_p x hxi_Wp (toR (π_p.hom ((η_p.f 0).hom (c • y)))) ∈ IsLocalRing.maximalIdeal (Y_p.presheaf.stalk x); rw [map_smul, map_smul]
        let v_y : Γ(N, W_p) := π_p.hom ((η_p.f 0).hom y); let r_c : Γ(Y_p, W_p) := (Y_p.baseRingToStructurePresheaf kp).app (op W_p) c
        rw [show toR (c • π_p.hom ((η_p.f 0).hom y)) = toR (r_c • v_y) from rfl, show toR (r_c • v_y) = r_c * toR v_y from (Scheme.Modules.Hom.app_smul e_triv.hom _ _).trans (@smul_eq_mul Γ(Y_p, W_p) _ r_c (toR v_y)), map_mul]; exact Ideal.mul_mem_left _ _ hy' }
  have hy₁_nmem : y₁ ∉ K := by
    have heval_lhs : π_p.hom ((η_p.f 0).hom y₁) = Q_p.map (homOfLE le_top : W_p ⟶ ⊤).op (t₀ : Q_p.obj (op ⊤)) :=
      (congrArg (Pi.π (fun b : Fin 1 → 𝒰.I₀ ↦ Q_p.obj (op (∏ᶜ fun j ↦ g_p ⁻¹ᵁ U (b j)))) a).hom ((congrArg extCp.hom.hom hy₁_map).trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom extCp.inv_hom_id) c₀))).trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (TauCeti.CategoryTheory.cechAugmentation₀_comp_π (fun i ↦ g_p ⁻¹ᵁ U i) hT_p Q_p a)) t₀)
    have hinv : ((e_triv.hom.val.app (op ⊤)) t₀ : Γ(Y_p, ⊤)) = (1 : Γ(Y_p, ⊤)) := ConcreteCategory.congr_hom (congrArg (fun f : 𝟙_ Y_p.Modules ⟶ 𝟙_ Y_p.Modules ↦ f.val.app (op ⊤)) e_triv.inv_hom_id) (1 : Γ(Y_p, ⊤))
    have hφ_t0 : toR (π_p.hom ((η_p.f 0).hom y₁)) = (1 : Γ(Y_p, W_p)) := (by rw [heval_lhs]; exact (PresheafOfModules.naturality_apply e_triv.hom.val (homOfLE le_top : W_p ⟶ ⊤).op t₀).trans ((congrArg (Y_p.presheaf.map _) hinv).trans (map_one _)))
    intro hmem; have hmem' : Y_p.presheaf.germ W_p x hxi_Wp (toR (π_p.hom ((η_p.f 0).hom y₁))) ∈ IsLocalRing.maximalIdeal (Y_p.presheaf.stalk x) := hmem; rw [hφ_t0, map_one] at hmem'; exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem' isUnit_one)
  obtain ⟨z, hz_nmem⟩ : ∃ z : {z : P.X 0 // g₀.hom z = 0}, eP0.symm ((1 : kp) ⊗ₜ[R] z.1) ∉ K := by by_contra h; push Not at h; exact hy₁_nmem ((Submodule.span_le.mpr (Set.range_subset_iff.mpr h)) hy₁_S)
  have heval_rhs_tmul : π_p.hom ((η_p.f 0).hom (eP0.symm ((1 : kp) ⊗ₜ[R] z.1))) = N.presheaf.map (homOfLE le_top : W_p ⟶ ⊤).op (g_p.pullbackSectionsLE M.obj ⊤ ⊤ g_p.preimage_top.ge (s_fun z)) := by
    rw [show eP0.symm ((1 : kp) ⊗ₜ[R] z.1) = ((1 : kp) ⊗ₜ[R] z.1 : F.obj (P.X 0)) from ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ _ _]
    have hη_f0 : extCp.hom.hom ((η_p.f 0).hom ((1 : kp) ⊗ₜ[R] z.1 : F.obj (P.X 0))) = ((cechComplexBaseChangeIso H_p U M.obj hU).hom.f 0).hom ((1 : kp) ⊗ₜ[R] extC.hom.hom ((η₀.f 0).hom z.1)) := (by
      have hcomp : η_p.f 0 ≫ extCp.hom = F.map (η₀.f 0 ≫ extC.hom) ≫ (cechComplexBaseChangeIso H_p U M.obj hU).hom.f 0 := (by dsimp only [η_p]; simp only [HomologicalComplex.comp_f, Category.assoc]; rw [HomologicalComplex.extendMap_f (i' := (0 : ℤ)) (i := 0) _ _ (ComplexShape.embeddingUpNat_f 0), Category.assoc, Category.assoc, show (C_p.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)).inv ≫ extCp.hom = 𝟙 _ from Iso.inv_hom_id _, Category.comp_id]; erw [HomologicalComplex.mapExtendIso_hom_f F C ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)]; rw [Category.assoc]; erw [Iso.inv_hom_id_assoc]; change F.map (η₀.f 0) ≫ F.map extC.hom ≫ _ = _; rw [← Functor.map_comp_assoc])
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) ((1 : kp) ⊗ₜ[R] z.1 : F.obj (P.X 0))).trans rfl)
    change (Pi.π (fun b : Fin 1 → 𝒰.I₀ ↦ Q_p.obj (op (∏ᶜ fun j ↦ g_p ⁻¹ᵁ U (b j)))) a).hom (extCp.hom.hom ((η_p.f 0).hom ((1 : kp) ⊗ₜ[R] z.1 : F.obj (P.X 0)))) = _; rw [hη_f0]
    have hbc_apply := congrArg (fun f ↦ f.hom (((1 : kp) ⊗ₜ[R] extC.hom.hom ((η₀.f 0).hom z.1)) : ((ModuleCat.extendScalars (algebraMap R kp)).obj (C.X 0)))) (TauCeti.AlgebraicGeometry.cechComplexBaseChangeIso_hom_f_π H_p U M.obj hU 0 a)
    have h1 : (((F.map (Pi.π (fun b : Fin 1 → 𝒰.I₀ ↦ Q.obj (op (∏ᶜ fun j ↦ U (b j)))) a)) ≫ (sectionsPullbackExtend H_p.toCommSq M.obj).app (op W) ≫ Q_p.map iWp.op).hom) ((1 : kp) ⊗ₜ[R] extC.hom.hom ((η₀.f 0).hom z.1)) = (Q_p.map iWp.op).hom (((sectionsPullbackExtend H_p.toCommSq M.obj).app (op W)).hom ((1 : kp) ⊗ₜ[R] (Pi.π (fun b : Fin 1 → 𝒰.I₀ ↦ Q.obj (op (∏ᶜ fun j ↦ U (b j)))) a).hom (extC.hom.hom ((η₀.f 0).hom z.1)))) := (by simp only [ModuleCat.hom_comp]; rfl)
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp]; erw [hbc_apply, h1]; rw [(hsec_z z.1 z.2).choose_spec]; erw [TauCeti.AlgebraicGeometry.extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply H_p.toCommSq M.obj (op W) (Q.map (homOfLE le_top : W ⟶ ⊤).op (s_fun z)), ← g_p.pullbackSections_restrict M.obj ⊤ (homOfLE le_top : W ⟶ ⊤) (s_fun z)]; change (N.presheaf.map iWp.op) (N.presheaf.map _ (g_p.pullbackSections M.obj ⊤ (s_fun z))) = _; rw [Scheme.Hom.pullbackSectionsLE_apply, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]; congr 1
  let s_W : Γ(N, W_p) := N.presheaf.map (homOfLE le_top : W_p ⟶ ⊤).op (g_p.pullbackSectionsLE M.obj ⊤ ⊤ g_p.preimage_top.ge (s_fun z))
  have hx_bo : x ∈ Y_p.basicOpen (toR s_W) := (Scheme.mem_basicOpen Y_p _ x hxi_Wp).mpr <| (by rw [← IsLocalRing.notMem_maximalIdeal]; exact fun hmem ↦ hz_nmem (show Y_p.presheaf.germ W_p x hxi_Wp (toR (π_p.hom ((η_p.f 0).hom (eP0.symm ((1 : kp) ⊗ₜ[R] z.1))))) ∈ IsLocalRing.maximalIdeal _ by rwa [heval_rhs_tmul]))
  have hloc1 : Y_p.basicOpen (toR s_W) = N.nonvanishingLocus s_W := (by change Y_p.basicOpen (φ s_W) = N.nonvanishingLocus s_W; rw [← Scheme.Modules.nonvanishingLocus_unit (φ s_W)]; exact Scheme.Modules.nonvanishingLocus_hom_app e_triv s_W)
  rw [hloc1, Scheme.Modules.nonvanishingLocus_map] at hx_bo; have hx_N' : x ∈ ((Scheme.Modules.pullback g_p).obj M.obj).nonvanishingLocus (g_p.pullbackSections M.obj ⊤ (s_fun z)) := (by have hxN := hx_bo.2; dsimp only [N] at hxN; rwa [← g_p.pullbackSectionsLE_top]); rw [Scheme.Hom.nonvanishingLocus_pullbackSections] at hx_N'; exact ⟨s_fun z, hx_N'⟩

/-- **The Seesaw Theorem**: if `X` is projective and geometrically integral over a field `K`,
`Y` is locally Noetherian and reduced over `K`, and an invertible sheaf `L` on `X ×_K Y`
is trivial on every fiber `X_y`, then `L` is isomorphic to the pullback of an invertible sheaf
on `Y`. -/
theorem seesaw_of_trivial_fibers {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    [GeometricallyIntegral (X ↘ Spec (.of K))] [Y.Over (Spec (.of K))] [IsLocallyNoetherian Y] [AlgebraicGeometry.IsReduced Y]
    (L : InvertibleSheaf (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)))) (hfib : ∀ y : Y, LineBundleClass.pullback ((pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).fiberι y) (LineBundleClass.mk L) = 1) :
    ∃ M : LineBundleClass Y, LineBundleClass.mk L = LineBundleClass.pullback (pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) M := by
  let f := pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K)); let F : InvertibleSheaf Y := ⟨(Scheme.Modules.pushforward f).obj L.obj, isInvertible_pushforward_of_trivial_fibers L hfib⟩
  let ε : (Scheme.Modules.pullback f).obj F.obj ⟶ L.obj := (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app L.obj
  have : Epi ε := Scheme.Modules.Hom.epi_of_forall_exists_surjective_smul ε fun x ↦ by
    let 𝒰 := Y.affineCover; let i := 𝒰.idx (f x); let U := 𝒰.X i; have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion (𝒰.f i); have : AlgebraicGeometry.IsReduced U := isReduced_of_isOpenImmersion (𝒰.f i)
    let R := Γ(U, ⊤); have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U⟩; let eU : U ≅ Spec (.of R) := U.isoSpec; let : Algebra K R := (Spec.preimage (eU.inv ≫ 𝒰.f i ≫ (Y ↘ Spec (.of K)))).hom.toAlgebra
    let X_R := pullback f (𝒰.f i); let g_U := pullback.fst f (𝒰.f i); let f_U := pullback.snd f (𝒰.f i); let : X_R.Over (Spec (.of R)) := ⟨f_U ≫ eU.hom⟩
    obtain ⟨H_XR, _, _⟩ := affinePullback_props (K := K) (X := X) (𝒰.f i) R eU; let M_R := (InvertibleSheaf.pullback g_U).obj L; obtain ⟨u_fx, hu_fx⟩ := 𝒰.covers (f x); obtain ⟨x_R, hx_Rg, _⟩ := Scheme.Pullback.exists_preimage_pullback x u_fx (hu_fx : 𝒰.f i u_fx = f x).symm
    let p : PrimeSpectrum R := (X_R ↘ Spec (.of R)) x_R; let q : ↥(Spec (.of R)) := p; let y₀ : Spec ((Spec (.of R)).residueField q) := Classical.arbitrary _; let y_p := Spec.map (Scheme.Spec.residueFieldIso (.of R) q).inv y₀
    have hy_p : (X_R ↘ Spec (.of R)) x_R = Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)) y_p := (by dsimp only [y_p]; rw [← Scheme.Hom.comp_apply, Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]; exact (Scheme.fromSpecResidueField_apply q y₀).symm)
    obtain ⟨z, hz_fst, _⟩ := Scheme.Pullback.exists_preimage_pullback x_R y_p hy_p; obtain ⟨t_R, ht_R⟩ := exists_global_section_nonvanishing_at_fiber M_R (fiber_trivial_on_affine_pullback L hfib (𝒰.f i) eU) (geometricallyIntegral_affine_fiber H_XR) p z; rw [hz_fst] at ht_R
    let V_Y := (𝒰.f i).opensRange; have hV_eq : g_U.opensRange = f ⁻¹ᵁ V_Y := (by ext w; exact ⟨fun ⟨w', hw'⟩ ↦ hw' ▸ ⟨f_U w', by rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]⟩, fun ⟨v', hv'⟩ ↦ by obtain ⟨w', hw', _⟩ := Scheme.Pullback.exists_preimage_pullback w v' hv'.symm; exact ⟨w', hw'⟩⟩)
    have : IsOpenImmersion g_U := inferInstance; let e_gU : X_R ≅ g_U.opensRange := IsOpenImmersion.isoOfRangeEq g_U g_U.opensRange.ι (by simp); let e_mod : (Scheme.Modules.pullback g_U.opensRange.ι).obj L.obj ≅ (Scheme.Modules.pullback e_gU.inv).obj M_R.obj := (Scheme.Modules.pullbackCongr (IsOpenImmersion.isoOfRangeEq_inv_fac g_U g_U.opensRange.ι (by simp)).symm).app L.obj ≪≫ ((Scheme.Modules.pullbackComp e_gU.inv g_U).app L.obj).symm; let t_top := e_mod.symm.hom.app ⊤ (e_gU.inv.pullbackSectionsLE M_R.obj ⊤ ⊤ e_gU.inv.preimage_top.ge t_R)
    have ht_top_loc : e_gU.hom x_R ∈ ((Scheme.Modules.pullback g_U.opensRange.ι).obj L.obj).nonvanishingLocus t_top := (by dsimp only [t_top]; rw [Scheme.Modules.nonvanishingLocus_hom_app e_mod.symm, Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]; refine ⟨trivial, ?_⟩; change (e_gU.hom ≫ e_gU.inv) x_R ∈ M_R.obj.nonvanishingLocus t_R; rw [e_gU.hom_inv_id]; exact ht_R)
    obtain ⟨t_P, ht_P⟩ := (Scheme.Modules.bijective_pullbackSectionsLE_ι L.obj g_U.opensRange ⊤ (by ext w; simp)).2 t_top
    have ht_P_loc : x ∈ L.obj.nonvanishingLocus t_P := (by have hloc_ι := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE (M := L.obj) g_U.opensRange.ι (U := g_U.opensRange) (V := ⊤) (fun w _ ↦ w.2) t_P; rw [ht_P] at hloc_ι; have h1 : e_gU.hom x_R ∈ g_U.opensRange.ι ⁻¹ᵁ L.obj.nonvanishingLocus t_P := (hloc_ι ▸ ht_top_loc).2; change g_U.opensRange.ι (e_gU.hom x_R) ∈ L.obj.nonvanishingLocus t_P at h1; rwa [← Scheme.Hom.comp_apply, IsOpenImmersion.isoOfRangeEq_hom_fac g_U g_U.opensRange.ι (by simp), hx_Rg] at h1)
    let t_F : Γ(L.obj, f ⁻¹ᵁ V_Y) := L.obj.presheaf.map (eqToHom hV_eq.symm).op t_P; have hfx_V : f x ∈ V_Y := (hu_fx : 𝒰.f i u_fx = f x) ▸ ⟨u_fx, rfl⟩
    let V := f ⁻¹ᵁ V_Y ⊓ L.obj.nonvanishingLocus t_F; let s := ((Scheme.Modules.pullback f).obj F.obj).presheaf.map (homOfLE inf_le_left : V ⟶ f ⁻¹ᵁ V_Y).op (f.pullbackSections F.obj V_Y (t_F : Γ(F.obj, V_Y)))
    refine ⟨V, ⟨hfx_V, by rw [Scheme.Modules.nonvanishingLocus_map (eqToHom hV_eq.symm) t_P]; exact ⟨hfx_V, ht_P_loc⟩⟩, s, fun W i_W ↦ ?_⟩
    have hε_app : ε.app (f ⁻¹ᵁ V_Y) (f.pullbackSections F.obj V_Y (t_F : Γ(F.obj, V_Y))) = t_F := (by have h1 := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply f ε V_Y (t_F : Γ(F.obj, V_Y)); have h2 : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv F.obj L.obj ε = 𝟙 F.obj := (by rw [Adjunction.homEquiv_apply]; exact (Scheme.Modules.pullbackPushforwardAdjunction f).right_triangle_components L.obj); rw [h2] at h1; exact h1.symm)
    have hε_s : ε.app V s = L.obj.presheaf.map (homOfLE inf_le_left : V ⟶ f ⁻¹ᵁ V_Y).op t_F := (PresheafOfModules.naturality_apply ε.val (homOfLE inf_le_left : V ⟶ f ⁻¹ᵁ V_Y).op _).trans (congrArg (L.obj.presheaf.map _) hε_app)
    refine Scheme.Modules.surjective_smul_of_le_nonvanishingLocus ?_; erw [hε_s]; rw [Scheme.Modules.nonvanishingLocus_map, Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl (le_inf i_W.le (i_W.le.trans inf_le_right))
  have : SheafOfModules.isInvertible (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) ((Scheme.Modules.pullback f).obj F.obj) := ((InvertibleSheaf.pullback f).obj F).property
  have : IsIso ε := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible ε; refine ⟨LineBundleClass.mk F, ?_⟩; rw [LineBundleClass.pullback_mk]; exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(asIso ε).symm⟩

/-- **Rigidified Seesaw Theorem**: under the hypotheses of `seesaw_of_trivial_fibers`, if `x₀` is
a `K`-rational point of `X` and the pullback of `L` along the induced section `Y ⟶ X ×_K Y` is
trivial, then `L` itself is trivial on `X ×_K Y`. -/
theorem seesaw_rigidified {K : Type u} [Field K] {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    [GeometricallyIntegral (X ↘ Spec (.of K))] [Y.Over (Spec (.of K))] [IsLocallyNoetherian Y] [AlgebraicGeometry.IsReduced Y]
    (x₀ : Spec (.of K) ⟶ X) (hx₀ : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 _) (L : InvertibleSheaf (pullback (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))))
    (hfib : ∀ y : Y, LineBundleClass.pullback ((pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))).fiberι y) (LineBundleClass.mk L) = 1)
    (hrigid : LineBundleClass.pullback (pullback.lift ((Y ↘ Spec (.of K)) ≫ x₀) (𝟙 Y) (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])) (LineBundleClass.mk L) = 1) :
    LineBundleClass.mk L = 1 := by
  obtain ⟨M, hM⟩ := seesaw_of_trivial_fibers L hfib; let σ := pullback.lift ((Y ↘ Spec (.of K)) ≫ x₀) (𝟙 Y) (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])
  have hM1 : M = 1 := (by rw [← LineBundleClass.pullback_id M, ← pullback.lift_snd ((Y ↘ Spec (.of K)) ≫ x₀) (𝟙 Y) (by rw [Category.assoc, hx₀, Category.comp_id, Category.id_comp])]; change LineBundleClass.pullback (σ ≫ pullback.snd (X ↘ Spec (.of K)) (Y ↘ Spec (.of K))) M = 1; rw [← LineBundleClass.pullback_comp, ← hM]; exact hrigid)
  rw [hM, hM1, LineBundleClass.pullback_one]

end Lib.AlgebraicGeometry.AbelianVariety
