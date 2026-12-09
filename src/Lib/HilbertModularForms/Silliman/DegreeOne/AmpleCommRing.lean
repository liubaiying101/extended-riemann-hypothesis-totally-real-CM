module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import Lib.HilbertModularForms.Silliman.DegreeOne.AmpleCommRingHelpers
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus

/-!
# Projective Embeddings from Ample Line Bundles over Noetherian Rings

Ports Hartshorne II.7.6 / Stacks 01PR (`exists_closedImmersion_proj_of_isAmple`) from
`Lib.AlgebraicGeometry.AbelianVariety.AmpleProjective` to an arbitrary Noetherian commutative
ring `R` (`[CommRing R] [IsNoetherianRing R]`), giving `isProjectiveOver_of_exists_isAmple_commRing`.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.SymmetricAlgebra HomogeneousLocalization Opposite TopologicalSpace

namespace Lib.HilbertModularForms.Silliman.DegreeOne

private lemma exists_closedImmersion_proj_of_sections_cr {R : Type} [CommRing R]
    {X : Scheme.{0}} [X.Over (Spec (CommRingCat.of R))] [IsProper (X ↘ Spec (CommRingCat.of R))]
    {M : InvertibleSheaf X} {N : ℕ} (σ : Fin (N + 1) → Γ(M.obj, ⊤)) {T : Type} (idx : T → Fin (N + 1))
    (hcov : ⨆ j : T, M.obj.nonvanishingLocus (σ (idx j)) = ⊤)
    (haff : ∀ j : T, IsAffineOpen (M.obj.nonvanishingLocus (σ (idx j))))
    (hgen : ∀ j : T,
      let _ : Algebra R Γ(X, M.obj.nonvanishingLocus (σ (idx j))) :=
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          (X ↘ Spec (CommRingCat.of R)).appLE ⊤ (M.obj.nonvanishingLocus (σ (idx j))) le_top).hom.toAlgebra
      ∃ S : Set Γ(X, M.obj.nonvanishingLocus (σ (idx j))),
        (∀ g ∈ S, ∃ l, g • M.obj.presheaf.map (M.obj.nonvanishingLocus (σ (idx j))).leTop.op (σ (idx j)) =
          M.obj.presheaf.map (M.obj.nonvanishingLocus (σ (idx j))).leTop.op (σ l)) ∧
        Algebra.adjoin R S = ⊤) :
    ∃ i : X ⟶ Proj (homogeneousSubmodule R (Fin (N + 1) → R)), IsClosedImmersion i ∧ i.IsOver (Spec (CommRingCat.of R)) ∧
      Nonempty (M.obj ≅ (Scheme.Modules.pullback i).obj (Proj.twistingSheaf (homogeneousSubmodule R (Fin (N + 1) → R)) 1)) := by
  classical
  let 𝒜 := homogeneousSubmodule R (Fin (N + 1) → R)
  let V : Fin (N + 1) → X.Opens := fun k ↦ M.obj.nonvanishingLocus (σ k)
  have hcov_all : ⨆ k, V k = ⊤ := top_unique fun x _ ↦
    let ⟨j, hj⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top x); Opens.mem_iSup.mpr ⟨idx j, hj⟩
  have hVk_le (k : Fin (N + 1)) : V k ≤ M.obj.nonvanishingLocus (M.obj.presheaf.map (V k).leTop.op (σ k)) := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
  choose c hc using fun k l ↦ Scheme.Modules.surjective_smul_of_le_nonvanishingLocus (hVk_le k) (M.obj.presheaf.map (V k).leTop.op (σ l))
  beta_reduce at hc
  have hc_self (k : Fin (N + 1)) : c k k = 1 :=
    Scheme.Modules.injective_smul_of_le_nonvanishingLocus (hVk_le k) ((hc k k).trans (one_smul _ _).symm)
  let rR_top (U : X.Opens) : CommRingCat.of R ⟶ Γ(U.toScheme, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (U.ι ≫ (X ↘ Spec (CommRingCat.of R))).appTop
  let algebraTop (U : X.Opens) : Algebra R Γ(U.toScheme, ⊤) := (rR_top U).hom.toAlgebra
  let φ (k : Fin (N + 1)) : _root_.SymmetricAlgebra R (Fin (N + 1) → R) →ₐ[R] Γ((V k).toScheme, ⊤) :=
    let _ := algebraTop (V k); _root_.SymmetricAlgebra.lift (Fintype.linearCombination R fun l ↦ (V k).topIso.inv (c k l))
  have hφ_coord (k l : Fin (N + 1)) : φ k (symCoord R l) = (V k).topIso.inv (c k l) := by
    let _ := algebraTop (V k); simp [φ, symCoord_def, Fintype.linearCombination_apply, Pi.single_apply]
  have hφ_irr (k : Fin (N + 1)) : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (φ k).toRingHom = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (x := symCoord R k) ?_) ?_
    · rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (symCoord_mem R k) one_ne_zero]
    · change IsUnit (φ k (symCoord R k)); rw [hφ_coord, hc_self, map_one]; exact isUnit_one
  let i_loc (k : Fin (N + 1)) : (V k).toScheme ⟶ Proj 𝒜 := Proj.fromOfGlobalSections 𝒜 (φ k).toRingHom (hφ_irr k)
  let 𝒰 := X.openCoverOfIsOpenCover V hcov_all
  have hglue : ∀ k k', Limits.pullback.fst (𝒰.f k) (𝒰.f k') ≫ i_loc k = Limits.pullback.snd (𝒰.f k) (𝒰.f k') ≫ i_loc k' := by
    intro (k : Fin (N + 1)) (k' : Fin (N + 1))
    change Limits.pullback.fst (V k).ι (V k').ι ≫ i_loc k = Limits.pullback.snd (V k).ι (V k').ι ≫ i_loc k'
    let W := V k ⊓ V k'; let e := (isPullback_opens_inf (V k) (V k')).isoPullback
    rw [← cancel_epi e.hom, ← Category.assoc, ← Category.assoc,
      (isPullback_opens_inf (V k) (V k')).isoPullback_hom_fst, (isPullback_opens_inf (V k) (V k')).isoPullback_hom_snd]
    let pL := X.homOfLE (inf_le_left : W ≤ V k); let pR := X.homOfLE (inf_le_right : W ≤ V k')
    rw [Proj.fromOfGlobalSections_naturality 𝒜 (φ k).toRingHom (hφ_irr k) pL,
      Proj.fromOfGlobalSections_naturality 𝒜 (φ k').toRingHom (hφ_irr k') pR]
    have hmul : X.presheaf.map (homOfLE (inf_le_left : W ≤ V k)).op (c k k') *
        X.presheaf.map (homOfLE (inf_le_right : W ≤ V k')).op (c k' k) = 1 := by
      rw [← res_c_eq_mul_cr σ c hc inf_le_left inf_le_right, hc_self, map_one]
    let u : Γ(W.toScheme, ⊤)ˣ :=
      ⟨W.topIso.inv (X.presheaf.map (homOfLE (inf_le_left : W ≤ V k)).op (c k k')),
       W.topIso.inv (X.presheaf.map (homOfLE (inf_le_right : W ≤ V k')).op (c k' k)),
       by rw [← map_mul, hmul, map_one], by rw [mul_comm, ← map_mul, hmul, map_one]⟩
    let _ := algebraTop W
    let mkφ (b : Fin (N + 1)) (hb : W ≤ V b) : _root_.SymmetricAlgebra R (Fin (N + 1) → R) →ₐ[R] Γ(W.toScheme, ⊤) :=
      { ((X.homOfLE hb).appTop.hom.comp (φ b).toRingHom) with
        commutes' r := by
          change (X.homOfLE hb).appTop (φ b (algebraMap R _ r)) = (rR_top W).hom r
          have hrR : rR_top W = rR_top (V b) ≫ (X.homOfLE hb).appTop := by
            change (Scheme.ΓSpecIso _).inv ≫ (W.ι ≫ _).appTop = ((Scheme.ΓSpecIso _).inv ≫ ((V b).ι ≫ _).appTop) ≫ (X.homOfLE hb).appTop
            rw [Category.assoc, ← Scheme.Hom.comp_appTop, ← Category.assoc, Scheme.homOfLE_ι]
          let _ := algebraTop (V b); rw [(φ b).commutes, hrR]; rfl }
    have hres_eq (b : Fin (N + 1)) (hb : W ≤ V b) (r : Γ(X, V b)) :
        (X.homOfLE hb).appTop ((V b).topIso.inv r) = W.topIso.inv (X.presheaf.map (homOfLE hb).op r) := by
      rw [Scheme.homOfLE_appTop, Scheme.Opens.topIso_inv, Scheme.Opens.topIso_inv]
      exact ((X.presheaf.map_comp_apply _ _ r).symm.trans (congrArg (fun f : W.ι ''ᵁ ⊤ ⟶ V b ↦ X.presheaf.map f.op r) (Subsingleton.elim _ _))).trans
        (X.presheaf.map_comp_apply _ _ r)
    have hscale_ι (m : Fin (N + 1) → R) :
        mkφ k inf_le_left (_root_.SymmetricAlgebra.ι R _ m) = u.val * mkφ k' inf_le_right (_root_.SymmetricAlgebra.ι R _ m) := by
      have hm : m = ∑ l : Fin (N + 1), m l • Pi.single l (1 : R) := by simpa using ((Pi.basisFun R (Fin (N + 1))).sum_repr m).symm
      conv_lhs => rw [hm]
      conv_rhs => rw [hm]
      simp only [map_sum, map_smul]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm u.val]; congr 1
      rw [← symCoord_def]
      change (X.homOfLE inf_le_left).appTop (φ k (symCoord R l)) = u.val * (X.homOfLE inf_le_right).appTop (φ k' (symCoord R l))
      rw [hφ_coord, hφ_coord, hres_eq k inf_le_left, hres_eq k' inf_le_right]
      change _ = W.topIso.inv _ * W.topIso.inv _; rw [← map_mul, ← res_c_eq_mul_cr σ c hc inf_le_left inf_le_right]
    exact TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling 𝒜
      (pR.appTop.hom.comp (φ k').toRingHom) (pL.appTop.hom.comp (φ k).toRingHom) u
      (fun d a ha ↦ AlgHom.apply_eq_pow_mul_of_forall_ι_eq (mkφ k' inf_le_right) (mkφ k inf_le_left) u.val hscale_ι ha)
      (by rw [← Ideal.map_map, hφ_irr k', Ideal.map_top])
  let i : X ⟶ Proj 𝒜 := 𝒰.glueMorphisms i_loc hglue
  have hi_loc (k : Fin (N + 1)) : (V k).ι ≫ i = i_loc k := 𝒰.ι_glueMorphisms i_loc hglue k
  have hi_over : i.IsOver (Spec (CommRingCat.of R)) := ⟨by
    refine 𝒰.hom_ext _ _ fun (k : Fin (N + 1)) ↦ ?_
    change (V k).ι ≫ i ≫ projToSpec R _ = (V k).ι ≫ (X ↘ Spec (CommRingCat.of R))
    rw [← Category.assoc, hi_loc k, projToSpec_def, ← Category.assoc, Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap R (𝒜 0)) ≫ CommRingCat.ofHom ((φ k).toRingHom.comp (algebraMap (𝒜 0) _)) = rR_top (V k) :=
      CommRingCat.hom_ext <| by
        ext r; let _ := algebraTop (V k); change (φ k) (algebraMap R _ r) = (rR_top (V k)).hom r; exact (φ k).commutes r
    rw [hcomp, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]⟩
  have hpre (k : Fin (N + 1)) : i ⁻¹ᵁ Proj.basicOpen 𝒜 (symCoord R k) = V k := by
    ext x; obtain ⟨k', hk'⟩ := Opens.mem_iSup.mp (hcov_all.symm ▸ Opens.mem_top x)
    have h1 : x ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (symCoord R k) ↔ x ∈ (V k').ι ''ᵁ (i_loc k' ⁻¹ᵁ Proj.basicOpen 𝒜 (symCoord R k)) := by
      rw [← hi_loc k', Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact ⟨fun hx ↦ ⟨hk', hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
    simp only [SetLike.mem_coe] at h1 ⊢
    rw [h1, Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 (φ k').toRingHom (hφ_irr k') one_pos (symCoord_mem R k)]
    change x ∈ (V k').ι ''ᵁ (V k').toScheme.basicOpen ((φ k') (symCoord R k)) ↔ _
    rw [hφ_coord, Scheme.Opens.ι_image_basicOpen_topIso_inv,
      Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (V k').leTop (σ k) (hVk_le k') (hc k' k)]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hk', hx⟩⟩
  have hu (k : Fin (N + 1)) : IsUnit (φ k (symCoord R k)) := by rw [hφ_coord, hc_self, map_one]; exact isUnit_one
  have hu_one (k : Fin (N + 1)) : (hu k).unit = 1 := Units.ext <| by change φ k (symCoord R k) = 1; rw [hφ_coord, hc_self, map_one]
  have hchart (k : Fin (N + 1)) : i.resLE (Proj.basicOpen 𝒜 (symCoord R k)) (V k) (hpre k).ge ≫
      (Proj.basicOpenIsoSpec 𝒜 (symCoord R k) (symCoord_mem R k) one_pos).hom =
      (V k).toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (φ k).toRingHom (hu k))) := by
    rw [← cancel_mono (Proj.basicOpenIsoSpec 𝒜 (symCoord R k) (symCoord_mem R k) one_pos).inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, ← cancel_mono (Proj.basicOpen 𝒜 (symCoord R k)).ι, Category.assoc, Category.assoc,
      Scheme.Hom.resLE_comp_ι, hi_loc k, Proj.basicOpenIsoSpec_inv_ι]
    exact Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift (φ k).toRingHom (hφ_irr k) one_pos (symCoord_mem R k) (hu k)
  have happLE (k l : Fin (N + 1)) :
      i.appLE (Proj.basicOpen 𝒜 (symCoord R k)) (V k) (hpre k).ge
        (Proj.awayToSection 𝒜 (symCoord R k) (Away.mk 𝒜 (symCoord_mem R k) 1 (symCoord R l) (symCoord_mem R l))) = c k l := by
    have happ := congrArg Scheme.Hom.appTop (hchart k)
    simp only [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec_app_top, Scheme.Hom.resLE_app_top, Category.assoc] at happ
    have hrhs : (Spec.map (CommRingCat.ofHom (Away.lift 𝒜 (φ k).toRingHom (hu k)))).appTop ≫ (V k).toScheme.toSpecΓ.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 (symCoord R k)))).hom ≫ CommRingCat.ofHom (Away.lift 𝒜 (φ k).toRingHom (hu k)) := by simp
    have happ' := congrArg (fun f ↦ (Scheme.ΓSpecIso _).inv ≫ f) (happ.trans hrhs)
    simp only [Iso.inv_hom_id_assoc] at happ'
    have hval := congrArg (fun f ↦ f (Away.mk 𝒜 (symCoord_mem R k) 1 (symCoord R l) (symCoord_mem R l))) happ'
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hval
    rw [Away.lift_mk, pow_one, hu_one, inv_one, Units.val_one, mul_one] at hval
    exact (ConcreteCategory.bijective_of_isIso (V k).topIso.inv).injective (hval.trans (hφ_coord k l))
  have hres_closed (j : T) : IsClosedImmersion (i.resLE (Proj.basicOpen 𝒜 (symCoord R (idx j))) (V (idx j)) (hpre (idx j)).ge) := by
    let k := idx j
    rw [← MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _
      (Proj.basicOpenIsoSpec 𝒜 (symCoord R k) (symCoord_mem R k) one_pos).hom, hchart k]
    have : IsAffine (V k).toScheme := haff j
    rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)]
    refine IsClosedImmersion.spec_of_surjective _ fun y ↦ ?_
    let rR_V : CommRingCat.of R ⟶ Γ(X, V k) :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (X ↘ Spec (CommRingCat.of R)).appLE ⊤ (V k) le_top
    let _ : Algebra R Γ(X, V k) := rR_V.hom.toAlgebra; obtain ⟨S, hS_mem, hS_adj⟩ := hgen j; let _ := algebraTop (V k)
    let ψ := Away.lift 𝒜 (φ k).toRingHom (hu k)
    have hsurj : ∀ z : Γ(X, V k), ∃ x : Away 𝒜 (symCoord R k), ψ x = (V k).topIso.inv z := fun z ↦ by
      refine Algebra.adjoin_induction (fun g hgS ↦ ?_) (fun r ↦ ?_)
        (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ + x₂, by rw [map_add, map_add, hx₁, hx₂]⟩)
        (fun _ _ _ _ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ ⟨x₁ * x₂, by rw [map_mul, map_mul, hx₁, hx₂]⟩)
        (hS_adj.symm ▸ Algebra.mem_top : z ∈ Algebra.adjoin R S)
      · obtain ⟨l, hl⟩ := hS_mem g hgS
        have hgc : g = c k l := Scheme.Modules.injective_smul_of_le_nonvanishingLocus (hVk_le k) (hl.trans (hc k l).symm)
        refine ⟨Away.mk 𝒜 (symCoord_mem R k) 1 (symCoord R l) (symCoord_mem R l), ?_⟩
        rw [Away.lift_mk, pow_one, hu_one, inv_one, Units.val_one, mul_one]; exact (hφ_coord k l).trans (by rw [hgc])
      · refine ⟨Away.mk 𝒜 (symCoord_mem R k) 0 (algebraMap R _ r) ((zero_smul ℕ 1).symm ▸ SetLike.algebraMap_mem_graded 𝒜 r), ?_⟩
        rw [Away.lift_mk, pow_zero, inv_one, Units.val_one, mul_one]
        change (φ k) (algebraMap R _ r) = (V k).topIso.inv (rR_V r); rw [(φ k).commutes]
        exact (congrArg (fun f ↦ f ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r))
          (appLE_comp_topIso_inv_cr (X ↘ Spec (CommRingCat.of R)) (V k) le_top)).symm
    obtain ⟨x, hx⟩ := hsurj ((V k).topIso.hom y)
    exact ⟨x, hx.trans (congrArg (fun f : Γ((V k).toScheme, ⊤) ⟶ Γ((V k).toScheme, ⊤) ↦ f y) (V k).topIso.hom_inv_id)⟩
  have h_preimm : IsPreimmersion i := by
    have : MorphismProperty.RespectsRight @IsPreimmersion @IsOpenImmersion := ⟨fun _ _ _ _ ↦ inferInstance⟩
    refine IsZariskiLocalAtTarget.of_range_subset_iSup (fun j : T ↦ Proj.basicOpen 𝒜 (symCoord R (idx j)))
      (by rintro _ ⟨x, rfl⟩; obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcov.symm ▸ Opens.mem_top x)
          exact Opens.mem_iSup.mpr ⟨j, (hpre (idx j)).ge hj⟩) fun j ↦ ?_
    have hci : IsClosedImmersion (i ∣_ Proj.basicOpen 𝒜 (symCoord R (idx j))) := by
      rw [← Scheme.Hom.resLE_eq_morphismRestrict i]
      exact (Scheme.Hom.resLE_congr i le_rfl rfl (hpre (idx j)) @IsClosedImmersion).mpr (hres_closed j)
    infer_instance
  have h_proper_comp : IsProper (i ≫ Proj 𝒜 ↘ Spec (CommRingCat.of R)) := by rw [hi_over.comp_over]; infer_instance
  have h_proper : IsProper i := IsProper.of_comp i (Proj 𝒜 ↘ Spec (CommRingCat.of R))
  have h_closed : IsClosedImmersion i := .of_isPreimmersion i (Scheme.Hom.isClosedMap i).isClosed_range
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) (Proj.twistingSheaf 𝒜 1) :=
    TauCeti.SymmetricAlgebra.isInvertible_twistingSheaf R _ 1
  let N_mod : X.Modules := (Scheme.Modules.pullback i).obj (Proj.twistingSheaf 𝒜 1)
  let s_tw (k : Fin (N + 1)) : Γ(N_mod, ⊤) :=
    i.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤ (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨symCoord R k, symCoord_mem R k⟩)
  have hV_N (k : Fin (N + 1)) : N_mod.nonvanishingLocus (s_tw k) = V k := by
    have h0 := Scheme.Hom.nonvanishingLocus_pullbackSections i (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨symCoord R k, symCoord_mem R k⟩)
    have hloc := Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (_root_.SymmetricAlgebra.ι R _)
      (ι_mem_homogeneousSubmodule R _) (iSup_basicOpen_ι_eq_top R _ id (by simp)) 1 ⟨symCoord R k, symCoord_mem R k⟩
    rw [show ((Proj.twistingSheaf 𝒜 ↑(1 : ℕ)).nonvanishingLocus _) = Proj.basicOpen 𝒜 (symCoord R k) from hloc.trans rfl, hpre k] at h0
    exact h0
  have htw_rel (k l : Fin (N + 1)) :
      N_mod.presheaf.map (V k).leTop.op (s_tw l) = c k l • N_mod.presheaf.map (V k).leTop.op (s_tw k) := by
    let D_k := Proj.basicOpen 𝒜 (symCoord R k)
    have hmap (a : Fin (N + 1)) : N_mod.presheaf.map (V k).leTop.op (s_tw a) =
        i.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) D_k (V k) (hpre k).ge
          ((Proj.twistingSheaf 𝒜 1).presheaf.map D_k.leTop.op (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨symCoord R a, symCoord_mem R a⟩)) := by
      have h1 : N_mod.presheaf.map (V k).leTop.op (s_tw a) =
          i.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ (V k) (le_top.trans (Scheme.Hom.preimage_top i).ge)
            (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨symCoord R a, symCoord_mem R a⟩) := by
        rw [Scheme.Hom.pullbackSectionsLE_apply]; rfl
      exact h1.trans (i.pullbackSectionsLE_map (Proj.twistingSheaf 𝒜 1) ⊤ (V k)
        (le_top.trans (Scheme.Hom.preimage_top i).ge) (homOfLE le_top : D_k ⟶ ⊤) (hpre k).ge
        (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨symCoord R a, symCoord_mem R a⟩)).symm
    rw [hmap l, hmap k, Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf,
      Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := 𝒜) 1 ⟨symCoord R l, symCoord_mem R l⟩ (symCoord_mem R k),
      Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one (𝒜 := 𝒜) (symCoord R k) (symCoord_mem R k) D_k le_rfl,
      map_smulₛₗ, happLE k l]; rfl
  exact ⟨i, h_closed, hi_over, iso_of_local_bases_cr M.obj N_mod V hcov_all σ s_tw (fun _ ↦ rfl) hV_N c hc htw_rel⟩

/-- **Hartshorne II.7.6 / Stacks 01PR over Noetherian rings**: An ample invertible sheaf on a
proper scheme over a Noetherian ring `R` has a positive tensor power inducing a closed immersion into
projective space over `R`. -/
theorem exists_closedImmersion_proj_of_isAmple_commRing {R : Type} [CommRing R] [IsNoetherianRing R]
    (X : Scheme.{0}) [X.Over (Spec (CommRingCat.of R))] [IsProper (X ↘ Spec (CommRingCat.of R))]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (hL : (TauCeti.AlgebraicGeometry.LineBundleClass.mk L).IsAmple) :
    ∃ (n : ℕ) (_ : 0 < n) (N : ℕ)
      (i : X ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (N + 1) → R))),
      IsClosedImmersion i ∧ i.IsOver (Spec (CommRingCat.of R)) ∧
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback i
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (N + 1) → R)) 1, inferInstance⟩) =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n := by
  classical
  have : CompactSpace X := hL.compactSpace; have : QuasiSeparatedSpace X := hL.quasiSeparatedSpace
  obtain ⟨m, hm, s_all⟩ := L.exists_common_power_nonvanishing_cover hL; choose t ht haff using s_all
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ ((TauCeti.tensorPow L.obj m).nonvanishingLocus (t x) : Set X))
    (fun x ↦ ((TauCeti.tensorPow L.obj m).nonvanishingLocus (t x)).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, ht x⟩)
  let U (j : T) : X.Opens := (TauCeti.tensorPow L.obj m).nonvanishingLocus (t j)
  have hU_cov : ⨆ j : T, U j = ⊤ := top_unique fun x _ ↦
    let ⟨y, hyT, hxy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x)); Opens.mem_iSup.mpr ⟨⟨y, hyT⟩, hxy⟩
  let algU (j : T) : Algebra R Γ(X, U j) :=
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (X ↘ Spec (CommRingCat.of R)).appLE ⊤ (U j) le_top).hom.toAlgebra
  have hft (j : T) : @Algebra.FiniteType R Γ(X, U j) _ _ (algU j) :=
    let _ := algU j; RingHom.finiteType_algebraMap.mp ((X ↘ Spec (CommRingCat.of R)).finiteType_ΓSpecIso_inv_comp_appLE (haff j))
  choose G hG using fun j : T ↦ let _ := algU j; (hft j).out
  let P := Σ j : T, G j; have : (𝟙_ X.Modules).IsQuasicoherent := TauCeti.AlgebraicGeometry.SheafOfModules.isQuasicoherent_of_isInvertible
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp <| Filter.eventually_all.mpr fun p : P ↦
    Scheme.Modules.eventually_exists_map_eq_tmulRight_tensorPowSection (𝟙_ X.Modules) (U := ⊤)
      (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) (t p.1) (show Γ(𝟙_ X.Modules, U p.1) from p.2.1)
  let d : ℕ := max D 1; have hd : 0 < d := by omega
  choose t' ht' using hD d (le_max_left D 1)
  obtain ⟨M, hM_class, hM_eq⟩ : ∃ M : InvertibleSheaf X, LineBundleClass.mk M = LineBundleClass.mk L ^ (m * d) ∧
      TauCeti.tensorPow (TauCeti.tensorPow L.obj m) d = M.obj := ⟨TauCeti.tensorPow (TauCeti.tensorPow L m) d,
    by simp only [LineBundleClass.mk_tensorPow, ← pow_mul], by rw [← InvertibleSheaf.tensorPow_obj L m, ← InvertibleSheaf.tensorPow_obj (TauCeti.tensorPow L m) d]⟩
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M.obj := M.property; have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (TauCeti.tensorPow (TauCeti.tensorPow L.obj m) d) := hM_eq ▸ M.property
  let e_pow : TauCeti.tensorPow (TauCeti.tensorPow L.obj m) d ≅ M.obj := eqToIso hM_eq; let e_unit := λ_ _ ≪≫ e_pow
  let s_pow (j : T) : Γ(M.obj, ⊤) := e_pow.hom.app ⊤ (Scheme.Modules.tensorPowSection (t j) d); let g_ext (p : P) : Γ(M.obj, ⊤) := e_unit.hom.app ⊤ (t' p)
  have hg_ext_res (p : P) : M.obj.presheaf.map (U p.1).leTop.op (g_ext p) = p.2.1 • M.obj.presheaf.map (U p.1).leTop.op (s_pow p.1) := by
    have hnat1 := e_unit.hom.mapPresheaf.naturality_apply (U p.1).leTop.op (t' p)
    have hnat2 := e_pow.hom.mapPresheaf.naturality_apply (U p.1).leTop.op (Scheme.Modules.tensorPowSection (t p.1) d)
    have htp : ((𝟙_ X.Modules ⊗ _).presheaf.map (U p.1).leTop.op) (t' p) = _ := ht' p
    simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat1 hnat2; dsimp only [g_ext, s_pow]; rw [← hnat1, htp, ← hnat2]
    dsimp only [e_unit, Iso.trans_hom, Scheme.Modules.Hom.comp_app]
    rw [ConcreteCategory.comp_apply, Scheme.Modules.leftUnitor_hom_app_tmulRight, Scheme.Modules.Hom.app_smul, Scheme.Modules.map_tensorPowSection]; rfl
  let ι := Option (T ⊕ P); let N := Fintype.card ι - 1
  let eqv : Fin (N + 1) ≃ ι := (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.mpr ⟨none⟩)).symm).symm
  let σ : Fin (N + 1) → Γ(M.obj, ⊤) := fun k ↦ match eqv k with | none => 0 | some (Sum.inl j) => s_pow j | some (Sum.inr p) => g_ext p
  let idx (j : T) : Fin (N + 1) := eqv.symm (some (Sum.inl j))
  have hidx_locus (j : T) : M.obj.nonvanishingLocus (σ (idx j)) = U j := by
    rw [show σ (idx j) = e_pow.hom.app ⊤ (Scheme.Modules.tensorPowSection (t j) d) by simp only [σ, idx, Equiv.apply_symm_apply, s_pow],
      Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tensorPowSection _ hd]
  have hgen_U (j : T) :
      let _ : Algebra R Γ(X, U j) := ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (X ↘ Spec (CommRingCat.of R)).appLE ⊤ (U j) le_top).hom.toAlgebra
      ∃ S : Set Γ(X, U j), (∀ g ∈ S, ∃ l, g • M.obj.presheaf.map (U j).leTop.op (σ (idx j)) = M.obj.presheaf.map (U j).leTop.op (σ l)) ∧ Algebra.adjoin R S = ⊤ := by
    refine ⟨(G j : Set Γ(X, U j)), fun g hg ↦ ⟨eqv.symm (some (Sum.inr ⟨j, ⟨g, hg⟩⟩)), ?_⟩, hG j⟩
    simp only [σ, idx, Equiv.apply_symm_apply]; exact (hg_ext_res ⟨j, ⟨g, hg⟩⟩).symm
  obtain ⟨i, hi_closed, hi_over, ⟨e⟩⟩ := exists_closedImmersion_proj_of_sections_cr (R := R) (M := M) σ idx
    (by simp only [hidx_locus, hU_cov]) (fun j ↦ (hidx_locus j).symm ▸ haff j) fun j ↦ (hidx_locus j).symm ▸ hgen_U j
  refine ⟨m * d, Nat.mul_pos hm hd, N, i, hi_closed, hi_over, ?_⟩; rw [LineBundleClass.pullback_mk, ← hM_class, LineBundleClass.mk_eq_mk_iff]; exact ⟨e.symm⟩

/-- A proper scheme over a Noetherian commutative ring `R` with an ample line bundle is projective over `R`. -/
theorem isProjectiveOver_of_exists_isAmple_commRing {R : Type} [CommRing R] [IsNoetherianRing R]
    (X : Scheme.{0}) [X.Over (Spec (CommRingCat.of R))] [IsProper (X ↘ Spec (CommRingCat.of R))]
    (hL : ∃ a : TauCeti.AlgebraicGeometry.LineBundleClass X, a.IsAmple) : X.IsProjectiveOver R := by
  obtain ⟨a, ha⟩ := hL; obtain ⟨L, rfl⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective a
  obtain ⟨_, _, N, i, hi, hiOver, -⟩ := exists_closedImmersion_proj_of_isAmple_commRing (R := R) X L ha
  exact ⟨⟨Fin (N + 1) → R, inferInstance, inferInstance, inferInstance, i, hi, hiOver⟩⟩

end Lib.HilbertModularForms.Silliman.DegreeOne
