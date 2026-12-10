module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux2
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Dual Number Deformation Picard Kernel Helpers (3/6)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite DualNumber TrivSqZeroExt
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section CechFrames

lemma exists_unitIso_over_preimage (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (L : InvertibleSheaf (dualNumberDeformationScheme K X))
    (hL : LineBundleClass.pullback (dualNumberIncl K X) (LineBundleClass.mk L) = 1)
    (U : X.affineOpens) :
    Nonempty (SheafOfModules.unit (dualNumberDeformationProj K X ⁻¹ᵁ U.1).toScheme.ringCatSheaf ≅
      L.obj.restrict (dualNumberDeformationProj K X ⁻¹ᵁ U.1).ι) := by
  let π := dualNumberDeformationProj K X; let ι := dualNumberIncl K X; let W := π ⁻¹ᵁ U.1
  have hU_aff : IsAffine U.1.toScheme := U.2
  have hW_aff : IsAffine W.toScheme := U.2.preimage π
  have hU_le : U.1 ≤ ι ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, dualNumberIncl_comp_proj]; rfl
  let ιU : U.1.toScheme ⟶ W.toScheme := ι.resLE W U.1 hU_le
  let LW : InvertibleSheaf W.toScheme := (InvertibleSheaf.pullback W.ι).obj L
  have hLW : LineBundleClass.pullback ιU (LineBundleClass.mk LW) = 1 := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp]
    have hfac : ιU ≫ W.ι = U.1.ι ≫ ι := Scheme.Hom.resLE_comp_ι ι hU_le
    rw [hfac, ← LineBundleClass.pullback_comp, hL, LineBundleClass.pullback_one]
  have hPic : CommRing.Pic.mapRingHom ιU.appTop.hom
      (LineBundleClass.equivPicOfIsAffine W.toScheme (LineBundleClass.mk LW)) = 1 := by
    rw [← LineBundleClass.equivPicOfIsAffine_pullback, hLW, map_one]
  let ψW : (Γ(X, U.1))[ε] ≃+* Γ(W.toScheme, ⊤) :=
    (RingEquiv.ofBijective _ (bijective_dualNumberToSections K X U.2)).trans
      (RingEquiv.ofBijective W.topIso.inv.hom (ConcreteCategory.bijective_of_isIso W.topIso.inv))
  let ψU : Γ(X, U.1) ≃+* Γ(U.1.toScheme, ⊤) :=
    RingEquiv.ofBijective U.1.topIso.inv.hom (ConcreteCategory.bijective_of_isIso U.1.topIso.inv)
  have hcomm : ιU.appTop.hom.comp ψW.toRingHom =
      ψU.toRingHom.comp (TrivSqZeroExt.fstHom Γ(X, U.1) Γ(X, U.1) Γ(X, U.1)).toRingHom := by
    refine RingHom.ext fun x ↦ ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ψW, ψU,
      RingEquiv.trans_apply, RingEquiv.coe_ofBijective, Scheme.Hom.appTop]
    rw [Scheme.Hom.resLE_app_top]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Iso.inv_hom_id_apply]
    exact congrArg U.1.topIso.inv.hom
      (RingHom.congr_fun (appLE_incl_comp_dualNumberToSections K X U.1 hU_le) x)
  let P₀ : CommRing.Pic (Γ(X, U.1))[ε] :=
    CommRing.Pic.mapRingHom ψW.symm.toRingHom
      (LineBundleClass.equivPicOfIsAffine W.toScheme (LineBundleClass.mk LW))
  have hP₀ : CommRing.Pic.mapRingHom
      (TrivSqZeroExt.fstHom Γ(X, U.1) Γ(X, U.1) Γ(X, U.1)).toRingHom P₀ = 1 := by
    have hcomp : (TrivSqZeroExt.fstHom Γ(X, U.1) Γ(X, U.1) Γ(X, U.1)).toRingHom =
        ψU.symm.toRingHom.comp (ιU.appTop.hom.comp ψW.toRingHom) :=
      RingHom.ext fun x ↦ by
        simpa [RingHom.comp_apply] using (congrArg ψU.symm (RingHom.congr_fun hcomm x)).symm
    have hww : ψW.toRingHom.comp ψW.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun z ↦ ψW.apply_symm_apply z
    rw [hcomp, CommRing.Pic.mapRingHom_mapRingHom, RingHom.comp_assoc, RingHom.comp_assoc,
      hww, RingHom.comp_id, ← CommRing.Pic.mapRingHom_mapRingHom, hPic, map_one]
  have hfree : Module.Free (Γ(X, U.1))[ε] P₀ := by
    refine module_free_dualNumber_of_pic_fst_eq_one Γ(X, U.1) P₀ ?_
    rwa [show CommRing.Pic.mk (Γ(X, U.1))[ε] P₀ = P₀ from
      CommRing.Pic.mk_eq_iff.mpr ⟨LinearEquiv.refl _ P₀⟩]
  have hP₀_one : P₀ = 1 := by
    rw [← show CommRing.Pic.mk (Γ(X, U.1))[ε] P₀ = P₀ from
      CommRing.Pic.mk_eq_iff.mpr ⟨LinearEquiv.refl _ P₀⟩,
      CommRing.Pic.mk_eq_one_iff_free]
    exact hfree
  have hLW_one : LineBundleClass.mk LW = 1 := by
    apply (LineBundleClass.equivPicOfIsAffine W.toScheme).injective
    rw [map_one]
    have h1 := congrArg (CommRing.Pic.mapRingHom ψW.toRingHom) hP₀_one
    rw [map_one, CommRing.Pic.mapRingHom_mapRingHom] at h1
    have hww : ψW.toRingHom.comp ψW.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun z ↦ ψW.apply_symm_apply z
    rwa [hww, CommRing.Pic.mapRingHom_id_apply] at h1
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp hLW_one
  exact ⟨e.symm ≪≫ (Scheme.Modules.restrictFunctorIsoPullback W.ι).symm.app L.obj⟩

abbrev coverU (X : Scheme.{u}) : X.affineOpens → X.Opens := fun i ↦ i.1

lemma hcoverU (X : Scheme.{u}) : ⨆ i, coverU X i = ⊤ :=
  top_unique fun x _ ↦ by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩

lemma hU_cech (X : Scheme.{u}) [X.IsSeparated] (s : Finset X.affineOpens)
    (hs : s.Nonempty) : IsAffineOpen (s.inf (coverU X)) :=
  IsAffineOpen.finset_inf s hs fun i _ ↦ i.2

abbrev cechOpen (X : Scheme.{u}) {n : ℕ} (a : Fin (n + 1) → X.affineOpens) : X.Opens :=
  ∏ᶜ fun j ↦ coverU X (a j)

lemma isAffineOpen_cechOpen (X : Scheme.{u}) [X.IsSeparated] {n : ℕ}
    (a : Fin (n + 1) → X.affineOpens) : IsAffineOpen (cechOpen X a) := by
  classical
  dsimp only [cechOpen]
  rw [CompleteLattice.finite_product_eq_finset_image_inf (fun i ↦ coverU X i) a]
  refine IsAffineOpen.finset_inf _ ⟨a 0, Finset.mem_image_of_mem a (Finset.mem_univ 0)⟩ ?_
  intro _ hmem
  rcases Finset.mem_image.mp hmem with ⟨j, _, rfl⟩
  exact (a j).2

abbrev preU (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (U : X.Opens) : (dualNumberDeformationScheme K X).Opens :=
  dualNumberDeformationProj K X ⁻¹ᵁ U

abbrev preMap (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    {U V : X.Opens} (i : U ⟶ V) : preU K X U ⟶ preU K X V :=
  homOfLE (Scheme.Hom.preimage_mono (f := dualNumberDeformationProj K X) i.le)

lemma le_preimage_preU (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    (U : X.Opens) : U ≤ dualNumberIncl K X ⁻¹ᵁ preU K X U := by
  rw [← Scheme.Hom.comp_preimage, dualNumberIncl_comp_proj]; rfl

abbrev unitOne (Z : Scheme.{u}) (U : Z.Opens) : Γ(𝟙_ Z.Modules, U) :=
  (1 : Γ(Z, U))

structure NormalizedFrame (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (L : InvertibleSheaf (dualNumberDeformationScheme K X))
    (α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj) where
  triv : ∀ i : X.affineOpens,
    SheafOfModules.unit (preU K X i.1).toScheme.ringCatSheaf ≅
      L.obj.restrict (preU K X i.1).ι
  hnorm : ∀ i : X.affineOpens,
    (dualNumberIncl K X).pullbackSectionsLE L.obj (preU K X i.1) i.1
        (le_preimage_preU K X i.1) (frameSection L.obj (triv i)) =
      α.hom.app i.1 (unitOne X i.1)

lemma existsUnique_unit_smul_frameSection {Z : Scheme.{u}} (M : Z.Modules)
    {V W : Z.Opens} (u : SheafOfModules.unit V.toScheme.ringCatSheaf ≅ M.restrict V.ι)
    (i : W ⟶ V) (s : Γ(M, W)) (hs : Function.Bijective fun r : Γ(Z, W) ↦ r • s) :
    ∃! r : Γ(Z, W)ˣ, (r : Γ(Z, W)) • M.presheaf.map i.op (frameSection M u) = s := by
  have hbij := bijective_smul_frameSection M u i
  obtain ⟨c, hc⟩ := hbij.2 s
  obtain ⟨d, hd⟩ := hs.2 (M.presheaf.map i.op (frameSection M u))
  dsimp only at hc hd
  have hdc : d * c = 1 := hbij.1 (by
    dsimp only
    rw [mul_smul, hc, hd, one_smul])
  refine ⟨⟨c, d, mul_comm c d ▸ hdc, hdc⟩, hc, fun r hr ↦ Units.ext ?_⟩
  exact hbij.1 (hr.trans hc.symm)

lemma pullbackSectionsLE_normalized_restrict {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf (dualNumberDeformationScheme K X)}
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    (F : NormalizedFrame K X L α) {W : X.Opens} {a : X.affineOpens} (ia : W ⟶ a.1) :
    (dualNumberIncl K X).pullbackSectionsLE L.obj (preU K X W) W (le_preimage_preU K X W)
        (L.obj.presheaf.map (preMap K X ia).op (frameSection L.obj (F.triv a))) =
      α.hom.app W (unitOne X W) := by
  let ι := dualNumberIncl K X
  let M := (Scheme.Modules.pullback ι).obj L.obj
  rw [Scheme.Hom.pullbackSectionsLE_map ι L.obj (i := preMap K X ia) (hV' := le_preimage_preU K X W),
    ← Scheme.Hom.pullbackSectionsLE_map ι L.obj (i := 𝟙 (preU K X a.1))
      (hV' := (le_preimage_preU K X W).trans
        (Scheme.Hom.preimage_mono (f := dualNumberIncl K X) (preMap K X ia).le)),
    op_id, L.obj.presheaf.map_id, ConcreteCategory.id_apply]
  erw [← Scheme.Hom.presheaf_map_pullbackSectionsLE ι L.obj (preU K X a.1) a.1
    (le_preimage_preU K X a.1) ia (frameSection L.obj (F.triv a))]
  rw [F.hnorm a]
  have hnat := (α.hom.mapPresheaf.naturality_apply ia.op (unitOne X a.1)).symm
  change M.presheaf.map ia.op (α.hom.app a.1 (unitOne X a.1)) =
    α.hom.app W (X.presheaf.map ia.op (1 : Γ(X, a.1))) at hnat
  rwa [map_one] at hnat
  exact (le_preimage_preU K X W).trans (Scheme.Hom.preimage_mono (f := ι) (preMap K X ia).le)

lemma bijective_smul_iso_one {Z : Scheme.{u}} {M : Z.Modules}
    (α : (𝟙_ Z.Modules) ≅ M) (W : Z.Opens) :
    Function.Bijective fun r : Γ(Z, W) ↦ r • α.hom.app W (unitOne Z W) := by
  have hfun : (fun r : Γ(Z, W) ↦ r • α.hom.app W (unitOne Z W)) = α.hom.app W := funext fun r ↦ by
    have hs := α.hom.app_smul (U := W) r (unitOne Z W)
    erw [smul_eq_mul, mul_one] at hs
    exact hs.symm
  rw [hfun]
  exact ConcreteCategory.bijective_of_isIso ((Scheme.Modules.sectionsFunctor W).map α.hom)

lemma exists_normalizedFrame (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (L : InvertibleSheaf (dualNumberDeformationScheme K X))
    (hL : LineBundleClass.pullback (dualNumberIncl K X) (LineBundleClass.mk L) = 1)
    (α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj) :
    Nonempty (NormalizedFrame K X L α) := by
  let ι := dualNumberIncl K X
  let M := (Scheme.Modules.pullback ι).obj L.obj
  have hu : ∀ i : X.affineOpens,
      ∃ (u : SheafOfModules.unit (preU K X i.1).toScheme.ringCatSheaf ≅
        L.obj.restrict (preU K X i.1).ι),
      ι.pullbackSectionsLE L.obj (preU K X i.1) i.1 (le_preimage_preU K X i.1)
        (frameSection L.obj u) = α.hom.app i.1 (unitOne X i.1) := by
    intro i
    obtain ⟨u⟩ := exists_unitIso_over_preimage K X L hL i
    let uX := pullbackUnitIso ι L.obj (le_preimage_preU K X i.1) u
    obtain ⟨r, hr, -⟩ := existsUnique_unit_smul_frameSection M uX (𝟙 i.1)
      (α.hom.app i.1 (unitOne X i.1)) (bijective_smul_iso_one α i.1)
    rw [op_id, M.presheaf.map_id, ConcreteCategory.id_apply] at hr
    let liftR : Γ(dualNumberDeformationScheme K X, preU K X i.1)ˣ :=
      Units.map ((dualNumberToSections K X i.1).toMonoidHom.comp
        (algebraMap Γ(X, i.1) (Γ(X, i.1))[ε] : Γ(X, i.1) →* (Γ(X, i.1))[ε])) r
    have h_incl : (ι.appLE (preU K X i.1) i.1 (le_preimage_preU K X i.1)).hom
        (liftR : Γ(dualNumberDeformationScheme K X, preU K X i.1)) = (r : Γ(X, i.1)) := by
      change (ι.appLE (preU K X i.1) i.1 (le_preimage_preU K X i.1)).hom
        (dualNumberToSections K X i.1 (inl (r : Γ(X, i.1)))) = (r : Γ(X, i.1))
      rw [← RingHom.comp_apply, appLE_incl_comp_dualNumberToSections]
      rfl
    refine ⟨unitSmulIso (preU K X i.1) liftR ≪≫ u, ?_⟩
    rw [frameSection_unitSmulIso L.obj u liftR, map_smulₛₗ, h_incl,
      pullbackSectionsLE_frameSection ι L.obj (le_preimage_preU K X i.1) u]
    exact hr
  choose triv hnorm using hu
  exact ⟨⟨triv, hnorm⟩⟩

def dualNumberSectionCoord (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {W : X.Opens} (hW : IsAffineOpen W)
    (u : Γ(dualNumberDeformationScheme K X, preU K X W)ˣ) : Γ(X, W) :=
  ((Equiv.ofBijective _ (bijective_dualNumberToSections K X hW)).symm
    (u : Γ(dualNumberDeformationScheme K X, preU K X W))).snd

lemma dualNumberToSections_dualNumberUnit_coord (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {W : X.Opens} (hW : IsAffineOpen W)
    (u : Γ(dualNumberDeformationScheme K X, preU K X W)ˣ)
    (h1 : ((dualNumberIncl K X).appLE (preU K X W) W (le_preimage_preU K X W)).hom
      (u : Γ(dualNumberDeformationScheme K X, preU K X W)) = 1) :
    dualNumberToSections K X W (dualNumberUnit (dualNumberSectionCoord K X hW u)) =
      (u : Γ(dualNumberDeformationScheme K X, preU K X W)) := by
  let e := Equiv.ofBijective _ (bijective_dualNumberToSections K X hW)
  have he : dualNumberToSections K X W (e.symm u) = u := e.apply_symm_apply u
  have hfst : (e.symm u).fst = 1 := by
    have h' := congrArg
      ((dualNumberIncl K X).appLE (preU K X W) W (le_preimage_preU K X W)).hom he
    rw [← RingHom.comp_apply, appLE_incl_comp_dualNumberToSections] at h'
    exact h'.trans h1
  have hdu : (dualNumberUnit (dualNumberSectionCoord K X hW u) : (Γ(X, W))[ε]) = e.symm u := by
    rw [coe_dualNumberUnit]
    ext <;> simp [dualNumberSectionCoord, hfst]
    rfl
  rw [hdu]; exact he

lemma dualNumberSectionCoord_eq_of_eq (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {W : X.Opens} (hW : IsAffineOpen W)
    (u : Γ(dualNumberDeformationScheme K X, preU K X W)ˣ) (c : Γ(X, W))
    (hc : dualNumberToSections K X W (dualNumberUnit c) =
      (u : Γ(dualNumberDeformationScheme K X, preU K X W))) :
    dualNumberSectionCoord K X hW u = c := by
  let e := Equiv.ofBijective _ (bijective_dualNumberToSections K X hW)
  have hinv := e.symm_apply_apply (dualNumberUnit c : (Γ(X, W))[ε])
  change e.symm (dualNumberToSections K X W (dualNumberUnit c : (Γ(X, W))[ε])) = _ at hinv
  rw [hc] at hinv
  simpa [dualNumberSectionCoord, e] using congrArg TrivSqZeroExt.snd hinv

lemma dualNumberSectionCoord_mul (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {W : X.Opens} (hW : IsAffineOpen W)
    (u₁ u₂ : Γ(dualNumberDeformationScheme K X, preU K X W)ˣ)
    (h1 : ((dualNumberIncl K X).appLE (preU K X W) W (le_preimage_preU K X W)).hom
      (u₁ : Γ(dualNumberDeformationScheme K X, preU K X W)) = 1)
    (h2 : ((dualNumberIncl K X).appLE (preU K X W) W (le_preimage_preU K X W)).hom
      (u₂ : Γ(dualNumberDeformationScheme K X, preU K X W)) = 1) :
    dualNumberSectionCoord K X hW (u₁ * u₂) =
      dualNumberSectionCoord K X hW u₁ + dualNumberSectionCoord K X hW u₂ := by
  refine dualNumberSectionCoord_eq_of_eq K X hW (u₁ * u₂) _ ?_
  calc dualNumberToSections K X W
        (dualNumberUnit (dualNumberSectionCoord K X hW u₁ + dualNumberSectionCoord K X hW u₂))
      = dualNumberToSections K X W
          (dualNumberUnit (dualNumberSectionCoord K X hW u₁) *
            dualNumberUnit (dualNumberSectionCoord K X hW u₂) : (Γ(X, W))[ε]ˣ) := by
        rw [dualNumberUnit_mul]
    _ = dualNumberToSections K X W (dualNumberUnit (dualNumberSectionCoord K X hW u₁)) *
          dualNumberToSections K X W (dualNumberUnit (dualNumberSectionCoord K X hW u₂)) := by
        rw [Units.val_mul, map_mul]
    _ = (u₁ : Γ(dualNumberDeformationScheme K X, preU K X W)) *
          (u₂ : Γ(dualNumberDeformationScheme K X, preU K X W)) := by
        rw [dualNumberToSections_dualNumberUnit_coord K X hW u₁ h1,
          dualNumberToSections_dualNumberUnit_coord K X hW u₂ h2]

lemma dualNumberSectionCoord_restrict (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] {W W' : X.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (j : W' ⟶ W) (u : Γ(dualNumberDeformationScheme K X, preU K X W)ˣ)
    (h1 : ((dualNumberIncl K X).appLE (preU K X W) W (le_preimage_preU K X W)).hom
      (u : Γ(dualNumberDeformationScheme K X, preU K X W)) = 1)
    (u' : Γ(dualNumberDeformationScheme K X, preU K X W')ˣ)
    (hu' : (u' : Γ(dualNumberDeformationScheme K X, preU K X W')) =
      ((dualNumberDeformationScheme K X).presheaf.map (preMap K X j).op).hom
        (u : Γ(dualNumberDeformationScheme K X, preU K X W))) :
    dualNumberSectionCoord K X hW' u' =
      X.presheaf.map j.op (dualNumberSectionCoord K X hW u) := by
  refine dualNumberSectionCoord_eq_of_eq K X hW' u' _ ?_
  have hnat := RingHom.congr_fun (dualNumberToSections_natural K X j)
    (dualNumberUnit (dualNumberSectionCoord K X hW u) : (Γ(X, W))[ε])
  simp only [RingHom.comp_apply, dualNumberToSections_dualNumberUnit_coord K X hW u h1] at hnat
  have hu'' : ((dualNumberDeformationScheme K X).presheaf.map
      ((TopologicalSpace.Opens.map (dualNumberDeformationProj K X).base).map j).op).hom
        (u : Γ(dualNumberDeformationScheme K X, preU K X W)) = u' := hu'.symm
  rw [hu''] at hnat
  rw [hnat]
  congr 1
  ext <;> simp

lemma dualNumberSectionCoord_scale (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (c : K) {W : X.Opens} (hW : IsAffineOpen W)
    (u : Γ(dualNumberDeformationScheme K X, preU K X W)ˣ)
    (h1 : ((dualNumberIncl K X).appLE (preU K X W) W (le_preimage_preU K X W)).hom
      (u : Γ(dualNumberDeformationScheme K X, preU K X W)) = 1)
    (u' : Γ(dualNumberDeformationScheme K X, preU K X W)ˣ)
    (hW_le : preU K X W ≤ dualNumberDeformationScale K X c ⁻¹ᵁ preU K X W)
    (hu' : (u' : Γ(dualNumberDeformationScheme K X, preU K X W)) =
      ((dualNumberDeformationScale K X c).appLE (preU K X W) (preU K X W) hW_le).hom
        (u : Γ(dualNumberDeformationScheme K X, preU K X W))) :
    dualNumberSectionCoord K X hW u' =
      ((X.baseRingToStructurePresheaf K).app (op W)).hom c *
        dualNumberSectionCoord K X hW u := by
  refine dualNumberSectionCoord_eq_of_eq K X hW u' _ ?_
  have hs := RingHom.congr_fun (appLE_scale_comp_dualNumberToSections K X c W hW_le)
    (dualNumberUnit (dualNumberSectionCoord K X hW u) : (Γ(X, W))[ε])
  simp only [RingHom.comp_apply, dualNumberToSections_dualNumberUnit_coord K X hW u h1, ← hu']
    at hs
  rw [hs]
  congr 1
  exact (congrArg Units.val (dualNumberScale_dualNumberUnit
    (((X.baseRingToStructurePresheaf K).app (op W)).hom c) (dualNumberSectionCoord K X hW u))).symm


end CechFrames

end Lib.HilbertModularForms.Geometry.Crystalline
