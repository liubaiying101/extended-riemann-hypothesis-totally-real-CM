module

public import Lib.HilbertModularForms.Geometry.Engine.OpenImmersionAmple
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import Lib.HilbertModularForms.Geometry.Engine.HyperplaneBundleBridge
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleMonoidal
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Lib.HilbertModularForms.Geometry.Engine.ProjSpaceSymBridge
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.LineBundle.TwistedSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.NonvanishingLocus
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-!
# Projective Embeddings for Finite Schemes over Closed Subschemes of `ProjSpace`

Proves Gap G1 (`exists_closedImmersion_projSpace_of_isFinite_projSpace` and
`exists_closedImmersion_projSym_of_isFinite_projSpace`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open New New.LineBundle New.ProjSpace TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev chartOpen (T : Type) (t : T) : (New.ProjSpace T).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule.{0} T ℤ) (MvPolynomial.X t)

private abbrev twistedPull {Y : Scheme.{0}} {T : Type} (p : Y ⟶ New.ProjSpace T) (d : ℕ) : InvertibleSheaf Y :=
  TauCeti.tensorPow ((InvertibleSheaf.pullback p).obj (projSpaceTwistingSheafOne T)) d

private theorem mem_iff_landsIn_fromSpecResidueField {Y : Scheme.{0}} {U : Y.Opens} {y : Y} :
    y ∈ U ↔ LandsIn (Y.fromSpecResidueField y) U :=
  ⟨fun hy ↦ (Scheme.fromSpecResidueField_preimage_eq_top y hy).ge, fun h ↦ by
    let s : Spec (Y.residueField y) := IsLocalRing.closedPoint (Y.residueField y)
    exact (Scheme.fromSpecResidueField_apply y s) ▸ h trivial⟩

private def secComp {Y : Scheme.{0}} {ι : Type} (L : LineBundle Y ι)
    (τ : Γ((lineBundleToInvertibleSheaf L).obj, ⊤)) (i : ι) : Γ(Y, L.opens i) :=
  Y.presheaf.map (eqToHom (top_inf_eq (L.opens i)).symm).op (τ.1 i)

private def secPt {Y : Scheme.{0}} {ι : Type} (L : LineBundle Y ι)
    (τ : Γ((lineBundleToInvertibleSheaf L).obj, ⊤)) (i : ι) : PointFn Y :=
  PointFn.ofSection (secComp L τ i)

private theorem isSection_secPt {Y : Scheme.{0}} {ι : Type} (L : LineBundle Y ι)
    (τ : Γ((lineBundleToInvertibleSheaf L).obj, ⊤)) : L.IsSection (secPt L τ) := by
  refine ⟨fun i ↦ PointFn.isRegularOn_ofSection _, fun i j A t hi hj ↦ ?_⟩
  have hij : LandsIn t (⊤ ⊓ (L.opens i ⊓ L.opens j)) := by simpa [top_inf_eq] using landsIn_inf.2 ⟨hi, hj⟩
  have hτ := congrArg (fun s ↦ PointFn.ofSection s A t) (τ.2 i j)
  simp only [map_mul, Pi.mul_apply, PointFn.ofSection_map _ _ hij] at hτ
  rw [ofSection_lineBundleTransSection L i j A t (landsIn_inf.2 ⟨hi, hj⟩)] at hτ
  change PointFn.ofSection (secComp L τ i) A t = L.transition i j A t * PointFn.ofSection (secComp L τ j) A t
  dsimp only [secComp]; rw [PointFn.ofSection_map _ _ hi, PointFn.ofSection_map _ _ hj]; exact hτ

private theorem secPt_eq_ofSection_mul {Y : Scheme.{0}} {ι : Type} (L : LineBundle Y ι)
    {U : Y.Opens} (τ₁ τ₀ : Γ((lineBundleToInvertibleSheaf L).obj, ⊤)) (r : Γ(Y, U))
    (h : (lineBundleToInvertibleSheaf L).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op τ₁ =
      r • (lineBundleToInvertibleSheaf L).obj.presheaf.map (homOfLE le_top : U ⟶ ⊤).op τ₀)
    (i : ι) {A : CommRingCat.{0}} {a : Spec A ⟶ Y} (haU : LandsIn a U) (hai : LandsIn a (L.opens i)) :
    secPt L τ₁ i A a = PointFn.ofSection r A a * secPt L τ₀ i A a := by
  have hi := congrArg (fun s : lineBundleSectionsSubmodule L U ↦ PointFn.ofSection (s.1 i) A a) h
  have hUi : LandsIn a (U ⊓ L.opens i) := landsIn_inf.2 ⟨haU, hai⟩
  change PointFn.ofSection _ A a = PointFn.ofSection (Y.presheaf.map (homOfLE inf_le_left).op r * _) A a at hi
  simp only [map_mul, Pi.mul_apply, PointFn.ofSection_map _ _ hUi] at hi
  change PointFn.ofSection (Y.presheaf.map (homOfLE _).op (τ₁.1 i)) A a =
    PointFn.ofSection r A a * PointFn.ofSection (Y.presheaf.map (homOfLE _).op (τ₀.1 i)) A a at hi
  rw [PointFn.ofSection_map _ _ hUi, PointFn.ofSection_map _ _ hUi] at hi
  dsimp only [secPt, secComp]; rw [PointFn.ofSection_map _ _ hai, PointFn.ofSection_map _ _ hai]; exact hi

private theorem isUnit_secPt_iff_landsIn {Y : Scheme.{0}} {ι : Type} (L : LineBundle Y ι)
    (τ : Γ((lineBundleToInvertibleSheaf L).obj, ⊤)) (i : ι) {A : CommRingCat.{0}} {a : Spec A ⟶ Y}
    (hai : LandsIn a (L.opens i)) :
    IsUnit (secPt L τ i A a) ↔ LandsIn a ((lineBundleToInvertibleSheaf L).obj.nonvanishingLocus τ) := by
  let M : Y.Modules := (lineBundleToInvertibleSheaf L).obj
  let b : Γ(M, L.opens i) := ⟨fun j ↦ Y.presheaf.map (homOfLE (le_of_eq (inf_comm _ _))).op
      (lineBundleTransSection L j i), fun j k ↦ by
    have htrans := lineBundleTransSection_trans L j k i (U := L.opens i ⊓ (L.opens j ⊓ L.opens k))
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) inf_le_left
    rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp, ← CommRingCat.comp_apply, ← Y.presheaf.map_comp]; exact htrans.symm⟩
  have hτ : M.presheaf.map (homOfLE le_top : L.opens i ⟶ ⊤).op τ = secComp L τ i • b := by
    refine Subtype.ext <| funext fun j ↦ ?_
    have hcomp := congrArg (Y.presheaf.map (homOfLE (by
      intro x hx; exact ⟨trivial, hx.2, hx.1⟩ : L.opens i ⊓ L.opens j ≤ ⊤ ⊓ (L.opens j ⊓ L.opens i))).op) (τ.2 j i)
    simp only [map_mul, ← CommRingCat.comp_apply, ← Y.presheaf.map_comp] at hcomp
    change Y.presheaf.map _ (τ.1 j) = Y.presheaf.map _ (secComp L τ i) * Y.presheaf.map _ (lineBundleTransSection L j i)
    dsimp only [secComp]; rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp, mul_comm]; exact hcomp
  have hb_loc : M.nonvanishingLocus b = L.opens i := by
    apply le_antisymm (Scheme.Modules.nonvanishingLocus_le _); rw [Scheme.Modules.le_nonvanishingLocus_iff b (𝟙 (L.opens i))]
    intro W f; refine Function.bijective_iff_has_inverse.mpr
      ⟨fun s ↦ Y.presheaf.map (homOfLE (le_inf le_rfl f.le)).op (s.1 i), fun r ↦ ?_, fun s ↦ ?_⟩
    · change Y.presheaf.map _ (Y.presheaf.map _ r * Y.presheaf.map _ (Y.presheaf.map _ (lineBundleTransSection L i i))) = r
      rw [lineBundleTransSection_self, map_one, map_one, mul_one, ← CommRingCat.comp_apply, ← Y.presheaf.map_comp]
      change Y.presheaf.map (𝟙 W).op r = r; simp
    · refine Subtype.ext <| funext fun j ↦ ?_
      have hs := congrArg (Y.presheaf.map (homOfLE (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans f.le)))).op) (s.2 j i)
      simp only [map_mul, ← CommRingCat.comp_apply, ← Y.presheaf.map_comp] at hs
      change Y.presheaf.map _ (Y.presheaf.map _ (s.1 i)) * Y.presheaf.map _ (Y.presheaf.map _ (lineBundleTransSection L j i)) = s.1 j
      rw [← CommRingCat.comp_apply, ← Y.presheaf.map_comp, ← CommRingCat.comp_apply, ← Y.presheaf.map_comp, mul_comm]
      exact hs.symm.trans (by change Y.presheaf.map (𝟙 _).op (s.1 j) = s.1 j; simp)
  have hloc : L.opens i ⊓ M.nonvanishingLocus τ = Y.basicOpen (secComp L τ i) ⊓ L.opens i := by
    rw [← Scheme.Modules.nonvanishingLocus_map (homOfLE le_top : L.opens i ⟶ ⊤), hτ, Scheme.Modules.nonvanishingLocus_smul, hb_loc]
  dsimp only [secPt]; rw [← PointFn.landsIn_basicOpen hai (secComp L τ i)]
  exact ⟨fun h ↦ (landsIn_inf.1 (hloc ▸ landsIn_inf.2 ⟨h, hai⟩)).2, fun h ↦ (landsIn_inf.1 (hloc ▸ landsIn_inf.2 ⟨hai, h⟩)).1⟩

private theorem projSpace_X_sec_ratio (T : Type) (t t' : T) :
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) 1).presheaf.map (homOfLE le_top : chartOpen T t ⟶ ⊤).op
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) Nat.cast_one ⊤ ⟨MvPolynomial.X t', ProjSpace.X_mem_homogeneousSubmodule t'⟩) =
      ProjSpace.coordSection t t' •
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) 1).presheaf.map (homOfLE le_top : chartOpen T t ⟶ ⊤).op
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) Nat.cast_one ⊤ ⟨MvPolynomial.X t, ProjSpace.X_mem_homogeneousSubmodule t⟩) := by
  rw [Proj.res_toTwistingSheaf, Proj.res_toTwistingSheaf, Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one
    (𝒜 := MvPolynomial.homogeneousSubmodule.{0} T ℤ) (MvPolynomial.X t) (ProjSpace.X_mem_homogeneousSubmodule t) (chartOpen T t) le_rfl]
  change Proj.toTwistingSheaf _ rfl (chartOpen T t) ⟨MvPolynomial.X t', ProjSpace.X_mem_homogeneousSubmodule t'⟩ = _
  refine (Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := MvPolynomial.homogeneousSubmodule.{0} T ℤ) 1
    ⟨MvPolynomial.X t', ProjSpace.X_mem_homogeneousSubmodule t'⟩ (ProjSpace.X_mem_homogeneousSubmodule t)).trans ?_
  congr 1; change Proj.awayToSection _ (MvPolynomial.X t) _ = ProjSpace.coordSection t t'; congr 1
  dsimp only [ProjSpace.coordFraction]; rw [TauCeti.MvPolynomial.isLocalizationElem_X, TauCeti.MvPolynomial.awayXRatio_def]

private theorem exists_closedImmersion_of_separating_sections
    {O T : Type} [CommRing O] [Finite T] {X Y : Scheme.{0}}
    (i : X ⟶ New.ProjSpace T ⨯ Spec (.of O)) [IsClosedImmersion i] (ν : Y ⟶ X) [IsFinite ν]
    {d : ℕ} (hd_pos : 0 < d) (T' : Type) [Finite T']
    (σ : T' → Γ((twistedPull (ν ≫ i ≫ Limits.prod.fst) d).obj, ⊤))
    (inl : T → T') (coord : T × T → T')
    (G : ∀ t : T, Finset Γ(Y, ν ⁻¹ᵁ ((i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t)))
    (hG : ∀ t : T, let _ := (ν.app ((i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t)).hom.toAlgebra
      Submodule.span Γ(X, (i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t) (G t : Set Γ(Y, ν ⁻¹ᵁ ((i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t))) = ⊤)
    (gen : (Σ t : T, G t) → T')
    (hσ_pow_loc : ∀ t : T, (twistedPull (ν ≫ i ≫ Limits.prod.fst) d).obj.nonvanishingLocus (σ (inl t)) = ν ⁻¹ᵁ ((i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t))
    (hσ_coord_eq : ∀ t t' : T, (twistedPull (ν ≫ i ≫ Limits.prod.fst) d).obj.presheaf.map
        (homOfLE le_top : ν ⁻¹ᵁ ((i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t) ⟶ ⊤).op (σ (coord (t, t'))) =
      (ν ≫ i ≫ Limits.prod.fst).appLE (chartOpen T t) (ν ⁻¹ᵁ ((i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t))
        (by rw [Scheme.Hom.comp_preimage]; exact le_rfl) (ProjSpace.coordSection t t') •
      (twistedPull (ν ≫ i ≫ Limits.prod.fst) d).obj.presheaf.map
        (homOfLE le_top : ν ⁻¹ᵁ ((i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t) ⟶ ⊤).op (σ (inl t)))
    (hσ_gen_eq : ∀ (t : T) (g : G t), (twistedPull (ν ≫ i ≫ Limits.prod.fst) d).obj.presheaf.map
        (homOfLE le_top : ν ⁻¹ᵁ ((i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t) ⟶ ⊤).op (σ (gen ⟨t, g⟩)) =
      g.1 • (twistedPull (ν ≫ i ≫ Limits.prod.fst) d).obj.presheaf.map
        (homOfLE le_top : ν ⁻¹ᵁ ((i ≫ Limits.prod.fst) ⁻¹ᵁ chartOpen T t) ⟶ ⊤).op (σ (inl t))) :
    ∃ j : Y ⟶ New.ProjSpace T' ⨯ Spec (.of O), IsClosedImmersion j ∧ j ≫ Limits.prod.snd = ν ≫ i ≫ Limits.prod.snd ∧
      Nonempty ((twistedPull (ν ≫ i ≫ Limits.prod.fst) d).obj ≅
        ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')).obj) := by
  let pX : X ⟶ ProjSpace T := i ≫ Limits.prod.fst; let pY : Y ⟶ ProjSpace T := ν ≫ pX
  let sY : Y ⟶ Spec (.of O) := ν ≫ i ≫ Limits.prod.snd; let U (t : T) : Y.Opens := ν ⁻¹ᵁ (pX ⁻¹ᵁ chartOpen T t)
  have : IsAffineHom (Limits.prod.fst : ProjSpace T ⨯ Spec (.of O) ⟶ ProjSpace T) := isAffineHom_projSpace_fst T O
  have : IsAffineHom pX := inferInstance
  have hWt (t : T) : IsAffineOpen (chartOpen T t) := ProjSpace.isAffineOpen_chart t
  have hUt (t : T) : IsAffineOpen (U t) := ((hWt t).preimage pX).preimage ν
  have hUV_eq (t : T) : U t = pY ⁻¹ᵁ chartOpen T t := rfl
  have hW_cover : (⨆ t : T, chartOpen T t) = ⊤ := (ProjSpace.hyperplaneBundle T).cover
  have hU_cover : (⨆ t : T, U t) = ⊤ := by rw [funext hUV_eq, ← Scheme.Hom.preimage_iSup, hW_cover, Scheme.Hom.preimage_top]
  let K : InvertibleSheaf Y := twistedPull pY d
  let H₀ : LineBundle Y T := (ProjSpace.hyperplaneBundle T).pull pY; let L_new : LineBundle Y (Fin d → T) := H₀.pow d
  have hclass_L_new : lineBundleToClass L_new = LineBundleClass.mk K := by
    rw [← newPicToLineBundleClass_picClass L_new, picClass_pow d, newPicToLineBundleClass_nsmul,
      newPicToLineBundleClass_picClass, show H₀ = (ProjSpace.hyperplaneBundle T).pull pY from rfl,
      lineBundleToClass_pull, lineBundleToClass_hyperplaneBundle, LineBundleClass.pullback_mk, ← LineBundleClass.mk_tensorPow]
  obtain ⟨eK⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass_L_new.symm
  have hloc_eK (t : T) : (lineBundleToInvertibleSheaf L_new).obj.nonvanishingLocus (eK.hom.app ⊤ (σ (inl t))) = U t :=
    (@Scheme.Modules.nonvanishingLocus_hom_app Y K.obj K.property
      (lineBundleToInvertibleSheaf L_new).obj (lineBundleToInvertibleSheaf L_new).property eK ⊤ (σ (inl t))).trans (hσ_pow_loc t)
  let s : T' → (Fin d → T) → PointFn Y := fun k ↦ secPt L_new (eK.hom.app ⊤ (σ k))
  have hs : ∀ k : T', L_new.IsSection (s k) := fun k ↦ isSection_secPt L_new _
  have h_nz : ∀ (α : Fin d → T) (F : Type) [Field F] (a : Spec (.of F) ⟶ Y),
      LandsIn (a ≫ 𝟙 Y) (L_new.opens α) → ∃ k : T', s k α (.of F) (a ≫ 𝟙 Y) ≠ 0 := by
    intro α F _ a ha; rw [Category.comp_id] at ha ⊢
    obtain ⟨t, ht⟩ := Opens.mem_iSup.mp (hU_cover.ge (Set.mem_univ (a (IsLocalRing.closedPoint F))))
    have haU : LandsIn a (U t) := fun z _ ↦ by rwa [Subsingleton.elim z (IsLocalRing.closedPoint F)]
    have ha_loc : LandsIn a ((lineBundleToInvertibleSheaf L_new).obj.nonvanishingLocus (eK.hom.app ⊤ (σ (inl t)))) := by rwa [hloc_eK t]
    exact ⟨inl t, ((isUnit_secPt_iff_landsIn L_new _ α ha).mpr ha_loc).ne_zero⟩
  obtain ⟨f, hf_pic, hf_coords⟩ := exists_picClass_eq_pull_hyperplane (𝟙 Y) hs h_nz
  let j : Y ⟶ ProjSpace T' ⨯ Spec (.of O) := Limits.prod.lift f sY
  have hj_fst : j ≫ Limits.prod.fst = f := Limits.prod.lift_fst f sY; have hj_snd : j ≫ Limits.prod.snd = sY := Limits.prod.lift_snd f sY
  have hj_prop : IsProper j := by
    have : IsProper (Limits.prod.snd : ProjSpace T' ⨯ Spec (.of O) ⟶ Spec (.of O)) := isProjEmbedding_projSpace.isProper
    have : IsProper (Limits.prod.snd : ProjSpace T ⨯ Spec (.of O) ⟶ Spec (.of O)) := isProjEmbedding_projSpace.isProper
    have : IsProper sY := MorphismProperty.comp_mem @IsProper _ _ inferInstance (MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance)
    have : IsProper (j ≫ Limits.prod.snd) := by rwa [hj_snd]
    exact IsProper.of_comp j Limits.prod.snd
  have hpre_inl (t : T) : f ⁻¹ᵁ (ProjSpace.hyperplaneBundle T').opens (inl t) = U t := by
    ext y; obtain ⟨α, hα⟩ := L_new.exists_landsIn (Y.fromSpecResidueField y)
    change y ∈ f ⁻¹ᵁ (ProjSpace.hyperplaneBundle T').opens (inl t) ↔ y ∈ U t
    rw [mem_iff_landsIn_fromSpecResidueField, show LandsIn (Y.fromSpecResidueField y) (f ⁻¹ᵁ (ProjSpace.hyperplaneBundle T').opens (inl t)) ↔
      LandsIn (Y.fromSpecResidueField y) (((ProjSpace.hyperplaneBundle T').pull f).opens (inl t)) from Iff.rfl,
      (hf_coords α _ _ hα).landsIn_iff_isUnit (inl t), isUnit_secPt_iff_landsIn L_new _ α hα, hloc_eK t, ← mem_iff_landsIn_fromSpecResidueField]
  have hj_mono : Mono j := by
    refine ⟨fun {Z} a b hab ↦ ?_⟩
    have hab_fst : a ≫ f = b ≫ f := by simpa [hj_fst] using congrArg (· ≫ Limits.prod.fst) hab
    have hab_snd : a ≫ sY = b ≫ sY := by simpa [hj_snd] using congrArg (· ≫ Limits.prod.snd) hab
    refine hom_ext_of_isOpenCover (isOpenCover_preimage hU_cover a) fun t A c hc ↦ ?_
    let a' := c ≫ a; let b' := c ≫ b; have haU : LandsIn a' (U t) := landsIn_preimage.1 hc
    have hbU : LandsIn b' (U t) := by rw [← hpre_inl t, landsIn_preimage, Category.assoc, ← hab_fst, ← Category.assoc, ← landsIn_preimage, hpre_inl t]; exact haU
    have ha'b'_fst : a' ≫ f = b' ≫ f := by simp [a', b', hab_fst]
    have ha'b'_snd : a' ≫ sY = b' ≫ sY := by simp [a', b', hab_snd]
    let αt : Fin d → T := fun _ ↦ t
    have hLt : L_new.opens αt = U t := by change (⨅ _ : Fin d, H₀.opens t) = U t; have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩; rw [iInf_const]; rfl
    have haL : LandsIn a' (L_new.opens αt) := by rwa [hLt]
    have hbL : LandsIn b' (L_new.opens αt) := by rwa [hLt]
    have ha_unit : IsUnit (s (inl t) αt A a') := (isUnit_secPt_iff_landsIn L_new _ αt haL).mpr (by rwa [hloc_eK t])
    have hb_unit : IsUnit (s (inl t) αt A b') := (isUnit_secPt_iff_landsIn L_new _ αt hbL).mpr (by rwa [hloc_eK t])
    have h_ratio (k : T') {r : Γ(Y, U t)} (hr : K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (σ k) =
        r • K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (σ (inl t))) : PointFn.ofSection r A a' = PointFn.ofSection r A b' := by
      have hnat (z : Γ(K.obj, ⊤)) : (lineBundleToInvertibleSheaf L_new).obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (eK.hom.app ⊤ z) =
          eK.hom.app (U t) (K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op z) := (eK.hom.mapPresheaf.naturality_apply (homOfLE le_top : U t ⟶ ⊤).op z).symm
      have hr' : (lineBundleToInvertibleSheaf L_new).obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (eK.hom.app ⊤ (σ k)) =
          r • (lineBundleToInvertibleSheaf L_new).obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (eK.hom.app ⊤ (σ (inl t))) := by rw [hnat, hnat, hr, eK.hom.app_smul]
      have hsa := secPt_eq_ofSection_mul L_new _ _ r hr' αt haU haL; have hsb := secPt_eq_ofSection_mul L_new _ _ r hr' αt hbU hbL
      have htrans : ((ProjSpace.hyperplaneBundle T').pull f).transition (inl t) k A a' = ((ProjSpace.hyperplaneBundle T').pull f).transition (inl t) k A b' := by
        change (ProjSpace.hyperplaneBundle T').transition (inl t) k A (a' ≫ f) = (ProjSpace.hyperplaneBundle T').transition (inl t) k A (b' ≫ f); rw [ha'b'_fst]
      rw [(hf_coords αt A a' haL).transition_eq_mul_inverse ha_unit k, (hf_coords αt A b' hbL).transition_eq_mul_inverse hb_unit k] at htrans
      dsimp only [s] at htrans; rw [hsa, hsb, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ ha_unit, Ring.mul_inverse_cancel _ hb_unit, mul_one, mul_one] at htrans; exact htrans
    have haW : LandsIn (a' ≫ pY) (chartOpen T t) := landsIn_preimage.1 (by rwa [← hUV_eq t])
    have hbW : LandsIn (b' ≫ pY) (chartOpen T t) := landsIn_preimage.1 (by rwa [← hUV_eq t])
    have hpY_eq : a' ≫ pY = b' ≫ pY := by
      have heval : PointFn.evalSection (a' ≫ pY) haW = PointFn.evalSection (b' ≫ pY) hbW := by
        refine ProjSpace.hom_ext_of_coordSection_eq fun t' ↦ ?_
        rw [← PointFn.ofSection_eq haW, ← PointFn.ofSection_eq hbW, ← PointFn.ofSection_appLE pY (hUV_eq t).le _ haU,
          ← PointFn.ofSection_appLE pY (hUV_eq t).le _ hbU]; exact h_ratio (coord (t, t')) (hσ_coord_eq t t')
      rw [← PointFn.map_evalSection_fromSpec (hWt t) haW, heval, PointFn.map_evalSection_fromSpec (hWt t) hbW]
    have hν_eq : a' ≫ ν = b' ≫ ν := by
      apply (cancel_mono i).mp; apply Limits.prod.hom_ext
      · simpa [pY, pX, Category.assoc] using hpY_eq
      · simpa [sY, Category.assoc] using ha'b'_snd
    refine PointFn.point_eq_of_ofSection_eq (hUt t) haU hbU fun z ↦ ?_
    let _ := (ν.app (pX ⁻¹ᵁ chartOpen T t)).hom.toAlgebra
    have hz : z ∈ Submodule.span Γ(X, pX ⁻¹ᵁ chartOpen T t) (G t : Set Γ(Y, U t)) := by rw [hG t]; exact Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz => exact h_ratio (gen ⟨t, ⟨z, hz⟩⟩) (hσ_gen_eq t ⟨z, hz⟩)
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ => simp [hx₁, hx₂]
    | smul r x₁ _ hx₁ =>
      have hsmul : r • x₁ = ν.app (pX ⁻¹ᵁ chartOpen T t) r * x₁ := rfl
      rw [hsmul]; simp only [map_mul, Pi.mul_apply, hx₁]; congr 1
      have hLE : ν.app (pX ⁻¹ᵁ chartOpen T t) r = ν.appLE (pX ⁻¹ᵁ chartOpen T t) (U t) le_rfl r := by rw [Scheme.Hom.app_eq_appLE]
      rw [hLE, PointFn.ofSection_appLE ν le_rfl r haU, PointFn.ofSection_appLE ν le_rfl r hbU, hν_eq]
  have h_iso : Nonempty (K.obj ≅ ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')).obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, hj_fst, ← LineBundleClass.pullback_mk, ← lineBundleToClass_hyperplaneBundle,
      ← lineBundleToClass_pull, ← newPicToLineBundleClass_picClass, ← hf_pic, newPicToLineBundleClass_picClass, hclass_L_new]
  exact ⟨j, (IsClosedImmersion.iff_isProper_and_mono j).2 ⟨hj_prop, hj_mono⟩, hj_snd, h_iso⟩

/-- **Gap G1 (`ProjSpace` form)**: if `X ⟶ New.ProjSpace T ⨯ Spec O` is a closed immersion
(`O` Noetherian, `T` finite) and `ν : Y ⟶ X` is finite, then `Y` admits a closed immersion
`j : Y ⟶ New.ProjSpace T' ⨯ Spec O` over `Spec O` (`T'` finite) such that `j^* 𝒪(1)` is
isomorphic to a positive tensor power `(ν^* (i^* 𝒪(1)))^{⊗ d}`. -/
theorem exists_closedImmersion_projSpace_of_isFinite_projSpace
    {O T : Type} [CommRing O] [IsNoetherianRing O] [Finite T] {X Y : Scheme.{0}}
    (i : X ⟶ New.ProjSpace T ⨯ Spec (.of O)) [IsClosedImmersion i] (ν : Y ⟶ X) [IsFinite ν] :
    ∃ (T' : Type) (_ : Finite T') (d : ℕ) (_ : 0 < d) (j : Y ⟶ New.ProjSpace T' ⨯ Spec (.of O)),
      IsClosedImmersion j ∧ j ≫ Limits.prod.snd = ν ≫ i ≫ Limits.prod.snd ∧
      Nonempty (((TauCeti.tensorPow ((InvertibleSheaf.pullback (ν ≫ i ≫ Limits.prod.fst)).obj
        (projSpaceTwistingSheafOne T)) d).obj) ≅
        ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')).obj) := by
  let pX : X ⟶ ProjSpace T := i ≫ Limits.prod.fst; let pY : Y ⟶ ProjSpace T := ν ≫ pX; let sY : Y ⟶ Spec (.of O) := ν ≫ i ≫ Limits.prod.snd
  have hsnd_prop : IsProper (Limits.prod.snd : ProjSpace T ⨯ Spec (.of O) ⟶ Spec (.of O)) := isProjEmbedding_projSpace.isProper
  have hsY_prop : IsProper sY := MorphismProperty.comp_mem @IsProper _ _ inferInstance (MorphismProperty.comp_mem @IsProper _ _ inferInstance hsnd_prop)
  have hY_compact : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hY_qs : QuasiSeparatedSpace Y := have : IsSeparated sY := inferInstance; quasiSeparatedSpace_of_quasiSeparated sY
  have : IsAffineHom (Limits.prod.fst : ProjSpace T ⨯ Spec (.of O) ⟶ ProjSpace T) := isAffineHom_projSpace_fst T O
  have : IsAffineHom pX := inferInstance
  let V (t : T) : X.Opens := pX ⁻¹ᵁ chartOpen T t; let U (t : T) : Y.Opens := ν ⁻¹ᵁ V t
  have hVt (t : T) : IsAffineOpen (V t) := (ProjSpace.isAffineOpen_chart t).preimage pX; have hUV_eq (t : T) : U t = pY ⁻¹ᵁ chartOpen T t := rfl
  choose G hG using fun t : T ↦ let _ := (ν.app (V t)).hom.toAlgebra; (ν.finite_app (V t) (hVt t)).fg_top
  let L₀ := projSpaceTwistingSheafOne T; let M : InvertibleSheaf Y := (InvertibleSheaf.pullback pY).obj L₀
  let X_sec (t : T) : Γ(L₀.obj, ⊤) := Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) Nat.cast_one ⊤ ⟨MvPolynomial.X t, ProjSpace.X_mem_homogeneousSubmodule t⟩
  let x (t : T) : Γ(M.obj, ⊤) := pY.pullbackSectionsLE L₀.obj ⊤ ⊤ (Scheme.Hom.preimage_top pY).ge (X_sec t)
  have hx_loc (t : T) : M.obj.nonvanishingLocus (x t) = U t := by
    have h1 := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE pY (M := L₀.obj) (Scheme.Hom.preimage_top pY).ge (X_sec t)
    change M.obj.nonvanishingLocus (x t) = _ at h1
    have h_heq : ∀ (n : ℤ) (hn : ((1 : ℕ) : ℤ) = n), (1 : ℤ) = n →
        Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) Nat.cast_one ⊤ ⟨MvPolynomial.X t, ProjSpace.X_mem_homogeneousSubmodule t⟩ ≍
        Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule.{0} T ℤ) hn ⊤ ⟨MvPolynomial.X t, ProjSpace.X_mem_homogeneousSubmodule t⟩ := by rintro _ hn rfl; rfl
    have h2 : L₀.obj.nonvanishingLocus (X_sec t) = chartOpen T t := by
      convert Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (fun k : T ↦ MvPolynomial.X k) (fun k ↦ ProjSpace.X_mem_homogeneousSubmodule k)
        (ProjSpace.hyperplaneBundle T).cover 1 ⟨MvPolynomial.X t, ProjSpace.X_mem_homogeneousSubmodule t⟩
      · exact congrArg (Proj.twistingSheaf _) Nat.cast_one.symm
      · exact h_heq _ rfl Nat.cast_one.symm
    rw [h1, top_inf_eq, h2]; exact (hUV_eq t).symm
  have : (𝟙_ Y.Modules).IsQuasicoherent := TauCeti.AlgebraicGeometry.SheafOfModules.isQuasicoherent_of_isInvertible
  have hext := Filter.eventually_all.mpr fun q : Σ t : T, G t ↦ Scheme.Modules.eventually_exists_map_eq_tmulRight_tensorPowSection (𝟙_ Y.Modules) (U := ⊤)
    (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) (x q.1) ((𝟙_ Y.Modules).presheaf.map (eqToHom (hx_loc q.1)).op (show Γ(𝟙_ Y.Modules, U q.1) from q.2.1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hext
  let d : ℕ := max N 1; have hd_pos : 0 < d := by omega
  let d₁ : ℕ := d - 1; have hd_eq : d = d₁ + 1 := by omega
  obtain ⟨g_ext, hg_ext⟩ : ∃ g_ext : ∀ q : Σ t : T, G t, Γ(𝟙_ Y.Modules ⊗ TauCeti.tensorPow M.obj d, ⊤),
      ∀ q, (𝟙_ Y.Modules ⊗ TauCeti.tensorPow M.obj d).presheaf.map (homOfLE (M.obj.nonvanishingLocus_le (x q.1))).op (g_ext q) =
        Scheme.Modules.tmulRight (𝟙_ Y.Modules) (Scheme.Modules.tensorPowSection (M.obj.presheaf.map (homOfLE (M.obj.nonvanishingLocus_le (x q.1))).op (x q.1)) d)
          ((𝟙_ Y.Modules).presheaf.map (eqToHom (hx_loc q.1)).op (show Γ(𝟙_ Y.Modules, U q.1) from q.2.1)) := by
    choose g' hg' using hN d (le_max_left N 1); exact ⟨g', hg'⟩
  let K : InvertibleSheaf Y := twistedPull pY d
  have h_inv_pow : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (TauCeti.tensorPow M.obj d) :=
    (InvertibleSheaf.tensorPow_obj M d) ▸ K.property
  let eK_pow : TauCeti.tensorPow M.obj d ≅ K.obj := eqToIso (InvertibleSheaf.tensorPow_obj M d).symm
  let eK_unit : 𝟙_ Y.Modules ⊗ TauCeti.tensorPow M.obj d ≅ K.obj := λ_ (TauCeti.tensorPow M.obj d) ≪≫ eK_pow
  let eK_succ : M.obj ⊗ TauCeti.tensorPow M.obj d₁ ≅ K.obj := eqToIso (by rw [hd_eq]) ≪≫ eK_pow
  let T' : Type := T ⊕ (T × T) ⊕ (Σ t : T, G t)
  let σ : T' → Γ(K.obj, ⊤)
    | Sum.inl t => eK_pow.hom.app ⊤ (Scheme.Modules.tensorPowSection (x t) d)
    | Sum.inr (Sum.inl p) => eK_succ.hom.app ⊤ (Scheme.Modules.tmulRight M.obj (Scheme.Modules.tensorPowSection (x p.1) d₁) (x p.2))
    | Sum.inr (Sum.inr q) => eK_unit.hom.app ⊤ (g_ext q)
  have hσ_pow_loc (t : T) : @Scheme.Modules.nonvanishingLocus Y K.obj K.property ⊤ (σ (Sum.inl t)) = U t := by
    dsimp [σ]; have := M.property; have := h_inv_pow
    rw [@Scheme.Modules.nonvanishingLocus_hom_app Y (TauCeti.tensorPow M.obj d) h_inv_pow K.obj K.property eK_pow ⊤ _,
      Scheme.Modules.nonvanishingLocus_tensorPowSection _ hd_pos, hx_loc t]
  have h_nat_pow (t : T) : K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (eK_pow.hom.app ⊤ (Scheme.Modules.tensorPowSection (x t) d)) =
      eK_pow.hom.app (U t) ((TauCeti.tensorPow M.obj d).presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (Scheme.Modules.tensorPowSection (x t) d)) :=
    (eK_pow.hom.mapPresheaf.naturality_apply (homOfLE le_top : U t ⟶ ⊤).op _).symm
  have hσ_coord_eq (t t' : T) : K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (σ (Sum.inr (Sum.inl (t, t')))) =
      pY.appLE (chartOpen T t) (U t) (hUV_eq t).le (ProjSpace.coordSection t t') •
        K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (σ (Sum.inl t)) := by
    have hL₀ : L₀.obj.presheaf.map (homOfLE le_top : chartOpen T t ⟶ ⊤).op (X_sec t') =
        (ProjSpace.coordSection t t' : Γ(ProjSpace T, chartOpen T t)) •
          L₀.obj.presheaf.map (homOfLE le_top : chartOpen T t ⟶ ⊤).op (X_sec t) := projSpace_X_sec_ratio T t t'
    have hM := congrArg (pY.pullbackSectionsLE L₀.obj (chartOpen T t) (U t) (hUV_eq t).le) hL₀
    have hUt_top : U t ≤ pY ⁻¹ᵁ ⊤ := (hUV_eq t).le.trans (Scheme.Hom.preimage_mono pY le_top)
    rw [Scheme.Hom.pullbackSectionsLE_map pY L₀.obj ⊤ (U t) hUt_top (homOfLE le_top : chartOpen T t ⟶ ⊤) (hUV_eq t).le (X_sec t'),
      map_smulₛₗ, Scheme.Hom.pullbackSectionsLE_map pY L₀.obj ⊤ (U t) hUt_top (homOfLE le_top : chartOpen T t ⟶ ⊤) (hUV_eq t).le (X_sec t)] at hM
    have h_map_x (k : T) : M.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (x k) = pY.pullbackSectionsLE L₀.obj ⊤ (U t) hUt_top (X_sec k) :=
      Scheme.Hom.presheaf_map_pullbackSectionsLE pY L₀.obj ⊤ ⊤ (Scheme.Hom.preimage_top pY).ge (homOfLE le_top : U t ⟶ ⊤) (X_sec k)
    rw [← h_map_x t', ← h_map_x t] at hM
    change M.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (x t') =
      (pY.appLE (chartOpen T t) (U t) (hUV_eq t).le (ProjSpace.coordSection t t') : Γ(Y, U t)) •
        M.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (x t) at hM
    have htmul := congrArg (Scheme.Modules.tmulRight M.obj (Scheme.Modules.tensorPowSection (M.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (x t)) d₁)) hM
    rw [LinearMap.map_smul] at htmul
    have h_nat_succ : K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (eK_succ.hom.app ⊤ (Scheme.Modules.tmulRight M.obj
          (Scheme.Modules.tensorPowSection (x t) d₁) (x t'))) =
        eK_succ.hom.app (U t) ((M.obj ⊗ TauCeti.tensorPow M.obj d₁).presheaf.map (homOfLE le_top : U t ⟶ ⊤).op
          (Scheme.Modules.tmulRight M.obj (Scheme.Modules.tensorPowSection (x t) d₁) (x t'))) :=
      (eK_succ.hom.mapPresheaf.naturality_apply (homOfLE le_top : U t ⟶ ⊤).op _).symm
    dsimp [σ]
    rw [h_nat_succ, h_nat_pow t, Scheme.Modules.map_tmulRight_tensorPowSection,
      Scheme.Modules.map_tensorPowSection, htmul, Scheme.Modules.Hom.app_smul]
    congr 1
    change ((eqToIso (by rw [hd_eq]) : M.obj ⊗ TauCeti.tensorPow M.obj d₁ ≅ TauCeti.tensorPow M.obj d).hom ≫ eK_pow.hom).app (U t) _ = _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]; congr 1
    exact (by rintro _ rfl; rw [Scheme.Modules.tensorPowSection_succ, eqToIso_refl]; rfl : ∀ (m : ℕ) (hm : m = d₁ + 1),
      (eqToIso (by rw [hm]) : M.obj ⊗ TauCeti.tensorPow M.obj d₁ ≅ TauCeti.tensorPow M.obj m).hom.app (U t)
        (Scheme.Modules.tmulRight M.obj (Scheme.Modules.tensorPowSection (M.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (x t)) d₁)
          (M.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (x t))) =
      Scheme.Modules.tensorPowSection (M.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (x t)) m) d hd_eq
  have hσ_gen_eq (t : T) (g : G t) : K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (σ (Sum.inr (Sum.inr ⟨t, g⟩))) =
      g.1 • K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (σ (Sum.inl t)) := by
    have h_nat : K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (σ (Sum.inr (Sum.inr ⟨t, g⟩))) =
        eK_unit.hom.app (U t) ((𝟙_ Y.Modules ⊗ TauCeti.tensorPow M.obj d).presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (g_ext ⟨t, g⟩)) :=
      (eK_unit.hom.mapPresheaf.naturality_apply (homOfLE le_top : U t ⟶ ⊤).op _).symm
    have h_res_eq : (𝟙_ Y.Modules ⊗ TauCeti.tensorPow M.obj d).presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (g_ext ⟨t, g⟩) =
        (𝟙_ Y.Modules ⊗ TauCeti.tensorPow M.obj d).presheaf.map (eqToHom (hx_loc t).symm).op
          ((𝟙_ Y.Modules ⊗ TauCeti.tensorPow M.obj d).presheaf.map (homOfLE (M.obj.nonvanishingLocus_le (x t))).op (g_ext ⟨t, g⟩)) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; congr 2
    rw [h_res_eq, hg_ext ⟨t, g⟩] at h_nat
    have h_map_tmul : (𝟙_ Y.Modules ⊗ TauCeti.tensorPow M.obj d).presheaf.map (eqToHom (hx_loc t).symm).op
          (Scheme.Modules.tmulRight (𝟙_ Y.Modules) (Scheme.Modules.tensorPowSection
              (M.obj.presheaf.map (homOfLE (M.obj.nonvanishingLocus_le (x t))).op (x t)) d)
            ((𝟙_ Y.Modules).presheaf.map (eqToHom (hx_loc t)).op (show Γ(𝟙_ Y.Modules, U t) from g.1))) =
        Scheme.Modules.tmulRight (𝟙_ Y.Modules) (Scheme.Modules.tensorPowSection (M.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (x t)) d)
          (show Γ(𝟙_ Y.Modules, U t) from g.1) := by
      rw [Scheme.Modules.map_tmulRight, Scheme.Modules.map_tensorPowSection]
      have h1 : M.obj.presheaf.map (eqToHom (hx_loc t).symm).op (M.obj.presheaf.map (homOfLE (M.obj.nonvanishingLocus_le (x t))).op (x t)) =
          M.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (x t) := by rw [← ConcreteCategory.comp_apply, ← M.obj.presheaf.map_comp, ← op_comp]; congr 2
      have h2 : (𝟙_ Y.Modules).presheaf.map (eqToHom (hx_loc t).symm).op
            ((𝟙_ Y.Modules).presheaf.map (eqToHom (hx_loc t)).op (show Γ(𝟙_ Y.Modules, U t) from g.1)) = (show Γ(𝟙_ Y.Modules, U t) from g.1) := by
        rw [← ConcreteCategory.comp_apply, ← (𝟙_ Y.Modules).presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
          (𝟙_ Y.Modules).presheaf.map_id, ConcreteCategory.id_apply]
      rw [h1, h2]
    rw [h_map_tmul] at h_nat
    change K.obj.presheaf.map (homOfLE le_top : U t ⟶ ⊤).op (σ (Sum.inr (Sum.inr ⟨t, g⟩))) =
      eK_pow.hom.app (U t) ((λ_ (TauCeti.tensorPow M.obj d)).hom.app (U t) _) at h_nat
    rw [Scheme.Modules.leftUnitor_hom_app_tmulRight, Scheme.Modules.Hom.app_smul,
      ← Scheme.Modules.map_tensorPowSection (homOfLE le_top : U t ⟶ ⊤), ← h_nat_pow t] at h_nat; exact h_nat
  rcases exists_closedImmersion_of_separating_sections i ν hd_pos T' σ Sum.inl (fun p ↦ Sum.inr (Sum.inl p))
      G hG (fun q ↦ Sum.inr (Sum.inr q)) hσ_pow_loc hσ_coord_eq hσ_gen_eq with ⟨j, hj_closed, hj_snd, h_iso⟩
  exact ⟨T', inferInstance, d, hd_pos, j, hj_closed, hj_snd, h_iso⟩

/-- Corollary of `exists_closedImmersion_projSpace_of_isFinite_projSpace` into `Proj (Sym_O M)`
over `Spec (.of O)` together with `Y.IsProjectiveOver O`. -/
theorem exists_closedImmersion_projSym_of_isFinite_projSpace
    {O T : Type} [CommRing O] [IsNoetherianRing O] [Finite T] {X Y : Scheme.{0}} [Y.Over (Spec (.of O))]
    (i : X ⟶ New.ProjSpace T ⨯ Spec (.of O)) [IsClosedImmersion i] (ν : Y ⟶ X) [IsFinite ν]
    (hY : ν ≫ i ≫ Limits.prod.snd = Y ↘ Spec (.of O)) :
    ∃ (T' : Type) (_ : Finite T') (k : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T' →₀ O))),
      IsClosedImmersion k ∧ k ≫ TauCeti.SymmetricAlgebra.projToSpec O (T' →₀ O) = Y ↘ Spec (.of O) ∧ Y.IsProjectiveOver O := by
  obtain ⟨T', _, _, _, j, hj_closed, hj_snd, _⟩ := exists_closedImmersion_projSpace_of_isFinite_projSpace i ν
  obtain ⟨k, hk_closed, hk_spec⟩ := exists_closedImmersion_projSym_of_closed_in_projSpace_prod O T' j
  exact ⟨T', inferInstance, k, hk_closed, hk_spec.trans (hj_snd.trans hY),
    isProjectiveOver_of_closed_in_projSpace_prod O T' j (hj_snd.trans hY)⟩

end Lib.HilbertModularForms.Geometry.Engine
