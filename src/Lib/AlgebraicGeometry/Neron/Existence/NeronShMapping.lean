module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronShGlue
public import Lib.AlgebraicGeometry.Neron.Existence.NeronShIdentityChart
public import Lib.AlgebraicGeometry.Neron.Existence.NeronShMappingAux
public import TauCeti.AlgebraicGeometry.Neron.MappingProperty
public import TauCeti.AlgebraicGeometry.Neron.Model
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers
import Lib.AlgebraicGeometry.Neron.Existence.WeilExtension
import Lib.AlgebraicGeometry.Neron.Existence.WeilExtensionCodim1
import Mathlib.CategoryTheory.ExtremalEpi
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# The Néron Mapping Property for the Glued Group Scheme (BLR §4.4, §7.1)

Glues the generic-fibre chart and the local codimension-1 extensions from
`NeronShMappingAux` into an `S`-partial map `Y ⤏_R GD.N` defined on `Y_K` and all generic points
of `Y_s`, applies Weil's Extension Theorem (`exists_hom_of_codim1_grpObj`) to obtain a global
`R`-morphism `Y ⟶ GD.N`, and proves `TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing MonObj TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section MappingProperty

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TauCeti.IsStrictlyHenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

/-- The glued group scheme `GD.N` satisfies `TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty`
relative to `Spec.algebraMap R K`. -/
theorem neronMappingProperty_glued
    (S : StrictLawModelData R K A)
    {G : Over (Spec (.of R))} [GrpObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom]
    {eK : (Over.pullback (Spec.algebraMap R K)).obj G ≅ A.toOver} [IsMonHom eK.hom]
    [Finite (ComponentQuotient G eK)]
    (chart0 : S.X ⟶ G)
    (hchart0 : (Over.pullback (Spec.algebraMap R K)).map chart0 ≫ eK.hom = S.mark)
    (GD : GluedNeronGroupData G eK) :
    TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty (Spec.algebraMap R K) GD.N := by
  let : GrpObj GD.N := GD.grpObj
  let : Smooth GD.N.hom := GD.smooth
  let : IsSeparated GD.N.hom := GD.isSeparated
  let : IsMonHom GD.eN.hom := GD.isMonHom_eN
  let F := Over.pullback (Spec.algebraMap R K)
  refine ⟨fun Y hY ↦ ?_⟩
  have : Smooth Y.hom := hY
  have : Flat Y.hom := inferInstance
  refine ⟨fun f₁ f₂ hf ↦ overPullback_map_injective_of_flat_of_isSeparated hf, fun fK_target ↦ ?_⟩
  let fK : F.obj Y ⟶ A.toOver := fK_target ≫ GD.eN.hom
  have : IsOpenImmersion (TauCeti.genericFiberι R K Y.hom) :=
    TauCeti.isOpenImmersion_genericFiberι R K Y.hom
  let UK : Y.left.Opens := (TauCeti.genericFiberι R K Y.hom).opensRange
  let eK_Y := (TauCeti.genericFiberι R K Y.hom).isoOpensRange
  let hK_left : UK.toScheme ⟶ GD.N.left :=
    eK_Y.inv ≫ fK_target.left ≫ TauCeti.genericFiberι R K GD.N.hom
  have hhK_left : hK_left ≫ GD.N.hom = UK.ι ≫ Y.hom := by
    dsimp only [hK_left]
    have hw : fK_target.left ≫ (TauCeti.genericFiber R K GD.N.hom).hom =
        (TauCeti.genericFiber R K Y.hom).hom := Over.w fK_target
    rw [Category.assoc, Category.assoc, TauCeti.genericFiberι_toBase, reassoc_of% hw,
      ← TauCeti.genericFiberι_toBase, Scheme.Hom.isoOpensRange_inv_comp_assoc]
  let hK : Over.mk (UK.ι ≫ Y.hom) ⟶ GD.N := Over.homMk hK_left hhK_left
  have hhK_compat : F.map hK ≫ GD.eN.hom =
      F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y) ≫ fK := by
    have h1 : F.map hK = F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y) ≫ fK_target := by
      apply Over.OverMorphism.ext
      apply (cancel_mono (TauCeti.genericFiberι R K GD.N.hom)).mp
      have hf1 : (F.map hK).left ≫ TauCeti.genericFiberι R K GD.N.hom =
          TauCeti.genericFiberι R K (UK.ι ≫ Y.hom) ≫ hK_left := pullback.lift_fst _ _ _
      have hf2 : (F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y)).left ≫
            TauCeti.genericFiberι R K Y.hom =
          TauCeti.genericFiberι R K (UK.ι ≫ Y.hom) ≫ UK.ι := pullback.lift_fst _ _ _
      have he : (F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y)).left =
          TauCeti.genericFiberι R K (UK.ι ≫ Y.hom) ≫ eK_Y.inv := by
        apply (cancel_mono (TauCeti.genericFiberι R K Y.hom)).mp
        rw [hf2, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp]
      rw [hf1, Over.comp_left, Category.assoc, he, Category.assoc]
    rw [h1, Category.assoc]
  let I := Option { ηY : Y.left // IsGenericPointOfSpecialFiber Y.hom ηY }
  choose U_η hη_mem h_η hh_η using fun p : { ηY : Y.left // IsGenericPointOfSpecialFiber Y.hom ηY } ↦
    exists_local_extension_at_specialFiber_generic S chart0 hchart0 GD Y fK p.2
  let U : I → Y.left.Opens := Option.rec UK U_η
  let h : (i : I) → Over.mk ((U i).ι ≫ Y.hom) ⟶ GD.N := Option.rec hK h_η
  have hh : ∀ i, F.map (h i) ≫ GD.eN.hom =
      F.map (Over.homMk (U i).ι rfl : Over.mk ((U i).ι ≫ Y.hom) ⟶ Y) ≫ fK :=
    Option.rec hhK_compat hh_η
  let D : Y.left.Opens := ⨆ i, U i
  have hD_K : ∀ y : Y.left, Y.hom y ≠ closedPoint R → y ∈ D := fun y hy ↦ Opens.mem_iSup.mpr
    ⟨none, by change y ∈ Set.range (TauCeti.genericFiberι R K Y.hom)
              rwa [TauCeti.range_genericFiberι_of_isDiscreteValuationRing]⟩
  have hD_s : ∀ ηY : Y.left, IsGenericPointOfSpecialFiber Y.hom ηY → ηY ∈ D := fun ηY hηY ↦
    Opens.mem_iSup.mpr ⟨some ⟨ηY, hηY⟩, hη_mem _⟩
  let 𝒰 : D.toScheme.OpenCover :=
    { I₀ := I, X i := (U i).toScheme, f i := Y.left.homOfLE (le_iSup U i)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, inferInstance⟩
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
        exact ⟨i, ⟨x.val, hi⟩, Subtype.ext (by simp)⟩ }
  let hom : D.toScheme ⟶ GD.N.left := 𝒰.glueMorphisms (fun i ↦ (h i).left) fun i j ↦ by
    have hpb := isPullback_opens_inf_le (le_iSup U i) (le_iSup U j)
    rw [← cancel_epi hpb.isoPullback.hom, hpb.isoPullback_hom_fst_assoc,
      hpb.isoPullback_hom_snd_assoc]
    let Y_ij : Over (Spec (.of R)) := Over.mk ((U i ⊓ U j).ι ≫ Y.hom)
    have : Smooth Y_ij.hom := by dsimp only [Y_ij, Over.mk_hom]; infer_instance
    have : Flat Y_ij.hom := inferInstance
    let hi_res : Y_ij ⟶ Over.mk ((U i).ι ≫ Y.hom) :=
      Over.homMk (Y.left.homOfLE (inf_le_left : U i ⊓ U j ≤ U i))
        (by change Y.left.homOfLE _ ≫ ((U i).ι ≫ Y.hom) = _; rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
    let hj_res : Y_ij ⟶ Over.mk ((U j).ι ≫ Y.hom) :=
      Over.homMk (Y.left.homOfLE (inf_le_right : U i ⊓ U j ≤ U j))
        (by change Y.left.homOfLE _ ≫ ((U j).ι ≫ Y.hom) = _; rw [← Category.assoc, Scheme.homOfLE_ι]; rfl)
    have hcomp_i : hi_res ≫ Over.homMk (U i).ι rfl =
        (Over.homMk (U i ⊓ U j).ι rfl : Y_ij ⟶ Y) := by
      apply Over.OverMorphism.ext
      change Y.left.homOfLE (inf_le_left : U i ⊓ U j ≤ U i) ≫ (U i).ι = (U i ⊓ U j).ι
      exact Scheme.homOfLE_ι _ _
    have hcomp_j : hj_res ≫ Over.homMk (U j).ι rfl =
        (Over.homMk (U i ⊓ U j).ι rfl : Y_ij ⟶ Y) := by
      apply Over.OverMorphism.ext
      change Y.left.homOfLE (inf_le_right : U i ⊓ U j ≤ U j) ≫ (U j).ι = (U i ⊓ U j).ι
      exact Scheme.homOfLE_ι _ _
    have hgen : F.map (hi_res ≫ h i) = F.map (hj_res ≫ h j) := by
      apply (cancel_mono GD.eN.hom).mp
      rw [Functor.map_comp, Category.assoc, hh i, ← Category.assoc (F.map hi_res),
        ← Functor.map_comp, hcomp_i, Functor.map_comp, Category.assoc, hh j,
        ← Category.assoc (F.map hj_res), ← Functor.map_comp, hcomp_j]
    have h_eq : (hi_res ≫ h i).left = (hj_res ≫ h j).left :=
      congrArg Over.Hom.left (overPullback_map_injective_of_flat_of_isSeparated hgen)
    rw [Over.comp_left, Over.comp_left] at h_eq
    exact h_eq
  have hover : hom ≫ GD.N.hom = D.ι ≫ Y.hom := 𝒰.hom_ext _ _ fun i ↦ by
    dsimp only [hom]
    rw [𝒰.ι_glueMorphisms_assoc, Over.w (h i)]
    change (U i).ι ≫ Y.hom = Y.left.homOfLE (le_iSup U i) ≫ D.ι ≫ Y.hom
    rw [← Category.assoc, Scheme.homOfLE_ι]
  let φ : SPartialMap Y GD.N :=
    ⟨D, isSDense_of_contains_genericFiber_and_specialFiber_generics Y.hom D hD_K hD_s, hom, hover⟩
  obtain ⟨g, hg⟩ := exists_hom_of_codim1_grpObj (SRationalMap.mk φ)
    (fun y hy ↦ (SRationalMap.domain_le_domain (f := φ)) (hD_K y hy))
    (fun ηY hηY ↦ (SRationalMap.domain_le_domain (f := φ)) (hD_s ηY hηY))
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : TauCeti.AlgebraicGeometry.IsRegular Y.left :=
    ⟨fun x ↦ TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth Y.hom x⟩
  have : IsReduced Y.left := inferInstance
  have hagree_top := SPartialMap.restrict_eq_of_equiv (SRationalMap.mk_eq_iff.mp hg)
  have hUK_g : UK.ι ≫ g.left = hK_left := by
    have hle : UK ≤ (⊤ ⊓ D : Y.left.Opens) := le_inf le_top (le_iSup U none)
    have h1 := congrArg (Y.left.homOfLE hle ≫ ·) hagree_top
    change (Y.left.homOfLE hle ≫ Y.left.homOfLE (inf_le_left : ⊤ ⊓ D ≤ ⊤)) ≫
        (⊤ : Y.left.Opens).ι ≫ g.left =
      (Y.left.homOfLE hle ≫ Y.left.homOfLE (inf_le_right : ⊤ ⊓ D ≤ D)) ≫ hom at h1
    rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_homOfLE] at h1
    exact h1.trans (𝒰.ι_glueMorphisms (fun i ↦ (h i).left) _ none)
  have hUK_g_over : (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y) ≫ g = hK :=
    Over.OverMorphism.ext hUK_g
  let m_UK_left : (F.obj Y).left ⟶ (F.obj (Over.mk (UK.ι ≫ Y.hom))).left :=
    pullback.lift eK_Y.hom (pullback.snd Y.hom (Spec.algebraMap R K)) (by
      change eK_Y.hom ≫ UK.ι ≫ Y.hom =
        pullback.snd Y.hom (Spec.algebraMap R K) ≫ Spec.algebraMap R K
      rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      change pullback.fst Y.hom (Spec.algebraMap R K) ≫ Y.hom = _
      exact pullback.condition)
  have hm_UK_over : m_UK_left ≫ (F.obj (Over.mk (UK.ι ≫ Y.hom))).hom = (F.obj Y).hom :=
    pullback.lift_snd _ _ _
  let m_UK : F.obj Y ⟶ F.obj (Over.mk (UK.ι ≫ Y.hom)) := Over.homMk m_UK_left hm_UK_over
  have hm_UK_sec : m_UK ≫ F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y) =
      𝟙 (F.obj Y) := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have hf2 : (F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y)).left ≫
            pullback.fst Y.hom (Spec.algebraMap R K) =
          TauCeti.genericFiberι R K (UK.ι ≫ Y.hom) ≫ UK.ι := pullback.lift_fst _ _ _
      have hm_fst : m_UK_left ≫ TauCeti.genericFiberι R K (UK.ι ≫ Y.hom) = eK_Y.hom :=
        pullback.lift_fst _ _ _
      rw [Over.comp_left, Over.id_left, Category.id_comp, Category.assoc, hf2,
        ← Category.assoc]
      change (m_UK_left ≫ TauCeti.genericFiberι R K (UK.ι ≫ Y.hom)) ≫ UK.ι = _
      rw [hm_fst, Scheme.Hom.isoOpensRange_hom_ι]
    · rw [Over.comp_left, Category.assoc]
      change m_UK_left ≫ (F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y)).left ≫
          (F.obj Y).hom = _
      rw [Over.w, hm_UK_over, Over.id_left, Category.id_comp]; rfl
  refine ⟨g, ?_⟩
  have hUK_K : F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y) ≫ F.map g =
      F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y) ≫ fK_target := by
    apply (cancel_mono GD.eN.hom).mp
    rw [← Functor.map_comp, hUK_g_over, hhK_compat, Category.assoc]
  calc F.map g
    _ = (m_UK ≫ F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y)) ≫ F.map g := by
      rw [hm_UK_sec, Category.id_comp]
    _ = m_UK ≫ F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y) ≫ F.map g :=
      Category.assoc ..
    _ = (m_UK ≫ F.map (Over.homMk UK.ι rfl : Over.mk (UK.ι ≫ Y.hom) ⟶ Y)) ≫ fK_target := by
      rw [hUK_K, ← Category.assoc]
    _ = fK_target := by rw [hm_UK_sec, Category.id_comp]

end MappingProperty

end Lib.AlgebraicGeometry.Neron.Existence
