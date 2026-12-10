module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronAbelianCriterion
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Neron.MappingProperty
public import TauCeti.RingTheory.StrictHenselization.Algebra
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Fibers.SchematicDensity
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.CategoryTheory.EffectiveEpi.Descent
import TauCeti.RingTheory.StrictHenselization.DiscreteValuationRing

/-!
# Faithfully Flat Descent of Neron Mapping Property from Strict Henselization
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Neron
open Lib.HilbertModularForms.Geometry.Engine
open Lib.AlgebraicGeometry.Neron.Existence

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

/-- Descends `NeronMappingProperty` from the strict Henselization to a DVR `R` by faithfully flat descent. -/
lemma neronMappingProperty_of_strictHenselization
    {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (𝒜 : Over (Spec (.of R))) [GrpObj 𝒜] [Smooth 𝒜.hom] [IsSeparated 𝒜.hom]
    (hN_sh : let Ω := AlgebraicClosure (ResidueField R)
      letI : Algebra R Ω := Algebra.compHom Ω (algebraMap R (ResidueField R))
      NeronMappingProperty (Spec.algebraMap (TauCeti.StrictHenselization.algebra R Ω)
        (FractionRing (TauCeti.StrictHenselization.algebra R Ω)))
        ((Over.pullback (Spec.algebraMap R (TauCeti.StrictHenselization.algebra R Ω))).obj 𝒜)) :
    NeronMappingProperty (Spec.algebraMap R K) 𝒜 := by
  let Ω := AlgebraicClosure (ResidueField R)
  let : Algebra R Ω := Algebra.compHom Ω (algebraMap R (ResidueField R))
  have : IsLocalHom (algebraMap R Ω) := isLocalHom_algebraMap_algebraicClosure_residueField R
  let R_sh := TauCeti.StrictHenselization.algebra R Ω
  let K_sh : Type := FractionRing R_sh
  have : TauCeti.IsStrictlyHenselianLocalRing R_sh := isStrictlyHenselianLocalRing_strictHenselization R Ω
  have : Module.FaithfullyFlat R R_sh := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ_Ksh : IsUnit (algebraMap R K_sh π) := by
    rw [IsScalarTower.algebraMap_apply R R_sh K_sh]
    exact isUnit_iff_ne_zero.mpr fun h ↦ (TauCeti.StrictHenselization.irreducible_algebraMap R Ω hπ).ne_zero
      (IsFractionRing.injective R_sh K_sh (h.trans (map_zero _).symm))
  let : Algebra K K_sh := (fractionRingLiftOfUnit (K := K) hπ hπ_Ksh).toAlgebra
  have : IsScalarTower R K K_sh := .of_algebraMap_eq fun r ↦ (fractionRingLiftOfUnit_algebraMap hπ hπ_Ksh r).symm
  let p := Spec.algebraMap R R_sh
  let q := Spec.algebraMap K K_sh
  let j := Spec.algebraMap R K
  let j_sh := Spec.algebraMap R_sh K_sh
  let sKsh := specKshIsoSpecAway R Ω K_sh hπ
  have hsq : IsPullback j_sh q p j := by
    refine (isPullback_spec_away (K := K) R_sh hπ).flip.of_iso sKsh.symm (.refl _) (.refl _) (.refl _) ?_ ?_
      (by simp [p, Spec.algebraMap]) (by simp [j, Spec.algebraMap])
    · simpa [sKsh, j_sh] using (Iso.inv_comp_eq sKsh).mpr
        (specKshIsoSpecAway_hom_comp_specAlgebraMap R Ω K_sh hπ).symm |>.symm
    · simpa [sKsh, q] using (Iso.inv_comp_eq sKsh).mpr
        (specKshIsoSpecAway_hom_comp_kToAway R Ω K_sh K hπ).symm |>.symm
  let 𝒜_sh := (Over.pullback p).obj 𝒜
  refine ⟨fun Y hY ↦ ⟨fun _ _ h ↦ overPullback_map_injective_of_flat_of_isSeparated h, fun fK ↦ ?_⟩⟩
  let Y_sh := (Over.pullback p).obj Y
  have hY_sh : Smooth Y_sh.hom := by dsimp [Y_sh]; infer_instance
  let Φ := Over.pullbackPullbackIsoOfComm hsq.w
  let fK_sh : (Over.pullback j_sh).obj Y_sh ⟶ (Over.pullback j_sh).obj 𝒜_sh :=
    Φ.hom.app Y ≫ (Over.pullback q).map fK ≫ Φ.inv.app 𝒜
  obtain ⟨g_sh, hg_sh⟩ := hN_sh.surjective Y_sh hY_sh fK_sh
  have h_desc : pullback.mapSnd Y.hom p _ (pullback.fst p p) rfl ≫ g_sh.left ≫ pullback.fst 𝒜.hom p =
      pullback.mapSnd Y.hom p _ (pullback.snd p p) pullback.condition.symm ≫
        g_sh.left ≫ pullback.fst 𝒜.hom p := by
    let Z := pullback Y.hom (pullback.fst p p ≫ p)
    let toBase : Z ⟶ Spec (.of R) := pullback.snd Y.hom (pullback.fst p p ≫ p) ≫ pullback.fst p p ≫ p
    have : Flat p := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    have : Flat toBase := MorphismProperty.comp_mem _ _ _ inferInstance
      (MorphismProperty.comp_mem _ _ _ inferInstance inferInstance)
    have h_over (r : pullback p p ⟶ Spec (.of R_sh)) (hr : r ≫ p = pullback.fst p p ≫ p) :
        (pullback.mapSnd Y.hom p _ r hr ≫ g_sh.left ≫ pullback.fst 𝒜.hom p) ≫ 𝒜.hom = toBase := by
      rw [Category.assoc, Category.assoc, pullback.condition (f := 𝒜.hom) (g := p)]
      change pullback.mapSnd Y.hom p _ r hr ≫ (g_sh.left ≫ 𝒜_sh.hom) ≫ p = toBase
      rw [Over.w g_sh]; simp [Y_sh, toBase, hr]
    refine TauCeti.ext_of_genericFiberι_eq R K (IsFractionRing.injective R K) toBase 𝒜.hom
      ((h_over _ rfl).trans (h_over _ pullback.condition.symm).symm) ?_
    let Z_K := (TauCeti.genericFiber R K toBase).left
    let ιZ := TauCeti.genericFiberι R K toBase
    let fZ_K := (TauCeti.genericFiber R K toBase).hom
    have hιZ_base : ιZ ≫ pullback.snd Y.hom (pullback.fst p p ≫ p) ≫ pullback.fst p p ≫ p = fZ_K ≫ j := by
      simpa only [Category.assoc] using TauCeti.genericFiberι_toBase R K toBase
    have h_inv_fst : (Φ.inv.app 𝒜).left ≫ pullback.fst 𝒜_sh.hom j_sh ≫ pullback.fst 𝒜.hom p =
        pullback.fst ((Over.pullback j).obj 𝒜).hom q ≫ pullback.fst 𝒜.hom j := by
      dsimp only [𝒜_sh, Over.pullback_obj_hom]
      rw [← Over.pullbackPullbackIsoOfComm_hom_app_left_fst hsq.w 𝒜, ← Category.assoc, ← Over.comp_left,
        Iso.inv_hom_id_app]; simp
    have h_side (r : pullback p p ⟶ Spec (.of R_sh)) (hr : r ≫ p = pullback.fst p p ≫ p) :
        ιZ ≫ pullback.mapSnd Y.hom p _ r hr ≫ g_sh.left ≫ pullback.fst 𝒜.hom p =
          pullback.lift (ιZ ≫ pullback.fst Y.hom (pullback.fst p p ≫ p)) fZ_K (by
            rw [Category.assoc, pullback.condition (f := Y.hom)]; exact hιZ_base) ≫
            fK.left ≫ pullback.fst 𝒜.hom j := by
      let k := hsq.lift (ιZ ≫ pullback.snd Y.hom (pullback.fst p p ≫ p) ≫ r) fZ_K
        (by simpa only [Category.assoc, hr] using hιZ_base)
      let m : Z_K ⟶ ((Over.pullback j_sh).obj Y_sh).left :=
        pullback.lift (ιZ ≫ pullback.mapSnd Y.hom p _ r hr) k (by simp [k, Y_sh, hsq.lift_fst])
      have hm_fst : m ≫ pullback.fst Y_sh.hom j_sh = ιZ ≫ pullback.mapSnd Y.hom p _ r hr := pullback.lift_fst ..
      have hm_snd : m ≫ pullback.snd Y_sh.hom j_sh = k := pullback.lift_snd ..
      have h_eq : m ≫ (Φ.hom.app Y).left ≫ pullback.fst ((Over.pullback j).obj Y).hom q =
          pullback.lift (ιZ ≫ pullback.fst Y.hom (pullback.fst p p ≫ p)) fZ_K (by
            rw [Category.assoc, pullback.condition (f := Y.hom)]; exact hιZ_base) := by
        apply pullback.hom_ext
        · dsimp only [Y_sh, Over.pullback_obj_hom] at hm_fst ⊢
          rw [Category.assoc, Category.assoc, pullback.lift_fst,
            Over.pullbackPullbackIsoOfComm_hom_app_left_fst hsq.w Y, ← Category.assoc, hm_fst, Category.assoc]
          exact congrArg (ιZ ≫ ·) (pullback.mapSnd_fst ..)
        · dsimp only [Y_sh, Over.pullback_obj_hom] at hm_snd ⊢
          rw [Category.assoc, Category.assoc, pullback.lift_snd,
            pullback.condition (f := pullback.snd Y.hom j) (g := q),
            Over.pullbackPullbackIsoOfComm_hom_app_left_snd_assoc hsq.w Y, ← Category.assoc, hm_snd]
          exact hsq.lift_snd ..
      have hg_left : ((Over.pullback j_sh).map g_sh).left ≫ pullback.fst 𝒜_sh.hom j_sh =
          pullback.fst Y_sh.hom j_sh ≫ g_sh.left := pullback.lift_fst ..
      have hfK_left : ((Over.pullback q).map fK).left ≫ pullback.fst ((Over.pullback j).obj 𝒜).hom q =
          pullback.fst ((Over.pullback j).obj Y).hom q ≫ fK.left := pullback.lift_fst ..
      have h_g : m ≫ pullback.fst Y_sh.hom j_sh ≫ g_sh.left ≫ pullback.fst 𝒜.hom p =
          (m ≫ (Φ.hom.app Y).left ≫ pullback.fst ((Over.pullback j).obj Y).hom q) ≫
            fK.left ≫ pullback.fst 𝒜.hom j := by
        rw [← Category.assoc (pullback.fst Y_sh.hom j_sh), ← hg_left, Category.assoc, hg_sh]
        dsimp only [fK_sh]; simp only [Over.comp_left, Category.assoc, h_inv_fst]
        rw [← Category.assoc ((Over.pullback q).map fK).left, hfK_left, Category.assoc]
      rw [← Category.assoc ιZ, ← hm_fst, Category.assoc, h_g, h_eq]
    exact (h_side (pullback.fst p p) rfl).trans (h_side (pullback.snd p p) pullback.condition.symm).symm
  let g : Y ⟶ 𝒜 := TauCeti.descendHom p g_sh h_desc
  refine ⟨g, ?_⟩
  have : Flat ((Over.pullback j).obj Y).hom := by dsimp; infer_instance
  have : IsSeparated ((Over.pullback j).obj 𝒜).hom := by dsimp; infer_instance
  refine Over.OverMorphism.ext (TauCeti.ext_of_genericFiberι_eq K K_sh (RingHom.injective _)
    ((Over.pullback j).obj Y).hom ((Over.pullback j).obj 𝒜).hom
    ((Over.w ((Over.pullback j).map g)).trans (Over.w fK).symm) ?_)
  have hq_eq : (Over.pullback q).map ((Over.pullback j).map g) = (Over.pullback q).map fK := by
    have hnat : Φ.hom.app Y ≫ (Over.pullback q).map ((Over.pullback j).map g) =
        (Over.pullback j_sh).map ((Over.pullback p).map g) ≫ Φ.hom.app 𝒜 := (Φ.hom.naturality g).symm
    rw [← cancel_epi (Φ.hom.app Y), hnat, TauCeti.pullback_map_descendHom, hg_sh]
    simp only [fK_sh, Category.assoc, Iso.inv_hom_id_app]
    dsimp only [Functor.comp_obj]; rw [Category.comp_id]
  have hq_fst := congrArg (fun k : (Over.pullback q).obj ((Over.pullback j).obj Y) ⟶
      (Over.pullback q).obj ((Over.pullback j).obj 𝒜) ↦
      k.left ≫ pullback.fst ((Over.pullback j).obj 𝒜).hom q) hq_eq
  exact (pullback.lift_fst .. : ((Over.pullback q).map ((Over.pullback j).map g)).left ≫
      pullback.fst ((Over.pullback j).obj 𝒜).hom q = _).symm.trans
    (hq_fst.trans (pullback.lift_fst ..))

end Lib.HilbertModularForms.Geometry.Engine.Compactification
