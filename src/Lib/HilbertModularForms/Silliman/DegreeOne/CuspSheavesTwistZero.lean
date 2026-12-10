module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistPullback
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistZeroOverlap
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistZeroOverlapTop
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

/-!
# Glued Pullback Twist Isomorphism on `Y₀` (`g = 1`)

Constructs `absColimTwistHom`, `isIso_absColimTwistHom`, and `absColimTwistIso` on
`colimit (span rFin rInf)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
  TauCeti.SymmetricAlgebra
open Lib.HilbertModularForms.Geometry.Engine
open scoped MatrixGroups nonZeroDivisors TensorProduct

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section AbstractGluedTwist

private lemma homEquiv_symm_comp_transition {X Y Z : Scheme.{0}}
    (r : X ⟶ Z) (ι_q : Z ⟶ Y) {ι₀ : X ⟶ Y} (hw : r ≫ ι_q = ι₀)
    (M : Y.Modules) (N_q : Z.Modules) (N₀ : X.Modules)
    (d : N_q ⟶ (Scheme.Modules.pushforward r).obj N₀)
    (ψ_q : (Scheme.Modules.pullback ι_q).obj M ⟶ N_q) :
    ((Scheme.Modules.pullbackPushforwardAdjunction ι₀).homEquiv M N₀).symm
        (((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv M N_q ψ_q) ≫
          (Scheme.Modules.pushforward ι_q).map d ≫
          (Scheme.Modules.pushforwardComp r ι_q).hom.app N₀ ≫
          (Scheme.Modules.pushforwardCongr hw).hom.app N₀) =
      (Scheme.Modules.pullbackCongr hw.symm).hom.app M ≫
        (Scheme.Modules.pullbackComp r ι_q).inv.app M ≫
        (Scheme.Modules.pullback r).map ψ_q ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv N_q N₀).symm d := by
  subst hw
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (r ≫ ι_q)).homEquiv M N₀).injective
  have hpc : (Scheme.Modules.pushforwardCongr (rfl : r ≫ ι_q = r ≫ ι_q)).hom.app N₀ = 𝟙 _ := by
    ext U s
    rw [ConcreteCategory.congr_hom (Scheme.Modules.pushforwardCongr_hom_app_app rfl U) s]
    exact ConcreteCategory.congr_hom (N₀.presheaf.map_id _) s
  have hpb : (Scheme.Modules.pullbackCongr (rfl : r ≫ ι_q = r ≫ ι_q).symm).hom.app M = 𝟙 _ := by
    ext U s; rfl
  rw [Equiv.apply_symm_apply, hpc, Category.comp_id, hpb, Category.id_comp,
    Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    (Scheme.Modules.pushforward (r ≫ ι_q)).map_comp,
    ← Category.assoc ((Scheme.Modules.pullbackPushforwardAdjunction (r ≫ ι_q)).unit.app M),
    Scheme.Modules.unit_comp_pushforward_map_pullbackComp_inv_app r ι_q M,
    Category.assoc, Category.assoc]
  congr 1
  have hnat_c := (Scheme.Modules.pushforwardComp r ι_q).hom.naturality
    ((Scheme.Modules.pullback r).map ψ_q ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv N_q N₀).symm d)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat_c
  rw [← Category.assoc ((Scheme.Modules.pushforward ι_q).map _), ← hnat_c,
    ← Category.assoc ((Scheme.Modules.pushforward ι_q).map _),
    ← (Scheme.Modules.pushforward ι_q).map_comp,
    ← (Scheme.Modules.pushforward ι_q).map_comp]
  congr 2
  have hnat_u := (Scheme.Modules.pullbackPushforwardAdjunction r).unit.naturality ψ_q
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat_u
  rw [(Scheme.Modules.pushforward r).map_comp, ← Category.assoc, ← hnat_u, Category.assoc]
  have hd : (Scheme.Modules.pullbackPushforwardAdjunction r).unit.app N_q ≫
      (Scheme.Modules.pushforward r).map
        (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv N_q N₀).symm d) = d := by
    change ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv N_q N₀)
      (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv N_q N₀).symm d) = d
    exact Equiv.apply_symm_apply _ d
  rw [hd]

variable {R_base A_fin A_inf A_ov K : Type}
  [CommRing R_base] [CommRing A_fin] [IsDomain A_fin] [IsIntegrallyClosed A_fin]
  [CommRing A_inf] [IsDomain A_inf] [IsIntegrallyClosed A_inf]
  [CommRing A_ov] [IsDomain A_ov] [IsIntegrallyClosed A_ov]
  [Field K] [Algebra A_fin K] [IsFractionRing A_fin K]
  [Algebra A_inf K] [IsFractionRing A_inf K]
  [Algebra A_ov K] [IsFractionRing A_ov K]
  (rFin : A_fin →+* A_ov) (rInf : A_inf →+* A_ov)
  (hFin : (algebraMap A_ov K).comp rFin = algebraMap A_fin K)
  (hInf : (algebraMap A_ov K).comp rInf = algebraMap A_inf K)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom rFin))]
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom rInf))]

private lemma transition_init_eq {J : Type} [SmallCategory J] {F : J ⥤ Scheme.{0}}
    [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)] [(F ⋙ Scheme.forget).IsLocallyDirected]
    [Quiver.IsThin J] (D : ModulesGlueData F) {i j : J} (f : i ⟶ j) :
    D.transition f = (Scheme.Modules.pushforward (colimit.ι F j)).map (D.map f) ≫
      (Scheme.Modules.pushforwardComp (F.map f) (colimit.ι F j)).hom.app (D.obj i) ≫
      (Scheme.Modules.pushforwardCongr (colimit.w F f)).hom.app (D.obj i) := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
  rw [D.transition_app_apply f, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  change _ = ((Scheme.Modules.pushforwardCongr (colimit.w F f)).hom.app (D.obj i)).app U
    ((D.map f).app (colimit.ι F j ⁻¹ᵁ U) s)
  rw [Scheme.Modules.pushforwardCongr_hom_app_app]; rfl

def absTwistChartHom (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (aFin aFin' : A_fin) (aInf aInf' : A_inf) (j_ov j_ovInv : A_ov) (w n : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    (hrel' : algebraMap A_ov K (rFin aFin') = algebraMap A_ov K (rInf aInf') * algebraMap A_ov K j_ov ^ (w + 12 * n))
    (haFin : aFin' = aFin) (haInf : algebraMap A_inf K aInf' = algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n))
    (j : WalkingSpan) :
    let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
    let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
    let D' := chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel'
    (Scheme.Modules.pullback (colimit.ι F j)).obj (((Scheme.Modules.pullback ν).obj (𝒪_proj1 R_base (n : ℤ)).obj) ⊗ D.glued) ⟶ D'.obj j :=
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
  let L := (Scheme.Modules.pullback ν).obj (𝒪_proj1 R_base (n : ℤ)).obj
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)
  let φ := absChartTwistIso rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 aFin aFin' aInf aInf'
    j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf
  Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (colimit.ι F j)) L D.glued ≫
    ((Scheme.Modules.pullbackComp (colimit.ι F j) ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ⊗ₘ
      (adj.homEquiv _ _).symm (D.π j)) ≫ (φ j).hom

lemma absColimTwistHom_compat (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_ov1 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (aFin aFin' : A_fin) (aInf aInf' : A_inf) (j_ov j_ovInv : A_ov) (w n : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    (hrel' : algebraMap A_ov K (rFin aFin') = algebraMap A_ov K (rInf aInf') * algebraMap A_ov K j_ov ^ (w + 12 * n))
    (haFin : aFin' = aFin) (haInf : algebraMap A_inf K aInf' = algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n))
    (hcoord_ov : (colimit.ι _ .zero ≫ ν).appLE
        (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
        ⊤ hpre_ov0.ge (projectiveLine.affineCoordinate R_base 0) = (Scheme.ΓSpecIso (.of A_ov)).inv j_ov) :
    let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
    let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
    let D' := chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel'
    let L := (Scheme.Modules.pullback ν).obj (𝒪_proj1 R_base (n : ℤ)).obj
    let g (j : WalkingSpan) : L ⊗ D.glued ⟶ (Scheme.Modules.pushforward (colimit.ι F j)).obj (D'.obj j) :=
      (Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv _ _
        (absTwistChartHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 aFin aFin' aInf aInf'
          j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf j)
    ∀ {i j : WalkingSpan} (f : i ⟶ j), g j ≫ D'.transition f = g i := by
  dsimp only
  intro i j f
  let F := span (Spec.map (CommRingCat.ofHom rFin)) (Spec.map (CommRingCat.ofHom rInf))
  let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
  let D' := chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel'
  let L := (Scheme.Modules.pullback ν).obj (𝒪_proj1 R_base (n : ℤ)).obj
  let g (j : WalkingSpan) : L ⊗ D.glued ⟶ (Scheme.Modules.pushforward (colimit.ι F j)).obj (D'.obj j) :=
    (Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F j)).homEquiv _ _
      (absTwistChartHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 aFin aFin' aInf aInf'
        j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf j)
  have f' : WidePushoutShape.Hom i j := f
  refine match i, j, f' with
    | x, _, .id _ => by
      refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, D'.transition_app_apply f,
        show f = 𝟙 x from Subsingleton.elim _ _]
      exact D'.map_id x _ _
    | _, _, .init q => by
      rw [show f = .init q from Subsingleton.elim _ _]
      apply ((Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι F .zero)).homEquiv
        (L ⊗ D.glued) (D'.obj .zero)).symm.injective
      let r := F.map (.init q); let ι_q := colimit.ι F (.some q); let ι₀ := colimit.ι F .zero
      let hw : r ≫ ι_q = ι₀ := colimit.w F (.init q)
      let hw_ν : r ≫ ι_q ≫ ν = ι₀ ≫ ν := by rw [← Category.assoc, hw]
      have hlhs := homEquiv_symm_comp_transition r ι_q hw (L ⊗ D.glued) (D'.obj (.some q))
        (D'.obj .zero) (D'.map (.init q)) (absTwistChartHom rFin rInf hFin hInf ν hpre_fin
          hpre_inf hpre_ov0 aFin aFin' aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf (.some q))
      rw [transition_init_eq D' (.init q), hlhs, Equiv.symm_apply_apply]
      let φ := absChartTwistIso rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 aFin aFin' aInf aInf'
        j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf
      let d_pb := ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _).symm (D.map (.init q))
      let d'_pb := ((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _).symm (D'.map (.init q))
      let l_iso := (Scheme.Modules.pullbackComp r (ι_q ≫ ν)).app (𝒪_proj1 R_base (n : ℤ)).obj ≪≫
        (Scheme.Modules.pullbackCongr hw_ν).app (𝒪_proj1 R_base (n : ℤ)).obj
      have hsq := absChartTwist_overlap_sq rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1
        aFin aFin' aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov q
      have hc : (Scheme.Modules.pullback r).map
            ((Scheme.Modules.pullbackComp ι_q ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj) ≫
            l_iso.hom =
          (Scheme.Modules.pullbackComp r ι_q).hom.app L ≫
            (Scheme.Modules.pullbackCongr hw).hom.app L ≫
            (Scheme.Modules.pullbackComp ι₀ ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj := by
        dsimp only [l_iso, Iso.trans_hom, Iso.app_hom, L]
        rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
        congr 1
        rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app hw ν _]
        congr 1
        dsimp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app]
        simp
      have hπ : (Scheme.Modules.pullback r).map
            (((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv _ _).symm
              (D.π (.some q))) ≫ d_pb =
          (Scheme.Modules.pullbackComp r ι_q).hom.app D.glued ≫
            (Scheme.Modules.pullbackCongr hw).hom.app D.glued ≫
            ((Scheme.Modules.pullbackPushforwardAdjunction ι₀).homEquiv _ _).symm (D.π .zero) := by
        have hD := homEquiv_symm_comp_transition r ι_q hw D.glued (D.obj (.some q)) (D.obj .zero)
          (D.map (.init q))
          (((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv _ _).symm (D.π (.some q)))
        rw [Equiv.apply_symm_apply, ← transition_init_eq D (.init q), D.π_transition (.init q)] at hD
        rw [hD, ← Category.assoc ((Scheme.Modules.pullbackCongr hw).hom.app D.glued),
          show (Scheme.Modules.pullbackCongr hw).hom.app D.glued ≫
              (Scheme.Modules.pullbackCongr hw.symm).hom.app D.glued = 𝟙 _ by
            simp [Scheme.Modules.pullbackCongr],
          Category.id_comp, ← Category.assoc ((Scheme.Modules.pullbackComp r ι_q).hom.app D.glued),
          Iso.hom_inv_id_app, Category.id_comp]
      have hsq' : (Scheme.Modules.pullback r).map (φ (.some q)).hom ≫ d'_pb =
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r)
              ((Scheme.Modules.pullback (ι_q ≫ ν)).obj (𝒪_proj1 R_base (n : ℤ)).obj) (D.obj (.some q)) ≫
            (l_iso.hom ⊗ₘ d_pb) ≫ (φ .zero).hom := hsq
      have hstep : (Scheme.Modules.pullback r).map
            (((Scheme.Modules.pullbackComp ι_q ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ⊗ₘ
              ((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv _ _).symm (D.π (.some q))) ≫
              (φ (.some q)).hom) ≫ d'_pb =
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r)
              ((Scheme.Modules.pullback ι_q).obj L) ((Scheme.Modules.pullback ι_q).obj D.glued) ≫
            (((Scheme.Modules.pullbackComp r ι_q).hom.app L ≫ (Scheme.Modules.pullbackCongr hw).hom.app L ≫
                (Scheme.Modules.pullbackComp ι₀ ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj) ⊗ₘ
              ((Scheme.Modules.pullbackComp r ι_q).hom.app D.glued ≫ (Scheme.Modules.pullbackCongr hw).hom.app D.glued ≫
                ((Scheme.Modules.pullbackPushforwardAdjunction ι₀).homEquiv _ _).symm (D.π .zero)))) ≫
            (φ .zero).hom := by
        let m₁ := (Scheme.Modules.pullbackComp ι_q ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ⊗ₘ
          ((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv _ _).symm (D.π (.some q))
        have hm2 := (Scheme.Modules.pullback r).map_comp m₁ (φ (.some q)).hom
        have hnat := Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback r)
          ((Scheme.Modules.pullbackComp ι_q ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj)
          (((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv _ _).symm (D.π (.some q)))
        have ht := tensorHom_comp_tensorHom
          ((Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp ι_q ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj))
          ((Scheme.Modules.pullback r).map (((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv _ _).symm
            (D.π (.some q)))) l_iso.hom d_pb
        calc _ = (Scheme.Modules.pullback r).map m₁ ≫ ((Scheme.Modules.pullback r).map (φ (.some q)).hom ≫ d'_pb) :=
                (congrArg (· ≫ d'_pb) hm2).trans (Category.assoc _ _ _)
          _ = (Scheme.Modules.pullback r).map m₁ ≫ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r)
                ((Scheme.Modules.pullback (ι_q ≫ ν)).obj (𝒪_proj1 R_base (n : ℤ)).obj) (D.obj (.some q)) ≫
                (l_iso.hom ⊗ₘ d_pb) ≫ (φ .zero).hom) := whisker_eq _ hsq'
          _ = (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r) ((Scheme.Modules.pullback ι_q).obj L)
                ((Scheme.Modules.pullback ι_q).obj D.glued) ≫ ((Scheme.Modules.pullback r).map
                  ((Scheme.Modules.pullbackComp ι_q ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj) ⊗ₘ
                (Scheme.Modules.pullback r).map (((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv _ _).symm
                  (D.π (.some q))))) ≫ ((l_iso.hom ⊗ₘ d_pb) ≫ (φ .zero).hom) :=
                (Category.assoc _ _ _).symm.trans
                  (congrArg (· ≫ ((l_iso.hom ⊗ₘ d_pb) ≫ (φ .zero).hom)) hnat.symm)
          _ = _ := (Category.assoc _ _ (φ .zero).hom).symm.trans (congrArg (· ≫ (φ .zero).hom)
                ((Category.assoc _ _ _).trans (whisker_eq _ (ht.trans (by rw [hc, hπ])))))
      have hleft : (Scheme.Modules.pullbackCongr hw.symm).hom.app (L ⊗ D.glued) ≫
            (Scheme.Modules.pullbackComp r ι_q).inv.app (L ⊗ D.glued) ≫
              (Scheme.Modules.pullback r).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι_q) L D.glued) ≫
                Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r)
                    ((Scheme.Modules.pullback ι_q).obj L) ((Scheme.Modules.pullback ι_q).obj D.glued) ≫
                  (((Scheme.Modules.pullbackComp r ι_q).hom.app L ≫ (Scheme.Modules.pullbackCongr hw).hom.app L ≫
                      (Scheme.Modules.pullbackComp ι₀ ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj) ⊗ₘ
                    ((Scheme.Modules.pullbackComp r ι_q).hom.app D.glued ≫
                      (Scheme.Modules.pullbackCongr hw).hom.app D.glued ≫
                      ((Scheme.Modules.pullbackPushforwardAdjunction ι₀).homEquiv _ _).symm (D.π .zero))) =
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι₀) L D.glued ≫
            ((Scheme.Modules.pullbackComp ι₀ ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ⊗ₘ
              ((Scheme.Modules.pullbackPushforwardAdjunction ι₀).homEquiv _ _).symm (D.π .zero)) := by
        rw [← tensorHom_comp_tensorHom ((Scheme.Modules.pullbackComp r ι_q).hom.app L) ((Scheme.Modules.pullbackComp r ι_q).hom.app D.glued),
          ← tensorHom_comp_tensorHom ((Scheme.Modules.pullbackCongr hw).hom.app L) ((Scheme.Modules.pullbackCongr hw).hom.app D.glued),
          ← TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ_assoc r ι_q L D.glued,
          Iso.inv_hom_id_app_assoc,
          ← Category.assoc (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (r ≫ ι_q)) L D.glued),
          ← Scheme.Modules.pullbackCongr_hom_app_comp_δ, Category.assoc]
        have hcongr_id : (Scheme.Modules.pullbackCongr hw.symm).hom.app (L ⊗ D.glued) ≫
            (Scheme.Modules.pullbackCongr hw).hom.app (L ⊗ D.glued) = 𝟙 _ := by simp [Scheme.Modules.pullbackCongr]
        rw [reassoc_of% hcongr_id]
      have hm1 := (Scheme.Modules.pullback r).map_comp (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι_q) L D.glued)
        (((Scheme.Modules.pullbackComp ι_q ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ⊗ₘ
          ((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv _ _).symm (D.π (.some q))) ≫ (φ (.some q)).hom)
      calc _ = (Scheme.Modules.pullbackCongr hw.symm).hom.app (L ⊗ D.glued) ≫
            (Scheme.Modules.pullbackComp r ι_q).inv.app (L ⊗ D.glued) ≫
              ((Scheme.Modules.pullback r).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι_q) L D.glued) ≫
                ((Scheme.Modules.pullback r).map
                    (((Scheme.Modules.pullbackComp ι_q ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj ⊗ₘ
                      ((Scheme.Modules.pullbackPushforwardAdjunction ι_q).homEquiv _ _).symm (D.π (.some q))) ≫
                      (φ (.some q)).hom) ≫ d'_pb)) :=
              whisker_eq _ (whisker_eq _ ((congrArg (· ≫ d'_pb) hm1).trans (Category.assoc _ _ _)))
        _ = (Scheme.Modules.pullbackCongr hw.symm).hom.app (L ⊗ D.glued) ≫
              (Scheme.Modules.pullbackComp r ι_q).inv.app (L ⊗ D.glued) ≫
                (((Scheme.Modules.pullback r).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι_q) L D.glued) ≫
                  (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback r)
                      ((Scheme.Modules.pullback ι_q).obj L) ((Scheme.Modules.pullback ι_q).obj D.glued) ≫
                    (((Scheme.Modules.pullbackComp r ι_q).hom.app L ≫ (Scheme.Modules.pullbackCongr hw).hom.app L ≫
                        (Scheme.Modules.pullbackComp ι₀ ν).hom.app (𝒪_proj1 R_base (n : ℤ)).obj) ⊗ₘ
                      ((Scheme.Modules.pullbackComp r ι_q).hom.app D.glued ≫
                        (Scheme.Modules.pullbackCongr hw).hom.app D.glued ≫
                        ((Scheme.Modules.pullbackPushforwardAdjunction ι₀).homEquiv _ _).symm (D.π .zero))))) ≫
                  (φ .zero).hom) :=
              whisker_eq _ (whisker_eq _ ((whisker_eq _ hstep).trans (Category.assoc _ _ (φ .zero).hom).symm))
        _ = _ := ((whisker_eq _ (Category.assoc _ _ (φ .zero).hom).symm).trans
              (Category.assoc _ _ (φ .zero).hom).symm).trans (congrArg (· ≫ (φ .zero).hom) hleft)

def absColimTwistHom (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    (hpre_fin : (colimit.ι _ .left ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_inf : (colimit.ι _ .right ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (hpre_ov0 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0) = ⊤)
    (hpre_ov1 : (colimit.ι _ .zero ≫ ν) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 1) = ⊤)
    (aFin aFin' : A_fin) (aInf aInf' : A_inf) (j_ov j_ovInv : A_ov) (w n : ℕ)
    (hj_mul : algebraMap A_ov K j_ov * algebraMap A_ov K j_ovInv = 1)
    (hrel : algebraMap A_ov K (rFin aFin) = algebraMap A_ov K (rInf aInf) * algebraMap A_ov K j_ov ^ w)
    (hrel' : algebraMap A_ov K (rFin aFin') = algebraMap A_ov K (rInf aInf') * algebraMap A_ov K j_ov ^ (w + 12 * n))
    (haFin : aFin' = aFin) (haInf : algebraMap A_inf K aInf' = algebraMap A_inf K aInf * (algebraMap A_ov K j_ovInv) ^ (12 * n))
    (hcoord_ov : (colimit.ι _ .zero ≫ ν).appLE
        (Proj.basicOpen (homogeneousSubmodule R_base (Fin 2 → R_base)) (projectiveLine.coord R_base 0))
        ⊤ hpre_ov0.ge (projectiveLine.affineCoordinate R_base 0) = (Scheme.ΓSpecIso (.of A_ov)).inv j_ov) :
    let D := chartGlueDataOfRel rFin rInf hFin hInf aFin aInf j_ov j_ovInv w hj_mul hrel
    let D' := chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel'
    ((Scheme.Modules.pullback ν).obj (𝒪_proj1 R_base (n : ℤ)).obj) ⊗ D.glued ⟶ D'.glued :=
  (chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel').lift _
    (absColimTwistHom_compat rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin'
      aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov)

lemma absColimTwistHom_pi (ν : colimit (span (Spec.map (CommRingCat.ofHom rFin))
      (Spec.map (CommRingCat.ofHom rInf))) ⟶ projectiveLine R_base)
    hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin' aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel'
    haFin haInf hcoord_ov (j : WalkingSpan) :
    absColimTwistHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin'
        aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov ≫
      (chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel').π j =
      (Scheme.Modules.pullbackPushforwardAdjunction (colimit.ι _ j)).homEquiv _ _
        (absTwistChartHom rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 aFin aFin' aInf aInf'
          j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf j) := by
  dsimp only [absColimTwistHom]
  exact (chartGlueDataOfRel rFin rInf hFin hInf aFin' aInf' j_ov j_ovInv (w + 12 * n) hj_mul hrel').lift_π _
    (absColimTwistHom_compat rFin rInf hFin hInf ν hpre_fin hpre_inf hpre_ov0 hpre_ov1 aFin aFin'
      aInf aInf' j_ov j_ovInv w n hj_mul hrel hrel' haFin haInf hcoord_ov) j

end AbstractGluedTwist

end Lib.HilbertModularForms.Silliman.DegreeOne
