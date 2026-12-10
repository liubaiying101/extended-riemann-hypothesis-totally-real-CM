module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2DescentAct
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundlePullback
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2DescentLaws
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Mumford
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2PullbackGrpIso
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
open scoped nonZeroDivisors NumberField MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma rmModuli2_d_act_MX
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (φ : (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U ≅
      (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U)
    (hφ_mon :
      letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
      letI : GrpObj ((Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U) :=
        ((Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).mapGrp.obj (Grp.mk Xsh.A_U)).grp
      letI : GrpObj ((Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U) :=
        ((Over.pullback (rmShiftedAct Xsh)).mapGrp.obj (Grp.mk Xsh.A_U)).grp
      IsMonHom φ.hom)
    (hφ_lb :
      let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
      let p₂ := rmShiftedAct Xsh
      let R := (rmShiftedTwoTorsion Xsh).carrier
      let A₁ := (Over.pullback p₁).obj Xsh.A_U
      let y_univ : 𝟙_ (Over R) ⟶ A₁ :=
        Over.homMk (pullback.lift (rmShiftedTwoTorsionι Xsh).left (𝟙 R)
          (by change (rmShiftedTwoTorsionι Xsh).left ≫ Xsh.A_U.hom = 𝟙 R ≫ p₁
              rw [Over.w, Category.id_comp]; rfl)) (pullback.lift_snd _ _ _)
      letI : GrpObj A₁ := ((rmShiftedAbelianScheme Xsh).baseChange p₁).grpObj
      let trans_y : A₁ ⟶ A₁ := lift (𝟙 A₁) (toUnit A₁ ≫ y_univ) ≫ μ[A₁]
      (Xsh.N_U.pull (pullback.fst Xsh.A_U.hom p₂)).pull φ.hom.left =
        (Xsh.N_U.pull (pullback.fst Xsh.A_U.hom p₁)).pull trans_y.left) :
    let π := rmModuli2π Xsh
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    let M_X : InvertibleSheaf Xsh.A_U.left :=
      (InvertibleSheaf.pullback (lift (𝟙 Xsh.A_U) (𝟙 Xsh.A_U)).left).obj
        (TauCeti.GroupScheme.mumfordLineBundle Xsh.A_U (lineBundleToInvertibleSheaf Xsh.N_U))
    Nonempty ((Scheme.Modules.pullback (rmModuli2_d_act Xsh φ)).obj M_X.obj ≅
      (Scheme.Modules.pullback (pullback.snd π (Xsh.A_U.hom ≫ π))).obj M_X.obj) := by
  dsimp only
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let R := (rmShiftedTwoTorsion Xsh).carrier
  let π := rmModuli2π Xsh
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  let A₁ := (Over.pullback p₁).obj Xsh.A_U
  let A₂ := (Over.pullback p₂).obj Xsh.A_U
  let _ : GrpObj A₁ := ((Over.pullback p₁).mapGrp.obj (Grp.mk Xsh.A_U)).grp
  let _ : GrpObj A₂ := ((Over.pullback p₂).mapGrp.obj (Grp.mk Xsh.A_U)).grp
  let q₁ : A₁.left ⟶ Xsh.A_U.left := pullback.fst Xsh.A_U.hom p₁
  let q₂ : A₂.left ⟶ Xsh.A_U.left := pullback.fst Xsh.A_U.hom p₂
  have : IsMonHom φ.hom := hφ_mon
  let G := Xsh.A_U
  let M_X : InvertibleSheaf G.left :=
    (InvertibleSheaf.pullback (lift (𝟙 G) (𝟙 G)).left).obj
      (TauCeti.GroupScheme.mumfordLineBundle G (lineBundleToInvertibleSheaf Xsh.N_U))
  have hM_eq : LineBundleClass.mk M_X =
      (lineBundleToClass Xsh.N_U) ^ 2 *
        (LineBundleClass.pullback (toUnit G ≫ η[G]).left (lineBundleToClass Xsh.N_U))⁻¹ ^ 2 :=
    rmShifted_mumford_diag_eq_sq Xsh
  let y_un : Over.mk p₁ ⟶ (rmShiftedTwoTorsion Xsh).toOver := Over.homMk (𝟙 R) rfl
  have h_tr := rmShifted_mumford_translate_twoTorsion Xsh p₁ y_un
  dsimp only at h_tr
  let N_T := LineBundleClass.pullback q₁ (lineBundleToClass Xsh.N_U)
  let y_A₁ : 𝟙_ (Over R) ⟶ A₁ := Over.homMk (pullback.lift (y_un.left ≫ (rmShiftedTwoTorsionι Xsh).left) (𝟙 R)
    (by change (y_un.left ≫ (rmShiftedTwoTorsionι Xsh).left) ≫ Xsh.A_U.hom = 𝟙 R ≫ p₁
        rw [Category.assoc, Over.w, Over.w, Category.id_comp]; rfl)) (pullback.lift_snd _ _ _)
  let trans_y₁ : A₁ ⟶ A₁ := lift (𝟙 A₁) (toUnit A₁ ≫ y_A₁) ≫ μ[A₁]
  have h_tr' : LineBundleClass.pullback trans_y₁.left N_T ^ 2 *
        (LineBundleClass.pullback (toUnit A₁ ≫ η[A₁]).left (LineBundleClass.pullback trans_y₁.left N_T))⁻¹ ^ 2 =
      N_T ^ 2 * (LineBundleClass.pullback (toUnit A₁ ≫ η[A₁]).left N_T)⁻¹ ^ 2 :=
    h_tr
  let N'_T := LineBundleClass.pullback (φ.hom.left ≫ q₂) (lineBundleToClass Xsh.N_U)
  have hNT'_eq : N'_T = LineBundleClass.pullback trans_y₁.left N_T := by
    have hyA₁_eq : y_A₁ = Over.homMk (pullback.lift (rmShiftedTwoTorsionι Xsh).left (𝟙 R)
        (by change (rmShiftedTwoTorsionι Xsh).left ≫ Xsh.A_U.hom = 𝟙 R ≫ p₁
            rw [Over.w, Category.id_comp]; rfl)) (pullback.lift_snd _ _ _) :=
      Over.OverMorphism.ext (pullback.hom_ext
        (by erw [pullback.lift_fst])
        (by dsimp only [y_A₁]; simp only [Over.homMk_left, pullback.lift_snd]))
    dsimp only [N'_T, N_T, trans_y₁]
    rw [hyA₁_eq, LineBundleClass.pullback_comp, ← lineBundleToClass_pull, ← lineBundleToClass_pull,
      LineBundle.pull_comp, LineBundle.pull_comp, hφ_lb]
    rfl
  have h_zero_q1 : (toUnit A₁ ≫ η[A₁]).left ≫ q₁ = q₁ ≫ (toUnit G ≫ η[G]).left := by
    simp only [Over.comp_left, Over.toUnit_left, Category.assoc]
    have hη1 : η[A₁].left ≫ q₁ = p₁ ≫ η[G].left := by
      have h := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst p₁ (Grp.mk Xsh.A_U) (𝟙_ (Over R))
      change (1 : 𝟙_ (Over R) ⟶ A₁).left ≫ q₁ = (𝟙_ (Over R)).hom ≫ p₁ ≫ (1 : 𝟙_ _ ⟶ Xsh.A_U).left at h
      simp only [Hom.one_def, Over.tensorUnit_hom, Over.comp_left, Over.toUnit_left] at h
      exact h
    rw [hη1]
    change (pullback.snd G.hom p₁ ≫ p₁) ≫ η[G].left = _
    rw [← pullback.condition, Category.assoc]
  have h_zero_q2 : (toUnit A₁ ≫ η[A₁]).left ≫ φ.hom.left ≫ q₂ =
      (φ.hom.left ≫ q₂) ≫ (toUnit G ≫ η[G]).left := by
    rw [← Category.assoc, ← Over.comp_left, Category.assoc, IsMonHom.one_hom,
      Over.comp_left, Category.assoc]
    have hη2 : η[A₂].left ≫ q₂ = p₂ ≫ η[G].left := by
      have h := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst p₂ (Grp.mk Xsh.A_U) (𝟙_ (Over R))
      change (1 : 𝟙_ (Over R) ⟶ A₂).left ≫ q₂ = (𝟙_ (Over R)).hom ≫ p₂ ≫ (1 : 𝟙_ _ ⟶ Xsh.A_U).left at h
      simp only [Hom.one_def, Over.tensorUnit_hom, Over.comp_left, Over.toUnit_left] at h
      exact h
    rw [hη2, Over.comp_left, Over.toUnit_left, Over.toUnit_left,
      Category.assoc φ.hom.left q₂ (G.hom ≫ _), ← Category.assoc q₂ G.hom,
      show q₂ ≫ G.hom = pullback.snd G.hom p₂ ≫ p₂ from pullback.condition,
      Category.assoc, ← Category.assoc φ.hom.left]
    change _ = (φ.hom.left ≫ A₂.hom) ≫ p₂ ≫ η[G].left
    rw [Over.w φ.hom]
  have h_class_A1 : LineBundleClass.pullback (φ.hom.left ≫ q₂) (LineBundleClass.mk M_X) =
      LineBundleClass.pullback q₁ (LineBundleClass.mk M_X) := by
    rw [hM_eq]
    simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_comp]
    rw [← h_zero_q1, ← h_zero_q2,
      ← LineBundleClass.pullback_comp (Hom.left (toUnit A₁ ≫ η[A₁])) (Hom.left φ.hom ≫ q₂),
      ← LineBundleClass.pullback_comp (Hom.left (toUnit A₁ ≫ η[A₁])) q₁]
    change N'_T ^ 2 * (LineBundleClass.pullback (toUnit A₁ ≫ η[A₁]).left N'_T)⁻¹ ^ 2 =
      N_T ^ 2 * (LineBundleClass.pullback (toUnit A₁ ≫ η[A₁]).left N_T)⁻¹ ^ 2
    rw [hNT'_eq]
    exact h_tr'
  have h_class_act : LineBundleClass.pullback (rmModuli2_d_act Xsh φ) (LineBundleClass.mk M_X) =
      LineBundleClass.pullback (pullback.snd π (Xsh.A_U.hom ≫ π)) (LineBundleClass.mk M_X) := by
    have hd_eq : rmModuli2_d_act Xsh φ = (rmModuli2_isoA2 Xsh).hom ≫ φ.inv.left ≫ q₁ := rfl
    have hsnd_eq : pullback.snd π (Xsh.A_U.hom ≫ π) = (rmModuli2_isoA2 Xsh).hom ≫ q₂ :=
      (rmModuli2_isoA2_hom_fst Xsh).symm
    have hinv_q : LineBundleClass.pullback (φ.inv.left ≫ q₁) (LineBundleClass.mk M_X) =
        LineBundleClass.pullback q₂ (LineBundleClass.mk M_X) := by
      rw [← LineBundleClass.pullback_comp, ← h_class_A1, LineBundleClass.pullback_comp,
        show φ.inv.left ≫ φ.hom.left ≫ q₂ = q₂ by
          rw [← Category.assoc, ← Over.comp_left, φ.inv_hom_id, Over.id_left, Category.id_comp]]
    rw [hd_eq, ← LineBundleClass.pullback_comp, hinv_q, LineBundleClass.pullback_comp, ← hsnd_eq]
  rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff] at h_class_act
  exact h_class_act.elim fun eM ↦
    ⟨(eqToIso (InvertibleSheaf.pullback_obj_obj (rmModuli2_d_act Xsh φ) M_X)).symm ≪≫ eM ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj (pullback.snd π (Xsh.A_U.hom ≫ π)) M_X)⟩

lemma exists_rmModuli2_descentDatum
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    let π := rmModuli2π Xsh
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    ∃ D : TauCeti.DescentDatum π Xsh.A_U,
      (pullback.lift (pullback.fst π π) (pullback.snd π π ≫ η[Xsh.A_U].left)
          (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp)) ≫ D.act =
        pullback.fst π π ≫ η[Xsh.A_U].left) ∧
      (∀ (T : Scheme.{0}) (s : T ⟶ Xsh.U_sh.toScheme) (a b : T ⟶ Xsh.A_U.left)
          (ha : s ≫ π = a ≫ Xsh.A_U.hom ≫ π) (hb : a ≫ Xsh.A_U.hom = b ≫ Xsh.A_U.hom),
        let sa := pullback.lift s a ha ≫ D.act
        let sb := pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ D.act
        pullback.lift s (pullback.lift a b hb ≫ μ[Xsh.A_U].left)
            (by
              rw [Category.assoc, Over.w_assoc]
              change s ≫ π =
                (pullback.lift a b hb ≫ pullback.fst Xsh.A_U.hom Xsh.A_U.hom) ≫
                  Xsh.A_U.hom ≫ π
              rw [pullback.lift_fst, ha]) ≫ D.act =
          pullback.lift sa sb (by simp [sa, sb]) ≫ μ[Xsh.A_U].left) ∧
      (∀ d : 𝓞 F,
        pullback.map π (Xsh.A_U.hom ≫ π) π (Xsh.A_U.hom ≫ π) (𝟙 _) (d • 𝟙 Xsh.A_U).left (𝟙 _)
            (by simp) (by simp) ≫ D.act =
          D.act ≫ (d • 𝟙 Xsh.A_U).left) ∧
      (let M_X : InvertibleSheaf Xsh.A_U.left :=
         (InvertibleSheaf.pullback (lift (𝟙 Xsh.A_U) (𝟙 Xsh.A_U)).left).obj
           (TauCeti.GroupScheme.mumfordLineBundle Xsh.A_U (lineBundleToInvertibleSheaf Xsh.N_U))
       Nonempty ((Scheme.Modules.pullback D.act).obj M_X.obj ≅
         (Scheme.Modules.pullback (pullback.snd π (Xsh.A_U.hom ≫ π))).obj M_X.obj)) := by
  dsimp only
  obtain ⟨φ, hφ_mon, hφ_smul, hφ_lb, hφ_pts⟩ := exists_rmShifted_pb_grpIso Xsh
  let D : TauCeti.DescentDatum (rmModuli2π Xsh) Xsh.A_U :=
    { act := rmModuli2_d_act Xsh φ
      act_hom := rmModuli2_d_act_hom Xsh φ
      lift_act := rmModuli2_d_act_lift_act Xsh φ hφ_pts
      act_assoc := rmModuli2_d_act_assoc Xsh φ hφ_pts }
  exact ⟨D, rmModuli2_d_act_one Xsh φ hφ_mon, rmModuli2_d_act_mul Xsh φ hφ_mon,
    rmModuli2_d_act_smul Xsh φ hφ_smul, rmModuli2_d_act_MX Xsh φ hφ_mon hφ_lb⟩


end Lib.HilbertModularForms.Geometry.Engine
