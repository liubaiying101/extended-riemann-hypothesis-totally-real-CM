module

public import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleSheaf
public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Mumford
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2PullbackIso
import Lib.HilbertModularForms.Geometry.Engine.RMRigidifiedAutUnique
import Mathlib.Tactic.Lemma

/-!
# Setup & Self-Cocycle for Line Bundle Descent on `rmModuli2`

Extracts the rigidified Mumford bundle descent setup (`RMModuli2LBSetup`) and the reflexivity
cocycle lemma `rmModuli2_lineBundle_h_self` from `RMForgetfulModuli`.
-/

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

/-- Bundled inputs for descending `N_{U♯}^{⊗2}` to `A_Q` over `rmModuli2`. -/
structure RMModuli2LBInput (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) where
  D : TauCeti.DescentDatum (rmModuli2π Xsh) Xsh.A_U
  h_one :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    pullback.lift (pullback.fst (rmModuli2π Xsh) (rmModuli2π Xsh))
        (pullback.snd (rmModuli2π Xsh) (rmModuli2π Xsh) ≫ η[Xsh.A_U].left)
        (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp)) ≫ D.act =
      pullback.fst (rmModuli2π Xsh) (rmModuli2π Xsh) ≫ η[Xsh.A_U].left
  h_MX :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    let M_X : InvertibleSheaf Xsh.A_U.left :=
      (InvertibleSheaf.pullback (lift (𝟙 Xsh.A_U) (𝟙 Xsh.A_U)).left).obj
        (TauCeti.GroupScheme.mumfordLineBundle Xsh.A_U (lineBundleToInvertibleSheaf Xsh.N_U))
    Nonempty ((Scheme.Modules.pullback D.act).obj M_X.obj ≅
      (Scheme.Modules.pullback (pullback.snd (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh))).obj M_X.obj)
  A_Q : Over (rmModuli2 Xsh)
  eA : (Over.pullback (rmModuli2π Xsh)).obj A_Q ≅ Xsh.A_U
  he_act : (TauCeti.DescentDatum.baseChange (rmModuli2π Xsh) A_Q).act ≫ eA.hom.left =
    pullback.map (rmModuli2π Xsh) (((Over.pullback (rmModuli2π Xsh)).obj A_Q).hom ≫ rmModuli2π Xsh)
      (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh)
      (𝟙 _) eA.hom.left (𝟙 _) (by simp) (by simp) ≫ D.act

abbrev rmModuli2_lb_MX (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    InvertibleSheaf Xsh.A_U.left :=
  letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  (InvertibleSheaf.pullback (lift (𝟙 Xsh.A_U) (𝟙 Xsh.A_U)).left).obj
    (TauCeti.GroupScheme.mumfordLineBundle Xsh.A_U (lineBundleToInvertibleSheaf Xsh.N_U))

omit [Fintype (RMLevelIndex P e (r * r * n))] [IsNoetherianRing O] in
lemma rmModuli2_lb_MX_eq (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    LineBundleClass.mk (rmModuli2_lb_MX Xsh) =
      (lineBundleToClass Xsh.N_U) ^ 2 *
        (LineBundleClass.pullback (toUnit Xsh.A_U ≫ η[Xsh.A_U]).left (lineBundleToClass Xsh.N_U))⁻¹ ^ 2 :=
  rmShifted_mumford_diag_eq_sq Xsh

def rmModuli2_lb_α (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    (Scheme.Modules.pullback η[Xsh.A_U].left).obj (rmModuli2_lb_MX Xsh).obj ≅
      𝟙_ Xsh.U_sh.toScheme.Modules := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  have hM_unit : LineBundleClass.pullback η[Xsh.A_U].left
      (LineBundleClass.mk (rmModuli2_lb_MX Xsh)) = 1 := by
    rw [rmModuli2_lb_MX_eq, LineBundleClass.pullback_mul, LineBundleClass.pullback_pow,
      LineBundleClass.pullback_pow, LineBundleClass.pullback_inv, LineBundleClass.pullback_comp]
    have hη_id : η[Xsh.A_U].left ≫ (toUnit Xsh.A_U ≫ η[Xsh.A_U]).left = η[Xsh.A_U].left := by
      rw [← Over.comp_left, ← Category.assoc,
        show η[Xsh.A_U] ≫ toUnit Xsh.A_U = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp]
    rw [hη_id, ← mul_pow, mul_inv_cancel, one_pow]
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_one_iff] at hM_unit
  exact (eqToIso (InvertibleSheaf.pullback_obj_obj η[Xsh.A_U].left (rmModuli2_lb_MX Xsh))).symm ≪≫
    hM_unit.some

abbrev rmModuli2_lb_πA {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) : Xsh.A_U.left ⟶ I.A_Q.left :=
  I.eA.inv.left ≫ ((Over.mapPullbackAdj (rmModuli2π Xsh)).counit.app I.A_Q).left

lemma rmModuli2_lb_πA_isKernelPair {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    IsKernelPair (rmModuli2_lb_πA I) I.D.act
      (pullback.snd (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh)) := by
  let π := rmModuli2π Xsh
  have he_pb : IsPullback (TauCeti.DescentDatum.baseChange π I.A_Q).act
      (pullback.snd π (((Over.pullback π).obj I.A_Q).hom ≫ π))
      (pullback.fst I.A_Q.hom π) (pullback.fst I.A_Q.hom π) := by
    refine IsPullback.of_isLimit' ⟨by rw [TauCeti.DescentDatum.baseChange_act_fst]⟩ <|
      PullbackCone.IsLimit.mk _
        (fun c ↦ pullback.lift (c.fst ≫ pullback.snd I.A_Q.hom π) c.snd (by
          rw [Category.assoc, ← pullback.condition (f := I.A_Q.hom) (g := π),
            ← Category.assoc, c.condition, Category.assoc, pullback.condition]; rfl))
        (fun c ↦ pullback.hom_ext
          (by rw [Category.assoc, TauCeti.DescentDatum.baseChange_act_fst, pullback.lift_snd_assoc, c.condition])
          (by rw [Category.assoc, TauCeti.DescentDatum.baseChange_act_snd, pullback.lift_fst]))
        (fun c ↦ pullback.lift_snd _ _ _)
        (fun c m hm1 hm2 ↦ pullback.hom_ext
          (by rw [pullback.lift_fst, ← hm1, Category.assoc, TauCeti.DescentDatum.baseChange_act_snd])
          (by rw [pullback.lift_snd, hm2]))
  have : IsIso I.eA.hom.left := (Over.forget _).map_isIso I.eA.hom
  let f_map := pullback.map π (((Over.pullback π).obj I.A_Q).hom ≫ π) π (Xsh.A_U.hom ≫ π)
    (𝟙 _) I.eA.hom.left (𝟙 _) (by simp) (by rw [← Category.assoc, Over.w]; rfl)
  have : IsIso f_map := inferInstance
  refine he_pb.of_iso (asIso f_map) (asIso I.eA.hom.left) (asIso I.eA.hom.left) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact I.he_act
  · simp [π, f_map]
  · simp [π, rmModuli2_lb_πA, Over.mapPullbackAdj]
  · simp [π, rmModuli2_lb_πA, Over.mapPullbackAdj]

abbrev rmModuli2_lb_P2 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) : Limits.ChosenPullback (rmModuli2_lb_πA I) (rmModuli2_lb_πA I) where
  pullback := pullback (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh)
  p₁ := I.D.act
  p₂ := pullback.snd (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh)
  condition := (rmModuli2_lb_πA_isKernelPair I).w
  isLimit := (rmModuli2_lb_πA_isKernelPair I).isLimit

abbrev rmModuli2_lb_P3 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    Limits.ChosenPullback₃ (rmModuli2_lb_P2 I) (rmModuli2_lb_P2 I) (rmModuli2_lb_P2 I) :=
  let P₂ := rmModuli2_lb_P2 I
  { chosenPullback :=
      { pullback := pullback P₂.p₂ P₂.p₁
        p₁ := pullback.fst P₂.p₂ P₂.p₁
        p₂ := pullback.snd P₂.p₂ P₂.p₁
        condition := pullback.condition
        isLimit := pullbackIsPullback P₂.p₂ P₂.p₁ }
    l := Limits.ChosenPullback.LiftStruct.nonempty (by
      change (pullback.fst P₂.p₂ P₂.p₁ ≫ P₂.p₁) ≫ rmModuli2_lb_πA I =
        (pullback.snd P₂.p₂ P₂.p₁ ≫ P₂.p₂) ≫ rmModuli2_lb_πA I
      rw [Category.assoc, P₂.condition, ← Category.assoc, pullback.condition, Category.assoc, P₂.condition]
      rfl) rfl |>.some }

def rmModuli2_lb_s12 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (_I : RMModuli2LBInput Xsh) :
    (rmShiftedTwoTorsion Xsh).carrier ⟶ pullback (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) :=
  letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  pullback.lift (rmShiftedTwoTorsion Xsh).structureMap (rmShiftedAct Xsh ≫ η[Xsh.A_U].left)
    (by rw [Category.assoc, Over.w_assoc]; exact (rmModuli2_quotient_props Xsh).2.2.2.2.1.w)

lemma rmModuli2_lb_s12_p1 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    rmModuli2_lb_s12 I ≫ (rmModuli2_lb_P2 I).p₁ =
      (rmShiftedTwoTorsion Xsh).structureMap ≫ η[Xsh.A_U].left := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  have hkp := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  let eR_hom := hkp.isoPullback
  have hs_eq : rmModuli2_lb_s12 I = eR_hom.hom ≫
      pullback.lift (pullback.fst (rmModuli2π Xsh) (rmModuli2π Xsh))
        (pullback.snd (rmModuli2π Xsh) (rmModuli2π Xsh) ≫ η[Xsh.A_U].left)
        (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp)) := by
    apply pullback.hom_ext
    · dsimp only [rmModuli2_lb_s12]
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hkp.isoPullback_hom_fst]
    · dsimp only [rmModuli2_lb_s12]
      rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hkp.isoPullback_hom_snd_assoc]
  change rmModuli2_lb_s12 I ≫ I.D.act = _
  rw [hs_eq, Category.assoc, I.h_one, ← Category.assoc, hkp.isoPullback_hom_fst]

lemma rmModuli2_lb_s12_p2 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    rmModuli2_lb_s12 I ≫ (rmModuli2_lb_P2 I).p₂ = rmShiftedAct Xsh ≫ η[Xsh.A_U].left :=
  pullback.lift_snd _ _ _

def rmModuli2_lb_f12 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (_I : RMModuli2LBInput Xsh) :
    pullback (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) ⟶ (rmShiftedTwoTorsion Xsh).carrier :=
  (rmModuli2_quotient_props Xsh).2.2.2.2.1.lift
    (pullback.fst (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh))
    (pullback.snd (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) ≫ Xsh.A_U.hom)
    (by rw [Category.assoc]; exact pullback.condition)

lemma rmModuli2_lb_s12_f12 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) : rmModuli2_lb_s12 I ≫ rmModuli2_lb_f12 I = 𝟙 _ := by
  have hkp := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  apply hkp.hom_ext
  · rw [Category.assoc]; dsimp only [rmModuli2_lb_f12]; rw [hkp.lift_fst]
    dsimp only [rmModuli2_lb_s12]; rw [pullback.lift_fst, Category.id_comp]
  · rw [Category.assoc]; dsimp only [rmModuli2_lb_f12]; rw [hkp.lift_snd]
    dsimp only [rmModuli2_lb_s12]
    rw [pullback.lift_snd_assoc, Category.assoc, Over.w, Over.tensorUnit_hom, Category.comp_id,
      Category.id_comp]

def rmModuli2_lb_psiRig {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    (Scheme.Modules.pullback (rmModuli2_lb_P2 I).p₁).obj (rmModuli2_lb_MX Xsh).obj ≅
      (Scheme.Modules.pullback (rmModuli2_lb_P2 I).p₂).obj (rmModuli2_lb_MX Xsh).obj :=
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  let α := rmModuli2_lb_α Xsh
  let α₁₂_1 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification
    (rmModuli2_lb_s12_p1 I) (rmModuli2_lb_MX Xsh).obj α
  let α₁₂_2 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification
    (rmModuli2_lb_s12_p2 I) (rmModuli2_lb_MX Xsh).obj α
  let ψ_iso : (Scheme.Modules.pullback (rmModuli2_lb_P2 I).p₁).obj (rmModuli2_lb_MX Xsh).obj ≅
      (Scheme.Modules.pullback (rmModuli2_lb_P2 I).p₂).obj (rmModuli2_lb_MX Xsh).obj := I.h_MX.some
  let R := (rmShiftedTwoTorsion Xsh).carrier
  let u_aut : Aut (𝟙_ R.Modules) :=
    Aut.of (α₁₂_2.symm ≪≫ ((Scheme.Modules.pullback (rmModuli2_lb_s12 I)).mapIso ψ_iso).symm ≪≫ α₁₂_1)
  let u_R : Γ(R, ⊤)ˣ := (Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ R.Modules)).symm u_aut
  let u_P₂ : Γ((rmModuli2_lb_P2 I).pullback, ⊤)ˣ := Units.map (rmModuli2_lb_f12 I).appTop.hom u_R
  ψ_iso ≪≫ asIso (((Scheme.Modules.pullback (rmModuli2_lb_P2 I).p₂).obj (rmModuli2_lb_MX Xsh).obj).globalSectionsSmul
    (u_P₂ : Γ((rmModuli2_lb_P2 I).pullback, ⊤)))

lemma rmModuli2_lb_psiRig_spec {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    let α := rmModuli2_lb_α Xsh
    let α₁₂_1 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification
      (rmModuli2_lb_s12_p1 I) (rmModuli2_lb_MX Xsh).obj α
    let α₁₂_2 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification
      (rmModuli2_lb_s12_p2 I) (rmModuli2_lb_MX Xsh).obj α
    (Scheme.Modules.pullback (rmModuli2_lb_s12 I)).map (rmModuli2_lb_psiRig I).hom ≫ α₁₂_2.hom =
      α₁₂_1.hom := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  let α := rmModuli2_lb_α Xsh
  let α₁₂_1 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification
    (rmModuli2_lb_s12_p1 I) (rmModuli2_lb_MX Xsh).obj α
  let α₁₂_2 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification
    (rmModuli2_lb_s12_p2 I) (rmModuli2_lb_MX Xsh).obj α
  let ψ_iso : (Scheme.Modules.pullback (rmModuli2_lb_P2 I).p₁).obj (rmModuli2_lb_MX Xsh).obj ≅
      (Scheme.Modules.pullback (rmModuli2_lb_P2 I).p₂).obj (rmModuli2_lb_MX Xsh).obj := I.h_MX.some
  let R := (rmShiftedTwoTorsion Xsh).carrier
  let u_aut : Aut (𝟙_ R.Modules) :=
    Aut.of (α₁₂_2.symm ≪≫ ((Scheme.Modules.pullback (rmModuli2_lb_s12 I)).mapIso ψ_iso).symm ≪≫ α₁₂_1)
  let u_R : Γ(R, ⊤)ˣ := (Scheme.Modules.unitsGlobalSectionsMulEquivAut (𝟙_ R.Modules)).symm u_aut
  let u_P₂ : Γ((rmModuli2_lb_P2 I).pullback, ⊤)ˣ := Units.map (rmModuli2_lb_f12 I).appTop.hom u_R
  have hu_eq : (rmModuli2_lb_s12 I).appTop (u_P₂ : Γ((rmModuli2_lb_P2 I).pullback, ⊤)) = (u_R : Γ(R, ⊤)) := by
    change (rmModuli2_lb_s12 I).appTop ((rmModuli2_lb_f12 I).appTop (u_R : Γ(R, ⊤))) = _
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, rmModuli2_lb_s12_f12,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]
  change (Scheme.Modules.pullback (rmModuli2_lb_s12 I)).map
    (ψ_iso ≪≫ asIso (((Scheme.Modules.pullback (rmModuli2_lb_P2 I).p₂).obj
      (rmModuli2_lb_MX Xsh).obj).globalSectionsSmul (u_P₂ : Γ((rmModuli2_lb_P2 I).pullback, ⊤)))).hom ≫
      α₁₂_2.hom = α₁₂_1.hom
  simp only [Iso.trans_hom, asIso_hom, Functor.map_comp, Category.assoc,
    Scheme.Modules.pullback_map_globalSectionsSmul, hu_eq,
    Scheme.Modules.globalSectionsSmul_naturality]
  dsimp only [u_R, R]
  rw [Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
  change (Scheme.Modules.pullback (rmModuli2_lb_s12 I)).map ψ_iso.hom ≫ α₁₂_2.hom ≫
    α₁₂_2.inv ≫ ((Scheme.Modules.pullback (rmModuli2_lb_s12 I)).mapIso ψ_iso).inv ≫
    α₁₂_1.hom = α₁₂_1.hom
  rw [Iso.hom_inv_id_assoc, Functor.mapIso_inv, ← Category.assoc, ← Functor.map_comp,
    ψ_iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

lemma rmModuli2_lb_h_self {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    let Q_MX := (InvertibleSheaf.toQuasicoherent Xsh.A_U.left).obj (rmModuli2_lb_MX Xsh)
    let hom_M : ∀ _ _ : PUnit.{1},
        (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map (rmModuli2_lb_P2 I).p₁.op.toLoc).toFunctor.obj Q_MX ⟶
          (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map (rmModuli2_lb_P2 I).p₂.op.toLoc).toFunctor.obj Q_MX :=
      fun _ _ ↦ ObjectProperty.homMk (rmModuli2_lb_psiRig I).hom
    ∀ j : PUnit.{1},
      Pseudofunctor.DescentData'.pullHom' (i₁ := j) (i₂ := j) hom_M (rmModuli2_lb_πA I)
        (𝟙 Xsh.A_U.left) (𝟙 Xsh.A_U.left) = 𝟙 _ := by
  dsimp only
  intro j
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  have hrel := (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.1
  let P₂ := rmModuli2_lb_P2 I
  let M_X := rmModuli2_lb_MX Xsh
  let α := rmModuli2_lb_α Xsh
  let Q_MX := (InvertibleSheaf.toQuasicoherent Xsh.A_U.left).obj M_X
  let hom_M : ∀ _ _ : PUnit.{1},
      (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₁.op.toLoc).toFunctor.obj Q_MX ⟶
        (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor.map P₂.p₂.op.toLoc).toFunctor.obj Q_MX :=
    fun _ _ ↦ ObjectProperty.homMk (rmModuli2_lb_psiRig I).hom
  have h_η_inj : Function.Injective η[Xsh.A_U].left.appTop.hom :=
    appTop_injective_of_abelian_of_dense (rmShiftedAbelianScheme Xsh) Xsh.eU_sep fun s ↦ ⟨s.1, by
      have hw := ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU s.1)).pointEquiv
        ((Xsh.u s.1).expMap s.2)).w
      simp only [Over.map_obj_hom, Over.tensorUnit_hom] at hw
      exact hw.trans (Category.id_comp _)⟩
  apply ObjectProperty.hom_ext
  let Δ : Xsh.A_U.left ⟶ P₂.pullback := P₂.isPullback.lift (𝟙 _) (𝟙 _) rfl
  have hΔ1 : Δ ≫ P₂.p₁ = 𝟙 Xsh.A_U.left := P₂.isPullback.lift_fst _ _ _
  have hΔ2 : Δ ≫ P₂.p₂ = 𝟙 Xsh.A_U.left := P₂.isPullback.lift_snd _ _ _
  have hΔ_s : η[Xsh.A_U].left ≫ Δ = hrel.refl ≫ rmModuli2_lb_s12 I := by
    apply P₂.hom_ext
    · rw [Category.assoc, hΔ1, Category.comp_id, Category.assoc, rmModuli2_lb_s12_p1,
        ← Category.assoc, hrel.reflexivity₁]
      exact (Category.id_comp _).symm
    · rw [Category.assoc, hΔ2, Category.comp_id, Category.assoc, rmModuli2_lb_s12_p2,
        ← Category.assoc]
      dsimp only [rmShiftedAct]; rw [hrel.reflexivity₂]
      exact (Category.id_comp _).symm
  have h_pull_id :
      (Pseudofunctor.DescentData'.pullHom' (i₁ := j) (i₂ := j) hom_M (rmModuli2_lb_πA I)
          (𝟙 Xsh.A_U.left) (𝟙 Xsh.A_U.left)).hom =
        (Scheme.Modules.pullbackCongr hΔ1).inv.app M_X.obj ≫
          (Scheme.Modules.pullbackComp Δ P₂.p₁).inv.app M_X.obj ≫
          (Scheme.Modules.pullback Δ).map (rmModuli2_lb_psiRig I).hom ≫
          (Scheme.Modules.pullbackComp Δ P₂.p₂).hom.app M_X.obj ≫
          (Scheme.Modules.pullbackCongr hΔ2).hom.app M_X.obj := by
    rw [Pseudofunctor.DescentData'.pullHom'_eq_pullHom (i₁ := j) (i₂ := j) hom_M (rmModuli2_lb_πA I)
      (𝟙 Xsh.A_U.left) (𝟙 Xsh.A_U.left) Δ rfl rfl hΔ1 hΔ2]
    exact (TauCeti.AlgebraicGeometry.Descent.qcohPseudofunctor_pullHom_hom
        (hom_M j j) Δ (𝟙 Xsh.A_U.left) (𝟙 Xsh.A_U.left) hΔ1 hΔ2).trans
      (TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom
        (rmModuli2_lb_psiRig I).hom Δ (𝟙 Xsh.A_U.left) (𝟙 Xsh.A_U.left) hΔ1 hΔ2)
  let φ_self : (Scheme.Modules.pullback (𝟙 Xsh.A_U.left)).obj M_X.obj ⟶
      (Scheme.Modules.pullback (𝟙 Xsh.A_U.left)).obj M_X.obj :=
    (Pseudofunctor.DescentData'.pullHom' (i₁ := j) (i₂ := j) hom_M (rmModuli2_lb_πA I)
      (𝟙 Xsh.A_U.left) (𝟙 Xsh.A_U.left)).hom
  let w_id : η[Xsh.A_U].left ≫ 𝟙 Xsh.A_U.left = 𝟙 Xsh.U_sh.toScheme ≫ η[Xsh.A_U].left := by
    rw [Category.comp_id]; exact (Category.id_comp _).symm
  let α_id := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification w_id M_X.obj α
  have h_rig_self : (Scheme.Modules.pullback η[Xsh.A_U].left).map φ_self ≫ α_id.hom = α_id.hom := by
    have hw1 : η[Xsh.A_U].left ≫ Δ ≫ P₂.p₁ =
        (hrel.refl ≫ (rmShiftedTwoTorsion Xsh).structureMap) ≫ η[Xsh.A_U].left := by
      rw [Category.assoc, hΔ1, Category.comp_id, ← Category.assoc hrel.refl, hrel.reflexivity₁]
      exact (Category.id_comp _).symm
    have hw2 : η[Xsh.A_U].left ≫ Δ ≫ P₂.p₂ = (hrel.refl ≫ rmShiftedAct Xsh) ≫ η[Xsh.A_U].left := by
      rw [Category.assoc, hΔ2, Category.comp_id, ← Category.assoc hrel.refl]
      dsimp only [rmShiftedAct]; rw [hrel.reflexivity₂]
      exact (Category.id_comp _).symm
    have hc1 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification_comp
      (rmModuli2_lb_s12_p1 I) hΔ_s hw1 M_X.obj α
    have hc2 := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification_comp
      (rmModuli2_lb_s12_p2 I) hΔ_s hw2 M_X.obj α
    have hnat := TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification_naturality
      hΔ_s (rmModuli2_lb_psiRig I).hom _ _ (rmModuli2_lb_psiRig_spec I)
    have hcg1 := pullbackRigidification_congr_inv hΔ1
      (show hrel.refl ≫ (rmShiftedTwoTorsion Xsh).structureMap = 𝟙 _ from hrel.reflexivity₁)
      hw1 w_id M_X.obj α
    have hcg2 := pullbackRigidification_congr hΔ2
      (show hrel.refl ≫ rmShiftedAct Xsh = 𝟙 _ from hrel.reflexivity₂)
      hw2 w_id M_X.obj α
    dsimp only [φ_self, α_id]
    rw [h_pull_id]
    simp only [Functor.map_comp, Category.assoc]
    rw [hcg2, hc2, hnat, ← hc1,
      ← Category.assoc ((Scheme.Modules.pullback η[Xsh.A_U].left).map
        ((Scheme.Modules.pullbackComp Δ P₂.p₁).inv.app M_X.obj)),
      ← Functor.map_comp, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, hcg1]
  have h_pb_id : (Scheme.Modules.pullback η[Xsh.A_U].left).map φ_self = 𝟙 _ :=
    (cancel_mono α_id.hom).mp (h_rig_self.trans (Category.id_comp _).symm)
  exact eq_id_of_pullback_map_eq_id η[Xsh.A_U].left h_η_inj
    ((InvertibleSheaf.pullback (𝟙 Xsh.A_U.left)).obj M_X) φ_self h_pb_id

end Lib.HilbertModularForms.Geometry.Engine
