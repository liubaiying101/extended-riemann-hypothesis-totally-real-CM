module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2LineBundleAux
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2A2Sep
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.Lemma

/-!
# Triple-Overlap Section `s₁₂₃` and Injectivity for Line Bundle Descent on `rmModuli2`

Extracts `rmModuli2_lb_s123` and `rmModuli2_lb_s123_inj` from `RMForgetfulModuli`.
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

abbrev rmModuli2_lb_B3 (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) : Scheme.{0} :=
  pullback (rmShiftedAct Xsh) (rmShiftedTwoTorsion Xsh).structureMap

def rmModuli2_lb_r13 (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    rmModuli2_lb_B3 Xsh ⟶ (rmShiftedTwoTorsion Xsh).carrier :=
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let hkp := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  hkp.lift (pullback.fst p₂ p₁ ≫ p₁) (pullback.snd p₂ p₁ ≫ p₂)
    (by rw [Category.assoc, hkp.w, ← Category.assoc, pullback.condition, Category.assoc,
      hkp.w, Category.assoc])

def rmModuli2_lb_s123 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    rmModuli2_lb_B3 Xsh ⟶ (rmModuli2_lb_P3 I).pullback :=
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let P₂ := rmModuli2_lb_P2 I
  let s₁₂ := rmModuli2_lb_s12 I
  pullback.lift (pullback.fst p₂ p₁ ≫ s₁₂) (pullback.snd p₂ p₁ ≫ s₁₂) (by
    let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    rw [Category.assoc, rmModuli2_lb_s12_p2, Category.assoc, rmModuli2_lb_s12_p1,
      ← Category.assoc, ← Category.assoc, pullback.condition])

lemma rmModuli2_lb_s123_p12 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    rmModuli2_lb_s123 I ≫ (rmModuli2_lb_P3 I).p₁₂ =
      pullback.fst (rmShiftedAct Xsh) (rmShiftedTwoTorsion Xsh).structureMap ≫ rmModuli2_lb_s12 I :=
  pullback.lift_fst _ _ _

lemma rmModuli2_lb_s123_p23 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    rmModuli2_lb_s123 I ≫ (rmModuli2_lb_P3 I).p₂₃ =
      pullback.snd (rmShiftedAct Xsh) (rmShiftedTwoTorsion Xsh).structureMap ≫ rmModuli2_lb_s12 I :=
  pullback.lift_snd _ _ _

lemma rmModuli2_lb_s123_p13 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    rmModuli2_lb_s123 I ≫ (rmModuli2_lb_P3 I).p₁₃ = rmModuli2_lb_r13 Xsh ≫ rmModuli2_lb_s12 I := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  let P₂ := rmModuli2_lb_P2 I
  let P₃ := rmModuli2_lb_P3 I
  apply P₂.hom_ext
  · rw [Category.assoc, P₃.p₁₃_p₁, ← P₃.p₁₂_p₁, ← Category.assoc, rmModuli2_lb_s123_p12,
      Category.assoc, rmModuli2_lb_s12_p1, Category.assoc, rmModuli2_lb_s12_p1,
      ← Category.assoc, ← Category.assoc (rmModuli2_lb_r13 Xsh)]
    dsimp only [rmModuli2_lb_r13]
    rw [(rmModuli2_quotient_props Xsh).2.2.2.2.1.lift_fst]
  · rw [Category.assoc, P₃.p₁₃_p₃, ← P₃.p₂₃_p₃, ← Category.assoc, rmModuli2_lb_s123_p23,
      Category.assoc, rmModuli2_lb_s12_p2, Category.assoc, rmModuli2_lb_s12_p2,
      ← Category.assoc, ← Category.assoc (rmModuli2_lb_r13 Xsh)]
    dsimp only [rmModuli2_lb_r13]
    rw [(rmModuli2_quotient_props Xsh).2.2.2.2.1.lift_snd]

lemma rmModuli2_lb_s123_w1 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    rmModuli2_lb_s123 I ≫ (rmModuli2_lb_P3 I).p₁ =
      (pullback.fst (rmShiftedAct Xsh) (rmShiftedTwoTorsion Xsh).structureMap ≫
        (rmShiftedTwoTorsion Xsh).structureMap) ≫ η[Xsh.A_U].left := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  rw [← (rmModuli2_lb_P3 I).p₁₂_p₁, ← Category.assoc, rmModuli2_lb_s123_p12,
    Category.assoc, rmModuli2_lb_s12_p1, Category.assoc]

lemma rmModuli2_lb_s123_w2 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    rmModuli2_lb_s123 I ≫ (rmModuli2_lb_P3 I).p₂ =
      (pullback.snd (rmShiftedAct Xsh) (rmShiftedTwoTorsion Xsh).structureMap ≫
        (rmShiftedTwoTorsion Xsh).structureMap) ≫ η[Xsh.A_U].left := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  rw [← (rmModuli2_lb_P3 I).p₂₃_p₂, ← Category.assoc, rmModuli2_lb_s123_p23,
    Category.assoc, rmModuli2_lb_s12_p1, Category.assoc]

lemma rmModuli2_lb_s123_w3 {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) :
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    rmModuli2_lb_s123 I ≫ (rmModuli2_lb_P3 I).p₃ =
      (pullback.snd (rmShiftedAct Xsh) (rmShiftedTwoTorsion Xsh).structureMap ≫ rmShiftedAct Xsh) ≫
        η[Xsh.A_U].left := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  rw [← (rmModuli2_lb_P3 I).p₂₃_p₃, ← Category.assoc, rmModuli2_lb_s123_p23,
    Category.assoc, rmModuli2_lb_s12_p2, Category.assoc]

lemma rmModuli2_lb_s123_inj {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (I : RMModuli2LBInput Xsh) : Function.Injective (rmModuli2_lb_s123 I).appTop.hom := by
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let π := rmModuli2π Xsh
  have hkp := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  let P₂ := rmModuli2_lb_P2 I
  let P₃ := rmModuli2_lb_P3 I
  let s₁₂ := rmModuli2_lb_s12 I
  let f₁₂ := rmModuli2_lb_f12 I
  have hf₁₂_p₁ : f₁₂ ≫ p₁ = pullback.fst π (Xsh.A_U.hom ≫ π) := hkp.lift_fst _ _ _
  have hf₁₂_p₂ : f₁₂ ≫ p₂ = pullback.snd π (Xsh.A_U.hom ≫ π) ≫ Xsh.A_U.hom := hkp.lift_snd _ _ _
  let B₃ := rmModuli2_lb_B3 Xsh
  let b₃ : B₃ ⟶ Xsh.U_sh.toScheme := pullback.snd p₂ p₁ ≫ p₂
  let A₃ := (rmShiftedAbelianScheme Xsh).baseChange b₃
  let A₂R := (Over.pullback p₂).obj Xsh.A_U
  have h_A3_pb' : pullback Xsh.A_U.hom b₃ ≅ pullback p₂ (A₂R.hom ≫ p₁) :=
    let hom₃ := pullback.lift
      (pullback.snd Xsh.A_U.hom b₃ ≫ pullback.fst p₂ p₁)
      (pullback.lift (pullback.fst Xsh.A_U.hom b₃) (pullback.snd Xsh.A_U.hom b₃ ≫ pullback.snd p₂ p₁)
        (by rw [pullback.condition, Category.assoc]))
      (by
        change (pullback.snd Xsh.A_U.hom b₃ ≫ pullback.fst p₂ p₁) ≫ p₂ =
          pullback.lift _ _ _ ≫ pullback.snd Xsh.A_U.hom p₂ ≫ p₁
        rw [pullback.lift_snd_assoc, Category.assoc, pullback.condition (f := p₂) (g := p₁),
          Category.assoc])
    let inv₃ := pullback.lift
      (pullback.snd p₂ (A₂R.hom ≫ p₁) ≫ pullback.fst Xsh.A_U.hom p₂)
      (pullback.lift (pullback.fst p₂ (A₂R.hom ≫ p₁))
        (pullback.snd p₂ (A₂R.hom ≫ p₁) ≫ A₂R.hom) (by rw [pullback.condition, Category.assoc]))
      (by rw [Category.assoc, pullback.condition]; dsimp only [b₃]; rw [pullback.lift_snd_assoc]; rfl)
    have hh1 : hom₃ ≫ pullback.fst p₂ (A₂R.hom ≫ p₁) = pullback.snd Xsh.A_U.hom b₃ ≫ pullback.fst p₂ p₁ :=
      pullback.lift_fst _ _ _
    have hh2 : hom₃ ≫ pullback.snd p₂ (A₂R.hom ≫ p₁) ≫ pullback.fst Xsh.A_U.hom p₂ =
        pullback.fst Xsh.A_U.hom b₃ := by rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
    have hh3 : hom₃ ≫ pullback.snd p₂ (A₂R.hom ≫ p₁) ≫ pullback.snd Xsh.A_U.hom p₂ =
        pullback.snd Xsh.A_U.hom b₃ ≫ pullback.snd p₂ p₁ := by
      rw [← Category.assoc, pullback.lift_snd]; exact pullback.lift_snd _ _ _
    have hi1 : inv₃ ≫ pullback.fst Xsh.A_U.hom b₃ =
        pullback.snd p₂ (A₂R.hom ≫ p₁) ≫ pullback.fst Xsh.A_U.hom p₂ := pullback.lift_fst _ _ _
    have hi2 : inv₃ ≫ pullback.snd Xsh.A_U.hom b₃ ≫ pullback.fst p₂ p₁ = pullback.fst p₂ (A₂R.hom ≫ p₁) := by
      rw [← Category.assoc, pullback.lift_snd, pullback.lift_fst]
    have hi3 : inv₃ ≫ pullback.snd Xsh.A_U.hom b₃ ≫ pullback.snd p₂ p₁ =
        pullback.snd p₂ (A₂R.hom ≫ p₁) ≫ pullback.snd Xsh.A_U.hom p₂ := by
      rw [← Category.assoc, pullback.lift_snd]; exact pullback.lift_snd _ _ _
    { hom := hom₃, inv := inv₃
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, hi1, hh2, Category.id_comp]
        · apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, hi2, hh1, Category.id_comp]
          · rw [Category.assoc, Category.assoc, hi3, hh3, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, hh1, hi2, Category.id_comp]
        · apply pullback.hom_ext
          · rw [Category.assoc, Category.assoc, hh2, hi1, Category.id_comp]
          · rw [Category.assoc, Category.assoc, hh3, hi3, Category.id_comp] }
  have h_A3_pb : A₃.toScheme ≅ pullback p₂ (A₂R.hom ≫ p₁) :=
    (Iso.refl _ : A₃.toScheme ≅ pullback Xsh.A_U.hom b₃) ≪≫ h_A3_pb'
  obtain ⟨Z₃, pt₃, hpt₃_sep, _⟩ := rmShifted_A2_pull_p1_isSeparatingFamily Xsh
  have : IsReduced (pullback p₂ (A₂R.hom ≫ p₁)) := hpt₃_sep.1
  have hA₃_sep : New.IsSeparatingFamily fun z : Z₃ ↦ pt₃ z ≫ h_A3_pb.inv :=
    ⟨isReduced_of_isOpenImmersion h_A3_pb.hom, by
      have hfn : (fun z : Z₃ ↦ h_A3_pb.inv (pt₃ z (IsLocalRing.closedPoint ℂ))) =
          fun z : Z₃ ↦ (pt₃ z ≫ h_A3_pb.inv) (IsLocalRing.closedPoint ℂ) := rfl
      dsimp only [New.IsDenseFamily, DenseRange]; rw [← hfn]
      exact h_A3_pb.inv.surjective.denseRange.comp hpt₃_sep.2 h_A3_pb.inv.continuous⟩
  have hA₃_zero_inj : Function.Injective A₃.zeroSection.appTop.hom :=
    appTop_injective_of_abelian_of_dense (ηpt := id) A₃ hA₃_sep fun z ↦
      ⟨(pt₃ z ≫ h_A3_pb.inv) ≫ A₃.toOver.hom, rfl⟩
  let fA₃ := (rmShiftedAbelianScheme Xsh).toOver.hom
  have hd_act_hom : I.D.act ≫ Xsh.A_U.hom = pullback.fst π (Xsh.A_U.hom ≫ π) := I.D.act_hom
  have h_fA3_cond : (pullback.snd fA₃ b₃ ≫ pullback.snd p₂ p₁ ≫ p₁) ≫ π =
      pullback.fst fA₃ b₃ ≫ Xsh.A_U.hom ≫ π := by
    change pullback.snd fA₃ b₃ ≫ pullback.snd p₂ p₁ ≫ p₁ ≫ π = pullback.fst fA₃ b₃ ≫ fA₃ ≫ π
    rw [hkp.w]
    change (pullback.snd fA₃ b₃ ≫ b₃) ≫ π = pullback.fst fA₃ b₃ ≫ fA₃ ≫ π
    rw [← Category.assoc (pullback.fst fA₃ b₃), ← pullback.condition]
  let iso_p23 : pullback fA₃ b₃ ⟶ P₂.pullback :=
    pullback.lift (pullback.snd fA₃ b₃ ≫ pullback.snd p₂ p₁ ≫ p₁) (pullback.fst fA₃ b₃) h_fA3_cond
  have h_iso_p23_fst0 : iso_p23 ≫ pullback.fst π (Xsh.A_U.hom ≫ π) =
      pullback.snd fA₃ b₃ ≫ pullback.snd p₂ p₁ ≫ p₁ := pullback.lift_fst _ _ _
  have h_isoP₃_cond : (pullback.snd fA₃ b₃ ≫ pullback.fst p₂ p₁ ≫ p₁) ≫ π =
      (iso_p23 ≫ I.D.act) ≫ Xsh.A_U.hom ≫ π := by
    rw [Category.assoc iso_p23, ← Category.assoc I.D.act, hd_act_hom, ← Category.assoc iso_p23,
      h_iso_p23_fst0]
    calc (pullback.snd fA₃ b₃ ≫ pullback.fst p₂ p₁ ≫ p₁) ≫ π
        = pullback.snd fA₃ b₃ ≫ pullback.fst p₂ p₁ ≫ p₁ ≫ π := by simp only [Category.assoc]
      _ = pullback.snd fA₃ b₃ ≫ pullback.fst p₂ p₁ ≫ p₂ ≫ π := by rw [hkp.w]
      _ = pullback.snd fA₃ b₃ ≫ (pullback.fst p₂ p₁ ≫ p₂) ≫ π := by simp only [Category.assoc]
      _ = pullback.snd fA₃ b₃ ≫ (pullback.snd p₂ p₁ ≫ p₁) ≫ π := by rw [pullback.condition]
      _ = (pullback.snd fA₃ b₃ ≫ pullback.snd p₂ p₁ ≫ p₁) ≫ π := by simp only [Category.assoc]
  let isoP₃_A3 : pullback fA₃ b₃ ⟶ P₃.pullback :=
    pullback.lift (pullback.lift (pullback.snd fA₃ b₃ ≫ pullback.fst p₂ p₁ ≫ p₁)
      (iso_p23 ≫ I.D.act) h_isoP₃_cond) iso_p23 (pullback.lift_snd _ _ _)
  have h_iso_p23_fst : (isoP₃_A3 ≫ P₃.p₂₃) ≫ pullback.fst π (Xsh.A_U.hom ≫ π) =
      pullback.snd fA₃ b₃ ≫ pullback.snd p₂ p₁ ≫ p₁ := by
    dsimp only [isoP₃_A3]; erw [pullback.lift_snd]; exact h_iso_p23_fst0
  have h_iso_p23_snd : (isoP₃_A3 ≫ P₃.p₂₃) ≫ pullback.snd π (Xsh.A_U.hom ≫ π) =
      pullback.fst fA₃ b₃ := by
    dsimp only [isoP₃_A3]; erw [pullback.lift_snd]; exact pullback.lift_snd _ _ _
  have h_iso_p12_fst : (isoP₃_A3 ≫ P₃.p₁₂) ≫ pullback.fst π (Xsh.A_U.hom ≫ π) =
      pullback.snd fA₃ b₃ ≫ pullback.fst p₂ p₁ ≫ p₁ := by
    dsimp only [isoP₃_A3]; erw [pullback.lift_fst]; exact pullback.lift_fst _ _ _
  have h_iso_p12_snd : (isoP₃_A3 ≫ P₃.p₁₂) ≫ pullback.snd π (Xsh.A_U.hom ≫ π) =
      (isoP₃_A3 ≫ P₃.p₂₃) ≫ I.D.act := by
    dsimp only [isoP₃_A3]; erw [pullback.lift_fst, pullback.lift_snd, pullback.lift_snd]
  have : IsIso isoP₃_A3 := by
    let p₃_fA3 : P₃.pullback ⟶ (rmShiftedAbelianScheme Xsh).toOver.left := P₃.p₃
    let invP₃ : P₃.pullback ⟶ pullback fA₃ b₃ :=
      pullback.lift p₃_fA3
        (pullback.lift (P₃.p₁₂ ≫ f₁₂) (P₃.p₂₃ ≫ f₁₂) (by
          rw [Category.assoc, hf₁₂_p₂, Category.assoc, hf₁₂_p₁, ← hd_act_hom,
            ← Category.assoc P₃.p₁₂, P₃.p₁₂_p₂, ← P₃.p₂₃_p₂, Category.assoc]))
        (by rw [pullback.lift_snd_assoc, Category.assoc, hf₁₂_p₂, ← Category.assoc P₃.p₂₃]
            exact (congrArg (· ≫ fA₃) P₃.p₂₃_p₃).symm)
    have h_inv_fst : invP₃ ≫ pullback.fst fA₃ b₃ = p₃_fA3 := pullback.lift_fst _ _ _
    have h_inv_snd_fst : invP₃ ≫ pullback.snd fA₃ b₃ ≫ pullback.fst p₂ p₁ = P₃.p₁₂ ≫ f₁₂ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst p₂ p₁) (pullback.lift_snd _ _ _)).trans (pullback.lift_fst _ _ _))
    have h_inv_snd_snd : invP₃ ≫ pullback.snd fA₃ b₃ ≫ pullback.snd p₂ p₁ = P₃.p₂₃ ≫ f₁₂ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd p₂ p₁) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))
    have h_inv_p23 : invP₃ ≫ isoP₃_A3 ≫ P₃.p₂₃ = P₃.p₂₃ := by
      apply pullback.hom_ext
      · rw [Category.assoc, h_iso_p23_fst, ← Category.assoc (pullback.snd fA₃ b₃) (pullback.snd p₂ p₁) p₁,
          ← Category.assoc invP₃ _ p₁, h_inv_snd_snd, Category.assoc, hf₁₂_p₁]
      · rw [Category.assoc, h_iso_p23_snd]
        change invP₃ ≫ pullback.fst fA₃ b₃ = P₃.p₂₃ ≫ P₂.p₂
        rw [h_inv_fst, P₃.p₂₃_p₃]
    have h_inv_p12 : invP₃ ≫ isoP₃_A3 ≫ P₃.p₁₂ = P₃.p₁₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, h_iso_p12_fst, ← Category.assoc (pullback.snd fA₃ b₃) (pullback.fst p₂ p₁) p₁,
          ← Category.assoc invP₃ _ p₁, h_inv_snd_fst, Category.assoc, hf₁₂_p₁]
      · rw [Category.assoc, h_iso_p12_snd, ← Category.assoc invP₃ _ I.D.act,
          h_inv_p23, P₃.p₂₃_p₂, ← P₃.p₁₂_p₂]
    refine ⟨invP₃, ?_, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, h_inv_fst]
        change isoP₃_A3 ≫ P₃.p₃ = 𝟙 _ ≫ pullback.fst fA₃ b₃
        rw [← P₃.p₂₃_p₃, ← Category.assoc isoP₃_A3]
        change (isoP₃_A3 ≫ P₃.p₂₃) ≫ pullback.snd π (Xsh.A_U.hom ≫ π) = _
        rw [h_iso_p23_snd, Category.id_comp]
      · apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, h_inv_snd_fst, ← Category.assoc isoP₃_A3]
          apply hkp.hom_ext
          · rw [Category.assoc _ f₁₂ p₁, hf₁₂_p₁, h_iso_p12_fst, Category.id_comp, Category.assoc]
          · rw [Category.assoc _ f₁₂ p₂, hf₁₂_p₂, ← Category.assoc (isoP₃_A3 ≫ P₃.p₁₂),
              h_iso_p12_snd, Category.assoc, hd_act_hom, h_iso_p23_fst,
              Category.id_comp, Category.assoc, ← pullback.condition]
        · rw [Category.assoc, Category.assoc, h_inv_snd_snd, ← Category.assoc isoP₃_A3]
          apply hkp.hom_ext
          · rw [Category.assoc _ f₁₂ p₁, hf₁₂_p₁, h_iso_p23_fst, Category.id_comp, Category.assoc]
          · rw [Category.assoc _ f₁₂ p₂, hf₁₂_p₂, ← Category.assoc (isoP₃_A3 ≫ P₃.p₂₃),
              h_iso_p23_snd, Category.id_comp]
            change pullback.fst fA₃ b₃ ≫ fA₃ = pullback.snd fA₃ b₃ ≫ b₃
            exact pullback.condition
    · apply P₃.hom_ext
      · rw [Category.assoc, ← P₃.p₁₂_p₁, ← Category.assoc isoP₃_A3, ← Category.assoc invP₃,
          h_inv_p12, Category.id_comp]
      · rw [Category.assoc, ← P₃.p₂₃_p₂, ← Category.assoc isoP₃_A3, ← Category.assoc invP₃,
          h_inv_p23, Category.id_comp]
      · rw [Category.assoc, ← P₃.p₂₃_p₃, ← Category.assoc isoP₃_A3, Category.assoc isoP₃_A3]
        exact (congrArg (invP₃ ≫ ·) h_iso_p23_snd).trans (h_inv_fst.trans (by rw [P₃.p₂₃_p₃, Category.id_comp]))
  let eA₃ : A₃.toScheme ≅ pullback fA₃ b₃ := Iso.refl _
  let isoP₃_iso := asIso isoP₃_A3
  have hs_eq : (A₃.zeroSection ≫ eA₃.hom) ≫ isoP₃_A3 = rmModuli2_lb_s123 I := by
    have hz := AbelianScheme.zeroSection_baseChange (rmShiftedAbelianScheme Xsh) b₃
    have h_zs_fst : (A₃.zeroSection ≫ eA₃.hom) ≫ pullback.fst fA₃ b₃ = b₃ ≫ η[Xsh.A_U].left :=
      (congrArg (· ≫ pullback.fst fA₃ b₃) hz).trans (pullback.lift_fst _ _ _)
    have h_zs_snd : (A₃.zeroSection ≫ eA₃.hom) ≫ pullback.snd fA₃ b₃ = 𝟙 B₃ :=
      (congrArg (· ≫ pullback.snd fA₃ b₃) hz).trans (pullback.lift_snd _ _ _)
    have hzs_p23 : (A₃.zeroSection ≫ eA₃.hom) ≫ isoP₃_A3 ≫ P₃.p₂₃ = pullback.snd p₂ p₁ ≫ s₁₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, h_iso_p23_fst,
          ← Category.assoc (A₃.zeroSection ≫ eA₃.hom) (pullback.snd fA₃ b₃), h_zs_snd, Category.id_comp,
          Category.assoc, show s₁₂ ≫ pullback.fst π (Xsh.A_U.hom ≫ π) = p₁ from pullback.lift_fst _ _ _]
      · erw [Category.assoc, h_iso_p23_snd, h_zs_fst]
        dsimp only [b₃]
        rw [Category.assoc, ← show s₁₂ ≫ pullback.snd π (Xsh.A_U.hom ≫ π) = p₂ ≫ η[Xsh.A_U].left from
          rmModuli2_lb_s12_p2 I, ← Category.assoc]
    have hzs_p12 : (A₃.zeroSection ≫ eA₃.hom) ≫ isoP₃_A3 ≫ P₃.p₁₂ = pullback.fst p₂ p₁ ≫ s₁₂ := by
      apply pullback.hom_ext
      · rw [Category.assoc, h_iso_p12_fst,
          ← Category.assoc (A₃.zeroSection ≫ eA₃.hom) (pullback.snd fA₃ b₃), h_zs_snd, Category.id_comp,
          Category.assoc, show s₁₂ ≫ pullback.fst π (Xsh.A_U.hom ≫ π) = p₁ from pullback.lift_fst _ _ _]
      · rw [Category.assoc, h_iso_p12_snd, ← Category.assoc _ _ I.D.act, hzs_p23, Category.assoc,
          show s₁₂ ≫ I.D.act = p₁ ≫ η[Xsh.A_U].left from rmModuli2_lb_s12_p1 I, ← Category.assoc,
          ← pullback.condition (f := p₂) (g := p₁),
          Category.assoc (pullback.fst p₂ p₁), Category.assoc (pullback.fst p₂ p₁),
          show s₁₂ ≫ pullback.snd π (Xsh.A_U.hom ≫ π) = p₂ ≫ η[Xsh.A_U].left from rmModuli2_lb_s12_p2 I]
    apply P₃.hom_ext
    · rw [Category.assoc, ← P₃.p₁₂_p₁, ← Category.assoc isoP₃_A3 P₃.p₁₂ P₂.p₁,
        ← Category.assoc (A₃.zeroSection ≫ eA₃.hom) (isoP₃_A3 ≫ P₃.p₁₂) P₂.p₁,
        hzs_p12, ← rmModuli2_lb_s123_p12, Category.assoc, P₃.p₁₂_p₁]
    · rw [Category.assoc, ← P₃.p₂₃_p₂, ← Category.assoc isoP₃_A3 P₃.p₂₃ P₂.p₁,
        ← Category.assoc (A₃.zeroSection ≫ eA₃.hom) (isoP₃_A3 ≫ P₃.p₂₃) P₂.p₁,
        hzs_p23, ← rmModuli2_lb_s123_p23, Category.assoc, P₃.p₂₃_p₂]
    · rw [Category.assoc, ← P₃.p₂₃_p₃, ← Category.assoc isoP₃_A3 P₃.p₂₃ P₂.p₂,
        ← Category.assoc (A₃.zeroSection ≫ eA₃.hom) (isoP₃_A3 ≫ P₃.p₂₃) P₂.p₂,
        hzs_p23, ← rmModuli2_lb_s123_p23, Category.assoc, P₃.p₂₃_p₃]
  have appTop_inj_of_iso : ∀ {X Y : Scheme} (e : X ≅ Y), Function.Injective e.hom.appTop.hom :=
    fun e x y h ↦ by
      have h' := congrArg e.inv.appTop.hom h
      simpa only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        e.inv_hom_id, Scheme.Hom.id_appTop, CommRingCat.id_apply] using h'
  rw [← hs_eq, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  exact (hA₃_zero_inj.comp (appTop_inj_of_iso eA₃)).comp (appTop_inj_of_iso isoP₃_iso)

end Lib.HilbertModularForms.Geometry.Engine
