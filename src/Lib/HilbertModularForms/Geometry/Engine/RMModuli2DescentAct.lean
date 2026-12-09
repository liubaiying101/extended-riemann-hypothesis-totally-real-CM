module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2A2Sep
import Mathlib.CategoryTheory.EffectiveEpi.Comp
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

noncomputable def rmModuli2_d_act
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (φ : (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U ≅
      (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U) :
    pullback (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) ⟶ Xsh.A_U.left :=
  (rmModuli2_isoA2 Xsh).hom ≫ φ.inv.left ≫ pullback.fst Xsh.A_U.hom (rmShiftedTwoTorsion Xsh).structureMap

lemma rmModuli2_d_act_hom
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (φ : (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U ≅
      (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U) :
    rmModuli2_d_act Xsh φ ≫ Xsh.A_U.hom =
      pullback.fst (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) := by
  dsimp only [rmModuli2_d_act]
  rw [Category.assoc, Category.assoc, pullback.condition]
  change (rmModuli2_isoA2 Xsh).hom ≫
      (φ.inv.left ≫ ((Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U).hom) ≫
        (rmShiftedTwoTorsion Xsh).structureMap = _
  rw [Over.w φ.inv, ← Category.assoc, rmModuli2_isoA2_hom_snd, rmModuli2_r_act_p₁]

lemma rmModuli2_d_act_at
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (φ : (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U ≅
      (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U)
    (hφ_pts : ∀ (δ₀ δ : RMTwoTorsionIndex P) (y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)
      (hy : y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU (Xsh.τ₀, δ₀))
      (hδ : y ≫ rmShiftedAct Xsh = Xsh.ηU (Xsh.τ₀, δ₀ + δ)) (z : RMComplexSpace F),
      (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv
          ((Xsh.u (Xsh.τ₀, δ₀)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ)) =
        Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy) →
      rmShiftedA1Pt Xsh y hy z ≫ φ.hom = rmShiftedA2Pt Xsh y hδ z)
    (s : Spec (.of ℂ) ⟶ Xsh.U_sh.toScheme) (x : Spec (.of ℂ) ⟶ Xsh.A_U.left)
    (h_eq : s ≫ rmModuli2π Xsh = x ≫ Xsh.A_U.hom ≫ rmModuli2π Xsh) (δ_a δ_b : RMTwoTorsionIndex P)
    (hs : s = Xsh.ηU (Xsh.τ₀, δ_a)) (z : RMComplexSpace F)
    (hx : x = ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ_b))).pointEquiv
      ((Xsh.u (Xsh.τ₀, δ_b)).expMap z)).left) :
    pullback.lift s x h_eq ≫ rmModuli2_d_act Xsh φ =
      ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ_a))).pointEquiv
        ((Xsh.u (Xsh.τ₀, δ_a)).expMap z)).left := by
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let gbc_b := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ_b))
  have hx_hom : x ≫ Xsh.A_U.hom = Xsh.ηU (Xsh.τ₀, δ_b) := by
    rw [hx]
    have hw := (gbc_b.pointEquiv ((Xsh.u (Xsh.τ₀, δ_b)).expMap z)).w
    simp only [Over.map_obj_hom, Over.tensorUnit_hom] at hw
    exact hw.trans (Category.id_comp _)
  let r : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier := pullback.lift s x h_eq ≫ rmModuli2_r_act Xsh
  have hr1 : r ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ_a) := by
    dsimp only [r]; rw [Category.assoc, rmModuli2_r_act_p₁, pullback.lift_fst, hs]
  have hr2 : r ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ_b) := by
    dsimp only [r]; rw [Category.assoc, rmModuli2_r_act_p₂, pullback.lift_snd_assoc, hx_hom]
  obtain ⟨δ, hδ, hexp⟩ := rmShifted_twoTorsion_lift_spec Xsh r hr1
  have h_sum : δ_a + δ = δ_b := rmShifted_ηU_τ₀_injective Xsh (hδ.symm.trans hr2)
  have hpt := hφ_pts δ_a δ r hr1 hδ z hexp
  have hpt_inv : rmShiftedA2Pt Xsh r hδ z ≫ φ.inv = rmShiftedA1Pt Xsh r hr1 z := by
    rw [← hpt, Category.assoc, φ.hom_inv_id, Category.comp_id]
  have h_isoA2 : pullback.lift s x h_eq ≫ (rmModuli2_isoA2 Xsh).hom = (rmShiftedA2Pt Xsh r hδ z).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, rmModuli2_isoA2_hom_fst, pullback.lift_snd]
      dsimp only [rmShiftedA2Pt]; simp only [Over.homMk_left]
      rw [pullback.lift_fst, hx, h_sum]
    · rw [Category.assoc, show (rmModuli2_isoA2 Xsh).hom ≫ pullback.snd Xsh.A_U.hom p₂ = rmModuli2_r_act Xsh from
        rmModuli2_isoA2_hom_snd Xsh]
      dsimp only [rmShiftedA2Pt]; simp only [Over.homMk_left]
      exact (pullback.lift_snd _ _ _).symm
  dsimp only [rmModuli2_d_act]
  rw [← Category.assoc, h_isoA2, ← Category.assoc, ← Over.comp_left, hpt_inv]
  dsimp only [rmShiftedA1Pt]; simp only [Over.homMk_left]; erw [pullback.lift_fst]

lemma rmModuli2_d_act_lift_act
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (φ : (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U ≅
      (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U)
    (hφ_pts : ∀ (δ₀ δ : RMTwoTorsionIndex P) (y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)
      (hy : y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU (Xsh.τ₀, δ₀))
      (hδ : y ≫ rmShiftedAct Xsh = Xsh.ηU (Xsh.τ₀, δ₀ + δ)) (z : RMComplexSpace F),
      (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv
          ((Xsh.u (Xsh.τ₀, δ₀)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ)) =
        Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy) →
      rmShiftedA1Pt Xsh y hy z ≫ φ.hom = rmShiftedA2Pt Xsh y hδ z) :
    pullback.lift Xsh.A_U.hom (𝟙 Xsh.A_U.left) (by simp) ≫ rmModuli2_d_act Xsh φ = 𝟙 Xsh.A_U.left := by
  have : Smooth Xsh.A_U.hom := Xsh.isAbelian.toSmooth
  have : Flat Xsh.A_U.hom := inferInstance
  have : LocallyOfFiniteType Xsh.A_U.hom := inferInstance
  have h_dense : New.IsDenseFamily fun k : RMTwoTorsionIndex P × RMComplexSpace F ↦
      ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, k.1))).pointEquiv
        ((Xsh.u (Xsh.τ₀, k.1)).expMap k.2)).left := by
    refine Xsh.τ₀_dense.of_fibres Xsh.A_U.hom Xsh.A_U.hom.isOpenMap fun δ₀ y hy ↦ ?_
    let gbc₀ := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))
    let y_fib := gbc₀.pointEquiv.symm (Over.homMk y (by simpa using hy) :
      (Over.map (Xsh.ηU (Xsh.τ₀, δ₀))).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ Xsh.A_U)
    obtain ⟨z, hz⟩ := (Xsh.u (Xsh.τ₀, δ₀)).surjective y_fib
    refine ⟨⟨δ₀, z⟩, ?_⟩
    change (gbc₀.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap z)).left = y
    rw [hz, gbc₀.pointEquiv.apply_symm_apply]; rfl
  have : IsProper Xsh.A_U.hom := Xsh.embeds.isProper
  refine congrArg Over.Hom.left <| New.IsSeparatingFamily.hom_ext
    (S := Xsh.U_sh.toScheme) (G := Xsh.A_U) (X := Xsh.A_U)
    (f := Over.homMk (pullback.lift Xsh.A_U.hom (𝟙 Xsh.A_U.left) (by simp) ≫ rmModuli2_d_act Xsh φ)
      (by rw [Category.assoc, rmModuli2_d_act_hom, pullback.lift_fst]))
    (g := 𝟙 Xsh.A_U)
    (e := fun k : RMTwoTorsionIndex P × RMComplexSpace F ↦
      Over.homMk ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U)
        (Xsh.ηU (Xsh.τ₀, k.1))).pointEquiv ((Xsh.u (Xsh.τ₀, k.1)).expMap k.2)).left (by
        have hw := ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U)
          (Xsh.ηU (Xsh.τ₀, k.1))).pointEquiv ((Xsh.u (Xsh.τ₀, k.1)).expMap k.2)).w
        simp only [Over.map_obj_hom, Over.tensorUnit_hom] at hw
        exact hw.trans (Category.id_comp _)))
    ⟨Xsh.eU_sep.1, h_dense⟩ fun ⟨δ₀, z⟩ ↦ Over.OverMorphism.ext ?_
  let gbc₀ := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))
  let x : Spec (.of ℂ) ⟶ Xsh.A_U.left := (gbc₀.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap z)).left
  have hx_hom : x ≫ Xsh.A_U.hom = Xsh.ηU (Xsh.τ₀, δ₀) := by
    have hw := (gbc₀.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap z)).w
    simp only [Over.map_obj_hom, Over.tensorUnit_hom] at hw
    exact hw.trans (Category.id_comp _)
  have h_comp : x ≫ (pullback.lift Xsh.A_U.hom (𝟙 Xsh.A_U.left) (by simp) :
        Xsh.A_U.left ⟶ pullback (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh)) =
      (pullback.lift (Xsh.ηU (Xsh.τ₀, δ₀)) x (by rw [← Category.assoc, hx_hom]) :
        Spec (.of ℂ) ⟶ pullback (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh)) := by
    apply pullback.hom_ext <;> simp [hx_hom]
  change x ≫ pullback.lift Xsh.A_U.hom (𝟙 Xsh.A_U.left) _ ≫ rmModuli2_d_act Xsh φ = x ≫ 𝟙 Xsh.A_U.left
  rw [Category.comp_id, ← Category.assoc, h_comp]
  exact rmModuli2_d_act_at Xsh φ hφ_pts (Xsh.ηU (Xsh.τ₀, δ₀)) x
    (by rw [← Category.assoc, hx_hom]) δ₀ δ₀ rfl z rfl

lemma rmModuli2_d_act_assoc
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (φ : (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U ≅
      (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U)
    (hφ_pts : ∀ (δ₀ δ : RMTwoTorsionIndex P) (y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)
      (hy : y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU (Xsh.τ₀, δ₀))
      (hδ : y ≫ rmShiftedAct Xsh = Xsh.ηU (Xsh.τ₀, δ₀ + δ)) (z : RMComplexSpace F),
      (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv
          ((Xsh.u (Xsh.τ₀, δ₀)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ)) =
        Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy) →
      rmShiftedA1Pt Xsh y hy z ≫ φ.hom = rmShiftedA2Pt Xsh y hδ z) :
    let π := rmModuli2π Xsh
    let d_act := rmModuli2_d_act Xsh φ
    pullback.lift (pullback.fst π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π))
        (pullback.snd π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π) ≫ d_act)
        (by
          dsimp only [d_act]
          rw [← Category.assoc, Category.assoc _ (rmModuli2_d_act Xsh φ) Xsh.A_U.hom,
            rmModuli2_d_act_hom, Category.assoc]
          exact pullback.condition) ≫ d_act =
      pullback.lift (pullback.fst π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π))
        (pullback.snd π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π) ≫ pullback.snd π (Xsh.A_U.hom ≫ π))
        (by rw [Category.assoc, ← pullback.condition (f := π) (g := Xsh.A_U.hom ≫ π)]; exact pullback.condition) ≫
        d_act := by
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let R := (rmShiftedTwoTorsion Xsh).carrier
  let π := rmModuli2π Xsh
  let A₂ := (Over.pullback p₂).obj Xsh.A_U
  let d_act := rmModuli2_d_act Xsh φ
  have hd_act_hom : d_act ≫ Xsh.A_U.hom = pullback.fst π (Xsh.A_U.hom ≫ π) := rmModuli2_d_act_hom Xsh φ
  have hkp : IsKernelPair π p₁ p₂ := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  let T₃ := pullback π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π)
  let f_r23 : T₃ ⟶ R := pullback.snd π _ ≫ rmModuli2_r_act Xsh
  let f_r12 : T₃ ⟶ R := hkp.lift (pullback.fst π _) (f_r23 ≫ p₁) (by
    rw [show (f_r23 ≫ p₁) ≫ π = pullback.snd π _ ≫ (rmModuli2_r_act Xsh ≫ p₁) ≫ π by
      simp [f_r23, Category.assoc], rmModuli2_r_act_p₁]
    exact pullback.condition)
  let f_a2 : T₃ ⟶ A₂.left := pullback.snd π _ ≫ (rmModuli2_isoA2 Xsh).hom
  have hT3_hom : f_r12 ≫ p₂ = f_a2 ≫ A₂.hom ≫ p₁ := by
    rw [hkp.lift_snd]; dsimp only [f_a2, f_r23]
    rw [← Category.assoc (pullback.snd π _ ≫ _) A₂.hom p₁, Category.assoc _ _ A₂.hom,
      rmModuli2_isoA2_hom_snd]
  let isoT3_hom : T₃ ⟶ pullback p₂ (A₂.hom ≫ p₁) := pullback.lift f_r12 f_a2 hT3_hom
  let g_s1 : pullback p₂ (A₂.hom ≫ p₁) ⟶ Xsh.U_sh.toScheme := pullback.fst p₂ (A₂.hom ≫ p₁) ≫ p₁
  let g_p2 : pullback p₂ (A₂.hom ≫ p₁) ⟶ pullback π (Xsh.A_U.hom ≫ π) :=
    pullback.snd p₂ (A₂.hom ≫ p₁) ≫ (rmModuli2_isoA2 Xsh).inv
  have hT3_inv : g_s1 ≫ π = g_p2 ≫ pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π := by
    have h1 : g_s1 ≫ π = pullback.fst p₂ (A₂.hom ≫ p₁) ≫ p₂ ≫ π := by
      dsimp only [g_s1]; rw [Category.assoc, hkp.w]
    have h2 : g_p2 ≫ pullback.fst π (Xsh.A_U.hom ≫ π) =
        pullback.snd p₂ (A₂.hom ≫ p₁) ≫ pullback.snd Xsh.A_U.hom p₂ ≫ p₁ := by
      dsimp only [g_p2]; rw [Category.assoc, rmModuli2_isoA2_inv_fst]
    rw [h1, ← Category.assoc g_p2, h2, ← Category.assoc (pullback.fst p₂ _), pullback.condition,
      Category.assoc, Category.assoc]
    rfl
  let isoT3_inv : pullback p₂ (A₂.hom ≫ p₁) ⟶ T₃ := pullback.lift g_s1 g_p2 hT3_inv
  have hisoT3_inv_hom : isoT3_inv ≫ isoT3_hom = 𝟙 (pullback p₂ (A₂.hom ≫ p₁)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply hkp.hom_ext
      · rw [Category.assoc, hkp.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, hkp.lift_snd]
        dsimp only [f_r23]
        rw [← Category.assoc _ (pullback.snd π _ ≫ rmModuli2_r_act Xsh) p₁, ← Category.assoc isoT3_inv,
          pullback.lift_snd]
        dsimp only [g_p2]
        rw [Category.assoc _ (rmModuli2_isoA2 Xsh).inv, rmModuli2_isoA2_inv_r_act,
          Category.assoc (pullback.snd p₂ (A₂.hom ≫ p₁))]
        exact pullback.condition.symm
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      dsimp only [f_a2, g_p2]
      rw [pullback.lift_snd_assoc, Category.assoc, (rmModuli2_isoA2 Xsh).inv_hom_id, Category.comp_id]
  have hisoT3_hom_inv : isoT3_hom ≫ isoT3_inv = 𝟙 T₃ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      dsimp only [g_s1]; rw [pullback.lift_fst_assoc, hkp.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
      dsimp only [g_p2, f_a2]; rw [pullback.lift_snd_assoc, Category.assoc, (rmModuli2_isoA2 Xsh).hom_inv_id, Category.comp_id]
  have : IsIso isoT3_hom := ⟨⟨isoT3_inv, hisoT3_hom_inv, hisoT3_inv_hom⟩⟩
  let isoT3 := asIso isoT3_hom
  have : IsIso isoT3.inv := inferInstance
  obtain ⟨Z, pt, hpt_sep, hpt_desc⟩ := rmShifted_A2_pull_p1_isSeparatingFamily Xsh
  have : IsReduced (pullback p₂ (A₂.hom ≫ p₁)) := hpt_sep.1
  have hT3_sep : New.IsSeparatingFamily fun z : Z ↦ pt z ≫ isoT3.inv :=
    ⟨isReduced_of_isOpenImmersion isoT3.hom, by
      have hfn : (fun z : Z ↦ isoT3.inv (pt z (IsLocalRing.closedPoint ℂ))) =
          fun z : Z ↦ (pt z ≫ isoT3.inv) (IsLocalRing.closedPoint ℂ) := rfl
      dsimp only [New.IsDenseFamily, DenseRange]; rw [← hfn]
      exact isoT3.inv.surjective.denseRange.comp hpt_sep.2 isoT3.inv.continuous⟩
  have : IsProper Xsh.A_U.hom := Xsh.embeds.isProper
  let src_T3 := Over.mk (pullback.fst π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π))
  refine congrArg Over.Hom.left <| New.IsSeparatingFamily.hom_ext
    (S := Xsh.U_sh.toScheme) (G := Xsh.A_U) (X := src_T3)
    (f := Over.homMk (pullback.lift (pullback.fst π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π))
        (pullback.snd π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π) ≫ d_act)
        (by rw [Category.assoc, reassoc_of% hd_act_hom]; exact pullback.condition) ≫ d_act)
      ((Category.assoc _ d_act Xsh.A_U.hom).trans
        ((congrArg (_ ≫ ·) hd_act_hom).trans (pullback.lift_fst _ _ _))))
    (g := Over.homMk (pullback.lift (pullback.fst π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π))
        (pullback.snd π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π) ≫ pullback.snd π (Xsh.A_U.hom ≫ π))
        (by rw [Category.assoc, ← pullback.condition (f := π) (g := Xsh.A_U.hom ≫ π)]; exact pullback.condition) ≫ d_act)
      (by rw [Category.assoc _ d_act Xsh.A_U.hom, hd_act_hom, pullback.lift_fst]; rfl))
    (e := fun z : Z ↦ (Over.homMk (pt z ≫ isoT3.inv) rfl :
      Over.mk ((pt z ≫ isoT3.inv) ≫ pullback.fst π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π)) ⟶ src_T3))
    hT3_sep fun z ↦ Over.OverMorphism.ext ?_
  obtain ⟨r₁₂, r₂₃, δ₀, δ₁₂, δ₂₃, v, hr₁₂_p2, hr₂₃_p1, hr₂₃_p2, hr₁₂_p1, hptz⟩ := hpt_desc z
  let gbc₂₃ := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀ + δ₂₃))
  let x : Spec (.of ℂ) ⟶ Xsh.A_U.left := (gbc₂₃.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀ + δ₂₃)).expMap v)).left
  have hx_eq : x = (gbc₂₃.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀ + δ₂₃)).expMap v)).left := rfl
  have hx_hom : x ≫ Xsh.A_U.hom = Xsh.ηU (Xsh.τ₀, δ₀ + δ₂₃) := by
    have hw := (gbc₂₃.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀ + δ₂₃)).expMap v)).w
    simp only [Over.map_obj_hom, Over.tensorUnit_hom] at hw
    exact hw.trans (Category.id_comp _)
  let s₁ := Xsh.ηU (Xsh.τ₀, δ₀ + δ₁₂)
  let s₂ := Xsh.ηU (Xsh.τ₀, δ₀)
  have hisoT3_inv : isoT3.inv = isoT3_inv := by
    rw [← cancel_mono isoT3.hom, isoT3.inv_hom_id]; exact hisoT3_inv_hom.symm
  have h_s1 : (pt z ≫ isoT3.inv) ≫ pullback.fst π _ = s₁ := by
    rw [hptz, Category.assoc, hisoT3_inv]
    dsimp only [isoT3_inv, g_s1]
    rw [pullback.lift_fst, ← Category.assoc, pullback.lift_fst]; exact hr₁₂_p1
  have h_p2_eq : (pt z ≫ isoT3.inv) ≫ pullback.snd π _ =
      pullback.lift s₂ x (by
        dsimp only [s₂]; rw [← Category.assoc, hx_hom, ← hr₂₃_p2, Category.assoc, ← hkp.w,
          ← Category.assoc, hr₂₃_p1]) := by
    rw [hptz, Category.assoc, hisoT3_inv]
    dsimp only [isoT3_inv, g_p2, π]
    rw [pullback.lift_snd]; apply pullback.hom_ext
    · have h_a2_p2 : (rmShiftedA2Pt Xsh r₂₃ hr₂₃_p2 v).left ≫ pullback.snd Xsh.A_U.hom p₂ = r₂₃ :=
        Over.w _
      rw [Category.assoc _ (pullback.snd p₂ (A₂.hom ≫ p₁) ≫ (rmModuli2_isoA2 Xsh).inv),
        Category.assoc (pullback.snd p₂ (A₂.hom ≫ p₁)) (rmModuli2_isoA2 Xsh).inv,
        rmModuli2_isoA2_inv_fst, pullback.lift_snd_assoc, pullback.lift_fst,
        show (rmShiftedA2Pt Xsh r₂₃ hr₂₃_p2 v).left ≫ pullback.snd Xsh.A_U.hom p₂ ≫ p₁ =
          r₂₃ ≫ p₁ from by rw [← Category.assoc, h_a2_p2],
        hr₂₃_p1]
    · rw [Category.assoc _ (pullback.snd p₂ (A₂.hom ≫ p₁) ≫ (rmModuli2_isoA2 Xsh).inv),
        Category.assoc (pullback.snd p₂ (A₂.hom ≫ p₁)) (rmModuli2_isoA2 Xsh).inv,
        rmModuli2_isoA2_inv_snd, pullback.lift_snd_assoc, pullback.lift_snd]
      dsimp only [rmShiftedA2Pt]; simp only [Over.homMk_left]; erw [pullback.lift_fst]
  have h_d2 : (pt z ≫ isoT3.inv) ≫ pullback.snd π _ ≫ d_act =
      ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv
        ((Xsh.u (Xsh.τ₀, δ₀)).expMap v)).left := by
    rw [← Category.assoc, h_p2_eq]
    exact rmModuli2_d_act_at Xsh φ hφ_pts s₂ x _ δ₀ (δ₀ + δ₂₃) rfl v hx_eq
  have h_s2x : (pt z ≫ isoT3.inv) ≫ pullback.snd π _ ≫ pullback.snd π (Xsh.A_U.hom ≫ π) = x := by
    rw [← Category.assoc, h_p2_eq, pullback.lift_snd]
  have hL_comp : (pt z ≫ isoT3.inv) ≫
      (pullback.lift (pullback.fst π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π))
        (pullback.snd π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π) ≫ d_act)
        (by rw [Category.assoc, reassoc_of% hd_act_hom]; exact pullback.condition) :
        T₃ ⟶ pullback π (Xsh.A_U.hom ≫ π)) =
      (pullback.lift s₁ ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U)
        (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap v)).left
        (by have hw := ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U)
              (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap v)).w
            simp only [Over.map_obj_hom, Over.tensorUnit_hom] at hw
            rw [← Category.assoc _ _ π, hw]; erw [Category.id_comp]
            dsimp only [s₁]
            rw [← hr₁₂_p1, Category.assoc, hkp.w, ← Category.assoc, hr₁₂_p2, hr₂₃_p1]) :
        Spec (.of ℂ) ⟶ pullback π (Xsh.A_U.hom ≫ π)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, h_s1]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, h_d2]
  have hR_comp : (pt z ≫ isoT3.inv) ≫
      (pullback.lift (pullback.fst π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π))
        (pullback.snd π (pullback.fst π (Xsh.A_U.hom ≫ π) ≫ π) ≫ pullback.snd π (Xsh.A_U.hom ≫ π))
        (by rw [Category.assoc, ← pullback.condition (f := π) (g := Xsh.A_U.hom ≫ π)]; exact pullback.condition) :
        T₃ ⟶ pullback π (Xsh.A_U.hom ≫ π)) =
      (pullback.lift s₁ x (by
        dsimp only [s₁]
        rw [← Category.assoc, hx_hom, ← hr₂₃_p2, Category.assoc, ← hkp.w, ← Category.assoc,
          ← hr₁₂_p2, Category.assoc, ← hkp.w, ← Category.assoc, hr₁₂_p1]) :
        Spec (.of ℂ) ⟶ pullback π (Xsh.A_U.hom ≫ π)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, h_s1]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, h_s2x]
  change (pt z ≫ isoT3.inv) ≫ _ ≫ d_act = (pt z ≫ isoT3.inv) ≫ _ ≫ d_act
  rw [← Category.assoc, hL_comp, rmModuli2_d_act_at Xsh φ hφ_pts s₁ _ _ (δ₀ + δ₁₂) δ₀ rfl v rfl,
    ← Category.assoc, hR_comp, rmModuli2_d_act_at Xsh φ hφ_pts s₁ x _ (δ₀ + δ₁₂) (δ₀ + δ₂₃) rfl v hx_eq]


end Lib.HilbertModularForms.Geometry.Engine
