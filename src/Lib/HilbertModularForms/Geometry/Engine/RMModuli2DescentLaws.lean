module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2DescentAct
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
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

lemma rmModuli2_d_act_one
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (φ : (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U ≅
      (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U)
    (hφ_mon :
      letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
      letI : GrpObj ((Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U) :=
        ((Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).mapGrp.obj (Grp.mk Xsh.A_U)).grp
      letI : GrpObj ((Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U) :=
        ((Over.pullback (rmShiftedAct Xsh)).mapGrp.obj (Grp.mk Xsh.A_U)).grp
      IsMonHom φ.hom) :
    let π := rmModuli2π Xsh
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    pullback.lift (pullback.fst π π) (pullback.snd π π ≫ η[Xsh.A_U].left)
        (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp [π])) ≫
      rmModuli2_d_act Xsh φ = pullback.fst π π ≫ η[Xsh.A_U].left := by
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
  have : IsMonHom φ.inv := rm_isMonHom_inv_iso φ
  have hkp : IsKernelPair π p₁ p₂ := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  let eR_inv : pullback π π ⟶ R := hkp.lift (pullback.fst π π) (pullback.snd π π) pullback.condition
  have heR1 : eR_inv ≫ p₁ = pullback.fst π π := hkp.lift_fst _ _ _
  have heR2 : eR_inv ≫ p₂ = pullback.snd π π := hkp.lift_snd _ _ _
  have hη1 : η[A₁].left ≫ q₁ = p₁ ≫ η[Xsh.A_U].left := by
    have h := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst p₁ (Grp.mk Xsh.A_U) (𝟙_ (Over R))
    change (1 : 𝟙_ (Over R) ⟶ A₁).left ≫ q₁ = (𝟙_ (Over R)).hom ≫ p₁ ≫ (1 : 𝟙_ _ ⟶ Xsh.A_U).left at h
    simp only [Hom.one_def, Over.tensorUnit_hom, Over.comp_left, Over.toUnit_left] at h
    exact h
  have hη2 : η[A₂].left ≫ q₂ = p₂ ≫ η[Xsh.A_U].left := by
    have h := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst p₂ (Grp.mk Xsh.A_U) (𝟙_ (Over R))
    change (1 : 𝟙_ (Over R) ⟶ A₂).left ≫ q₂ = (𝟙_ (Over R)).hom ≫ p₂ ≫ (1 : 𝟙_ _ ⟶ Xsh.A_U).left at h
    simp only [Hom.one_def, Over.tensorUnit_hom, Over.comp_left, Over.toUnit_left] at h
    exact h
  have h1 : pullback.lift (pullback.fst π π) (pullback.snd π π ≫ η[Xsh.A_U].left)
        (by rw [Category.assoc, Over.w_assoc]; exact pullback.condition.trans (by simp [π])) ≫
        (rmModuli2_isoA2 Xsh).hom =
      eR_inv ≫ η[A₂].left := by
    apply pullback.hom_ext
    · rw [Category.assoc, rmModuli2_isoA2_hom_fst, pullback.lift_snd, Category.assoc, hη2,
        ← Category.assoc, heR2]
    · rw [Category.assoc,
        show (rmModuli2_isoA2 Xsh).hom ≫ pullback.snd Xsh.A_U.hom p₂ = rmModuli2_r_act Xsh from
          rmModuli2_isoA2_hom_snd Xsh,
        show (eR_inv ≫ η[A₂].left) ≫ pullback.snd Xsh.A_U.hom p₂ =
          eR_inv ≫ (η[A₂].left ≫ A₂.hom) from Category.assoc _ _ _,
        show η[A₂].left ≫ A₂.hom = 𝟙 R from Over.w η[A₂], Category.comp_id]
      apply hkp.hom_ext
      · rw [Category.assoc, rmModuli2_r_act_p₁, pullback.lift_fst, heR1]
      · rw [Category.assoc, rmModuli2_r_act_p₂, pullback.lift_snd_assoc, Category.assoc,
          show η[Xsh.A_U].left ≫ Xsh.A_U.hom = 𝟙 Xsh.U_sh.toScheme from
            (Over.w η[Xsh.A_U]).trans Over.tensorUnit_hom,
          Category.comp_id, heR2]
  change _ ≫ ((rmModuli2_isoA2 Xsh).hom ≫ φ.inv.left ≫ q₁) = _
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc η[A₂].left φ.inv.left q₁,
    ← Over.comp_left, IsMonHom.one_hom, hη1, ← Category.assoc, heR1]

lemma rmModuli2_d_act_mul
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (φ : (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U ≅
      (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U)
    (hφ_mon :
      letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
      letI : GrpObj ((Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U) :=
        ((Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).mapGrp.obj (Grp.mk Xsh.A_U)).grp
      letI : GrpObj ((Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U) :=
        ((Over.pullback (rmShiftedAct Xsh)).mapGrp.obj (Grp.mk Xsh.A_U)).grp
      IsMonHom φ.hom) :
    let π := rmModuli2π Xsh
    letI : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    ∀ (T : Scheme.{0}) (s : T ⟶ Xsh.U_sh.toScheme) (a b : T ⟶ Xsh.A_U.left)
        (ha : s ≫ π = a ≫ Xsh.A_U.hom ≫ π) (hb : a ≫ Xsh.A_U.hom = b ≫ Xsh.A_U.hom),
      let sa := pullback.lift s a ha ≫ rmModuli2_d_act Xsh φ
      let sb := pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ rmModuli2_d_act Xsh φ
      pullback.lift s (pullback.lift a b hb ≫ μ[Xsh.A_U].left)
          (by
            rw [Category.assoc, Over.w_assoc]
            change s ≫ π =
              (pullback.lift a b hb ≫ pullback.fst Xsh.A_U.hom Xsh.A_U.hom) ≫
                Xsh.A_U.hom ≫ π
            rw [pullback.lift_fst, ha]) ≫ rmModuli2_d_act Xsh φ =
        pullback.lift sa sb (by
          dsimp only [sa, sb]
          rw [Category.assoc, rmModuli2_d_act_hom, Category.assoc, rmModuli2_d_act_hom]
          change pullback.lift s a ha ≫ pullback.fst π (Xsh.A_U.hom ≫ π) =
            pullback.lift s b _ ≫ pullback.fst π (Xsh.A_U.hom ≫ π)
          rw [pullback.lift_fst, pullback.lift_fst]) ≫ μ[Xsh.A_U].left := by
  dsimp only
  intro T s a b ha hb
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
  have : IsMonHom φ.inv := rm_isMonHom_inv_iso φ
  have hkp : IsKernelPair π p₁ p₂ := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  let r : T ⟶ R := hkp.lift s (a ≫ Xsh.A_U.hom) (by rw [Category.assoc]; exact ha)
  have hr1 : r ≫ p₁ = s := hkp.lift_fst _ _ _
  have hr2 : r ≫ p₂ = a ≫ Xsh.A_U.hom := hkp.lift_snd _ _ _
  have hr2b : r ≫ p₂ = b ≫ Xsh.A_U.hom := hr2.trans hb
  let a₂ : Over.mk r ⟶ A₂ := Over.homMk (pullback.lift a r hr2.symm) (pullback.lift_snd _ _ _)
  let b₂ : Over.mk r ⟶ A₂ := Over.homMk (pullback.lift b r hr2b.symm) (pullback.lift_snd _ _ _)
  have ha₂_iso : pullback.lift s a ha ≫ (rmModuli2_isoA2 Xsh).hom = a₂.left := by
    apply pullback.hom_ext
    · rw [Category.assoc, rmModuli2_isoA2_hom_fst, pullback.lift_snd]
      dsimp only [a₂]; exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, show (rmModuli2_isoA2 Xsh).hom ≫ pullback.snd Xsh.A_U.hom p₂ = rmModuli2_r_act Xsh from
        rmModuli2_isoA2_hom_snd Xsh]
      change pullback.lift s a ha ≫ rmModuli2_r_act Xsh =
        pullback.lift a r hr2.symm ≫ pullback.snd Xsh.A_U.hom p₂
      rw [pullback.lift_snd]
      apply hkp.hom_ext
      · rw [Category.assoc, rmModuli2_r_act_p₁, pullback.lift_fst, hr1]
      · rw [Category.assoc, rmModuli2_r_act_p₂, pullback.lift_snd_assoc, hr2]
  have hb₂_iso : pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫ (rmModuli2_isoA2 Xsh).hom = b₂.left := by
    apply pullback.hom_ext
    · rw [Category.assoc, rmModuli2_isoA2_hom_fst, pullback.lift_snd]
      dsimp only [b₂]; exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, show (rmModuli2_isoA2 Xsh).hom ≫ pullback.snd Xsh.A_U.hom p₂ = rmModuli2_r_act Xsh from
        rmModuli2_isoA2_hom_snd Xsh]
      change pullback.lift s b _ ≫ rmModuli2_r_act Xsh =
        pullback.lift b r hr2b.symm ≫ pullback.snd Xsh.A_U.hom p₂
      rw [pullback.lift_snd]
      apply hkp.hom_ext
      · rw [Category.assoc, rmModuli2_r_act_p₁, pullback.lift_fst, hr1]
      · rw [Category.assoc, rmModuli2_r_act_p₂, pullback.lift_snd_assoc, hr2b]
  have hmul₂_iso : pullback.lift s (pullback.lift a b hb ≫ μ[Xsh.A_U].left)
        (by
          rw [Category.assoc, Over.w_assoc]
          change s ≫ π =
            (pullback.lift a b hb ≫ pullback.fst Xsh.A_U.hom Xsh.A_U.hom) ≫
              Xsh.A_U.hom ≫ π
          rw [pullback.lift_fst, ha]) ≫ (rmModuli2_isoA2 Xsh).hom = (a₂ * b₂).left := by
    apply pullback.hom_ext
    · rw [Category.assoc, rmModuli2_isoA2_hom_fst, pullback.lift_snd]
      have hm := TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst p₂ (Grp.mk Xsh.A_U) (Over.mk r) a₂ b₂
      change (a₂ * b₂).left ≫ q₂ = _ at hm; rw [hm]
      congr 1; apply pullback.hom_ext
      · dsimp only [a₂, q₂]; rw [pullback.lift_fst, pullback.lift_fst]; exact (pullback.lift_fst a r hr2.symm).symm
      · dsimp only [b₂, q₂]; rw [pullback.lift_snd, pullback.lift_snd]; exact (pullback.lift_fst b r hr2b.symm).symm
    · rw [Category.assoc,
        show (rmModuli2_isoA2 Xsh).hom ≫ pullback.snd Xsh.A_U.hom p₂ = rmModuli2_r_act Xsh from
          rmModuli2_isoA2_hom_snd Xsh,
        show (a₂ * b₂).left ≫ pullback.snd Xsh.A_U.hom p₂ = r from Over.w (a₂ * b₂)]
      apply hkp.hom_ext
      · rw [Category.assoc, rmModuli2_r_act_p₁, pullback.lift_fst, hr1]
      · rw [Category.assoc, rmModuli2_r_act_p₂, pullback.lift_snd_assoc, Category.assoc, Over.w, hr2]
        change (pullback.lift a b hb ≫ pullback.fst _ _) ≫ Xsh.A_U.hom = _
        rw [pullback.lift_fst]
  have hsa_eq : (pullback.lift s a ha ≫ rmModuli2_d_act Xsh φ) = (a₂ ≫ φ.inv).left ≫ q₁ := by
    change (pullback.lift s a ha ≫ (rmModuli2_isoA2 Xsh).hom ≫ φ.inv.left ≫ q₁) = _
    rw [← Category.assoc, ha₂_iso, ← Category.assoc, Over.comp_left]
  have hsb_eq : (pullback.lift s b (ha.trans (by rw [← Category.assoc, hb, Category.assoc])) ≫
        rmModuli2_d_act Xsh φ) = (b₂ ≫ φ.inv).left ≫ q₁ := by
    change (pullback.lift s b _ ≫ (rmModuli2_isoA2 Xsh).hom ≫ φ.inv.left ≫ q₁) = _
    rw [← Category.assoc, hb₂_iso, ← Category.assoc, Over.comp_left]
  have hm_phi : (a₂ * b₂) ≫ φ.inv = (a₂ ≫ φ.inv) * (b₂ ≫ φ.inv) := by
    change (lift a₂ b₂ ≫ μ[A₂]) ≫ φ.inv = lift (a₂ ≫ φ.inv) (b₂ ≫ φ.inv) ≫ μ[A₁]
    have hlt : lift a₂ b₂ ≫ (φ.inv ⊗ₘ φ.inv) = lift (a₂ ≫ φ.inv) (b₂ ≫ φ.inv) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, hlt]
  change pullback.lift s (pullback.lift a b hb ≫ μ[Xsh.A_U].left) _ ≫
      ((rmModuli2_isoA2 Xsh).hom ≫ φ.inv.left ≫ q₁) = _
  rw [← Category.assoc, hmul₂_iso, ← Category.assoc, ← Over.comp_left, hm_phi]
  have hm1 := TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst p₁
    (Grp.mk Xsh.A_U) (Over.mk r) (a₂ ≫ φ.inv) (b₂ ≫ φ.inv)
  change ((a₂ ≫ φ.inv) * (b₂ ≫ φ.inv)).left ≫ q₁ = _ at hm1
  rw [hm1]
  exact congrArg (· ≫ μ[Xsh.A_U].left) (pullback.hom_ext
    (by rw [pullback.lift_fst, pullback.lift_fst]; exact hsa_eq.symm)
    (by rw [pullback.lift_snd, pullback.lift_snd]; exact hsb_eq.symm))

lemma rmModuli2_d_act_smul
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (φ : (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U ≅
      (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U)
    (hφ_smul : ∀ d : 𝓞 F,
      (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).map (d • 𝟙 Xsh.A_U) ≫ φ.hom =
        φ.hom ≫ (Over.pullback (rmShiftedAct Xsh)).map (d • 𝟙 Xsh.A_U)) :
    let π := rmModuli2π Xsh
    ∀ d : 𝓞 F,
      pullback.map π (Xsh.A_U.hom ≫ π) π (Xsh.A_U.hom ≫ π) (𝟙 _) (d • 𝟙 Xsh.A_U).left (𝟙 _)
          (by simp) (by simp) ≫ rmModuli2_d_act Xsh φ =
        rmModuli2_d_act Xsh φ ≫ (d • 𝟙 Xsh.A_U).left := by
  dsimp only
  intro d
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let π := rmModuli2π Xsh
  have hkp : IsKernelPair π p₁ p₂ := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  have hmap_iso :
      pullback.map π (Xsh.A_U.hom ≫ π) π (Xsh.A_U.hom ≫ π) (𝟙 _) (d • 𝟙 Xsh.A_U).left (𝟙 _)
          (by simp) (by simp) ≫ (rmModuli2_isoA2 Xsh).hom =
        (rmModuli2_isoA2 Xsh).hom ≫ ((Over.pullback p₂).map (d • 𝟙 Xsh.A_U)).left := by
    have hsnd : (rmModuli2_isoA2 Xsh).hom ≫ pullback.snd Xsh.A_U.hom (rmShiftedAct Xsh) =
        rmModuli2_r_act Xsh := rmModuli2_isoA2_hom_snd Xsh
    have hmap_q2 : ((Over.pullback p₂).map (d • 𝟙 Xsh.A_U)).left ≫ pullback.fst Xsh.A_U.hom p₂ =
        pullback.fst Xsh.A_U.hom p₂ ≫ (d • 𝟙 Xsh.A_U).left :=
      pullback.lift_fst _ _ _
    have hmap_snd : ((Over.pullback p₂).map (d • 𝟙 Xsh.A_U)).left ≫ pullback.snd Xsh.A_U.hom p₂ =
        pullback.snd Xsh.A_U.hom p₂ :=
      pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc _ (rmModuli2_isoA2 Xsh).hom, rmModuli2_isoA2_hom_fst, pullback.lift_snd,
        Category.assoc (rmModuli2_isoA2 Xsh).hom, hmap_q2, ← Category.assoc, rmModuli2_isoA2_hom_fst]
    · rw [Category.assoc _ (rmModuli2_isoA2 Xsh).hom, hsnd, Category.assoc (rmModuli2_isoA2 Xsh).hom,
        hmap_snd, hsnd]
      apply hkp.hom_ext
      · rw [Category.assoc _ (rmModuli2_r_act Xsh) p₁, rmModuli2_r_act_p₁, pullback.lift_fst,
          Category.comp_id]
      · rw [Category.assoc _ (rmModuli2_r_act Xsh) p₂, rmModuli2_r_act_p₂,
          ← Category.assoc _ (pullback.snd π _), pullback.lift_snd, Category.assoc _ _ Xsh.A_U.hom,
          Over.w, ← rmModuli2_r_act_p₂]
  have hsmul_inv :
      ((Over.pullback p₂).map (d • 𝟙 Xsh.A_U)) ≫ φ.inv =
        φ.inv ≫ ((Over.pullback p₁).map (d • 𝟙 Xsh.A_U)) := by
    dsimp only [p₁, p₂]
    rw [← cancel_epi φ.hom, ← Category.assoc φ.hom, ← hφ_smul d, Category.assoc _ φ.hom φ.inv,
      φ.hom_inv_id, Category.comp_id, ← Category.assoc φ.hom φ.inv, φ.hom_inv_id, Category.id_comp]
  have hmap_q1 :
      ((Over.pullback p₁).map (d • 𝟙 Xsh.A_U)).left ≫ pullback.fst Xsh.A_U.hom p₁ =
        pullback.fst Xsh.A_U.hom p₁ ≫ (d • 𝟙 Xsh.A_U).left :=
    pullback.lift_fst _ _ _
  dsimp only [rmModuli2_d_act]
  rw [← Category.assoc, hmap_iso, Category.assoc, ← Category.assoc _ φ.inv.left,
    ← Over.comp_left, hsmul_inv, Over.comp_left, Category.assoc, hmap_q1]
  dsimp only [p₁]; simp only [Category.assoc]


end Lib.HilbertModularForms.Geometry.Engine
