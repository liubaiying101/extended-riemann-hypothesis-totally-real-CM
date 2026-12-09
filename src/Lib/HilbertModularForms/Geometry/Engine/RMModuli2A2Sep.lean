module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2SepFamily
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Dense
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2PullbackGrpIso
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.CategoryTheory.EquivalenceRelation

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

lemma rmShifted_A2_pull_p1_isSeparatingFamily
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
    let p₂ := rmShiftedAct Xsh
    let R := (rmShiftedTwoTorsion Xsh).carrier
    let A₂ := (Over.pullback p₂).obj Xsh.A_U
    ∃ (Z : Type) (pt : Z → (Spec (.of ℂ) ⟶ pullback p₂ (A₂.hom ≫ p₁))),
      New.IsSeparatingFamily pt ∧
      (∀ z : Z, ∃ (r₁₂ r₂₃ : Spec (.of ℂ) ⟶ R) (δ₀ δ₁₂ δ₂₃ : RMTwoTorsionIndex P) (v : RMComplexSpace F)
          (h₁ : r₁₂ ≫ p₂ = r₂₃ ≫ p₁)
          (_hr₂₃ : r₂₃ ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀))
          (hr₂₃' : r₂₃ ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ₀ + δ₂₃))
          (_hr₁₂ : r₁₂ ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀ + δ₁₂)),
        pt z = pullback.lift r₁₂ (rmShiftedA2Pt Xsh r₂₃ hr₂₃' v).left (by
          change r₁₂ ≫ p₂ = (rmShiftedA2Pt Xsh r₂₃ hr₂₃' v).left ≫ A₂.hom ≫ p₁
          rw [← Category.assoc]; erw [Over.w]
          exact h₁)) := by
  dsimp only
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let R := (rmShiftedTwoTorsion Xsh).carrier
  let A₁ := (Over.pullback p₁).obj Xsh.A_U
  let A₂ := (Over.pullback p₂).obj Xsh.A_U
  have hrel : IsEquivalenceRelation p₁ p₂ := (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.1
  let s := hrel.symm
  have hs_inv : s ≫ s = 𝟙 R := hrel.hom_ext
    (by rw [Category.assoc, hrel.symmetry₁, hrel.symmetry₂, Category.id_comp])
    (by rw [Category.assoc, hrel.symmetry₂, hrel.symmetry₁, Category.id_comp])
  have : IsIso s := ⟨s, hs_inv, hs_inv⟩
  have := (rmShiftedTwoTorsion Xsh).finite
  have := (rmShiftedTwoTorsion Xsh).flat
  have := (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
  have : IsFinite p₂ := hrel.symmetry₁ ▸ MorphismProperty.comp_mem _ s p₁ inferInstance inferInstance
  have : Flat p₂ := hrel.symmetry₁ ▸ MorphismProperty.comp_mem _ s p₁ inferInstance inferInstance
  have : LocallyOfFinitePresentation p₂ :=
    hrel.symmetry₁ ▸ MorphismProperty.comp_mem _ s p₁ inferInstance inferInstance
  have : LocallyOfFiniteType p₂ := inferInstance
  have := (rmShiftedLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO Csh).2
  have : IsLocallyNoetherian Xsh.U_sh.toScheme := LocallyOfFiniteType.isLocallyNoetherian Xsh.U_sh.ι
  have : Smooth Xsh.A_U.hom := Xsh.isAbelian.toSmooth
  have : Flat A₂.hom := MorphismProperty.of_isPullback (IsPullback.of_hasPullback Xsh.A_U.hom p₂) inferInstance
  have : LocallyOfFinitePresentation A₂.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback Xsh.A_U.hom p₂) inferInstance
  have : Flat (A₂.hom ≫ p₁) := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : LocallyOfFiniteType (A₂.hom ≫ p₁) := inferInstance
  obtain ⟨φ, -, -, -, hφ_pts⟩ := exists_rmShifted_pb_grpIso Xsh
  let W_dom := { y : Spec (.of ℂ) ⟶ R // ∃ δ₀, y ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀) }
  let W := W_dom × RMComplexSpace F
  let s_pt (k : W) : Spec (.of ℂ) ⟶ Xsh.U_sh.toScheme := k.1.1 ≫ p₁
  let y_pt (k : W) : Over.mk (s_pt k) ⟶ Over.mk (A₂.hom ≫ p₁) :=
    Over.homMk (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2 ≫ φ.hom).left (by
      change (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2 ≫ φ.hom).left ≫ A₂.hom ≫ p₁ = s_pt k
      rw [← Category.assoc, Over.w]; rfl)
  have h_sep_A1 := rmShifted_A1_isSeparatingFamily Xsh
  have hy_sep : New.IsSeparatingFamily fun k : W ↦ (y_pt k).left := by
    have : IsReduced A₁.left := h_sep_A1.1
    have : IsReduced A₂.left := isReduced_of_isOpenImmersion φ.inv.left
    have h_fn : (fun k : W ↦ φ.hom.left ((rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2).left
        (IsLocalRing.closedPoint ℂ))) = fun k : W ↦ (y_pt k).left (IsLocalRing.closedPoint ℂ) := by
      ext k; rfl
    refine ⟨this, ?_⟩
    dsimp only [New.IsDenseFamily, DenseRange]
    rw [← h_fn]
    exact φ.hom.left.surjective.denseRange.comp h_sep_A1.2 φ.hom.left.continuous
  classical
  let V := Spec (.of ℂ) ⟶ R
  let e_pt (k : W) (v : V) : Over.mk (s_pt k) ⟶ Over.mk p₂ :=
    if h : v ≫ p₂ = s_pt k then Over.homMk v h else Over.homMk (s_pt k ≫ hrel.refl) (by simp)
  have he_fib (k : W) : New.IsDenseFamily fun v : V ↦
      (pullback.lift (e_pt k v).left (𝟙 (Spec (.of ℂ))) (by simpa [Category.id_comp] using (e_pt k v).w) :
        Spec (.of ℂ) ⟶ pullback p₂ (s_pt k)) := by
    dsimp only [New.IsDenseFamily]
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro x
    rw [mem_closure_iff]
    intro U hUo hxU
    let P_fib := Over.mk (pullback.snd p₂ (s_pt k))
    have : LocallyOfFiniteType P_fib.hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback p₂ (s_pt k)) inferInstance
    obtain ⟨pt, hpt⟩ := New.exists_point_mem P_fib hUo.isLocallyClosed ⟨x, hxU⟩
    let v : V := pt.left ≫ pullback.fst p₂ (s_pt k)
    have hv : v ≫ p₂ = s_pt k := by
      dsimp only [v]
      rw [Category.assoc, pullback.condition]
      have hw := pt.w
      simp only [Over.tensorUnit_hom, P_fib, Over.mk_hom] at hw
      rw [← Category.assoc, hw, Category.id_comp]
    have hev : (e_pt k v).left = v := by simp [e_pt, hv]
    have hpt_eq : (pullback.lift (e_pt k v).left (𝟙 (Spec (.of ℂ)))
          (by simpa [Category.id_comp] using (e_pt k v).w) : Spec (.of ℂ) ⟶ pullback p₂ (s_pt k)) =
        pt.left := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hev]
      · rw [pullback.lift_snd]; exact pt.w.symm
    refine ⟨pt.left (default : Spec (.of ℂ)), hpt, v, ?_⟩
    dsimp only
    rw [hpt_eq, Subsingleton.elim (IsLocalRing.closedPoint ℂ) (default : Spec (.of ℂ))]
  have : Flat (Over.mk p₂).hom := (inferInstance : Flat p₂)
  have : LocallyOfFiniteType (Over.mk p₂).hom := (inferInstance : LocallyOfFiniteType p₂)
  have : Flat (Over.mk (A₂.hom ≫ p₁)).hom := (inferInstance : Flat (A₂.hom ≫ p₁))
  have : LocallyOfFiniteType (Over.mk (A₂.hom ≫ p₁)).hom :=
    (inferInstance : LocallyOfFiniteType (A₂.hom ≫ p₁))
  have hprod := New.IsSeparatingFamily.prod (A := Over.mk p₂) (B := Over.mk (A₂.hom ≫ p₁))
    (ξ := fun δ₀ ↦ Xsh.ηU (Xsh.τ₀, δ₀)) hy_sep Xsh.τ₀_dense (rmShiftedTwoTorsion_isReduced_and_dense Xsh).1 he_fib
  refine ⟨W × V, fun z ↦ (CartesianMonoidalCategory.lift (e_pt z.1 z.2) (y_pt z.1)).left, hprod, ?_⟩
  rintro ⟨⟨w, z_c⟩, v⟩
  obtain ⟨δ₂₃, hδ₂₃, hexp₂₃⟩ := rmShifted_twoTorsion_lift_spec Xsh w.1 w.2.choose_spec
  let r₁₂ : Spec (.of ℂ) ⟶ R := (e_pt (w, z_c) v).left
  have hr₁₂_p2 : r₁₂ ≫ p₂ = w.1 ≫ p₁ := (e_pt (w, z_c) v).w
  have hr₁₂_s_p1 : (r₁₂ ≫ s) ≫ p₁ = Xsh.ηU (Xsh.τ₀, w.2.choose) := by
    rw [Category.assoc, hrel.symmetry₁, hr₁₂_p2]; exact w.2.choose_spec
  obtain ⟨δ₁₂, hδ₁₂, -⟩ := rmShifted_twoTorsion_lift_spec Xsh (r₁₂ ≫ s) hr₁₂_s_p1
  have hr₁₂_p1 : r₁₂ ≫ p₁ = Xsh.ηU (Xsh.τ₀, w.2.choose + δ₁₂) := by
    rw [← hδ₁₂, Category.assoc, hrel.symmetry₂]
  have h_a2 : rmShiftedA1Pt Xsh w.1 w.2.choose_spec z_c ≫ φ.hom =
      rmShiftedA2Pt Xsh w.1 hδ₂₃ z_c :=
    hφ_pts w.2.choose δ₂₃ w.1 w.2.choose_spec hδ₂₃ z_c hexp₂₃
  refine ⟨r₁₂, w.1, w.2.choose, δ₁₂, δ₂₃, z_c, hr₁₂_p2, w.2.choose_spec, hδ₂₃, hr₁₂_p1, ?_⟩
  apply pullback.hom_ext
  · dsimp only
    rw [Over.lift_left]; erw [pullback.lift_fst, pullback.lift_fst]
  · dsimp only
    rw [Over.lift_left]; erw [pullback.lift_snd, pullback.lift_snd]
    exact congrArg Over.Hom.left h_a2

noncomputable def rmModuli2_r_act
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    pullback (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) ⟶ (rmShiftedTwoTorsion Xsh).carrier :=
  have hkp := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  hkp.lift (pullback.fst (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh))
    (pullback.snd (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) ≫ Xsh.A_U.hom)
    (by rw [Category.assoc]; exact pullback.condition)

lemma rmModuli2_r_act_p₁
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    rmModuli2_r_act Xsh ≫ (rmShiftedTwoTorsion Xsh).structureMap =
      pullback.fst (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) :=
  (rmModuli2_quotient_props Xsh).2.2.2.2.1.lift_fst _ _ _

lemma rmModuli2_r_act_p₂
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    rmModuli2_r_act Xsh ≫ rmShiftedAct Xsh =
      pullback.snd (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) ≫ Xsh.A_U.hom :=
  (rmModuli2_quotient_props Xsh).2.2.2.2.1.lift_snd _ _ _

noncomputable def rmModuli2_isoA2
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    pullback (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) ≅
      ((Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U).left :=
  have hkp := (rmModuli2_quotient_props Xsh).2.2.2.2.1
  { hom := pullback.lift (pullback.snd (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh))
      (rmModuli2_r_act Xsh) (rmModuli2_r_act_p₂ Xsh).symm
    inv := pullback.lift (pullback.snd Xsh.A_U.hom (rmShiftedAct Xsh) ≫ (rmShiftedTwoTorsion Xsh).structureMap)
      (pullback.fst Xsh.A_U.hom (rmShiftedAct Xsh))
      (by rw [Category.assoc, hkp.w, ← pullback.condition_assoc])
    hom_inv_id := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd_assoc, rmModuli2_r_act_p₁, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
    inv_hom_id := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd]
        apply hkp.hom_ext
        · rw [Category.assoc, rmModuli2_r_act_p₁, pullback.lift_fst, Category.id_comp]
        · rw [Category.assoc, rmModuli2_r_act_p₂, pullback.lift_snd_assoc, pullback.condition, Category.id_comp] }

lemma rmModuli2_isoA2_hom_fst (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    (rmModuli2_isoA2 Xsh).hom ≫ pullback.fst Xsh.A_U.hom (rmShiftedAct Xsh) =
      pullback.snd (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) :=
  pullback.lift_fst _ _ _

lemma rmModuli2_isoA2_hom_snd (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    (rmModuli2_isoA2 Xsh).hom ≫ ((Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U).hom =
      rmModuli2_r_act Xsh :=
  pullback.lift_snd _ _ _

lemma rmModuli2_isoA2_inv_fst (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    (rmModuli2_isoA2 Xsh).inv ≫ pullback.fst (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) =
      pullback.snd Xsh.A_U.hom (rmShiftedAct Xsh) ≫ (rmShiftedTwoTorsion Xsh).structureMap :=
  pullback.lift_fst _ _ _

lemma rmModuli2_isoA2_inv_snd (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    (rmModuli2_isoA2 Xsh).inv ≫ pullback.snd (rmModuli2π Xsh) (Xsh.A_U.hom ≫ rmModuli2π Xsh) =
      pullback.fst Xsh.A_U.hom (rmShiftedAct Xsh) :=
  pullback.lift_snd _ _ _

lemma rm_isMonHom_inv_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X Y : C} [MonObj X] [MonObj Y] (e : X ≅ Y) [IsMonHom e.hom] : IsMonHom e.inv :=
  { one_hom := by
      rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, IsMonHom.one_hom]
    mul_hom := by
      rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
        IsMonHom.mul_hom, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
        Iso.inv_hom_id]
      simp }

lemma rmModuli2_isoA2_inv_r_act (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    (rmModuli2_isoA2 Xsh).inv ≫ rmModuli2_r_act Xsh =
      ((Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U).hom := by
  apply (rmModuli2_quotient_props Xsh).2.2.2.2.1.hom_ext
  · rw [Category.assoc, rmModuli2_r_act_p₁, rmModuli2_isoA2_inv_fst]; rfl
  · rw [Category.assoc, rmModuli2_r_act_p₂, ← Category.assoc, rmModuli2_isoA2_inv_snd,
      pullback.condition]; rfl


end Lib.HilbertModularForms.Geometry.Engine
