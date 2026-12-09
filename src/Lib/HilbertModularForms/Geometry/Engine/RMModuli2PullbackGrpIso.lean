module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2SepFamily
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Dense
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2PullbackIso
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

lemma exists_rmShifted_pb_grpIso
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
    let p₂ := rmShiftedAct Xsh
    let R := (rmShiftedTwoTorsion Xsh).carrier
    let A₁ := (Over.pullback p₁).obj Xsh.A_U
    let A₂ := (Over.pullback p₂).obj Xsh.A_U
    let y_univ : 𝟙_ (Over R) ⟶ A₁ :=
      Over.homMk (pullback.lift (rmShiftedTwoTorsionι Xsh).left (𝟙 R)
        (by change (rmShiftedTwoTorsionι Xsh).left ≫ Xsh.A_U.hom = 𝟙 R ≫ p₁
            rw [Over.w, Category.id_comp]; rfl)) (pullback.lift_snd _ _ _)
    let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
    let _ : GrpObj A₁ := ((Over.pullback p₁).mapGrp.obj (Grp.mk Xsh.A_U)).grp
    let _ : GrpObj A₂ := ((Over.pullback p₂).mapGrp.obj (Grp.mk Xsh.A_U)).grp
    let trans_y : A₁ ⟶ A₁ := lift (𝟙 A₁) (toUnit A₁ ≫ y_univ) ≫ μ[A₁]
    ∃ φ : A₁ ≅ A₂,
      IsMonHom φ.hom ∧
      (∀ d : 𝓞 F,
        (Over.pullback p₁).map (d • 𝟙 Xsh.A_U) ≫ φ.hom =
          φ.hom ≫ (Over.pullback p₂).map (d • 𝟙 Xsh.A_U)) ∧
      (Xsh.N_U.pull (pullback.fst Xsh.A_U.hom p₂)).pull φ.hom.left =
        (Xsh.N_U.pull (pullback.fst Xsh.A_U.hom p₁)).pull trans_y.left ∧
      (∀ (δ₀ δ : RMTwoTorsionIndex P) (y : Spec (.of ℂ) ⟶ R) (hy : y ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀))
        (hδ : y ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ₀ + δ)) (z : RMComplexSpace F),
        (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv
            ((Xsh.u (Xsh.τ₀, δ₀)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ)) =
          Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy) →
        rmShiftedA1Pt Xsh y hy z ≫ φ.hom = rmShiftedA2Pt Xsh y hδ z) := by
  dsimp only
  obtain ⟨φ, hφ_lb, hφ_pts⟩ := exists_rmShifted_pb_iso Xsh
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let R := (rmShiftedTwoTorsion Xsh).carrier
  let A₁ := (Over.pullback p₁).obj Xsh.A_U
  let A₂ := (Over.pullback p₂).obj Xsh.A_U
  let _ : GrpObj Xsh.A_U := rmShiftedAbelianGrpObj Xsh
  let _ : GrpObj A₁ := ((Over.pullback p₁).mapGrp.obj (Grp.mk Xsh.A_U)).grp
  let _ : GrpObj A₂ := ((Over.pullback p₂).mapGrp.obj (Grp.mk Xsh.A_U)).grp
  let q₁ : A₁.left ⟶ Xsh.A_U.left := pullback.fst Xsh.A_U.hom p₁
  let q₂ : A₂.left ⟶ Xsh.A_U.left := pullback.fst Xsh.A_U.hom p₂
  let W_dom := { y : Spec (.of ℂ) ⟶ R // ∃ δ₀, y ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀) }
  have h_pt_w (w : W_dom) :
      ∃ (δ : RMTwoTorsionIndex P) (hδ : w.1 ≫ p₂ = Xsh.ηU (Xsh.τ₀, w.2.choose + δ)),
        ∀ z : RMComplexSpace F,
          rmShiftedA1Pt Xsh w.1 w.2.choose_spec z ≫ φ.hom = rmShiftedA2Pt Xsh w.1 hδ z := by
    obtain ⟨δ, hδ, hexp⟩ := rmShifted_twoTorsion_lift_spec Xsh w.1 w.2.choose_spec
    exact ⟨δ, hδ, fun z ↦ hφ_pts w.2.choose δ w.1 w.2.choose_spec hδ z hexp⟩
  have ha1_zero (w : W_dom) :
      rmShiftedA1Pt Xsh w.1 w.2.choose_spec 0 = toUnit (Over.mk w.1) ≫ η[A₁] := by
    apply Over.OverMorphism.ext; apply pullback.hom_ext
    · have h1 := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst p₁ (Grp.mk Xsh.A_U) (Over.mk w.1)
      change (1 : Over.mk w.1 ⟶ A₁).left ≫ q₁ = (Over.mk w.1).hom ≫ p₁ ≫ (1 : 𝟙_ _ ⟶ Xsh.A_U).left at h1
      simp only [Hom.one_def, Over.mk_hom, Over.comp_left, Over.toUnit_left, Over.tensorUnit_hom] at h1
      dsimp only [rmShiftedA1Pt]; simp only [Over.homMk_left, pullback.lift_fst]
      rw [map_zero, map_zero]
      change _ = (w.1 ≫ η[A₁].left) ≫ q₁
      rw [h1]
      change (toUnit _ ≫ η[Xsh.A_U]).left = _
      simp only [Over.comp_left, Over.toUnit_left, Over.map_obj_hom, Over.tensorUnit_hom]
      have hid1 : 𝟙 (Spec (.of ℂ)) ≫ Xsh.ηU (Xsh.τ₀, w.2.choose) = Xsh.ηU (Xsh.τ₀, w.2.choose) :=
        Category.id_comp _
      have hid2 : 𝟙 Xsh.U_sh.toScheme ≫ η[Xsh.A_U].left = η[Xsh.A_U].left := Category.id_comp _
      erw [hid1, hid2, ← Category.assoc]
      exact congrArg (· ≫ η[Xsh.A_U].left) w.2.choose_spec.symm
    · exact (rmShiftedA1Pt Xsh w.1 w.2.choose_spec 0).w.trans (toUnit (Over.mk w.1) ≫ η[A₁]).w.symm
  have ha2_zero (w : W_dom) (δ : RMTwoTorsionIndex P) (hδ : w.1 ≫ p₂ = Xsh.ηU (Xsh.τ₀, w.2.choose + δ)) :
      rmShiftedA2Pt Xsh w.1 hδ 0 = toUnit (Over.mk w.1) ≫ η[A₂] := by
    apply Over.OverMorphism.ext; apply pullback.hom_ext
    · have h1 := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst p₂ (Grp.mk Xsh.A_U) (Over.mk w.1)
      change (1 : Over.mk w.1 ⟶ A₂).left ≫ q₂ = (Over.mk w.1).hom ≫ p₂ ≫ (1 : 𝟙_ _ ⟶ Xsh.A_U).left at h1
      simp only [Hom.one_def, Over.mk_hom, Over.comp_left, Over.toUnit_left, Over.tensorUnit_hom] at h1
      dsimp only [rmShiftedA2Pt]; simp only [Over.homMk_left, pullback.lift_fst]
      rw [map_zero, map_zero]
      change _ = (w.1 ≫ η[A₂].left) ≫ q₂
      rw [h1]
      change (toUnit _ ≫ η[Xsh.A_U]).left = _
      simp only [Over.comp_left, Over.toUnit_left, Over.map_obj_hom, Over.tensorUnit_hom]
      have hid1 : 𝟙 (Spec (.of ℂ)) ≫ Xsh.ηU (Xsh.τ₀, w.2.choose + δ) = Xsh.ηU (Xsh.τ₀, w.2.choose + δ) :=
        Category.id_comp _
      have hid2 : 𝟙 Xsh.U_sh.toScheme ≫ η[Xsh.A_U].left = η[Xsh.A_U].left := Category.id_comp _
      erw [hid1, hid2, ← Category.assoc]
      exact congrArg (· ≫ η[Xsh.A_U].left) hδ.symm
    · exact (rmShiftedA2Pt Xsh w.1 hδ 0).w.trans (toUnit (Over.mk w.1) ≫ η[A₂]).w.symm
  have hone : η[A₁] ≫ φ.hom = η[A₂] := by
    refine New.IsSeparatingFamily.hom_ext
      (e := fun w : W_dom ↦ (Over.homMk w.1 (Category.comp_id w.1) : Over.mk w.1 ⟶ 𝟙_ (Over R)))
      (rmShiftedTwoTorsion_isReduced_and_dense Xsh) fun w ↦ ?_
    obtain ⟨δ, hδ, hpt⟩ := h_pt_w w
    have h0 := hpt 0
    rw [ha1_zero w, ha2_zero w δ hδ, Category.assoc] at h0
    simpa only [show (Over.homMk w.1 (Category.comp_id w.1) : Over.mk w.1 ⟶ 𝟙_ (Over R)) =
      toUnit (Over.mk w.1) from Subsingleton.elim _ _] using h0
  have hmul : μ[A₁] ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ μ[A₂] := by
    have := (rmShiftedLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO Csh).2
    have : IsLocallyNoetherian Xsh.U_sh.toScheme := LocallyOfFiniteType.isLocallyNoetherian Xsh.U_sh.ι
    have : Flat (rmShiftedTwoTorsion Xsh).toOver.hom := (rmShiftedTwoTorsion Xsh).flat
    have : LocallyOfFinitePresentation (rmShiftedTwoTorsion Xsh).toOver.hom :=
      (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
    have : IsLocallyNoetherian R := LocallyOfFiniteType.isLocallyNoetherian p₁
    have : Smooth Xsh.A_U.hom := Xsh.isAbelian.toSmooth
    have : Flat A₁.hom := MorphismProperty.of_isPullback (IsPullback.of_hasPullback Xsh.A_U.hom p₁) inferInstance
    have : LocallyOfFinitePresentation A₁.hom :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback Xsh.A_U.hom p₁) inferInstance
    have : LocallyOfFiniteType A₁.hom := inferInstance
    let e_w (k : W_dom × RMComplexSpace F) (z : RMComplexSpace F) : Over.mk k.1.1 ⟶ A₁ :=
      rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec z
    let y_w (k : W_dom × RMComplexSpace F) : Over.mk k.1.1 ⟶ A₁ :=
      rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2
    have he_fib (k : W_dom × RMComplexSpace F) : New.IsDenseFamily fun z : RMComplexSpace F ↦
        (pullback.lift (e_w k z).left (𝟙 (Spec (.of ℂ))) (by simp [Category.id_comp]) :
          Spec (.of ℂ) ⟶ pullback A₁.hom k.1.1) := by
      let δ₀ := k.1.2.choose
      have hpb_p1 : IsPullback (pullback.fst A₁.hom k.1.1 ≫ q₁) (pullback.snd A₁.hom k.1.1)
          Xsh.A_U.hom (Xsh.ηU (Xsh.τ₀, δ₀)) :=
        k.1.2.choose_spec ▸ (IsPullback.of_hasPullback A₁.hom k.1.1).paste_horiz
          (IsPullback.of_hasPullback Xsh.A_U.hom p₁)
      let ιpb : pullback Xsh.A_U.hom (Xsh.ηU (Xsh.τ₀, δ₀)) ≅ pullback A₁.hom k.1.1 :=
        hpb_p1.isoPullback.symm
      have hd_comp : DenseRange (fun z : RMComplexSpace F ↦
          ιpb.hom (((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left (IsLocalRing.closedPoint ℂ))) :=
        ιpb.hom.surjective.denseRange.comp (rmShifted_fib_isDenseFamily Xsh (Xsh.τ₀, δ₀)) ιpb.hom.continuous
      have hpt (z : RMComplexSpace F) :
          ((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left ≫ ιpb.hom =
            pullback.lift (e_w k z).left (𝟙 (Spec (.of ℂ))) (by simp [Category.id_comp]) := by
        change ((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left ≫ hpb_p1.isoPullback.inv = _
        rw [Iso.comp_inv_eq]
        apply pullback.hom_ext
        · rw [Category.assoc, hpb_p1.isoPullback_hom_fst]; erw [pullback.lift_fst_assoc]
          dsimp only [e_w, rmShiftedA1Pt, q₁]; simp only [Over.homMk_left]; erw [pullback.lift_fst]; rfl
        · rw [Category.assoc, hpb_p1.isoPullback_hom_snd]; erw [pullback.lift_snd]
          simpa [Over.map_obj_hom, Over.tensorUnit_hom] using ((Xsh.u (Xsh.τ₀, δ₀)).expMap z).w
      have h_rng : Set.range (fun z : RMComplexSpace F ↦
          ιpb.hom (((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left (IsLocalRing.closedPoint ℂ))) =
          Set.range (fun z : RMComplexSpace F ↦
            (pullback.lift (e_w k z).left (𝟙 (Spec (.of ℂ))) (by simp [Category.id_comp]) :
              Spec (.of ℂ) ⟶ pullback A₁.hom k.1.1) (IsLocalRing.closedPoint ℂ)) := by
        ext pt; constructor <;> rintro ⟨z, rfl⟩ <;> refine ⟨z, ?_⟩
        · change _ = (((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left ≫ ιpb.hom) (IsLocalRing.closedPoint ℂ)
          rw [hpt z]
        · change (((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left ≫ ιpb.hom) (IsLocalRing.closedPoint ℂ) = _
          rw [hpt z]
      dsimp only [New.IsDenseFamily, DenseRange]
      rw [← h_rng]; exact hd_comp
    have hprod := New.IsSeparatingFamily.prod (A := A₁) (B := A₁)
      (ξ := fun w : W_dom ↦ w.1) (rmShifted_A1_isSeparatingFamily Xsh)
      (rmShiftedTwoTorsion_isReduced_and_dense Xsh).2
      (rmShifted_A1_isSeparatingFamily Xsh).1 he_fib
    refine New.IsSeparatingFamily.hom_ext hprod fun ⟨k, z₂⟩ ↦ ?_
    obtain ⟨δ, hδ, hpt⟩ := h_pt_w k.1
    have ha1_add (z_a z_b : RMComplexSpace F) :
        rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec z_a * rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec z_b =
          rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec (z_a + z_b) := by
      apply Over.OverMorphism.ext; apply pullback.hom_ext
      · have hp1 := TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst p₁ (Grp.mk Xsh.A_U) (Over.mk k.1.1)
          (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec z_a) (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec z_b)
        dsimp only [q₁] at hp1 ⊢
        let pt1 (z' : RMComplexSpace F) :=
          ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, k.1.2.choose))).pointEquiv
            ((Xsh.u (Xsh.τ₀, k.1.2.choose)).expMap z'))
        have h_ev (z' : RMComplexSpace F) :
            (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec z').left ≫ pullback.fst Xsh.A_U.hom p₁ = (pt1 z').left := by
          dsimp only [rmShiftedA1Pt]; exact pullback.lift_fst _ _ _
        have hw_ab : (pt1 z_a).left ≫ Xsh.A_U.hom = (pt1 z_b).left ≫ Xsh.A_U.hom :=
          (pt1 z_a).w.trans (pt1 z_b).w.symm
        refine hp1.trans <| Eq.trans (b := pullback.lift (pt1 z_a).left (pt1 z_b).left hw_ab ≫ μ[Xsh.A_U].left)
          (congrArg (· ≫ μ[Xsh.A_U].left) (pullback.hom_ext
            (by rw [pullback.lift_fst, pullback.lift_fst]; exact h_ev z_a)
            (by rw [pullback.lift_snd, pullback.lift_snd]; exact h_ev z_b))) ?_
        refine Eq.trans ?_ (h_ev (z_a + z_b)).symm
        change (pt1 z_a * pt1 z_b).left = (pt1 (z_a + z_b)).left
        dsimp only [pt1]; rw [map_add, map_add]; rfl
      · exact (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec z_a *
          rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec z_b).w.trans
          (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec (z_a + z_b)).w.symm
    have ha2_add (z_a z_b : RMComplexSpace F) :
        rmShiftedA2Pt Xsh k.1.1 hδ z_a * rmShiftedA2Pt Xsh k.1.1 hδ z_b =
          rmShiftedA2Pt Xsh k.1.1 hδ (z_a + z_b) := by
      apply Over.OverMorphism.ext; apply pullback.hom_ext
      · have hp2 := TauCeti.GroupScheme.pullback_mapGrp_mul_left_fst p₂ (Grp.mk Xsh.A_U) (Over.mk k.1.1)
          (rmShiftedA2Pt Xsh k.1.1 hδ z_a) (rmShiftedA2Pt Xsh k.1.1 hδ z_b)
        dsimp only [q₂] at hp2 ⊢
        let pt2 (z' : RMComplexSpace F) :=
          ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, k.1.2.choose + δ))).pointEquiv
            ((Xsh.u (Xsh.τ₀, k.1.2.choose + δ)).expMap z'))
        have h_ev (z' : RMComplexSpace F) :
            (rmShiftedA2Pt Xsh k.1.1 hδ z').left ≫ pullback.fst Xsh.A_U.hom p₂ = (pt2 z').left := by
          dsimp only [rmShiftedA2Pt]; exact pullback.lift_fst _ _ _
        have hw_ab : (pt2 z_a).left ≫ Xsh.A_U.hom = (pt2 z_b).left ≫ Xsh.A_U.hom :=
          (pt2 z_a).w.trans (pt2 z_b).w.symm
        refine hp2.trans <| Eq.trans (b := pullback.lift (pt2 z_a).left (pt2 z_b).left hw_ab ≫ μ[Xsh.A_U].left)
          (congrArg (· ≫ μ[Xsh.A_U].left) (pullback.hom_ext
            (by rw [pullback.lift_fst, pullback.lift_fst]; exact h_ev z_a)
            (by rw [pullback.lift_snd, pullback.lift_snd]; exact h_ev z_b))) ?_
        refine Eq.trans ?_ (h_ev (z_a + z_b)).symm
        change (pt2 z_a * pt2 z_b).left = (pt2 (z_a + z_b)).left
        dsimp only [pt2]; rw [map_add, map_add]; rfl
      · exact (rmShiftedA2Pt Xsh k.1.1 hδ z_a * rmShiftedA2Pt Xsh k.1.1 hδ z_b).w.trans
          (rmShiftedA2Pt Xsh k.1.1 hδ (z_a + z_b)).w.symm
    change lift (e_w k z₂) (y_w k) ≫ μ[A₁] ≫ φ.hom = lift (e_w k z₂) (y_w k) ≫ (φ.hom ⊗ₘ φ.hom) ≫ μ[A₂]
    rw [← Category.assoc, show lift (e_w k z₂) (y_w k) ≫ μ[A₁] = e_w k z₂ * y_w k from rfl,
      ha1_add z₂ k.2, hpt (z₂ + k.2), ← ha2_add z₂ k.2]
    have hlt : lift (e_w k z₂) (y_w k) ≫ (φ.hom ⊗ₘ φ.hom) =
        lift (e_w k z₂ ≫ φ.hom) (y_w k ≫ φ.hom) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, hlt, ← hpt z₂, ← hpt k.2]
    rfl
  have hsmul (d : 𝓞 F) :
      (Over.pullback p₁).map (d • 𝟙 Xsh.A_U) ≫ φ.hom =
        φ.hom ≫ (Over.pullback p₂).map (d • 𝟙 Xsh.A_U) := by
    refine New.IsSeparatingFamily.hom_ext (rmShifted_A1_isSeparatingFamily Xsh) fun k ↦ ?_
    obtain ⟨δ, hδ, hpt⟩ := h_pt_w k.1
    have h1 : rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2 ≫ (Over.pullback p₁).map (d • 𝟙 Xsh.A_U) =
        rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec (rmIntAction d k.2) := by
      apply Over.OverMorphism.ext; apply pullback.hom_ext
      · rw [Over.comp_left, Category.assoc]
        have hmap : ((Over.pullback p₁).map (d • 𝟙 Xsh.A_U)).left ≫ q₁ = q₁ ≫ (d • 𝟙 Xsh.A_U).left :=
          pullback.lift_fst _ _ _
        rw [hmap]
        dsimp only [rmShiftedA1Pt, q₁]; simp only [Over.homMk_left]
        erw [pullback.lift_fst_assoc, pullback.lift_fst]
        rw [Xsh.u_smul, map_smul, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]
      · exact (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2 ≫ (Over.pullback p₁).map (d • 𝟙 Xsh.A_U)).w.trans
          (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec (rmIntAction d k.2)).w.symm
    have h2 : rmShiftedA2Pt Xsh k.1.1 hδ k.2 ≫ (Over.pullback p₂).map (d • 𝟙 Xsh.A_U) =
        rmShiftedA2Pt Xsh k.1.1 hδ (rmIntAction d k.2) := by
      apply Over.OverMorphism.ext; apply pullback.hom_ext
      · rw [Over.comp_left, Category.assoc]
        have hmap : ((Over.pullback p₂).map (d • 𝟙 Xsh.A_U)).left ≫ q₂ = q₂ ≫ (d • 𝟙 Xsh.A_U).left :=
          pullback.lift_fst _ _ _
        rw [hmap]
        dsimp only [rmShiftedA2Pt, q₂]; simp only [Over.homMk_left]
        erw [pullback.lift_fst_assoc, pullback.lift_fst]
        rw [Xsh.u_smul, map_smul, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]
      · exact (rmShiftedA2Pt Xsh k.1.1 hδ k.2 ≫ (Over.pullback p₂).map (d • 𝟙 Xsh.A_U)).w.trans
          (rmShiftedA2Pt Xsh k.1.1 hδ (rmIntAction d k.2)).w.symm
    rw [← Category.assoc, h1, hpt (rmIntAction d k.2), ← h2, ← hpt k.2, Category.assoc]
  exact ⟨φ, ⟨hone, hmul⟩, hsmul, hφ_lb, hφ_pts⟩


end Lib.HilbertModularForms.Geometry.Engine
