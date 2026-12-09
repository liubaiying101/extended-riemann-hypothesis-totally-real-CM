module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2SepFamily
public import TauCeti.AlgebraicGeometry.LineBundle.Rigidified.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Mumford
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.Tactic.Lemma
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

lemma exists_rmShifted_pb_iso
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
    letI : GrpObj A₁ := ((rmShiftedAbelianScheme Xsh).baseChange p₁).grpObj
    let trans_y : A₁ ⟶ A₁ := lift (𝟙 A₁) (toUnit A₁ ≫ y_univ) ≫ μ[A₁]
    ∃ φ : A₁ ≅ A₂,
      (Xsh.N_U.pull (pullback.fst Xsh.A_U.hom p₂)).pull φ.hom.left =
        (Xsh.N_U.pull (pullback.fst Xsh.A_U.hom p₁)).pull trans_y.left ∧
      (∀ (δ₀ δ : RMTwoTorsionIndex P) (y : Spec (.of ℂ) ⟶ R) (hy : y ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀))
        (hδ : y ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ₀ + δ)) (z : RMComplexSpace F),
        (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv
            ((Xsh.u (Xsh.τ₀, δ₀)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ)) =
          Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy) →
        rmShiftedA1Pt Xsh y hy z ≫ φ.hom = rmShiftedA2Pt Xsh y hδ z) := by
  dsimp only
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  let p₂ := rmShiftedAct Xsh
  let R := (rmShiftedTwoTorsion Xsh).carrier
  let G := Xsh.A_U
  let _ : GrpObj G := rmShiftedAbelianGrpObj Xsh
  let A₁_grp := (Over.pullback p₁).mapGrp.obj (Grp.mk G)
  let A₁ : Over R := (Over.pullback p₁).obj Xsh.A_U
  let A₂ : Over R := (Over.pullback p₂).obj Xsh.A_U
  let _ : GrpObj A₁ := A₁_grp.grp
  let y_univ : 𝟙_ (Over R) ⟶ A₁ :=
    Over.homMk (pullback.lift (rmShiftedTwoTorsionι Xsh).left (𝟙 R)
      (by change (rmShiftedTwoTorsionι Xsh).left ≫ Xsh.A_U.hom = 𝟙 R ≫ p₁
          rw [Over.w, Category.id_comp]; rfl)) (pullback.lift_snd _ _ _)
  let trans_y : A₁ ⟶ A₁ := lift (𝟙 A₁) (toUnit A₁ ≫ y_univ) ≫ μ[A₁]
  let W_dom := { y : Spec (.of ℂ) ⟶ R // ∃ δ₀, y ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀) }
  let Z := W_dom × RMComplexSpace F
  let lift_y (w : W_dom) := rmShifted_twoTorsion_lift_spec Xsh w.1 w.2.choose_spec
  let e_a1 : ∀ k : Z, Over.mk k.1.1 ⟶ A₁ := fun k ↦ rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2
  let p_a2 : ∀ k : Z, Over.mk k.1.1 ⟶ A₂ := fun k ↦ rmShiftedA2Pt Xsh k.1.1 (lift_y k.1).choose_spec.1 k.2
  let q₁ := pullback.fst Xsh.A_U.hom p₁
  let q₂ := pullback.fst Xsh.A_U.hom p₂
  let W_lb := (Xsh.N_U.pull q₁).pull trans_y.left
  let M_lb := Xsh.N_U.pull q₂
  have hW : W_lb.IsLinearSystem := (Xsh.embeds.isLinearSystem.pull q₁).pull trans_y.left
  have hM : M_lb.IsProjEmbedding A₂.hom :=
    Xsh.embeds.of_isPullback (IsPullback.of_hasPullback Xsh.A_U.hom p₂)
  let v : Z → RMLevelIndex P e (r * r * n) → ℂ := fun k s ↦
    rmShiftedThetaCoord P e n r Xsh.τ₀ k.1.2.choose s
      (k.2 + rmTwoTorsionLift P Xsh.τ₀ (lift_y k.1).choose)
  have he_coords (k : Z) : W_lb.IsHomogeneousCoords (e_a1 k).left (v k) := by
    let δ₀ := k.1.2.choose
    let δ := (lift_y k.1).choose
    have hy : k.1.1 ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀) := k.1.2.choose_spec
    have hδ_exp := (lift_y k.1).choose_spec.2
    let push := TauCeti.GroupScheme.baseChangePointMulEquiv p₁ (Grp.mk G) (Over.mk k.1.1)
    have hpush_left {f : Over.mk k.1.1 ⟶ A₁} : (push f).left = f.left ≫ q₁ :=
      TauCeti.GroupScheme.baseChangePointMulEquiv_apply_left p₁ (Grp.mk G) (Over.mk k.1.1) f
    let gbc₀ := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))
    let e₀ : (Over.map p₁).obj (Over.mk k.1.1) ≅
        (Over.map (Xsh.ηU (Xsh.τ₀, δ₀))).obj (𝟙_ (Over (Spec (.of ℂ)))) :=
      Over.isoMk (Iso.refl _) (by simp [hy])
    have h_mul : e_a1 k ≫ trans_y = (e_a1 k) * (toUnit (Over.mk k.1.1) ≫ y_univ) := by
      change e_a1 k ≫ (lift (𝟙 A₁) (toUnit A₁ ≫ y_univ) ≫ μ[A₁]) = _
      rw [← Category.assoc]; congr 1
      rw [CartesianMonoidalCategory.comp_lift]; simp
    have h_push : e₀.inv ≫ push (e_a1 k ≫ trans_y) =
        gbc₀.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap (k.2 + rmTwoTorsionLift P Xsh.τ₀ δ)) := by
      have h_mul' : push (e_a1 k ≫ trans_y) = push (e_a1 k) * push (toUnit (Over.mk k.1.1) ≫ y_univ) :=
        congrArg push h_mul |>.trans (map_mul push _ _)
      rw [h_mul', MonObj.comp_mul, map_add, map_add]
      change (e₀.inv ≫ push (e_a1 k)) + (e₀.inv ≫ push (toUnit (Over.mk k.1.1) ≫ y_univ)) = _
      congr 1
      · apply Over.OverMorphism.ext
        have hp1 : (push (e_a1 k)).left = (e_a1 k).left ≫ q₁ := hpush_left
        have h_fst_a1 : (e_a1 k).left ≫ q₁ =
            (gbc₀.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap k.2)).left := by
          dsimp only [e_a1, rmShiftedA1Pt, q₁, δ₀]; exact pullback.lift_fst _ _ _
        rw [Over.comp_left, hp1, h_fst_a1]
        dsimp only [e₀]; exact Category.id_comp _
      · apply Over.OverMorphism.ext
        have hp2 : (push (toUnit (Over.mk k.1.1) ≫ y_univ)).left =
            (toUnit (Over.mk k.1.1) ≫ y_univ).left ≫ q₁ := hpush_left
        have h_fst_y : y_univ.left ≫ q₁ = (rmShiftedTwoTorsionι Xsh).left := by
          dsimp only [y_univ, q₁]; exact pullback.lift_fst _ _ _
        rw [hδ_exp, Over.comp_left, hp2, Over.comp_left, Category.assoc, h_fst_y]
        simp [e₀]
    have h_left : ((e_a1 k).left ≫ trans_y.left) ≫ q₁ =
        (gbc₀.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap (k.2 + rmTwoTorsionLift P Xsh.τ₀ δ))).left := by
      have hp1 : (push (e_a1 k ≫ trans_y)).left = (e_a1 k ≫ trans_y).left ≫ q₁ := hpush_left
      have this := congrArg Over.Hom.left h_push
      simp only [Over.comp_left] at this
      rw [hp1, Over.comp_left] at this
      simpa [e₀] using this
    dsimp only [W_lb]
    rw [IsHomogeneousCoords.pull_iff, IsHomogeneousCoords.pull_iff, h_left]
    have hfc := (Xsh.u_theta (Xsh.τ₀, δ₀)).hasFieldCoords (k.2 + rmTwoTorsionLift P Xsh.τ₀ δ)
    rw [IsHomogeneousCoords.pull_iff] at hfc
    rw [gbc₀.pointEquiv_apply]; exact hfc
  have hp_coords (k : Z) : M_lb.IsHomogeneousCoords (p_a2 k).left (v k) := by
    let δ₀ := k.1.2.choose
    let δ := (lift_y k.1).choose
    let gbc₁ := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀ + δ))
    have h_left : (p_a2 k).left ≫ q₂ = (gbc₁.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀ + δ)).expMap k.2)).left := by
      dsimp only [p_a2, rmShiftedA2Pt, q₂]; exact pullback.lift_fst _ _ _
    obtain ⟨c, hc⟩ := rmShifted_theta_shift_ratio he hn hr Xsh.τ₀ δ₀ δ k.2
    rw [IsHomogeneousCoords.pull_iff, h_left]
    have hv_eq : v k = (c : ℂ) • fun s ↦ rmShiftedThetaCoord P e n r Xsh.τ₀ (δ₀ + δ) s k.2 := hc
    rw [hv_eq]
    have hfc := (Xsh.u_theta (Xsh.τ₀, δ₀ + δ)).hasFieldCoords k.2
    rw [IsHomogeneousCoords.pull_iff] at hfc
    rw [gbc₁.pointEquiv_apply]; exact hfc.smul c.isUnit
  obtain ⟨ψ, hψ_pts, hψ_lb⟩ := New.IsSeparatingFamily.exists_map_of_coords
    (rmShifted_A1_isSeparatingFamily Xsh) hW hM he_coords hp_coords
  have hrel : IsEquivalenceRelation p₁ p₂ := (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.1
  let s := hrel.symm
  have hs_inv : s ≫ s = 𝟙 R := hrel.hom_ext
    (by rw [Category.assoc, hrel.symmetry₁, hrel.symmetry₂, Category.id_comp])
    (by rw [Category.assoc, hrel.symmetry₂, hrel.symmetry₁, Category.id_comp])
  have : IsIso s := ⟨s, hs_inv, hs_inv⟩
  have hpb12 : IsPullback (pullback.fst A₁.hom s ≫ q₁) (pullback.snd A₁.hom s) Xsh.A_U.hom p₂ :=
    hrel.symmetry₁ ▸ (IsPullback.of_hasPullback A₁.hom s).paste_horiz
      (IsPullback.of_hasPullback Xsh.A_U.hom p₁)
  have hpb21 : IsPullback (pullback.fst A₂.hom s ≫ q₂) (pullback.snd A₂.hom s) Xsh.A_U.hom p₁ :=
    hrel.symmetry₂ ▸ (IsPullback.of_hasPullback A₂.hom s).paste_horiz
      (IsPullback.of_hasPullback Xsh.A_U.hom p₂)
  let e₁₂ : (Over.pullback s).obj A₁ ≅ A₂ :=
    Over.isoMk hpb12.isoPullback (hpb12.isoPullback_hom_snd)
  let e₂₁ : (Over.pullback s).obj A₂ ≅ A₁ :=
    Over.isoMk hpb21.isoPullback (hpb21.isoPullback_hom_snd)
  let ψ' : A₂ ⟶ A₁ := e₁₂.inv ≫ (Over.pullback s).map ψ ≫ e₂₁.hom
  have h_pt_eq (δ₀ δ : RMTwoTorsionIndex P) (y : Spec (.of ℂ) ⟶ R)
      (hy : y ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀)) (hδ : y ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ₀ + δ))
      (z : RMComplexSpace F)
      (h_exp : (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv
          ((Xsh.u (Xsh.τ₀, δ₀)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ)) =
        Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy)) :
      rmShiftedA1Pt Xsh y hy z ≫ ψ = rmShiftedA2Pt Xsh y hδ z := by
    let w : W_dom := ⟨y, ⟨δ₀, hy⟩⟩
    have hδ₀_eq : w.2.choose = δ₀ := rmShifted_ηU_τ₀_injective Xsh (w.2.choose_spec.symm.trans hy)
    have hδ_eq : (lift_y w).choose = δ := by
      have hη_eq : Xsh.ηU (Xsh.τ₀, w.2.choose + (lift_y w).choose) = Xsh.ηU (Xsh.τ₀, δ₀ + δ) :=
        (lift_y w).choose_spec.1.symm.trans hδ
      have hadd := rmShifted_ηU_τ₀_injective Xsh hη_eq
      rw [← hδ₀_eq] at hadd
      exact add_left_cancel hadd
    have hk := hψ_pts (w, z)
    have h_eq_a1 (δ₁ δ₂ : RMTwoTorsionIndex P) (h_eq : δ₁ = δ₂)
        (hy₁ : y ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₁)) (hy₂ : y ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₂)) :
        rmShiftedA1Pt Xsh y hy₁ z = rmShiftedA1Pt Xsh y hy₂ z := by subst h_eq; rfl
    have h_eq_a2 (q₁' q₂' : HilbertHalfSpace F × RMTwoTorsionIndex P) (h_eq : q₁' = q₂')
        (h₁ : y ≫ p₂ = Xsh.ηU q₁') (h₂ : y ≫ p₂ = Xsh.ηU q₂') :
        rmShiftedA2Pt Xsh y h₁ z = rmShiftedA2Pt Xsh y h₂ z := by subst h_eq; rfl
    have he_eq := h_eq_a1 w.2.choose δ₀ hδ₀_eq w.2.choose_spec hy
    have hpair : (Xsh.τ₀, w.2.choose + (lift_y w).choose) = (Xsh.τ₀, δ₀ + δ) :=
      Prod.ext rfl (congrArg₂ (· + ·) hδ₀_eq hδ_eq)
    have hp_eq := h_eq_a2 (Xsh.τ₀, w.2.choose + (lift_y w).choose) (Xsh.τ₀, δ₀ + δ)
      hpair (lift_y w).choose_spec.1 hδ
    exact (he_eq.symm ▸ hk).trans hp_eq
  have h_pts_all (k : Z) : e_a1 k ≫ ψ = p_a2 k := hψ_pts k
  have h12_inv_fst : e₁₂.inv.left ≫ pullback.fst A₁.hom s ≫ q₁ = q₂ := by
    change hpb12.isoPullback.inv ≫ (pullback.fst A₁.hom s ≫ q₁) = q₂
    exact hpb12.isoPullback_inv_fst
  have h21_hom_fst : e₂₁.hom.left ≫ q₁ = pullback.fst A₂.hom s ≫ q₂ := by
    change hpb21.isoPullback.hom ≫ q₁ = pullback.fst A₂.hom s ≫ q₂
    exact hpb21.isoPullback_hom_fst
  have hψ_left : ψ ≫ ψ' = 𝟙 A₁ := by
    refine New.IsSeparatingFamily.hom_ext (rmShifted_A1_isSeparatingFamily Xsh) (fun k ↦ ?_)
    rw [Category.comp_id, ← Category.assoc, h_pts_all k]
    let δ₀ := k.1.2.choose
    let δ := (lift_y k.1).choose
    have hy : k.1.1 ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀) := k.1.2.choose_spec
    have hδ : k.1.1 ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ₀ + δ) := (lift_y k.1).choose_spec.1
    let y' := k.1.1 ≫ s
    have hy' : y' ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀ + δ) := by
      rw [Category.assoc, hrel.symmetry₁]; exact hδ
    have hy'_p2 : y' ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ₀) := by
      rw [Category.assoc, hrel.symmetry₂]; exact hy
    have h_l_eq : (p_a2 k ≫ e₁₂.inv).left ≫ pullback.fst A₁.hom s = (rmShiftedA1Pt Xsh y' hy' k.2).left := by
      apply pullback.hom_ext
      · rw [Category.assoc, Over.comp_left, Category.assoc, h12_inv_fst]
        dsimp only [p_a2, rmShiftedA2Pt, rmShiftedA1Pt, q₂]
        simp only [Over.homMk_left]; erw [pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, Over.comp_left, Category.assoc]
        have h_snd : e₁₂.inv.left ≫ pullback.snd A₁.hom s = pullback.snd Xsh.A_U.hom p₂ :=
          hpb12.isoPullback_inv_snd
        rw [show pullback.snd Xsh.A_U.hom p₁ = A₁.hom from rfl,
          pullback.condition, reassoc_of% h_snd]
        dsimp only [p_a2, rmShiftedA2Pt, rmShiftedA1Pt]
        simp only [Over.homMk_left]; erw [pullback.lift_snd_assoc, pullback.lift_snd]
    obtain ⟨δ', hδ', hexp'⟩ := rmShifted_twoTorsion_lift_spec Xsh y' hy'
    have h_sum : (δ₀ + δ) + δ' = δ₀ :=
      rmShifted_ηU_τ₀_injective Xsh (hδ'.symm.trans hy'_p2)
    have hψ_y' := h_pt_eq (δ₀ + δ) δ' y' hy' hδ' k.2 hexp'
    apply Over.OverMorphism.ext; apply pullback.hom_ext
    · dsimp only [ψ']
      simp only [Over.comp_left, Category.assoc]
      rw [h21_hom_fst]
      have hmap_fst : ((Over.pullback s).map ψ).left ≫ pullback.fst A₂.hom s =
          pullback.fst A₁.hom s ≫ ψ.left := pullback.lift_fst _ _ _
      rw [reassoc_of% hmap_fst, ← Category.assoc, ← Category.assoc, ← Over.comp_left,
        ← Category.assoc, h_l_eq]
      have hψ_fst := congrArg (·.left ≫ q₂) hψ_y'
      rw [Over.comp_left, Category.assoc, ← Category.assoc] at hψ_fst
      rw [hψ_fst]
      dsimp only [rmShiftedA2Pt, q₂, e_a1, rmShiftedA1Pt, q₁]
      simp only [Over.homMk_left]; erw [pullback.lift_fst, pullback.lift_fst]; rw [h_sum]
    · simp only [Over.comp_left]
      exact (p_a2 k ≫ ψ').w.trans (e_a1 k).w.symm
  have hψ_right : ψ' ≫ ψ = 𝟙 A₂ := by
    let α : A₂.left ⟶ A₁.left := e₁₂.inv.left ≫ pullback.fst A₁.hom s
    have hα_iso : IsIso α := by
      have : IsIso (pullback.fst A₁.hom s) := MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback A₁.hom s).flip inferInstance
      infer_instance
    have h_iso := rmShifted_A1_isSeparatingFamily Xsh
    let p_a2' (k : Z) : Over.mk (k.1.1 ≫ s) ⟶ A₂ :=
      rmShiftedA2Pt Xsh (k.1.1 ≫ s) (by rw [Category.assoc, hrel.symmetry₂]; exact k.1.2.choose_spec) k.2
    have hpt_a2 (k : Z) : (e_a1 k).left ≫ (asIso α).inv = (p_a2' k).left := by
      rw [← cancel_mono α, Category.assoc]
      change (e_a1 k).left ≫ (asIso α).inv ≫ (asIso α).hom = _
      rw [(asIso α).inv_hom_id, Category.comp_id]
      apply pullback.hom_ext
      · rw [Category.assoc, show α = e₁₂.inv.left ≫ pullback.fst A₁.hom s from rfl,
          Category.assoc, h12_inv_fst]
        dsimp only [p_a2', rmShiftedA2Pt, q₂, e_a1, rmShiftedA1Pt]
        simp only [Over.homMk_left]; erw [pullback.lift_fst, pullback.lift_fst]
      · rw [Category.assoc, show α = e₁₂.inv.left ≫ pullback.fst A₁.hom s from rfl]
        simp only [Category.assoc]
        have h_snd : e₁₂.inv.left ≫ pullback.snd A₁.hom s = pullback.snd Xsh.A_U.hom p₂ :=
          hpb12.isoPullback_inv_snd
        rw [show pullback.snd Xsh.A_U.hom p₁ = A₁.hom from rfl,
          pullback.condition, reassoc_of% h_snd]
        dsimp only [p_a2', rmShiftedA2Pt, e_a1, rmShiftedA1Pt]
        simp only [Over.homMk_left]; erw [pullback.lift_snd_assoc, pullback.lift_snd]
        rw [Category.assoc, hs_inv, Category.comp_id]
    have hA2_dense : New.IsDenseFamily fun k : Z ↦ (p_a2' k).left := by
      have h_comp : DenseRange (fun k : Z ↦ (asIso α).inv ((e_a1 k).left (IsLocalRing.closedPoint ℂ))) :=
        (asIso α).inv.surjective.denseRange.comp h_iso.2 (asIso α).inv.continuous
      have h_fn : (fun k : Z ↦ (asIso α).inv ((e_a1 k).left (IsLocalRing.closedPoint ℂ))) =
          fun k : Z ↦ (p_a2' k).left (IsLocalRing.closedPoint ℂ) := by
        ext k; change ((e_a1 k).left ≫ (asIso α).inv) _ = _; rw [hpt_a2]
      dsimp only [New.IsDenseFamily, DenseRange]
      rw [← h_fn]; exact h_comp
    let _ : IsReduced A₁.left := h_iso.1
    refine New.IsSeparatingFamily.hom_ext (e := p_a2')
      ⟨isReduced_of_isOpenImmersion (asIso α).hom, hA2_dense⟩ fun k ↦ ?_
    let y₂ := k.1.1 ≫ s
    have hy₂_p2 : y₂ ≫ p₂ = Xsh.ηU (Xsh.τ₀, k.1.2.choose) := by
      rw [Category.assoc, hrel.symmetry₂]; exact k.1.2.choose_spec
    let δ₀ := k.1.2.choose
    let δ := (lift_y k.1).choose
    have hk_p2 : k.1.1 ≫ p₂ = Xsh.ηU (Xsh.τ₀, δ₀ + δ) := (lift_y k.1).choose_spec.1
    have hy₂_p1 : y₂ ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀ + δ) := by
      rw [Category.assoc, hrel.symmetry₁]; exact hk_p2
    have he₁₂_map : (p_a2' k).left ≫ e₁₂.inv.left ≫ pullback.fst A₁.hom s = (e_a1 k).left := by
      rw [← hpt_a2 k, Category.assoc]
      exact (congrArg ((e_a1 k).left ≫ ·) (asIso α).inv_hom_id).trans (Category.comp_id _)
    have hψ'_a2 : (p_a2' k ≫ ψ').left ≫ q₁ =
        ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀ + δ))).pointEquiv
          ((Xsh.u (Xsh.τ₀, δ₀ + δ)).expMap k.2)).left := by
      have hmap_fst : ((Over.pullback s).map ψ).left ≫ pullback.fst A₂.hom s =
          pullback.fst A₁.hom s ≫ ψ.left := pullback.lift_fst _ _ _
      rw [Over.comp_left, Category.assoc, Over.comp_left, Category.assoc, Over.comp_left,
        Category.assoc, h21_hom_fst, reassoc_of% hmap_fst, reassoc_of% he₁₂_map]
      have h_pk := congrArg (·.left ≫ q₂) (h_pts_all k)
      rw [Over.comp_left, Category.assoc] at h_pk
      rw [h_pk]
      dsimp only [p_a2, rmShiftedA2Pt, q₂, δ₀, δ]
      simp only [Over.homMk_left]; erw [pullback.lift_fst]
    obtain ⟨δ', hδ', hexp'⟩ := rmShifted_twoTorsion_lift_spec Xsh y₂ hy₂_p1
    have h_sum : (δ₀ + δ) + δ' = δ₀ :=
      rmShifted_ηU_τ₀_injective Xsh (hδ'.symm.trans hy₂_p2)
    have h_a1 : p_a2' k ≫ ψ' = rmShiftedA1Pt Xsh y₂ hy₂_p1 k.2 := by
      apply Over.OverMorphism.ext; apply pullback.hom_ext
      · refine hψ'_a2.trans ?_
        dsimp only [rmShiftedA1Pt, q₁]; simp only [Over.homMk_left]; erw [pullback.lift_fst]
      · rw [Over.comp_left]; exact (p_a2' k ≫ ψ').w.trans (rmShiftedA1Pt Xsh y₂ hy₂_p1 k.2).w.symm
    have h_a2 := h_pt_eq (δ₀ + δ) δ' y₂ hy₂_p1 hδ' k.2 hexp'
    rw [← Category.assoc, h_a1, h_a2, Category.comp_id]
    apply Over.OverMorphism.ext; apply pullback.hom_ext
    · dsimp only [rmShiftedA2Pt, p_a2', q₂]
      simp only [Over.homMk_left]; erw [pullback.lift_fst, pullback.lift_fst]; rw [h_sum]
    · exact (rmShiftedA2Pt Xsh y₂ hδ' k.2).w.trans (p_a2' k).w.symm
  refine ⟨{ hom := ψ, inv := ψ', hom_inv_id := hψ_left, inv_hom_id := hψ_right }, hψ_lb,
    fun δ₀ δ y hy hδ z hexp ↦ h_pt_eq δ₀ δ y hy hδ z hexp⟩

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma pullbackRigidification_congr {T Y T' Y' : Scheme.{0}} {s : T ⟶ Y} {s' : T' ⟶ Y'}
    {h₁ h₂ : Y' ⟶ Y} {g₁ g₂ : T' ⟶ T} (hh : h₁ = h₂) (hg : g₁ = g₂)
    (w₁ : s' ≫ h₁ = g₁ ≫ s) (w₂ : s' ≫ h₂ = g₂ ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackCongr hh).hom.app L) ≫
        (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification w₂ L α).hom =
      (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification w₁ L α).hom := by
  subst hh hg; simp [Scheme.Modules.pullbackCongr]

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma pullbackRigidification_congr_inv {T Y T' Y' : Scheme.{0}} {s : T ⟶ Y} {s' : T' ⟶ Y'}
    {h₁ h₂ : Y' ⟶ Y} {g₁ g₂ : T' ⟶ T} (hh : h₁ = h₂) (hg : g₁ = g₂)
    (w₁ : s' ≫ h₁ = g₁ ≫ s) (w₂ : s' ≫ h₂ = g₂ ≫ s) (L : Y.Modules)
    (α : (Scheme.Modules.pullback s).obj L ≅ 𝟙_ T.Modules) :
    (Scheme.Modules.pullback s').map ((Scheme.Modules.pullbackCongr hh).inv.app L) ≫
        (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification w₁ L α).hom =
      (TauCeti.AlgebraicGeometry.RigidifiedLineBundle.pullbackRigidification w₂ L α).hom := by
  subst hh hg; simp [Scheme.Modules.pullbackCongr]


end Lib.HilbertModularForms.Geometry.Engine
