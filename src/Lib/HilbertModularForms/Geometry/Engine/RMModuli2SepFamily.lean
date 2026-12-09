module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
import Lib.HilbertModularForms.Geometry.Engine.NewLineBundleCocycle
import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Dense
import Lib.HilbertModularForms.Geometry.Engine.RMShiftedRiemannAux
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

lemma appTop_injective_of_abelian_of_dense {B : Scheme.{0}}
    {κ Z : Type} {ηpt : κ → (Spec (.of ℂ) ⟶ B)} (A : AbelianScheme B)
    {e_A : Z → (Spec (.of ℂ) ⟶ A.toScheme)} (he_sep : New.IsSeparatingFamily e_A)
    (he_over : ∀ z, ∃ k, e_A z ≫ A.toOver.hom = ηpt k) :
    Function.Injective A.zeroSection.appTop.hom := by
  intro f₁ f₂ hf
  refine ofSection_injective_on fun C t _ ↦ he_sep.pointFn_ext
    (New.PointFn.isRegularOn_ofSection f₁) (New.PointFn.isRegularOn_ofSection f₂)
    (fun z _ ↦ ?_) C t New.landsIn_top
  obtain ⟨k, hk⟩ := he_over z
  let A_k := A.baseChange (ηpt k)
  let p₁ : A_k.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom (ηpt k)
  let a₀ : Spec (.of ℂ) ⟶ A.toScheme := ηpt k ≫ A.zeroSection
  have ha₀ : a₀ ≫ A.toOver.hom = ηpt k := by
    rw [Category.assoc, A.zeroSection_comp_toOver_hom, Category.comp_id]
  let z' := pullback.lift (e_A z) (𝟙 _) (by simpa using hk)
  let z₀ := pullback.lift a₀ (𝟙 _) (by simpa using ha₀)
  have : Smooth A_k.toOver.hom := A_k.smooth
  have : GeometricallyConnected A_k.toOver.hom := A_k.geometricallyConnected
  have : GeometricallyIntegral A_k.toOver.hom :=
    TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral A_k.toOver.hom
  have : IsIntegral A_k.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton A_k.toOver.hom
  have hconst := New.Variety.hasConstFunctions_of_isPullback
    (A := A_k.toOver) (point := A_k.zeroSection) A_k.zeroSection_comp_toOver_hom
    (X := A_k.toScheme) (T := Spec (.of ℂ)) (p := 𝟙 _) (s := A_k.toOver.hom) (q := 𝟙 _)
    (IsPullback.of_id_fst (f := A_k.toOver.hom))
  have hz_eq : z' ≫ A_k.toOver.hom = z₀ ≫ A_k.toOver.hom := by
    change z' ≫ pullback.snd A.toOver.hom (ηpt k) = z₀ ≫ pullback.snd A.toOver.hom (ηpt k)
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have h1 := hconst (p₁.appTop f₁) (.of ℂ) z' z₀ hz_eq
  have h2 := hconst (p₁.appTop f₂) (.of ℂ) z' z₀ hz_eq
  change New.PointFn.ofSection f₁ (.of ℂ) (z' ≫ p₁) =
    New.PointFn.ofSection f₁ (.of ℂ) (z₀ ≫ p₁) at h1
  change New.PointFn.ofSection f₂ (.of ℂ) (z' ≫ p₁) =
    New.PointFn.ofSection f₂ (.of ℂ) (z₀ ≫ p₁) at h2
  have hp1_z : z' ≫ p₁ = e_A z := pullback.lift_fst _ _ _
  have hp1_0 : z₀ ≫ p₁ = a₀ := pullback.lift_fst _ _ _
  rw [hp1_z, hp1_0] at h1 h2
  have ha_eq : New.PointFn.ofSection f₁ (.of ℂ) a₀ = New.PointFn.ofSection f₂ (.of ℂ) a₀ := by
    dsimp only [a₀]
    rw [← New.PointFn.ofSection_appTop, ← New.PointFn.ofSection_appTop,
      show A.zeroSection.appTop f₁ = A.zeroSection.appTop f₂ from hf]
  exact h1.trans (ha_eq.trans h2.symm)

omit [Fintype (RMLevelIndex P e (r * r * n))] [IsNoetherianRing O] in
lemma rmShifted_ηU_τ₀_injective
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    Function.Injective (fun δ : RMTwoTorsionIndex P ↦ Xsh.ηU (Xsh.τ₀, δ)) := by
  intro δ₁ δ₂ hη
  dsimp only at hη
  have hpt : (Csh.point (Xsh.τ₀, δ₁)).left = (Csh.point (Xsh.τ₀, δ₂)).left := by
    rw [← Xsh.ηU_eq, ← Xsh.ηU_eq, hη]
  let q := (Csh.point (Xsh.τ₀, δ₁)).left ≫ (Csh.proj 0).left
  have hq (δ : RMTwoTorsionIndex P) :
      ((New.ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).IsHomogeneousCoords
        ((Csh.point (Xsh.τ₀, δ)).left ≫ (Csh.proj 0).left)
        (fun s ↦ rmLevelThetaCoord P e n r Xsh.τ₀ s (rmTwoTorsionLift P Xsh.τ₀ δ)) := by
    rw [← Over.comp_left, Csh.point_comp_proj]
    have hspec := (Classical.choose_spec (ProjSpace.exists_isHomogeneousCoords
      (v := fun s ↦ rmShiftedThetaCoord P e n r Xsh.τ₀ δ s
        (rmLevelLift P e (r ^ i * (r * r * n)) Xsh.τ₀ 0))
      (Spec.map (CommRingCat.ofHom ιO)) (Classical.choose_spec
        (exists_rmShiftedThetaCoord_ne_zero P he hn hr hr1 Xsh.τ₀ δ
          (rmLevelLift P e (r ^ i * (r * r * n)) Xsh.τ₀ 0))).isUnit)).2
    have h0 : rmLevelLift P e (r ^ i * (r * r * n)) Xsh.τ₀ 0 = 0 := rmLevelLift_zero _ _ _ _
    simpa only [rmShiftedCoordPoint, h0, rmShiftedThetaCoord, map_zero, neg_zero, zero_add,
      Complex.exp_zero, one_mul, Over.homMk_left] using hspec
  have hq1 := hq δ₁; have hq2 := hpt ▸ hq δ₂
  obtain ⟨j, hj⟩ := New.LineBundle.exists_landsIn
    ((New.ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst) q
  have hu1 := (hq1.landsIn_iff_isUnit j).1 hj; have hu2 := (hq2.landsIn_iff_isUnit j).1 hj
  let u := (rmLevelThetaCoord P e n r Xsh.τ₀ j (rmTwoTorsionLift P Xsh.τ₀ δ₂)) /
    (rmLevelThetaCoord P e n r Xsh.τ₀ j (rmTwoTorsionLift P Xsh.τ₀ δ₁))
  have hu : IsUnit u := (div_ne_zero hu2.ne_zero hu1.ne_zero).isUnit
  have hv_eq : (fun s ↦ rmLevelThetaCoord P e n r Xsh.τ₀ s (rmTwoTorsionLift P Xsh.τ₀ δ₂)) =
      u • fun s ↦ rmLevelThetaCoord P e n r Xsh.τ₀ s (rmTwoTorsionLift P Xsh.τ₀ δ₁) := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, u]
    have h1 := hq1.transition_mul_eq hu1 s; have h2 := hq2.transition_mul_eq hu2 s
    have h1ne := hu1.ne_zero
    calc rmLevelThetaCoord P e n r Xsh.τ₀ s (rmTwoTorsionLift P Xsh.τ₀ δ₂)
        = _ * rmLevelThetaCoord P e n r Xsh.τ₀ j (rmTwoTorsionLift P Xsh.τ₀ δ₂) := h2.symm
      _ = rmLevelThetaCoord P e n r Xsh.τ₀ j (rmTwoTorsionLift P Xsh.τ₀ δ₂) /
            rmLevelThetaCoord P e n r Xsh.τ₀ j (rmTwoTorsionLift P Xsh.τ₀ δ₁) *
            (_ * rmLevelThetaCoord P e n r Xsh.τ₀ j (rmTwoTorsionLift P Xsh.τ₀ δ₁)) := by
          field_simp [h1ne]
      _ = _ := by rw [h1]
  let gbc := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, 0))
  let pt (δ : RMTwoTorsionIndex P) :=
    gbc.pointEquiv ((Xsh.u (Xsh.τ₀, 0)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ))
  have hpt_left (δ : RMTwoTorsionIndex P) : (pt δ).left =
      ((Xsh.u (Xsh.τ₀, 0)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ)).left ≫
        pullback.fst Xsh.A_U.hom (Xsh.ηU (Xsh.τ₀, 0)) := by
    simp only [pt, gbc.pointEquiv_apply, Over.comp_left, Over.map_obj_left]; rfl
  have hpt_c (δ : RMTwoTorsionIndex P) : Xsh.N_U.IsHomogeneousCoords (pt δ).left
      (fun s ↦ rmLevelThetaCoord P e n r Xsh.τ₀ s (rmTwoTorsionLift P Xsh.τ₀ δ)) := by
    have h0_th : flip (rmShiftedThetaCoord P e n r Xsh.τ₀ 0) (rmTwoTorsionLift P Xsh.τ₀ δ) =
        fun s ↦ rmLevelThetaCoord P e n r Xsh.τ₀ s (rmTwoTorsionLift P Xsh.τ₀ δ) :=
      funext fun s ↦ rmShiftedThetaCoord_zero_shift P e n r Xsh.τ₀ s (rmTwoTorsionLift P Xsh.τ₀ δ)
    rw [hpt_left, ← h0_th]
    exact (Xsh.u_theta (Xsh.τ₀, 0)).hasFieldCoords (rmTwoTorsionLift P Xsh.τ₀ δ)
  have hpt12 : (pt δ₁).left = (pt δ₂).left :=
    Xsh.embeds.eq_of_isHomogeneousCoords ((pt δ₁).w.trans (pt δ₂).w.symm)
      (hv_eq ▸ (hpt_c δ₁).smul hu) (hpt_c δ₂) (New.LineBundle.exists_landsIn _ _)
  have hsub : rmTwoTorsionLift P Xsh.τ₀ δ₁ - rmTwoTorsionLift P Xsh.τ₀ δ₂ ∈ rmLattice P Xsh.τ₀ := by
    rw [← Xsh.u_lattice (Xsh.τ₀, 0), (Xsh.u (Xsh.τ₀, 0)).eq_zero_iff, map_sub, sub_eq_zero]
    exact gbc.pointEquiv.injective (Over.OverMorphism.ext hpt12)
  exact (rmTwoTorsionLift_sub_mem_iff P Xsh.τ₀ δ₁ δ₂).mp hsub

omit [Fintype (RMLevelIndex P e (r * r * n))] [IsNoetherianRing O] in
lemma rmShifted_fib_isDenseFamily
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (p : HilbertHalfSpace F × RMTwoTorsionIndex P) :
    IsDenseFamily fun z : RMComplexSpace F ↦ ((Xsh.u p).expMap z).left := by
  let A_p := (Over.pullback (Xsh.ηU p)).obj Xsh.A_U
  have : Smooth A_p.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback Xsh.A_U.hom _) Xsh.isAbelian.toSmooth
  have : Flat A_p.hom := inferInstance
  have : LocallyOfFiniteType A_p.hom := inferInstance
  have h_id_dense : IsDenseFamily (fun _ : Unit ↦ 𝟙 (Spec (.of ℂ))) := fun x ↦
    subset_closure ⟨(), Subsingleton.elim _ _⟩
  refine h_id_dense.of_fibres A_p.hom A_p.hom.isOpenMap fun _ y hy ↦ ?_
  obtain ⟨z, hz⟩ := (Xsh.u p).surjective (Over.homMk y hy)
  exact ⟨z, congrArg CommaMorphism.left hz⟩

lemma rmShifted_twoTorsion_lift_spec
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {δ₀ : RMTwoTorsionIndex P} (y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)
    (hy : y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU (Xsh.τ₀, δ₀)) :
    ∃ δ : RMTwoTorsionIndex P,
      y ≫ rmShiftedAct Xsh = Xsh.ηU (Xsh.τ₀, δ₀ + δ) ∧
      (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))).pointEquiv
          ((Xsh.u (Xsh.τ₀, δ₀)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ)) =
        Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy) := by
  let gbc := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))
  let y_tor : (Over.map (Xsh.ηU (Xsh.τ₀, δ₀))).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶
      (rmShiftedTwoTorsion Xsh).toOver :=
    Over.homMk y (by simp [hy])
  let y_A : (Over.map (Xsh.ηU (Xsh.τ₀, δ₀))).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ Xsh.A_U :=
    Over.homMk (y ≫ (rmShiftedTwoTorsionι Xsh).left) (by rw [Category.assoc, Over.w]; exact hy)
  have hyA_eq : y_A = y_tor ≫ rmShiftedTwoTorsionι Xsh := Over.OverMorphism.ext rfl
  have hyA_two : (2 : ℕ) • y_A = 0 := by
    rw [hyA_eq, ← comp_nsmul, rmShiftedTwoTorsionι_two_smul Xsh, AddMonObj.comp_zero]
  let y_fib := gbc.pointEquiv.symm y_A
  obtain ⟨z, hz⟩ := (Xsh.u (Xsh.τ₀, δ₀)).surjective y_fib
  have h2z : (2 : ℕ) • z ∈ rmLattice P Xsh.τ₀ := by
    rw [← Xsh.u_lattice (Xsh.τ₀, δ₀), (Xsh.u (Xsh.τ₀, δ₀)).eq_zero_iff, map_nsmul, hz]
    exact gbc.pointEquiv.injective (by rw [map_nsmul, map_zero, gbc.pointEquiv.apply_symm_apply, hyA_two])
  obtain ⟨δ, hsub⟩ := exists_rmTwoTorsionLift_sub_mem P Xsh.τ₀ h2z
  have h_exp : (Xsh.u (Xsh.τ₀, δ₀)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ) = y_fib := by
    rw [← hz, ← sub_eq_zero, ← map_sub, ← (Xsh.u (Xsh.τ₀, δ₀)).eq_zero_iff,
      Xsh.u_lattice (Xsh.τ₀, δ₀)]
    simpa only [neg_sub] using neg_mem hsub
  have h_gbc_eq : gbc.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap (rmTwoTorsionLift P Xsh.τ₀ δ)) = y_A := by
    rw [h_exp]; exact gbc.pointEquiv.apply_symm_apply y_A
  exact ⟨δ, (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.2.2.2 (Xsh.τ₀, δ₀) δ y hy h_gbc_eq,
    h_gbc_eq⟩

def rmShiftedA1Pt (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)
    {δ₀ : RMTwoTorsionIndex P}
    (hy : y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU (Xsh.τ₀, δ₀))
    (z : RMComplexSpace F) :
    Over.mk y ⟶ (Over.pullback (rmShiftedTwoTorsion Xsh).structureMap).obj Xsh.A_U :=
  let gbc := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, δ₀))
  Over.homMk (pullback.lift (gbc.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap z)).left y (by
    have hw := (gbc.pointEquiv ((Xsh.u (Xsh.τ₀, δ₀)).expMap z)).w
    simp only [Over.map_obj_hom, Over.tensorUnit_hom] at hw
    exact hw.trans hy.symm)) (pullback.lift_snd _ _ _)

def rmShiftedA2Pt (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier)
    {p : HilbertHalfSpace F × RMTwoTorsionIndex P}
    (hy : y ≫ rmShiftedAct Xsh = Xsh.ηU p) (z : RMComplexSpace F) :
    Over.mk y ⟶ (Over.pullback (rmShiftedAct Xsh)).obj Xsh.A_U :=
  let gbc := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU p)
  Over.homMk (pullback.lift (gbc.pointEquiv ((Xsh.u p).expMap z)).left y (by
    have hw := (gbc.pointEquiv ((Xsh.u p).expMap z)).w
    simp only [Over.map_obj_hom, Over.tensorUnit_hom] at hw
    exact hw.trans hy.symm)) (pullback.lift_snd _ _ _)

omit [Fintype (RMLevelIndex P e (r * r * n))] in
lemma rmShifted_A1_isSeparatingFamily
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    New.IsSeparatingFamily fun k :
        { y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier //
          ∃ δ₀, y ≫ (rmShiftedTwoTorsion Xsh).structureMap = Xsh.ηU (Xsh.τ₀, δ₀) } ×
        RMComplexSpace F ↦
      (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2).left := by
  let p₁ := (rmShiftedTwoTorsion Xsh).structureMap
  have hC := (rmShiftedLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO Csh).2
  have : IsLocallyNoetherian Xsh.U_sh.toScheme := LocallyOfFiniteType.isLocallyNoetherian Xsh.U_sh.ι
  have : Smooth Xsh.A_U.hom := Xsh.isAbelian.toSmooth
  have : Flat Xsh.A_U.hom := inferInstance
  have : LocallyOfFiniteType Xsh.A_U.hom := inferInstance
  have : Flat (rmShiftedTwoTorsion Xsh).toOver.hom := (rmShiftedTwoTorsion Xsh).flat
  have : LocallyOfFinitePresentation (rmShiftedTwoTorsion Xsh).toOver.hom :=
    (rmShiftedTwoTorsion Xsh).locallyOfFinitePresentation
  have : LocallyOfFiniteType (rmShiftedTwoTorsion Xsh).toOver.hom := inferInstance
  let W := { y : Spec (.of ℂ) ⟶ (rmShiftedTwoTorsion Xsh).carrier //
    ∃ δ₀, y ≫ p₁ = Xsh.ηU (Xsh.τ₀, δ₀) }
  let ηpt : W → (Spec (.of ℂ) ⟶ Xsh.U_sh.toScheme) := fun w ↦ w.1 ≫ p₁
  let y_pt (w : W) : Over.mk (ηpt w) ⟶ (rmShiftedTwoTorsion Xsh).toOver := Over.homMk w.1 rfl
  let e_pt (w : W) (z : RMComplexSpace F) : Over.mk (ηpt w) ⟶ Xsh.A_U :=
    let gbc := New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (Xsh.τ₀, w.2.choose))
    Over.homMk (gbc.pointEquiv ((Xsh.u (Xsh.τ₀, w.2.choose)).expMap z)).left (by
      have hw := (gbc.pointEquiv ((Xsh.u (Xsh.τ₀, w.2.choose)).expMap z)).w
      simp only [Over.map_obj_hom, Over.tensorUnit_hom] at hw
      exact hw.trans w.2.choose_spec.symm)
  have hy_sep : New.IsSeparatingFamily fun w : W ↦ (y_pt w).left :=
    rmShiftedTwoTorsion_isReduced_and_dense Xsh
  have he_fib (w : W) : IsDenseFamily fun z : RMComplexSpace F ↦
      (pullback.lift (e_pt w z).left (𝟙 (Spec (.of ℂ))) (by
        rw [(e_pt w z).w]; exact (Category.id_comp _).symm) :
        Spec (.of ℂ) ⟶ pullback Xsh.A_U.hom (ηpt w)) := by
    let δ₀ := w.2.choose
    have hη : Xsh.ηU (Xsh.τ₀, δ₀) = ηpt w := w.2.choose_spec.symm
    let ιpb : pullback Xsh.A_U.hom (Xsh.ηU (Xsh.τ₀, δ₀)) ≅ pullback Xsh.A_U.hom (ηpt w) :=
      pullback.congrHom rfl hη
    have hd_comp : DenseRange (fun z : RMComplexSpace F ↦
        ιpb.hom (((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left (IsLocalRing.closedPoint ℂ))) :=
      ιpb.hom.surjective.denseRange.comp (rmShifted_fib_isDenseFamily Xsh (Xsh.τ₀, δ₀)) ιpb.hom.continuous
    have hpt (z : RMComplexSpace F) :
        ((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left ≫ ιpb.hom =
          pullback.lift (e_pt w z).left (𝟙 (Spec (.of ℂ))) (by
            rw [(e_pt w z).w]; exact (Category.id_comp _).symm) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.congrHom_hom, pullback.lift_fst, pullback.lift_fst]; rfl
      · rw [Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id, pullback.lift_snd]
        simpa [Over.map_obj_hom, Over.tensorUnit_hom] using ((Xsh.u (Xsh.τ₀, δ₀)).expMap z).w
    have h_rng : Set.range (fun z : RMComplexSpace F ↦
        ιpb.hom (((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left (IsLocalRing.closedPoint ℂ))) =
        Set.range (fun z : RMComplexSpace F ↦
          (pullback.lift (e_pt w z).left (𝟙 (Spec (.of ℂ))) (by
            rw [(e_pt w z).w]; exact (Category.id_comp _).symm) :
            Spec (.of ℂ) ⟶ pullback Xsh.A_U.hom (ηpt w)) (IsLocalRing.closedPoint ℂ)) := by
      ext pt; constructor <;> rintro ⟨z, rfl⟩ <;> refine ⟨z, ?_⟩
      · change _ = (((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left ≫ ιpb.hom) (IsLocalRing.closedPoint ℂ)
        rw [hpt z]
      · change (((Xsh.u (Xsh.τ₀, δ₀)).expMap z).left ≫ ιpb.hom) (IsLocalRing.closedPoint ℂ) = _
        rw [hpt z]
    dsimp only [New.IsDenseFamily, DenseRange]
    rw [← h_rng]; exact hd_comp
  have hprod := New.IsSeparatingFamily.prod (A := Xsh.A_U) (B := (rmShiftedTwoTorsion Xsh).toOver)
    (ξ := fun δ₀ ↦ Xsh.ηU (Xsh.τ₀, δ₀)) hy_sep Xsh.τ₀_dense Xsh.eU_sep.1 he_fib
  let idL : (Xsh.A_U ⊗ (rmShiftedTwoTorsion Xsh).toOver).left ≅
      ((Over.pullback p₁).obj Xsh.A_U).left := Iso.refl _
  have h_rng : (fun k : W × RMComplexSpace F ↦
      idL.hom ((CartesianMonoidalCategory.lift (e_pt k.1 k.2) (y_pt k.1)).left
        (IsLocalRing.closedPoint ℂ))) =
      fun k : W × RMComplexSpace F ↦
        (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2).left (IsLocalRing.closedPoint ℂ) := by
    ext k
    have hp : (CartesianMonoidalCategory.lift (e_pt k.1 k.2) (y_pt k.1)).left ≫ idL.hom =
        (rmShiftedA1Pt Xsh k.1.1 k.1.2.choose_spec k.2).left := by
      dsimp only [idL]
      rw [Iso.refl_hom, Category.comp_id, Over.lift_left]
      apply pullback.hom_ext <;> simp [e_pt, y_pt, rmShiftedA1Pt]
    exact congrArg (fun m : Spec (.of ℂ) ⟶ ((Over.pullback p₁).obj Xsh.A_U).left ↦
      m (IsLocalRing.closedPoint ℂ)) hp
  refine ⟨hprod.1, ?_⟩
  have hd_comp : DenseRange (fun k : W × RMComplexSpace F ↦
      idL.hom ((CartesianMonoidalCategory.lift (e_pt k.1 k.2) (y_pt k.1)).left
        (IsLocalRing.closedPoint ℂ))) :=
    idL.hom.surjective.denseRange.comp hprod.2 idL.hom.continuous
  dsimp only [New.IsDenseFamily, DenseRange]
  rw [← h_rng]; exact hd_comp


end Lib.HilbertModularForms.Geometry.Engine
