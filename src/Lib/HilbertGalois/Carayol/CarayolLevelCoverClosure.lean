module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverBase
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverRing
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverStab
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.HilbertGalois.Carayol.CarayolLevelCoverOrbit
import Lib.HilbertGalois.Carayol.CarayolQuatActDescent
import Lib.HilbertGalois.Carayol.CarayolSimilCosetFinite
import Lib.HilbertGalois.Carayol.CarayolSimilGraphClosure
import TauCeti.NumberTheory.NumberField.Countable

/-!
# Blocker B (Part 5a): Reduced Closure, Extra Torsion & Finite Dense Family on `M_{K_Y}`

Constructs the reduced projective flat closure `M_Y ⊆ ∏_{Option (Fin s)} A₀_tot` over
`Spec R'`, its projection `π_base : M_Y → M₀`, extra `α_lev`-torsion maps `p_extra j`,
holomorphy along `ℍ`, exact orbit equivalence with `CarayolSimilCurve ... K_Y`, and a finite
dense family `j_Y` with generic specialization along `ℍ`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Pre-smoothness closure package for a Blocker B level cover `M_Y → Spec R'`. -/
structure CarayolLevelCoverClosure {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    (α_lev : 𝓞 (cmCompositum F d)) (s : ℕ)
    (a : Fin s → carayolAdelicAlg D (cmCompositum F d))
    (hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal) where
  M_Y : Over (Spec (CommRingCat.of (carayolLevelLocRing D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)))
  [isProper : IsProper M_Y.hom]
  [hasProj : New.Variety.HasProjEmbedding M_Y.hom]
  [isReduced : AlgebraicGeometry.IsReduced M_Y.left]
  [isFlat : Flat M_Y.hom]
  M₀ : Over (Spec (CommRingCat.of (carayolLevelLocRing D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev)))
  [isSmoothM₀ : SmoothOfRelativeDimension 1 M₀.hom]
  π_M_R : M₀.left ⟶ pkg.G.base.left
  hπ_M_R : π_M_R ≫ pkg.G.base.hom = M₀.hom ≫
    New.specMap (Subalgebra.inclusion (carayolGoodLocRing_le_levelLocRing hw_lev pkg.hw)).toRingHom
  π_M0 : M_Y ⟶ M₀
  pts : (carayolSimilAdelic D d × UpperHalfPlane) → (Spec (CommRingCat.of ℂ) ⟶ M_Y.left)
  h_sep : New.IsSeparatingFamily pts
  h_over : ∀ n, pts n ≫ M_Y.hom =
    Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) α_lev hw_lev).val))
  hπ_pts : ∀ n, pts n ≫ (π_M0.left ≫ π_M_R) = pkg.G.complexPts (pkg.hκ.symm.mp n)
  y_extra : carayolSimilAdelic D d → Fin s → carayolAlg D (cmCompositum F d)
  hy_extra : ∀ g j, carayolDiagEmbE D (cmCompositum F d) (y_extra g j) *
    (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g).x.val - a j ∈
    carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  p_extra : letI := pkg.hfinJ; letI := pkg.hModI
    Fin s → (Over.mk (π_M0.left ≫ π_M_R) ⟶ pkg.X.total)
  hp_extra_pt : ∀ j n, pts n ≫ (p_extra j).left =
    (pkg.e (pkg.hκ.symm.mp n) (carayolBetaPeriodMap
      (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) n.1)
      n.2 (y_extra n.1 j))).left
  hp_kill : letI := pkg.hfinJ; letI := pkg.hModI; ∀ j, α_lev • p_extra j = 0
  hsep_M_Y : ∀ {Z : Over (Spec (CommRingCat.of _))} {f₁ f₂ : Z ⟶ M_Y},
    f₁.left ≫ (π_M0.left ≫ π_M_R) = f₂.left ≫ (π_M0.left ≫ π_M_R) →
    (∀ j : Fin s, f₁.left ≫ (p_extra j).left = f₂.left ≫ (p_extra j).left) →
    f₁ = f₂
  h_hol : ∀ (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane),
    New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then pts (g, ⟨w, hw⟩) else pts (g, z₀)) (z₀ : ℂ)
  h_orbit_iff : ∀ (z₁ z₂ : UpperHalfPlane) (g₁ g₂ : carayolSimilAdelic D d),
    carayolSimilCurveSetoid D τ₀ hindef.1 d
      (carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) (pkg.r ^ pkg.i_cut) s a)
      (z₁, g₁) (z₂, g₂) ↔
    pts (g₁, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g₁ z₁) =
    pts (g₂, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g₂ z₂)
  S_Y : Type
  [hS_Y_fin : Finite S_Y]
  j_Y : S_Y → carayolSimilAdelic D d × UpperHalfPlane
  h_dense : New.IsDenseFamily fun i : S_Y ↦ pts (j_Y i)
  hz_s : ∀ (i : S_Y) (z' : UpperHalfPlane),
    pts (j_Y i) (closedPoint ℂ) ⤳ pts ((j_Y i).1, z') (closedPoint ℂ)

attribute [instance] CarayolLevelCoverClosure.isProper CarayolLevelCoverClosure.hasProj
  CarayolLevelCoverClosure.isReduced CarayolLevelCoverClosure.isFlat
  CarayolLevelCoverClosure.isSmoothM₀ CarayolLevelCoverClosure.hS_Y_fin

/-- Constructs `CarayolLevelCoverClosure` for any extra torsion datum `(α_lev, a)`. -/
theorem exists_carayol_levelCoverClosure {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hF2 : 2 ≤ Module.finrank ℚ F) {hindef : D.IsIndefiniteCurveQuat τ₀}
    {𝒪 : D.QuatOrder} {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    (pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad)
    {α_lev : 𝓞 (cmCompositum F d)} (hα_ne : α_lev ≠ 0)
    {s : ℕ} (a : Fin s → carayolAdelicAlg D (cmCompositum F d))
    (ha_tor : ∀ j : Fin s,
      carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (α_lev : cmCompositum F d)) * a j ∈
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b)
    (hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal) :
    Nonempty (CarayolLevelCoverClosure pkg α_lev s a hw_lev) := by
  classical
  let E := cmCompositum F d
  let e₀ := Classical.choice hindef.1
  let N₁ := pkg.r ^ 2 * pkg.N₀
  let J := carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁
  let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  let fOf : carayolSimilAdelic D d → CarayolSignedFrame d e₀ :=
    fun g ↦ carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  let R := carayolGoodLocRing D d S_bad pkg.r (Nat.card J) pkg.hw
  let R' := carayolLevelLocRing D d S_bad pkg.r (Nat.card J) α_lev hw_lev
  have hR_le : R ≤ R' := carayolGoodLocRing_le_levelLocRing hw_lev pkg.hw
  obtain ⟨hR'_noeth, hR'_ic, hR'_ded, -, -⟩ := carayolLevelLocRing_properties hw_lev
  have _ : IsNoetherianRing R' := hR'_noeth
  have _ : IsIntegrallyClosed R' := hR'_ic
  have _ : IsDedekindDomain R' := hR'_ded
  let emb' : CommRingCat.of R' ⟶ CommRingCat.of ℂ :=
    CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R'.val)
  have hemb' : Function.Injective emb' :=
    (RingHom.injective (cmEmbAt F d τ₀)).comp Subtype.val_injective
  let _ : Algebra R' ℂ := emb'.hom.toAlgebra
  let f_RR' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) :=
    New.specMap (Subalgebra.inclusion hR_le).toRingHom
  have hemb_comp : Spec.map emb' ≫ f_RR' =
      Spec.map (CommRingCat.ofHom ((cmEmbAt F d τ₀).comp R.val)) := by
    change Spec.map emb' ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]; congr 1
  let M₀ : Over (Spec (CommRingCat.of R')) := (Over.pullback f_RR').obj pkg.G.base
  let π_M_R : M₀.left ⟶ pkg.G.base.left := pullback.fst pkg.G.base.hom f_RR'
  have hπ_M_R : π_M_R ≫ pkg.G.base.hom = M₀.hom ≫ f_RR' := pullback.condition
  let _ := pkg.hfinJ; let _ := pkg.hfinI; let _ := pkg.hModI
  have _ : SmoothOfRelativeDimension 1 pkg.G.base.hom := pkg.G.smooth_base
  have _ : SmoothOfRelativeDimension 1 M₀.hom := by
    simp only [M₀, Over.pullback_obj_left, Over.pullback_obj_hom]; infer_instance
  let A_tot_R : Over (Spec (CommRingCat.of R)) := Over.mk (pkg.X.total.hom ≫ pkg.G.base.hom)
  have _ : IsProper A_tot_R.hom := by change IsProper (pkg.X.total.hom ≫ pkg.G.base.hom); infer_instance
  let _ : Fintype J := Fintype.ofFinite J
  let _ : Fintype (carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut) := Fintype.ofFinite _
  have hAtot_emb : (pkg.X.lineBundle.mul ((New.LineBundle.pi pkg.P_lb).pull pkg.X.total.hom)).IsProjEmbedding A_tot_R.hom :=
    pkg.X.embeds.mul pkg.hP_emb
  let A₀_tot : Over (Spec (CommRingCat.of R')) := (Over.pullback f_RR').obj A_tot_R
  let π_A_R : A₀_tot.left ⟶ pkg.X.total.left := pullback.fst A_tot_R.hom f_RR'
  have hπ_A_R : π_A_R ≫ pkg.X.total.hom ≫ pkg.G.base.hom = A₀_tot.hom ≫ f_RR' := pullback.condition
  have _ : IsProper A₀_tot.hom := by
    simp only [A₀_tot, Over.pullback_obj_left, Over.pullback_obj_hom]; infer_instance
  have _ : New.Variety.HasProjEmbedding A₀_tot.hom :=
    ⟨hAtot_emb.of_isPullback (IsPullback.of_hasPullback A_tot_R.hom f_RR')⟩
  let p_A0_M0 : A₀_tot ⟶ M₀ := Over.homMk
    (pullback.lift (π_A_R ≫ pkg.X.total.hom) A₀_tot.hom (by rw [Category.assoc]; exact hπ_A_R))
    (pullback.lift_snd _ _ _)
  have hp_A0_M0_fst : p_A0_M0.left ≫ π_M_R = π_A_R ≫ pkg.X.total.hom := pullback.lift_fst _ _ _
  choose y_extra hy_extra using fun (g : carayolSimilAdelic D d) (j : Fin s) ↦
    exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b (fOf g) (a j)
  let liftA0 (n : carayolSimilAdelic D d × UpperHalfPlane) (u : carayolTangentSpace F) :
      New.specOver R' ℂ ⟶ A₀_tot :=
    Over.homMk (pullback.lift (pkg.e (pkg.hκ.symm.mp n) u).left (Spec.map emb') (by
      change (pkg.e (pkg.hκ.symm.mp n) u).left ≫ pkg.X.total.hom ≫ pkg.G.base.hom = Spec.map emb' ≫ f_RR'
      rw [← Category.assoc, (pkg.e (pkg.hκ.symm.mp n) u).w]
      exact (pkg.h_over _).trans hemb_comp.symm))
      (pullback.lift_snd _ _ _)
  have hliftA0_fst (n u) : (liftA0 n u).left ≫ π_A_R = (pkg.e (pkg.hκ.symm.mp n) u).left :=
    pullback.lift_fst _ _ _
  let Fpt : Option (Fin s) → (carayolSimilAdelic D d × UpperHalfPlane) → (New.specOver R' ℂ ⟶ A₀_tot) :=
    fun idx n ↦ match idx with
      | none => liftA0 n 0
      | some j => liftA0 n (carayolBetaPeriodMap (fOf n.1) n.2 (y_extra n.1 j))
  let C : New.Variety.ReducedClosure (Z := fun _ : Option (Fin s) ↦ A₀_tot) Fpt :=
    Classical.choice inferInstance
  let M_Y := C.scheme
  have hMY_prop_proj := carayolReducedClosure_isProper_and_projective C
  have _ : IsProper M_Y.hom := hMY_prop_proj.1
  have _ : New.Variety.HasProjEmbedding M_Y.hom := hMY_prop_proj.2
  have _ : AlgebraicGeometry.IsReduced M_Y.left := C.isSeparatingFamily.1
  have _ : Flat M_Y.hom := flat_carayol_base_over_dedekind hemb' C.isSeparatingFamily (fun n ↦ (C.point n).w)
  let π_M0 : M_Y ⟶ M₀ := C.proj none ≫ p_A0_M0
  let π_base : M_Y.left ⟶ pkg.G.base.left := π_M0.left ≫ π_M_R
  have hπ_pts (n : carayolSimilAdelic D d × UpperHalfPlane) :
      (C.point n).left ≫ π_base = pkg.G.complexPts (pkg.hκ.symm.mp n) := by
    rw [show π_base = (C.proj none).left ≫ p_A0_M0.left ≫ π_M_R from by simp [π_base, π_M0, Category.assoc],
      ← Category.assoc, ← Over.comp_left, C.point_comp_proj, hp_A0_M0_fst, ← Category.assoc, hliftA0_fst]
    exact (pkg.e (pkg.hκ.symm.mp n) 0).w
  have hproj_base (idx : Option (Fin s)) : C.proj idx ≫ p_A0_M0 = π_M0 := by
    have _ : IsProper M₀.hom := by
      simp only [M₀, Over.pullback_obj_left, Over.pullback_obj_hom]; infer_instance
    refine New.IsSeparatingFamily.hom_ext (e := C.point) C.isSeparatingFamily fun n ↦ Over.OverMorphism.ext ?_
    have hL (k : Option (Fin s)) : ((C.point n ≫ C.proj k ≫ p_A0_M0).left) =
        pullback.lift (pkg.G.complexPts (pkg.hκ.symm.mp n)) (Spec.map emb')
          (by rw [pkg.h_over, hemb_comp]) := by
      apply pullback.hom_ext
      · rw [Over.comp_left, Over.comp_left, ← Category.assoc, ← Over.comp_left, C.point_comp_proj]
        cases k with
        | none =>
          rw [Category.assoc, hp_A0_M0_fst, ← Category.assoc, hliftA0_fst, (pkg.e _ _).w, pullback.lift_fst]; rfl
        | some j =>
          rw [Category.assoc, hp_A0_M0_fst, ← Category.assoc, hliftA0_fst, (pkg.e _ _).w, pullback.lift_fst]; rfl
      · rw [pullback.lift_snd]
        exact (C.point n ≫ C.proj k ≫ p_A0_M0).w
    exact (hL idx).trans (hL none).symm
  let p_extra (j : Fin s) : Over.mk π_base ⟶ pkg.X.total :=
    Over.homMk ((C.proj (some j)).left ≫ π_A_R) (by
      rw [Category.assoc, ← hp_A0_M0_fst, ← Category.assoc, ← Over.comp_left, hproj_base (some j)]; rfl)
  have hp_extra_pt (j : Fin s) (n : carayolSimilAdelic D d × UpperHalfPlane) :
      (C.point n).left ≫ (p_extra j).left =
        (pkg.e (pkg.hκ.symm.mp n) (carayolBetaPeriodMap (fOf n.1) n.2 (y_extra n.1 j))).left := by
    change (C.point n).left ≫ (C.proj (some j)).left ≫ π_A_R = _
    rw [← Category.assoc, ← Over.comp_left, C.point_comp_proj]; exact hliftA0_fst _ _
  let e_base (n : carayolSimilAdelic D d × UpperHalfPlane) :
      Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n)) ⟶ Over.mk π_base :=
    Over.homMk (C.point n).left (hπ_pts n)
  have hp_none_zero : (Over.homMk ((C.proj none).left ≫ π_A_R)
      (by rw [Category.assoc, ← hp_A0_M0_fst, ← Category.assoc, ← Over.comp_left]; rfl) :
      Over.mk π_base ⟶ pkg.X.total) = 0 := by
    refine New.IsSeparatingFamily.hom_ext (e := e_base) C.isSeparatingFamily fun n ↦ Over.OverMorphism.ext ?_
    have hL : (e_base n).left ≫ (C.proj none).left ≫ π_A_R = (pkg.e (pkg.hκ.symm.mp n) 0).left := by
      change (C.point n).left ≫ (C.proj none).left ≫ π_A_R = _
      rw [← Category.assoc, ← Over.comp_left, C.point_comp_proj]; exact hliftA0_fst _ _
    have hR : (e_base n ≫ (0 : Over.mk π_base ⟶ pkg.X.total)).left = (pkg.e (pkg.hκ.symm.mp n) 0).left := by
      rw [AddMonObj.comp_zero, map_zero]
    exact hL.trans hR.symm
  have hp_kill (j : Fin s) : α_lev • p_extra j = 0 := by
    refine New.IsSeparatingFamily.hom_ext (e := e_base) C.isSeparatingFamily fun n ↦ ?_
    have h1 : e_base n ≫ (α_lev • p_extra j) = α_lev • (e_base n ≫ p_extra j) :=
      New.ModuleObj.comp_smul (e_base n) α_lev (p_extra j)
    have h2 : e_base n ≫ p_extra j = pkg.e (pkg.hκ.symm.mp n) (carayolBetaPeriodMap (fOf n.1) n.2 (y_extra n.1 j)) :=
      Over.OverMorphism.ext (hp_extra_pt j n)
    have h3 : α_lev • (e_base n ≫ p_extra j) = 0 := by
      have hmp : pkg.hκ.mp (pkg.hκ.symm.mp n) = n := cast_cast pkg.hκ.symm pkg.hκ n
      have hsm_n := pkg.he_smul (pkg.hκ.symm.mp n) α_lev (carayolBetaPeriodMap (fOf n.1) n.2 (y_extra n.1 j))
      rw [hmp] at hsm_n
      have hker_n := pkg.he_ker (pkg.hκ.symm.mp n)
        (carayolCMActionFun τ₀ (fun _ ↦ -1) d n.2 α_lev (carayolBetaPeriodMap (fOf n.1) n.2 (y_extra n.1 j)))
      rw [hmp] at hker_n
      rw [h2, hsm_n, hker_n, carayolBetaPeriodMap_cm_smul (fOf n.1) n.2 α_lev (y_extra n.1 j)]
      have had : carayolDiagEmbE D E ((α_lev : E) • y_extra n.1 j) * (fOf n.1).x.val ∈ ℳ := by
        have hmul : carayolDiagEmbE D E ((α_lev : E) • y_extra n.1 j) * (fOf n.1).x.val =
            carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) *
              (carayolDiagEmbE D E (y_extra n.1 j) * (fOf n.1).x.val - a j) +
            carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) * a j := by
          rw [mul_sub, sub_add_cancel, ← mul_assoc]
          congr 1; rcases y_extra n.1 j with ⟨_, _, _, _⟩
          refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
            simp [carayolDiagEmbE, carayolCMInclAdelic, quatMap, Algebra.smul_def]
        rw [hmul]
        exact ℳ.add_mem (carayolSelfDualAdelicLat_cmMul 𝒪 d pkg.P_pel.α Q pkg.b α_lev (hy_extra n.1 j)) (ha_tor j)
      exact Submodule.subset_span ⟨(α_lev : E) • y_extra n.1 j, had, rfl⟩
    exact h1.trans (h3.trans (AddMonObj.comp_zero (e_base n)).symm)
  have hsep_M_Y : ∀ {Z : Over (Spec (CommRingCat.of R'))} {f₁ f₂ : Z ⟶ M_Y},
      f₁.left ≫ (π_M0.left ≫ π_M_R) = f₂.left ≫ (π_M0.left ≫ π_M_R) →
      (∀ j : Fin s, f₁.left ≫ (p_extra j).left = f₂.left ≫ (p_extra j).left) →
      f₁ = f₂ := fun {Z f₁ f₂} hbase hEx ↦ by
    apply C.hom_ext; intro idx
    apply Over.OverMorphism.ext; apply pullback.hom_ext
    · cases idx with
      | none =>
        have h1 : (f₁ ≫ C.proj none).left ≫ π_A_R = f₁.left ≫ (0 : Over.mk π_base ⟶ pkg.X.total).left := by
          rw [Over.comp_left, Category.assoc]; exact congrArg (f₁.left ≫ ·) (congrArg CommaMorphism.left hp_none_zero)
        have h2 : (f₂ ≫ C.proj none).left ≫ π_A_R = f₂.left ≫ (0 : Over.mk π_base ⟶ pkg.X.total).left := by
          rw [Over.comp_left, Category.assoc]; exact congrArg (f₂.left ≫ ·) (congrArg CommaMorphism.left hp_none_zero)
        rw [h1, h2]
        let u₁ : Over.mk (f₁.left ≫ π_base) ⟶ Over.mk π_base := Over.homMk f₁.left rfl
        let u₂ : Over.mk (f₁.left ≫ π_base) ⟶ Over.mk π_base := Over.homMk f₂.left hbase.symm
        exact congrArg CommaMorphism.left ((AddMonObj.comp_zero u₁).trans (AddMonObj.comp_zero u₂).symm)
      | some j => simpa [p_extra, Category.assoc] using hEx j
    · exact (f₁ ≫ C.proj idx).w.trans (f₂ ≫ C.proj idx).w.symm
  have h_hol_congr {X : Scheme} {φ ψ : ℂ → (Spec (CommRingCat.of ℂ) ⟶ X)} {w₀ : ℂ}
      (h : New.HolomorphicAt φ w₀) (heq : φ =ᶠ[nhds w₀] ψ) : New.HolomorphicAt ψ w₀ := by
    intro U f hf hU
    obtain ⟨hl, han⟩ := h hf (heq.self_of_nhds.symm ▸ hU)
    exact ⟨(hl.and heq).mono fun w ⟨h1, h2⟩ ↦ h2 ▸ h1,
      han.congr (heq.mono fun w h2 ↦ congrArg (f ⟨ℂ⟩) h2)⟩
  have h_hol_Y (g : carayolSimilAdelic D d) (z₀ : UpperHalfPlane) :
      New.HolomorphicAt (fun w : ℂ ↦ if hw : 0 < w.im then (C.point (g, ⟨w, hw⟩)).left
        else (C.point (g, z₀)).left) (z₀ : ℂ) := by
    refine New.HasGermAt.of_jointly_mono C.proj C.hom_ext (fun idx ↦ ?_)
      (fun w ↦ by split_ifs <;> exact (C.point _).w)
    have hcomp : (fun w : ℂ ↦ (if hw : 0 < w.im then (C.point (g, ⟨w, hw⟩)).left else (C.point (g, z₀)).left) ≫ (C.proj idx).left) =
        fun w : ℂ ↦ if hw : 0 < w.im then (Fpt idx (g, ⟨w, hw⟩)).left else (Fpt idx (g, z₀)).left :=
      funext fun w ↦ by split_ifs <;> rw [← Over.comp_left, C.point_comp_proj]
    rw [hcomp]
    have hA0_emb : ((pkg.X.lineBundle.mul ((New.LineBundle.pi pkg.P_lb).pull pkg.X.total.hom)).pull
        π_A_R).IsProjEmbedding A₀_tot.hom :=
      hAtot_emb.of_isPullback (IsPullback.of_hasPullback A_tot_R.hom f_RR')
    have h_hol_A : New.HolomorphicAt (fun w : ℂ ↦ (if hw : 0 < w.im then (Fpt idx (g, ⟨w, hw⟩)).left
        else (Fpt idx (g, z₀)).left) ≫ π_A_R) (z₀ : ℂ) := by
      cases idx with
      | none =>
        have h1 : (fun w : ℂ ↦ (if hw : 0 < w.im then (Fpt none (g, ⟨w, hw⟩)).left else (Fpt none (g, z₀)).left) ≫ π_A_R) =
            fun w : ℂ ↦ if hw : 0 < w.im then (pkg.e (pkg.hκ.symm.mp (g, ⟨w, hw⟩)) 0).left else (pkg.e (pkg.hκ.symm.mp (g, z₀)) 0).left :=
          funext fun w ↦ by split_ifs <;> exact hliftA0_fst _ _
        rw [h1]
        exact ((pkg.h_hol g z₀).2 0).comp (g := fun w : ℂ ↦ (w, (0 : carayolTangentSpace F)))
          (analyticAt_id.prod analyticAt_const)
      | some j =>
        have h1 : (fun w : ℂ ↦ (if hw : 0 < w.im then (Fpt (some j) (g, ⟨w, hw⟩)).left else (Fpt (some j) (g, z₀)).left) ≫ π_A_R) =
            fun w : ℂ ↦ if hw : 0 < w.im then (pkg.e (pkg.hκ.symm.mp (g, ⟨w, hw⟩)) (carayolBetaPeriodMap (fOf g) ⟨w, hw⟩ (y_extra g j))).left
              else (pkg.e (pkg.hκ.symm.mp (g, z₀)) (carayolBetaPeriodMap (fOf g) z₀ (y_extra g j))).left :=
          funext fun w ↦ by split_ifs <;> exact hliftA0_fst _ _
        rw [h1]
        let u₀_j := carayolBetaPeriodMap (fOf g) z₀ (y_extra g j)
        let γ_j : ℂ → ℂ × carayolTangentSpace F := fun w ↦
          (w, if hw : 0 < w.im then carayolBetaPeriodMap (fOf g) ⟨w, hw⟩ (y_extra g j) else u₀_j)
        have hγ0 : ((z₀ : ℂ), u₀_j) = γ_j (z₀ : ℂ) := by simp [γ_j, u₀_j, z₀.im_pos]
        have hγ_an : AnalyticAt ℂ γ_j (z₀ : ℂ) :=
          analyticAt_id.prod ((carayolBetaPeriodMap_analyticAt (fOf g) (y_extra g j) z₀).congr
            (Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z₀.im_pos)
              fun w hw ↦ by simp [hw]))
        have hcomp_hol := (hγ0 ▸ (pkg.h_hol g z₀).2 u₀_j).comp hγ_an
        exact h_hol_congr hcomp_hol (Filter.Eventually.mono ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds z₀.im_pos)
          fun w hw ↦ by simp [γ_j, hw])
    obtain ⟨p, hp, hcoords⟩ := h_hol_A.exists_isHomogeneousCoords hAtot_emb.isLinearSystem
    exact New.HasGermAt.of_isHomogeneousCoords hA0_emb hp
      (hcoords.mono fun w hw ↦ New.LineBundle.IsHomogeneousCoords.pull_iff.mpr hw)
      (fun w ↦ by split_ifs <;> exact (Fpt idx _).w)
  have h_orbit_iff (z₁ z₂ : UpperHalfPlane) (g₁ g₂ : carayolSimilAdelic D d) :
      carayolSimilCurveSetoid D τ₀ hindef.1 d
        (carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b N₁ (pkg.r ^ pkg.i_cut) s a) (z₁, g₁) (z₂, g₂) ↔
      (C.point (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)).left =
      (C.point (g₂, carayolCanonZ hindef d (e₀ := e₀) g₂ z₂)).left := by
    let n₁ := (g₁, carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
    let n₂ := (g₂, carayolCanonZ hindef d (e₀ := e₀) g₂ z₂)
    refine (carayol_extra_pts_simil_invariant_iff pkg a y_extra hy_extra z₁ z₂ g₁ g₂).trans ?_
    constructor
    · rintro ⟨hη, he_j⟩
      apply congrArg CommaMorphism.left
      apply C.hom_ext; intro idx
      rw [C.point_comp_proj, C.point_comp_proj]
      apply Over.OverMorphism.ext; apply pullback.hom_ext
      · cases idx with
        | none =>
          change (liftA0 n₁ 0).left ≫ π_A_R = (liftA0 n₂ 0).left ≫ π_A_R
          rw [hliftA0_fst, hliftA0_fst]
          let iso : Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n₁)) ≅ Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n₂)) :=
            Over.isoMk (Iso.refl _) (by simpa using hη.symm)
          have h0l : iso.hom.left ≫ (0 : Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n₂)) ⟶ pkg.X.total).left =
              (0 : Over.mk (pkg.G.complexPts (pkg.hκ.symm.mp n₁)) ⟶ pkg.X.total).left :=
            congrArg CommaMorphism.left (AddMonObj.comp_zero iso.hom)
          rw [map_zero, map_zero]; exact (by simpa [iso] using h0l : _ = _).symm
        | some j =>
          change (liftA0 n₁ _).left ≫ π_A_R = (liftA0 n₂ _).left ≫ π_A_R
          rw [hliftA0_fst, hliftA0_fst]
          exact he_j j
      · exact (Fpt idx n₁).w.trans (Fpt idx n₂).w.symm
    · intro hpt
      refine ⟨by rw [← hπ_pts n₁, ← hπ_pts n₂, hpt], fun j ↦ ?_⟩
      rw [← hp_extra_pt j n₁, ← hp_extra_pt j n₂, hpt]
  obtain ⟨M_Y_int, hMY_pos, hMY_le⟩ :=
    exists_carayolCongruenceSimil_le_extraLevelStab hindef 𝒪 d pkg.P_pel.α Q pkg.b N₁ pkg.r pkg.i_cut s
      pkg.compat.hN₁ hα_ne ha_tor
  obtain ⟨S_Y, hS_Y⟩ := finite_doubleCoset_carayolSimil hF2 hindef 𝒪 d
    (carayolCongruenceSimil_open_and_stab 𝒪 d pkg.P_pel.α Q pkg.b hMY_pos).1
  have _ : Countable R' := Subtype.countable
  have hz_s : ∀ s_g : S_Y, ∃ z_s : UpperHalfPlane, ∀ z' : UpperHalfPlane,
      (C.point (s_g.1, z_s)).left (closedPoint ℂ) ⤳ (C.point (s_g.1, z')).left (closedPoint ℂ) := fun s_g ↦ by
    have hI_im : 0 < Complex.I.im := by rw [Complex.I_im]; exact zero_lt_one
    let φ_s : ℂ → (Spec (CommRingCat.of ℂ) ⟶ M_Y.left) :=
      fun w ↦ if hw : 0 < w.im then (C.point (s_g.1, ⟨w, hw⟩)).left else (C.point (s_g.1, ⟨Complex.I, hI_im⟩)).left
    have hφ_s : ∀ w ∈ {w : ℂ | 0 < w.im}, New.HolomorphicAt φ_s w := fun w hw ↦
      h_hol_congr (h_hol_Y s_g.1 ⟨w, hw⟩) (Filter.Eventually.mono
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw) fun w' hw' ↦ by simp [φ_s, hw'])
    obtain ⟨b_s, hb_im, hb_spec⟩ := New.Variety.exists_generic_member M_Y.hom (φ := φ_s)
      (isOpen_lt continuous_const Complex.continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, hI_im⟩) hφ_s
    refine ⟨⟨b_s, hb_im⟩, fun z' ↦ ?_⟩
    simpa only [show φ_s b_s = (C.point (s_g.1, ⟨b_s, hb_im⟩)).left from dite_eq_left hb_im,
      show φ_s z'.1 = (C.point (s_g.1, z')).left from dite_eq_left z'.im_pos] using hb_spec z'.1 z'.im_pos
  choose z_s hz_s using hz_s
  let j_Y : S_Y → carayolSimilAdelic D d × UpperHalfPlane := fun s_g ↦ (s_g.1, z_s s_g)
  have h_dense_Y : New.IsDenseFamily fun i : S_Y ↦ (C.point (j_Y i)).left :=
    C.isSeparatingFamily.2.of_specializes fun ⟨g, w⟩ ↦ by
      obtain ⟨γ, hγ, s_g, hs_g, k, hk, hg⟩ := hS_Y g
      let fs_g := carayolFrameShift hindef d (e₀ := e₀) g
      let γ_elt : carayolSimilRatPos D d := ⟨γ, hγ⟩
      let z_s0 : UpperHalfPlane := carayolSimilActUHP τ₀ hindef.1 γ_elt⁻¹ (fs_g.1 • w)
      have hz_act : carayolSimilActUHP τ₀ hindef.1 γ_elt z_s0 = fs_g.1 • w := by
        simp only [z_s0, ← carayolSimilActUHP_mul, mul_inv_cancel, carayolSimilActUHP_one]
      have hsim : carayolSimilCurveSetoid D τ₀ hindef.1 d
          (carayolExtraLevelStab 𝒪 d pkg.P_pel.α Q pkg.b N₁ (pkg.r ^ pkg.i_cut) s a) (z_s0, s_g) (fs_g.1 • w, g) :=
        ⟨γ_elt, ⟨k, hMY_le hk⟩, hz_act, hg.symm⟩
      have hpt_eq : (C.point (s_g, carayolCanonZ hindef d (e₀ := e₀) s_g z_s0)).left = (C.point (g, w)).left := by
        simpa [carayolCanonZ, fs_g] using (h_orbit_iff z_s0 (fs_g.1 • w) s_g g).mp hsim
      exact ⟨⟨s_g, hs_g⟩, by rw [← hpt_eq]; exact hz_s ⟨s_g, hs_g⟩ _⟩
  exact ⟨{
    M_Y := M_Y, M₀ := M₀, π_M_R := π_M_R, hπ_M_R := hπ_M_R, π_M0 := π_M0,
    pts := fun n ↦ (C.point n).left, h_sep := C.isSeparatingFamily, h_over := fun n ↦ (C.point n).w,
    hπ_pts := hπ_pts, y_extra := y_extra, hy_extra := hy_extra, p_extra := p_extra,
    hp_extra_pt := hp_extra_pt, hp_kill := hp_kill, hsep_M_Y := hsep_M_Y, h_hol := h_hol_Y,
    h_orbit_iff := h_orbit_iff, S_Y := S_Y, j_Y := j_Y, h_dense := h_dense_Y, hz_s := hz_s }⟩

end Lib.HilbertGalois.Carayol
