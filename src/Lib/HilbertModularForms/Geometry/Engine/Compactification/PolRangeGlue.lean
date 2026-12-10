module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeFiber
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeSNF
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Symmetric-Box Morphism Gluing over `F₂`

Constructs `uSymmF₂ N hN` (`Spec (Polyannulus F₂ g (symmBox q N)) ⟶ X.fiber (arcBaseMapF₁ arc E' F₂)`)
together with homogeneous coordinates `uSymmF₂_coords` and `torusPolyannulus` evaluation
`uSymmF₂_eval_delta`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section FiberGlue
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
  {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left} (arc : RMGenericArc X w₀)
  {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
  [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
  [Algebra arc.E E'] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
  (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver)
  {M_tor : ℕ} {F₁ : Type}
  [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
  [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
  [Fintype (RMLevelIndex P e (r * r * n))]
  {w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
    (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁}
  (snf : PolRangeSNFData w)

/-- The glued symmetric-box morphism `Spec (Polyannulus F₂ g (symmBox q N)) ⟶ X.fiber (arcBaseMapF₁ arc E' F₂)`. -/
def uSymmF₂ (N : ℕ) (hN : 1 ≤ N) :
    let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
    let hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
    let hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
    Over.mk (Spec.algebraMap snf.F₂ (Polyannulus snf.F₂ (Module.finrank ℚ F) (symmBox q hq0 hq1 (Module.finrank ℚ F) N))) ⟶
      X.fiber (arcBaseMapF₁ arc E' snf.F₂) :=
  let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
  let hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
  let hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  let rN := symmBox q hq0 hq1 (Module.finrank ℚ F) N
  let φR := mapPolyannulus (K := F₁) (L := snf.F₂) snf.hF₂_algMap_norm rN
  let A_E' := (Over.pullback (Spec.algebraMap V' E')).obj 𝒜
  let gN := Spec.map (CommRingCat.ofHom φR) ≫ (w.u_symm N hN).left ≫
    Limits.pullback.fst A_E'.hom (Spec.algebraMap E' F₁) ≫ genericFibreToFamily arc eA
  Over.homMk (Limits.pullback.lift gN (Spec.algebraMap snf.F₂ _) <| by
    have h1 : Limits.pullback.fst A_E'.hom (Spec.algebraMap E' F₁) ≫ genericFibreToFamily arc eA ≫ X.A_U.hom =
        ((Over.pullback (Spec.algebraMap E' F₁)).obj A_E').hom ≫ Spec.algebraMap E' F₁ ≫ arcBaseMapE' arc E' := by
      rw [(isPullback_genericFibreToFamily arc eA).w, ← Category.assoc, Limits.pullback.condition]; simp [Category.assoc]
    have h2 : Spec.map (CommRingCat.ofHom φR) ≫ Spec.algebraMap F₁ (Polyannulus F₁ _ rN) =
        Spec.algebraMap snf.F₂ (Polyannulus snf.F₂ _ rN) ≫ Spec.algebraMap F₁ snf.F₂ := by
      dsimp only [Spec.algebraMap]; rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext c m
      change algebraMap F₁ snf.F₂ (if m = 0 then c else 0) = if m = 0 then algebraMap F₁ snf.F₂ c else 0
      split_ifs <;> simp
    have h3 : Spec.algebraMap F₁ snf.F₂ ≫ Spec.algebraMap E' F₁ = Spec.algebraMap E' snf.F₂ := by
      dsimp only [Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext c; exact (IsScalarTower.algebraMap_apply E' F₁ snf.F₂ c).symm
    dsimp only [gN, arcBaseMapF₁, Over.mk_hom]
    rw [Category.assoc, Category.assoc, Category.assoc, h1, ← Category.assoc (w.u_symm N hN).left, (w.u_symm N hN).w]
    dsimp only [Over.mk_hom]
    rw [← Category.assoc, h2, Category.assoc, ← Category.assoc (Spec.algebraMap F₁ snf.F₂), h3])
    (Limits.pullback.lift_snd _ _ _)

lemma uSymmF₂_fst (N : ℕ) (hN : 1 ≤ N) :
    let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
    let hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
    let hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
    let rN := symmBox q hq0 hq1 (Module.finrank ℚ F) N
    let φR := mapPolyannulus (K := F₁) (L := snf.F₂) snf.hF₂_algMap_norm rN
    (uSymmF₂ arc eA snf N hN).left ≫ (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left =
      Spec.map (CommRingCat.ofHom φR) ≫ (w.u_symm N hN).left ≫
        Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₁) ≫
          genericFibreToFamily arc eA := by
  dsimp only [uSymmF₂, Over.homMk_left]
  exact Limits.pullback.lift_fst _ _ _

lemma uSymmF₂_coords (N : ℕ) (hN : 1 ≤ N) (B : Type) [CommRing B]
    (ψ : Polyannulus snf.F₂ (Module.finrank ℚ F)
      (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N) →+* B) :
    (X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).IsHomogeneousCoords
      (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N hN).left)
      (fun j ↦ ψ ((mapEntireLaurent snf.hF₂_algMap_norm (w.F_laurent j)).toPolyannulus _)) := by
  let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
  let hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
  let hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  let rN := symmBox q hq0 hq1 (Module.finrank ℚ F) N
  let φR := mapPolyannulus (K := F₁) (L := snf.F₂) snf.hF₂_algMap_norm rN
  have hw := w.hu_symm_coords N hN B (ψ.comp φR)
  have hmor : Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N hN).left ≫
      (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left =
      Spec.map (CommRingCat.ofHom (ψ.comp φR)) ≫ (w.u_symm N hN).left ≫
        Limits.pullback.fst _ (Spec.algebraMap E' F₁) ≫ genericFibreToFamily arc eA := by
    rw [uSymmF₂_fst arc eA snf N hN, ← Category.assoc (Spec.map _), ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change (X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).IsHomogeneousCoords _ _
  have heq : (fun j ↦ (ψ.comp φR) ((w.F_laurent j).toPolyannulus
        (symmBox q hq0 hq1 (Module.finrank ℚ F) N))) =
      fun j ↦ ψ ((mapEntireLaurent snf.hF₂_algMap_norm (w.F_laurent j)).toPolyannulus
        (symmBox q hq0 hq1 (Module.finrank ℚ F) N)) := funext fun j ↦ by
    rw [mapEntireLaurent_toPolyannulus]; rfl
  simp only [IsHomogeneousCoords.pull_iff, Category.assoc] at hw ⊢
  rwa [hmor, ← heq]

omit [IsAdicComplete (IsLocalRing.maximalIdeal V') V'] snf in
lemma u_symm_eq_u_gF₁_on_symm2 (N : ℕ) (hN : 2 ≤ N)
    {q : ℝ} {hq0 : 0 < q} {hq1 : q < 1}
    {r₂ : PolyannulusRadii (Module.finrank ℚ F)} (hr₂_eq : r₂ = symmBox q hq0 hq1 (Module.finrank ℚ F) 2)
    (h2N : r₂ ≤ symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N)
    (h2g : r₂ ≤ w.r_g) :
    (Lib.AlgebraicGeometry.Degeneration.specOver (K := F₁) (Polyannulus.restrict h2N) ≫ w.u_symm N (by omega)).left =
      (Lib.AlgebraicGeometry.Degeneration.specOver (K := F₁) (Polyannulus.restrict h2g) ≫ w.u_gF₁).left := by
  let A_E' := (Over.pullback (Spec.algebraMap V' E')).obj 𝒜
  let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj A_E'
  have hpb_E' : IsPullback eA.hom.left A_E'.hom (arc.abelianVariety.baseChange E').toOver.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(Over.w _).trans (Category.comp_id _).symm⟩
  have : IsSeparated A_E'.hom := MorphismProperty.of_isPullback hpb_E' inferInstance
  have : IsSeparated A_F₁.hom := MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ (Spec.algebraMap E' F₁)) inferInstance
  refine eq_of_eval_unitSeq_eq w.ϖ_F₁ w.hϖ0 w.hϖ1 (fun i ↦ ?_) A_F₁ _ _
    (Lib.AlgebraicGeometry.Degeneration.specOver (K := F₁) (Polyannulus.restrict h2N) ≫ w.u_symm N (by omega)).w
    (Lib.AlgebraicGeometry.Degeneration.specOver (K := F₁) (Polyannulus.restrict h2g) ≫ w.u_gF₁).w fun m ↦ ?_
  · rw [hr₂_eq]; simp only [PolyannulusRadii.unit, symmBox, boxRadii, zpow_neg, zpow_natCast]
    exact ⟨pow_le_one₀ hq0.le hq1.le, (one_le_inv₀ (pow_pos hq0 _)).mpr (pow_le_one₀ hq0.le hq1.le)⟩
  · let y := fun i ↦ unitSeq w.ϖ_F₁ w.hϖ0 w.hϖ1 (m i)
    have hy_norm : ∀ i, ‖(y i : F₁)‖ = 1 := fun i ↦ norm_unitSeq w.ϖ_F₁ w.hϖ0 w.hϖ1 (m i)
    have hy₂ : ∀ i, r₂.ρ i ≤ ‖(y i : F₁)‖ ∧ ‖(y i : F₁)‖ ≤ r₂.R i := fun i ↦ by
      rw [hy_norm i, hr₂_eq]; simp only [symmBox, boxRadii, zpow_neg, zpow_natCast]
      exact ⟨pow_le_one₀ hq0.le hq1.le, (one_le_inv₀ (pow_pos hq0 _)).mpr (pow_le_one₀ hq0.le hq1.le)⟩
    have hy_δ : ∀ i, 1 - w.δ ≤ ‖(y i : F₁)‖ ∧ ‖(y i : F₁)‖ ≤ 1 + w.δ := fun i ↦
      ⟨by rw [hy_norm i]; linarith [w.hδ0], by rw [hy_norm i]; linarith [w.hδ0]⟩
    let rN := symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N
    have hyN : ∀ i, rN.ρ i ≤ ‖(y i : F₁)‖ ∧ ‖(y i : F₁)‖ ≤ rN.R i :=
      fun i ↦ ⟨(h2N i).1.trans (hy₂ i).1, (hy₂ i).2.trans (h2N i).2⟩
    have hyg : ∀ i, w.r_g.ρ i ≤ ‖(y i : F₁)‖ ∧ ‖(y i : F₁)‖ ≤ w.r_g.R i :=
      fun i ↦ ⟨(h2g i).1.trans (hy₂ i).1, (hy₂ i).2.trans (h2g i).2⟩
    have hL : Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) r₂ y hy₂).toRingHom) ≫
        (Lib.AlgebraicGeometry.Degeneration.specOver (K := F₁) (Polyannulus.restrict h2N) ≫ w.u_symm N (by omega)).left = (w.u_F₁ y).left := by
      rw [← w.hu_symm_eval N (by omega) y hyN]
      simp only [Over.comp_left, Lib.AlgebraicGeometry.Degeneration.specOver, Over.homMk_left,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
    have hR : Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) r₂ y hy₂).toRingHom) ≫
        (Lib.AlgebraicGeometry.Degeneration.specOver (K := F₁) (Polyannulus.restrict h2g) ≫ w.u_gF₁).left = (w.u_F₁ y).left := by
      rw [← w.hu_F₁_eval y hyg hy_δ]
      simp only [Over.comp_left, Lib.AlgebraicGeometry.Degeneration.specOver, Over.homMk_left,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
    exact hL.trans hR.symm

lemma uSymmF₂_eval_delta (N : ℕ) (hN : 2 ≤ N)
    (x : Fin (Module.finrank ℚ F) → snf.F₂ˣ)
    (hx_δ : x ∈ torusPolyannulus snf.F₂ (Module.finrank ℚ F) w.δ) :
    let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
    let hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
    let hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
    let rN := symmBox q hq0 hq1 (Module.finrank ℚ F) N
    let hxN : ∀ i, rN.ρ i ≤ ‖(x i : snf.F₂)‖ ∧ ‖(x i : snf.F₂)‖ ≤ rN.R i := fun i ↦
      ⟨(boxRadii_le_boxRadii (fun _ ↦ by omega) (fun _ ↦ by omega) i).1.trans ((w.hδ_lo i).trans (hx_δ i).1),
        ((hx_δ i).2.trans (w.hδ_hi i)).trans (boxRadii_le_boxRadii (fun _ ↦ by omega) (fun _ ↦ by omega) i).2⟩
    Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN x hxN).toRingHom) ≫
      (uSymmF₂ arc eA snf N (by omega)).left =
        (snf.u_F₂ x).left ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom.left := by
  intro q hq0 hq1 rN hxN
  let r₂ := symmBox q hq0 hq1 (Module.finrank ℚ F) 2
  have h2N : r₂ ≤ rN := boxRadii_le_boxRadii (fun _ ↦ by omega) (fun _ ↦ by omega)
  have h2g : r₂ ≤ w.r_g := w.hr_thick_h.trans w.hr_hle
  have hx₂ : ∀ i, r₂.ρ i ≤ ‖(x i : snf.F₂)‖ ∧ ‖(x i : snf.F₂)‖ ≤ r₂.R i :=
    fun i ↦ ⟨(w.hδ_lo i).trans (hx_δ i).1, (hx_δ i).2.trans (w.hδ_hi i)⟩
  have hxg : ∀ i, w.r_g.ρ i ≤ ‖(x i : snf.F₂)‖ ∧ ‖(x i : snf.F₂)‖ ≤ w.r_g.R i :=
    fun i ↦ ⟨(h2g i).1.trans (hx₂ i).1, (hx₂ i).2.trans (h2g i).2⟩
  apply Limits.pullback.hom_ext (f := X.A_U.hom) (g := arcBaseMapF₁ arc E' snf.F₂)
  · have hring1 : (Polyannulus.eval (L := snf.F₂) rN x hxN).toRingHom.comp
        (mapPolyannulus (K := F₁) (L := snf.F₂) snf.hF₂_algMap_norm rN) =
        (Polyannulus.eval (L := snf.F₂) r₂ x hx₂).toRingHom.comp (Polyannulus.restrict (K := F₁) h2N).toRingHom :=
      RingHom.ext fun f ↦ by
        change Polyannulus.eval rN x hxN (mapPolyannulus snf.hF₂_algMap_norm rN f) =
          Polyannulus.eval r₂ x hx₂ (Polyannulus.restrict h2N f)
        rw [eval_mapPolyannulus, Polyannulus.eval_restrict]
    have hring2 : (Polyannulus.eval (L := snf.F₂) w.r_g x hxg).toRingHom =
        (Polyannulus.eval (L := snf.F₂) r₂ x hx₂).toRingHom.comp (Polyannulus.restrict (K := F₁) h2g).toRingHom :=
      RingHom.ext fun f ↦ (Polyannulus.eval_restrict h2g x hx₂ f).symm
    have h1 : Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN x hxN).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (mapPolyannulus (K := F₁) (L := snf.F₂) snf.hF₂_algMap_norm rN)) ≫
        (w.u_symm N (by omega)).left =
        Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) r₂ x hx₂).toRingHom) ≫
        (Lib.AlgebraicGeometry.Degeneration.specOver (K := F₁) (Polyannulus.restrict h2N) ≫ w.u_symm N (by omega)).left := by
      dsimp only [Lib.AlgebraicGeometry.Degeneration.specOver]
      simp only [Over.comp_left, Over.homMk_left, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hring1]
    have h2 : Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) w.r_g x hxg).toRingHom) ≫ w.u_gF₁.left =
        Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) r₂ x hx₂).toRingHom) ≫
        (Lib.AlgebraicGeometry.Degeneration.specOver (K := F₁) (Polyannulus.restrict h2g) ≫ w.u_gF₁).left := by
      dsimp only [Lib.AlgebraicGeometry.Degeneration.specOver]
      simp only [Over.comp_left, Over.homMk_left, ← Category.assoc, hring2, CommRingCat.ofHom_comp, Spec.map_comp]
    have hag := u_symm_eq_u_gF₁_on_symm2 arc eA N hN rfl h2N h2g
    have hmain : Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN x hxN).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (mapPolyannulus (K := F₁) (L := snf.F₂) snf.hF₂_algMap_norm rN)) ≫
        (w.u_symm N (by omega)).left =
        Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) w.r_g x hxg).toRingHom) ≫ w.u_gF₁.left :=
      h1.trans ((congrArg (Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) r₂ x hx₂).toRingHom) ≫ ·) hag).trans h2.symm)
    have hA : (Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN x hxN).toRingHom) ≫
          (uSymmF₂ arc eA snf N (by omega)).left) ≫
          Limits.pullback.fst X.A_U.hom (arcBaseMapF₁ arc E' snf.F₂) =
        (Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN x hxN).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (mapPolyannulus (K := F₁) (L := snf.F₂) snf.hF₂_algMap_norm rN)) ≫
          (w.u_symm N (by omega)).left) ≫
          Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom (Spec.algebraMap E' F₁) ≫
            genericFibreToFamily arc eA := by
      rw [Category.assoc]; exact congrArg (Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN x hxN).toRingHom) ≫ ·)
        (uSymmF₂_fst arc eA snf N (by omega)) |>.trans (by simp only [Category.assoc])
    have hB := congrArg (· ≫ Limits.pullback.fst ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).hom
      (Spec.algebraMap E' F₁) ≫ genericFibreToFamily arc eA) hmain
    have hC := congrArg (· ≫ genericFibreToFamily arc eA) (snf.hu_F₂_eval x hxg hx_δ)
    have hD := congrArg ((snf.u_F₂ x).left ≫ ·) (polRange_fiberGrpIso_hom_left_fst arc eA snf.F₂)
    simp only [Category.assoc] at hB hC hD ⊢
    exact hA.trans (hB.trans (hC.symm.trans hD.symm))
  · have hw1 : (uSymmF₂ arc eA snf N (by omega)).left ≫ Limits.pullback.snd X.A_U.hom (arcBaseMapF₁ arc E' snf.F₂) =
        Spec.algebraMap snf.F₂ (Polyannulus snf.F₂ (Module.finrank ℚ F) rN) :=
      (uSymmF₂ arc eA snf N (by omega)).w
    have hw2 : (fiberGrpIso arc eA (F₁ := snf.F₂)).hom.left ≫ Limits.pullback.snd X.A_U.hom (arcBaseMapF₁ arc E' snf.F₂) =
        ((Over.pullback (Spec.algebraMap E' snf.F₂)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)).hom :=
      (fiberGrpIso arc eA (F₁ := snf.F₂)).hom.w
    have h_rhs : ((snf.u_F₂ x).left ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom.left) ≫
        Limits.pullback.snd X.A_U.hom (arcBaseMapF₁ arc E' snf.F₂) = 𝟙 (Spec (CommRingCat.of snf.F₂)) := by
      erw [Category.assoc, hw2, (snf.u_F₂ x).w]; rfl
    refine .trans ?_ h_rhs.symm
    rw [Category.assoc, hw1]
    dsimp only [Over.mk_hom, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hco : (Polyannulus.eval (L := snf.F₂) rN x hxN).toRingHom.comp (algebraMap snf.F₂ _) = RingHom.id snf.F₂ :=
      RingHom.ext fun c ↦ (Polyannulus.eval _ x hxN).commutes c
    rw [hco, CommRingCat.ofHom_id, Spec.map_id]

end FiberGlue
end Lib.HilbertModularForms.Geometry.Engine
