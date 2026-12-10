module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeGlue
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeSeries
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Torus Translation Equivariance for `uSymmF₂`

Proves `uSymmF₂_translate`: for all `x : Fin g → F₂ˣ`, translating a symmetric box by `x`
intertwines `uSymmF₂` with `AddMonObj.translation (snf.u_F₂ x ≫ fiberGrpIso.hom)`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section TranslateEquiv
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
  [IsMonHom eA.hom] {M_tor : ℕ} {F₁ : Type}
  [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
  [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]
  [Fintype (RMLevelIndex P e (r * r * n))]
  {w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
    (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁}
  (snf : PolRangeSNFData w)

omit [IsMonHom eA.hom] in
lemma uSymmF₂_restrict {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hle : symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N ≤
      symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) K) :
    Spec.map (CommRingCat.ofHom (Polyannulus.restrict (K := snf.F₂) hle).toRingHom) ≫
      (uSymmF₂ arc eA snf K (by omega)).left = (uSymmF₂ arc eA snf N (by omega)).left := by
  let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
  have hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  let rN := symmBox q hq0 hq1 (Module.finrank ℚ F) N
  let bF₂ := arcBaseMapF₁ arc E' snf.F₂
  have : IsSeparated (X.fiber bF₂).hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.A_U.hom bF₂) inferInstance
  let ϖ₂ : snf.F₂ := algebraMap F₁ snf.F₂ w.ϖ_F₁
  have hϖ₂0 : 0 < ‖ϖ₂‖ := (snf.hF₂_algMap_norm w.ϖ_F₁).symm ▸ w.hϖ0
  have hϖ₂1 : ‖ϖ₂‖ < 1 := (snf.hF₂_algMap_norm w.ϖ_F₁).symm ▸ w.hϖ1
  have hrN : PolyannulusRadii.unit (Module.finrank ℚ F) ≤ rN := fun i ↦ by
    simp only [PolyannulusRadii.unit, rN, boxRadii, zpow_neg, zpow_natCast]
    exact ⟨pow_le_one₀ hq0.le hq1.le, (one_le_inv₀ (pow_pos hq0 _)).mpr (pow_le_one₀ hq0.le hq1.le)⟩
  refine eq_of_eval_unitSeq_eq ϖ₂ hϖ₂0 hϖ₂1 hrN (X.fiber bF₂) _ _ ?_ (uSymmF₂ arc eA snf N (by omega)).w fun m ↦ ?_
  · rw [Category.assoc, (uSymmF₂ arc eA snf K (by omega)).w]
    dsimp only [Over.mk_hom, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  · dsimp only
    let y := fun i ↦ unitSeq ϖ₂ hϖ₂0 hϖ₂1 (m i)
    have hy_norm : ∀ i, ‖(y i : snf.F₂)‖ = 1 := fun i ↦ norm_unitSeq ϖ₂ hϖ₂0 hϖ₂1 (m i)
    have hy_δ : y ∈ torusPolyannulus snf.F₂ (Module.finrank ℚ F) w.δ := fun i ↦
      ⟨by rw [hy_norm i]; linarith [w.hδ0], by rw [hy_norm i]; linarith [w.hδ0]⟩
    have hyN : ∀ i, rN.ρ i ≤ ‖(y i : snf.F₂)‖ ∧ ‖(y i : snf.F₂)‖ ≤ rN.R i :=
      fun i ↦ ⟨(hrN i).1.trans (hy_norm i).ge, (hy_norm i).le.trans (hrN i).2⟩
    have hyK : ∀ i, _ ≤ ‖(y i : snf.F₂)‖ ∧ ‖(y i : snf.F₂)‖ ≤ _ :=
      fun i ↦ ⟨(hle i).1.trans (hyN i).1, (hyN i).2.trans (hle i).2⟩
    rw [← Category.assoc]
    have hcomp : Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN y hyN).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Polyannulus.restrict (K := snf.F₂) hle).toRingHom) =
        Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) _ y hyK).toRingHom) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2
    change (Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN y hyN).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Polyannulus.restrict (K := snf.F₂) hle).toRingHom)) ≫
        (uSymmF₂ arc eA snf K (by omega)).left =
        Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN y hyN).toRingHom) ≫
          (uSymmF₂ arc eA snf N (by omega)).left
    rw [hcomp]
    exact (uSymmF₂_eval_delta arc eA snf K hK y hy_δ).trans (uSymmF₂_eval_delta arc eA snf N hN y hy_δ).symm

private lemma uSymmF₂_translate_of_delta (x₀ : Fin (Module.finrank ℚ F) → snf.F₂ˣ)
    (hx₀ : x₀ ∈ torusPolyannulus snf.F₂ (Module.finrank ℚ F) w.δ) (N K : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hle : (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N).scaleUnits x₀ ≤
      symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) K) :
    Spec.map (CommRingCat.ofHom ((Polyannulus.translate x₀ _).toRingHom.comp (Polyannulus.restrict hle).toRingHom)) ≫
      (uSymmF₂ arc eA snf K (by omega)).left =
      (uSymmF₂ arc eA snf N (by omega)).left ≫
        (New.translation (((snf.u_F₂ x₀) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
          𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber (arcBaseMapF₁ arc E' snf.F₂)))).left := by
  let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
  have hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  let rN := symmBox q hq0 hq1 (Module.finrank ℚ F) N
  let bF₂ := arcBaseMapF₁ arc E' snf.F₂
  have : IsSeparated (X.fiber bF₂).hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.A_U.hom bF₂) inferInstance
  let ϖ₂ : snf.F₂ := algebraMap F₁ snf.F₂ w.ϖ_F₁
  have hϖ₂0 : 0 < ‖ϖ₂‖ := (snf.hF₂_algMap_norm w.ϖ_F₁).symm ▸ w.hϖ0
  have hϖ₂1 : ‖ϖ₂‖ < 1 := (snf.hF₂_algMap_norm w.ϖ_F₁).symm ▸ w.hϖ1
  have hrN : PolyannulusRadii.unit (Module.finrank ℚ F) ≤ rN := fun i ↦ by
    simp only [PolyannulusRadii.unit, rN, boxRadii, zpow_neg, zpow_natCast]
    exact ⟨pow_le_one₀ hq0.le hq1.le, (one_le_inv₀ (pow_pos hq0 _)).mpr (pow_le_one₀ hq0.le hq1.le)⟩
  let fIso : ((Over.pullback (Spec.algebraMap E' snf.F₂)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)) ⟶
      X.fiber bF₂ := (fiberGrpIso arc eA (F₁ := snf.F₂)).hom
  let z₀ : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂ := snf.u_F₂ x₀ ≫ fIso
  refine eq_of_eval_unitSeq_eq ϖ₂ hϖ₂0 hϖ₂1 hrN (X.fiber bF₂) _ _ ?_ ?_ fun m ↦ ?_
  · rw [Category.assoc, (uSymmF₂ arc eA snf K (by omega)).w]
    dsimp only [Over.mk_hom, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; exact RingHom.ext fun c ↦ by
      change Polyannulus.translate x₀ rN (Polyannulus.restrict hle (algebraMap snf.F₂ _ c)) = algebraMap snf.F₂ _ c
      rw [AlgHom.commutes, AlgEquiv.commutes]
  · rw [Category.assoc, (New.translation z₀).w]; exact (uSymmF₂ arc eA snf N (by omega)).w
  · let y := fun i ↦ unitSeq ϖ₂ hϖ₂0 hϖ₂1 (m i)
    have hy_norm : ∀ i, ‖(y i : snf.F₂)‖ = 1 := fun i ↦ norm_unitSeq ϖ₂ hϖ₂0 hϖ₂1 (m i)
    have hy_δ : y ∈ torusPolyannulus snf.F₂ (Module.finrank ℚ F) w.δ := fun i ↦
      ⟨by rw [hy_norm i]; linarith [w.hδ0], by rw [hy_norm i]; linarith [w.hδ0]⟩
    have hyx_δ : y * x₀ ∈ torusPolyannulus snf.F₂ (Module.finrank ℚ F) w.δ := fun i ↦ by
      simpa [Units.val_mul, norm_mul, hy_norm i] using hx₀ i
    have hyN : ∀ i, rN.ρ i ≤ ‖(y i : snf.F₂)‖ ∧ ‖(y i : snf.F₂)‖ ≤ rN.R i :=
      fun i ↦ ⟨(hrN i).1.trans (hy_norm i).ge, (hy_norm i).le.trans (hrN i).2⟩
    have hyx_sc : ∀ i, (rN.scaleUnits x₀).ρ i ≤ ‖((y * x₀) i : snf.F₂)‖ ∧ ‖((y * x₀) i : snf.F₂)‖ ≤ (rN.scaleUnits x₀).R i :=
      fun i ↦ by
        simp only [PolyannulusRadii.scaleUnits, PolyannulusRadii.scale, Pi.mul_apply, Units.val_mul, norm_mul]
        exact ⟨by nlinarith [norm_nonneg (x₀ i : snf.F₂), (hyN i).1], by nlinarith [norm_nonneg (x₀ i : snf.F₂), (hyN i).2]⟩
    have hyx_K : ∀ i, _ ≤ ‖((y * x₀) i : snf.F₂)‖ ∧ ‖((y * x₀) i : snf.F₂)‖ ≤ _ :=
      fun i ↦ ⟨(hle i).1.trans (hyx_sc i).1, (hyx_sc i).2.trans (hle i).2⟩
    have hLHS : Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN y hyN).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom ((Polyannulus.translate x₀ rN).toRingHom.comp (Polyannulus.restrict hle).toRingHom)) ≫
          (uSymmF₂ arc eA snf K (by omega)).left) =
        (snf.u_F₂ (y * x₀) ≫ fIso).left := by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        show (Polyannulus.eval (L := snf.F₂) rN y hyN).toRingHom.comp ((Polyannulus.translate x₀ rN).toRingHom.comp (Polyannulus.restrict hle).toRingHom) =
          (Polyannulus.eval (L := snf.F₂) _ (y * x₀) hyx_K).toRingHom from RingHom.ext fun f ↦ by
            change Polyannulus.eval rN y hyN (Polyannulus.translate x₀ rN (Polyannulus.restrict hle f)) = _
            rw [eval_translate_polyannulus rN x₀ y hyN hyx_sc, Polyannulus.eval_restrict]; rfl]
      exact (uSymmF₂_eval_delta arc eA snf K hK (y * x₀) hyx_δ).trans rfl
    have : IsMonHom (fiberGrpIso arc eA (F₁ := snf.F₂)).hom := isMonHom_fiberGrpIso arc eA
    have hRHS : Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN y hyN).toRingHom) ≫
        ((uSymmF₂ arc eA snf N (by omega)).left ≫ (New.translation z₀).left) =
        (snf.u_F₂ (y * x₀) ≫ fIso).left := by
      let ev_pt : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ Over.mk (Spec.algebraMap snf.F₂ (Polyannulus snf.F₂ _ rN)) :=
        Over.homMk (Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := snf.F₂) rN y hyN).toRingHom)) (by
          dsimp only [Over.mk_hom, Spec.algebraMap]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
          have hc : (Polyannulus.eval (L := snf.F₂) rN y hyN).toRingHom.comp (algebraMap snf.F₂ _) = RingHom.id snf.F₂ :=
            RingHom.ext fun c ↦ (Polyannulus.eval _ y hyN).commutes c
          rw [hc, CommRingCat.ofHom_id, Spec.map_id]; rfl)
      let p₁ : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂ := snf.u_F₂ y ≫ fIso
      have hp₁ : (ev_pt ≫ uSymmF₂ arc eA snf N (by omega)) = p₁ := Over.OverMorphism.ext <| by
        rw [Over.comp_left]; exact (uSymmF₂_eval_delta arc eA snf N hN y hy_δ).trans rfl
      have hto : CartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (CommRingCat.of snf.F₂)))) ≫ z₀ = z₀ := by
        rw [show CartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (CommRingCat.of snf.F₂)))) = 𝟙 _ from
          CartesianMonoidalCategory.toUnit_unique _ _, Category.id_comp]
      have h_tr := congrArg Over.Hom.left (New.comp_translation z₀ (ev_pt ≫ uSymmF₂ arc eA snf N (by omega)))
      have hadd : p₁ + z₀ = snf.u_F₂ (y * x₀) ≫ fIso :=
        (fiber_add_of_isMonHom bF₂ _ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom _ (snf.u_F₂ y) (snf.u_F₂ x₀)).trans
          (by rw [← map_mul])
      rw [← Category.assoc]
      change (ev_pt ≫ uSymmF₂ arc eA snf N (by omega)).left ≫ (New.translation z₀).left = _
      rw [← Over.comp_left, h_tr, hp₁, hto, hadd]
    exact hLHS.trans hRHS.symm

/-- Translation equivariance of `uSymmF₂` for ALL `x : Fin g → snf.F₂ˣ`. -/
theorem uSymmF₂_translate (x : Fin (Module.finrank ℚ F) → snf.F₂ˣ) (N K : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hle : (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N).scaleUnits x ≤
      symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) K) :
    Spec.map (CommRingCat.ofHom ((Polyannulus.translate x _).toRingHom.comp (Polyannulus.restrict hle).toRingHom)) ≫
      (uSymmF₂ arc eA snf K (by omega)).left =
      (uSymmF₂ arc eA snf N (by omega)).left ≫
        (New.translation (((snf.u_F₂ x) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
          𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber (arcBaseMapF₁ arc E' snf.F₂)))).left := by
  have hπ_lt : ‖(w.π_box : F₁)‖ < 1 := by
    rw [w.hπ_box]; exact Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  have hπ_δ : 1 - w.δ ≤ ‖(w.π_box : F₁)‖ ∧ ‖(w.π_box : F₁)‖ ≤ 1 + w.δ := by
    rw [w.hπ_box]; exact w.hq_mem_δ
  have hπ_inv : (1 + w.δ)⁻¹ ≤ ‖(w.π_box : F₁)‖ := by rw [w.hπ_box]; exact w.hq_inv_δ
  have hmem : x ∈ Submonoid.closure (torusPolyannulus snf.F₂ (Module.finrank ℚ F) w.δ :
      Set (Fin (Module.finrank ℚ F) → snf.F₂ˣ)) :=
    (exists_torusPolyannulus_gen snf.hF₂_algMap_norm w.hδ0 w.hδ1 w.π_box hπ_lt hπ_δ hπ_inv).symm ▸ Submonoid.mem_top x
  revert N K hN hK hle
  refine Submonoid.closure_induction (motive := fun x _ ↦ ∀ (N K : ℕ) (hN : 2 ≤ N) (hK : 2 ≤ K)
    (hle : (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N).scaleUnits x ≤
      symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) K),
    Spec.map (CommRingCat.ofHom ((Polyannulus.translate x _).toRingHom.comp (Polyannulus.restrict hle).toRingHom)) ≫
      (uSymmF₂ arc eA snf K (by omega)).left =
      (uSymmF₂ arc eA snf N (by omega)).left ≫
        (New.translation (((snf.u_F₂ x) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
          𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber (arcBaseMapF₁ arc E' snf.F₂)))).left)
    ?_ ?_ ?_ hmem
  · intro x₀ hx₀ N K hN hK hle
    exact uSymmF₂_translate_of_delta arc eA snf x₀ hx₀ N K hN hK hle
  · intro N K hN hK hle
    have hNK : symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N ≤
        symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
          (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) K := fun i ↦ by
      simpa [PolyannulusRadii.scaleUnits, PolyannulusRadii.scale] using hle i
    have hring : (Polyannulus.translate (1 : Fin (Module.finrank ℚ F) → snf.F₂ˣ) _).toRingHom.comp
        (Polyannulus.restrict (K := snf.F₂) hle).toRingHom =
        (Polyannulus.restrict (K := snf.F₂) hNK).toRingHom :=
      RingHom.ext fun f ↦ Polyannulus.ext fun m ↦ by
        change (f.coeff m) * (evalChar m (1 : Fin _ → snf.F₂ˣ)).val = f.coeff m
        simp [evalChar_one]
    have : IsMonHom (fiberGrpIso arc eA (F₁ := snf.F₂)).hom := isMonHom_fiberGrpIso arc eA
    let bF₂ := arcBaseMapF₁ arc E' snf.F₂
    let _ : GrpObj (X.fiber bF₂) := ((Over.pullback bF₂).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).grp
    have hz : ((snf.u_F₂ 1) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
        𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂) = 0 := by
      have h1 : ((snf.u_F₂ 1) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
          𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂) =
          (1 : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂) := by
        rw [snf.u_F₂.map_one]
        change (CartesianMonoidalCategory.toUnit _ ≫ η[_]) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom =
          CartesianMonoidalCategory.toUnit _ ≫ η[_]
        rw [Category.assoc, IsMonHom.one_hom]
      have h01 : (1 : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂) = 0 := by
        have h0 := fiber_nsmul_eq_pow bF₂ (𝟙_ _) 0 (1 : 𝟙_ _ ⟶ X.fiber bF₂)
        change 0 • _ = (1 : 𝟙_ _ ⟶ X.fiber bF₂) ^ 0 at h0
        rw [zero_smul] at h0
        have hp0 : ((1 : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂) ^ 0) = 1 := pow_zero _
        exact (h0.trans hp0).symm
      exact h1.trans h01
    rw [hring, uSymmF₂_restrict arc eA snf hN hK hNK]
    have htr0 : (New.translation (((snf.u_F₂ 1) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
        𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂))).left = 𝟙 _ := by
      rw [hz]; simp [New.translation, AddMonObj.comp_zero, _root_.add_zero]
    rw [htr0, Category.comp_id]
  · intro x₁ x₂ _ _ ih₁ ih₂ N K hN hK hle
    let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
    have hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
    have hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
    obtain ⟨N₁, hNN₁, hsc₁⟩ := exists_symmBox_scaleUnits_le hq0 hq1 N x₁
    obtain ⟨K₁, hNK₁, hsc₂⟩ := exists_symmBox_scaleUnits_le hq0 hq1 (max N₁ K) x₂
    have hN₁ : 2 ≤ N₁ := by omega
    have hK₁ : 2 ≤ K₁ := by omega
    have hKK₁ : symmBox q hq0 hq1 (Module.finrank ℚ F) K ≤ symmBox q hq0 hq1 (Module.finrank ℚ F) K₁ :=
      boxRadii_le_boxRadii (fun _ ↦ Int.ofNat_le.mpr (le_trans (le_max_right _ _) hNK₁))
        (fun _ ↦ Int.neg_le_neg (Int.ofNat_le.mpr (le_trans (le_max_right _ _) hNK₁)))
    have hN₁m : symmBox q hq0 hq1 (Module.finrank ℚ F) N₁ ≤ symmBox q hq0 hq1 (Module.finrank ℚ F) (max N₁ K) :=
      boxRadii_le_boxRadii (fun _ ↦ Int.ofNat_le.mpr (le_max_left _ _))
        (fun _ ↦ Int.neg_le_neg (Int.ofNat_le.mpr (le_max_left _ _)))
    have hsc₂'' : (symmBox q hq0 hq1 (Module.finrank ℚ F) N₁).scaleUnits x₂ ≤
        (symmBox q hq0 hq1 (Module.finrank ℚ F) (max N₁ K)).scaleUnits x₂ := fun i ↦ by
      dsimp only [PolyannulusRadii.scaleUnits, PolyannulusRadii.scale]
      exact ⟨mul_le_mul_of_nonneg_left (hN₁m i).1 (norm_nonneg _),
        mul_le_mul_of_nonneg_left (hN₁m i).2 (norm_nonneg _)⟩
    have hsc₂' : (symmBox q hq0 hq1 (Module.finrank ℚ F) N₁).scaleUnits x₂ ≤ symmBox q hq0 hq1 (Module.finrank ℚ F) K₁ :=
      hsc₂''.trans hsc₂
    have hring : ((Polyannulus.translate (x₁ * x₂) (symmBox q hq0 hq1 (Module.finrank ℚ F) N)).toRingHom.comp
          (Polyannulus.restrict hle).toRingHom).comp (Polyannulus.restrict (K := snf.F₂) hKK₁).toRingHom =
        ((Polyannulus.translate x₁ (symmBox q hq0 hq1 (Module.finrank ℚ F) N)).toRingHom.comp
          (Polyannulus.restrict hsc₁).toRingHom).comp
          ((Polyannulus.translate x₂ (symmBox q hq0 hq1 (Module.finrank ℚ F) N₁)).toRingHom.comp
            (Polyannulus.restrict hsc₂').toRingHom) :=
      RingHom.ext fun f ↦ Polyannulus.ext fun m ↦ by
        change (f.coeff m) * (evalChar m (x₁ * x₂)).val = (f.coeff m * (evalChar m x₂).val) * (evalChar m x₁).val
        rw [evalChar_mul, Units.val_mul]; ring
    have hLHS : Spec.map (CommRingCat.ofHom ((Polyannulus.translate (x₁ * x₂) _).toRingHom.comp (Polyannulus.restrict hle).toRingHom)) ≫
          (uSymmF₂ arc eA snf K (by omega)).left =
        Spec.map (CommRingCat.ofHom ((Polyannulus.translate x₁ _).toRingHom.comp (Polyannulus.restrict hsc₁).toRingHom)) ≫
          Spec.map (CommRingCat.ofHom ((Polyannulus.translate x₂ _).toRingHom.comp (Polyannulus.restrict hsc₂').toRingHom)) ≫
            (uSymmF₂ arc eA snf K₁ (by omega)).left := by
      rw [← uSymmF₂_restrict arc eA snf hK hK₁ hKK₁, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        hring, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    rw [hLHS, ih₂ N₁ K₁ hN₁ hK₁ hsc₂', ← Category.assoc, ih₁ N N₁ hN hN₁ hsc₁, Category.assoc]
    have : IsMonHom (fiberGrpIso arc eA (F₁ := snf.F₂)).hom := isMonHom_fiberGrpIso arc eA
    let bF₂ := arcBaseMapF₁ arc E' snf.F₂
    let z₁ : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂ :=
      snf.u_F₂ x₁ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom
    let z₂ : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂ :=
      snf.u_F₂ x₂ ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom
    have hadd : z₁ + z₂ = (snf.u_F₂ (x₁ * x₂) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
        𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂) :=
      (fiber_add_of_isMonHom bF₂ _ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom _ (snf.u_F₂ x₁) (snf.u_F₂ x₂)).trans
        (by rw [← map_mul])
    have htr : (New.translation z₁).left ≫ (New.translation z₂).left =
        (New.translation (z₁ + z₂)).left := by
      rw [← Over.comp_left, New.translation_add]
    change (uSymmF₂ arc eA snf N (by omega)).left ≫ (New.translation z₁).left ≫ (New.translation z₂).left = _
    rw [htr, hadd]

end TranslateEquiv
end Lib.HilbertModularForms.Geometry.Engine
