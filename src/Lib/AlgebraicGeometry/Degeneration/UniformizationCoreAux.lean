module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend
public import Lib.AlgebraicGeometry.Degeneration.BoxProjectiveTrivialize
public import Lib.AlgebraicGeometry.Degeneration.DVRCompleteExt
public import Lib.AlgebraicGeometry.Degeneration.FactorOfAutomorphy
public import Lib.AlgebraicGeometry.Degeneration.ParallelogramBoxTrivialize
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCoreHelpers
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCorePeriod
public import Lib.AlgebraicGeometry.Degeneration.UnitTorusSpecHom
import Lib.AlgebraicGeometry.Degeneration.BLExtendUnitHom
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper Lemmas for `UniformizationCore`
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

/-- Packaged core uniformization data over a finite extension `F₁ / E` of the fraction field of `V`. -/
structure UniformizationCoreWitness (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] {g : ℕ}
    (𝒜 : Over (Spec (CommRingCat.of V))) [GrpObj 𝒜] {κ : Type} [Fintype κ]
    (L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left κ)
    (M_tor : ℕ) (F₁ : Type) [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [Algebra E F₁] [na : NormedAlgebra (DVRFrac V E) F₁] where
  hAlgCompat : ∀ c : E, algebraMap E F₁ c =
    @algebraMap (DVRFrac V E) F₁ _ _ na.toAlgebra ((WithVal.equiv (dvrValuation V E)).symm c)
  ϖ_F₁ : F₁
  hϖ0 : 0 < ‖ϖ_F₁‖
  hϖ1 : ‖ϖ_F₁‖ < 1
  m_rat : ℕ
  hm_rat : 0 < m_rat
  π_box : F₁ˣ
  hπ_box : ‖(π_box : F₁)‖ = ‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))
  u_F₁ : (Fin g → F₁ˣ) →*
    (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ (Over.pullback (Spec.algebraMap E F₁)).obj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜))
  b : Fin g → u_F₁.ker
  hb_lin : LinearIndependent ℝ (fun j i ↦ -Real.log ‖((b j).1 i : F₁)‖)
  hb_span : Subgroup.closure (Set.range fun j ↦ (b j).1) = u_F₁.ker
  hb_roots : ∀ j i, ∃ r : F₁ˣ, r ^ M_tor = (b j).1 i
  hζ_prim : ∃ ζ : F₁, IsPrimitiveRoot ζ M_tor
  hcard_roots : Nat.card {ζ : F₁ˣ // ζ ^ M_tor = 1} = M_tor
  r_g : PolyannulusRadii g
  r_h : PolyannulusRadii g
  hr_gu : PolyannulusRadii.unit g ≤ r_g
  hr_hmul : r_h.mul r_h ≤ r_g
  hr_hle : r_h ≤ r_g
  hr_g_strict : ∀ i, r_g.ρ i < 1 ∧ 1 < r_g.R i
  hr_h_strict : ∀ i, r_h.ρ i < 1 ∧ 1 < r_h.R i
  hr_thick_h : symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g 2 ≤ r_h
  u_gF₁ : Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g r_g)) ⟶ (Over.pullback (Spec.algebraMap E F₁)).obj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)
  hu_gF₁_hom : IsPolyannulusGroupHom hr_hmul hr_hle u_gF₁
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1
  hδ_lo : ∀ i, (symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g 2).ρ i ≤ 1 - δ
  hδ_hi : ∀ i, 1 + δ ≤ (symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g 2).R i
  hq_mem_δ : 1 - δ ≤ ‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ)) ∧ ‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ)) ≤ 1 + δ
  hq_inv_δ : (1 + δ)⁻¹ ≤ ‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))
  hu_inj_unit_fin : ∀ (F₂ : Type) [Field F₂] [Algebra F₁ F₂] [Module.Finite F₁ F₂],
    letI : NormedField F₂ := spectralNorm.normedField F₁ F₂
    letI : IsUltrametricDist F₂ := isUltrametricDist_spectralNorm F₁ F₂
    letI : CompleteSpace F₂ := completeSpace_spectralNorm F₁ F₂
    letI : NormedAlgebra F₁ F₂ := spectralNorm.normedAlgebra F₁ F₂
    ∀ (x : Fin g → F₂ˣ) (hx : ∀ i, r_g.ρ i ≤ ‖(x i : F₂)‖ ∧ ‖(x i : F₂)‖ ≤ r_g.R i),
      (∀ i, ‖(x i : F₂)‖ = 1) →
      Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₂) r_g x hx).toRingHom) ≫ u_gF₁.left =
        Spec.algebraMap F₁ F₂ ≫ (η[(Over.pullback (Spec.algebraMap E F₁)).obj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)]).left →
      x = 1
  hu_F₁_eval : ∀ (x : Fin g → F₁ˣ) (hx : ∀ i, r_g.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_g.R i),
    (∀ i, 1 - δ ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ 1 + δ) →
    Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) r_g x hx).toRingHom) ≫ u_gF₁.left = (u_F₁ x).left
  u_box : Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g (unitBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) 0))) ⟶
    (Over.pullback (Spec.algebraMap E F₁)).obj ((Over.pullback (Spec.algebraMap V E)).obj 𝒜)
  hu_box_eq : u_box = specOver (K := F₁) (Polyannulus.restrict ((unitBox_zero_le_symmBox (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g 2 (by omega)).trans
    (hr_thick_h.trans hr_hle))) ≫ u_gF₁
  hu_box_eval : ∀ (x : Fin g → F₁ˣ) (hx : ∀ i, (unitBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) 0).ρ i ≤ ‖(x i : F₁)‖ ∧
      ‖(x i : F₁)‖ ≤ (unitBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) 0).R i),
    Spec.map (CommRingCat.ofHom (Polyannulus.eval _ x hx).toRingHom) ≫ u_box.left = (u_F₁ x).left
  h01 : ∀ k : Fin g → ℤ, (∀ i, k i = 0 ∨ k i = 1) →
    (L_E.pull (Limits.pullback.fst _ (Spec.algebraMap E F₁))).picClass.pull ((Over.homMk (Spec.algebraMap F₁ _) (Category.comp_id _) ≫ u_F₁ (fun i ↦ π_box ^ k i)) * u_box).left = 0
  hu_inj_unit : ∀ x : Fin g → F₁ˣ, (∀ i, ‖(x i : F₁)‖ = 1) → u_F₁ x = u_F₁ 1 → x = 1
  δ_thin : ℝ
  hδ_thin : δ_thin ∈ Set.Ioo (0 : ℝ) 1
  hδ_thin_le_q2 : δ_thin ≤ (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) ^ 2
  hL_symm2_triv : ∃ G : κ → Polyannulus F₁ g (symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g 2),
    Ideal.span (Set.range G) = ⊤ ∧
    ∀ (B : Type) [CommRing B] (ψ : Polyannulus F₁ g (symmBox (‖ϖ_F₁‖ ^ (1 / (m_rat : ℝ))) (Real.rpow_pos_of_pos hϖ0 _) (Real.rpow_lt_one hϖ0.le hϖ1 (by positivity)) g 2) →+* B),
      (L_E.pull (Limits.pullback.fst _ (Spec.algebraMap E F₁))).IsHomogeneousCoords
        (Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map (CommRingCat.ofHom (Polyannulus.restrict (hr_thick_h.trans hr_hle)).toRingHom) ≫ u_gF₁.left) (fun j ↦ ψ (G j))

theorem UniformizationCoreWitness.isPeriodLattice_ker {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
    {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V E)).obj 𝒜).left κ} {M_tor : ℕ} {F₁ : Type}
    [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁] [CharZero F₁] [Algebra E F₁]
    [NormedAlgebra (DVRFrac V E) F₁] (W : UniformizationCoreWitness (g := g) V E 𝒜 L_E M_tor F₁) :
    IsPeriodLattice (g := g) W.u_F₁.ker := by
  refine ⟨fun y hy hlog ↦ W.hu_inj_unit y (fun i ↦ ?_) (Eq.trans (MonoidHom.mem_ker.mp hy) (MonoidHom.map_one W.u_F₁).symm), ⟨W.b, W.hb_lin, W.hb_span⟩⟩
  have h0 := congrFun hlog i; change -Real.log ‖(y i : F₁)‖ = 0 at h0; rw [neg_eq_zero, Real.log_eq_zero] at h0
  rcases h0 with h | h | h
  · exact absurd h (norm_ne_zero_iff.mpr (y i).ne_zero)
  · exact h
  · linarith [norm_nonneg (y i : F₁)]

lemma exists_mrat_pow_gt {a c : ℝ} (ha0 : 0 < a) (hc : c < 1) :
    ∃ m : ℕ, 0 < m ∧ c < (a ^ (1 / (m : ℝ))) ^ 2 := by
  have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht : Tendsto (fun n : ℕ ↦ (a ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ 2) atTop (𝓝 1) := by
    have hpow := (Real.continuousAt_const_rpow ha0.ne').tendsto.comp hdiv
    rw [Real.rpow_zero] at hpow
    exact hpow.congr fun n ↦ by
      dsimp only [Function.comp_apply]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]; ring_nf
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hc)).exists
  exact ⟨n + 1, Nat.succ_pos n, hn⟩

lemma unitBox_scaleUnits_01_le_symmBox2 {K : Type*} [NormedField K]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {g : ℕ} (π : Kˣ) (hπ : ‖(π : K)‖ = q)
    (k : Fin g → ℤ) (hk : ∀ i, k i = 0 ∨ k i = 1) :
    (unitBox q hq0 hq1 0).scaleUnits (fun i ↦ π ^ k i) ≤ symmBox q hq0 hq1 g 2 := fun i ↦ by
  have hq2_inv : (1 : ℝ) ≤ (q ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hq0 2)).mpr (pow_le_one₀ hq0.le hq1.le)
  simp only [PolyannulusRadii.scaleUnits, PolyannulusRadii.scale, unitBox, symmBox, boxRadii, Pi.zero_apply,
    zero_add, zpow_one, zpow_zero, mul_one, Units.val_zpow_eq_zpow_val, norm_zpow, hπ, zpow_neg, zpow_natCast]
  rcases hk i with h0 | h1 <;> [simp only [h0, zpow_zero]; simp only [h1, zpow_one]]
  · exact ⟨by nlinarith, hq2_inv⟩
  · exact ⟨by nlinarith, hq1.le.trans hq2_inv⟩

lemma core_h01 {F₁ κ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [Fintype κ] {g : ℕ} (A_F₁ : Over (Spec (CommRingCat.of F₁))) [GrpObj A_F₁] [IsCommMonObj A_F₁]
    (L : New.LineBundle A_F₁.left κ) {r_g r_h : PolyannulusRadii g}
    {hmul : r_h.mul r_h ≤ r_g} {hle : r_h ≤ r_g}
    (u_gF₁ : Over.mk (Spec.algebraMap F₁ (Polyannulus F₁ g r_g)) ⟶ A_F₁)
    (hu_gF₁_hom : IsPolyannulusGroupHom hmul hle u_gF₁) {qF δ : ℝ} (hqF0 : 0 < qF) (hqF1 : qF < 1)
    (hδ0 : 0 < δ) (hqF_δ : 1 - δ ≤ qF ∧ qF ≤ 1 + δ) (hr_th : symmBox qF hqF0 hqF1 g 2 ≤ r_h)
    (hδ_lo : ∀ i, (symmBox qF hqF0 hqF1 g 2).ρ i ≤ 1 - δ)
    (hδ_hi : ∀ i, 1 + δ ≤ (symmBox qF hqF0 hqF1 g 2).R i)
    (π_box : F₁ˣ) (hπ_norm : ‖(π_box : F₁)‖ = qF)
    (u_F₁ : (Fin g → F₁ˣ) →* (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁))
    (hu_F₁_eval : ∀ (x : Fin g → F₁ˣ) (hx : ∀ i, r_g.ρ i ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ r_g.R i),
      (∀ i, 1 - δ ≤ ‖(x i : F₁)‖ ∧ ‖(x i : F₁)‖ ≤ 1 + δ) →
      Spec.map (CommRingCat.ofHom (Polyannulus.eval (L := F₁) r_g x hx).toRingHom) ≫ u_gF₁.left = (u_F₁ x).left)
    (h_pic_w : L.picClass.pull (Spec.map (CommRingCat.ofHom (Polyannulus.restrict (hr_th.trans hle)).toRingHom) ≫ u_gF₁.left) = 0)
    (k : Fin g → ℤ) (hk : ∀ i, k i = 0 ∨ k i = 1) :
    L.picClass.pull ((Over.homMk (Spec.algebraMap F₁ (Polyannulus F₁ g (unitBox qF hqF0 hqF1 (0 : Fin g → ℤ)))) (Category.comp_id _) ≫
      u_F₁ (fun i ↦ π_box ^ k i)) * (specOver (K := F₁) (Polyannulus.restrict
        ((unitBox_zero_le_symmBox hqF0 hqF1 g 2 (by omega)).trans (hr_th.trans hle))) ≫ u_gF₁)).left = 0 := by
  let r_u0 := unitBox qF hqF0 hqF1 (0 : Fin g → ℤ)
  have h_u0_2 : r_u0 ≤ symmBox qF hqF0 hqF1 g 2 := unitBox_zero_le_symmBox hqF0 hqF1 g 2 (by omega)
  let x_k : Fin g → F₁ˣ := fun i ↦ π_box ^ k i
  have hx_δ (i : Fin g) : 1 - δ ≤ ‖(x_k i : F₁)‖ ∧ ‖(x_k i : F₁)‖ ≤ 1 + δ := by
    simp only [x_k, Units.val_zpow_eq_zpow_val, norm_zpow, hπ_norm]
    rcases hk i with h0 | h1 <;> [simp [h0, hδ0.le]; exact (by simp only [h1, zpow_one]; exact hqF_δ)]
  have hx_h (i : Fin g) : r_h.ρ i ≤ ‖(x_k i : F₁)‖ ∧ ‖(x_k i : F₁)‖ ≤ r_h.R i :=
    ⟨(hr_th i).1.trans ((hδ_lo i).trans (hx_δ i).1), ((hx_δ i).2.trans (hδ_hi i)).trans (hr_th i).2⟩
  have hsc2 : r_u0.scaleUnits x_k ≤ symmBox qF hqF0 hqF1 g 2 :=
    unitBox_scaleUnits_01_le_symmBox2 hqF0 hqF1 π_box hπ_norm k hk
  have heq := congrArg (specOver (K := F₁) (evalFirstFactor (K := F₁) (h_u0_2.trans hr_th) x_k hx_h) ≫ ·) hu_gF₁_hom
  simp only [← Category.assoc, specOver_comp_mul, specOver_comp, evalFirstFactor_inl, evalFirstFactor_inr] at heq
  rw [evalFirstFactor_mulPullback (h_u0_2.trans hr_th) hmul x_k hx_h (hsc2.trans (hr_th.trans hle))] at heq
  have hlhs : specOver (K := F₁) ((Algebra.ofId F₁ (Polyannulus F₁ g r_u0)).comp
      (Polyannulus.eval (L := F₁) r_g x_k (PolyannulusRadii.mem_of_le hle hx_h))) ≫ u_gF₁ =
      Over.homMk (Spec.algebraMap F₁ (Polyannulus F₁ g r_u0)) (Category.comp_id _) ≫ u_F₁ x_k :=
    Over.OverMorphism.ext (by
      simp only [Over.comp_left, specOver, Over.homMk_left, Spec.algebraMap, Algebra.ofId]
      rw [← hu_F₁_eval x_k (PolyannulusRadii.mem_of_le hle hx_h) hx_δ, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl)
  have hres : ((Polyannulus.translate x_k r_u0).toAlgHom.comp (Polyannulus.restrict (hsc2.trans (hr_th.trans hle)))).toRingHom =
      ((Polyannulus.translate x_k r_u0).toAlgHom.comp (Polyannulus.restrict hsc2)).toRingHom.comp
        (Polyannulus.restrict (hr_th.trans hle)).toRingHom := by
    rw [← Polyannulus.restrict_comp hsc2 (hr_th.trans hle), ← AlgHom.comp_assoc]; rfl
  rw [hlhs, show specOver (K := F₁) ((Polyannulus.translate x_k r_u0).toAlgHom.comp
      (Polyannulus.restrict (hsc2.trans (hr_th.trans hle)))) =
      specOver (K := F₁) ((Polyannulus.translate x_k r_u0).toAlgHom.comp (Polyannulus.restrict hsc2)) ≫
        specOver (K := F₁) (Polyannulus.restrict (hr_th.trans hle)) from
      Over.OverMorphism.ext (by simp only [Over.comp_left, specOver, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hres])] at heq
  rw [← heq]; simp only [Over.comp_left, specOver, Over.homMk_left, Category.assoc]; rw [New.Pic.pull_comp, h_pic_w, map_zero]

end Lib.AlgebraicGeometry.Degeneration
