module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeEvalBase
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeSeries
import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeTrans
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric-Box Evaluation Linear Map `ev_F₂`

Packages the compatible family `evalBox` into an `F₂`-linear map
`ev_F₂ : L_M.H0 F₂ →ₗ[F₂] EntireLaurent F₂ g`, proves `ev_F₂ (coordSection hL α) = F_M_entire α`,
and proves `ev_F₂ s ∈ ThetaSpace (a_M snf)`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

local instance instOverFiberMapEval {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {R : Type} [CommRing R]
    (b : Spec (CommRingCat.of R) ⟶ X.U_ab.toScheme) :
    ((Over.map b).obj (X.fiber b)).left.Over (Spec (CommRingCat.of R)) :=
  ⟨(X.fiber b).hom⟩

section BoxEvaluation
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

private lemma symmBox_covers_here {g : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (R : PolyannulusRadii g) :
    ∃ N : ℕ, 1 ≤ N ∧ R ≤ symmBox q hq0 hq1 g N := by
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hfor (i : Fin g) : ∃ N : ℕ, ∀ n ≥ N, q ^ (n + 1) ≤ R.ρ i ∧ R.R i ≤ q ^ (-((n + 1 : ℕ) : ℤ)) := by
    obtain ⟨N₁, hN₁⟩ := (htend.eventually (ge_mem_nhds (R.pos i))).exists_forall_of_atTop
    obtain ⟨N₂, hN₂⟩ := (htend.eventually (ge_mem_nhds (inv_pos.mpr ((R.pos i).trans_le (R.le i))))).exists_forall_of_atTop
    refine ⟨max N₁ N₂, fun n hn ↦ ⟨hN₁ (n + 1) (by omega), ?_⟩⟩
    rw [zpow_neg, zpow_natCast]
    exact (le_inv_comm₀ (pow_pos hq0 (n + 1)) ((R.pos i).trans_le (R.le i))).mp (hN₂ (n + 1) (by omega))
  choose Nf hNf using hfor
  refine ⟨Finset.univ.sup Nf + 1, by omega, fun i ↦ ?_⟩
  have h := hNf i (Finset.univ.sup Nf) (Finset.le_sup (Finset.mem_univ i))
  exact ⟨by change q ^ ((Finset.univ.sup Nf + 1 : ℕ) : ℤ) ≤ R.ρ i; rw [zpow_natCast]; exact h.1,
    by simpa [symmBox, boxRadii] using h.2⟩

/-- Evaluation map from global sections of `L_M` over `F₂` into `EntireLaurent F₂ g`. -/
noncomputable def ev_F₂ :
    ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂ →ₗ[snf.F₂]
      EntireLaurent snf.F₂ (Module.finrank ℚ F) where
  toFun s :=
    let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
    have hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
    have hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
    { coeff m := (evalBox arc eA snf 2 le_rfl s).coeff m
      tendsto_zero R := by
        obtain ⟨N, _, hRN⟩ := symmBox_covers_here q hq0 hq1 R
        let K := max 2 N
        have hk : symmBox q hq0 hq1 (Module.finrank ℚ F) N ≤ symmBox q hq0 hq1 (Module.finrank ℚ F) K :=
          boxRadii_le_boxRadii (fun _ ↦ Int.ofNat_le.mpr (le_max_right 2 N))
            (fun _ ↦ Int.neg_le_neg (Int.ofNat_le.mpr (le_max_right 2 N)))
        have hRN' : R ≤ symmBox q hq0 hq1 (Module.finrank ℚ F) K := fun i ↦
          ⟨(hk i).1.trans (hRN i).1, (hRN i).2.trans (hk i).2⟩
        have h2K : ∀ m, (Polyannulus.restrict hRN' (evalBox arc eA snf K (le_max_left 2 N) s)).coeff m =
            (evalBox arc eA snf 2 le_rfl s).coeff m := fun m ↦
          congrArg (fun p : Polyannulus snf.F₂ _ _ ↦ p.coeff m)
            (evalBox_restrict arc eA snf le_rfl (le_max_left 2 N) (le_max_left 2 N) s)
        exact (Polyannulus.restrict hRN' (evalBox arc eA snf K (le_max_left 2 N) s)).tendsto_zero.congr fun m ↦
          congrArg (fun c : snf.F₂ ↦ ‖c‖ * polyannulusWeight R.ρ R.R m) (h2K m) }
  map_add' s₁ s₂ := EntireLaurent.toPolyannulus_injective (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) 2) <| by
    rw [map_add]
    exact (evalBox_unique arc eA snf le_rfl (s₁ + s₂) fun α B ψ hψ ↦ by
      change ψ (evalBox arc eA snf 2 le_rfl s₁ + evalBox arc eA snf 2 le_rfl s₂) = _
      rw [map_add, evalBox_spec arc eA snf 2 le_rfl s₁ α B ψ hψ,
        evalBox_spec arc eA snf 2 le_rfl s₂ α B ψ hψ, ← mul_add]; rfl).symm
  map_smul' c s := EntireLaurent.toPolyannulus_injective (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) 2) <| by
    rw [map_smul]
    exact (evalBox_unique arc eA snf le_rfl (c • s) fun α B ψ hψ ↦ by
      change ψ (c • evalBox arc eA snf 2 le_rfl s) = _
      have hc : (Spec.preimage ((Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf 2 (by omega)).left) ≫
          (X.fiber (arcBaseMapF₁ arc E' snf.F₂)).hom)).hom c = ψ (algebraMap snf.F₂ _ c) := by
        rw [Category.assoc, (uSymmF₂ arc eA snf 2 (by omega)).w]
        dsimp only [Over.mk_hom, Spec.algebraMap]
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Spec.preimage_map]
        rfl
      have hev := evalBox_spec arc eA snf 2 le_rfl s α B ψ hψ
      rw [Algebra.smul_def, map_mul, hev]
      change _ = ψ ((F_M_entire snf α).toPolyannulus _) *
        ((Spec.preimage ((Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf 2 (by omega)).left) ≫
          (X.fiber (arcBaseMapF₁ arc E' snf.F₂)).hom)).hom c *
          s.val α B (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf 2 (by omega)).left))
      rw [hc]; ring).symm

lemma ev_F₂_toPolyannulus (N : ℕ) (hN : 2 ≤ N)
    (s : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂) :
    (ev_F₂ arc eA snf s).toPolyannulus (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N) =
      evalBox arc eA snf N hN s := by
  ext m
  exact (congrArg (fun p : Polyannulus snf.F₂ _ _ ↦ p.coeff m)
    (evalBox_restrict arc eA snf le_rfl hN hN s)).symm

lemma ev_F₂_spec (N : ℕ) (hN : 2 ≤ N)
    (s : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂)
    (α : Fin snf.M → RMLevelIndex P e (r * r * n)) (B : CommRingCat)
    (ψ : Polyannulus snf.F₂ (Module.finrank ℚ F)
      (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))) (Real.rpow_pos_of_pos w.hϖ0 _)
        (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) N) →+* B)
    (hψ : LandsIn (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N (by omega)).left)
      (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).opens α)) :
    ψ ((ev_F₂ arc eA snf s).toPolyannulus _) =
      ψ ((F_M_entire snf α).toPolyannulus _) *
        s.val α B (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf N (by omega)).left) := by
  rw [ev_F₂_toPolyannulus arc eA snf N hN s]
  exact evalBox_spec arc eA snf N hN s α B ψ hψ

lemma ev_F₂_coordSection
    (hL : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).IsLinearSystem)
    (α₀ : Fin snf.M → RMLevelIndex P e (r * r * n)) :
    ev_F₂ arc eA snf (coordSection hL α₀) = F_M_entire snf α₀ := by
  refine EntireLaurent.toPolyannulus_injective (symmBox (‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ)))
      (Real.rpow_pos_of_pos w.hϖ0 _)
      (Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)) (Module.finrank ℚ F) 2) ?_
  rw [ev_F₂_toPolyannulus arc eA snf 2 le_rfl]
  refine (evalBox_unique arc eA snf le_rfl (coordSection hL α₀) fun α B ψ hψ ↦ ?_).symm
  have hco := isHomogeneousCoords_pow arc eA snf 2 (by omega) B ψ
  have htr := hco.transition_mul_eq ((hco.landsIn_iff_isUnit α).mp hψ) α₀
  rw [mul_comm (ψ _), coordSection_val]
  exact htr.symm

lemma ev_F₂_mem_thetaSpace [IsMonHom eA.hom]
    (s : ((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).H0 snf.F₂) :
    ev_F₂ arc eA snf s ∈ ThetaSpace (a_M snf) := by
  intro y
  let q := ‖w.ϖ_F₁‖ ^ (1 / (w.m_rat : ℝ))
  have hq0 : 0 < q := Real.rpow_pos_of_pos w.hϖ0 _
  have hq1 : q < 1 := Real.rpow_lt_one w.hϖ0.le w.hϖ1 (by have := w.hm_rat; positivity)
  let r2 := symmBox q hq0 hq1 (Module.finrank ℚ F) 2
  refine EntireLaurent.toPolyannulus_injective r2 ?_
  obtain ⟨K, h2K, hsc⟩ := exists_symmBox_scaleUnits_le hq0 hq1 2 y.1
  let tr := (Polyannulus.translate y.1 r2).toRingHom.comp (Polyannulus.restrict (K := snf.F₂) hsc).toRingHom
  have hLHS : (EntireLaurent.toPolyannulus r2) (EntireLaurent.translate y.1 (ev_F₂ arc eA snf s)) =
      tr (evalBox arc eA snf K h2K s) := by
    rw [← ev_F₂_toPolyannulus arc eA snf K h2K s]; exact Polyannulus.ext fun m ↦ rfl
  have hRHS : (((a_M snf).factor y : EntireLaurent snf.F₂ _) * ev_F₂ arc eA snf s).toPolyannulus r2 =
      ((a_M snf).factor y : EntireLaurent snf.F₂ _).toPolyannulus r2 * evalBox arc eA snf 2 le_rfl s := by
    rw [map_mul, ev_F₂_toPolyannulus arc eA snf 2 le_rfl s]
  rw [hLHS, hRHS]
  refine symmBox_polyannulus_eq_of_away snf le_rfl fun α ↦ ?_
  let ψ := algebraMap (Polyannulus snf.F₂ (Module.finrank ℚ F) r2)
    (Localization.Away ((F_M_entire snf α).toPolyannulus r2))
  have hL := landsIn_away arc eA snf le_rfl α
  let bF₂ := arcBaseMapF₁ arc E' snf.F₂
  have hz0 : ((snf.u_F₂ y.1) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
      𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂) = 0 := by
    have : IsMonHom (fiberGrpIso arc eA (F₁ := snf.F₂)).hom := isMonHom_fiberGrpIso arc eA
    let _ : GrpObj (X.fiber bF₂) := ((Over.pullback bF₂).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).grp
    have h1 : ((snf.u_F₂ y.1) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom : 𝟙_ _ ⟶ X.fiber bF₂) =
        (1 : 𝟙_ _ ⟶ X.fiber bF₂) := by
      rw [MonoidHom.mem_ker.mp y.2]
      change (CartesianMonoidalCategory.toUnit _ ≫ η[_]) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom =
        CartesianMonoidalCategory.toUnit _ ≫ η[_]
      rw [Category.assoc, IsMonHom.one_hom]
    have h0 := fiber_nsmul_eq_pow bF₂ (𝟙_ _) 0 (1 : 𝟙_ _ ⟶ X.fiber bF₂)
    change 0 • _ = (1 : 𝟙_ _ ⟶ X.fiber bF₂) ^ 0 at h0
    rw [zero_smul] at h0
    have hp0 : ((1 : 𝟙_ (Over (Spec (CommRingCat.of snf.F₂))) ⟶ X.fiber bF₂) ^ 0) = 1 := pow_zero _
    exact h1.trans (h0.trans hp0).symm
  have htr_u : Spec.map (CommRingCat.ofHom tr) ≫ (uSymmF₂ arc eA snf K (by omega)).left =
      (uSymmF₂ arc eA snf 2 (by omega)).left := by
    have ht := uSymmF₂_translate arc eA snf y.1 2 K le_rfl h2K hsc
    have htr0 : (New.translation ((snf.u_F₂ y.1) ≫ (fiberGrpIso arc eA (F₁ := snf.F₂)).hom :
        𝟙_ _ ⟶ X.fiber bF₂)).left = 𝟙 _ := by
      rw [hz0]; simp [New.translation, AddMonObj.comp_zero, _root_.add_zero]
    rw [htr0, Category.comp_id] at ht; exact ht
  have hcomp : Spec.map (CommRingCat.ofHom (ψ.comp tr)) ≫ (uSymmF₂ arc eA snf K (by omega)).left =
      Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf 2 (by omega)).left := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, htr_u]
  have hLK : LandsIn (Spec.map (CommRingCat.ofHom (ψ.comp tr)) ≫ (uSymmF₂ arc eA snf K (by omega)).left)
      (((X.N_U.pull (X.toFamily (arcBaseMapF₁ arc E' snf.F₂)).left).pow snf.M).opens α) := by
    rwa [hcomp]
  have hevK := evalBox_spec arc eA snf K h2K s α
    (.of (Localization.Away ((F_M_entire snf α).toPolyannulus r2))) (ψ.comp tr) hLK
  have hev2 := evalBox_spec arc eA snf 2 le_rfl s α
    (.of (Localization.Away ((F_M_entire snf α).toPolyannulus r2))) ψ hL
  have hF_tr : tr ((F_M_entire snf α).toPolyannulus _) =
      ((a_M snf).factor y : EntireLaurent snf.F₂ _).toPolyannulus r2 * (F_M_entire snf α).toPolyannulus r2 := by
    have h_eq := congrArg (EntireLaurent.toPolyannulus r2) (F_M_mem_thetaSpace snf α y)
    rwa [map_mul] at h_eq
  calc ψ (tr (evalBox arc eA snf K h2K s))
      = (ψ.comp tr) (evalBox arc eA snf K h2K s) := rfl
    _ = (ψ.comp tr) ((F_M_entire snf α).toPolyannulus _) *
          s.val α _ (Spec.map (CommRingCat.ofHom (ψ.comp tr)) ≫ (uSymmF₂ arc eA snf K (by omega)).left) := hevK
    _ = ψ (tr ((F_M_entire snf α).toPolyannulus _)) *
          s.val α _ (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf 2 (by omega)).left) := by
          rw [hcomp]; rfl
    _ = ψ (((a_M snf).factor y : EntireLaurent snf.F₂ _).toPolyannulus r2) *
          (ψ ((F_M_entire snf α).toPolyannulus r2) *
            s.val α _ (Spec.map (CommRingCat.ofHom ψ) ≫ (uSymmF₂ arc eA snf 2 (by omega)).left)) := by
          change ψ (tr ((F_M_entire snf α).toPolyannulus _)) * _ = _
          rw [hF_tr, map_mul]
          exact mul_assoc _ _ _
    _ = ψ (((a_M snf).factor y : EntireLaurent snf.F₂ _).toPolyannulus r2) * ψ (evalBox arc eA snf 2 le_rfl s) := by
          rw [← hev2]
    _ = ψ (((a_M snf).factor y : EntireLaurent snf.F₂ _).toPolyannulus r2 * evalBox arc eA snf 2 le_rfl s) :=
          (map_mul _ _ _).symm

end BoxEvaluation
end Lib.HilbertModularForms.Geometry.Engine
